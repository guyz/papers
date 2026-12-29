#pragma once
#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include "field.hpp"
#include <memory>
#include <cstdio>

namespace lookup {
using MB=id<MTLBuffer>;
using Pipe=id<MTLComputePipelineState>;
using Encoder=id<MTLComputeCommandEncoder>;
struct Metal {
    id<MTLDevice> dev=MTLCreateSystemDefaultDevice();
    id<MTLCommandQueue> q=[dev newCommandQueue];
    id<MTLLibrary> lib;
    Pipe first,joint,coeff;
    MB rows[32]{},high,low,partial,gaps,proj,bins;
    Pipe histogram;
    struct alignas(16) Origin {P r;uint32_t bits,n,full;} origin;
    int height;
    uint32_t groups=1024,threads=128;
    int cut=14;
    size_t allocated=0;
    Pipe shader(NSString* name){
        NSError* error=nil;
        auto f=[lib newFunctionWithName:name];need(f!=nil);
        auto k=[dev newComputePipelineStateWithFunction:f error:&error];
        if(!k)throw std::runtime_error(error.localizedDescription.UTF8String);
        need(k.threadExecutionWidth==32);return k;
    }
    MB buffer(size_t bytes){
        auto b=[dev newBufferWithLength:bytes options:MTLResourceStorageModeShared];
        need(b!=nil);allocated+=b.allocatedSize;
        return b;
    }
    Metal(NSString* path,int log){
        need(dev&&q);
        NSError *error=nil;
        NSString* src=[NSString stringWithContentsOfFile:path encoding:NSUTF8StringEncoding error:&error];
        if(!src)throw std::runtime_error(error.localizedDescription.UTF8String);
        lib=[dev newLibraryWithSource:src options:nil error:&error];
        if(!lib)throw std::runtime_error(error.localizedDescription.UTF8String);
        first=shader(@"first_join");joint=shader(@"next_join");coeff=shader(@"coeff");
        if(getenv("GPU_CUT"))cut=atoi(getenv("GPU_CUT"));
        if(getenv("GPU_GROUPS"))groups=atoi(getenv("GPU_GROUPS"));
        if(getenv("GPU_THREADS"))threads=atoi(getenv("GPU_THREADS"));
        need(cut>=8 && cut+2<=log&&threads%32==0&&threads>=32&&threads<=512&&groups>0&&groups<=32768);
        height=log;origin={0,uint32_t((log+1)/2),1u<<((log+1)/2),uint32_t(log%2==0)};
        need(cut+3<=log);
        for(int i=cut;i<log;i++)rows[i]=buffer(sizeof(Pair)<<i);
        rows[log]=rows[log-1];
        gaps=buffer(sizeof(uint32_t)<<log);
        if(origin.full)memset(gaps.contents,0,size_t(4)<<height);
        proj=buffer(32*origin.n);
        bins=buffer(20*origin.n*256);
        histogram=shader(@"histogram");
        high=buffer(sizeof(P)<<(log/2));low=buffer(sizeof(P)<<(log/2));
        partial=buffer(sizeof(Pair)*groups);
    }
    void run(Encoder e,Pipe k,size_t n){
        [e setComputePipelineState:k];
        [e dispatchThreads:MTLSizeMake(n,1,1) threadsPerThreadgroup:MTLSizeMake(threads,1,1)];
    }
    void finish(Encoder e,id<MTLCommandBuffer> cmd){
        [e endEncoding];[cmd commit];[cmd waitUntilCompleted];
        if(cmd.status!=MTLCommandBufferStatusCompleted)
            throw std::runtime_error(cmd.error.localizedDescription.UTF8String);
    }
    Pair* ptr(int i){return static_cast<Pair*>(rows[i].contents);}
    Vec count_bins(const int32_t* scores,const Vec& a,const Vec& b,size_t t){
        @autoreleasepool {
            if(scores!=gaps.contents)memcpy(gaps.contents,scores,size_t(4)<<height);
            need(a.size()==origin.n && b.size()==origin.n);
            auto z=static_cast<P*>(proj.contents);
            std::copy(a.begin(),a.end(),z);std::copy(b.begin(),b.end(),z+origin.n);
            Vec result(t);
            if(t>bins.length/20){
                for(uint32_t i=0;i<(1u<<height);i++){
                    uint32_t n=origin.n,x=i>>origin.bits,j=i&(n-1);
                    P w=origin.full?(j>x?0:times(a[x],b[j])):times(a[j<x?x:n-1-x],b[j<x?j+1:n-1-j]);
                    auto& c=result[scores[i]];c=plus(c,w);
                }
                return result;
            }
            uint32_t* out=static_cast<uint32_t*>(bins.contents);
            memset(out,0,20*t);
            auto cmd=[q commandBuffer];auto e=[cmd computeCommandEncoder];
            [e setBuffer:gaps offset:0 atIndex:0];[e setBuffer:proj offset:0 atIndex:1];
            [e setBytes:&origin length:sizeof(origin) atIndex:2];[e setBuffer:bins offset:0 atIndex:3];
            run(e,histogram,size_t(1)<<height);finish(e,cmd);
            for(size_t i=0;i<t;i++){
                P v;memcpy(&v,out+5*i,16);
                result[i]=plus(red(v&MOD),2*out[5*i+4]+(v>>127));
            }
            return result;
        }
    }
    void build(int log,P r){
        @autoreleasepool {
            auto cmd=[q commandBuffer];auto e=[cmd computeCommandEncoder];
            origin.r=r;
            [e setBytes:&origin length:sizeof(origin) atIndex:2];
            [e setBuffer:proj offset:0 atIndex:3];
            for(int i=log;i>cut;i--){
                [e setBuffer:(i==log?gaps:rows[i]) offset:0 atIndex:0];
                [e setBuffer:rows[i-1] offset:0 atIndex:1];
                run(e,i==log?first:joint,size_t(1)<<(i-1));
            }
            finish(e,cmd);
        }
    }
    static void canonical(Pair *p,size_t count){
        for(size_t i=0;i<count;++i)p[i]={red(p[i].n),red(p[i].d)};
    }
    Pair coefficients(int level,size_t count,P lambda,const Vec &hi,const Vec &lo,int shift,P prev){
        @autoreleasepool {
            auto cmd=[q commandBuffer];auto e=[cmd computeCommandEncoder];
            [e setBuffer:rows[level] offset:0 atIndex:0];
            uint32_t mode=(!prev?uint32_t(level==height):
                              level==height && count==(size_t(1)<<(height-3))?2:3);
            struct alignas(16) Params {P v,r;uint32_t n,s,m,mode;} p{lambda,prev,uint32_t(count),uint32_t(shift),uint32_t(lo.size()-1),mode};
            need(high.length>=hi.size()*16&&low.length>=lo.size()*16);
            memcpy(high.contents,hi.data(),hi.size()*16);
            memcpy(low.contents,lo.data(),lo.size()*16);
            [e setBuffer:partial offset:0 atIndex:1];
            [e setBuffer:high offset:0 atIndex:2];
            [e setBuffer:low offset:0 atIndex:3];
            [e setBytes:&p length:sizeof(p) atIndex:4];
            [e setBuffer:gaps offset:0 atIndex:5];[e setBuffer:proj offset:0 atIndex:6];
            [e setBytes:&origin length:sizeof(origin) atIndex:7];
            size_t num=std::min<size_t>(groups,count/threads);need(num>0);
            run(e,coeff,num*threads);
            finish(e,cmd);
            Pair z{};auto parts=static_cast<Pair*>(partial.contents);
            for(size_t i=0;i<num;i++){
                z.n=plus(z.n,red(parts[i].n));z.d=plus(z.d,red(parts[i].d));
            }
            return z;
        }
    }
    void test(){
        @autoreleasepool {
            constexpr int L=65536;
            MB a=buffer(sizeof(Pair)*L),o=buffer(sizeof(Pair)*2*L);
            auto p=static_cast<Pair*>(a.contents),v=static_cast<Pair*>(o.contents);
            Vec special{0,1,2,MOD-1,MOD-2,MOD,(P(1)<<64)-1,P(1)<<64,(P(1)<<96)-1,
                        (P(1)<<32)-1,MOD-(P(1)<<96),MOD-(P(1)<<32)};
            arc4random_buf(p,sizeof(Pair)*L);
            for(int x=0;x<L;x++)p[x]={p[x].n&MOD,p[x].d&MOD};
            int cur=0;for(P b:special)for(P c:special)p[cur++]={b,c};
            auto cmd=[q commandBuffer];auto e=[cmd computeCommandEncoder];
            [e setBuffer:a offset:0 atIndex:0];[e setBuffer:o offset:0 atIndex:1];
            run(e,shader(@"arithmetic"),L);finish(e,cmd);
            for(int i=0;i<L;i++){
                P b=red(p[i].n),c=red(p[i].d);
                if(plus(b,c)!=red(v[2*i].n)||diff(b,c)!=red(v[2*i].d)||
                   times(b,c)!=red(v[2*i+1].n)||times(c,c)!=red(v[2*i+1].d)){
                    fprintf(stderr,"field test failed at %d\n",i);need(false);
                }
            }
            printf("field_tests=%d\n",4*L);
        }
    }
};
Metal* gpu=nullptr;
}
