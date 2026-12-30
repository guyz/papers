#pragma once
// Public inputs are uploaded once. With shared memory this is a conversion to
// half, exact for every integer in the supported operand range.
struct MetalAnswer{
    using Stats=struct {int32_t hi,lo;uint64_t den;};
    Pipe dots=gpu->shader(@"score_tiles"),est=gpu->shader(@"estimate"),
         apply=gpu->shader(@"apply_weights"),prod=gpu->shader(@"weighted_values");
    MB q=gpu->buffer(2*N*D), k=gpu->buffer(2*N*D),v=gpu->buffer(2*N*D),
       score=gpu->buffer(4ULL*(N*HALF+16*N)),gap=gpu->gaps,
       sums=gpu->buffer(8*N*D),stats=gpu->buffer(sizeof(Stats)*N),
       center=gpu->buffer(4*N),side=gpu->buffer(4*HALF),tab;
    uint32_t end;
    MetalAnswer(const PublicData& p){
        need(KWEIGHT<=30);
        end=p.tab.size()-1;tab=gpu->buffer((end+1)*4);
        auto table=static_cast<uint32_t*>(tab.contents);
        std::copy(p.tab.begin(),p.tab.end(),table);
        auto qa=static_cast<__fp16*>(q.contents),ka=static_cast<__fp16*>(k.contents),va=static_cast<__fp16*>(v.contents);
        split_jobs(N,[&](size_t lo,size_t hi,size_t){
            for(size_t i=lo;i<hi;i++)for(int j=0;j<D;j++){
                qa[i*D+j]=p.in.q[i*D+j];
                ka[i*D+j]=p.in.k[i*D+j];
                va[i*D+j]=p.in.v[i*H+1+j];
            }
        },16);
    }
    void launch(Encoder e,Pipe op,NSUInteger n,std::initializer_list<MB> args,bool addEnd=false){
        [e setComputePipelineState:op];int slot=0;
        for(MB buf:args){[e setBuffer:buf offset:0 atIndex:slot];++slot;}
        if(addEnd)[e setBytes:&end length:4 atIndex:slot];
        if(op==apply){uint32_t full=rect;[e setBytes:&full length:4 atIndex:7];}
        [e dispatchThreadgroups:MTLSizeMake(n,1,1) threadsPerThreadgroup:MTLSizeMake(128,1,1)];
    }
    void answer(const PublicData& p,Answer& a,ProverOnly& info){
        @autoreleasepool {
            auto cmd=[gpu->q commandBuffer];auto e=[cmd computeCommandEncoder];
            launch(e,dots,(N/32)*(N/32+1)/2,{q,k,score});
            launch(e,est,N,{score,tab,stats},true);
            gpu->finish(e,cmd);
            Stats* s=static_cast<Stats*>(stats.contents);
            for(int i=0;i<N;i++){
                int mx=s[i].hi;
#ifndef ROUNDED_OUTPUT
                double ratio=double(s[i].den)/(1.01*p.minDen[i]);
                if(ratio>1.){
                    int room=std::max(0,int(CAPLEN)-1-(mx-s[i].lo));
                    mx+=std::min(room,int(std::floor(std::log(ratio)/p.scale)));
                }
#endif
                a.centers[i]=mx;
            }
            memcpy(center.contents,a.centers.data(),N*4);
            cmd=[gpu->q commandBuffer];e=[cmd computeCommandEncoder];
            launch(e,apply,N,{score,tab,center,gap,side,stats},true);
            launch(e,prod,(N/32)*8,{score,v,sums});
            gpu->finish(e,cmd);
            if constexpr(!rect)memcpy(a.side.data(),side.contents,HALF*4);
            info.deviceGap=static_cast<int32_t*>(gap.contents);
            int limit=0;
            for(int i=0;i<N;i++){
                limit=std::max(limit,s[i].hi);
                need(int64_t(s[i].den)>=p.minDen[i]);a.row(i)[0]=s[i].den;
            }
            a.length=1+limit;need(a.length<=GAPSPAN);
            auto src=static_cast<uint32_t*>(sums.contents);
            split_jobs(N,[&](size_t lo,size_t hi,size_t){
                for(size_t i=lo;i<hi;++i){
                    auto u=src+i*2*D;
                    for(int j=0;j<D;++j)a.row(i)[j+1]=int64_t(u[j]|(U(u[j+D])<<32));
                }
            },32);
        }
    }
};
static MetalAnswer *deviceAnswer=nullptr;
