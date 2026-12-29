// End-to-end single-process tests with independent server calls.
// Record coordinates are elements of Z/(2^64). No precomputed database index.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
using namespace std;
using U=uint64_t;
using Vec=vector<U>;
using Bytes=vector<uint8_t>;
using Clock=chrono::steady_clock;
using Packets=array<Bytes,4>;
constexpr int table[3][8][3]={{{1, 1, 0}, {0, 0, 0}, {0, 0, 0}, {0, 0, 1}, {-1, 0, 0}, {0, 1, 0}, {1, 0, 1}, {1, 0, 0}}, {{0, -1, -1}, {0, 0, 1}, {1, 1, 0}, {-1, 0, 0}, {0, 0, 0}, {0, 1, 0}, {0, -1, 0}, {0, 0, 0}}, {{0, 0, 0}, {-1, 0, 0}, {0, -1, -1}, {0, 0, 0}, {0, 0, 1}, {-1, 0, -1}, {0, -1, 0}, {0, 0, -1}}};
constexpr int perm[3][8]={{0,1,2,3,4,5,6,7},{6,7,4,5,2,0,3,1},{1,0,3,2,6,4,7,5}};

struct Entropy{
    uint8_t pool[4096];size_t off=4096;
    int byte(){
        if(off==sizeof(pool)){arc4random_buf(pool,sizeof(pool));off=0;}
        return pool[off++];
    }
    int trit(){int v;do v=byte();while(v==255);return v%3;}
};
inline int ceildiv(int a,int b){return (a+b-1)/b;}
struct Bits{
    Bytes& raw;int cursor=0;
    void put(int x,int len){
        for(int i=0;i<len;++i){raw[cursor>>3]|=((x>>i)&1)<<(cursor&7);++cursor;}
    }
    int get(int len){
        int value=0;
        for(int i=0;i<len;++i){value|=((raw[cursor>>3]>>(cursor&7))&1)<<i;++cursor;}
        return value;
    }
};
struct Shape{
    int m,n,bytes;
    Shape(int count,int bits):m(0),n(0),bytes(INT32_MAX){
        for(int i=1;i<=count;++i){
            int j=ceildiv(count,i);
            int b=bits==1?ceildiv(i+j,8):ceildiv(i*bits,8)+ceildiv(j,5);
            if(b<bytes){m=i;n=j;bytes=b;}
            if(i*bits>8*bytes)break;
        }
    }
};
inline void apply(Vec& v,int offset,const U* data,int w,int factor){
    U* dest=v.data()+offset;
    if(!factor)return;
    if(factor==1){for(int l=0;l<w;++l)dest[l]+=data[l];}
    else if(factor==-1){for(int l=0;l<w;++l)dest[l]-=data[l];}
    else if(factor==2){for(int l=0;l<w;++l)dest[l]+=data[l]*2;}
    else{assert(factor==-2);for(int l=0;l<w;++l)dest[l]-=data[l]*2;}
}
struct Round{
    Packets query;
    array<Vec,4> answer;
    int sign=1,part=0;
};
// "two" here means two group replies from each of three servers.
template<bool two>
void client3(Round& out,Shape shape,int target){
    int i0=target/shape.n,j0=target%shape.n;
    constexpr int bits=two?3:6;
    Entropy e;
    Bytes x(shape.m),y(shape.n);
    for(auto& s:x)s=e.byte()&((1<<bits)-1);
    for(auto& s:y)s=e.trit();
    int branch=y[j0]==1;
    int idx=two?(x[i0]&7):((x[i0]>>(branch*3))&7);
    int factor=0;
    for(int t=0;t<3;++t)factor+=table[t][idx][(y[j0]+branch)%3];
    assert(abs(factor)==1);
    out.sign=branch?-factor:factor;
    out.part=two?branch:0;
    for(int t=0;t<3;++t){
        auto& packet=out.query[t];packet.assign(shape.bytes,0);
        Bits raw{packet};
        for(int i=0;i<shape.m;++i){
            int lo=x[i]&7,hi=x[i]>>3;
            if(i!=i0||(!two&&branch==1))lo=perm[t][lo];
            if(i!=i0||branch==0)hi=perm[t][hi];
            raw.put(lo,3);if(!two)raw.put(hi,3);
        }
        int at=ceildiv(shape.m*bits,8);
        for(int j=0;j<shape.n;j+=5){
            int trits=0;
            for(int k=min(shape.n,j+5)-1;k>=j;--k)
                trits=3*trits+(y[k]+t*(j0!=k))%3;
            packet[at++]=trits;
        }
        assert(at==shape.bytes);
    }
}
template<bool two>
Vec answer3(int t,Bytes& packet,const Vec& data,int k,int w,Shape shape){
    int at=ceildiv(shape.m*(two?3:6),8);
    Bytes y(shape.n);
    for(int j=0;j<shape.n;j+=5){
        int v=packet[at++];
        for(int i=j;i<min(shape.n,j+5);++i,v/=3)y[i]=v%3;
    }
    Vec out((two?2:1)*w);
    Bits raw{packet};
    for(int i=0;i<shape.m;++i){
        int x=raw.get(3),u=two?x:raw.get(3);
        int factors[3];
        for(int b=0;b<3;++b)factors[b]=table[t][x][b]-table[t][u][(b+1)%3];
        int end=min(shape.n,k-i*shape.n);
        if(w==1){
            U a=0,b=0;
            for(int j=0;j<end;++j){
                int s=y[j];U item=data[i*shape.n+j];
                if(two){a+=item*table[t][x][s];b-=item*table[t][x][(s+1)%3];}
                else a+=item*factors[s];
            }
            out[0]+=a;if(two)out[1]+=b;
        }else for(int j=0;j<end;++j){
            int s=y[j];
            const U* item=&data[size_t(i*shape.n+j)*w];
            if(two){
                apply(out,0,item,w,table[t][x][s]);apply(out,w,item,w,-table[t][x][(s+1)%3]);
            }else apply(out,0,item,w,factors[s]);
        }
    }
    return out;
}

// Two independent masks for the two axes. Four outer products give the mixed difference.
void client4(Round& out,Shape sh,int target){
    auto& base=out.query[0];base.resize(sh.bytes);arc4random_buf(base.data(),base.size());
    int a=target/sh.n,b=sh.m+target%sh.n;
    auto bit=[&](int off){return (base[off/8]>>(off%8))&1;};
    out.sign=bit(a)==bit(b)?1:-1;
    for(int t=1;t<4;++t){
        auto& v=out.query[t];v=base;
        if(t&1)v[a/8]^=1u<<(a%8);
        if(t&2)v[b/8]^=1u<<(b%8);
    }
}
Vec answer4(const Bytes& v,const Vec& data,int k,int w,Shape sh){
    auto bit=[&](int off){return (v[off/8]>>(off%8))&1;};
    Vec out(w);
    for(int i=0;i<sh.m;++i)if(bit(i)){
        for(int j=0;j<min(sh.n,k-i*sh.n);++j)if(bit(sh.m+j))
            apply(out,0,&data[size_t(i*sh.n+j)*w],w,1);
    }
    return out;
}
// The two-server baseline masks blocks of records with a random bit string.
void client2(Round& out,int k,int block,int target){
    int j=target/block;out.part=target%block;
    auto& v=out.query[0];v.resize(ceildiv(ceildiv(k,block),8));
    arc4random_buf(v.data(),v.size());out.query[1]=v;
    out.sign=((v[j/8]>>(j%8))&1)?1:-1;out.query[1][j/8]^=1u<<(j%8);
}
Vec answer2(const Bytes& v,const Vec& data,int k,int w,int block){
    Vec out(w*block);
    for(int i=0;i<ceildiv(k,block);++i)if((v[i/8]>>(i%8))&1)
        apply(out,0,&data[size_t(i*block)*w],min(k-i*block,block)*w,1);
    return out;
}

// Reed-Muller comparison in R[omega]/(omega^2+omega+1), R=Z/(2^64).
// Items are pairs i<j. Multiply by 1, omega or omega^2 and take the real coordinate.
struct Ring{U a,b;};
void clientRing(Round& out,int d,int target){
    int i=0;
    while(target>=d-1-i){target-=d-1-i;++i;}
    int j=i+1+target;
    vector<Ring> mask(d);
    arc4random_buf(mask.data(),d*sizeof(Ring));
    for(int t=0;t<3;++t){
        vector<Ring> v=mask;
        for(int pos:{i,j}){
            if(t==0)++v[pos].a;
            if(t==1)++v[pos].b;
            if(t==2){--v[pos].a;--v[pos].b;}
        }
        out.query[t].resize(d*sizeof(Ring));
        memcpy(out.query[t].data(),v.data(),d*sizeof(Ring));
    }
}
template<int t>
Vec answerRing(const Bytes& pkt,const Vec& data,int k,int w,int d){
    vector<Ring> v(d);memcpy(v.data(),pkt.data(),pkt.size());
    Vec out(w);
    int r=0;
    for(int i=0;i<d;++i){
        U a=v[i].a,b=v[i].b;
        if(t==1){a=-v[i].b;b=v[i].a-v[i].b;}
        if(t==2){a=v[i].b-v[i].a;b=-v[i].a;}
        for(int j=i+1;j<d&&r<k;++j,++r){
            U c=a*v[j].a-b*v[j].b;
            if(w==1)out[0]+=data[r]*c;
            else for(int l=0;l<w;++l)out[l]+=data[size_t(r)*w+l]*c;
        }
    }
    return out;
}

// Binary specialization using F4. Each record is treated as a bit string.
// Project the weighted product to the constant coordinate and XOR selected records.
void clientF4(Round& out,int d,int target){
    int i=0;
    while(target>=d-1-i){target-=d-1-i;++i;}
    int j=i+1+target;
    Bytes mask(ceildiv(2*d,8));
    arc4random_buf(mask.data(),mask.size());
    for(int t=0;t<3;++t){
        auto& v=out.query[t];v=mask;
        for(int p:{i,j})v[p/4]^=(t+1)<<(2*(p%4));
    }
}
template<int t>
Vec answerF4(Bytes& pkt,const Vec& data,int k,int w,int d){
    Bytes v(d);Bits raw{pkt};for(auto& s:v)s=raw.get(2);
    Vec out(w);
    int r=0;
    int lookup[4][4];
    for(int x=0;x<4;++x)for(int y=0;y<4;++y){
        int a=x&1,b=x>>1,c=y&1,d0=y>>1;
        int u=a*c ^ b*d0,v0=a*d0 ^ b*c ^ b*d0;
        lookup[x][y]=t==0?u:(t==1?v0:u^v0);
    }
    for(int i=0;i<d;++i){
        int* row=lookup[v[i]];
        for(int j=i+1;j<d&&r<k;++j,++r){
            if(w==1)out[0]^=data[r]*U(row[v[j]]);
            else if(row[v[j]])for(int l=0;l<w;++l)out[l]^=data[size_t(r)*w+l];
        }
    }
    return out;
}

double median(vector<double> v){sort(v.begin(),v.end());return v[v.size()/2];}
double elapsed(Clock::time_point t){return chrono::duration<double,milli>(Clock::now()-t).count();}
int main(int argc,char** argv){
    int k=argc>1?atoi(argv[1]):1<<20,bytes=argc>2?atoi(argv[2]):256;
    int n=argc>3?atoi(argv[3]):7;
    assert(k>=32&&bytes>0&&bytes%8==0&&n>=1);
    int w=bytes/8;
    Vec db(size_t(k)*w);
    for(size_t i=0;i<db.size();++i)db[i]=i*i+(i*0xc001a07b5f321d47ULL)^(i*2549297257ULL>>13);
    int d=2;while(long(d)*(d-1)/2<k)++d;
    Shape one(k,6),two(k,3),four(k,1);
    int best=1,cost=ceildiv(k,8)+bytes;
    for(int b=2;b*bytes<cost;++b){
        int c=ceildiv(ceildiv(k,b),8)+bytes*b;if(c<cost){best=b;cost=c;}
    }
    printf("records=%d record_bytes=%d trials=%d one=%dx%d two=%dx%d four=%dx%d d=%d best_block=%d\n",
        k,bytes,n,one.m,one.n,two.m,two.n,four.m,four.n,d,best);
    vector<vector<double>> clients(7),times(7),maxima(7);
    int ups[7]={},downs[7]={};
    for(int r=-1;r<n;++r){
        int target=r<0?0:(r==0?k-1:arc4random_uniform(k));
        for(int iter=0;iter<7;++iter){
            int m=(iter+r+1)%7;
            const int count=(m<=2||m==6)?3:(m==3?4:2);
            Round q;
            auto start=Clock::now();
            int step=m==4?1:best;
            if(m==0)client3<false>(q,one,target);
            else if(m==1)client3<true>(q,two,target);
            else if(m==2)clientRing(q,d,target);
            else if(m==3)client4(q,four,target);
            else if(m==6)clientF4(q,d,target);
            else client2(q,k,step,target);
            double gen=elapsed(start),mx=0,srv=0;
            ups[m]=downs[m]=0;
            for(int t=0;t<count;++t){
                auto begin=Clock::now();auto& v=q.query[t];Vec& result=q.answer[t];
                if(m==0)result=answer3<false>(t,v,db,k,w,one);
                else if(m==1)result=answer3<true>(t,v,db,k,w,two);
                else if(m==2){
                    if(t==0)result=answerRing<0>(v,db,k,w,d);
                    if(t==1)result=answerRing<1>(v,db,k,w,d);
                    if(t==2)result=answerRing<2>(v,db,k,w,d);
                }else if(m==3)result=answer4(v,db,k,w,four);
                else if(m==6){
                    if(t==0)result=answerF4<0>(v,db,k,w,d);
                    if(t==1)result=answerF4<1>(v,db,k,w,d);
                    if(t==2)result=answerF4<2>(v,db,k,w,d);
                }else result=answer2(v,db,k,w,step);
                double tm=elapsed(begin);
                srv+=tm;mx=max(mx,tm);
                ups[m]+=v.size();downs[m]+=result.size()*sizeof(U);
            }
            auto end=Clock::now();
            Vec recovered(w);
            for(int t=0;t<count;++t){
                if(m==6){for(int l=0;l<w;++l)recovered[l]^=q.answer[t][l];continue;}
                U c=1;
                if(m==3&&(t==1||t==2))c=U(-1);
                if(m>=4&&t==1)c=U(-1);
                if(m==2)c=0xaaaaaaaaaaaaaaabULL;
                for(int l=0;l<w;++l)recovered[l]+=c*q.answer[t][q.part*w+l];
            }
            for(auto& x:recovered)x*=q.sign;
            gen+=elapsed(end);
            for(int l=0;l<w;++l)assert(recovered[l]==db[size_t(target)*w+l]);
            if(r>=0){clients[m].push_back(gen);times[m].push_back(srv);maxima[m].push_back(mx);}
        }
    }
    const char* names[]={"one","two","ring","four","simple","blocked","xor_f4"};
    for(int m=0;m<7;++m)
        printf("%-8s up=%d down=%d total=%d client_ms=%.4f server_sum_ms=%.4f server_max_ms=%.4f retrieval=pass\n",
               names[m],ups[m],downs[m],ups[m]+downs[m],median(clients[m]),median(times[m]),median(maxima[m]));
}
