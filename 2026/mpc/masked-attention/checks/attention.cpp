// One public challenge between the claimed outputs with weighted counts and the response.
// For the alternative one-message mode the lookup challenge is in the transcript too.
#include "common.hpp"
#include "fractions.hpp"
#include <memory>
#include <numeric>
using namespace lookup;

constexpr int HALF=N/2,SIDE=rect?0:HALF,ROWS=rect?N:HALF;
constexpr int MAXDOT=D*127*127;
constexpr size_t CAPLEN=N*D;
constexpr size_t GAPSPAN=3*MAXDOT+1;
#ifdef HI_PRECISION
static_assert(LOG_N==11);
constexpr int KWEIGHT=34;
#else
constexpr int KWEIGHT=27+LOG_N-11;
#endif
constexpr int YBYTES=7;
constexpr size_t CLAIMSIZE=N*(D*YBYTES+6+4+1)+SIDE*4+4;
constexpr size_t PROOFSIZE=16*(1+4*LEVELS+2*(LEVELS*(LEVELS-1)/2));
static_assert(TOTAL==N*ROWS);
struct PublicData {
    const Input& in;
    Public pub;
    V tab;
    Digest id;
    double scale;
    std::array<int64_t,N> minDen{};
    PublicData(const Input& a,double step):in(a),pub(a),scale(step){
        need(a.q.size()==N*D&&a.k.size()==N*D&&a.v.size()==N*H);
        for(int i=0;i<N;++i)need(a.v[i*H]==1);
        need(a.n==N&&step>=1./65536&&step<=1./128);
        Buf b;
        if constexpr(rect)put(b,uint32_t(0));
        put(b,uint32_t(N));put(b,uint32_t(D));put(b,uint32_t(KWEIGHT));put(b,step);
        size_t cursor=b.size();b.resize(cursor+3*N*D);
        for(const auto* m:{&a.q,&a.k})for(int v:*m){need(v>=-127&&v<=127);b[cursor++]=v;}
        for(int i=0;i<N;++i)for(int l=1;l<=D;++l){
            int v=a.v[i*H+l];need(v>=-127&&v<=127);b[cursor++]=v;
        }
        id=digest(b,1);
        std::array<int,D> hi{},lo{},sum{};
        hi.fill(-128);lo.fill(128);
        for(int i=0;i<N;++i){
            int span=0;
            for(int l=0;l<D;++l){
                int v=a.v[i*H+l+1];
                hi[l]=std::max(hi[l],v);lo[l]=std::min(lo[l],v);sum[l]+=v;
                span=std::max({span,(i+1)*hi[l]-sum[l],sum[l]-(i+1)*lo[l]});
            }
            minDen[i]=KWEIGHT<34?std::max(1024LL*(i+1),232LL*span):1LL<<KWEIGHT;
        }
        tab=rounded_table<KWEIGHT>(step);
    }
    U weight(U t)const{return tab[std::min(size_t(t),tab.size()-1)];}
};
struct Answer {
#ifdef ROUNDED_OUTPUT
    Vec energy=Vec(N);
#endif
    std::vector<int32_t> centers=std::vector<int32_t>(N);
    std::vector<int32_t> side=std::vector<int32_t>(SIDE);
    std::vector<int64_t> sums=std::vector<int64_t>(N*H);
    uint32_t length=0;
    int64_t* row(int i){return sums.data()+i*H;}
    const int64_t* row(int i)const{return sums.data()+i*H;}
};
struct ProverOnly {
    std::vector<int32_t> gap;
    const int32_t* deviceGap=nullptr;
    const int32_t* data()const{return deviceGap?deviceGap:gap.data();}
};
void answer_table(const PublicData& p,Answer& a,ProverOnly& privateData){
    privateData.gap.resize(TOTAL);privateData.deviceGap=nullptr;
    std::array<int,WORKERS> ranges{};
    split_jobs(N/BLOCK,[&](size_t lo,size_t hi,size_t id){
        Floats dot(BLOCK*N);Real A(BLOCK*N),num(BLOCK*D);
        int limit=0;
        for(size_t k=lo;k<hi;++k){
            int b=BLOCK*int(k%2?N/BLOCK-1-k/2:k/2),size=b+BLOCK;
            scores(p.pub,b,dot.data());
            for(int i=b;i<size;++i){
                auto r=dot.data()+(i-b)*size;
                int mx=int(*std::max_element(r,r+i+1));
#ifndef ROUNDED_OUTPUT
                if constexpr(KWEIGHT<34){
                    U estimate=0;
                    for(int j=0;j<=i;++j)estimate+=p.weight(mx-int(r[j]));
                    double ratio=double(estimate)/(1.01*p.minDen[i]);
                    if(ratio>1.){
                        int width=mx-int(*std::min_element(r,r+i+1));
                        int room=std::max(0,int(CAPLEN)-1-width);
                        mx+=std::min(room,int(std::floor(std::log(ratio)/p.scale)));
                    }
                }
#endif
                a.centers[i]=mx;
                auto w=A.data()+(i-b)*size;
                int64_t den=0;
                for(int j=0;j<=i;++j){
                    int gap=mx-int(r[j]);
                    int x=rect?i:i<HALF?i:N-1-i;
                    if(i<SIDE&&j==0)a.side[i]=gap;
                    else{
                        int col=rect?j:i<HALF?j-1:N-1-j;
                        privateData.gap[x*N+col]=gap;
                        limit=std::max(limit,gap);
                    }
                    U val=p.weight(gap);den+=val;w[j]=double(val);
                }
                if constexpr(KWEIGHT<34)need(den>=p.minDen[i]);
                a.row(i)[0]=den;
                std::fill(w+i+1,w+size,0.);
            }
            cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,BLOCK,D,size,1.,
                A.data(),size,p.pub.v.data(),D,0.,num.data(),D);
            for(int i=0;i<BLOCK;++i)for(int l=0;l<D;++l)
                a.row(i+b)[l+1]=int64_t(num[i*D+l]);
        }
        ranges[id]=limit;
    },1);
    a.length=1+*std::max_element(ranges.begin(),ranges.end());need(a.length<=GAPSPAN);
}
// All row numerators are signed. A row has 256 entries, so the last
// packed word is always complete and there are no unspecified padding bits.
#if defined(ROUNDED_OUTPUT)
#include "residual.hpp"
#elif defined(PARALLEL_ROWS)
#include "parallel_rows.hpp"
#else
Buf encode_answer(const Answer& a){
    Buf out(CLAIMSIZE);
    uint8_t* q=out.data();
    auto add=[&](auto val,int bytes){memcpy(q,&val,bytes);q+=bytes;};
    add(a.length,4);
    for(auto x:a.side)add(x,4);
    for(int i=0;i<N;++i){
        auto row=a.row(i);
        add(a.centers[i],4);add(row[0],6);
        U maxabs=1;
        for(int l=1;l<H;++l)maxabs=std::max(maxabs,U(std::abs(row[l])));
        int b=65-__builtin_clzll(maxabs);need(b<=54);
        add(b,1);U mask=(1ULL<<b)-1;
        P left=0;int used=0;
        for(int l=1;l<H;++l){
            left|=P(U(row[l])&mask)<<used;
            used+=b;
            if(used>=64){add(U(left),8);left>>=64;used-=64;}
        }
        need(used==0);
    }
    out.resize(q-out.data());return out;
}
void decode_answer(const PublicData& p,const Buf& src,Answer& a){
    need(src.size()>=4+SIDE*4&&src.size()<=CLAIMSIZE);
    const uint8_t* q=src.data();const auto end=src.data()+src.size();
    auto get=[&](int bytes){U v=0;memcpy(&v,q,bytes);q+=bytes;return v;};
    a.length=get(4);need(a.length>0&&a.length<=GAPSPAN);
    for(auto& x:a.side){x=int32_t(get(4));need(x>=0&&x<=3*MAXDOT);}
    for(int i=0;i<N;++i){
        need(end-q>=11);
        int32_t m=int32_t(get(4));need(m>=-MAXDOT&&m<=2*MAXDOT);a.centers[i]=m;
        auto r=a.row(i);r[0]=get(6);
        auto min_den=p.minDen[i];
        need(r[0]>=min_den&&r[0]<=((i+1LL)<<KWEIGHT));
        int b=int(get(1));need(2<=b&&b<=54&&end-q>=b*(D/8));
        P left=0;int used=0;U maxabs=1;
        for(int l=1;l<H;++l){
            if(used<b){left|=P(get(8))<<used;used+=64;}
            r[l]=int64_t(U(left)<<(64-b))>>(64-b);
            left>>=b;used-=b;
            maxabs=std::max(maxabs,U(std::abs(r[l])));
        }
        need(used==0 && b==65-__builtin_clzll(maxabs) && maxabs<=U(127*r[0]));
    }
    need(q==end);
}
#endif
struct ProjectionData{
    Vec alpha,beta,values;
    P target=0;
    void derive(const PublicData& p,const Answer& a,Transcript& tx,bool check,
                Buf& prefix,Vec* residual){
#ifdef ROUNDED_OUTPUT
        P adjustment=check?reduce_rows<false>(a,nullptr,tx,prefix,alpha,beta):
                           reduce_rows<true>(a,residual,tx,prefix,alpha,beta);
#else
        (void)prefix;
        (void)residual;
        P adjustment=0;
        Vec u,v;
        for(int i=0;i<LOG_N;++i)u.push_back(tx.draw(1));
        for(int i=0;i<9;++i)v.push_back(tx.draw(2));
        alpha=weights(u);beta=weights(v);
#endif
        values.resize(N);
        std::array<P,WORKERS> t{};
        split_jobs(N,[&](size_t lo,size_t hi,size_t id){
            P acc=0;
            for(size_t i=lo;i<hi;++i){
                SmallDot b,c;
                auto src=p.in.v.data()+H*i;
                auto dst=a.row(i);
                for(int l=0;l<H;++l){b.put(beta[l],src[l]);c.put(beta[l],dst[l]);}
                values[i]=b.value();
                acc=plus(acc,times(alpha[i],c.value()));
            }
            t[id]=acc;
        },64);
        target=adjustment;
        for(auto part:t)target=plus(target,part);
        if constexpr(rect)return;
        P sub=0;
        for(int i=0;i<SIDE;++i)sub=plus(sub,times(alpha[i],p.weight(a.side[i])));
        target=diff(target,times(values[0],sub));
        if(check){
            // Check a whole column with a single dot product against K_0.
            std::array<SmallDot,D> y{};SmallDot extra;
            for(int i=0;i<SIDE;++i){
                extra.put(alpha[i],a.side[i]-a.centers[i]);
                for(int l=0;l<D;++l)y[l].put(alpha[i],p.in.q[i*D+l]);
            }
            SmallDot col;
            for(int l=0;l<D;++l)col.put(y[l].value(),p.in.k[l]);
            need(plus(col.value(),extra.value())==0);
        }
    }
};
inline P leaf_weight(const ProjectionData& proj,int x,int j){
    if constexpr(rect)return j>x?0:times(proj.alpha[x],proj.values[j]);
    return j<x?times(proj.alpha[x],proj.values[j+1]):
               times(proj.alpha[N-1-x],proj.values[N-1-j]);
}
void weighted_histogram(const Answer& a,const ProverOnly& info,const ProjectionData& proj,
                        Tree& tree,Buf& hist){
    std::array<Vec,WORKERS> temp;
#ifdef USE_METAL
    if(gpu){
        temp[0]=gpu->count_bins(info.data(),proj.alpha,proj.values,a.length);
        if(a.length>CAPLEN){
            hist.clear();
            for(uint32_t i=0;i<a.length;++i)if(temp[0][i]){
                put(hist,i);put(hist,temp[0][i]);
            }
            return;
        }
    }else
#endif
    {
    tree.back().resize(TOTAL);auto leaves=tree.back().data();
    if(a.length>CAPLEN){
        // Wide gaps get sparse absolute indices. With fixed INT8 inputs the
        // number of possible score gaps is at most 3*127^2*d + 1.
        Vec counts(a.length);
        for(int x=0;x<ROWS;++x)for(int j=0;j<N;++j){
            int pos=x*N+j;
            P b=leaf_weight(proj,x,j);
            auto t=info.data()[pos];
            leaves[pos]={b,P(t)};counts[t]=plus(counts[t],b);
        }
        hist.clear();
        for(uint32_t i=0;i<a.length;++i)if(counts[i]){
            put(hist,i);put(hist,counts[i]);
        }
        return;
    }
    split_jobs(ROWS,[&](size_t lo,size_t hi,size_t id){
        auto& h=temp[id];h.resize(a.length);
        for(int x=lo;x<int(hi);++x){
            for(int j=0;j<N;++j){
                int index=x*N+j;
                int t=info.data()[index];
                P b=leaf_weight(proj,x,j);
                leaves[index]={b,P(t)};h[t]=plus(h[t],b);
            }
        }
    },1);

    split_jobs(a.length,[&](size_t lo,size_t hi,size_t){
        for(size_t t=lo;t<hi;++t){
            P v=0;for(auto& h:temp)v=plus(v,h[t]);
            temp[0][t]=v;
        }
    },1024);
    }
    size_t start=(a.length+7)/8;
    hist.resize(start+sizeof(P)*a.length);
    std::fill(hist.begin(),hist.begin()+start,0);
    for(size_t i=0;i<a.length;++i){
        P val=temp[0][i];
        if(val){hist[i/8]|=1U<<(i%8);memcpy(hist.data()+start,&val,16);start+=16;}
    }
    hist.resize(start);
}
P challenge_value(Transcript& tx,const Buf& hist,bool interactive,P r){
    tx.bind(digest(hist,3));
    if(interactive){
        need(r>=(1<<24)&&r<MOD-(1<<24));tx.absorb(r);return r;
    }
    return tx.draw(3,1<<24);
}
P check_table(const PublicData& p,const Answer& a,const ProjectionData& proj,
              const Buf& hist,P r){
    if(a.length>CAPLEN){
        need(hist.size()%20==0 && hist.size()/20<=std::min<size_t>(a.length,TOTAL));
        Reader in{hist};uint32_t lower=0;
        Pair frac{0,1};P lhs=0;
        while(in.i<hist.size()){
            uint32_t k=in.take<uint32_t>();P z=in.fp();
            need(z!=0 && k>=lower && k<a.length);lower=k+1;
            lhs=plus(lhs,times(z,p.weight(k)));
            frac=join(frac,{z,r-k});
        }
        need(lhs==proj.target);return times(frac.n,inverse(frac.d));
    }
    size_t masklen=(a.length+7)/8;
    need(hist.size()>=masklen && (hist.size()-masklen)%16==0);
    if(a.length%8)need(hist[masklen-1]>>(a.length%8)==0);
    std::array<size_t,WORKERS> offsets{};
    size_t start=masklen;
    size_t nt=std::min<size_t>(WORKERS,(a.length+1023)/1024);
    for(size_t id=0;id<nt;++id){
        offsets[id]=start;
        for(size_t i=a.length*id/nt;i<a.length*(id+1)/nt;++i)
            start+=16*((hist[i/8]>>(i%8))&1);
    }
    need(start==hist.size());
    std::array<Pair,WORKERS> totals{};
    std::array<P,WORKERS> lhs{};
    std::array<bool,WORKERS> bad{};
    for(auto& x:totals)x.d=1;
    split_jobs(a.length,[&](size_t lo,size_t hi,size_t id){
        Pair s{0,1};P sum=0;size_t off=offsets[id];
        for(size_t i=lo;i<hi;++i){
            if(!(hist[i/8]&(1U<<(i%8))))continue;
            P h;memcpy(&h,hist.data()+off,16);off+=16;
            if(!h||h>=MOD){bad[id]=true;return;}
            sum=plus(sum,times(h,p.weight(i)));
            s=join(s,{h,r-i});
        }
        totals[id]=s;lhs[id]=sum;
    },1024);
    P left=0;Pair value{0,1};
    for(size_t k=0;k<WORKERS;++k){
        need(!bad[k]);left=plus(left,lhs[k]);value=join(value,totals[k]);
    }
    need(left==proj.target);
    return times(value.n,inverse(value.d));
}
// Check a single folded leaf in linear work. No verifier routine constructs
// any individual query-key score. Only weighted prefixes of keys are used.
void check_leaf(const PublicData& p,const Answer& a,const ProjectionData& proj,
                const Checkpoint& out,P r){
    Vec wr=weights(out.z,0,LEVELS-LOG_N),wc=weights(out.z,LEVELS-LOG_N,LEVELS);
    P n=0,shift=0;
    P pref=0,sval=0;
    if constexpr(rect){
        for(int i=0;i<N;i++){
            pref=plus(pref,wc[i]);sval=plus(sval,times(wc[i],proj.values[i]));
            shift=plus(shift,times(wr[i],times(pref,scalar(a.centers[i]))));
            n=plus(n,times(wr[i],times(proj.alpha[i],sval)));
        }
    }else{
    for(int x=0;x<HALF;++x){
        shift=plus(shift,times(wr[x],times(pref,scalar(a.centers[x]))));
        n=plus(n,times(wr[x],times(proj.alpha[x],sval)));
        pref=plus(pref,wc[x]);sval=plus(sval,times(wc[x],proj.values[x+1]));
    }
    pref=sval=0;
    for(int x=N-1;x>=0;--x){
        int i=N-1-x;
        pref=plus(pref,wc[x]);sval=plus(sval,times(wc[x],proj.values[i]));
        if(x<HALF){
            shift=plus(shift,times(wr[x],times(pref,scalar(a.centers[i]))));
            n=plus(n,times(wr[x],times(proj.alpha[i],sval)));
        }
    }
    }
    need(n==out.goal.n);
    std::array<P,WORKERS> parts{};
    split_jobs(D,[&](size_t lo,size_t hi,size_t id){
        P accum=0;
        std::array<SmallDot,D> keys{};
        auto extend=[&](int col,int index){
            auto v=p.in.k.data()+D*index;
            for(size_t l=lo;l<hi;++l)keys[l].put(wc[col],v[l]);
        };
        auto contract=[&](int x,int i){
            auto q=p.in.q.data()+D*i;
            SmallDot m;
            for(size_t l=lo;l<hi;++l)m.put(keys[l].value(),q[l]);
            accum=plus(accum,times(wr[x],m.value()));
        };
        if constexpr(rect){
            for(int i=0;i<N;i++){extend(i,i);contract(i,i);}
        }else{
        for(int x=0;x<HALF;++x){
            contract(x,x);extend(x,x+1);
        }
        keys={};
        for(int x=N-1;x>=0;--x){
            extend(x,N-1-x);if(x<HALF)contract(x,N-1-x);
        }
        }
        parts[id]=accum;
    },8);
    P z=diff(r,shift);
    for(P h:parts)z=plus(z,h);
    need(z==out.goal.d);
}

struct Packet {Buf claim,hist,proof,prefix;};
struct Metrics {
    double answer=0,prep=0,hist=0,tree=0,gkr=0,read=0,table=0,check=0,last=0;
    double prove()const{return answer+prep+hist+tree+gkr;}
    double verify()const{return read+table+check+last;}
};
#ifdef USE_METAL
#include "answer.hpp"
#endif
struct Sender{
    Packet& pkt;
    Answer a;
    ProverOnly info;
    Tree tree;
    ProjectionData proj;
    bool interactive;
    std::unique_ptr<Transcript> context;
    explicit Sender(Packet& pkt_,bool mode):pkt(pkt_),interactive(mode){}
    void start(const PublicData& p,Metrics& t){
        t.answer=time_ms([&]{
#ifdef USE_METAL
            if(gpu && deviceAnswer){deviceAnswer->answer(p,a,info);return;}
#endif
            answer_table(p,a,info);
        });
        t.prep=time_ms([&]{
            Vec residual;
#ifdef ROUNDED_OUTPUT
            pkt.claim=encode_answer(a,residual);
#else
            pkt.claim=encode_answer(a);
#endif
            context=std::make_unique<Transcript>(p.id,digest(pkt.claim,2),uint32_t(interactive));
            proj.derive(p,a,*context,false,pkt.prefix,&residual);
        });
        t.hist=time_ms([&]{weighted_histogram(a,info,proj,tree,pkt.hist);});
    }
    void respond(P coin,Metrics& t){
        t.tree=time_ms([&]{
            P r=challenge_value(*context,pkt.hist,interactive,coin);
#ifdef USE_METAL
            if(gpu){
                gpu->build(LEVELS,r);
                Pair* top=gpu->ptr(gpu->cut);
                size_t n=size_t(1)<<gpu->cut;
                auto& row=tree[gpu->cut];row.assign(top,top+n);
                Metal::canonical(row.data(),n);build(tree,gpu->cut);
                return;
            }
#endif
            split_jobs(TOTAL,[&](size_t lo,size_t hi,size_t){
                auto& layer=tree.back();
                for(size_t i=lo;i<hi;++i)layer[i].d=r-layer[i].d;
            },1024);
            build(tree);
        });
        t.gkr=time_ms([&]{
            pkt.proof.clear();pkt.proof.reserve(PROOFSIZE);
            Phase ph{pkt.proof,*context};
            Pair root=tree[0][0];
            fractions<true>(ph,&tree,times(root.n,inverse(root.d)));
            need(pkt.proof.size()==PROOFSIZE);
        });
    }
};
bool check(const PublicData& p,Packet& pkt,bool interactive,P coin,Metrics& t,Real* result=nullptr){
    try{
        Answer a;ProjectionData proj;
        P r=0,target=0;
        std::unique_ptr<Transcript> ctx;
        t.read=time_ms([&]{
            need(pkt.proof.size()==PROOFSIZE);
#ifndef ROUNDED_OUTPUT
            need(pkt.prefix.empty());
#endif
            decode_answer(p,pkt.claim,a);need(pkt.hist.size()<=20*std::min<size_t>(a.length,TOTAL));
            ctx=std::make_unique<Transcript>(p.id,digest(pkt.claim,2),uint32_t(interactive));
            proj.derive(p,a,*ctx,true,pkt.prefix,nullptr);
            r=challenge_value(*ctx,pkt.hist,interactive,coin);
        });
        t.table=time_ms([&]{target=check_table(p,a,proj,pkt.hist,r);});
        Checkpoint out;
        t.check=time_ms([&]{
            Phase ph{pkt.proof,*ctx};
            out=fractions<false>(ph,nullptr,target);
        });
        t.last=time_ms([&]{check_leaf(p,a,proj,out,r);});
        if(result){
            result->resize(N*D);
            split_jobs(N,[&](size_t lo,size_t hi,size_t){
                for(size_t i=lo;i<hi;++i){
                    const int64_t* row=a.row(i);
                    for(int l=0;l<D;++l)(*result)[i*D+l]=double(row[l+1])/row[0];
                }
            },64);
        }
        return true;
    }catch(const std::runtime_error&){return false;}
}

#ifndef CORE_ONLY
int main(int argc,char** argv){
    need(argc>=4);Input a(argv[1]);double step=std::atof(argv[2]);
    int trials=std::atoi(argv[3]);
    bool interactive=argc<5||std::atoi(argv[4])!=0;
    std::unique_ptr<PublicData> pub;
    double setup=time_ms([&]{pub=std::make_unique<PublicData>(a,step);});
#ifdef USE_METAL
    std::unique_ptr<Metal> backend;
    std::unique_ptr<MetalAnswer> kernel;
    if(!getenv("CPU_ONLY")){
        double init=time_ms([&]{backend=std::make_unique<Metal>(@"proof.metal",LEVELS);});
        gpu=backend.get();
        if(!getenv("CPU_ANSWER") && KWEIGHT<=30){
            double prepare=time_ms([&]{kernel=std::make_unique<MetalAnswer>(*pub);});
            deviceAnswer=kernel.get();
            printf("metal_setup=%.5f\n",prepare);
        }
        printf("device=%s init_ms=%.4f cut=%d threads=%u groups=%u bytes=%zu\n",
               gpu->dev.name.UTF8String,init,gpu->cut,gpu->threads,gpu->groups,gpu->allocated);
        if(getenv("GPU_TEST"))gpu->test();
    }
#endif
    Packet pkt;Sender s(pkt,interactive);
    P r;
    for(int i=-1;i<trials;++i){
        Metrics t;
        double whole=time_ms([&]{
            s.start(*pub,t);r=interactive?private_point():0;s.respond(r,t);
        });
        Real verified;
        auto calls=score_calls.load();
        double v=time_ms([&]{need(check(*pub,pkt,interactive,r,t,&verified));});
        need(calls==score_calls.load());
        if(i==-1){
#ifdef USE_METAL
            if(gpu && getenv("GPU_TEST")){
                gpu=nullptr; Packet other;Sender cpu(other,interactive);Metrics scratch;
                cpu.start(*pub,scratch);cpu.respond(r,scratch);
                need(std::equal(s.info.data(),s.info.data()+TOTAL,cpu.info.data()));
                need(pkt.prefix==other.prefix && pkt.claim==other.claim && pkt.hist==other.hist && pkt.proof==other.proof);
                printf("identical_bytes=1 cpu_prove=%.4f\n",scratch.prove());
                gpu=backend.get();
            }
            printf("cold_prove=%.4f cold_verify=%.4f\n",whole,v);
#endif
            printf("input=%s setup=%.5f entries=%u claim=%zu prefix=%zu hist=%zu proof=%zu challenge=%d total=%zu\n",
                argv[1],setup,s.a.length,pkt.claim.size(),pkt.prefix.size(),pkt.hist.size(),pkt.proof.size(),16*int(interactive),
                pkt.claim.size()+pkt.prefix.size()+pkt.hist.size()+pkt.proof.size());
        }else{
            printf("trial=%d answer=%.4f prep=%.4f histogram=%.4f tree=%.4f gkr=%.4f prove=%.4f read=%.4f table=%.4f check=%.4f last=%.4f verify=%.4f total=%.4f\n",
               i,t.answer,t.prep,t.hist,t.tree,t.gkr,whole,t.read,t.table,t.check,t.last,v,whole+v);
        }
        fflush(stdout);
    }
    Metrics scratch;
    for(auto* buf:{&pkt.claim,&pkt.hist,&pkt.proof,&pkt.prefix})if(!buf->empty())for(size_t j:{size_t(0),buf->size()/2,buf->size()-1}){
        (*buf)[j]^=1;need(!check(*pub,pkt,interactive,r,scratch));(*buf)[j]^=1;
    }
    if(interactive)need(!check(*pub,pkt,true,r^1,scratch));
    need(check(*pub,pkt,interactive,r,scratch));
    printf("corruptions_rejected=%d\n",(interactive?10:9)+(pkt.prefix.empty()?0:3));
}
#endif
