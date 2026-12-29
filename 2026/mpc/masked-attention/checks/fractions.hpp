#pragma once
#include "field.hpp"
#ifdef USE_METAL
#include "metal.hpp"
#endif

namespace lookup {
#ifdef FULL_GRID
constexpr bool rect=true;
#else
constexpr bool rect=false;
#endif
constexpr int LEVELS=2*LOG_N-1+int(rect);
constexpr int TOTAL=1<<LEVELS;
using Row=std::vector<Pair>;
using Tree=std::array<Row,LEVELS+1>;

// Coordinates are listed most significant bit first.
Vec weights(const Vec& point,int begin,int end){
    Vec result(1<<(end-begin));result[0]=1;int n=1;
    for(int i=end-1;i>=begin;--i){
        for(int j=0;j<n;++j){
            result[j+n]=times(result[j],point[i]);
            result[j]=diff(result[j],result[j+n]);
        }
        n*=2;
    }
    return result;
}
Vec weights(const Vec& point){return weights(point,0,int(point.size()));}

struct alignas(64) Partial{P a=0,b=0,c=0;};
struct Phase {
    Buf& wire;
    Transcript& oracle;
    size_t pos=0;
    template<bool proving> P send(P val){
        if constexpr(proving){
            need(val<MOD);put(wire,val);
        }else{
            need(pos+16<=wire.size());
            memcpy(&val,wire.data()+pos,16);pos+=16;need(val<MOD);
        }
        oracle.absorb(val);return val;
    }
};

void build(Tree& layers,int highest=LEVELS){
    for(int l=highest-1;l>=0;--l){
        auto& src=layers[l+1];auto& dst=layers[l];dst.resize(size_t(1)<<l);
        split_jobs(dst.size(),[&](size_t lo,size_t hi,size_t){
            for(size_t i=lo;i<hi;++i)dst[i]=join(src[2*i],src[2*i+1]);
        },2048);
    }
}

struct Checkpoint{Vec z;Pair goal;};
template<bool proving>
Checkpoint fractions(Phase& ph,Tree* tree,P target){
    auto send=[&](P x){return ph.send<proving>(x);};
    auto draw=[&](int kind){return ph.oracle.draw(kind,1);};
    Pair root{};
    if constexpr(proving)root=(*tree)[0][0];
    P d=send(root.d);need(d!=0);
    Pair goal{times(d,target),d};
    if constexpr(proving)need(goal.n==root.n);
    Vec point;
    // A random linear combination reduces the two claimed values to one.
    for(int level=0;level<LEVELS;++level){
        const P lambda=draw(20);
        P claim=mix(goal,lambda),prefix=1;
        size_t count=size_t(1)<<level;
        Pair* row=nullptr;
        if constexpr(proving)row=(*tree)[level+1].data();
#ifdef USE_METAL
        P previous=0;
        if constexpr(proving)if(gpu && level+1>gpu->cut){
            row=gpu->ptr(level+1);
            if(level+1==gpu->cut+1)Metal::canonical(row,size_t(1)<<(level+1));
        }
#endif
        Vec next;
        for(int bit=0;bit<level;++bit){
            count>>=1;
            P u=0,w=0;
            if constexpr(proving){
                // Each summand is an equality weight times a quadratic.
                int cut=(bit+1+level)/2;
                auto high=weights(point,bit+1,cut),low=weights(point,cut,level);
                size_t mask=low.size()-1;int shift=level-cut;
#ifdef USE_METAL
                if(gpu && count>=(size_t(1)<<gpu->cut)){
                    Pair v=gpu->coefficients(level+1,count,lambda,high,low,shift,previous);
                    u=v.n;w=v.d;
                }else
#endif
                {
                Partial ps[WORKERS]{};
                // Use unmixed children throughout. The parent table need not
                // survive the previous round, so both coefficients are local.
                split_jobs(count,[&](size_t lo,size_t hi,size_t id){
                    P a=0,c=0;
                    for(size_t i=lo;i<hi;++i){
                        const Pair A=row[2*i],B=row[2*i+1];
                        const auto dA=delta(row[2*(i+count)],A);
                        const auto dB=delta(row[2*(i+count)+1],B);
                        P eq=times(high[i>>shift],low[i&mask]);
                        P f0=cross({mix(A,lambda),A.d},B);
                        P lead=cross({mix(dA,lambda),dA.d},dB);
                        a=plus(a,times(eq,f0));
                        c=plus(c,times(eq,lead));
                    }
                    ps[id]={a,0,c};
                },1024);
                for(auto& t:ps){u=plus(u,t.a);w=plus(w,t.c);}
                }
                u=times(u,prefix);w=times(w,prefix);
            }
            u=send(u);w=send(w);
            P r=draw(21),z=point[bit];next.push_back(r);
            // z times interpolation eliminates the otherwise missing endpoint.
            P factor=eqbit(z,r);
            P lead=times(times(z,r),diff(r,1));
            claim=times(factor,plus(plus(times(diff(z,r),u),times(r,claim)),times(lead,w)));
            prefix=times(prefix,times(z,factor));
            if constexpr(proving){
#ifdef USE_METAL
                if(gpu && count>(size_t(1)<<gpu->cut)){
                    previous=r;continue;
                }
                if(gpu && count==(size_t(1)<<gpu->cut))Metal::canonical(row,count*4);
#endif
                split_jobs(count*2,[&](size_t lo,size_t hi,size_t){
                    for(size_t i=lo;i<hi;++i)row[i]=line(row[i],row[i+count*2],r);
                },2048);
            }
        }
        Children y{};
        if constexpr(proving)y={row[0],row[1]};
        y.a.n=send(y.a.n);y.a.d=send(y.a.d);
        y.b.n=send(y.b.n);y.b.d=send(y.b.d);
        need(claim==times(prefix,mix(join(y.a,y.b),lambda)));
        P t=draw(22);
        next.push_back(t);point.swap(next);
        goal=line(y.a,y.b,t);
    }
    if constexpr(!proving)need(ph.pos==ph.wire.size());
    return {point,goal};
}
}
