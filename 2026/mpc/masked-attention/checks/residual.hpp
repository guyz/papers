// The transmitted integer is multiplied by step(D,i) before projection.
// With 256 lanes, rounding contributes at most 8 steps to the row L2 norm.
static_assert(KWEIGHT==LOG_N+16 && !rect && D==256);
constexpr size_t FOLDBYTES=16*(2*(LOG_N+8)+1);
inline U unit(U den,int i){
    return (21*den-1295400ULL*(i+1))/80000;
}
Buf encode_answer(Answer& a,Vec& residual){
    std::vector<uint8_t> width(N);
    std::vector<size_t> start(N+1);
    residual.resize(N*D);
    split_jobs(N,[&](size_t lo,size_t hi,size_t){
        for(size_t i=lo;i<hi;++i){
            auto r=a.row(i); U s=unit(r[0],i);
            assert(U(r[0])>=(U(1)<<KWEIGHT)&&s);
            U largest=1;P energy=0;
            for(int j=1;j<=D;++j){
                int64_t x=r[j];
                U mag=(U(std::abs(x))+s/2)/s;
                largest=std::max(largest,mag);
                r[j]=x<0?-int64_t(mag):int64_t(mag);
                int64_t v=x-r[j]*int64_t(s);
                energy+=P(Wide(v)*v);
                residual[i*D+j-1]=scalar(v);
            }
            assert(energy<=64*P(s)*s);
            width[i]=65-__builtin_clzll(largest);a.energy[i]=energy;
        }
    },64);
    start[0]=4+SIDE*4;
    for(int i=0;i<N;++i){
        need(width[i]<=25);
        start[i+1]=start[i]+20+width[i]*(D/8);
    }
    Buf out(start.back());
    memcpy(out.data(),&a.length,4);memcpy(out.data()+4,a.side.data(),SIDE*4);
    split_jobs(N,[&](size_t lo,size_t hi,size_t){
        for(size_t i=lo;i<hi;++i){
            auto r=a.row(i);auto q=out.data()+start[i];
            memcpy(q,&a.centers[i],4);memcpy(q+4,r,6);memcpy(q+10,&a.energy[i],9);
            int b=width[i];q[19]=b;q+=20;
            U mask=(1ULL<<b)-1,s=unit(r[0],i);
            P left=0;int used=0;
            for(int j=1;j<=D;++j){
                left|=P(U(r[j])&mask)<<used;
                r[j]*=int64_t(s);
                used+=b;
                if(used>=64){memcpy(q,&left,8);q+=8;left>>=64;used-=64;}
            }
            assert(used==0&&q==out.data()+start[i+1]);
        }
    },64);
    return out;
}
void decode_answer(const PublicData&,const Buf& src,Answer& a){
    need(src.size()>=4+SIDE*4&&src.size()<=CLAIMSIZE);
    const uint8_t* q=src.data();const auto end=q+src.size();
    auto get=[&](int bytes){U v=0;memcpy(&v,q,bytes);q+=bytes;return v;};
    a.length=get(4);need(a.length>0&&a.length<=GAPSPAN);
    for(auto& x:a.side){x=int32_t(get(4));need(x>=0&&x<=3*MAXDOT);}
    std::vector<const uint8_t*> starts(N);
    for(int i=0;i<N;++i){
        need(end-q>=20);
        int32_t m=int32_t(get(4));need(m>=-MAXDOT&&m<=2*MAXDOT);a.centers[i]=m;
        auto r=a.row(i);r[0]=get(6);
        need(r[0]>=(1LL<<KWEIGHT)&&r[0]<=((i+1LL)<<KWEIGHT));
        U s=unit(r[0],i);need(s>=1);
        a.energy[i]=0;memcpy(&a.energy[i],q,9);q+=9;
        need(a.energy[i]<=64*P(s)*s);
        int b=int(get(1));need(2<=b&&b<=25&&end-q>=b*(D/8));
        starts[i]=q;q+=b*(D/8);
    }
    need(q==end);
    std::array<uint8_t,WORKERS> rejected{};
    split_jobs(N,[&](size_t lo,size_t hi,size_t id){
        for(size_t i=lo;i<hi;++i){
            auto r=a.row(i);U s=unit(r[0],i);
            const auto* ptr=starts[i];int b=ptr[-1];
            P left=0;int used=0;U maxabs=1;
            for(int j=1;j<=D;++j){
                if(used<b){U v;memcpy(&v,ptr,8);ptr+=8;left|=P(v)<<used;used+=64;}
                int64_t v=int64_t(U(left)<<(64-b))>>(64-b);
                left>>=b;used-=b;
                maxabs=std::max(maxabs,U(std::abs(v)));
                r[j]=v*int64_t(s);
            }
            if(used||b!=65-__builtin_clzll(maxabs)||maxabs*s>U(128*r[0])){
                rejected[id]=1;return;
            }
        }
    },64);
    for(auto x:rejected)need(!x);
}

// Reduce the row energy claims to a single multilinear residual evaluation.
// The row selector is independent of all row claims. Each quadratic is
// fixed before drawing the next coordinate. The final square root is sent.
template<bool proving>
P reduce_rows(const Answer& a,Vec* residual,Transcript& tx,Buf& prefix,Vec& alpha,Vec& beta){
    if constexpr(proving){prefix.clear();prefix.reserve(FOLDBYTES);}
    else need(prefix.size()==FOLDBYTES);
    Phase ph{prefix,tx};
    auto send=[&](P x){return ph.send<proving>(x);};
    Vec sel,u,v;
    for(int j=0;j<LOG_N;++j)sel.push_back(tx.draw(41,1));
    auto coeff=weights(sel);
    P claim=0;
    for(int i=0;i<N;++i)claim=plus(claim,times(coeff[i],a.energy[i]));
    P* row=nullptr;
    if constexpr(proving){need(residual&&residual->size()==N*D);row=residual->data();}
    size_t count=N*D;
    for(int bit=0;bit<LOG_N+8;++bit){
        count>>=1;
        P c=0,w=0;
        if constexpr(proving){
            if(bit<LOG_N){
                auto h=weights(sel,bit+1,LOG_N);
                Partial ps[WORKERS]{};
                split_jobs(count/D,[&](size_t lo,size_t hi,size_t id){
                    P val=0,lead=0;
                    for(size_t i=lo;i<hi;++i){
                        P e=0,l=0;
                        for(int j=0;j<D;++j){
                            auto off=i*D+j;P r=row[off],t=diff(row[off+count],r);
                            e=plus(e,times(r,r));l=plus(l,times(t,t));
                        }
                        val=plus(val,times(e,h[i]));lead=plus(lead,times(l,h[i]));
                    }
                    ps[id]={val,lead,0};
                },16);
                for(auto &p:ps){c=plus(c,p.a);w=plus(w,p.b);}
            }else{
                for(size_t i=0;i<count;++i){
                    P r=row[i],t=diff(row[i+count],r);
                    c=plus(c,times(r,r));w=plus(w,times(t,t));
                }
            }
        }
        c=send(c);w=send(w);
        P r=tx.draw(42);
        P end;
        if(bit<LOG_N){
            u.push_back(r);P z=sel[bit];
            end=plus(c,times(diff(claim,c),inverse(z)));
        }else{v.push_back(r);end=diff(claim,c);}
        claim=plus(interp(c,end,r),times(times(r,diff(r,1)),w));
        if constexpr(proving){
            split_jobs(count,[&](size_t lo,size_t hi,size_t){
                for(size_t i=lo;i<hi;++i)row[i]=interp(row[i],row[i+count],r);
            });
        }
    }
    P answer=send(proving?row[0]:0);
    need(times(answer,answer)==claim);
    alpha=weights(u);beta=weights(v);
    beta.insert(beta.begin(),tx.draw(43));
    if constexpr(proving)need(prefix.size()==FOLDBYTES);
    else need(ph.pos==FOLDBYTES);
    return answer;
}
