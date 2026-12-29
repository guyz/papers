// A header pass determines the exact byte interval for each row. Workers
// then pack or unpack independent intervals without a shared bit cursor.
Buf encode_answer(const Answer& a){
    std::vector<uint8_t> width(N);
    std::vector<size_t> start(N+1);
    split_jobs(N,[&](size_t lo,size_t hi,size_t){
        for(size_t i=lo;i<hi;++i){
            auto row=a.row(i);
            U maximum=1;
            for(int l=1;l<H;++l)maximum=std::max(maximum,U(std::abs(row[l])));
            width[i]=65-__builtin_clzll(maximum);
        }
    },64);
    start[0]=4+SIDE*4;
    for(int i=0;i<N;i++){
        need(width[i]<=54);
        start[i+1]=start[i]+11+width[i]*(D/8);
    }
    Buf out(start.back());
    memcpy(out.data(),&a.length,4);
    if constexpr(SIDE>0)memcpy(out.data()+4,a.side.data(),SIDE*4);
    split_jobs(N,[&](size_t lo,size_t hi,size_t){
        for(size_t i=lo;i<hi;i++){
            uint8_t* q=out.data()+start[i];
            auto row=a.row(i);
            memcpy(q,&a.centers[i],4);
            memcpy(q+4,row,6);
            int b=width[i];
            q[10]=b;q+=11;
            U mask=(1ULL<<b)-1;
            P left=0;int used=0;
            for(int l=1;l<H;++l){
                left|=P(U(row[l])&mask)<<used;
                used+=b;
                if(used>=64){memcpy(q,&left,8);q+=8;left>>=64;used-=64;}
            }
            assert(used==0&&q==out.data()+start[i+1]);
        }
    },64);
    return out;
}
void decode_answer(const PublicData& p,const Buf& src,Answer& a){
    need(src.size()>=4+SIDE*4&&src.size()<=CLAIMSIZE);
    const uint8_t* q=src.data();const auto end=q+src.size();
    auto get=[&](int bytes){U v=0;memcpy(&v,q,bytes);q+=bytes;return v;};
    a.length=get(4);need(a.length>0&&a.length<=GAPSPAN);
    for(auto& x:a.side){x=int32_t(get(4));need(x>=0&&x<=3*MAXDOT);}
    std::vector<const uint8_t*> starts(N);
    for(int i=0;i<N;++i){
        need(end-q>=11);
        int32_t m=int32_t(get(4));need(m>=-MAXDOT&&m<=2*MAXDOT);a.centers[i]=m;
        auto r=a.row(i);r[0]=get(6);
        need(r[0]>=p.minDen[i]&&r[0]<=((i+1LL)<<KWEIGHT));
        int b=int(get(1));need(2<=b&&b<=54&&end-q>=b*(D/8));
        starts[i]=q;q+=b*(D/8);
    }
    need(q==end);
    // A worker records rejection locally. No exception crosses a dispatch boundary.
    std::array<uint8_t,WORKERS> rejected{};
    split_jobs(N,[&](size_t lo,size_t hi,size_t id){
        for(size_t i=lo;i<hi;++i){
            auto r=a.row(i);
            const auto* srcRow=starts[i];int b=srcRow[-1];
            P left=0;int used=0;U maxabs=1;
            for(int l=1;l<H;++l){
                if(used<b){
                    U v;memcpy(&v,srcRow,8);srcRow+=8;
                    left|=P(v)<<used;used+=64;
                }
                r[l]=int64_t(U(left)<<(64-b))>>(64-b);
                left>>=b;used-=b;
                maxabs=std::max(maxabs,U(std::abs(r[l])));
            }
            if(used!=0||b!=65-__builtin_clzll(maxabs)||maxabs>U(127*r[0])){
                rejected[id]=1;return;
            }
        }
    },64);
    for(auto x:rejected)need(!x);
}
