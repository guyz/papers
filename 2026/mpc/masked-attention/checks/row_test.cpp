// Compare the two implementations on random signed rows, changed bytes and
// truncated messages, including all row widths attainable at this length.
#ifdef PARALLEL_ROWS
#undef PARALLEL_ROWS
#endif
#define CORE_ONLY
#include "attention.cpp"
#include <random>
namespace parallel {
#include "parallel_rows.hpp"
}

template<class Read>
bool decode(Read read,const PublicData& p,const Buf& b,Answer& result){
    try{read(p,b,result);return true;}
    catch(const std::runtime_error&){return false;}
}
void same(const Answer& a,const Answer& b){
    need(a.centers==b.centers&&a.side==b.side&&a.sums==b.sums&&a.length==b.length);
}
int main(int argc,char** argv){
    need(argc==3);
    Input input(argv[1]);
    PublicData p(input,std::atof(argv[2]));
    std::mt19937_64 rng(734902);
    Answer a,x,y;
    a.length=1;
    for(auto& e:a.side)e=rng()%(3*MAXDOT+1);
    int maxWidth=0;
    for(int i=0;i<N;++i){
        auto r=a.row(i);r[0]=int64_t(i+1)<<KWEIGHT;
        a.centers[i]=int(rng()%(3*MAXDOT+1))-MAXDOT;
        U cap=127*r[0];
        int bits=65-__builtin_clzll(cap);
        int width=2+i%(bits-1);
        if(i==N-1)width=bits;
        maxWidth=std::max(maxWidth,width);
        int64_t limit=std::min(cap,U((1ULL<<(width-1))-1));
        for(int l=1;l<H;++l)r[l]=int64_t(rng()%(2*limit+1))-limit;
        r[1]=(i%2)?limit:-limit;
    }
    auto b=encode_answer(a);
    need(b==parallel::encode_answer(a));
    decode_answer(p,b,x);parallel::decode_answer(p,b,y);same(a,x);same(a,y);
    auto compare=[&](){
        bool valid=decode(decode_answer,p,b,x);
        need(valid==decode(parallel::decode_answer,p,b,y));
        if(valid)same(x,y);
        return valid;
    };
    int changed=0;
    for(int j=0;j<48;++j){
        size_t i=rng()%b.size();uint8_t mask=1u<<(rng()%8);
        b[i]^=mask;changed+=compare();b[i]^=mask;
    }
    for(int j=0;j<12;++j){
        if(!b.empty())b.resize(rng()%b.size());
        need(!compare());
    }
    printf("tokens=%d max_width=%d exact_bytes=1 roundtrip=1 changes=48 valid_encodings=%d truncated=12\n",
           N,maxWidth,changed);
}
