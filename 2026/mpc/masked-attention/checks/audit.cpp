#define CORE_ONLY
#include "attention.cpp"
#include "reference.hpp"
#include <random>

Z to_gmp(P x){Z out;mpz_import(out.get_mpz_t(),1,1,sizeof(x),0,0,&x);return out;}
void test_field(){
    const Z prime=to_gmp(MOD);
    need(prime==(Z(1)<<127)-1);
    Vec border{0,1,2,MOD-1,MOD-2,MOD-3,MOD/2,MOD/2+1,(P(1)<<64)-1,
               P(1)<<64,(P(1)<<64)+1,(P(1)<<126)-1,(P(1)<<126)-2};
    auto test=[&](P a,P b){
        Z x=to_gmp(a),y=to_gmp(b);
        need(to_gmp(times(a,b))==(x*y)%prime);
        need(to_gmp(plus(a,b))==(x+y)%prime);
        need(to_gmp(diff(a,b))==(x-y+prime)%prime);
    };
    for(P a:border)for(P b:border)test(a,b);
    std::mt19937_64 g(290127); // Reproducible arithmetic test inputs only.
    for(int i=0;i<100000;++i){
        P a=((P(g())<<64)|g())%MOD,b=((P(g())<<64)|g())%MOD;
        test(a,b);if(i<1000&&a)need(times(a,inverse(a))==1);
    }
}
void exact(const PublicData& p,const Answer& a,const ProverOnly& privateData){
    // Independent scalar integer arithmetic in ordinary causal order.
    const auto& x=p.in;
    std::vector<unsigned char> seen(TOTAL);
    for(int i=0;i<N;++i){
        int64_t sums[H]{};
        for(int j=0;j<=i;++j){
            int score=0;
            for(int l=0;l<D;++l)score+=x.q[i*D+l]*x.k[j*D+l];
            int gap=a.centers[i]-score;need(gap>=0);
            if(i<HALF&&j==0)need(a.side[i]==gap);
            else{
                int pos=i<HALF?N*i+j-1:N*(N-1-i)+N-1-j;
                need(!seen[pos]++ && privateData.gap[pos]==gap);
            }
            int64_t w=p.weight(gap);
            for(int l=0;l<H;++l)sums[l]+=w*x.v[j*H+l];
        }
        for(int l=0;l<H;++l)need(sums[l]==a.row(i)[l]);
    }
    need(std::count(seen.begin(),seen.end(),1)==TOTAL);
    double worst=0;
    for(size_t i=0;i<p.tab.size();++i){
        double true_w=(1ULL<<KWEIGHT)*std::exp(-p.scale*double(i));
        worst=std::max(worst,std::abs(true_w-p.tab[i]));
    }
    need(worst<.51);
    Real ref(N*D);direct(p.pub,p.scale,ref,p.pub.v);
    double mx=0,rr=0;
    for(int i=0;i<N;++i)for(int l=0;l<D;++l){
        double out=double(a.row(i)[l+1])/a.row(i)[0];
        mx=std::max(mx,std::abs(out-ref[i*D+l]));
        rr=std::max(rr,std::abs(std::round(out*(1<<24))/(1<<24)-ref[i*D+l]));
    }
    need(rr<=(KWEIGHT==27?.0022:.0000155));
    printf("grid_error=%.10g real_error=%.10g rounded_error=%.10g scores=%d exact_sums=%d ",
           worst,mx,rr,N*(N+1)/2,N*H);
}
void audit(Input& a,double step){
    PublicData p(a,step);
    Packet pkt;Sender prover(pkt,true);Metrics t;
    prover.start(p,t);P coin=private_point();prover.respond(coin,t);
    Answer got;decode_answer(p,pkt.claim,got);
    need(got.centers==prover.a.centers&&got.side==prover.a.side&&got.sums==prover.a.sums);
    exact(p,got,prover.info);
    const auto before=score_calls.load();
    auto ok=[&]{return check(p,pkt,true,coin,t);};need(ok());
    int count=0;
    auto reject=[&]{need(!ok());++count;};
    for(Buf* buf:{&pkt.claim,&pkt.hist,&pkt.proof}){
        for(size_t i:{size_t(0),buf->size()/3,buf->size()/2,buf->size()-1}){
            (*buf)[i]^=1;reject();(*buf)[i]^=1;
        }
        auto v=buf->back();buf->pop_back();reject();buf->push_back(v);
        buf->push_back(0);reject();buf->pop_back();
    }
    auto old=pkt.claim;
    ++got.row(107)[12];pkt.claim=encode_answer(got);reject();--got.row(107)[12];
    ++got.centers[21];pkt.claim=encode_answer(got);reject();--got.centers[21];
    ++got.row(59)[0];pkt.claim=encode_answer(got);reject();--got.row(59)[0];
    ++got.side[222];pkt.claim=encode_answer(got);reject();--got.side[222];
    pkt.claim=old;
    P first;memcpy(&first,pkt.proof.data(),16);
    memcpy(pkt.proof.data(),&MOD,16);reject();memcpy(pkt.proof.data(),&first,16);
    coin^=1;reject();coin^=1;
    need(!check(p,pkt,false,0,t));++count;
    for(auto* m:{&a.q,&a.k,&a.v}){
        auto& v=(*m)[119];int save=v;v=v==127?126:v+1;
        PublicData changed(a,step);need(!check(changed,pkt,true,coin,t));++count;v=save;
    }
    need(ok());need(score_calls.load()==before);
    printf("verifier_score_calls=0 rejected=%d\n",count);fflush(stdout);
}
int main(int argc,char** argv){
    need(argc>=3);Input a(argv[1]);test_field();
    printf("input=%s GMP_pairs=100169 weight_bits=%d\n",argv[1],KWEIGHT);
    audit(a,std::atof(argv[2]));
    if(argc>3){
        for(int v=0;v<3;++v){
            for(int i=0;i<N;++i)for(int l=0;l<D;++l){
                a.q[i*D+l]=v?127:0;
                a.k[i*D+l]=v==2&&i%2?-127:a.q[i*D+l];
                a.v[i*H+l+1]=v==0?0:((i+l)%2?127:-127);
            }
            audit(a,v?1./128:1./65536);
        }
    }
}
