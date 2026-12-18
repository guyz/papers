#include <array>
#include "scan.hpp"
#ifdef DIAGONAL
#include "diagonal.hpp"
#endif
#include <iostream>
#include <random>
#include <string>
#include <utility>
#ifdef ROUTED
#include "routing.hpp"
#endif
using namespace ts;
static std::mt19937_64 rng(0xd70c3dca01234567ULL);
static std::uint64_t cases=0, records=0, lookups=0;

template<class R>
Result test(const Program& p, Z x, unsigned w, R& route, bool audit=true) {
#ifdef DIAGONAL
    (void)route;
    auto r=diagonal(p,x,w,audit);
#else
    auto r=scan(p,x,w,route,audit);
#endif
    std::vector<int> bits(p.size(),-1);
    for (Id i=0;i<p.size();) {
        int b=(x>=p[i].t);
        bits[i]=b;
        const auto& e=p[i].edge[b];
        x=e.a*x+e.c;
        i=e.next;
    }
    if (r.last!=x || bits!=r.decisions) throw std::logic_error("wrong path");
    ++cases;
    records+=r.checked;
    lookups+=r.lookups;
    return r;
}

Z sample(unsigned w) {
    Z z=Z(rng())&((Z(1)<<w)-1);
    return (rng()&1) ? z : -z;
}
Program random_case(Id n, unsigned w, int mode, Z x) {
    Program p;
    Z U=Z(1)<<w;
    for (Id i=0;i<n;++i) {
        Z t=sample(w), d=sample(w);
        Step v{t,{{1,0,i+1},{1,d,i+1}}};
        if (mode==1) { // critical decisions within one of the true state
            v.t=std::clamp<Z>(x+int(rng()%3)-1,1-U,U-1);
            if (x>0 && d>0) v.edge[1].c=-d;
            if (x<0 && d<0) v.edge[1].c=-d;
        } else if (mode>=2) {
            for (auto& b:v.edge) {
                b.a=int(rng()%3)-1;
                b.c=sample(w);
                if (mode==3 && rng()%3==0)
                    b.next=i+1+Id(rng()%(n-i));
            }
        }
        p.push_back(v);
        const auto& b=v.edge[x>=v.t];
        x=b.a*x+b.c;
    }
    return p;
}
void report(const char* section) {
    std::cout<<section<<" cases="<<cases<<" audited_records="<<records
             <<" joined_records="<<lookups<<" PASS\n"<<std::flush;
    cases=records=lookups=0;
}
int main(int argc, char** argv) {
    Direct router;
    if (argc==2 && std::string(argv[1])=="long") {
        for (unsigned n:{127u,256u,1024u}) {
            for (int mode:{0,1,3}) {
                Z x=sample(64);
                auto p=random_case(n,64,mode,x);
                auto result=test(p,x,64,router,false);
                std::cout<<"n="<<n<<" mode="<<mode<<" rows="<<result.rows
                         <<" refinements="<<result.phases
#ifdef DIAGONAL
                         <<" construction_layers="<<result.doublings+result.phases+1
                         <<" forward_records="<<result.rows*(1+result.doublings)*(1+result.phases)<<"\n";
#else
                         <<" doubling_layers="
                         <<result.doublings*result.phases<<" forward_records="
                         <<result.rows*(1+result.phases*(result.doublings+1))<<"\n";
#endif
            }
        }
        report("64-bit full-path checks");
        return 0;
    }
#ifdef ROUTED
    Network net;
    for (unsigned n=1;n<=8;++n) for (int mode=0;mode<4;++mode) {
        Z x=sample(4);
        auto p=random_case(n,4,mode,x);
        test(p,x,4,net);
    }
    report("network");
    std::cout<<"network comparator pairs="<<net.pairs<<"\n";
    return 0;
#endif
    for (int n=1;n<=4;++n) {
        int count=3;
        for (int i=0;i<n;++i) count*=9;
        for (int k=0;k<count;++k) {
            int u=k;
            auto digit=[&](){ int d=u%3-1; u/=3; return d; };
            Z x=digit();
            std::vector<Z> t(n),d(n);
            for (int i=0;i<n;++i) { t[i]=digit(); d[i]=digit(); }
            test(translations(t,d),x,1,router);
        }
    }
    report("exhaustive {-1,0,1}, n=1..4");
    for (int iter=0;iter<1400;++iter) {
        auto w=std::array<unsigned,7>{2,3,4,8,16,32,64}[iter%7];
        Id n=1+Id(rng()%32);
        Z x=sample(w);
        auto p=random_case(n,w,iter%4,x);
        test(p,x,w,router);
    }
    report("random and near-tie");
    for (Id n:{2,3,5,8,16,31,32,33,63,64,65}) {
        Z hi=(Z(1)<<64)-1;
        for (int sign:{-1,1}) for (int d:{-1,0,1})
            test(translations(std::vector<Z>(n,sign*hi),std::vector<Z>(n,d*hi)),
                 sign*hi,64,router);
        for (int pattern=0;pattern<3;++pattern) {
            std::vector<Z> t,d;
            for (Id j=0;j<n && j<64;++j) {
                Z v=Z(1)<<(63-j);
                t.push_back(v); d.push_back(-v);
            }
            test(translations(t,d),pattern==0 ? 0 : hi/pattern,64,router);
        }
    }
    report("endpoints, overflow growth, binary digits");
}
