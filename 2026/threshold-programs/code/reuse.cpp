#include "diagonal.hpp"
#include <iostream>
#include <random>

using namespace ts;

struct ProgramIndex {
    SavedRoots roots;
    std::vector<Z> threshold;
    unsigned w;
    Id G;
    ProgramIndex(Program p, unsigned width) : w(width) {
        // Supply a dummy instruction 0, so the true first instruction
        // has the full grid of the other instructions in diagonal.hpp.
        for (auto& step:p) for (auto& edge:step.edge) ++edge.next;
        p.insert(p.begin(),Step{0,{{1,0,1},{1,0,1}}});
        for (const auto& v:p) threshold.push_back(v.t);
        G=5*std::max<unsigned>(2u,std::bit_width(Id(p.size()-1)))+1;
        diagonal(p,0,w,false,&roots);
    }
    std::pair<Z,unsigned> query(Z x) const {
        assert(-(Z(1)<<w)<x && x<(Z(1)<<w));
        Id i=1;
        Z h=Z(1)<<(roots.size()-1);
        unsigned reads=0;
        for (const auto& block:roots) {
            if (i==threshold.size()) break;
            const Z t=threshold[i], k=(gap(x,t)+h/2)/h;
            assert(0<=k && k<G);
            Id r=1+(2*(i-1)+Id(x>=t))*G+Id(k);
            auto& v=block[r];
            x=apply(v.a,v.c,x);
            i=v.end;
            h/=2;
            ++reads;
        }
        assert(i==threshold.size());
        return {x,reads};
    }
    std::size_t entries() const { return roots.size()*roots[0].size(); }
};

int main() {
    std::vector<Z> t,d;
    for (int j=20;j>0;--j) { t.push_back(Z(1)<<j); d.push_back(-(Z(1)<<j)); }
    ProgramIndex bits(translations(t,d),21);
    unsigned largest=0;
    for (Id x=0;x<(1u<<21);++x) {
        auto [y,count]=bits.query(x);
        assert(y==x%2);
        largest=std::max(largest,count);
    }
    std::cout<<"binary digits starts="<<(1u<<21)<<" root_rows="<<bits.entries()
             <<" levels="<<bits.roots.size()<<" max_reads="<<largest<<" PASS\n";

    std::mt19937_64 gen(127865);
    for (unsigned w : {6u,64u}) {
        int programs=w==6?64:3;
        unsigned tested=0, limit=0;
        auto sample=[&]() {
            Z x=Z(gen())&((Z(1)<<w)-1);
            return (gen()&1) ? -x : x;
        };
        largest=0;
        for (int z=0;z<programs;++z) {
            Id n=w==6 ? 1+Id(gen()%40) : 255;
            Program p;
            for (Id i=0;i<n;++i) {
                Step v{sample(),{{1,0,i+1},{1,sample(),i+1}}};
                if (z%2) for (auto& b:v.edge) {
                    b.a=int(gen()%3)-1;
                    b.c=sample();
                    if (gen()%4==0) b.next=i+1+Id(gen()%(n-i));
                }
                p.push_back(v);
            }
            ProgramIndex data(p,w);
            limit=std::max(limit,unsigned(data.roots.size()));
            for (int k=0;k<(w==6?127:10000);++k) {
                Z x=w==6 ? Z(k-63) : sample();
                auto [y,count]=data.query(x);
                largest=std::max(largest,count);
                for (Id i=0;i<n;) {
                    const auto& e=p[i].edge[x>=p[i].t];
                    x=x*e.a+e.c;
                    i=e.next;
                }
                assert(x==y);
                ++tested;
            }
        }
        std::cout<<"w="<<w<<" programs="<<programs<<" starts="<<tested
                 <<" max_levels="<<limit<<" max_reads="<<largest<<" PASS\n";
    }
}
