// Exact plaintext simulation of the constant-cell construction. C++20.
// Each block at a given wave reads only earlier waves. The executable
// checks neighborhood endpoints, certificate coverage, extensions, and
// the full path returned by the index against a serial execution.
// Build with assertions enabled, e.g. c++ -std=c++20 -O3 cells.cpp -o cells
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
#include <utility>
#include <vector>

using Z=__int128_t;
using Id=std::uint32_t;
constexpr int C=40;
struct Edge { int a; Z c; int j; };
struct Step { Z t; Edge b[2]; };
using Program=std::vector<Step>;
Z gap(Z x,Z t) { return x<t ? t-1-x : x-t; }

struct Interval {
    Z l=1,r=0;
    bool valid() const { return l<=r; }
    bool has(Z x) const { return l<=x && x<=r; }
    Interval meet(Interval s) const {
        return {std::max(l,s.l),std::min(r,s.r)};
    }
    bool intersects(Interval s) const { return meet(s).valid(); }
};
struct Path {
    Z c=0;
    int a=1, end=0;
    Id id=0;
    Z eval(Z x) const { return a*x+c; }
    Interval image(Interval s) const {
        const Z l=eval(s.l),r=eval(s.r);
        return {std::min(l,r),std::max(l,r)};
    }
    Interval pre(Interval s,Interval goal) const {
        if (!a) return goal.has(c) ? s : Interval{};
        if (a>0) return s.meet({goal.l-c,goal.r-c});
        return s.meet({c-goal.r,c-goal.l});
    }
};
struct Cert { Path full,prefix; Z z=0; Interval support; };
struct Pair {
    std::array<Cert,2> v;
    void put(Cert a,Interval x) {
        if (!a.support.valid()) return;
        bool left=a.support.l==x.l;
        assert(left || a.support.r==x.r);
        auto& old=v[left ? 0 : 1];
        if (!old.support.valid() || (left ? a.support.r>old.support.r :
            a.support.l<old.support.l)) old=a;
    }
    const Cert* pick(Z x) const {
        for (auto& a:v) if (a.support.has(x)) return &a;
        return nullptr;
    }
};
struct Row {
    Pair exit,stop,extend;
    const Cert& get(Z x,bool extension=false) const {
        if (auto* e=exit.pick(x)) return *e;
        auto* r=(extension?extend:stop).pick(x);
        assert(r);
        return *r;
    }
};
using Table=std::vector<Row>;
struct Counts {
    std::uint64_t rows=0,certs=0,joins=0,probes=0,stop=0,exits=0,
                  extend=0,split=0,queries=0,programs=0,partial=0;
} stats;

struct Solver {
    Program p;
    int n,H,S=0;
    Z U;
    std::vector<std::pair<Id,Id>> dag;
    std::vector<Table> roots;
    explicit Solver(Program pr,int w)
        :p(std::move(pr)),n(int(p.size())),H(std::bit_width(unsigned(n-1))),U(Z(1)<<w) {
        assert(n>0 && n<=4096 && w>=1 && w<=80);
        for(int i=0;i<n;++i) {
            assert(-U<p[i].t && p[i].t<U);
            for (auto e:p[i].b)
                assert(-1<=e.a && e.a<=1 && -U<e.c && e.c<U && i<e.j && e.j<=n);
        }
        while ((Z(1)<<S)<(n+2)*U) ++S;
        build(); ++stats.programs;
    }
    Id cat(Id a,Id b) {
        if (!a || !b) return a+b;
        assert(dag.size()+2*n+1<std::numeric_limits<Id>::max());
        dag.emplace_back(a,b);
        return Id(dag.size()+2*n);
    }
    Path compose(Path a,Path b) { return {b.eval(a.c),b.a*a.a,b.end,cat(a.id,b.id)}; }
    void unpack(Id id,std::vector<int>& tr) const {
        if (id<=2u*n) {
            assert(id && tr[(id-1)/2]<0);
            tr[(id-1)/2]=int((id-1)%2);
        } else {
            auto [a,b]=dag.at(id-2*n-1);
            unpack(a,tr); unpack(b,tr);
        }
    }
    Interval domain(int i) const { return {-(i+1)*U,(i+1)*U}; }
    int row(int i,Z x,Z h) const {
        assert(domain(i).has(x));
        Z g=gap(x,p[i].t);
        assert(g/h<C);
        return (2*i+int(x>=p[i].t))*C+int(g/h);
    }
    Interval cell(int i,int b,int k,Z h) const {
        Z t=p[i].t;
        return domain(i).meet(b ? Interval{t+k*h,t+(k+1)*h-1} :
                                   Interval{t-(k+1)*h,t-k*h-1});
    }
    void validate(const Row& r,int i,int b,int hi,Interval X,Interval Xp,
                  Z h,const Table* coarse,const Row* left) {
        // Checking endpoints suffices for the path test, since the
        // image under any common prefix is an interval.
        auto replay=[&](const Path& path,Z x,bool force) {
            int q=i; Z y=x;
            while (q<path.end) {
                assert(q<hi);
                auto e=p[q].b[q==i && force ? b : int(y>=p[q].t)];
                y=e.a*y+e.c; q=e.j;
            }
            assert(q==path.end && y==path.eval(x));
        };
        auto covered=[&](Z x) {
            if (!X.has(x)) return;
            r.get(x);
            if (left && left->exit.pick(x)) {
                const auto& e=r.get(x,true);
                assert(e.full.end>=left->exit.pick(x)->full.end);
            }
        };
        covered(X.l); covered(X.r);
        for (const Pair* q:{&r.exit,&r.stop,&r.extend}) for (auto a:q->v) {
            if (!a.support.valid()) continue;
            ++stats.certs;
            if (a.support.l!=X.l || a.support.r!=X.r) ++stats.partial;
            for (Z x:{Xp.l,Xp.r}) replay(a.full,x,true);
            assert(a.full.end>i);
            for (Z x:{a.support.l,a.support.r}) {
                covered(x); covered(x-1); covered(x+1);
                if (q!=&r.exit) {
                    assert(a.full.end<hi);
                    assert(gap(a.full.eval(x),p[a.full.end].t)<=8*h);
                } else if (coarse) {
                    assert(a.full.end>=hi);
                    replay(a.prefix,x,false);
                    int k=a.prefix.end;
                    Z y=a.prefix.eval(x);
                    assert(y-a.z<=h && a.z-y<=h);
                    assert((y>=p[k].t)==(a.z>=p[k].t));
                    const auto* tail=coarse->at(row(k,a.z,2*h)).exit.pick(a.z);
                    assert(tail && tail->full.end==a.full.end);
                    assert(tail->full.eval(y)==a.full.eval(x));
                }
            }
        }
        if (left) for (auto a:left->exit.v) if (a.support.valid()) {
            covered(a.support.l); covered(a.support.r);
        }
    }

    Row join(int i,int b,Interval X,Interval Xp,int l,int hi,Z h,
             const Table* coarse,const Table* child,const Table* fine) {
        const int r=row(i,X.l,h);
        Row v{};
        auto stop=[&](Path f,bool extend) {
            Z t=p[f.end].t;
            Cert c{f,{},0,f.pre(X,{t-1-8*h,t+8*h})};
            v.stop.put(c,X);
            if (extend) v.extend.put(c,X);
        };
        auto exit=[&](Path full,Path A,Z z) {
            Interval support=coarse ? A.pre(X,{z-h,z+h}) : X;
            assert(support.valid());
            v.exit.put({full,A,z,support},X);
        };
        if (!l || !coarse) {
            Edge e=p[i].b[b];
            Path f{e.c,e.a,e.j,Id(1+2*i+b)};
            if (f.end<hi) stop(f,true);
            else exit(f,{0,1,i,0},X.l);
            return v;
        }
        if ((i>>(l-1))&1) return child->at(r);
        const Row& old=child->at(r);
        v.stop=old.stop;
        for (auto a:old.exit.v) {
            if (!a.support.valid()) continue;
            ++stats.joins;
            const auto& ext=coarse->at(row(a.prefix.end,a.z,2*h)).get(a.z,true);
            Path f=compose(a.prefix,ext.full);
            int j=f.end;
            assert(j>=a.full.end);
            if (j>=hi) { exit(f,a.prefix,a.z); continue; }
            ++stats.extend;
            Z t=p[j].t;
            Interval T=f.image(X),Y=f.image(Xp);
            assert(std::max(gap(Y.l,t),gap(Y.r,t))<20*h);
            if (std::max(gap(T.l,t),gap(T.r,t))<=8*h) {
                stop(f,true); continue;
            }
            assert((Y.l>=t)==(Y.r>=t));
            if (fine) {
                // Take the earliest fine stop in address order.
                // All paths are prefixes of the same execution.
                Path first{}; first.end=hi;
                int lo=row(j,Y.l,h/2),up=row(j,Y.r,h/2);
                if (lo>up) std::swap(lo,up);
                assert(up-lo<11);
                for (int q=lo;q<=up;++q) {
                    Interval s=cell(j,int(Y.l>=t),q%C,h/2).meet(Y);
                    assert(s.valid()); ++stats.probes;
                    auto path=fine->at(q).get(s.l).full;
                    if (path.end<first.end) first=path;
                }
                if (first.end<hi) { ++stats.stop; stop(compose(f,first),true); continue; }
                ++stats.exits;
            }
            int lo=row(j,T.l,h),up=row(j,T.r,h);
            if (lo>up) std::swap(lo,up);
            assert(up-lo<2); if (lo!=up) ++stats.split;
            for (int q=lo;q<=up;++q) {
                const auto& right=child->at(q);
                for (auto e:right.exit.v) if (e.support.intersects(T))
                    exit(compose(f,e.full),compose(f,e.prefix),e.z);
                for (auto e:right.stop.v) if (e.support.intersects(T))
                    stop(compose(f,e.full),true);
            }
        }
        return v;
    }
    void build() {
        std::vector<std::vector<Table>> d(3,std::vector<Table>(H+1));
        for (int wave=0;wave<=S+2*H;++wave) for (int l=0;l<=H;++l) {
            int s=wave-2*l;
            if (s<0 || s>S) continue;
            Z h=Z(1)<<(S-s);
            auto* coarse=s>0 ? &d[(wave+2)%3][l] : nullptr;
            auto* child=l>0 ? &d[(wave+1)%3][l-1] : nullptr;
            auto* fine=l>0 && s<S ? &d[(wave+2)%3][l-1] : nullptr;
            auto& tab=d[wave%3][l];
            tab.clear(); tab.resize(2*C*n);
            for (int i=0;i<n;++i) for (int b=0;b<=1;++b) for(int k=0;k<C;++k) {
                Interval X=cell(i,b,k,h);
                if (!X.valid()) continue;
                Interval Xp=domain(i).meet({X.l-2*h,X.r+2*h});
                int hi=std::min(n,((i>>l)+1)<<l);
                int r=(2*i+b)*C+k;
                auto& v=tab[r];
                v=join(i,b,X,Xp,l,hi,h,coarse,child,fine);
                ++stats.rows;
                validate(v,i,b,hi,X,Xp,h,coarse,child ? &child->at(r) : nullptr);
            }
            if (l==H) roots.push_back(tab);
        }
        std::vector<Path> a(n*2*C),b(a.size());
        for (int r=0;r<n*2*C;++r) {
            Interval x=cell(r/(2*C),(r/C)%2,r%C,1);
            if (x.valid()) a[r]=roots.back()[r].get(x.l).full;
        }
        for (int l=0;l<H;++l) {
            for (int r=0;r<n*2*C;++r) {
                Interval x=cell(r/(2*C),(r/C)%2,r%C,1);
                b[r]=a[r];
                if (a[r].id && a[r].end<n) {
                    Id next=row(a[r].end,a[r].eval(x.l),1);
                    b[r]=compose(a[r],a[next]);
                }
            }
            a.swap(b);
        }
        exact=std::move(a);
    }
    std::vector<Path> exact;
    void check(Z input) const {
        std::vector<int> real(n,-1),trace(n,-1);
        Z y=input;
        for (int i=0;i<n;) {
            auto b=int(y>=p[i].t);
            real[i]=b;
            auto e=p[i].b[b];
            y=e.a*y+e.c; i=e.j;
        }
        int i=0;
        Z x=input;
        for (int s=0;s<=S && i<n;++s) {
            Z h=Z(1)<<(S-s);
            int r=row(i,x,h);
            Path path=h==1 ? exact[r] : roots[s][r].get(x).full;
            unpack(path.id,trace);
            i=path.end; x=path.eval(x);
        }
        assert(real==trace && x==y && i==n);
        ++stats.queries;
    }
};

void report() {
    std::cout<<"programs="<<stats.programs<<" queries="<<stats.queries
      <<" cells="<<stats.rows<<" certificates="<<stats.certs
      <<" partial="<<stats.partial<<" joins="<<stats.joins
      <<" right_stops="<<stats.extend<<" fine_probes="<<stats.probes
      <<" probe_stop="<<stats.stop<<" probe_exit="<<stats.exits
      <<" two_cells="<<stats.split<<" PASS\n"<<std::flush;
}

int main() {
    for (int k=0;k<729;++k) {
        int z=k;
        Program p;
        for (int i=0;i<3;++i) {
            int t=z%3-1,d=(z/3)%3-1; z/=9;
            p.push_back({t,{{1,0,i+1},{1,d,i+1}}});
        }
        Solver solve(p,1);
        for (int x=-1;x<=1;++x) solve.check(x);
    }
    report();
    std::mt19937_64 rng(0x91eb1472ULL);
    for (int run=0;run<450;++run) {
        int w=std::array<int,6>{3,5,8,16,32,64}[run%6];
        int n=3+int(rng()%20);
        Z U=Z(1)<<w;
        auto draw=[&](){Z v=Z(rng())&(U-1);return rng()%2 ? v : -v;};
        Program p;
        for (int i=0;i<n;++i) {
            Step op{draw(),{{1,0,i+1},{1,draw(),i+1}}};
            if (run%5>0) for(auto& e:op.b) {
                e.a=run%5==1 ? 1 : int(rng()%3)-1;
                e.c=draw();
                if (run%5>=3 && rng()%4==0) e.j=i+1+int(rng()%(n-i));
            }
            p.push_back(op);
        }
        Solver solve(p,w);
        if (w<=8) for (Z x=1-U;x<U;++x) solve.check(x);
        else {
            for (int j=0;j<100;++j) solve.check(draw());
            for (Z x:{1-U,U-1,p[0].t}) solve.check(x);
        }
        if ((run+1)%100==0) report();
    }
    for (int n:{31,32,33,63,64,65}) {
        Program p;
        for (int i=0;i<n;++i) {
            Z v=Z(1)<<(n-i-1);
            p.push_back({v,{{1,0,i+1},{1,-v,i+1}}});
        }
        Solver solve(p,n);
        for (int j=0;j<100;++j) solve.check(Z(rng())&((Z(1)<<n)-1));
    }
    report();
}
