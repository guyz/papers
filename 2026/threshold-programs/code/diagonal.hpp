// Parallelize along both precision and instruction-block size. This is a
// word-level reference with direct gathers and an explicit path DAG.
#pragma once
#include "scan.hpp"
#include <utility>

namespace ts {
namespace diagonals {
struct Paths {
    Id n;
    std::vector<std::pair<Id,Id>> cat;
    Id join(Id a,Id b) {
        if (a==nil) return b;
        if (b==nil) return a;
        if (cat.size()+n>=nil) throw std::length_error("too many path nodes");
        cat.emplace_back(a,b);
        return n+Id(cat.size())-1;
    }
    std::vector<int> extract(Id path) const {
        // A serial simulation of OR propagation in reverse topological order.
        std::vector<unsigned char> used(n+cat.size());
        used[path]=1;
        for (std::size_t j=cat.size();j-->0;) if (used[n+j]) {
            auto [a,b]=cat[j];
            used[a]=used[b]=1;
        }
        std::vector<int> outcome(n,-1);
        for (Id j=0;j<n;++j) if (used[j]) {
            assert(outcome[j/2]==-1);
            outcome[j/2]=int(j%2);
        }
        outcome.resize(n/2);
        return outcome;
    }
};
struct Segment {
    Z c;
    int a;
    Id path;
};
inline Segment compose(const Segment& u, const Segment& v, Paths& log) {
    return {apply(v.a,v.c,u.c),u.a*v.a,log.join(u.path,v.path)};
}
struct Entry {
    Segment full;
    Segment prefix;    // part before the last coarser record
    Id tail;           // coarser row in the SAME block, on exit
    Id end;            // first unprocessed instruction
};
inline Z at(const Segment& f,Z x) { return apply(f.a,f.c,x); }
constexpr Segment unit={0,1,nil};

inline void audit_entry(const Program& p,Id i,Z x,Id limit,const Entry& e,
                        unsigned l,Z h,Z d,bool top) {
    const Z target=at(e.full,x);
    Id start=i;
    while (i<e.end) {
        assert(i<limit);
        auto t=p[i].t;
        if (i!=start && h!=1) assert(2*gap(x,t)>=3*d-Z(l)*h);
        auto branch=p[i].edge[x>=t];
        x=apply(branch.a,branch.c,x);
        i=branch.next;
    }
    assert(x==target && i==e.end);
    if (i<limit) {
        assert(h!=1);
        assert(2*gap(x,p[i].t)<=3*d+Z(l)*h);
    } else if (!top) {
        assert(e.tail!=nil);
    }
}
}  // namespace diagonals

// Keep only the full-block maps for repeated final-state queries.
struct SavedRow { Z c; int a; Id end; };
using SavedRoots=std::vector<std::vector<SavedRow>>;

inline Result diagonal(const Program& p,Z initial,unsigned w,bool check=false,
                       SavedRoots* save=nullptr) {
    using namespace diagonals;
    if (w>80 || w==0 || p.empty() || p.size()>(1u<<24))
        throw std::invalid_argument("reference bounds");
    const Z U=Z(1)<<w;
    const Id n=Id(p.size());
    assert(-U<initial && initial<U);
    for (Id i=0;i<n;++i) {
        assert(-U<p[i].t && p[i].t<U);
        for (auto b:p[i].edge)
            assert(-1<=b.a && b.a<=1 && -U<b.c && b.c<U && i<b.next && b.next<=n);
    }
    const unsigned L=std::bit_width(n-1), M=std::max(2u,L);
    const Id G=5*M+1, width=2*G;
    const std::uint64_t count=1+std::uint64_t(n-1)*width;
    if (count>=nil) throw std::length_error("too many rows");
    const Id N=Id(count);
    auto id=[&](Id i,bool side,Id k) {
        assert(i>0 && i<n && k<G);
        return 1+(i-1)*width+Id(side)*G+k;
    };
    auto pc=[&](Id r)->Id { return !r ? 0 : 1+(r-1)/width; };
    auto side=[&](Id r)->bool { return !r ? initial>=p[0].t : ((r-1)/G)%2; };
    auto coarse=[&](Id r)->Id { return !r ? 0 : id(pc(r),side(r),((r-1)%G)/2); };
    auto center=[&](Id r,Z h)->Z {
        if (!r) return initial;
        Id i=pc(r);
        Z t=p[i].t, g=((r-1)%G)*h, R=Z(i+1)*U;
        return std::clamp(side(r) ? t+g : t-1-g, -R, R);
    };
    unsigned S=1;
    while ((Z(M)<<S)<Z(n+2)*U) ++S;
    Paths log{2*n,{}};
    Result out{0,{},N,S,L,0,0};
    std::vector<std::vector<Entry>> table(L+1,std::vector<Entry>(N));
    std::vector<Entry> curr(N);
    // At wave s+l, (s,l) reads only (s-1,l) and (s,l-1).
    // Descending l reuses the previous wave's storage in this simulator.
    for (unsigned wave=0;wave<=L+S;++wave) {
        for (int level=int(std::min(L,wave));level>=0;--level) {
            const unsigned l=unsigned(level), s=wave-l;
            if (s>S) break;
            const Z h=Z(1)<<(S-s), D=M*h;
            for (Id r=0;r<N;++r) {
                const Id i=pc(r);
                const Id hi=std::min(n,((i>>l)+1)<<l);
                const Z x=center(r,h);
                Entry& v=curr[r];
                if (s==0 || l==0) {
                    // At the coarsest precision or a singleton, do one step.
                    bool bit=side(r);
                    auto e=p[i].edge[bit];
                    v={{e.c,e.a,2*i+Id(bit)},unit,coarse(r),e.next};
                } else {
                    const Entry& left=table[l-1][r];
                    v=left;
                    Id mid=hi;
                    // For a truncated last block, the true midpoint may
                    // exceed n. A jump to n finishes both children.
                    if (((i>>(l-1))&1)==0) mid=((i>>l)<<l)+(1u<<(l-1));
                    if (mid<=left.end && left.end<hi) {
                        // Extend the LAST coarse record across the midpoint.
                        const Entry& ext=table[l][left.tail];
                        ++out.lookups;
                        assert(ext.end>=mid);
                        v.full=compose(left.prefix,ext.full,log);
                        v.end=ext.end;
                        if (v.end<hi) {
                            Id j=v.end;
                            Z y=at(v.full,x), t=p[j].t, g=gap(y,t);
                            if (h==1 || 2*g>3*D) {
                                // The rest is entirely inside the right child.
                                Id q=id(j,y>=t,Id((g+h/2)/h));
                                const Entry& right=table[l-1][q];
                                ++out.lookups;
                                if (right.end>=hi) {
                                    v.prefix=compose(v.full,right.prefix,log);
                                    v.tail=right.tail;
                                }
                                v.full=compose(v.full,right.full,log);
                                v.end=right.end;
                            }
                        }
                    }
                }
                if (check) {
                    audit_entry(p,i,x,hi,v,l,h,D,s==0);
                    if (s!=0 && v.end>=hi) {
                        const Entry& tail=table[l][v.tail];
                        Z y=at(v.prefix,x), z=center(v.tail,2*h);
                        assert(2*(y>z ? y-z : z-y)<=Z(l+2)*h);
                        assert(pc(v.tail)>=i && pc(v.tail)<hi);
                        assert((y>=p[pc(v.tail)].t)==side(v.tail));
                        assert(tail.end==v.end && v.full.a==v.prefix.a*tail.full.a);
                        assert(at(tail.full,v.prefix.c)==v.full.c);
                    }
                    ++out.checked;
                }
            }
            if (save && l==L) {
                assert(save->size()==s);
                auto& block=save->emplace_back(N);
                for (Id r=0;r<N;++r)
                    block[r]={curr[r].full.c,curr[r].full.a,curr[r].end};
            }
            table[l].swap(curr);
        }
    }
    const auto& root=table[L][0];
    assert(root.end==n);
    out.last=at(root.full,initial);
    out.decisions=log.extract(root.full.path);
    return out;
}
}  // namespace ts
