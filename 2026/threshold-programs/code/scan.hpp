// Exact word-level simulation of the parallel algorithm. C++20, clang or GCC.
// Direct indexed reads are for plaintext testing. See routing.hpp for the
// fixed-network option. Neither option uses encryption or constant-time C++.
#pragma once
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <vector>

namespace ts {
using Z = __int128_t;
using Id = std::uint32_t;
constexpr Id nil = std::numeric_limits<Id>::max();
inline Z apply(int a, Z c, Z x) { return a*x+c; }

struct Edge { int a; Z c; Id next; };
struct Step { Z t; Edge edge[2]; };
using Program = std::vector<Step>;

// next is the first instruction not yet executed. The summary carries
// its threshold, which avoids a second indirect read at each doubling.
struct Jump { Z c, threshold; Id next; int a; bool open; };
inline Z eval(const Jump& p, Z x) { return apply(p.a,p.c,x); }
inline Jump concat(const Jump& p, const Jump& q) {
    return {eval(q,p.c),q.threshold,q.next,q.a*p.a,q.open};
}
// A left tie is t-1, a right tie is t. Gap zero is legal on both sides.
inline Z gap(Z x, Z t) { return x<t ? t-1-x : x-t; }
struct Result {
    Z last;
    std::vector<int> decisions;  // -1 for an instruction not visited
    std::uint64_t rows, phases, doublings, checked, lookups;
};

struct Direct {
    std::vector<Jump> gather(const std::vector<Jump>& p, const std::vector<Id>& loc) {
        std::vector<Jump> out(p.size());
        for (Id i=0;i<p.size();++i) out[i] = p[loc[i]==nil ? 0 : loc[i]];
        return out;
    }
    std::vector<unsigned char> scatter(const std::vector<unsigned char>& on,
                                       const std::vector<Id>& loc) {
        auto out = on; // every parent has its own row as left child
        for (Id i=0;i<on.size();++i) if (loc[i]!=nil) out[loc[i]] |= on[i];
        return out;
    }
};

// Purely diagnostic. Compare each realized summary with an independent
// serial walk from that row's center, checking all clearance invariants.
inline void audit(const Program& p, Id i, Z x, const Jump& v, Z d,
                  Z loss2, bool top, bool exact) {
    const Z z=eval(v,x);
    const Id start=i;
    while (i<v.next) {
        const auto& u=p[i];
        if (i!=start && !exact) assert(2*gap(x,u.t)>=3*d-loss2);
        const auto& b=u.edge[x>=u.t];
        x=apply(b.a,b.c,x);
        i=b.next;
    }
    assert(i==v.next && x==z);
    if (i==p.size()) { assert(!v.open); return; }
    assert(v.threshold==p[i].t);
    const Z r=gap(x,v.threshold);
    if (top) { assert(!v.open && r<=2*d); return; }
    if (v.open) {
        assert(r<=5*d);
        if (!exact) assert(2*r>=3*d-loss2);
    } else {
        assert(!exact && 2*r<=3*d+loss2);
    }
}

template<class Router>
Result scan(const Program& p, Z initial, unsigned w, Router& route, bool check=false) {
    if (w>80 || w==0 || p.empty() || p.size()>(1u<<24))
        throw std::invalid_argument("reference bounds");
    const Z U=Z(1)<<w; // each input has absolute value strictly less than U
    const Id n=Id(p.size());
    assert(-U<initial && initial<U);
    for (Id i=0;i<n;++i) {
        assert(-U<p[i].t && p[i].t<U);
        for (auto b:p[i].edge)
            assert(-1<=b.a && b.a<=1 && -U<b.c && b.c<U && i<b.next && b.next<=n);
    }
    const unsigned L=std::bit_width(n-1), M=std::max(2u,L);
    const Id G=5*M+1, width=2*G;
    const std::uint64_t size=1+std::uint64_t(n-1)*width;
    if (size>=nil) throw std::length_error("too many rows");
    const Id N=Id(size);
    // Row zero is the actual input at instruction zero. Other rows are
    // (instruction, side, offset), only for instructions strictly after it.
    auto index=[&](Id i, bool b, Id k)->Id {
        assert(i>0 && i<n && k<G);
        return 1+(i-1)*width+Id(b)*G+k;
    };
    auto pc=[&](Id r)->Id { return !r ? 0 : 1+(r-1)/width; };
    auto side=[&](Id r)->bool { return !r ? initial>=p[0].t : ((r-1)/G)%2; };
    auto parent=[&](Id r)->Id {
        return !r ? 0 : index(pc(r),side(r),((r-1)%G)/2);
    };
    auto center=[&](Id r, Z h)->Z {
        if (!r) return initial;
        const Id i=pc(r);
        const Z v=p[i].t, d=((r-1)%G)*h, R=Z(i+1)*U;
        return std::clamp(side(r) ? v+d : v-1-d, -R, R);
    };
    Z h=2;
    while (M*h<Z(n+2)*U) h*=2;
    std::vector<Jump> a(N), b(N);
    std::vector<Z> starts(N);
    std::vector<std::vector<Id>> links;
    Result out{0,{},N,0,L,0,0};
    // Base summaries execute just the first instruction.
    for (Id r=0;r<N;++r) {
        const auto e=p[pc(r)].edge[side(r)];
        a[r]={e.c, e.next<n ? p[e.next].t : 0, e.next, e.a, false};
        if (check) {
            audit(p,pc(r),center(r,h),a[r],M*h,0,true,false);
            ++out.checked;
        }
    }
    // All loops over rows in a layer are parallel. h is a public power of two.
    while (h>1) {
        ++out.phases;
        h/=2;
        const Z D=M*h;
        for (Id r=0;r<N;++r) {
            starts[r]=center(r,h);
            Jump v=a[parent(r)];
            v.open=v.next<n && (h==1 || 2*gap(eval(v,starts[r]),v.threshold)>3*D);
            b[r]=v;
            if (check) {
                audit(p,pc(r),starts[r],v,D,0,false,h==1);
                ++out.checked;
            }
        }
        a.swap(b);
        for (unsigned l=0;l<L;++l) {
            auto& loc=links.emplace_back(N,nil);
            for (Id r=0;r<N;++r) if (a[r].open) {
                Z x=eval(a[r],starts[r]), t=a[r].threshold;
                Z k=(gap(x,t)+h/2)/h;
                assert(k<G);
                loc[r]=index(a[r].next,x>=t,Id(k));
                ++out.lookups;
            }
            auto rhs=route.gather(a,loc);
            for (Id r=0;r<N;++r) {
                b[r]=a[r].open ? concat(a[r],rhs[r]) : a[r];
                if (check) {
                    audit(p,pc(r),starts[r],b[r],D,Z(l+1)*h,false,h==1);
                    ++out.checked;
                }
            }
            a.swap(b);
        }
        if (check) for (const auto& v:a) {
            assert(!v.open && (h!=1 || v.next==n));
        }
    }
    assert(!a[0].open && a[0].next==n);
    out.last=eval(a[0],initial);
    // Reverse the computation DAG. Each selected base row is an actual
    // instruction/side. One OR reduction per layer handles shared children.
    std::vector<unsigned char> on(N);
    on[0]=1;
    for (std::uint64_t s=0;s<out.phases;++s) {
        for (unsigned l=0;l<L;++l) {
            on=route.scatter(on,links.back());
            links.pop_back();
        }
        std::vector<unsigned char> prev(N);
        for (Id r=0;r<N;++r) prev[parent(r)] |= on[r];
        on.swap(prev);
    }
    out.decisions.assign(n,-1);
    for (Id r=0;r<N;++r) if (on[r]) {
        assert(out.decisions[pc(r)]==-1);
        out.decisions[pc(r)]=side(r);
    }
    return out;
}

inline Program translations(const std::vector<Z>& t,const std::vector<Z>& delta) {
    assert(t.size()==delta.size());
    Program p;
    for (Id i=0;i<t.size();++i)
        p.push_back({t[i],{{1,0,i+1},{1,delta[i],i+1}}});
    return p;
}
}  // namespace ts
