// Fixed-network realization of a single parallel gather and its Boolean
// transpose. This simulates wires in cleartext. A circuit uses conditional
// swaps at every comparator and multiplexers at every conditional assignment.
#pragma once
#include "scan.hpp"
#include <utility>

namespace ts {
struct Network {
    std::uint64_t pairs=0;
    struct Wire {
        std::uint64_t key=UINT64_MAX;
        Jump value{};
        bool data=true, active=false;
    };
    struct Switch { Id a,b; bool flip; };

    // Sources precede requests with the same address. Extra wires sort last.
    std::vector<Switch> sort(std::vector<Wire>& v) {
        std::vector<Switch> back;
        const auto n=v.size();
        for (std::size_t k=2;k<=n;k*=2) {
            for (std::size_t d=k/2;d>0;d/=2) {
                for (Id i=0;i<n;++i) {
                    Id j=i^d;
                    if (i<j) {
                        bool flip=(i&k) ? v[i].key<v[j].key : v[i].key>v[j].key;
                        back.push_back({i,j,flip});
                        if (flip) std::swap(v[i],v[j]);
                    }
                }
            }
        }
        pairs+=back.size();
        return back;
    }
    static void undo(std::vector<Wire>& v, const std::vector<Switch>& back) {
        for (auto it=back.rbegin();it!=back.rend();++it)
            if (it->flip) std::swap(v[it->a],v[it->b]);
    }
    static std::vector<Wire> init(const std::vector<Id>& loc) {
        const auto n=loc.size();
        std::vector<Wire> v(std::bit_ceil(2*n));
        for (Id i=0;i<n;++i) {
            v[i].key=2ULL*i;
            v[n+i].key=2ULL*(loc[i]==nil ? 0 : loc[i])+1;
            v[n+i].data=false;
        }
        return v;
    }
    std::vector<Jump> gather(const std::vector<Jump>& p, const std::vector<Id>& loc) {
        auto v=init(loc);
        for (Id i=0;i<p.size();++i) v[i].value=p[i];
        auto back=sort(v);
        // Doubling prefix scan. The descending serial order only emulates
        // reading all sources before any writes in each parallel layer.
        for (Id d=1;d<v.size();d*=2) {
            for (Id i=Id(v.size());i-->d;) {
                if (!v[i].data) v[i].value=v[i-d].value;
                v[i].data |= v[i-d].data;
            }
        }
        undo(v,back);
        std::vector<Jump> out(p.size());
        for (Id i=0;i<p.size();++i) out[i]=v[p.size()+i].value;
        return out;
    }
    std::vector<unsigned char> scatter(const std::vector<unsigned char>& on,
                                       const std::vector<Id>& loc) {
        auto v=init(loc);
        for (Id i=0;i<on.size();++i) v[on.size()+i].active=on[i] && loc[i]!=nil;
        auto back=sort(v);
        // Segmented suffix OR, with a new segment at every source.
        // data tells whether the current block contains any source.
        for (Id d=1;d<v.size();d*=2) {
            for (Id i=0;i+d<v.size();++i) {
                // We want the OR of the requests up to the next data wire.
                // First compute it for runs of request wires only.
                if (!v[i].data) v[i].active |= v[i+d].active;
                v[i].data |= v[i+d].data;
            }
        }
        // Keys have retained the original wire type. Ignore the next
        // record if it is a source, padding wires have a reserved key.
        for (Id i=0;i+1<v.size();++i)
            if (!(v[i].key&1)) v[i].active=v[i+1].active;
        undo(v,back);
        auto out=on;
        for (Id i=0;i<on.size();++i) out[i]|=v[i].active;
        return out;
    }
};
}  // namespace ts
