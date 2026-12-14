"""Small exact instances of the separation, query distribution, and contraction.

All pads for a given pair are keyed by the pair's coordinate *names*. We
materialize the coordinates used in this finite test, in a public order.
The test uses reproducibly sampled coins except for the exhaustive view test.
"""
from itertools import product
from functools import reduce, lru_cache
from operator import xor, and_
from collections import Counter
from random import Random
from verify import words, shifted, bits, subsets

rand = Random(530317)

def bitprod(it):
    return reduce(and_,it,1)

def add(it):
    return reduce(xor,it,0)

def times(a,b):
    result = 0
    while b:
        if b&1: result ^= a
        a <<= 1
        if a & 8: a ^= 0b1011
        b >>= 1
    return result

def prod(it):
    return reduce(times,it,1)

def privacy():
    # Additive shares, then b12, v12, b13, v13, b23, v23.
    # The third array uses a masked value from the first array as its old bit.
    views = []
    for target in (0,1):
        cs = [Counter() for m in range(3)]
        for a,b,r,t,u in product(range(2),repeat=5):
            c = a^b^target
            v = r^(a&b)
            q = [(a,r,t), (b,v,u), (c,t^(c&r),u^(c&v))]
            for m in range(3):
                cs[m][tuple(q[:m]+q[m+1:])] += 1
        views.append(cs)
    assert views[0] == views[1]
    print("Three-party pad reuse: exact equality for all three two-party views, 32 seeds/target")

@lru_cache(None)
def word_data(d,s):
    W = words(d,2)
    assert d+2 <= s
    W = frozenset(w+(0,)*(s-len(w)) for w in W)
    return W,tuple((miss,g,b) for miss,g,b in shifted(W,d) if miss)

class Example:
    def __init__(self, target):
        self.query = [dict() for _ in range(3)]
        self.decoded = [0]*8
        self.counts = Counter()
        for j in range(3):
            a,b=rand.randrange(2),rand.randrange(2)
            for i,bit in enumerate((a,b,a^b^((target>>j)&1))):
                for z in range(2):
                    self.query[i]['A',j,z] = bit ^ ((1^z) if i==0 else 0)
                r,t = rand.randrange(2),rand.randrange(2)
                for k,c in enumerate((r,t,1^r^t)):
                    self.query[k]['C',j,i] = c

    def val(self,i,seq):
        return bitprod(self.query[i][x] for x in seq)

    def pair(self,stage,i,k,old,l):
        tag=(stage,i,k,old,l)
        b=('b',tag)
        v=('v',tag)
        if b not in self.query[i]:
            pad=rand.getrandbits(1)
            self.query[i][b]=pad
            self.query[k][v]=pad^(self.val(i,old)&self.query[k][l])
        return b,v

    def run(self,z):
        # One-bit inner PIR, three blocks. The two shares of the linear
        # decoding factor at each observation are uniform, the third forced.
        self.A=Counter()
        for choice in product(range(9),repeat=3):
            names=[[],[],[]]
            for j,c in enumerate(choice):
                i,k=divmod(c,3)
                names[i].append(('A',j,(z>>j)&1))
                names[k].append(('C',j,i))
            self.first(0,tuple(names[0]),[(i,tuple(names[i])) for i in [1,2]],[])
        return add(v & bitprod(self.val(k,ls) for k,ls in coeffs)
                   for (i,coeffs),v in self.A.items())

    def first(self,i,G,rest,tails):
        if not rest:
            self.tail(i,G,tails,())
            return
        (k,U),*next_ = rest
        s=len(U)
        if s<=3:
            self.first(i,G,next_,tails+([(k,U)] if s else []))
            return
        self.counts['short_pass']+=1
        # Up to floor(s/2) old labels. Use an empty label for the unit.
        d=max(1,min(len(G),s//2))
        groups=[G[j::d] for j in range(d)]
        slots=[('group',k,s,g) for g in groups]
        for a,g in zip(slots,groups):
            self.query[i][a]=self.val(i,g)
        P=[[self.pair(('first',k,s),i,k,(a,),l) for a in slots] for l in U]
        W,D=word_data(d,s)
        for w in W:
            F=tuple(P[j][t-1][1] if t else U[j] for j,t in enumerate(w))
            self.first(k,F,next_,tails)
        for miss,g,pads in D:
            F=tuple(slots[t] for t in bits(g))+tuple(P[j][t][0] for j,t in pads)
            small=tuple(l for j,l in enumerate(U) if not (miss>>j)&1)
            self.first(i,F,[(k,small)]+next_,tails)

    def tail(self,i,G,tails,coeffs):
        if not tails:
            self.A[i,coeffs] ^= self.val(i,G)
            return
        (k,U),*more=tails
        if len(U)<3:
            self.tail(i,G,more,coeffs+((k,U),))
            return
        # A finite gap-one row on three incoming bits: R = product Z_i.
        # Here one or two groups of size 3 can remain. If there are two,
        # their six factors exhaust the original expression.
        if not G:
            self.tail(k,U,more,coeffs)
            return
        assert len(G)<=7 and all(len(x)<3 for _,x in more)
        coeffs+=tuple(more)
        self.counts['field_pass']+=1
        P=[[self.pair(('last',k),i,k,(g,),l) for l in U] for g in G]
        # k only needs v and its own incoming bits
        zeta=add((1^self.query[k][l])<<j for j,l in enumerate(U))
        V=prod(add(self.query[k][v]<<j for j,(_,v) in enumerate(row)) for row in P)
        self.A[k,coeffs] ^= times(prod([zeta]*(7-len(G))),V)&1
        # i uses b and old names. Do not read the incoming values on this side.
        for t in range(7):
            val=0
            for sub in subsets(t):
                Z=prod(add((self.query[i][b] ^ (self.query[i][g] & ((sub>>j)&1)))<<j
                           for j,(b,_) in enumerate(row)) for row,g in zip(P,G))
                val ^= times(prod([7^sub]*(7-len(G))),Z)&1
            T=tuple(U[q] for q in bits(t))
            self.A[i,coeffs+((k,T),)] ^= val

def run():
    counters=Counter()
    for x in range(8):
        instance=Example(x)
        for z in range(8):
            assert instance.run(z) == (x==z)
        counters+=instance.counts
    assert min(counters.values())>0
    print("Three-party retrieval: 8 targets x 8 database basis vectors, one coin sample per target")
    print("First passes:",counters['short_pass'],"field passes:",counters['field_pass'])

def forest():
    # Two substitution stages, including nonlinear branching and coincident
    # indices. Compare direct expansion to the upward recurrence in GF(8).
    def edge():
        return [(rand.randrange(3),rand.randrange(1,8)) for i in range(2)]
    for _ in range(100):
        layers=[(2,1),(2,1,1)]
        tables=[[[[edge() for a in range(3)] for j in range(k)] for k in layer] for layer in layers]
        last=[rand.randrange(2) for i in range(3)]
        root=(1,1)
        brute=[(root,1)]
        for level in tables:
            nxt=[]
            for names,c in brute:
                for item in product(*(t[a] for a,slot in zip(names,level) for t in slot)):
                    nxt.append((tuple(i for i,w in item),times(c,prod(w for i,w in item))))
            brute=nxt
        ans=add(c for row,c in brute if all(last[i] for i in row))
        maps=[last]*4
        for level in reversed(tables):
            nextmaps=[]
            pos=0
            for slot in level:
                nextmaps.append([prod(add(times(w,maps[pos+t][i]) for i,w in rule[a])
                                  for t,rule in enumerate(slot)) for a in range(3)])
                pos+=len(slot)
            maps=nextmaps
        assert prod(m[a] for m,a in zip(maps,root))==ans
    print("100 two-stage branching contractions with repeated names match full expansion in GF(8)")

if __name__ == '__main__':
    privacy()
    run()
    forest()
