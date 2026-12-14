"""Exact algebra tests for the ordered product construction. Python 3.10+."""
from functools import lru_cache
from itertools import combinations, product
from random import Random
rng = Random(20261214)

def parity_add(a, x):
    if x in a:
        a.remove(x)
    else:
        a.add(x)

def bits(mask):
    while mask:
        i = mask & -mask
        yield i.bit_length()-1
        mask ^= i

def subsets(n):
    m = n
    while True:
        yield m
        if m == 0:
            return
        m = (m-1) & n

@lru_cache(None)
def words(d,h):
    """Explicit expansion of the ordered rule. 0 is u; i>0 is v_{q,i}."""
    if h == 0:
        return frozenset()
    if d == 1:
        n = 2*h-1
        # Independent Moebius inversion of the truth table of majority.
        return frozenset(tuple((m>>j)&1 for j in range(n))
                         for m in range(1,1<<n)
                         if sum(z.bit_count() >= h for z in subsets(m)) % 2)
    groups = (1,d-1) if d<4 else (d//2,d-d//2)
    return ordered(groups,h)

def ordered(groups,h):
    res = set()
    def step(it,eleft,pre,base):
        if it == len(groups):
            parity_add(res, pre+(0,)*(2*eleft))
        else:
            d = groups[it]
            for e in range(eleft+1):
                for k in (e+1,e):
                    for w in words(d,k):
                        local = tuple((base+i if i else 0) for i in w)
                        step(it+1,eleft-e,pre+local+(0,)*(2*(e+1-k)),base+d)
    step(0,h-1,(),0)
    return frozenset(res)

def shifted(wlist,d,limit=None):
    """ANF in ALL g,b. A noise occurrence replaces the u at its own position."""
    out = set()
    for w in wlist:
        slots = [j for j in range(len(w)) if w[j]]
        for r in range(min(len(slots)+1,limit or len(slots)+1)):
            for err in combinations(slots,r):
                missing = sum(1<<j for j in err)
                g = 0
                for j in slots:
                    if not (missing>>j)&1:
                        g |= 1<<(w[j]-1)
                b = tuple((j,w[j]-1) for j in err)
                parity_add(out,(missing,g,b))
    return out

def algebra():
    for d,h in [(1,4),(2,2),(2,4),(3,3),(4,3),(5,3),(8,2),(9,3)]:
        W = words(d,h)
        assert all(len(w) == d+2*h-2 for w in W)
        assert W == ordered((1,)*d,h)
        result = shifted(W,d,h)
        assert result == {(0,(1<<d)-1,())}
        print(f"ANF  d={d} h={h}  {len(W)} words: all coefficients of orders 0..{h-1} exact")
    # Exact evaluation of both local summands on all inputs, incl. every pad.
    d,h = 2,2
    W = words(d,h)
    D = [r for r in shifted(W,d) if r[0]]
    count = 0
    for u,g,b in product(range(16),range(4),range(256)):
        val = 0
        for w in W:
            bit = 1
            for j,t in enumerate(w):
                z = u>>j & 1
                if t:
                    z = (b>>(2*j+t-1)&1) ^ (z & (g>>(t-1)&1))
                bit &= z
            val ^= bit
        for miss,G,pads in D:
            if u|miss==15 and g&G==G:
                val ^= all((b>>(2*j+i))&1 for j,i in pads)
        assert val == ((u==15) and (g==3))
        count += 1
    print(f"Two old slots, four incoming slots: {count} complete assignments OK")

# Unequal lengths, arbitrary errors. A coefficient is indexed by a bitmask
# of missing positions. Implicit full-product padding leaves this index alone.
def schedule_test():
    tested=0
    for _ in range(300):
        N=rng.randint(2,6)
        h=rng.randint(1,5)
        clean = [rng.randrange(2) for i in range(N)]
        lengths=[[0]+[k+rng.randrange(5) for k in range(1,h+1)] for i in range(N)]
        @lru_cache(None)
        def F(i,k,offset):
            if not k: return frozenset()
            w=lengths[i][k]
            err={0} if clean[i] else set()
            for j in range(10):
                s=sum(1<<(offset+l) for l in rng.sample(range(w),rng.randint(k,w)))
                if s.bit_count()<h:
                    parity_add(err,s)
            return frozenset(err)
        @lru_cache(None)
        def recur(i,q,start):
            if i == N: return frozenset((0,))
            out=set()
            for e in range(q):
                cut = start+max(lengths[i][e:e+2])
                a=F(i,e+1,start)^F(i,e,start)
                b=recur(i+1,q-e,cut)
                for x in a:
                    for y in b:
                        assert not (x&y)
                        if (x|y).bit_count()<h: parity_add(out,x|y)
            return frozenset(out)
        assert recur(0,h,0) == ({0} if all(clean) else set())
        tested+=1
    print(f"Arbitrary position-dependent errors and unequal lengths: {tested} cases OK")

# Work in the 16-dimensional Boolean algebra of functions on four bits.
# Precompute products of arbitrary truth tables restricted
# to each fixed support, then perform a single lookup.
def lookup():
    n=4
    cnt=0
    for width in (1,2):
        blocks=[(0,), (1,), (2,), (3,)] if width==1 else [(0,2),(2,3),(1,)]
        def at(y,B):
            return sum(((y>>i)&1)<<k for k,i in enumerate(B))
        def tables(T):
            return sum(1<<y for y in range(1<<n)
                       if all((t>>at(y,B))&1 for t,B in zip(T,blocks)))
        stored = {ts:tables(ts) for ts in product(*(range(1<<(1<<len(B))) for B in blocks))}
        for _ in range(17):
            db=rng.randrange(1<<(1<<n))
            for ts,mask in stored.items():
                val=(db&mask).bit_count()&1
                direct=sum((db>>y)&1 for y in range(1<<n) if
                    all((t>>at(y,B))&1 for t,B in zip(ts,blocks)))%2
                assert direct==val
                cnt+=1
    print(f"Precomputed products, including overlapping supports: {cnt} comparisons OK")

if __name__ == '__main__':
    algebra()
    schedule_test()
    lookup()
