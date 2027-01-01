"""Independent finite check of the cyclic construction. No dependencies."""
from collections import Counter
from itertools import product
from math import prod
from random import Random

def parameters(q,h,g,D,p):
    d = h*g
    assert 1 <= h < D and g >= 1 and p >= d*q*q
    return d, q*D, (q*D)**d*p, D**g*p

def step(x,a,m,p,sign=1):
    return (tuple((v+sign*t)%m for v,t in zip(x[0],a)),
            (x[1]+sign*sum(t*t for t in a))%p)

def color(x,b,q,h,g,D,p):
    # First absent interval, searching cyclically from the first occupied one.
    tag, score = [], x[1]
    for j in range(g):
        u = x[0][j*h:(j+1)*h]
        used = {v//q for v in u}
        c = u[0]//q
        while c in used:
            c = (c+1)%D
        tag.append(c)
        for v,t in zip(u,b[j*h:(j+1)*h]):
            r = (v-c*q)%(D*q)
            assert r >= q
            score -= 2*t*r
    return tuple(tag),score%p

def exhaustive(q,h,g,D,p):
    args = q,h,g,D,p
    d,m,n,C = parameters(*args)
    words = list(product(range(q),repeat=d))
    keys = [(v,z) for v in product(range(m),repeat=d) for z in range(p)]
    assert len(keys)==n
    labels = {a:{x:color(x,a,*args) for x in keys} for a in words}
    edges = {}
    for a in words:
        assert set(Counter(labels[a].values()).values()) == {n//C}
        assert len(set(labels[a].values())) == C and n%C==0
        perm = {x:step(x,a,m,p) for x in keys}
        assert set(perm.values()) == set(keys)
        for x,y in perm.items():
            assert (x,y) not in edges
            edges[x,y] = a
            for b in words:
                v = step(y,b,m,p,-1)
                assert (labels[b][x]==labels[b][v]) == (a==b)
    # Count the edges of the original union induced by the endpoints of
    # each cell, without using a subtraction formula for the right labels.
    for b in words:
        right = {step(x,b,m,p):labels[b][x] for x in keys}
        cross = Counter(labels[b][x] for x,y in edges if labels[b][x]==right[y])
        assert cross == Counter(labels[b].values())
    print(f"Exhaustive {args}, {len(words)**2*n} comparisons, {len(words)*C} induced cells.")

def randomized():
    rng = Random(7727)
    wraps = same_tag = 0
    for t in range(10000):
        h = rng.randrange(1,12)
        g = rng.randrange(1,6)
        q = 1<<rng.randrange(1,33)
        D = 1<<h.bit_length()
        p = q*q*(1<<((g*h-1).bit_length()))
        args = q,h,g,D,p
        d,m,n,C = parameters(*args)
        assert n%C==0 and prod((m**d,p))==n
        word = lambda: tuple(rng.randrange(q) for _ in range(d))
        a = word()
        b = word() if t%3 else a
        x = tuple(rng.randrange(m) for _ in range(d)),rng.randrange(p)
        y = step(x,a,m,p)
        v = step(y,b,m,p,-1)
        wrap = any(not 0 <= u+s-t < m for u,s,t in zip(x[0],a,b))
        wraps += wrap
        cx,cv = color(x,b,*args),color(v,b,*args)
        assert (cx==cv) == (a==b)
        if cx[0]==cv[0]:
            same_tag += 1
            assert (cv[1]-cx[1])%p == sum((u-v)**2 for u,v in zip(a,b))
    print(f"10000 random comparisons, {wraps} with a cyclic boundary crossing, {same_tag} with equal tags.")
if __name__=="__main__":
    for args in [(2,1,1,2,4),(3,2,1,3,18),(2,1,3,2,16),(2,3,1,4,16)]:
        exhaustive(*args)
    randomized()
    print("All checks passed.")
