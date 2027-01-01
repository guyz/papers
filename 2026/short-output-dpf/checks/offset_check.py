"""Tests for the common-offset construction, including long digit lengths."""
from itertools import product
from random import Random

def width(v, q):
    return 1 << (min(v+1, q-v).bit_length()-1)

def bits(v, q):
    return (q // width(v,q)).bit_length()-1

def encode(digits, s):
    q, m = 1 << s, 1 << (s-1).bit_length()
    for t in range(m):
        c = t * (q // m)
        a = tuple((u+c) % q for u in (*digits,0))
        if sum(bits(u,q) for u in a) <= 5*len(a):
            assert tuple((u-a[-1])%q for u in a[:-1]) == digits
            return a
    raise AssertionError("no offset")

def color(x, b, q, P):
    X, z = x
    return (tuple(u//width(t,q) for u,t in zip(X,b)),
            (z-2*sum(u*t for u,t in zip(X,b)))%P)

def shift(x,a,q,P,sign=1):
    X,z=x
    return (tuple((u+sign*t)%q for u,t in zip(X,a)),
            (z+sign*sum(t*t for t in a))%P)

def all_small(s,d):
    q,P=1<<s,1<<(2*s+(d-1).bit_length())
    words = [encode(u,s) for u in product(range(q),repeat=d-1)]
    assert len(set(words))==len(words)
    keys=[(x,z) for x in product(range(q),repeat=d) for z in range(P)]
    answers = {b:{x:color(x,b,q,P) for x in keys} for b in words}
    for a in words:
        edges = {x:shift(x,a,q,P) for x in keys}
        assert set(edges.values()) == set(keys)
        for b in words:
            lookup = {shift(x,b,q,P):value for x,value in answers[b].items()}
            for x,y in edges.items():
                assert (answers[b][x]==lookup[y])==(a==b)
    print(f"Exhaustive s={s}, d={d}, {len(words)**2*len(keys)} comparisons.")

def random_checks():
    rng=Random(731021)
    changed = wraps = 0
    for j in range(2500):
        d=rng.randrange(2,28)
        s=rng.randrange(2,130)
        q=1<<s
        P=1<<(2*s+(d-1).bit_length())
        vals = lambda size:tuple(rng.randrange(q) for _ in range(size))
        a=encode(vals(d-1) if j%2 else (0,)*(d-1),s)
        b=encode(vals(d-1),s) if j%3 else a
        changed+=a[-1]!=0
        X=vals(d)
        x=X,rng.randrange(P)
        y=shift(shift(x,a,q,P),b,q,P,-1)
        wraps+=any(not 0<=u+v-t<q for u,v,t in zip(X,a,b))
        assert (color(x,b,q,P)==color(y,b,q,P))==(a==b)
    print(f"2500 random checks, {changed} nonzero target offsets, {wraps} boundary crossings.")
    assert changed and wraps

if __name__ == '__main__':
    for s in range(1,17):
        q,m=1<<s,1<<(s-1).bit_length()
        assert all(sum(bits(v,q) for v in range(c,q,q//m))<=5*m
                   for c in range(q//m))
    print("Checked every equally spaced orbit through 16-bit digits.")
    for params in [(1,3),(2,2),(2,3),(3,2)]:
        all_small(*params)
    random_checks()
    print("All checks passed.")
