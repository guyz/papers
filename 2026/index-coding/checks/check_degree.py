"""Independent exact arithmetic checks for the two degree arguments. Python 3.10+."""
from math import comb, log2
from itertools import combinations
from random import Random
from functools import lru_cache
rng=Random(9331)

def xor_sum(vals):
    out=0
    for v in vals: out^=v
    return out

def odd(S,i):
    return tuple(S[(i+1+2*j)%len(S)] for j in range(len(S)//2))

@lru_cache(maxsize=None)
def tree(S,a):
    if a==0:return sum(1<<i for i in S)
    return (S,tuple(tree(odd(S,i),a-1) for i in range(len(S))))

def leaves(t):
    if isinstance(t,int):return [t]
    return sum((leaves(c) for c in t[1]),[])

def root(t,XorY,z):
    if isinstance(t,int):return next(z)
    S,children=t
    u=[root(child,XorY,z) for child in children]
    return xor_sum(u[i]*u[(i+1)%len(S)] for i,j in enumerate(S) if not XorY>>j&1)

def representative(x,y,masks,Z):
    piv=next((z for z,m in zip(Z,masks) if not m&(x^y)),0)
    return [z^(piv if not m&(x^y) else 0) for m,z in zip(masks,Z)]

def mobius(values):
    vals=list(values)
    for i in range((len(vals)-1).bit_length()):
        for j in range(1<<i,len(vals)):
            if j>>i&1: vals[j]^=vals[j^(1<<i)]
    return vals

def hierarchy(a,r):
    D=2**a
    d=D*(r+1)-1
    t=tree(tuple(range(d)),a)
    masks=leaves(t)
    assert all(m.bit_count()==r for m in masks)
    s=len(masks)
    # For each possible label difference test the invariant against one fresh block.
    for h in range(2**d):
        Z=[rng.getrandbits(1) for _ in masks]
        Zp=[z^(not h&m) for z,m in zip(Z,masks)]
        assert root(t,h,iter(Z))^root(t,h,iter(Zp))==(h==0)
    print(f'D={D} r={r} d={d} leaves={s} shifts={1<<d}')
    if d==7:
        bits=0
        pairs=0
        for trial in range(4):
            data=[[rng.getrandbits(1) for _ in masks] for x in range(1<<d)]
            values=[xor_sum(root(t,x^y,iter(Z)) for x,Z in enumerate(data)) for y in range(1<<d)]
            coef=mobius(values)
            assert all(i.bit_count()<=D-1 or v==0 for i,v in enumerate(coef))
            short={i:v for i,v in enumerate(coef) if i.bit_count()<D}
            assert len(short)==64
            for y in range(1<<d):
                msg=xor_sum(v for i,v in short.items() if i&y==i)
                assert msg==values[y]
                for x,Z in enumerate(data):
                    rep=representative(x,y,masks,Z)
                    diff=[z^v for z,v in zip(Z,rep)]
                    assert len({v for v,m in zip(diff,masks) if not (x^y)&m})<=1
                    assert all(v==0 for v,m in zip(diff,masks) if (x^y)&m)
                    msg^=root(t,x^y,iter(rep))
                    pairs+=1
                assert msg==data[y][0]
                bits+=1
        print(f'  4 full databases, 64 broadcast bits per database, {bits} exact demands, {pairs} blocks checked')

def certificate(p,h,l,s):
    m=s//h
    U=l
    while U<=m:U*=l
    c=(-pow(h,-1,U))%U
    A=[comb(h-1+j,h-1)%p for j in range(s+1)]
    C=[comb(m+c*j,m)%l for j in range(s+1)]
    assert A==[int(j%h==0) for j in range(s+1)]
    assert C[0]==1 and not any(C[h::h])
    # Newton expansion in the number of active coordinates in the complement of X.
    for values,modulus,degree in [(A,p,h-1),(C,l,m)]:
        v=values
        for _ in range(degree+1):v=[(b-a)%modulus for a,b in zip(v,v[1:])]
        assert not any(v)
    return A,C

def graphs():
    primes=(2,3,5,7,11,13)
    nb=0
    small=0
    for s in range(2,65):
        for p in primes[:4]:
            h=p
            while h<=s:
                for l in primes:
                    if p==l:continue
                    certificate(p,h,l,s)
                    small+=l<=s//h
                    nb+=1
                h*=p
    print(f'{nb} prime-power matrix checks, including {small} with characteristic at most the degree')
    # Test row decoding, invisible shifts, and polynomial expansion for the whole small graph.
    pairs=0
    for s,p,h,l in [(4,2,2,3),(5,3,3,2),(5,2,4,3)]:
        A,C=certificate(p,h,l,s)
        V=[sum(1<<i for i in X) for X in combinations(range(2*s),s)]
        z=[rng.randrange(p) for X in V]
        # Basis products indexed by sets T disjoint from X.
        coeff=[sum((-1)**(i-j)*comb(i,j)*A[j] for j in range(i+1))%p for i in range(h)]
        ans={T:coeff[T.bit_count()]*sum(bit for X,bit in zip(V,z) if T&X==0)%p
             for T in range(1<<(2*s)) if T.bit_count()<h}
        for i,Y in enumerate(V):
            obs=sum(v for T,v in ans.items() if T&Y==T)
            for j,X in enumerate(V):
                gap=(Y&~X).bit_count()
                if i!=j and gap%h==0:
                    obs-=z[j]
                    assert C[gap]==0
                pairs+=1
            assert obs%p==z[i]
    print(f'{pairs} ordered graph pairs checked with actual row reconstruction')

def example():
    # Explicit D=4 communication example using the union bound for subsets of at most t leaf restrictions.
    r=64;d=4*r+3
    s=d*(2*r+1)
    N=2**d
    U=sum(comb(d,j) for j in range(4))
    print(f'D=4 r={r} d={d} N=2^{d} s={s} sufficient bits={U}')
    for t in [1,2,3]:
        P=sum(comb(s,j)<<(r*j) for j in range(t+1))
        L=(N+P-1)//P
        print(f'  t={t} zero-error lower bound per copy={L} log2={log2(L):.3f}')
    assert L>U

if __name__=='__main__':
    hierarchy(2,1)
    hierarchy(2,2)
    hierarchy(3,1)
    graphs()
    example()
