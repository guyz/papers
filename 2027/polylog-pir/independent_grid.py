"""Independent algebra checks for the packed masks and the exponent grid."""
from collections import Counter
from functools import cache, reduce
from itertools import product
from operator import xor
from random import Random

rng=Random(13724)
counter=Counter()
def parity(xs):
    return reduce(xor,xs,0)
def bit(poly,j):
    return (poly>>j)&1 if j>=0 else 0
def support(poly):
    while poly:
        term=poly&-poly
        yield term.bit_length()-1
        poly-=term
def mul(a,b):
    if a.bit_count()>b.bit_count():
        a,b=b,a
    return parity(b<<j for j in support(a))
def lift(poly,d):
    if d==1:return poly
    return sum(1<<(d*j) for j in support(poly))
@cache
def power(U,d):
    if d==0:return 1
    if d&1:return mul(U,power(U,d-1))
    return lift(power(U,d//2),2)
def grid(H,E):
    a=0
    while True:
        delta=1<<(max(1,a//H).bit_length()-1)
        yield a,delta
        if a+delta>E:break
        a+=delta

def sizes():
    for L,u in product((1,3,8,16,17,24,27,31,32,33,47,60,128,257,513),(1,2,3,5)):
        Q=1<<(u*L).bit_length()
        bound=(1+Q)*L
        H=1<<(4*(1+Q)-1).bit_length()
        assert H>=4*(1+Q) and H<8*(1+Q)
        for a,delta in grid(H,bound):
            if a:
                assert a//(a&-a)<2*H
            assert a%delta==0
            last=min(bound,a+delta-1)
            assert (last-a)*H<=last
            counter['grid points']+=1
            counter['nonunit steps']+=int(delta>1)
        assert L//16+bound//H<=L

def maps(H,E,d,u):
    W=rng.randrange(1<<u)
    slots=tuple(rng.randrange(3) for _ in range(d))
    g=[rng.randrange(2) for _ in range(3)]
    rows={}
    @cache
    def XY(slot,a,server):
        if a==0:return 0 if server else g[slot]
        scale=a&-a
        f=a//scale
        assert f<2*H
        if (slot,f) not in rows: rows[slot,f]=rng.getrandbits(u*f+1)
        X=rows[slot,f]
        if server:X^=power(W,f)*g[slot]
        return lift(X,scale)

    @cache
    def direct(i,e):
        if i==d:return power(W,e)
        val=0
        for a,delta in grid(H,e):
            b=a+delta
            if b<=e:
                K=XY(slots[i],b,True)^mul(power(W,delta),XY(slots[i],a,True))
                val^=mul(K,direct(i+1,e-b))
        return val

    @cache
    def correction(i,e):
        if i==d:return {}
        out={}
        for a,delta in grid(H,e):
            b=a+delta
            if b<=e:
                suffix=correction(i+1,e-b)
                for new,explicit in ((b,0),(a,delta)):
                    X=XY(slots[i],new,False)
                    for f,p in suffix.items():
                        out[f+explicit]=out.get(f+explicit,0)^mul(X,p)
            else:
                if e>a: counter['nonzero residual stops']+=1
                stop=XY(slots[i],a,False)*all(g[s] for s in slots[i+1:])
                out[e-a]=out.get(e-a,0)^stop
        assert max(out)<=d-i-1+e//H
        return out

    I=direct(0,E)
    D=parity(mul(k,power(W,f)) for f,k in correction(0,E).items())
    assert I^D==power(W,E)*all(g[s] for s in slots)
    counter['grid map identities']+=1

def packed(m,L):
    M=1<<(2*m*L).bit_length()
    U=rng.getrandbits(m)
    w=rng.randrange(2)
    P=[0]
    tok={}
    def chunk(A,k):
        return (A>>(k*m))&((1<<m)-1)
    for r in range(M*M):
        j=r+1
        P.append(lift(P[j//M],M) if j%M==0 else rng.getrandbits(m*j+1))
        rem=P[j]
        group=0
        for k in range(r+1):
            R=rem if k==r else chunk(rem,0)+(rng.getrandbits(m)<<m)
            assert R.bit_length()<=(m+1 if k==r else 2*m)
            rem=(rem^R)>>m
            B=chunk(P[r],k)
            C=B^w*chunk(power(U,r),k)
            RC=R^mul(U,w*chunk(power(U,r),k))
            S=R^mul(U,B)
            assert S==RC^mul(U,C)
            group^=S<<(k*m)
            tok[r,k]=(S,RC,C)
            counter['block tokens']+=1
            if C>1: counter['X terms with positive Z degree']+=1
        assert rem==0 and group==P[j]^mul(U,P[r])
    for e in (1,2,M//2,M):
        j=rng.randrange(m*e+1)
        H=1
        HH=[1]
        for _ in range(L-1):
            r=rng.randrange(M*M)
            S,R,C=tok[r,rng.randrange(r+1)]
            H=mul(H,S)
            HH=[x^y for x,y in zip([mul(t,R) for t in HH]+[0],[0]+[mul(t,C) for t in HH])]
        c=rng.randrange(M)
        result=0
        for r in range(e*M):
            g,v=divmod(e*M-1-r,M)
            assert mul(power(U,v),lift(power(U,g),M))==power(U,e*M-1-r)
            for k in range(r+1):
                S,R,C=tok[r,k]
                Hp=mul(H,S)
                if not Hp:continue
                HHp=[x^y for x,y in zip([mul(t,R) for t in HH]+[0],[0]+[mul(t,C) for t in HH])]
                for i in support(power(U,v)):
                    for l in support(power(U,g)):
                        target=M*j+c-k*m-i-M*l
                        if not 0<=target<M:continue
                        bob=parity(bit(t,target-b) for a,t in enumerate(HHp) for b in support(power(U,a)))
                        assert bob==bit(Hp,target)
                        result^=bob
                        counter['packed owner checks']+=1
        assert result==bit(P[e],j)*bit(H,c)
        counter['packed absorptions']+=1

if __name__=='__main__':
    sizes()
    print(counter,flush=True)
    # Smaller H for many non-unit steps in the map tests, then actual size choices.
    for H in (1,2,4,8,16):
        for E in (0,1,2,3,8,14,19,27,40,63,66,99):
            for d in range(5):
                maps(H,E,d,3)
    for L in (17,25,35):
        Q=1<<L.bit_length()
        H=1<<(4*(1+Q)-1).bit_length()
        maps(H,L*(1+Q)-1,1,1)
    print(counter,flush=True)
    for m,L in ((1,3),(2,3),(3,2),(4,1)):
        for _ in range(5): packed(m,L)
    print(counter)
