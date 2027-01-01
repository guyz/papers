"""Independent finite checks for the widened binary matrix product.

The small example deliberately uses a different m/d and K to exercise a
nontrivial coloring and both axis orders at d=6. The parameter checks
use the proposed m=ceil(.802 d) and the stated color-count formula.
"""
from functools import cache
from itertools import product, permutations
from fractions import Fraction
from math import comb, log2
from random import Random


def indices(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def parameters():
    alpha = 401/500
    sigma = 2*alpha-alpha*log2(alpha)-(1-alpha)*log2(1-alpha)
    rho = 2*(1-alpha)/sigma
    print(f'Limits: log2(IJ)/d={sigma:.10f}, log2(K²)/log2(IJ)={rho:.10f}')
    assert sigma > 2.32 and rho > .17
    for d in (100, 1000, 10000, 50000, 100000):
        m = (401*d+499)//500
        c = d-m
        B = comb(c,c//2)
        # J = 2^(m + floor(log binom(d,m)) - 2)
        log_A = 2*m+comb(d,m).bit_length()-3
        log_R = 2*((B//(4*d)).bit_length()-1)
        assert 4*c*401 <= 396*(m+1)
        print(f'd={d}, log2(IJ)={log_A}, log2(K²)={log_R}, ratio={log_R/log_A:.8f}')
        if d == 100000:
            assert 100*log_R > 17*log_A and 100*log_A > 232*d and 6*d < 3*log_A
    for d in range(5,151):
        m = (401*d+499)//500
        first = comb(d,m)*4**m
        W = sum(comb(d,v)*4**v for v in range(m,d+1))
        assert 5*W <= 401*first


def color(families, K):
    B = len(families[0])
    assert all(len(f)==B for f in families)
    colors = {}
    def potential():
        total=0
        for f in families:
            seen={colors[k] for k in f if k in colors}
            left=sum(k not in colors for k in f)
            total += (K-len(seen))*(K-1)**left*K**(B-left)
        return total
    value=potential()
    assert value < K**B
    for k in sorted(set().union(*families)):
        trials=[]
        for col in range(K):
            colors[k]=col
            trials.append(potential())
        assert sum(trials)==K*value
        colors[k]=trials.index(min(trials))
        value=min(trials)
    assert value==0 and all({colors[k] for k in f}==set(range(K)) for f in families)
    return colors


def base():
    d,m,K=6,2,2
    I,J,w=1<<m,8,(d-m)//2
    bits=range(1<<d)
    sets=[S for S in bits if S.bit_count()==m]
    families={S:[k for k in bits if k.bit_count()==w and not k&S] for S in sets}
    G=color(list(families.values()),K)
    rows=[]
    def H(i):
        return sum(((i&r).bit_count()%2)<<a for a,r in enumerate(rows))
    def good(S):
        return len({H(i) for i in bits if not i&~S})==2**len(rows)
    valid=sets
    for _ in range(m):
        candidates=[]
        for r in bits:
            rows.append(r)
            candidates.append(([S for S in valid if good(S)],r))
            rows.pop()
        valid,r=max(candidates,key=lambda x:len(x[0]))
        rows.append(r)
    assert len(valid)*4>=len(sets)
    # Coordinate maps read directly from the five rank-one rows.
    choices=[
        {(0,0):'01234',(0,1):'1',(0,2):'2',(1,1):'3',(1,2):'4'},
        {(0,0):'1',(0,1):'34',(1,0):'013',(2,0):'024'},
        {(0,0):'012',(0,1):'034',(1,0):'24'}]
    maps=[{}, {}, {}]
    binary=lambda z:tuple((z>>a)&1 for a in range(d))
    def add(axis,u,v,entry):
        opts=[choices[axis][a,b] for a,b in zip(u,v)]
        for row in product(*opts):
            if d-row.count('0')>=m:
                maps[axis][row]=maps[axis].get(row,0)^(1<<entry)
    # Interleave supports and nonzero values so the selected j's
    # exercise several affine restrictions, not just one support.
    middle=[(S,f) for f in range(I) for S in valid][:J]
    assert len(middle)==J
    for j,(S,f) in enumerate(middle):
        tern=[0]*d
        for a,h in enumerate(indices(S)):
            tern[h]=1+((f>>a)&1)
        for i in bits:
            if not i&~S:
                add(0,binary(i),tern,H(i)*J+j)
        for z in range(K):
            k=next(k for k in families[S] if G[k]==z)
            add(1,tern,binary(k),j*K+z)
    for k,z in G.items():
        for i in bits:
            if not i&k:
                add(2,binary(k),binary(i),z*I+H(i))
    terms=[(a,maps[1][r],maps[2][r]) for r,a in maps[0].items()
           if a and maps[1].get(r,0) and maps[2].get(r,0)]
    # Check every coefficient of the base tensor before testing the swap.
    actual=set()
    for masks in terms:
        for triple in product(*(indices(mask) for mask in masks)):
            actual.symmetric_difference_update([triple])
    assert actual=={(i*J+j,j*K+k,k*I+i) for i,j,k in product(range(I),range(J),range(K))}
    print(f'Base: {len(valid)} good supports, {len(families)} sets covered, {len(terms)} active rows')
    return I,J,K,terms



def packed(A,R,ranks,rng):
    lanes=8
    X=[rng.getrandbits(A*A) for _ in range(lanes)]
    def parities(mask,values):
        return sum(((mask & v).bit_count() % 2) << i for i,v in enumerate(values))
    # Prepare a query-independent stream of words and reuse it for three sets of columns.
    stored=[parities(x,X) for x,_,_ in ranks]
    for _ in range(3):
        Y=[rng.getrandbits(A*R) for _ in range(lanes)]
        result=[0]*(A*R)
        for word,(_,y,z) in zip(iter(stored),ranks,strict=True):
            value=word & parities(y,Y)
            for pos in indices(z):
                result[pos]^=value
        for i,k,lane in product(range(A),range(R),range(lanes)):
            direct=sum(((X[lane] >> (i*A+j)) & 1) * ((Y[lane] >> (j*R+k)) & 1)
                       for j in range(A)) % 2
            assert direct == (result[k*A+i] >> lane) & 1
    print('Verified',3*A*R*lanes,'packed outputs from three reads of one encoded input')


def layouts():
    visits=0
    for n in range(3,15):
        for a in range(1,n//3+1):
            side=1<<a
            spread=[sum(((x>>h)&1)<<(3*h) for h in range(a)) for x in range(side)]
            for i,j,k in permutations(range(3)):
                seen=set()
                for top in range(1<<(n-3*a)):
                    for z,x,y in product(range(side),repeat=3):
                        addr=(top<<(3*a))|(spread[x]<<i)|(spread[y]<<j)|(spread[z]<<k)
                        assert addr not in seen and addr>> (3*a) == top
                        seen.add(addr)
                        for v,c in ((x,i),(y,j),(z,k)):
                            assert v==sum(((addr>>(3*h+c))&1)<<h for h in range(a))
                assert len(seen)==1<<n
                visits+=len(seen)
    for tau in (Fraction(i,120) for i in range(1,121)):
        nu=min(tau/12,Fraction(1,18))
        beta=Fraction(495,1000)*min(tau,Fraction(2,3))
        assert nu*100/17<beta<min(tau/2,Fraction(1,3))
        assert tau*100/(18*17)<Fraction(33,100)*tau<tau/3
    xi=Fraction('2.761')+1/Fraction('.415037')
    assert 5*Fraction('24.572')+3*Fraction('1.00001')+6*xi<157
    assert 2*Fraction('6.523')+Fraction('24.572')+2*xi<48
    print('Checked',visits,'cyclic address visits, 120 space choices and both communication margins')


def swap():
    I,J,K,terms=base()
    A,R=I*J,K*K
    @cache
    def together(axis,left,right):
        result=0
        for p,q in product(indices(left),indices(right)):
            if axis==0:
                i,j=divmod(p,J)
                ip,jp=divmod(q,J)
                index=(i*J+jp)*A+j*I+ip
            elif axis==1:
                j,k=divmod(p,K)
                kp,ip=divmod(q,I)
                index=(j*I+ip)*R+k*K+kp
            else:
                k,i=divmod(p,I)
                jp,kp=divmod(q,K)
                index=(k*K+kp)*A+i*J+jp
            result ^= 1<<index
        return result
    ranks=[(together(0,x,xp),together(1,y,zp),together(2,z,yp))
           for x,y,z in terms for xp,yp,zp in terms]
    packed(A,R,ranks,Random(803))
    rng=Random(802)
    for _ in range(12):
        X,Y,Z=rng.getrandbits(A*A),rng.getrandbits(A*R),rng.getrandbits(R*A)
        out_x=out_y=out_z=0
        for x,y,z in ranks:
            a,b,c=(x&X).bit_count()%2,(y&Y).bit_count()%2,(z&Z).bit_count()%2
            if b and c: out_x^=x
            if c and a: out_y^=y
            if a and b: out_z^=z
        ref_x=ref_y=ref_z=0
        for i,j,k in product(range(A),range(A),range(R)):
            x,y,z=i*A+j,j*R+k,k*A+i
            a,b,c=(X>>x)&1,(Y>>y)&1,(Z>>z)&1
            ref_x^=(b&c)<<x
            ref_y^=(a&c)<<y
            ref_z^=(a&b)<<z
        assert (out_x,out_y,out_z)==(ref_x,ref_y,ref_z)
    print(f'Passed all 36 rotated contractions of the ({A},{A},{R}) trilinear form')


if __name__=='__main__':
    parameters()
    layouts()
    swap()
