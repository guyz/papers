"""Independent local stress tests for the arithmetic PIR protocol."""
from itertools import product
from collections import Counter
from functools import lru_cache
from math import prod, comb
from random import Random
from check import lagrange, majority, phi, pw, coeff, add, mul

rng = Random(497481)
tally=Counter()


def vectors(r,d):
    return product(range(r), repeat=d)


def translation(p,r):
    # One coefficient of the joint rounded and polynomial arrays.
    subgroup={(x,b) for x,b in vectors(r,2) if (x-b)%p==0}
    for g,w in vectors(r,2):
        image={((x+w*g)%r,(b+w*(g%p))%r) for x,b in subgroup}
        assert image==subgroup
        tally['coupled subgroup translations']+=1


def scalar_map(p,r,g,target):
    # Values of signed ring functionals on the delta-function basis.
    values=[rng.randrange(r) for _ in range(p-1)]
    values.append((target-sum(values))%r)
    zero=[(-x)%r for x in values]
    zero[g]=(zero[g]+target)%r
    assert sum(zero)%r==0
    return values,zero


def bundle(g,us,bs,p,r):
    # Independently interpolate multipliers on digit delta functions.
    vs=[(b+u*g)%r for u,b in zip(us,bs)]
    moments=[prod(vs[:i])*prod(us[i:])%r for i in range(p)]
    outs=[]
    for j in range(p):
        poly=lagrange([int(j==i) for i in range(p)],p,r)
        outs.append(sum(x*y for x,y in zip(poly,moments))%r)
    return outs


def singleton(g,j,us,bs,p,r):
    assert len(us)==(2*j-1)*(p-1)
    ans=0
    maps=[bundle(g,us[i:i+p-1],bs[i:i+p-1],p,r)
          for i in range(0,len(us),p-1)]
    for v in vectors(p,2*j-1):
        ans+=majority(v)*prod(b[d] for b,d in zip(maps,v))
    return ans%r


def coeffs(a,r):
    a=list(a)
    s=len(a).bit_length()-1
    for k in range(s):
        for j in range(1<<s):
            if (j>>k)&1:a[j]=(a[j]-a[j^(1<<k)])%r
    return a


def test_early(p,r):
    for j in (1,2,3):
        s=(p-1)*(2*j-1)
        if s>7: continue
        for g in range(p):
            for _ in range(5):
                bs=[rng.randrange(r) for _ in range(s)]
                vals=[(prod(u)*g-singleton(g,j,u,bs,p,r))%r for u in vectors(2,s)]
                for i,v in enumerate(coeffs(vals,r)):
                    if i.bit_count()>s-j:
                        assert v==0
                        tally['early missing coefficients']+=1
    # Product formula for two different packets at accuracy two.
    # Padding is positional. Both appearances of F1(1) must use the same pads.
    step=p-1
    s=4*step
    if s>9: return
    for _ in range(12):
        g,h=rng.choices(range(p),k=2)
        b=[rng.randrange(r) for _ in range(s)]
        residual=[]
        for u in vectors(2,s):
            first=singleton(g,1,u[:step],b[:step],p,r)
            left=singleton(g,2,u[:3*step],b[:3*step],p,r)
            rest=singleton(h,2,u[step:],b[step:],p,r)
            last=singleton(h,1,u[3*step:],b[3*step:],p,r)
            piece=first*rest+(left-first*prod(u[step:3*step]))*last
            residual.append((g*h*prod(u)-piece)%r)
            tally['ordered compositions']+=1
        assert all(x==0 for k,x in enumerate(coeffs(residual,r)) if k.bit_count()>s-2)


def late(p,r):
    q=3
    grid=list(vectors(p,q))
    table=[phi(tuple((v,) for v in u),p,r) for u in grid]
    for _ in range(120):
        g=rng.randrange(p)
        A=[rng.randrange(r) for _ in range(q)]
        pending=[rng.randrange(r//p) for _ in range(q)]
        Ahat=[(x-p*d)%r for x,d in zip(A,pending)]
        I=[]; D=[]
        for j in range(q):
            b,d=scalar_map(p,r,g,Ahat[j])
            b[0]+=p*pending[j]
            d[0]-=p*pending[j]
            d[g]+=p*pending[j]
            I.append(b); D.append(d)
            assert sum(d)%r==0
        def contract(maps):
            return sum(t*prod(s[y] for y,s in zip(x,maps)) for t,x in zip(table,grid))%r
        total=contract(I)
        for mask in range(1,1<<q):
            z=contract([D[j] if mask>>j&1 else [int(x==g)*A[j] for x in range(p)] for j in range(q)])
            if 2*mask.bit_count()<q: assert not z
            else: total+=(-1)**(mask.bit_count()+1)*z
        assert (total-g*prod(A))%r==0
        tally['signed late identities']+=1


def convolution(A,B,r):
    z=Counter()
    for i,x in A.items():
        for j,y in B.items():
            z[i+j]+=x*y
    return {i:x%r for i,x in z.items() if x%r}


def simultaneous(p,r):
    # S factors from one genuine translated sequence, with repeated masks.
    L=3; t0=L; r0=t0+1
    M=p
    while M<=t0+L*r0:M*=p
    for trial in range(8):
        U=[rng.randrange(r) for _ in range(2)]
        gpows=[[1]]
        for k in range(M):gpows.append(mul(U,gpows[-1],r))
        G=[[v%p for v in row] for row in gpows]
        B=[[0]]
        for j in range(1,M+1):
            B.append([rng.randrange(r) for _ in range(j+1)])
        B[M]=[p*rng.randrange(r//p) for _ in range(M+1)]
        for j,v in enumerate(B[1]):B[M][M*j]=(B[M][M*j]+v)%r
        masks=[(v+p*rng.randrange(r//p))%r for v in B[1]]
        parts=[]
        for j in range(M):
            rhs=B[j+1]
            S=[]
            carry=0
            for k in range(j+1):
                lo=(rhs[k]-carry+p*rng.randrange(r//p))%r
                hi=rng.randrange(r) if k<j else (rhs[-1]+p*rng.randrange(r//p))%r
                S.append([(lo-U[0]*B[j][k])%r,(hi-U[1]*B[j][k])%r])
                carry=hi
            parts.append(S)
        corrected=[]
        for i in range(2):
            F=Counter()
            for j,S in enumerate(parts):
                for k,row in enumerate(S):
                    for v,g in enumerate(G[M-1-j]):
                        shift=k+v-M*i
                        if shift < -r0: continue
                        for u,l in enumerate(row): F[shift+u]+=l*g
            for h in range(-t0,M):
                diff=(int(h==0)*masks[i]-F[h])%r
                assert diff%p==0
                F[h]+=p*(diff//p)
                tally['local Laurent windows']+=1
            corrected.append({i:x%r for i,x in F.items() if x%r})
        for length in (1,2,3):
            H={j:rng.randrange(r) for j in range(L-length+1)}
            for idx in vectors(2,length):
                F=H
                for j in idx:F=convolution(F,corrected[j],r)
                for c in range(t0+1):
                    assert F.get(c,0)==H.get(c,0)*prod(masks[j] for j in idx)%r
                    tally['simultaneous coefficient tests']+=1


def batch(p,r):
    for _ in range(250):
        x,y,z=[[rng.randrange(r) for _ in range(2)] for _ in range(3)]
        lhs=sum(x)*sum(y)*sum(z)
        naive=sum(x[i]*y[i]*sum(z)+y[i]*z[i]*sum(x)+z[i]*x[i]*sum(y) for i in [0,1])
        rhs=naive-2*sum(x[i]*y[i]*z[i] for i in [0,1])
        assert lhs==rhs
        tally['three-block identities']+=1
        tally['unsigned triple failures']+=bool((lhs-naive)%r)
    for e in range(1,20):
        d=1+(e-1)%(p-1)
        for x in range(r):
            a=(pow(x,e,r)-pow(x,d,r))%r
            assert a%p==0
            assert (pow(x,e,r)-pow(x,d,r)-p*(a//p))%r==0
            tally['power reductions']+=1


if __name__=='__main__':
    for p,r in [(2,4),(2,8),(3,9),(3,27),(5,25)]:
        translation(p,r)
        test_early(p,r)
        late(p,r)
        simultaneous(p,r)
        batch(p,r)
    for name,value in sorted(tally.items()):print(name,value)
