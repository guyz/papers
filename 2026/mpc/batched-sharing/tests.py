"""Exact inequalities and the full mixed-block construction with H=m=1 and zero to three terminal bits.

Every proper monotone table on up to four variables is checked. Explicitly
assemble the separated row and column products, including both terminal cuts.
"""
from itertools import product
import numpy as np

from fractions import Fraction as Q
from math import lcm, log2

lo, hi, delta = Q(1, 5), Q(7, 20), Q(9, 250)
half, cap = Q(1,2), Q(345326, 1000000)


def prove(label, terms):
    # Sum c log_2(x) < cap. Clear all denominators of the coefficients.
    terms = list(terms)
    den = lcm(cap.denominator, *(c.denominator for c, x in terms))
    num, div = 1, 1 << int(cap*den)
    for c,x in terms:
        assert x > 0 and (den*c).denominator == 1
        if c < 0:
            c,x = -c,1/x
        num *= x.numerator ** int(den*c)
        div *= x.denominator ** int(den*c)
    if not num < div:
        raise ArithmeticError(label)
    value = sum(float(c)*log2(float(x)) for c,x in terms)
    print(f'{label:27} < 0.345326    ({value:.10f})')


def h(q, factor):
    return [(-factor*q, q), (-factor*(1-q),1-q)]


def main():
    assert 3**5 < 2**8
    phi_hi = Q(809017,500000)
    assert phi_hi > 1 and phi_hi**2 > phi_hi + 1
    prove('outside central interval', [(2*(half-delta)*(half+delta),phi_hi)])
    for d,z in [(Q(0),Q(27328,100000)), (delta,Q(24032,100000))]:
        low = h(lo/(1-lo),(1-lo)*(half + Q(3,5)*d))
        high = [((1-hi)*(half-d),Q(2))]
        prove(f'unsplit low  d={d}',low)
        prove(f'unsplit high d={d}',high)
        for a,terms in [(lo,low),(hi,high)]:
            tangent = [(-a,z),(-(1-a),1-z)]
            prove(f'split a={a}, d={d}', terms+h(a,-1)+tangent)



def factor(T,p):
    # Row-reduce and take pivot columns from the original. T = U V.
    W = T.copy()
    pivots = []
    for j in range(T.shape[1]):
        r = len(pivots)
        eligible = W[r:,j].nonzero()[0]
        if not len(eligible):
            continue
        i = r+eligible[0]
        W[[i,r]] = W[[r,i]]
        W[r] = W[r]*pow(int(W[r,j]),-1,p) % p
        col = W[:,j].copy()
        col[r] = 0
        W = (W-col[:,None]*W[r])%p
        pivots.append(j)
    U,V = T[:,pivots],W[:len(pivots)]
    assert np.array_equal(U@V%p,T)
    return U,V


def tables(n):
    space=range(1<<n)
    adjacent=[(x,x|(1<<i)) for x in space for i in range(n) if not x>>i&1]
    for mid in product((0,1),repeat=len(space)-2):
        f=(0,*mid,1)
        if all(f[x]<=f[y] for x,y in adjacent):
            yield f


def operators(p):
    e=np.eye(p,dtype=np.int64)
    up=np.diag(np.ones(p-1,dtype=np.int64),-1)
    up[0,p-1]=1
    down=np.diag(np.arange(1,p,dtype=np.int64),1)
    return ([np.kron(A,e),np.kron(e,A)] for A in [down,up])


def run(f,p,s,dual):
    X=[x for x in range(len(f)) if f[x]]
    Y=[y for y in range(len(f)) if not f[y]]
    D=p*p
    d,m=operators(p)
    star=[(f[2*u]*m[0]+f[2*u+1]*m[1])%p for u in range(1<<s)]
    T=[np.zeros((len(X)*D,len(Y)*D),dtype=np.int64) for _ in range(s+1)]
    terms=0
    left=((1<<(s//2))-1)<<1
    right=((1<<(s+1))-1)^left^1
    one=np.eye(D,dtype=np.int64)
    for a,b in product(range(2),repeat=2):
        rows=[x for x in X if x&1==a]
        cols=[y for y in Y if y&1==b]
        if not rows or not cols:
            continue
        A=d[a if a>b or not dual else b]
        B=d[b if a>b or dual else a]
        def term(i,rx,cy,U,V):
            nonlocal terms
            if not rx or not cy: return
            assert all((x>>i)&1 for x in rx) and all(not (y>>i)&1 for y in cy)
            terms+=1
            L=np.vstack([U(x) if x in rx else one*0 for x in X])
            R=np.hstack([V(y) if y in cy else one*0 for y in Y])
            T[i][:]+=L@R
        # [A,P]-[B,Q] = (A-B)Q + A(P-Q) - P(A-B) - (P-Q)B.
        for vr in {y&right for y in cols}:
            cs=[y for y in cols if y&right==vr]
            P=lambda x:star[(x|vr)>>1]
            W=lambda x:star[((x&left)|vr)>>1]
            if a>b:
                term(0,rows,cs,lambda x:-P(x),lambda y:A-B)
            for i in range(1,s+1):
                rs=[x for x in rows if ((x&right&~vr)&-(x&right&~vr))==1<<i]
                # The two positions of the terminal factor are charged separately.
                term(i,rs,cs,lambda x:A@(P(x)-W(x)),lambda y:one)
                term(i,rs,cs,lambda x:W(x)-P(x),lambda y:B)
        for vl in {x&left for x in rows}:
            rs=[x for x in rows if x&left==vl]
            Q=lambda y:star[(y&(right|vl))>>1]
            W=lambda y:star[((y&right)|vl)>>1]
            if a>b:
                term(0,rs,cols,lambda x:A-B,Q)
            for i in range(1,s+1):
                cs=[y for y in cols if ((vl&~y)&-(vl&~y))==1<<i]
                term(i,rs,cs,lambda x:A,lambda y:W(y)-Q(y))
                term(i,rs,cs,lambda x:one,lambda y:(Q(y)-W(y))@B)
    assert terms<=2*4*(1<<((s+1)//2))*(4+2*s)
    assert np.array_equal(sum(T)%p,np.tile(one,(len(X),len(Y))))
    shares=[factor(t%p,p) for t in T]
    assert sum(V.shape[0] for _,V in shares)<=terms*D
    for i,(U,V) in enumerate(shares):
        for r,x in enumerate(X):
            if not x>>i&1: assert not U[r*D:(r+1)*D,:].any()
        for c,y in enumerate(Y):
            if y>>i&1: assert not V[:,c*D:(c+1)*D].any()
    return terms


if __name__=="__main__":
    if not __debug__: raise SystemExit("Enable assertions")
    main()
    for s in range(4):
        fs=list(tables(s+1))
        assert len(fs)==[1,4,18,166][s]
        for p in [2,3]:
            total=sum(run(f,p,s,dual) for f in fs for dual in [False,True])
            print(f's={s}, p={p}, {len(fs)} policies, two orientations, {total} products passed')
