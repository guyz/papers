"""Exact finite checks independent of the Lean proof. Standard Python 3 only.
The toy transition systems are chosen for easy diagnosis on both outcomes.
Rote's undecidability theorem is a separate mathematical input.
"""
from fractions import Fraction as Q

def e(n,k):
    return tuple(Q(i==k) for i in range(n))

def scale(a,v):
    return tuple(a*x for x in v)

def plus(*vs):
    return tuple(map(sum,zip(*vs)))

def mean(weights,vs):
    return plus(*(scale(q,v) for q,v in zip(weights,vs)))

def encode(p,h):
    w=sum(p)
    a=(w/7-p[0]+16*h, *(w+x for x in p[1:6]), w+h)
    return scale(Q(1,32),(*a,32*w-sum(a)))

def decode(b):
    w=sum(b)
    h=32*b[6]-w
    p=(w/7+16*h-32*b[0], *(32*x-w for x in b[1:6]))
    return (*p,w-sum(p)),h

def mv(M,v):
    return tuple(sum(a*b for a,b in zip(row,v)) for row in M)

def solve(A,b):
    rows=[[*r,x] for r,x in zip(A,b)]
    for j in range(len(b)):
        k=next(i for i in range(j,len(rows)) if rows[i][j])
        rows[k],rows[j]=rows[j],rows[k]
        rows[j]=scale(1/rows[j][j],rows[j])
        for i in range(len(rows)):
            if i!=j and rows[i][j]:
                rows[i]=plus(rows[i],scale(-rows[i][j],rows[j]))
    x=tuple(r[-1] for r in rows)
    assert mv(A,x)==b
    return x

def transitions(skew):
    def act(j,b):
        p,h=decode(b)
        if j:
            p=tuple((p[(k-j)%7]+sum(p)*(Q(k==0) if skew else Q(1,7)))/2 for k in range(7))
        return encode(p,h/2)
    return [list(zip(*(act(j,e(8,k)) for k in range(8)))) for j in range(7)]

def exercise(mats,pi,c,source):
    tau=c/2
    def step(v):
        return scale(tau,plus(*(mv(M,v) for M in mats)))
    A=list(zip(*(plus(x,scale(-1,step(step(step(x))))) for x in (e(8,j) for j in range(8)))))
    a=encode(pi,Q(1))
    initial=scale(tau if source else 1,a)
    level0=solve(A,initial)
    levels=[level0,step(level0),step(step(level0))]
    h=[scale(tau,mv(mats[i%7],levels[i//7-1])) for i in range(21)]
    h[0]=plus(h[0],initial)
    for l in range(3):
        assert plus(*h[7*l:7*l+7])==levels[l]
    out=[list(range((7*(i//7+1))%21,(7*(i//7+1))%21+7)) for i in range(21)]
    if source:
        out.append([0])
        h.append((Q(1),))
    def apply(i,k,v):
        return scale(v[0],a) if i==21 else mv(mats[k%7],v)
    for i,b in enumerate(h):
        p,t=decode(b) if i<21 else (pi,Q(1))
        assert min(p)>=0 and Q(15,128)*sum(p)<=t<=sum(p)
        if i<21:
            rhs=plus(*(scale(tau,apply(j,i,h[j])) for j in range(len(h)) if i in out[j]))
            if i==0 and not source:
                rhs=plus(rhs,a)
            assert rhs==b
    N=len(h)
    nx=sum(map(len,h))
    rootx=({168:Q(1)} if source else dict(enumerate(a)))
    rooty=21 if source else 0
    tensor=[[Q(0)]*N for _ in range(nx)]
    weights=[]
    edge0=[]
    def record(w,x,y):
        assert w>=tau**5/448
        assert sum(x.values())==sum(y.values())==1
        assert max(map(abs,x.values()))<=2 and max(map(abs,y.values()))<=2
        weights.append(w)
        for j,s in x.items():
            for k,t in y.items():
                tensor[j][k]+=w*s*t
    for i,b in enumerate(h):
        r=1-c*len(out[i])
        for l,bl in enumerate(b):
            x={8*i+l:1/r}
            for k in out[i]:
                for j,t in enumerate(apply(i,k,e(len(b),l))):
                    x[8*k+j]=-c*t/r
            record(r*bl,x,{i:Q(1)})
        for k in out[i]:
            v=apply(i,k,b)
            for l,t in enumerate(v):
                record(tau*t,{8*k+l:Q(1)},{i:Q(2),k:Q(-1)})
                if i==21:
                    edge0.append(tau*t)
    assert (nx,N,len(weights))==((169,22,1353) if source else (168,21,1344))
    assert sum(weights)==1
    for j in range(nx):
        for k in range(N):
            assert tensor[j][k]==(rootx.get(j,0) if k==rooty else 0)
    if source:
        assert decode(scale(1/tau,edge0))==(pi,Q(1))
    return weights

def main():
    assert __debug__
    assert 1+4*Q(24,5)/56==Q(47,35)<2
    for j in range(8):
        assert encode(*decode(e(8,j)))==e(8,j)
    for n in [2,8,40,250]:
        excess=Q(1,2**n)
        pi=(Q(1,7)+excess,Q(6,7)-excess)+(Q(0),)*5
        assert encode(pi,Q(1,2**(n+4)))[0]==0
        assert encode(pi,Q(1,2**(n+5)))[0]<0
    starts=[e(7,j) for j in range(7)]
    extras=[(Q(1,7),)*7,tuple(Q(j,28) for j in range(1,8))]
    for skew in (False,True):
        mats=transitions(skew)
        for j in range(7):
            for a in starts:
                b=encode(a,Q(1))
                for _ in range(4):
                    b=mv(mats[j],b)
                    assert min(b)>=Q(1,224)
        for source in (True,False):
            for c in (Q(1,56), Q(1,896)):
                basis=[exercise(mats,pi,c,source) for pi in starts]
                for pi in extras:
                    assert tuple(exercise(mats,pi,c,source))==mean(pi,basis)
                print("passed", "skew" if skew else "uniform refresh",
                      "source" if source else "core", c, "9 starts")
    print("All 72 exact flows, masses, tensor identities and mixture checks passed.")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    main()
