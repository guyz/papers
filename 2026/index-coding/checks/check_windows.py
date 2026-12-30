"""Exhaustive local checks and an exact pattern counter for the cyclic window code."""
from itertools import product
from collections import defaultdict
from random import Random

def marked(w,a,H):
    return w[0]!=w[-1] and any(w[:a]) and any(w[-a:]) and bytes(H) not in w

def completions(w,d,r,a,H):
    k=len(w)
    if not marked(w,a,H): return
    i=w[1:1+r].find(bytes(a))
    j=w[k-1-r:k-1].rfind(bytes(a))
    if i<0 or j<0: return
    A=i+a
    B=r-j
    x=bytearray(d)
    x[:k]=w
    x[k:k+A]=w[1:1+A]
    x[d-B:]=w[k-1-B:k-1]
    free=[v for u in range(k+r+H,d-r-r-H+1,r+H) for v in range(u,u+r)]
    assert len(free)==r*((d-k-2*r-H)//(r+H))
    return x,free

def exhaustive(q,k,d,a,H):
    r=min(k,d-k)//4
    R=C=0
    assert H>a and r+2*H<=k+1
    for pat in product(range(q),repeat=k):
        w=bytes(pat)
        base=completions(w,d,r,a,H)
        if not base:continue
        x,free=base
        R+=1
        for values in product(range(q),repeat=len(free)):
            for j,v in zip(free,values): x[j]=v
            u=x+x
            assert [t for t in range(d) if marked(u[t:t+k],a,H)]==[0]
            assert x[:k]==w
            C+=1
    assert R and C==R*q**len(free)
    if q==2: assert R==count(k,r,a,H)
    print(f'  q={q} k={k} d={d} a={a} H={H} R={R} M={q**len(free)} checked={C}')

def count(k,r,a,H):
    # State stores first bit, trailing zeros, and flags for both required runs.
    states={(0,1,False,False):1,(1,0,False,False):1}
    for i in range(1,k):
        new=defaultdict(int)
        for (first,z,l,rgt),n in states.items():
            for b in ([1-first] if i==k-1 else [0,1]):
                t=z+1 if b==0 else 0
                if t>=H or (i in (a-1,k-1) and t>=a):continue
                L=l or (t>=a and a<=i<=r)
                R=rgt or (t>=a and k-1-r+a-1<=i<=k-2)
                new[first,t,L,R]+=n
        states=new
    assert a>=2
    return sum(n for (_,_,l,rgt),n in states.items() if l and rgt)

def finite_bounds(k):
    d=2*k+1
    N=1<<d
    r=k//4
    H=r//2
    # A larger H excludes fewer patterns. All calculations before reporting ratios are exact.
    f=r*((d-k-2*r-H)//(r+H))
    assert f>=r and (1<<f)>4*k*k*d  # sufficient since ln(N) < d
    R,a=max((count(k,r,a,H),a) for a in range(2,min(k.bit_length()+1,H)))
    S=d*R
    D=1+d*(1<<(k-1))
    L=((k+1)*N+k*S-1)//(k*S)
    assert L*D>=N
    print(f'  k={k} a={a} H={H} f={f} upper/lower={L*D/N:.5f}')

def original_offsets():
    rnd=Random(399)
    k,d,r,a,H=16,33,4,2,4
    group=[]
    translation=[rnd.randrange(2) for _ in range(d)]
    for p in product((0,1),repeat=k):
        base=completions(bytes(p),d,r,a,H)
        if base:
            pat,free=base
            for j in range(d):
                for t in free:pat[t]=rnd.randrange(2)
                orig=[0]*d
                for t in range(d): orig[2*t%d]=pat[(t-j)%d]^translation[t]
                group.append((sum(b<<i for i,b in enumerate(orig)),(2*j-1)%d))
        if len(group)>=2500:break
    for x,i in group:
        win=sum(1<<((i+1+2*t)%d) for t in range(k))
        assert sum(((x^y)&win)==0 for y,_ in group)==1
    print(f'  translated bin size={len(group)} original odd-offset tests including self={len(group)**2}')

if __name__=='__main__':
    print('All words, all free symbols and all competitor starts for the fixed slot start 0')
    for params in [(2,12,25,2,3),(2,16,33,2,4),(2,14,29,2,3),(2,12,29,2,3),(2,12,34,2,3),(3,9,20,1,2),(3,10,18,1,2),(4,8,17,1,2)]:
        exhaustive(*params)
    original_offsets()
    print('Finite Hall bounds by exact DP with eta=1/k, one copy')
    for k in (96,128,192,256,512):finite_bounds(k)
