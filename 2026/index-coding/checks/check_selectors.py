"""Check the boundary selection rule and separately build a complete translated matching."""
from collections import defaultdict,Counter
from itertools import product
from math import log,comb
from random import Random

rng=Random(320622)

def selectors(q,r,k,d,H):
    m=r//2
    u=m-H+1
    def words(h):return (bytes(w) for w in product(range(q),repeat=h))
    def parts(x):return tuple(x[j:j+H] for j in range(len(x)-H+1))
    # Build the order by greedy incidence counting among words with distinct parts.
    pending=[v for w in words(m) if len(set(v:=parts(w)))==u]
    order={}
    while pending:
        cnt=Counter(s for v in pending for s in v)
        boundary=Counter(s for v in pending for s in (v[0],v[-1]))
        choose=min(cnt,key=lambda y:boundary[y]/cnt[y])
        assert boundary[choose]*u<=2*cnt[choose]
        order[choose]=len(order)
        pending=[v for v in pending if choose not in v]
    for w in words(H): order.setdefault(w,len(order))
    B=set()
    for w in words(m):
        vals=list(map(order.get,parts(w)))
        if min(vals)==min(vals[0],vals[-1]):B.add(w)
    assert len(B)/q**m<=2/u+comb(u,2)/q**H
    for x in words(r):
        assert any(x[i:i+m] in B for i in range(r-m+1))
    def marked(x):
        if x[0]==x[-1] or bytes(H) in x:return False
        for h in range(H):
            if x[:h]==bytes(h) and x[h:h+m] in B:return False
            if x[k-h:]==bytes(h) and x[k-h-m:k-h] in B:return False
        return True
    assert r==min(k,d-k)//4 and H*2<=r
    n=0
    for _ in range(30000):
        w=bytes(rng.randrange(q) for _ in range(k))
        if not marked(w):continue
        A=next(i for i in range(m,r+1) if w[1+i-m:1+i] in B)
        b=next(i for i in range(m,r+1) if w[k-1-i:k-1-i+m] in B)
        x=bytearray(d)
        x[:k]=w
        x[k:k+A]=w[1:1+A]
        x[d-b:]=w[k-1-b:k-1]
        positions=[t for j in range(k+r+H,d-2*r-H+1,r+H) for t in range(j,j+r)]
        assert len(positions)==r*((d-k-2*r-H)//(r+H)) and positions
        for val in (0,1,None):
            for t in positions:x[t]=rng.randrange(q) if val is None else val
            v=bytes(x+x)
            assert [i for i in range(d) if marked(v[i:i+k])]==[0]
            n+=1
        if n>=900:break
    assert n>=90
    print(f'q={q} d={d} k={k} H={H} m={m} u={u} selected={len(B)}/{q**m}, all {q**r} length-{r} words hit, {n} completions tested at all rotations')

def hadamard(x):
    a=x[:]
    h=1
    while h<len(a):
        for i in range(0,len(a),h*2):
            for j in range(i,i+h):
                a[j],a[j+h]=a[j]+a[j+h],a[j]-a[j+h]
        h*=2
    return a

def matching():
    # This small test uses all private occurrences of two patterns as the initial slots.
    # It exercises matching and decoding independently of asymptotic word selection.
    k=5
    d=2*k+1
    N=2**d
    labels=range(N)
    slots=defaultdict(list)
    tests=[tuple((2*j+2*h)%d for h in range(k)) for j in range(d)]
    masks=[sum(1<<i for i in test) for test in tests]
    for x in labels:
        hits=[]
        for j,test in enumerate(tests):
            w=''.join(str(x>>i&1) for i in test)
            if w in ('01011','10100'):hits.append((j,w))
        if len(hits)==1:slots[hits[0]].append(x)
    S=len(slots)
    M=min(map(len,slots.values()))
    assert all(len(v)==M for v in slots.values())
    assert M*(1-log(2))>log(N)
    L=(2*N+S-1)//S
    present=[0]*N
    for v in slots.values():
        for x in v:present[x]+=1
    assert max(present)==1
    spectrum=hadamard(present)
    edges=[[] for _ in labels]
    weights=[1<<L for _ in labels]
    for i in range(L):
        sums=hadamard([a*b for a,b in zip(hadamard(weights),spectrum)])
        tr=sums.index(max(sums))
        old=sum(weights)
        for slot,v in slots.items():
            for x in v:
                edges[x^tr].append((i,slot))
                weights[x^tr]//=2
        assert (old-sum(weights))*2*N==sums[tr]
        assert (old-sum(weights))*2*N>=old*M*S
    assert min(map(len,edges))>=M
    owner={}
    def augment(x,visited):
        for y in edges[x]:
            if y not in owner:
                owner[y]=x
                return True
        for y in edges[x]:
            if y in visited:continue
            visited.add(y)
            if augment(owner[y],visited):
                owner[y]=x
                return True
        return False
    for x in labels:assert augment(x,set())
    assert set(owner.values())==set(labels)
    groups=defaultdict(list)
    for (i,(j,w)),x in owner.items():groups[i].append((x,j))
    for prime in (2,3,101):
        data=[[rng.randrange(prime) for _ in range(d)] for _ in labels]
        for group in groups.values():
            ans=sum(data[x][(2*j-1)%d] for x,j in group)%prime
            for y,t in group:
                val=ans+data[y][0]-data[y][(2*t-1)%d]
                for x,j in group:
                    if y==x:continue
                    assert (x^y)&masks[j]
                    val-=data[x][(2*j-1)%d]
                assert val%prime==data[y][0]
    print(f'Matching test, Li k={k} N={N} S={S} M={M} translations={L} min_degree={min(map(len,edges))} matched={len(owner)}')
    print(f'All {N} demands recovered over each of F2, F3 and F101. This small schedule tests correctness only.')

if __name__=='__main__':
    selectors(2,18,72,145,5)
    selectors(3,12,48,100,4)
    matching()
