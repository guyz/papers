"""Exhaust small colorings, then stress the two ordered-word invariants."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil, comb
from random import Random

rng = Random(87108)
counts=Counter()

def coloring(k):
    pairs=list(combinations(range(k+1),2))
    for colors in product(range(k),repeat=k+1):
        matches=[(i,j) for i,j in pairs if colors[i]==colors[j]]
        assert matches and min(matches)==matches[0]
        counts['owner assignments']+=1
        counts['terms where summing every match would overcount']+=len(matches)>1


def monotone(slots):
    last={}
    for labels in slots:
        for path,x in labels.items():
            assert last.get(path,-1)<=x
            last[path]=x


def packet(slots,width,n,depth):
    # A fixed path includes the packet offset. Repeating the same
    # entire old packet must NOT make a coordinate go backwards.
    new=[]
    for off in range(0,len(slots),width):
        entry={}
        for j,s in enumerate(slots[off:off+width]):
            entry.update({(depth,j,t):x for t,x in s.items()})
        for _ in range(rng.randrange(5)):
            new.append(entry.copy() if rng.randrange(3) else {})
    for i,s in enumerate(new):
        if rng.randrange(3):s[(depth,'raw')]=min(n-1,i*n//len(new))
    monotone(new)
    return new


def encode(slots,W,B,n):
    paths=sorted(set().union(*(s.keys() for s in slots)),key=repr)
    D=max(1,len(paths))
    cutoff=max(1,W//(D*B))
    groups=[]
    current=[]
    wins={}
    charge=Counter()
    for idx,s in enumerate(slots):
        need={path:v//W for path,v in s.items()}
        conflict=[t for t,z in need.items() if t in wins and wins[t]!=z]
        if len(current)==cutoff or conflict:
            if len(current)==cutoff:charge['full']+=1
            else:charge['transition']+=1
            groups.append(current)
            current,wins=[],{}
        current.append(idx)
        wins.update(need)
    if current:groups.append(current)
    assert charge['transition']<=D*ceil(n/W)
    assert len(groups)<=1+D*ceil(n/W)+F(len(slots),cutoff)
    assert charge['full']*cutoff<=len(slots)
    counts['boundaries caused by a window change']+=charge['transition']
    counts['full groups']+=charge['full']
    for ids in groups:
        active=set().union(*(slots[i] for i in ids))
        copies=[{} for i in ids]
        for t in active:
            loc=[idx for idx,i in enumerate(ids) if t in slots[i]]
            vals=[slots[ids[i]][t] for i in loc]
            ws={v//W for v in vals}
            assert len(ws)==1
            base=ws.pop()*W
            offsets=[x-base for x in vals]
            assert offsets==sorted(offsets)
            # Bijection between a weakly increasing list and a subset.
            positions=[j+x for j,x in enumerate(offsets)]
            assert len(set(positions))==len(positions)
            assert max(positions)<W+len(loc)
            for j,i in enumerate(loc):copies[i][t]=base+positions[j]-j
        assert copies==[slots[i] for i in ids]
        counts['slots recovered exactly']+=len(ids)


def separation():
    left,right=1,2
    for _ in range(1000):
        x=[rng.choice((0,left)) for _ in range(rng.randrange(1,18))]
        y=[rng.choice((0,right)) for _ in range(rng.randrange(1,18))]
        for _ in range(4):
            w=rng.randrange(2,6)
            def pass_on(a):
                v=[]
                for i in range(0,len(a),w):
                    deps=0
                    for e in a[i:i+w]:deps|=e
                    assert deps!=3
                    v.extend(rng.choice((0,deps)) for _ in range(rng.randrange(5)))
                return v
            x,y=pass_on(x),pass_on(y)
            assert all((a&2)==0 for a in x) and all((b&1)==0 for b in y)
            counts['cut-preserving passes']+=1


def layout(k,r):
    m=k+1
    s=1<<r
    def spread(x):
        return sum(((x>>i)&1)<<(m*i) for i in range(r))
    # Check the end-to-end split of an inner product over all exterior
    # values, using distinct labels and a repeated request.
    size=s**m
    table=[rng.randrange(9) for _ in range(size)]
    pairs=list(combinations(range(m),2))
    requests=[rng.choice(pairs) for _ in range(3)]
    requests.append(requests[0])
    answers=[]
    for i,j in requests:
        visited=set()
        fwd=0
        rev=[0]*size
        outer=[x for x in range(m) if x not in (i,j)]
        for exterior in product(range(s),repeat=m-2):
            addr=sum(spread(t)<<a for a,t in zip(outer,exterior))
            for x in range(s):
                for y in range(s):
                    z=addr | (spread(x)<<i) | (spread(y)<<j)
                    assert z not in visited
                    visited.add(z)
                    v=(x+sum(exterior)+2*i+1)*(y+prod2(exterior)+3*j+2)
                    fwd+=v*table[z]
                    rev[z]=v
        direct=0
        for z in range(size):
            coords=[sum(((z>>(a+b*m))&1)<<b for b in range(r)) for a in range(m)]
            ext=[coords[l] for l in outer]
            v=(coords[i]+sum(ext)+2*i+1)*(coords[j]+prod2(ext)+3*j+2)
            direct+=v*table[z]
            assert rev[z]==v
        assert len(visited)==size and direct==fwd
        answers.append(fwd%9)
        counts['cyclic entries and transposed outputs']+=size
    assert answers[0]==answers[-1]


def prod2(ext):
    return sum((i+1)*e for i,e in enumerate(ext))


def bounds():
    for k in range(2,161):
        for t in range(1,101):
            tau=F(t,100)
            m=k+1
            for nu,upper in ((min(tau/12,F(1,6*m)),min(tau/2,F(1,m))),(tau/(6*m),tau/m)):
                beta=(nu*F(100,17)+upper)/2
                gamma=(beta*F(17,100)-nu)/3
                assert beta<upper and gamma>0 and nu+gamma<F(17,100)*beta
                assert 3*beta<1 and 2*beta<tau
                counts['exact exponent checks']+=1


if __name__=='__main__':
    for k in range(2,7):coloring(k)
    for trial in range(450):
        n=rng.randrange(100,850)
        lst=[{0:i} for i in range(n)]
        for dep in range(1,rng.randrange(2,5)):
            lst=packet(lst,rng.choice([2,3]),n,dep)
        lst=[s for s in lst if rng.random() < .25]
        D=max(1,len(set().union(*(s.keys() for s in lst))))
        B=rng.randrange(1,4)
        W=rng.randrange(2,19)*D*B
        encode(lst,W,B,n)
    separation()
    bounds()
    for k in range(2,7):layout(k,2)
    for key,x in sorted(counts.items()):print(key,x)
