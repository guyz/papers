"""Generate ordered support lists and verify the interval separation argument."""
from itertools import combinations
from random import Random
from math import comb
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
rng=Random(47102)
stats=Counter()

def run(r):
    h=8*r*r+4
    # Blocks straddle intervals when an interval starts inside a block.
    length=rng.randrange(11,22)
    blocks=(h*length+2)//3
    types={i: {j//length for j in range(3*i,min(h*length,3*i+3))}
           for i in range(blocks)}
    marked={i for i,x in types.items() if len(x)>1}
    assert len(marked)<h
    column=[next(iter(types[i])) for i in range(blocks)]
    word=[{(0,i)} for i in sorted(rng.sample(range(blocks),blocks//3))]
    def verify(end):
        last=[-1]*end
        for slot in word:
            for s,b in slot:
                if b in marked:
                    continue
                assert column[b]>=last[s]
                last[s]=column[b]
            for s in range(end):
                assert len({column[b] for j,b in slot if j==s and b not in marked})<=1
    verify(1)
    for source in range(1,r):
        size=rng.randrange(1,5)
        groups=[set.union(*word[k:k+size]) for k in range(0,len(word),size)]
        for s in range(source):
            mixed=0
            for group in groups:
                ids={b for j,b in group if j==s and b not in marked}
                if len({column[b] for b in ids})>1:
                    mixed+=1
                    marked.update(ids)
            assert mixed<h
            stats["mixed batches"]+=mixed
        slots=sorted(rng.choices(range(len(groups)),k=blocks//3))
        stats["repeated batch indices"]+=len(slots)-len(set(slots))
        incoming=sorted(rng.sample(range(blocks),len(slots)))
        word=[]
        for u,b in zip(slots,incoming):
            kind=rng.randrange(3)
            word.append((groups[u] if kind!=1 else set()) |
                        ({(source,b)} if kind!=2 else set()))
        verify(source+1)
    touched=set()
    for slot in word:
        ids={column[b] for _,b in slot if b not in marked}
        touched.update(combinations(sorted(ids),2))
    assert len(touched)<=comb(r,2)*(2*h-1)<comb(h,2)
    x,y=next(pair for pair in combinations(range(h),2) if pair not in touched)
    for slot in word:
        assert not {x,y} <= {column[b] for _,b in slot if b not in marked}
    stats["terms"]+=1

def smaller_transforms():
    # Count the admissible prefixes with a four-symbol suffix exactly.
    # Bound relative to W_m by splitting at 11d/12 as in the paper.
    for d in range(12,301):
        m=(5*d+5)//6
        baseline=comb(d,m)*4**m
        layers=sum(comb(d+1,v)*4**v for v in range(m,d+1))
        if d<35:
            direct=sum(4**k*sum(comb(d-k,v)*4**v
                       for v in range(max(0,m-k),d-k+1)) for k in range(d+1))
            assert direct==layers
        assert layers<=60*baseline+(d+1)*sum(
            comb(d,v)*4**v for v in range(max(m,11*d//12+1),d+1))
        stats["layer sums"]+=1

if __name__=="__main__":
    for _ in range(40):
        for r in range(2,8):
            run(r)
    smaller_transforms()
    print(dict(stats))
