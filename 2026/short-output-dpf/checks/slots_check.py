"""Checks the coupled lists, type substitution and matching completion.
The small end-to-end instance supplies extra disjoint reserve components
explicitly instead of using the asymptotic sampling bound.
"""
from collections import Counter, defaultdict
from itertools import product
from random import Random

# Opposite edge pairs in a six-cycle plus one separate edge per label.
graph = [{0:0,1:2}, {0:1,2:2}, {1:1,2:0}]
for j, matching in enumerate(graph):
    matching[3+j] = 3+j
n, N = 6, len(graph)
tests, targets = range(N), range(-1,N)
lefts = [set(e.keys()) for e in graph]
rights = [set(e.values()) for e in graph]
rng = Random(173315)
for i in tests:
    assert len(graph[i]) == len(rights[i])
    for a,b in graph[i].items():
        assert [y for y in tests if a in lefts[y] and b in rights[y]] == [i]

def reply(x,side,y):
    hit=(lefts,rights)[side][y]
    return next((j for j,v in enumerate(x) if v in hit), len(x)+side)

def kind(t,x):
    mask = tuple(j for j,v in enumerate(x) if v is not None)
    j = reply(x,1,t) if t>=0 else len(x)
    return (mask,j,x[j] if j<len(x) else None)

def next_pairs(t,done):
    if t<0 or done:
        return [(i,None,done) for i in range(n)]+[(None,i,done) for i in range(n)]
    return ([(a,b,True) for a,b in graph[t].items()]
            +[(a,None,False) for a in range(n) if a not in lefts[t]]
            +[(None,b,False) for b in range(n) if b not in rights[t]]
            +[(None,None,False)]*len(graph[t]))

def check_law(L):
    expected=Counter(product(list(range(n))+[None]*n,repeat=L))
    checked=0
    for t in targets:
        marginal=[Counter(),Counter()]
        types=defaultdict(set)
        valid=set()
        for coins in product(range(2*n),repeat=L):
            done=False
            x,y=[],[]
            for coin in coins:
                a,b,done=next_pairs(t,done)[coin]
                x.append(a)
                y.append(b)
            x,y=tuple(x),tuple(y)
            marginal[0][x]+=1
            marginal[1][y]+=1
            h=kind(t,y)
            types[h].add(y)
            if t<0 or done:
                valid.add((x,h))
        assert marginal[0]==marginal[1]==expected
        for x,h in valid:
            for y in types[h]:
                for i in tests:
                    assert (reply(x,0,i)==reply(y,1,i))==(i==t)
                    checked+=1
    print(f"List law L={L}, {len(targets)*(2*n)**L} equal-weight outcomes, "
          f"both exact marginals, {checked} tests after all allowed substitutions.")

def provisional(x,t):
    vals=[]
    hit=False
    for v in x:
        _,b,hit=rng.choice([e for e in next_pairs(t,hit) if e[0]==v])
        vals.append(b)
    return tuple(vals), t<0 or hit

def repair_test(m,L):
    assert L>=2*N and m%2**N==0
    def sample():
        return tuple(rng.choice(list(range(n))+[None]*n) for j in range(L))
    X,Y=[sample() for i in range(m)],[sample() for i in range(m)]
    partial=set()
    holes=[]
    for t in targets:
        buckets=defaultdict(list)
        for b,y in enumerate(Y):
            buckets[kind(t,y)].append(b)
        for a,x in enumerate(X):
            y,ok=provisional(x,t)
            group=buckets[kind(t,y)]
            if group:
                b=group.pop()
                if ok:
                    partial.add((t,a,b))
        usedL={a for i,a,b in partial if i==t}
        usedR={b for i,a,b in partial if i==t}
        holes.extend((t,a,b) for a,b in zip(sorted(set(range(m))-usedL),
                                            sorted(set(range(m))-usedR)))
    # Use a separate truth-table component for each hole, plus padding
    # components to reach a full binary cube. These are also genuine lists.
    base=m
    size=1<<(m+len(holes)*(1<<N)-1).bit_length()
    for start in range(m,size,1<<N):
        for k in range(1<<N):
            for side,names in enumerate([X,Y]):
                seq=[None]*L
                for j in tests:
                    v=3+j
                    seq[2*j+(((k>>j)&1)^side)]=v
                names.append(tuple(seq))
            for t in targets:
                partial.add((t,start+k,start+(k^(0 if t<0 else (1<<t)))))
    def old(v,i):
        return reply(X[v],0,i) if v<size else reply(Y[v-size],1,i)
    assert len(X)==len(Y)==size
    for i,x,z in partial:
        for y in tests:
            assert (old(x,y)==old(size+z,y))==(i==y)
    jobs=[]
    for j,(t,a,b) in enumerate(holes):
        off=base+j*(1<<N)
        x=off+rng.randrange(1<<N)
        z=off+((x-off)^(0 if t<0 else 1<<t))
        partial.remove((t,x,z))
        jobs.append((t,a,size+b,x,size+z))
    keep={(t,x,size+z) for t,x,z in partial}
    final=keep.copy()
    for t,a,b,x,z in jobs:
        final.update(((t,x,b),(t,a,z)))
    assert len({(a,b) for i,a,b in final})==len(targets)*size==len(final)
    for t in targets:
        assert {a for i,a,b in final if i==t}==set(range(size))
        assert {b for i,a,b in final if i==t}==set(range(size,2*size))
    colors=[]
    for y in tests:
        ids=list(range(2*size))
        for t,a,b in keep:
            if t==y:
                ids[b]=a
        new={v:old(v,y) for v in ids}
        nbr=defaultdict(set)
        for t,a,b in keep:
            if t!=y:
                nbr[ids[a]].add(ids[b])
                nbr[ids[b]].add(ids[a])
        touched=set()
        for t,a,b,x,z in jobs:
            a,b,x,z=map(ids.__getitem__,(a,b,x,z))
            region={x,z}|nbr[x]|nbr[z]
            assert not (region&touched or region&{a,b} or x==z)
            touched.update(region)
            if t==y:
                assert z not in nbr[x]
                U,V=new[b],new[a]
                for h in nbr[x]|nbr[z]:
                    if new[h]==U:
                        new[h]=L+2
                    elif new[h]==V:
                        new[h]=L+3
                new[x],new[z]=U,V
            else:
                new[x],new[z]=L+2,L+3
        colors.append([new[ids[v]] for v in range(2*size)])
        for t,a,b in final:
            assert (colors[y][a]==colors[y][b])==(t==y)
    codes=[bin(r)[2:].zfill(2*r.bit_length()-1) for r in range(1,L+5)]
    assert all(not u.startswith(v) for u in codes for v in codes if u!=v)
    for t in targets:
        for y in tests:
            for side in (1,2):
                law=Counter(colors[y][e[side]] for e in final if e[0]==t)
                assert law==Counter(colors[y][(side-1)*size:side*size])
    print(f"Sample size {m}, L={L}, {len(jobs)} repairs, {size} final keys per side, "
          f"{len(final)*N} edge tests, all marginals uniform, prefix-free replies.")

if __name__=='__main__':
    check_law(4)
    for L in [6,8,10]:
        repair_test(128,L)
    print("All checks passed.")
