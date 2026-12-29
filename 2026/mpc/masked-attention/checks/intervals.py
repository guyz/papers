"""Reference checks for the interval layout and terminal evaluations, using only Python."""
from collections import defaultdict
from random import Random
p=2**127-1

def plan(rows, intervals):
    # An interval specifies the query label and key at a half-open range of rows.
    start = [[] for _ in rows]
    stop = [[] for _ in range(len(rows)+1)]
    for h,key,a,b in intervals:
        assert 0 <= a < b <= len(rows)
        start[a].append((b,h,key))
    free=[]
    width=0
    events=[]
    assigned=[]
    for x in range(len(rows)):
        updates=[]
        for j,h,key in stop[x]:
            free.append(j)
            updates.append((-1,j,h,key))
        for b,h,key in start[x]:
            if not free:
                free.append(width)
                width+=1
            j=free.pop()
            stop[b].append((j,h,key))
            assigned.append((h,key,x,b,j))
            updates.append((1,j,h,key))
        events.append(updates)
    return width,events,assigned

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%p

def weights(rng,n):
    a=[1]
    while len(a)<n:
        x=rng.randrange(p)
        a=[y*z%p for y in a for z in (1-x,x)]
    return a

def check(rows, intervals, expected, n, rng):
    width,events,assigned=plan(rows,intervals)
    assert width==max(map(len,expected))
    d=5
    q,k,v=([[rng.randint(-127,127) for _ in range(d)]for _ in range(n)]for _ in range(3))
    m=[rng.randrange(1000)for _ in range(n)]
    a,b=weights(rng,n),weights(rng,d+1)
    val=[dot([1]+y,b) for y in v]
    r=rng.randrange(p)
    rho,sigma=weights(rng,len(rows)),weights(rng,width)
    # Enumerate actual pairs to provide a reference for testing only.
    direct_n=direct_gap=0
    buckets=defaultdict(int)
    slots=[{}for _ in rows]
    for h,key,l,u,j in assigned:
        for x in range(l,u):
            assert j not in slots[x]
            i=rows[x][h]
            slots[x][j]=(i,key)
            gap=(m[i]-dot(q[i],k[key]))%p
            cost=rho[x]*sigma[j]%p
            direct_n+=cost*a[i]*val[key]
            direct_gap+=cost*gap
            buckets[gap]+=a[i]*val[key]
    assert [sorted(s.values())for s in slots]==[sorted(e)for e in expected]
    # At an unoccupied slot use numerator zero and denominator r.
    assert sum(rho)%p==sum(sigma)%p==1
    # Sweep using vector sums only. No per-pair scores occur on this path.
    fast_n=fast_gap=0
    sums=[[0]*(d+2) for _ in rows[0]]
    for x,updates in enumerate(events):
        for sign,j,h,key in updates:
            c=sign*sigma[j]
            for t,value in enumerate([1,val[key]]+k[key]):
                sums[h][t]=(sums[h][t]+c*value)%p
        for h,i in enumerate(rows[x]):
            mass,proj,*keys=sums[h]
            fast_n+=rho[x]*a[i]*proj
            fast_gap+=rho[x]*(mass*m[i]-dot(q[i],keys))
    assert (r-fast_gap)%p==(r-direct_gap)%p and fast_n%p==direct_n%p
    table={g:rng.randrange(p) for g in buckets}
    projected=sum(a[i]*val[j]*table[(m[i]-dot(q[i],k[j]))%p] for e in expected for i,j in e)
    assert (projected-sum(v*table[g]for g,v in buckets.items()))%p==0

def run():
    rng=Random(16384256)
    total=0
    for n in (2,4,8,16,32,64):
        rows=[[x,n-1-x]for x in range(n//2)]
        # At x the top row takes keys 1 through x and the bottom row 0 through n-1-x.
        tri=[(0,j,j,n//2) for j in range(1,n//2)]
        tri.extend((1,j,0,min(n//2,n-j))for j in range(n))
        ref=[[(i,j) for h,i in enumerate(pair)for j in range(1-h,i+1)] for pair in rows]
        check(rows,tri,ref,n,rng)
        total+=1
        for w in range(1,n+1):
            window=[(0,j,j,min(n,j+w))for j in range(n)]
            ref=[[(i,j) for j in range(max(0,i+1-w),i+1)]for i in range(n)]
            check([[i]for i in range(n)],window,ref,n,rng)
            total+=1
        for _ in range(40):
            rows=[[x]for x in range(n)]
            chosen=[{i}for i in range(n)]
            for key in range(n):
                for _ in range(2):
                    l=rng.randrange(key,n)
                    for x in range(l,rng.randrange(l+1,n+1)):chosen[x].add(key)
            runs=[]
            for key in range(n):
                l=None
                for x in range(n+1):
                    if x<n and key in chosen[x]:
                        if l is None:l=x
                    elif l is not None:
                        runs.append((0,key,l,x))
                        l=None
            ref=[[(i,j)for j in keys]for i,keys in enumerate(chosen)]
            check(rows,runs,ref,n,rng)
            total+=1
    print('mask checks passed',total)
if __name__=='__main__':run()
