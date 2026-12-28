"""Exact certificate verification and ten-answer table generator. Standard library only."""
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from itertools import product
import json
import sys
from check_sampling import weights, t, split, terms

D = F(4,652275)
v = {-2:7, -1:-9, 2:2}
P = weights
P0 = {(i,j): mass+F(v[i]*(j==2)+v[j]*(i==2),49*11596)
      for (i,j),mass in P.items()}


def law(bits):
    """Prior posterior measure of the ordered product. Use the (-1,-1) likelihood."""
    cells = {(0,0):F(1)}
    for bit in bits:
        updated = defaultdict(F)
        for (x,y), old in cells.items():
            for (i,j), mass in (P if bit == '1' else P0).items():
                updated[x+i,y+j] += old*mass*(1-t(i))*(1-t(j))
        cells = updated
    result = defaultdict(F,{(i,j): m/((1-t(i))*(1-t(j))) for (i,j),m in cells.items()})
    assert min(result.values())>0
    for a,b in product([-1,1],repeat=2):
        assert sum(m*(1+a*t(i))*(1+b*t(j)) for (i,j),m in result.items())==1
    return result


def gap(mu):
    h = lambda i: max(F(0),t(i)+F(1,3))
    return sum(m*h(i)*h(j) for (i,j),m in mu.items())-F(1,9)


def desired(bits):
    V = law(bits)
    if bits == '0':
        return V
    g = gap(V)
    assert F(9,100)<g<F(1,10)
    cells = defaultdict(F,{p:D*m for p,m in V.items()})
    for p,m in P.items():
        cells[p] += g*m
    return defaultdict(F,{p:m/(D+g) for p,m in cells.items()})


def transport(old, new, grid):
    """Exhibit actual one-message transitions, with the frozen coordinate fixed.

    Allocate to each old point from the two nearest target points bracketing it.
    The code checks the full coupling and both marginal equations.
    """
    joint = defaultdict(F)
    target = new.copy()
    for x in grid:
        remaining = old[x]
        while remaining:
            i = max(i for i in grid if i<=x and target[i]>0)
            j = min(j for j in grid if j>=x and target[j]>0)
            parts = {i:F(1)} if i==j else {i:(t(j)-t(x))/(t(j)-t(i)),j:(t(x)-t(i))/(t(j)-t(i))}
            amount = min([remaining]+[target[y]/q for y,q in parts.items()])
            assert amount>0
            for y,q in parts.items():
                target[y]-=amount*q
                joint[x,y]+=amount*q
            remaining-=amount
    for x in grid:
        assert sum(joint[x,y] for y in grid)==old[x]
        assert sum(joint[y,x] for y in grid)==new[x]
        assert sum(joint[x,y]*t(y) for y in grid)==old[x]*t(x)
    assert min(joint.values())>=0
    return {p:x for p,x in joint.items() if x}


def mask(points, pairs):
    return format(sum(1<<i for i,p in enumerate(pairs) if p in points),'0%dx'%((len(pairs)+3)//4))


def verify_flow(bits, rows):
    wanted = desired(bits)
    assert gap(wanted)==0
    grid = sorted({i for i,j in wanted}|{0})
    pairs = list(product(grid,repeat=2))
    old = defaultdict(F,{(0,0):F(1)})
    print(f"Certificate {bits} has {len(rows)} positive coefficients.")
    count = 3 if bits=='0' else 5
    assert all(0<=r<count and F(val)>0 for r,i,j,val in rows)
    steps=[]
    for stage in range(count):
        def pos(x,y):
            return (y,x) if stage%2 else (x,y)
        new = old.copy()
        chosen = set()
        for r,i,j,val in rows:
            if r!=stage:
                continue
            x,y=pos(i,j)
            assert (i,j) not in chosen and x in grid[1:-1] and y in grid
            chosen.add((i,j))
            l,h=grid[grid.index(x)-1],grid[grid.index(x)+1]
            c=F(val)
            new[i,j]-=c
            new[pos(l,y)]+=c*(t(h)-t(x))/(t(h)-t(l))
            new[pos(h,y)]+=c*(t(x)-t(l))/(t(h)-t(l))
        assert sum(new.values())==1 and min(new.values())>=0
        step=[]
        for y in grid:
            moves = transport({x:old[pos(x,y)] for x in grid},{x:new[pos(x,y)] for x in grid},grid)
            step.extend((pairs.index(pos(x,y)), pairs.index(pos(z,y)), q) for (x,z),q in moves.items())
        steps.append(step)
        positive={p for p in pairs if new[p]>0}
        print(' ',stage+1,mask(chosen,pairs),mask(positive,pairs))
        old=new
    for i,j in pairs:
        assert old[i,j]+old[j,i]==2*wanted[i,j]
    return grid,steps


def odds(r):
    if r<2:
        raise ValueError("Threshold must be at least two.")
    lam=F(1,r)
    D2=(1-lam)**2*gap(law('00'))+2*lam*(1-lam)*gap(law('01'))+lam**2*gap(law('11'))
    u=2*lam*D*(1+lam/2)/((r-1)*D2)
    assert (r-1)*u/2 > lam*D/D2
    assert -lam*D+(r-2)*u*D2/2+2*((r-1)*u)**2 < -lam*D/(4*r)
    return u


def table(r):
    u=odds(r)
    mix={(i,j):((r-1)*P0[i,j]+P[i,j])/r for i,j in P}
    out={}
    for a,b in product([-1,1],repeat=2):
        row=[1/(1+u)]+[u*mix[i,j]*(1+a*t(i))*(1+b*t(j))/(1+u) for i,j in product(terms,repeat=2)]
        assert len(row)==10 and min(row)>0 and sum(row)==1
        out[f'{a},{b}']=[str(x) for x in row]
    return out


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    assert gap(P0)==0 and gap(P)==-D and F(28**2*2)*D < F(1,4)
    cert=json.loads(Path(__file__).with_name('flows.json').read_text())
    assert sorted(cert)==['0','00','01','11']
    for key,flows in cert.items():
        verify_flow(key,flows)
    print('Mixed pair two-order certificate')
    split(law('01'))
    for r in [2,3,4,5,6,10,50,1000,10**10,10**100]:
        table(r)
    print('All stage couplings and example tables passed exactly.')
    if len(sys.argv)>1:
        r=int(sys.argv[1])
        print(f'For threshold {r} take odds {odds(r)}.')
        print(json.dumps(table(r),indent=2))
