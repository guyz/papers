"""Compare two actual mask replacements with explicit interpolated binary tables.

This deliberately tests the end of an Alice branch. Each of two roots can
depend on a shared input bit. A preprocessed address selects two Boolean
tables. All database words on the small domain are tested in parallel.
"""
from itertools import product
from functools import cache
from check import parity, bit, mul, ones
from fast_test import expanded
from independent_handoff import Query

if not __debug__:
    raise RuntimeError("Run without -O")

# GF(64) in the binary polynomial basis modulo x^6 + x + 1
def mod(a):
    while a>=64:
        a ^= 67<<(a.bit_length()-7)
    return a

times=[[mod(mul(i,j)) for j in range(64)] for i in range(64)]
inverses=[0]+[times[i].index(1) for i in range(1,64)]

def evaluate(a,x):
    y=0
    for c in reversed(a):
        y=times[y][x]^c
    return y

@cache
def grid(degree):
    points=list(range(degree+1))
    basis=[]
    for x in points:
        coeff=[1]
        for t in points:
            if x==t:
                continue
            coeff=[0]+coeff
            for i in range(len(coeff)-1):
                coeff[i]^=times[t][coeff[i+1]]
        scale=inverses[evaluate(coeff,x)]
        coeff=[times[c][scale] for c in coeff]
        assert all(evaluate(coeff,t)==int(x==t) for t in points)
        basis.append(coeff)
    return basis

# Coordinate z ranges over three bits. The two functions overlap at bit 1.
def roots(z):
    return z&3,z>>1

def lookup_mask(left,right):
    return sum((bit(left,i)&bit(right,j))<<z for z in range(8) for i,j in [roots(z)])

def linear_bit(mask):
    return sum(((db&mask).bit_count()&1)<<db for db in range(256))

stored={(a,b):linear_bit(lookup_mask(a,b)) for a,b in product(range(16),repeat=2)}

def test(seed,y):
    q=Query(y,1,2,1,2,seed,seed==1)
    T,R=4,6
    q.M=32
    slots=[(1,0),(1,1),(2,2),(2,1)]
    rows=[(1,0),(2,1)]
    # In a two-mask branch a shift above T+R cannot match the target
    # after the other shift (at least -R). This is a public omission.
    A=grid(2*(T+2*R))
    Z=grid(T)
    local=[]
    desired=[]
    for side,row in enumerate(rows):
        entries=[]
        masks=[]
        for slot in slots:
            terms=expanded(q,row,slot,R)
            masks.append(bit(q.B(row,slot[0]),slot[1]))
            entries.append({(delta+R,j) for delta,poly in terms.items()
                            if delta<=T+R for j in ones(poly)})
        desired.append(masks)
        local.append(entries)
    answer=0
    for a,z in product(range(len(A)),range(len(Z))):
        # Sum over proposed new indices. H starts at 1 with index zero.
        weight=parity(times[A[a][2*R-c]][Z[z][c]] for c in range(T+1))
        aval=[1]
        zval=[1]
        for _ in range(T+2*R):
            aval.append(times[a][aval[-1]])
            zval.append(times[z][zval[-1]])
        left,right=([parity(times[aval[i]][zval[j]] for i,j in entry)
                     for entry in entries] for entries in local)
        # Split the product through a binary basis, applying the scalar
        # to a projection that extracts the constant basis coefficient.
        for u in range(6):
            f=sum(bit(v,u)<<i for i,v in enumerate(left))
            g=sum((times[times[weight][1<<u]][v]&1)<<i for i,v in enumerate(right))
            answer ^= stored[f,g]
    wanted=sum((desired[0][i]&desired[1][j])<<z for z in range(8) for i,j in [roots(z)])
    assert answer==linear_bit(wanted)
    for fn in (q.RB,q.B):
        fn.cache_clear()
    return int(wanted!=0)

if __name__=="__main__":
    total=sum(test(seed,y) for seed in range(1,6) for y in range(4))
    print("Grid points per case",len(grid(32))*len(grid(4)))
    print("Nonzero resulting record masks",total,"of",20)
    print("Direct versus encoded database answers",20*256)
