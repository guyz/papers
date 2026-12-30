"""Exhaust all Boolean polynomials of degree at most three on four inputs and their constant derivatives."""
from itertools import product
from collections import Counter

n=4
X=list(range(1<<n))
basis=[(m.bit_count(),sum(1<<x for x in X if x&m==m)) for m in X if m.bit_count()<=3]
results=Counter()
for coeffs in product((0,1),repeat=len(basis)):
    p=higher=0
    for active,(degree,table) in zip(coeffs,basis):
        if active:
            p^=table
            if degree==3:higher^=table
    for v in X[1:]:
        delta=(p&1)^((p>>v)&1)
        if all(((p>>x)^(p>>(x^v)))&1==delta for x in X):
            assert (higher>>v)&1==0
            results[bool(higher),delta]+=1
print('4-bit inputs, 32768 multilinear polynomials of degree at most three, 15 nonzero shifts each')
print('Pairs with a constant derivative, indexed by nonzero cubic part and derivative',sorted(results.items()))
assert results[True,1]>0
