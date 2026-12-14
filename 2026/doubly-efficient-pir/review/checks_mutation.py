#!/usr/bin/env python3
"""Referee's sensitivity test for check 4 of checks.py (the flag expansion of Lemma A.1).

For each summand (t; sigma) of the list, the script removes it and tests the identity (A.1)
again on the same family of random functions g that checks.py uses. The identity must hold
with the full list and must fail for at least one g once a summand is removed. A summand that
no g can see would make the identity test in checks.py blind to it.
"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from checks import flag_expand, par, Stats

random.seed(7)

def random_g(m, D, k, low):
    terms = []
    for _ in range(random.randrange(1, 5)):
        deg = random.randrange(0, k + 1)
        coords = random.sample(range(low), deg)
        ys = [random.getrandbits(low) | (random.getrandbits(m) if random.random() < .3 else 0)
              for _ in range(D)]
        if random.random() < .5:
            ys = [y | 1 for y in ys]
        if random.random() < .5 and deg:
            coords[0] = 0
        terms.append((coords, ys))
    def g(t, forms):
        val = 0
        for coords, ys in terms:
            v1 = 1
            for c in coords: v1 &= t >> c & 1
            for f, y in zip(forms, ys): v1 &= par(f & y)
            val ^= v1
        return val
    return g

def check(h, D, trials=600):
    Stats.splits = 0; Stats.maxlevel = 0
    m, lst = flag_expand(h, D)
    k = h - 1
    low = max(Stats.maxlevel + 6, 12)
    seen = [False] * len(lst)
    for _ in range(trials):
        g = random_g(m, D, k, low)
        vals = [g(t, forms) for (t, forms) in lst]
        total = 0
        for v in vals: total ^= v
        assert total == g(1, [1] * D), "identity (A.1) fails on the full list"
        for i, v in enumerate(vals):
            if v: seen[i] = True              # removing summand i flips the right side for this g
    missed = seen.count(False)
    assert missed == 0, (h, D, missed)
    print(f"  h={h} D={D}: {len(lst)} summands, each removal breaks (A.1) for some of {trials} random g")

if __name__ == "__main__":
    for h, D in [(2, 4), (2, 5), (2, 6), (3, 3), (3, 4)]:
        check(h, D)
    print("MUTATION CHECKS PASSED")
