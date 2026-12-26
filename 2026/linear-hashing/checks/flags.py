"""Exact finite checks of the affine sampling step. Run with Python 3."""

from collections import Counter, defaultdict
from itertools import product
from math import prod


def field_operations(q):
    if q == 4:
        # Binary coefficients with a^2 = a + 1 in F_4.
        def multiply(x, y):
            z = (x if y & 1 else 0) ^ ((x << 1) if y & 2 else 0)
            return z ^ 7 if z & 4 else z

        return int.__xor__, multiply
    assert q in {2, 3}
    return lambda x, y: (x + y) % q, lambda x, y: (x * y) % q


def check(q, n, m, b):
    """Check b=1, m=2 for all maps, all affine lines and all kernel flags."""
    assert (m, b) == (2, 1)
    add, mul = field_operations(q)
    X = list(product(range(q), repeat=n))
    Y = list(product(range(q), repeat=m))
    zero = (0,) * m

    def dot(x, y):
        v = 0
        for r, s in zip(x, y):
            v = add(v, mul(r, s))
        return v

    def translate(a, d, c):
        return tuple(add(x, mul(z, c)) for x, z in zip(a, d))

    flats = {frozenset(translate(a, d, c) for c in range(q))
             for d in Y if d != zero for a in Y}
    assert len(flats) == q * (q + 1)
    paircounts = Counter((y, z) for B in flats for y in B for z in B if y != z)
    assert len(paircounts) == len(Y) * (len(Y) - 1)
    assert set(paircounts.values()) == {1}

    forms = [tuple(dot(r, x) for x in X) for r in X]
    hist = Counter()
    maps = 0
    for rows in product(forms, repeat=m):
        fibers = defaultdict(int)
        for i, y in enumerate(zip(*rows)):
            fibers[y] |= 1 << i
        if len(fibers) != len(Y):
            continue
        maps += 1
        C = fibers[zero]
        for B in flats:
            W = sum(fibers[y] for y in B)  # disjoint bit masks
            hist[W, C] += 1

    assert maps == prod(q**n - q**i for i in range(m))
    gl = prod(q**m - q**i for i in range(m))
    assert set(hist.values()) == {gl}
    assert len(hist) * gl == maps * len(flats)
    eligible = Counter(W for W, _ in hist)
    assert len(eligible) == (q**n - 1) // (q - 1) * q
    assert set(eligible.values()) == {(q**(n-1) - 1) // (q - 1)}
    print(f"F_{q}, n={n}, m={m}, b={b} | {maps} surjections | "
          f"{len(hist)} pairs (W,C) | {gl} occurrences each | "
          f"{next(iter(eligible.values()))} kernels per W")


if __name__ == "__main__":
    for size, dimension in [(2, 3), (2, 4), (3, 3), (3, 4), (4, 3)]:
        check(size, dimension, 2, 1)
