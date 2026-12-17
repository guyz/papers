"""Independent finite checks of the formulas. Python 3.10 or later."""
from itertools import combinations, product
from functools import reduce
from operator import xor
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

J = range(8)
A = [a for size in (2, 3) for a in combinations(J, size)]
I = [(j,) for j in J] + A
assert len(A) == 84 and len(I) == 92


def mask(indices):
    return sum(1 << i for i in indices)


def parity(seq):
    return reduce(xor, seq, 0)


def bit(x, j):
    return (x >> j) & 1


def family(s, x):
    y = [0] * 8
    if len(s) == 2:
        p, q = s
        y[p] = bit(x, q)
        triples = [(*s, r) for r in J if r not in s]
    else:
        triples = [s]
    for p, q, r in triples:
        y[p] ^= bit(x, q) & bit(x, r)
        y[q] ^= bit(x, r) & bit(x, p)
        y[r] ^= bit(x, p) & bit(x, q)
    return y


def test_labels():
    # Pack all eight targets for one s as the bits of one byte.
    for s in A:
        direction = mask(s)
        f = [family(s, x) for x in range(256)]
        tables = {i: [] for i in I}
        for x, row in enumerate(f):
            for j, b in enumerate(row):
                tables[j,].append(direction * b)
            for a in A:
                tables[a].append((x if a == s else 0) ^ (direction * parity(row[j] for j in a)))
        for i in I:
            v = mask(i)
            for x in range(256):
                rep = x ^ (bit(x, i[0]) * v)
                assert tables[i][rep] == tables[i][x ^ v] == tables[i][x]
        for a in A:
            for x in range(256):
                val = tables[a][x] ^ parity(tables[j,][x] for j in a)
                assert val == (x if a == s else 0)
    print("Quadratic reconstruction and quotient invariance passed for 672 targets and all 256 inputs.")


def test_gates():
    for width in (1, 2, 3):
        for row in product(range(2), repeat=2+2*width):
            q = row[:2]
            pads = list(zip(row[2::2], row[3::2]))
            d = [a ^ b ^ q[0] ^ q[1] for a, b in pads]
            e = q[0] ^ parity(a for a, _ in pads)
            for sel in product(range(2), repeat=width):
                out = e ^ parity(pads[j][b] ^ (b * d[j]) for j, b in enumerate(sel))
                assert out == q[parity(sel)]
    print("XOR gate identities passed on all bit inputs up to fan-in three.")


def test_cost():
    points = [16, 31, 48, 49, 50, 342, 343, 344, 2400, 2401]
    for k in points:
        lam = 2**k
        t = cost = 0
        while 7**(t+1) <= k:
            t += 1
            cost = 8*cost + 9*644**t
        m, n, length, w = (i**t for i in (92, 84, 8, 7))
        assert cost + 2*m*w <= 32*m*w
        assert Fraction(m, n*length) == Fraction(23, 168)**t
        assert (m*w)**2 <= k**5 * length**2
        h = 2*lam//length+1
        K, r, s = h*length, 128*lam, k+7
        d = (16*lam//n+1)*n
        assert 2*lam <= K <= 3*lam and r//8 <= d <= r//4 and r == 2**s
        for N in (0, 1, d*s-1, d*s, d*s+1, lam*k**4, lam**2):
            c = N//(d*s)+1
            M = d*s*(c+2)
            assert M % n == 0 and N <= M <= N + 192*lam*k
            extra = 6*lam*(K+r)+r*s*(c+2)+d*s*c+6*lam+N+2*d*s*(1+K)+2*r*s+1
            assert extra <= 10*N + 4000*lam**2*k
        # Exponents in base 2 for terms of the consistency bound.
        assert max(-r//8, 2*K-s*d, 2*K+r-s*(r//8)) <= -(3*lam//2)
    print("Exact cost, rounding and error checks passed at 70 parameter choices.")


if __name__ == "__main__":
    test_labels()
    test_gates()
    test_cost()
