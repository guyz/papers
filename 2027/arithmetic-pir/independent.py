"""Check simultaneous mask absorption and the signed tensor identity.

Run with Python 3.11+ and NumPy. The two tests use independent fixed seeds.
The first specializes the absorption equations to slots at exponent one.
The second tests linear maps as arbitrary weights on the entire digit grid.
Neither test constructs the full protocol.
"""

from collections import Counter, defaultdict
from itertools import product
from math import prod
from random import Random

import numpy as np


RINGS = [(2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (5, 2)]


def absorption(p, a, rng, counts):
    """Apply two masks to an existing nontrivial polynomial factor."""
    modulus = p**a

    def draw():
        return rng.randrange(modulus)

    m, limit = 2, 3
    target = m * limit
    radius = target + m
    M = p
    while M <= target + radius * limit:
        M *= p

    # The old dictionary has two bits. The last coefficient pads the degree.
    u = [rng.randrange(2), 1, 0]
    w = draw()
    z, powers = [1], []
    for _ in range(M + 1):
        powers.append(z)
        z = [
            ((z[j] * u[0] if j < len(z) else 0)
             + (z[j - 1] if 0 < j <= len(z) else 0)) % modulus
            for j in range(len(z) + 2)
        ]

    # Only rows through P_M occur for slots at exponent one.
    polys = [[0]] + [[draw() for _ in range(m * j + 1)] for j in range(1, M + 1)]
    polys[-1] = [
        ((polys[1][j // M] if j % M == 0 else 0) + p * draw()) % modulus
        for j in range(m * M + 1)
    ]
    masks = [(v + p * draw()) % modulus for v in polys[1]]
    translated = [(x + w * y) % modulus for x, y in zip(masks, u)]
    assert all((x - y - w * z) % p == 0
               for x, y, z in zip(translated, polys[1], u))

    raw = []
    for i in range(M):
        old = polys[i]
        restored = [(x + w * y) % modulus for x, y in zip(old, powers[i])]
        row = [[draw() for _ in range(m + 1)] for _ in range(m * i + 1)]
        for j, value in enumerate(polys[i + 1]):
            value -= sum(row[l][j - l]
                         for l in range(max(0, j - m), min(j, m * i) + 1))
            b = min(j, m * i)
            row[b][j - b] = (row[b][j - b] + value + p * draw()) % modulus

        for k, vals in enumerate(row):
            left = [(y - x * old[k]) % modulus for y, x in zip(vals, u)]
            right = [(y + w * x * powers[i][k] - x * restored[k]) % modulus
                     for x, y in zip(u, vals)]
            assert left == right
            raw.append((i, k, left))

    # Use one previously deferred S from this same row. Only the powers
    # U^{M-1-i} are needed when e=1. The higher Frobenius factor is one.
    H = raw[0][2]
    digits = [[(j, x % p) for j, x in enumerate(row) if x % p] for row in powers]
    representations = []
    for slot in range(3):
        coeff = defaultdict(int)
        for i, k, poly in raw:
            for j, x in digits[M - 1 - i]:
                shift = k + j - slot * M
                if shift < -radius or shift >= M:
                    continue
                for d, v in enumerate(poly):
                    coeff[shift + d] += x * v
        correction = {}
        for d in range(-target, M):
            difference = ((masks[slot] if d == 0 else 0) - coeff[d]) % modulus
            assert difference % p == 0
            if difference:
                correction[d] = difference // p
        # A term of degree >= M cannot return to the target window.
        terms = {i: x % modulus for i, x in coeff.items() if x % modulus and i < M}
        representations.append((terms, correction))

    # Repeat names as well as mixing them. An earlier sequence contributes
    # an arbitrary number of surviving marks, with one factor of p per mark.
    for i, j in product(range(3), repeat=2):
        for prior in range(a):
            values = Counter()
            for e, f in product(range(2), repeat=2):
                if e + f + prior >= a:
                    continue
                scale = p ** (e + f + prior)
                for k, x in representations[i][e].items():
                    for l, y in representations[j][f].items():
                        if not -m <= k + l <= target:
                            continue
                        for h, v in enumerate(H):
                            values[h + k + l] += x * y * v * scale
            for c in range(target + 1):
                factor = masks[i] * masks[j] * p**prior
                want = ((H[c] if c < len(H) else 0) * factor) % modulus
                assert values[c] % modulus == want
                counts["coefficient identities"] += 1
                counts["nonzero targets"] += bool(want)
                counts["failures replacing H by 1"] += want != ((c == 0) * factor) % modulus


def functionals(p, a, rng, counts):
    """Test the tensor step independently of the implementation of walks."""
    modulus = p**a

    def draw():
        return rng.randrange(modulus)

    grid = list(product(range(p), repeat=2))
    size = len(grid)
    unit = np.eye(size, dtype=np.int64)
    for q in range(1, 6 if p < 5 else 4):
        # Arbitrary values outside the strict-majority promise.
        phi = np.empty([size] * q, dtype=np.int64)
        for words in product(range(size), repeat=q):
            winner = next((s for s in words if words.count(s) * 2 > q), None)
            phi[words] = draw() if winner is None else prod(grid[winner])

        def contract(maps):
            table = phi
            for vec in maps:
                table = vec @ table.reshape((size, -1)) % modulus
            return int(table[0])

        for _ in range(24):
            g = rng.randrange(size)
            actual = [draw() for _ in range(q)]
            delta = [p * draw() % modulus for _ in range(q)]
            plain = [np.array([draw() for _ in range(size)]) for _ in range(q)]
            for i in range(q):
                # I_0(1) is the fused value, actual minus its lift error.
                plain[i][0] = (plain[i][0] + actual[i] - delta[i] - sum(plain[i])) % modulus
            exact = [unit[g] * x for x in actual]
            success = [(u + v * unit[0]) % modulus for u, v in zip(plain, delta)]
            residual = [(x - y) % modulus for x, y in zip(exact, success)]
            assert all(sum(x) % modulus == 0 for x in residual)
            value = contract(success)
            for subset in product(range(2), repeat=q):
                k = sum(subset)
                if not k:
                    continue
                term = contract([residual[i] if b else exact[i]
                                 for i, b in enumerate(subset)])
                if 2 * k < q:
                    assert not term
                    counts["vanishing small subsets"] += 1
                else:
                    value += (-1) ** (k + 1) * term
            want = prod(actual) * prod(grid[g]) % modulus
            assert value % modulus == want
            counts["signed recoveries"] += 1
            bad = value - contract(success) + contract(plain)
            counts["failures omitting success correction"] += bad % modulus != want


if __name__ == "__main__":
    results = Counter()
    first, second = Random(67761), Random(67762)
    for prime, exponent in RINGS:
        for _ in range(6):
            absorption(prime, exponent, first, results)
        functionals(prime, exponent, second, results)
    for key, n in results.items():
        print(f"{key}: {n}")
