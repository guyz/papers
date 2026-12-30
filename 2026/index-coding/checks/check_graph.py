"""Interpolate entire broadcast columns after a nonzero shift of two copies."""
from itertools import combinations
from math import comb
from random import Random


def interpolate(values, n, prime):
    """Squarefree coefficients on the Boolean cube by subset inversion."""
    coeffs = list(values)
    for i in range(n):
        bit = 1 << i
        for mask in range(1 << n):
            if mask & bit:
                coeffs[mask] = (coeffs[mask] - coeffs[mask ^ bit]) % prime
    return coeffs


def trial(s, h, prime):
    n = 2 * s
    m = s // h
    u = prime
    while u <= m:
        u *= prime
    c = (-pow(h, -1, u)) % u
    rng = Random(1000 * s + 100 * h + prime)
    vertices = [sum(1 << i for i in subset) for subset in combinations(range(n), s)]
    files = [(x, j) for x in rng.sample(vertices, 9) for j in range(2)]
    original = {key: rng.randrange(prime) for key in files}
    shifts = {key: rng.randrange(1, prime) for key in files}
    # Each expression includes a product that mixes the two file positions.
    polys = {}
    for t in range(1, 4):
        polys[t] = [(1, files[:t])]
        for _ in range(12):
            polys[t].append((rng.randrange(prime), rng.choices(files, k=rng.randrange(t+1))))
    values = {t: [] for t in polys}
    for y in range(1 << n):
        shifted = {}
        for key in files:
            x, _ = key
            # Off the s-layer the polynomial extension counts Y minus X.
            gap = (y & ~x).bit_count()
            factor = comb(m + c * gap, m) % prime
            shifted[key] = (original[key] + factor * shifts[key]) % prime
            if y == x:
                assert (shifted[key] - original[key]) % prime == shifts[key]
            elif y.bit_count() == s and gap % h == 0:
                assert shifted[key] == original[key]
        for t, terms in polys.items():
            total = 0
            for scalar, support in terms:
                term = scalar
                for key in support:
                    term *= shifted[key]
                total += term
            values[t].append(total % prime)
    for t in polys:
        coeffs = interpolate(values[t], n, prime)
        deg = max((j.bit_count() for j, v in enumerate(coeffs) if v), default=0)
        assert deg <= m*t
        print(f"s={s} h={h} F{prime} t={t} degree={deg} bound={m*t} evaluations={1<<n}")


if __name__ == "__main__":
    for params in [(6, 3, 2), (6, 2, 3), (5, 4, 5)]:
        trial(*params)
