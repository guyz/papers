"""Finite exact checks for the three-party fairness classification.

Use Python 3 with assertions enabled. No third-party dependencies.
The table indices are in lexicographic order with the third input varying fastest.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from sys import argv


def ones(n):
    return (F(1),)*n


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b))


def mul(a, b):
    return tuple(x*y for x, y in zip(a, b))


def scale(c, a):
    return tuple(c*x for x in a)


def dot(a, b):
    return sum(mul(a, b))


def mean(cols):
    return tuple(sum(t)/len(t) for t in zip(*cols))


def residual(v, basis):
    for b in basis:
        v = sub(v, scale(dot(v, b)/dot(b, b), b))
    return v


def orthogonal_basis(seq):
    basis = []
    for v in seq:
        u = residual(v, basis)
        if any(u):
            basis.append(u)
    return tuple(basis)


@lru_cache(None)
def directions(cols):
    return orthogonal_basis(sub(c, cols[0]) for c in cols[1:])


def coordinates(cols, target):
    """Unique solution for independent columns, None otherwise."""
    n = len(cols)
    rows = [list(x) for x in zip(*cols, target)]
    for j in range(n):
        p = next((k for k in range(j, len(rows)) if rows[k][j]), None)
        if p is None:
            return
        rows[p], rows[j] = rows[j], rows[p]
        rows[j] = scale(1/rows[j][j], rows[j])
        for k in range(len(rows)):
            if k != j and rows[k][j]:
                rows[k] = sub(rows[k], scale(rows[k][j], rows[j]))
    if not any(r[-1] for r in rows[n:]):
        return [rows[i][-1] for i in range(n)]


@lru_cache(None)
def face(vertices, h):
    # A vertex belongs to the minimal face iff it can receive positive
    # mass in a convex decomposition of h. Maximizing a coordinate attains
    # its maximum on a basic feasible solution.
    active = set()
    for size in range(1, min(len(vertices), 1+len(h))+1):
        for cols in combinations(vertices, size):
            coeff = coordinates([u+(F(1),) for u in cols], h+(F(1),))
            if coeff and min(coeff) >= 0:
                active.update(c for c, b in zip(cols, coeff) if b > 0)
    assert active
    return directions(tuple(sorted(active)))


def in_dir(u, t):
    return not any(residual(u, t))


def match(h, g, t, s):
    # Equivalent to the bilinear identity, using the affine hulls.
    r = in_dir(sub(ones(len(h)), h), t) or in_dir(g, s)
    assert r == (in_dir(sub(ones(len(g)), g), s) or in_dir(h, t))
    return r


def project(cols, h, t):
    return tuple(residual(mul(sub(ones(len(h)), h), c), t) for c in cols)


def examine(shape, bits, checked=None, eligible=(0, 1, 2)):
    inputs = tuple(range(p) for p in shape)
    data = dict(zip(product(*inputs), map(F, bits)))
    assert len(data) == shape[0]*shape[1]*shape[2]

    def value(i, j, k, x, y, z):
        zyx = [None]*3
        zyx[i], zyx[j], zyx[k] = x, y, z
        return data[tuple(zyx)]

    def columns(i, j, k, z):
        return tuple(tuple(value(i, j, k, x, y, z) for x in inputs[i]) for y in inputs[j])

    vertices, d, w, active = {}, {}, {}, {}
    for i in range(3):
        j, k = (a for a in range(3) if a != i)
        m = tuple(col for z in inputs[k] for col in columns(i, j, k, z))
        opposite = tuple(zip(*m))
        vertices[i] = tuple(sorted(set(m)))
        d[i] = mean(m)
        w[i] = directions(vertices[i])
        g = mean(opposite)
        other = directions(opposite)
        if i in eligible and not match(d[i], g, w[i], other):
            return "fails cut"
        clamped = tuple(b if b in (0, 1) else F(1) for b in d[i])
        active[i] = i in eligible and not in_dir(sub(clamped, d[i]), w[i])
        if active[i]:
            assert in_dir(g, other)

    detail = []
    for i, j, k in permutations(range(3)):
        if i not in eligible:
            continue
        for z in inputs[k]:
            cols = columns(i, j, k, z)
            transpose = tuple(zip(*cols))
            h, g = mean(cols), mean(transpose)
            t = face(vertices[i], h)
            s = face(vertices[j], g)
            if j in eligible and not match(h, g, t, s):
                return "fails slice"
            detail.append((i, j, k, z, cols, h, g, t, s))
    if checked is None:
        return "passes"

    for i, j, k, z, cols, h, g, t, s in detail:
        if active[j]:
            assert in_dir(h, t) and in_dir(d[i], w[i])
            assert not any(x == 1 for x in h)
            checked["forced zero"] += 1
        one = ones(len(h))
        v = tuple(b if b in (0, 1) else F(1) for b in d[i])
        e = tuple(b if b not in (0, 1) else F(1, 2) for b in d[i])
        assert all(0 < x < 1 for x in e)
        delta = project(cols, h, t)
        if j in eligible:
            for row in zip(*delta):
                assert in_dir(row, s)
        for y, (u, correction) in enumerate(zip(cols, delta)):
            if any(correction):
                checked["nonzero D"] += 1
            for x, c in enumerate(correction):
                if c:
                    assert 0 < h[x] < 1 and 0 < g[y] < 1
            assert in_dir(add(correction, mul(u, sub(h, one))), t)
            assert in_dir(sub(mul(sub(one, u), h), correction), t)
            # Second pair release, signed factors for observations of
            # equal ones, equal zeros and the residual observation class.
            for a1, a0 in [(1, 0), (0, 1), (0, 0)]:
                event = add(scale(a1, u), scale(a0, sub(one, u)))
                for q in ([a0] if active[i] else [0, 1]):
                    raw = sub(mul(sub(event, scale(q, one)), sub(v, h)),
                              scale(a1-a0, correction))
                    assert in_dir(raw, w[i])
                    hp = scale(0, h) if active[j] else h
                    later = sub(scale(a0, sub(v, u)), scale(q, sub(v, hp)))
                    assert in_dir(later, w[i])
                    checked["stopping coefficients"] += 1

    for i, j, k in permutations(range(3)):
        if i not in eligible:
            continue
        hcols = tuple(mean(columns(i, j, k, z)) for z in inputs[k])
        cov = project(hcols, d[i], w[i])
        if k in eligible:
            for row in zip(*cov):
                assert in_dir(row, w[k])
        for h, s in zip(hcols, cov):
            if any(s):
                checked["nonzero S"] += 1
            one = ones(len(h))
            assert in_dir(add(mul(h, sub(d[i], one)), s), w[i])
            assert in_dir(sub(mul(sub(one, h), d[i]), s), w[i])
            checked["recovery columns"] += 1
    checked["active count "+str(sum(active.values()))] += 1
    return "passes"


def report(shape, alphabet=(0, 1)):
    n = shape[0]*shape[1]*shape[2]
    count = Counter()
    checked = Counter()
    for bits in product(alphabet, repeat=n):
        count[examine(shape, bits, checked)] += 1
    print(shape, sorted(count.items()), flush=True)
    print("Exact coefficient checks", sorted(checked.items()), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    if len(argv) == 1:
        report((2, 2, 2))
        for name, fn in [("majority", lambda x,y,z: int(x+y+z >= 2)),
                         ("gated xor", lambda x,y,z: z*(x^y))]:
            output = examine((2, 2, 2), [fn(*row) for row in product(range(2), repeat=3)])
            print(name, output)
    elif argv[1] == "--two-pairs":
        for eligible in combinations(range(3), 2):
            count, checked = Counter(), Counter()
            for bits in product((0, 1), repeat=8):
                count[examine((2, 2, 2), bits, checked, eligible)] += 1
            print("Eligible", eligible, sorted(count.items()))
            print("Exact coefficient checks", sorted(checked.items()))
    elif argv[1] == "--randomized":
        report((2, 2, 2), (F(0),F(1,2),F(1)))
    elif argv[1] == "--larger":
        report((3, 2, 2))
    else:
        p, q, r = map(int, argv[1:4])
        bits = list(map(int, argv[4]))
        assert len(bits) == p*q*r and set(bits) <= {0, 1}
        print(examine((p, q, r), bits, Counter()))
