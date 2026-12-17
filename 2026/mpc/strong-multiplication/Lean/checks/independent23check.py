"""Independent finite tests for strong23. Python 3.10+ standard library only.
Run with assertions enabled. Reduced parameters test identities, not the asymptotic bound.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import prod


def components(size, edges):
    adjacency = [set() for _ in range(size)]
    for i, j in edges:
        adjacency[i].add(j)
        adjacency[j].add(i)
    unseen, sizes = set(range(size)), []
    while unseen:
        todo, count = [unseen.pop()], 0
        while todo:
            count += 1
            for j in adjacency[todo.pop()]:
                if j in unseen:
                    unseen.remove(j)
                    todo.append(j)
        sizes.append(count)
    return sorted(sizes)


def shear_images(side):
    def centered(x):
        return (x+side//2) % side - side//2
    radius = side//10
    for vertical in (True, False):
        # In the horizontal case, coordinates in this loop are interchanged.
        seen = set()
        for a, b in product(range(-radius, radius+1), repeat=2):
            if not (a or b) or (abs(a) >= abs(b)) != vertical:
                continue
            u, v = (a, b) if vertical else (b, a)
            for sign in (-1, 1):
                t = centered(v+3*sign*u)
                assert t == v+3*sign*u and abs(t) > abs(u)
                assert (u, t) not in seen
                seen.add((u, t))


def block_graph(side):
    n, h = side**2, 64 * side**2
    base = []
    for x, y in product(range(side), repeat=2):
        for k, (xx, yy) in enumerate(((x+1, y), (x, y+1), (x+3*y, y), (x, y+3*x))):
            base.append((side*x+y, side*(xx % side)+yy % side, k))
    if 1 < side <= 4:
        minimum = min(sum(((m >> a) ^ (m >> b)) & 1 for a, b, _ in base)
                      for m in range(1 << n) if n <= 8*m.bit_count() <= 7*n)
        assert 10**6 * minimum >= n

    # White vertices are numbered h through 2h-1.
    xy, xz, yz = list(range(h, 2*h)), [], []
    for block, i, j in product(range(n), range(8), range(8)):
        xz.append(h + 64*block + 8*((i+1) % 8) + j)
        yz.append(h + 64*block + 8*i + (j+1) % 8)
    for a, b, k in base:
        i, j = 64*a + 9*(2*k), 64*b + 9*(2*k+1)
        xy[i], xy[j] = xy[j], xy[i]
    for matching in (xy, xz, yz):
        assert sorted(matching) == list(range(h, 2*h))
    assert all(len(set(row)) == 3 for row in zip(xy, xz, yz))
    for first, second, length in ((xy, xz, 32), (xy, yz, 32), (xz, yz, 16)):
        assert components(2*h, [*enumerate(first), *enumerate(second)]) == [length]*(2*h//length)
    edges = [*enumerate(xz), *enumerate(yz)]
    edges += [(i, j) for i, j in enumerate(xy) if i % 64 % 9 != 0]
    assert components(2*h, edges) == [128]*n
    assert components(2*h, [*edges, *enumerate(xy)]) == [2*h]


def policy():
    # Two vertices with three parallel colored edges, one in each color. B=2.
    sigma = list(product(range(2), repeat=2))
    inputs = list(product(sigma, repeat=2))
    masks = [[0]*len(inputs) for _ in range(6)]
    bit = 1
    for count in (1, 2, 3):
        for labels in combinations(range(6), count):
            if labels in ((0, 1, 2), (3, 4, 5)):
                continue
            for i in labels:
                masks[i] = [m | bit for m in masks[i]]
            bit <<= 1
    assert bit == 1 << 39

    def edge(a, b):
        return a[0]*b[0] - a[1]*b[1]

    for offset, p in ((0, 2), (3, 3)):
        for i, j, k in product(range(len(inputs)), repeat=3):
            x, y, z = inputs[i], inputs[j], inputs[k]
            value = edge(x[0], y[0]) + edge(x[1], z[0]) + edge(y[1], z[1])
            for residual in (value-1, -value):
                if residual % p:
                    for a, idx in enumerate((i, j, k)):
                        masks[offset+a][idx] |= bit
                    bit <<= 1
    sets = sum(masks, [])
    assert all((a & ~b) and (b & ~a) for a, b in combinations(sets, 2))
    assert all(a & b & c for a, b, c in combinations_with_replacement(sets, 3))
    # Three independent cycles with four assignments each, all possible local hit sets.
    for hit in product(range(16), repeat=3):
        global_test = all(any(hit[i] & (1 << j) for i, j in enumerate(z))
                          for z in product(range(4), repeat=3))
        assert global_test == (15 in hit)


def coefficients(p):
    # The Heawood graph has a nontrivial cutoff t=6 for the paper's cut condition.
    edges = [(i, 7+(i+k) % 7) for k, i in product((0, 1, 3), range(7))]
    cutoff = min(sum(((m >> i) ^ (m >> j)) & 1 for i, j in edges)
                 for m in range(1 << 14) if 4 <= m.bit_count() <= 10)
    assert cutoff == 6
    # For a normalized low gradient, fewer than 14/4 vertices can be nonzero.
    coeff = {}
    for size in range(4):
        for chosen in combinations(range(14), size):
            for values in product(range(1, p), repeat=size):
                u = dict(zip(chosen, values))
                a = tuple((u.get(i, 0)-u.get(j, 0)) % p for i, j in edges)
                if a.count(0) > len(edges)-cutoff:
                    assert a not in coeff
                    coeff[a] = u.get(0, 0)
    orbits = 0
    for v in range(14):
        delta = tuple(int(i == v)-int(j == v) for i, j in edges)
        star = [i for i, d in enumerate(delta) if d]
        assert len(star) == 3
        seen = set()
        for a, phase in coeff.items():
            orbit = [tuple((x+k*d) % p for x, d in zip(a, delta)) for k in range(p)]
            for k, b in enumerate(orbit):
                if len(b)-b.count(0) < cutoff:
                    assert coeff[b] == (phase + k*(v == 0)) % p
            if a in seen or sum(x != 0 and d == 0 for x, d in zip(a, delta)) > cutoff-4:
                continue
            seen.update(orbit)
            orbits += 1
            for values in product(range(p), repeat=3):
                if (sum(delta[i]*t for i, t in zip(star, values))-(v == 0)) % p:
                    exponents = {(coeff[b]-sum(b[i]*t for i, t in zip(star, values))) % p
                                 for b in orbit}
                    assert exponents == set(range(p))
    print(f"p={p}: {len(coeff)} low gradients and {orbits} complete vertex orbits")


def projection(p):
    # Compute M directly for h=1 with dense, deliberately non-gradient coefficients.
    # Use F3 for p=2, F4=F2[w]/(w^2+w+1) for p=3. q vanishes in both fields.
    if p == 2:
        add, mul = lambda a, b: (a+b) % 3, lambda a, b: (a*b) % 3
        roots, B = [1, 2], 4
    else:
        roots, B = [1, 2, 3], 3
        add = lambda a, b: a ^ b
        mul = lambda a, b: 0 if not a*b else roots[(a+b-2) % 3]
    neg = 2 if p == 2 else 1
    w1 = add(roots[1], neg)
    scale = next(t for t in roots if mul(t, mul(w1, w1)) == 1)
    symbols = list(product(range(B), repeat=2))
    gamma = [r for r in symbols if 0 not in r]
    exps = {(s, r): [(1-j)*(0 != s[0] == r[0]) + (1+j)*(0 != s[1] == r[1])
                     for j in range(p)] for s, r in product(symbols, repeat=2)}
    coeff = [(i, j, k, (i*j+k) % p) for i, j, k in product(range(p), repeat=3)]
    M = {}
    for a, c, b, d in product(symbols, symbols, gamma, symbols):
        value, xy = 0, exps[a, b]
        for z in gamma:
            xz, yz = exps[c, z], exps[d, z]
            for i, j, k, phase in coeff:
                value = add(value, roots[(phase+xy[i]+xz[j]+yz[k]) % p])
        M[a, c, b, d] = value
    L = {r: [(s, mul(scale, neg if s.count(0) == 1 else 1))
             for s in product((0, r[0]), (0, r[1]))] for r in gamma}
    for a, c, b, d in product(gamma, repeat=4):
        value = 0
        for (x, u), (y, v), (t, w) in product(L[a], L[c], L[d]):
            value = add(value, mul(mul(u, v), mul(w, M[x, y, b, t])))
        assert value == int((a, c) == (b, d))
    print(f"p={p}: projected identity of order {len(gamma)**2}")


def packed():
    # Shamir degree one over F5 with a nonlinear, redundant encoding of the two evaluations.
    players, secrets = range(1, 5), list(product(range(5), repeat=2))
    zero, basis = (0, 0), [(1, 0), (0, 1)]
    def share(u, s, r):
        a, b = ((x+u*y) % 5 for x, y in zip(s, r))
        return (a+b*b) % 5, b, (b*b) % 5, (a+b) % 5
    def difference(u, x, i):
        s = basis[i]
        r = tuple(t*pow(x, -1, 5) % 5 for t in s)
        return tuple((a-b) % 5 for a, b in zip(share(u, s, zero), share(u, zero, r)))
    for u in players:
        views = [Counter(share(u, s, r) for r in secrets) for s in secrets]
        assert all(v == views[0] for v in views)
        if u == 1:
            assert difference(u, 2, 1) not in views[0]
    # Left and right decoding maps differ. Their product D^T E is nonsymmetric.
    D = [[1, 0, -1, 0], [0, 1, 0, 0]]
    E = [[0, -1, 0, 1], [0, 1, 0, 0]]
    lag = {(u, z): 0 if u == z else prod(-v*pow(u-v, -1, 5)
            for v in players if v != z and v != u) % 5 for u, z in product(players, repeat=2)}
    C = {(u, z, a, b): lag[u, z]*sum(d[a]*e[b] for d, e in zip(D, E)) % 5
         for u, z in product(players, repeat=2) for a, b in product(range(4), repeat=2)}
    for z in players:
        for k in range(3):
            assert sum(lag[u, z]*u**k for u in players) % 5 == int(k == 0)
    def weight(x, y, z):
        return int(x == y == z) + z*(x*y*y+1)
    for x, y, i, j in product(players, players, range(2), range(2)):
        value = 0
        for z in players:
            terms = 0
            for u in players:
                f, g = difference(u, x, i), difference(u, y, j)
                forms = [[f[a]*C[u, z, a, b]*g[b] for b in range(4)] for a in range(4)]
                terms += sum(map(sum, forms if u % 2 else zip(*forms)))
            assert terms % 5 == int(i == j)
            value += weight(x, y, z)*terms
        assert value % 5 == int((x, i) == (y, j))
        # Use distinct decompositions on the local rectangles. Let the extension
        # be zero when the isolated coordinate is erased, even if W is nonzero.
        grouped = 0
        for u in players:
            f, g = difference(u, x, i), difference(u, y, j)
            for r in players:
                if r == u:
                    continue
                if u % 2:
                    for a in range(4):
                        grouped += (x == r)*f[a]*sum(
                            weight(r, y, z)*C[u, z, a, b]*g[b]
                            for z in players for b in range(4))
                else:
                    for b in range(4):
                        grouped += (y == r)*g[b]*sum(
                            weight(x, r, z)*C[u, z, a, b]*f[a]
                            for z in players for a in range(4))
        assert (grouped-value) % 5 == 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    for length in range(2, 129):
        shear_images(length)
    for length in (1, 2, 3, 4, 5, 6, 9, 11):
        block_graph(length)
    policy()
    for prime in (2, 3):
        coefficients(prime)
        projection(prime)
    packed()
    assert 256*10**7 <= 2**159 and 192*10**7 <= 2**38 and 37*4 >= 122
    print("All finite checks passed")
