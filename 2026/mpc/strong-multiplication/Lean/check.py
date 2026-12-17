"""Independent finite checks of the constructions in strong23.tex. Python 3.10+."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random


def graph(L):
    """Test all matching, cycle and connectivity assertions at a concrete side length."""
    base = list(product(range(L), repeat=2))
    black = [(*u, i, j) for u in base for i, j in product(range(8), repeat=2)]
    match = [{}, {}, {}]
    for v in black:
        x, y, i, j = v
        match[0][v] = v
        match[1][v] = x, y, (i + 1) % 8, j
        match[2][v] = x, y, i, (j + 1) % 8
    for x, y in base:
        for k, (a, b) in enumerate([(x+1, y), (x, y+1), (x+3*y, y), (x, y+3*x)]):
            # Every permutation gives each block one outgoing and one incoming port.
            u = (x, y, 2*k, 2*k)
            v = (a % L, b % L, 2*k+1, 2*k+1)
            match[0][u], match[0][v] = v, u
    inv = [{w: v for v, w in m.items()} for m in match]
    assert all(set(m) == set(black) for m in inv)
    for a, b in combinations(range(3), 2):
        unseen = set(black)
        while unseen:
            v = origin = next(iter(unseen))
            length = 0
            while True:
                unseen.remove(v)
                length += 2
                v = inv[b][match[a][v]]
                if v == origin:
                    break
            assert length == (32 if a == 0 else 16)
    queue, seen = [black[0]], {black[0]}
    for v in queue:
        for a, b in product(range(3), repeat=2):
            nxt = inv[a][match[b][v]]
            if nxt not in seen:
                queue.append(nxt)
                seen.add(nxt)
    assert seen == set(black)


def eq(x, y):
    return int(x != 0 and x == y)  # digit zero stands for blank


def value(x, y):
    return eq(x[0], y[0]) - eq(x[1], y[1])


def small_policy():
    """Two vertices with three parallel edges. Build all players and every survivor set."""
    symbols = list(product(range(2), repeat=2))
    assignments = list(product(symbols, repeat=2))
    labels = list(product((2, 3), range(3)))
    H = {(label, x): 0 for label in labels for x in assignments}
    aux = 0
    for k in (1, 2, 3):
        for subset in combinations(labels, k):
            if k == 3 and len({p for p, _ in subset}) == 1:
                continue
            for label, x in product(subset, assignments):
                H[label, x] |= 1 << aux
            aux += 1
    assert aux == 39
    n = aux
    for p in (2, 3):
        for x, y, z in product(assignments, repeat=3):
            total = value(x[0], y[0]) + value(x[1], z[0]) + value(y[1], z[1])
            for signed, charge in ((total, 1), (-total, 0)):
                if (signed-charge) % p:
                    for i, a in enumerate((x, y, z)):
                        H[(p, i), a] |= 1 << n
                    n += 1
    assert len(H) == 6 * len(symbols)**2
    for a, b in combinations(H.values(), 2):
        assert a & ~b and b & ~a
    for a, b, c in combinations_with_replacement(H.values(), 3):
        assert a & b & c
    print(f"Tiny policy has {n} players and {len(H)} incomparable survivor sets. All triples intersect.")


def cycles():
    """Compare full assignment search with the formula for every subset of nine local tests."""
    # Two disjoint cycles of length four. A test specifies a vertex and its two symbols.
    assignments = list(product(range(2), repeat=4))
    rules = [(c, c, s, t) for c, s, t in product(range(2), repeat=3)] + [(0, 3, 0, 1)]
    outcomes = set()
    for bits in range(1 << len(rules)):
        selected = [rule for i, rule in enumerate(rules) if bits >> i & 1]
        def hits(c, a):
            return any(c == k and (a[i-1], a[i]) == (s, t) for k, i, s, t in selected)
        brute = all(hits(0, a) or hits(1, b) for a, b in product(assignments, repeat=2))
        formula = any(all(hits(c, a) for a in assignments) for c in range(2))
        assert brute == formula
        outcomes.add(brute)
    assert outcomes == {False, True}


def project(p, field, w):
    """Materialize a dense three-edge witness, contract it, and project both sides."""
    rng = Random(p * field)
    assert w != 1 and pow(w, p, field) == 1
    symbols = list(product(range(3), repeat=2))
    cols = list(product((1, 2), repeat=2))
    def T(j, x, y):
        exponent = (1-j)*eq(x[0], y[0]) + (1+j)*eq(x[1], y[1])
        return pow(w, exponent % p, field)
    def L(i):
        a, b = i
        inv = pow((w-1)**2, -1, field)
        return [(i, inv), ((0, b), -inv), ((a, 0), -inv), ((0, 0), inv)]
    for j, x, y, step in product(range(p), symbols, symbols, range(p)):
        assert T((j+step) % p, x, y) == T(j, x, y)*pow(w, (-step*value(x, y)) % p, field) % field
    for j, i, r in product(range(p), cols, cols):
        assert sum(k*T(j, x, r) for x, k in L(i)) % field == int(j == 0 and i == r)
    d = {a: rng.randrange(1, field) for a in product(range(p), repeat=3)}
    d[(0, 0, 0)] = 1
    # Precompute only the contracted last two edge factors. No projection identities used.
    Z = {(j, k, x, y): sum(T(j, x, z)*T(k, y, z) for z in cols) % field
         for j, k, x, y in product(range(p), range(p), symbols, symbols)}
    M = {(x, c, b, y): sum(u*T(i, x, b)*Z[j, k, c, y] for (i, j, k), u in d.items()) % field
         for x, c, b, y in product(symbols, symbols, cols, symbols)}
    for a, c, b, v in product(cols, repeat=4):
        actual = sum(i*j*k*M[x, u, b, y] for (x, i), (u, j), (y, k) in product(L(a), L(c), L(v)))
        assert actual % field == int(a == b and c == v)


def cube(p, field, w):
    """Enumerate normalized gradients on the cube, including every small-support shift."""
    edges = [(v, v ^ (1 << j)) for j in range(3) for v in range(8) if v.bit_count() % 2 == 0]
    t = 4
    for mask in range(256):
        cut = sum(((mask >> x) ^ (mask >> y)) & 1 for x, y in edges)
        assert cut >= t or min(mask.bit_count(), 8-mask.bit_count()) < 2
    d = {}
    for tail in product(range(p), repeat=7):
        u = (0, *tail)
        a = tuple((u[x] - u[y]) % p for x, y in edges)
        if sum(j != 0 for j in a) < t:
            mode, size = Counter(u).most_common(1)[0]
            assert size > 6
            d[a] = pow(w, (-mode) % p, field)
    assert d[(0,)*12] == 1
    short = []
    for k in range(t):
        for subset in combinations(range(12), k):
            for coeff in product(range(1, p), repeat=k):
                a = [0]*12
                for i, j in zip(subset, coeff):
                    a[i] = j
                short.append(tuple(a))
    for v in range(8):
        delta = tuple(int(v == x)-int(v == y) for x, y in edges)
        support = [i for i, j in enumerate(delta) if j]
        low = []
        for a in short:
            orbit = [tuple((i + j*k) % p for i, k in zip(a, delta)) for j in range(p)]
            for j, b in enumerate(orbit):
                if sum(int(i != 0) for i in b) < t:
                    assert d.get(b, 0) == d.get(a, 0)*pow(w, j*int(v == 0), field) % field
            if all(sum(i != 0 for i in b) < t for b in orbit):
                low.append(a)
            else:
                assert sum(i != 0 for i in a) >= t-3
        for vals in product(range(p), repeat=3):
            if (sum(delta[i]*a for i, a in zip(support, vals)) - int(v == 0)) % p:
                total = sum(d.get(a, 0)*pow(w, (-sum(a[i]*b for i, b in zip(support, vals))) % p,
                                            field) for a in low)
                assert total % field == 0
    print(f"p={p}, field={field}. Projected identity 16 by 16. Checked {len(short)} sparse indices on the cube.")


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    for L in (1, 2, 3, 5, 8, 11, 17):
        graph(L)
    print("All seven torus replacements have the required cycles and connectivity.")
    small_policy()
    cycles()
    for case in ((2, 3, 2), (2, 5, 4), (3, 7, 2), (3, 13, 3)):
        project(*case)
        cube(*case)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
