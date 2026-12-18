"""Exact checks for the bit-OT lower bounds. Python 3, standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product

BITS = (0, 1)
PAIRS = tuple(product(BITS, repeat=2))
# Successive edges share alternating endpoints, including the final wrap.
EDGES = (
    ((0, 0), (0, 0)), ((0, 0), (1, 0)), ((1, 0), (1, 0)), ((1, 0), (0, 1)),
    ((1, 1), (0, 1)), ((1, 1), (1, 1)), ((0, 1), (1, 1)), ((0, 1), (0, 0)),
)


def reverse(a, receiver):
    c, ac = receiver
    return (ac, ac ^ c), (a[0] ^ a[1], a[0])


def call(edge, h, b, backward=False):
    mask, (c, ac) = reverse(*edge) if backward else edge
    d = b ^ c
    ct = (h[0] ^ mask[d], h[1] ^ mask[1 ^ d])
    recovered = ct[b] ^ ac
    assert recovered == h[b]
    return (d, *ct), recovered


def check_local():
    assert set(EDGES) == {(a, (c, a[c])) for a in PAIRS for c in BITS}
    assert {reverse(*edge) for edge in EDGES} == set(EDGES)
    for i, e in enumerate(EDGES):
        assert e[i % 2] == EDGES[(i + 1) % 8][i % 2]
    count = 0
    for backward in (False, True):
        sender, receiver = {}, {}
        for h, b in product(PAIRS, BITS):
            sd, rv = Counter(), Counter()
            for edge in EDGES:
                t, out = call(edge, h, b, backward)
                # Include each party's original, untransformed setup in its view.
                sd[edge[int(backward)], t] += 1
                rv[edge[int(not backward)], t, out] += 1
                count += 1
            assert sender.setdefault(h, sd) == sd
            assert receiver.setdefault((b, h[b]), rv) == rv
    print(f"Single calls in both directions, including complete setup views: {count} cases passed")


def adaptive(x, y, r, rho, pad, edges):
    # Inner product mod 2. The second direction depends on the first selected
    # bit via a fresh mask. The reverse branch consumes a third dummy OT.
    first, s = call(edges[0], (r, r ^ x[0]), y[0])
    flag = s ^ rho
    if flag:
        second, t = call(edges[1], (s ^ pad, s ^ pad ^ y[1]), x[1], True)
        msg = r ^ t
        third, _ = call(edges[2], (0, 0), y[0])
        transcript = (first, flag, second, msg, third)
        z = msg ^ pad
    else:
        second, t = call(edges[1], (r, r ^ x[1]), y[1])
        transcript = (first, flag, second)
        z = s ^ t
    return transcript, z


def dot(x, y):
    return (x[0] & y[0]) ^ (x[1] & y[1])


def check_protocol():
    alice, bob, public = {}, {}, None
    left, right = defaultdict(set), defaultdict(set)
    worlds = 0
    for x, y in product(PAIRS, repeat=2):
        a, b, c = Counter(), Counter(), Counter()
        for r, rho, pad in product(BITS, repeat=3):
            for edges in product(EDGES, repeat=3):
                t, z = adaptive(x, y, r, rho, pad, edges)
                assert z == dot(x, y)
                u, v = zip(*edges)
                # All other local state is determined by these views.
                a[r, u, t] += 1
                b[rho, pad, v, t, z] += 1
                c[t] += 1
                left[t].add((x, u))
                right[t].add((y, v, z))
                worlds += 1
        assert alice.setdefault(x, a) == a
        assert bob.setdefault((y, dot(x, y)), b) == b
        if public is None:
            public = c
        assert public == c
    compatible = 0
    for t in public:
        for (x, u), (y, v, z) in product(left[t], right[t]):
            if all(m[c] == a for m, (c, a) in zip(u, v)):
                assert dot(x, y) == z
                compatible += 1
    print(f"Adaptive protocol: {worlds} worlds, {len(public)} transcripts, "
          f"{compatible} compatible cross-pairs passed")


def ln_interval(x):
    """Rational enclosure by the atanh series, 16 terms on [1,2]."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    partial = sum(2 * t**j / j for j in range(1, 32, 2))
    return partial, partial + 2 * t**33 / (33 * (1 - t**2))


def entropy(weights):
    l2, u2 = ln_interval(F(2))
    lo, hi = F(0), F(0)
    for w in weights:
        if not w:
            continue
        p = F(w, sum(weights))
        k = 0
        arg = 1 / p
        while arg >= 2:
            k += 1
            arg /= 2
        l, u = ln_interval(arg)
        lo += p * (k + l / u2)
        hi += p * (k + u / l2)
    return lo, hi


def show(name, bounds):
    lo, hi = bounds
    scale = 10**12
    left = (lo * scale) // 1
    right = -((-hi * scale) // 1)
    assert right - left == 1
    assert F(left, scale) < lo < hi < F(right, scale)
    print(f"{left // scale}.{left % scale:012d} < {name} < "
          f"{right // scale}.{right % scale:012d}")


def check_noise():
    noise = (1, 22, 80, 80, 22, 1, 0, 0)
    assert sum(noise) == 206
    marginal = [0] * 8
    by_end = defaultdict(lambda: [0] * 8)
    for j, edge in enumerate(EDGES):
        for k, w in enumerate(noise):
            i = (j + k) % 8
            marginal[i] += w
            for side in BITS:
                by_end[side, edge[side]][i] += w
    assert set(marginal) == {206}
    plus = (1, 23, 102, 160, 102, 23, 1, 0)
    assert all(tuple(v) in {plus[i:] + plus[:i] for i in range(8)}
               for v in by_end.values())
    for j, edge in enumerate(EDGES):
        for k, w in enumerate(noise):
            if w:
                for side in BITS:
                    ratio = F(2 * w, by_end[side, edge[side]][(j + k) % 8])
                    assert F(1, 206) <= ratio <= 2
    h, H = entropy(noise)
    g, G = entropy(plus)
    kmin, kmax = 4*g - 3*H - 2, 4*G - 3*h - 2
    assert G - h < F(22, 100)
    assert 4 * (G - h) + 3 * F(3, 100) < F(97, 100)
    assert 0 < kmin <= kmax and 2 / kmax > F(3006, 1000)
    for name, bounds in [
        ("h", (h, H)), ("h+", (g, G)), ("s", (g-H, G-h)),
        ("I(A;B|W)", (2*g-H-2, 2*G-h-2)),
        ("kappa", (kmin, kmax)), ("2/kappa", (2/kmax, 2/kmin)),
    ]:
        show(name, bounds)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_local()
    check_protocol()
    check_noise()
