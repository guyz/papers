"""Exact arithmetic and scheduling checks for packed evaluation.

The sampler is for reproducible algebra tests. No concrete security or
performance conclusion follows from the small parameters used here.
"""
from collections import defaultdict
from random import Random

rng = Random(5757)


def ring_mul(x, y):
    n = len(x)
    out = [0] * n
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[(i + j) % n] += (1 if i + j < n else -1) * a * b
    return out


def add(*polys):
    return [sum(col) for col in zip(*polys, strict=True)]


def mod(x, q):
    return [v % q for v in x]


def rounddiv(v, d):
    return (2 * v + d) // (2 * d)


def plane(x, index):
    return [(v >> index) & 1 for v in x]


def shift(x, count):
    return [v << count for v in x]


def residue(x, p):
    return [(v + p // 2) % p - p // 2 for v in x]


def transform(x, root, p):
    if len(x) == 1:
        return x
    a = transform(x[::2], root * root % p, p)
    b = transform(x[1::2], root * root % p, p)
    twiddles = [pow(root, k, p) * v % p for k, v in enumerate(b)]
    return [(r + sign * s) % p for sign in [1, -1]
            for r, s in zip(a, twiddles)]


def forward(x, z, p):
    return transform([v * pow(z, i, p) % p for i, v in enumerate(x)], z * z % p, p)


def inverse(x, z, p):
    arr = transform(x, pow(z, -2, p), p)
    return [v * pow(z, -i, p) * pow(len(x), -1, p) % p for i, v in enumerate(arr)]


def sliced_convolution(x, y, z, p, bits, low_only):
    n = len(x)
    t = [0] * n
    A = [forward(plane(x, i), z, p) for i in range(bits)]
    B = [forward(plane(y, i), z, p) for i in range(bits)]
    for i in range(bits):
        for j in range(bits - i if low_only else bits):
            a = [a * b % p for a, b in zip(A[i], B[j])]
            conv = residue(inverse(a, z, p), p)
            assert all(abs(c) <= n for c in conv)
            t = add(t, shift(conv, i + j))
    return mod(t, 1 << bits) if low_only else t


def short(n):
    return [rng.choice([-1, 0, 1]) for _ in range(n)]


def sample(target, secret, q):
    a = [rng.randrange(q) for _ in secret]
    bias = add(target, short(len(secret)))
    return [mod([x - y for x, y in zip(bias, ring_mul(a, secret))], q), a]


def encrypt(m, secret, q, p):
    return sample([rounddiv(q * x, p) for x in m], secret, q)


def decode(c, s, q, p):
    phase = mod(add(c[0], ring_mul(c[1], s)), q)
    return [rounddiv(v * p, q) % p for v in phase]


def product(c, d, q, p):
    raw = [ring_mul(c[0], d[0]),
           add(ring_mul(c[0], d[1]), ring_mul(c[1], d[0])),
           ring_mul(c[1], d[1])]
    return [[rounddiv(x * p, q) % q for x in a] for a in raw]


def switch(c, s, new_s, bits):
    q = 1 << bits
    out = [c[0], [0] * len(s)]
    for poly, term in zip(c[1:], [s, ring_mul(s, s)]):
        for k in range(bits):
            pair = sample(shift(term, k), new_s, q)
            out = [mod(add(x, ring_mul(plane(poly, k), y)), q)
                   for x, y in zip(out, pair)]
    return out


def automorphism(poly, exponent):
    n = len(poly)
    out = [0] * n
    for i, x in enumerate(poly):
        j = i * exponent % (2 * n)
        out[j % n] = x if j < n else -x
    return out


def test_packets(n, p):
    z = next(v for v in range(2, p) if pow(v, n, p) == p - 1)
    slots = [sign * pow(5, j, 2 * n) % (2 * n)
             for sign in [1, -1] for j in range(n // 2)]
    assert sorted(slots) == list(range(1, 2 * n, 2))
    for i, a in enumerate(slots):
        for k in range(n.bit_length() - 1):
            if k == n.bit_length() - 2:
                u = -1
            else:
                u = pow(5, -(1 << k) if (i >> k) & 1 else 1 << k, 2 * n)
            assert a * u % (2 * n) == slots[i ^ (1 << k)]

    for _ in range(24):
        bits = 16
        q = 1 << bits
        x = [rng.randrange(q) for _ in range(n)]
        y = [rng.randrange(q) for _ in range(n)]
        assert sliced_convolution(x, y, z, p, bits, False) == ring_mul(x, y)
        s = short(n)
        slots_x = [rng.randrange(2) for _ in range(n)]
        m = inverse(slots_x, z, p)
        c = encrypt(m, s, q, p)
        val = sliced_convolution(c[1], mod(s, q), z, p, bits, True)
        a = mod(add(c[0], val), q)
        dec = [(p * x + q // 2) // q % p for x in a]
        assert forward(dec, z, p) == slots_x

        bits = 128
        q = 1 << bits
        c = encrypt(m, s, q, p)
        for j in range(4):
            s2 = short(n)
            if j % 2 == 0:
                y = [rng.randrange(p) for _ in range(n)]
                d = encrypt(y, s, q, p)
                c = switch(product(c, d, q, p), s, s2, bits)
                m = mod(ring_mul(m, y), p)
            else:
                u = rng.choice(slots)
                c = switch([mod(automorphism(a, u), q) for a in c],
                           automorphism(s, u), s2, bits)
                m = mod(automorphism(m, u), p)
            s = s2
            assert decode(c, s, q, p) == m


def test_routes(times, edges, width):
    depth = (times - 1).bit_length()
    out, incoming = defaultdict(list), defaultdict(list)
    for idx, (i, j) in enumerate(edges):
        k = (i ^ j).bit_length() - 1
        split = ((i >> (k + 1)) * 2 + 1) << k
        assert i < split <= j
        out[i, split].append(idx)
        incoming[split, j].append(idx)
    count = 0
    for bundles in [out, incoming]:
        assert len(bundles) <= times * depth
        assert sorted(e for group in bundles.values() for e in group) == list(range(len(edges)))
        count += sum((len(b) + width - 1) // width * width for b in bundles.values())
    assert 2 * len(edges) <= count <= 2 * len(edges) + 2 * times * depth * (width - 1)


if __name__ == '__main__':
    for n, p in [(4, 17), (8, 17), (16, 97)]:
        test_packets(n, p)
    print("Passed 72 exact plane products and plaintext refresh programs, "
          "288 encrypted multiplication or automorphism stages with fresh key switching.")
    for times in range(2, 100):
        edges = [(i, j) for i in range(times) for j in range(i + 1, times)]
        for w in (1, 2, 8, 64):
            test_routes(times, edges, w)
            test_routes(times, [rng.choice(edges) for _ in range(times * 7)], w)
    print("Passed 784 routing and padding checks on complete forward wiring and repeated edges.")
