"""Exact finite data for the full power-law delay family. Python standard library only."""

from fractions import Fraction as F
from itertools import product
from collections import Counter
from pathlib import Path
import argparse
import json
import math

G, C, S = (range(i, i+3) for i in (0, 3, 6))
edges = [(i, (i+1) % 3) for i in G] + [(i, i+3) for i in G]
edges += [(i, 3+(i+1) % 3) for i in C] + [(i, i+6) for i in G]
tags = [(-1, 0)] + edges
assert len({frozenset(e) for e in edges}) == len(edges)
length = {h: (3 if h[1] in G else 6 if h[1] in C else 5) for h in tags}
offset = {h: sum(length[g] for g in tags[:i]) for i, h in enumerate(tags)}
Z = F(0)


def unit(n, k):
    return tuple(F(j == k) for j in range(n))


def combine(*pairs):
    return tuple(sum(c*v[k] for c, v in pairs) for k in range(len(pairs[0][1])))


def alice(h, *data):
    assert len(data)+1 == length[h]
    i = offset[h]
    return (Z,)*i + (F(1),) + tuple(map(F, data)) + (Z,)*(sum(length.values())-i-length[h])


def bob(i):
    return unit(9, i)+(Z,)*3


def step(a):
    A, B, C0, D, E = map(F, a)
    return (A-2*B+C0)/4, (B-C0)/4, C0/4, D/8, E/4


def polytope():
    # A vertex of a clipped cube is an old vertex or an edge intersection.
    for v in product((-1, 0, 1), repeat=5):
        A, _, _, D, E = v
        if 0 not in v and A+D >= E:
            yield v
        elif v.count(0) == 1 and A+D == E:
            yield v


def terminals():
    zero = (Z,)*6
    for i in range(6):
        a, b, c = [unit(6, (i+j) % 6) for j in range(3)]
        for t in (0, 1):
            yield 0, combine((1, a), (t, b), (-2, c))
        for t, u in product((F(1, 4), F(1)), repeat=2):
            yield 0, combine((t, a), (u, b))
    yield 0, combine((-1, unit(6, 1)))
    yield 1, combine((1, unit(6, 0)), (-1, unit(6, 1)))
    yield 1, zero
    yield 1, unit(6, 1)


def sink_check():
    for m, x in terminals():
        norms = [sum(map(abs, x[t::2])) for t in range(2)]
        V = math.prod(norms)
        B = Z
        for i in range(6):
            for s in [-1, 1]:
                linear = x[i-1] if s < 0 else 5*x[i-1]+x[(i+1) % 6]
                B += max(s*x[i], 0)*max(norms[1-i % 2]-linear, 0)
        assert B <= 2*m
        assert 1+sum(x) <= 3*int(V > 0)+2*m
        assert V == 0 or V >= F(1, 16)
    for n in range(4):
        L = 12**n
        z, t = F(1, L), F(1, 5 * 2**L)
        a = (F(1), z, z*z, F(1), t)
        r = t/(1-t)
        for j in range(L+2):
            assert a == tuple(F(u, 4**j) for u in
                             ((1-j*z)**2, z-j*z*z, z*z, F(1, 2**j), t))
            assert max(map(abs, a)) <= 1 and a[0]+a[3] >= a[4]
            if j == L:
                assert a[0] == 0 and r == F(1, 4)
            if j < L:
                assert r < F(1, 4)
                r = 2*r/(1-r)
            a = step(a)
    for r in range(1, 501):
        L = 1
        while L < 4*r + 8:
            L *= 12
        assert (F(1, 45) - F(5**r, 2**L))/L >= F(1, 12960*r)


def raw_pairs(a_num, b_den):
    K, p = 12**b_den, F(1, 12**a_num)
    side = (1-4*p)/8
    assert F(1,12) <= side < F(1,8)
    for h in tags:
        i = h[1]
        if i in G:
            for z, w, t in product([F(0), F(1)], [F(0), F(1)], [Z, F(1, 5)]):
                a = alice(h, z, w)
                g = alice((i, (i+1) % 3), z/K, w/(K*K))
                c = alice((i, i+3), 1, z, w, 1, t)
                l = alice((i, i+6), t, t, 0, 0)
                x = combine((2, a), (-4*p, g), (-4*side, c), (-4*side, l))
                assert combine((F(1, 2), x), (2*p, g), (2*side, c), (2*side, l)) == a
                yield 'generator', x, bob(i)
        elif i in C:
            for v in polytope():
                a = alice(h, *v)
                f = alice((i, 3+(i+1) % 3), *step(v))
                yield 'checker', combine((2, a), (-1, f)), bob(i)
        else:
            for m, x in terminals():
                yield 'sink', alice(h, m, *x[::2]), bob(i)[:9]+x[1::2]
    for i, j in edges:
        b = combine((2, bob(i)), (-1, bob(j)))
        if j in G:
            data = product((0, 1), repeat=2)
        elif j in C:
            data = product((-1, 1), repeat=5)
        else:
            data = [(t, t, 0, 0) for t in [Z, F(1, 5)]]
        for v in data:
            yield 'test', alice((i, j), *v), b


def graph(a_num, b_den):
    start = alice(tags[0], 1, 1)
    counts = Counter()
    for kind, x, y in raw_pairs(a_num, b_den):
        counts[kind] += 1
        assert sum(x[offset[h]] for h in tags) == 1 and sum(y[:9]) == 1
        for h in tags:
            if any(x[offset[h]:offset[h]+length[h]]):
                assert all(y[k] == 0 for k in range(9) if k not in h)
                if h[1] not in S:
                    assert not any(y[9:])
        yield combine((1, x), (-1, start))[1:], y[1:]
    assert counts == dict(generator=32, checker=240, test=210, sink=120)
    print('Graph terminal counts', dict(counts))


def corners(n):
    return [tuple(4096*z for z in unit(n, i)) for i in range(n)] + [(-F(4096),)*n]


def bary(x):
    last = (1-sum(x)/4096)/(len(x)+1)
    v = tuple(t/4096 + last for t in x)+(last,)
    assert sum(v) == 1 and min(v) >= F(1, 2*len(v))
    return v


def flag(t, x):
    return (F(t),)+tuple((1-t)*a for a in x)


def padded(a_num, b_den):
    points = list(graph(a_num, b_den))
    A, B = [corners(len(v)) for v in points[0]]
    p, q, M = len(A), len(B), len(points)
    a0, b0 = (Z,)*(p-1), (Z,)*(q-1)
    tau = F(1, 16*M*p*q)
    rho = tau/4
    cells = [[-rho/(p*q) for _ in B] for _ in A]
    labels = [(2*rho, flag(1, a0), flag(F(1, 2), b0)), (rho, flag(0, a0), flag(1, b0))]
    for a, b in points:
        labels.append((tau, flag(0, a), flag(0, b)))
        av, bv = bary(a), bary(b)
        for i, t in enumerate(av):
            for j, u in enumerate(bv):
                cells[i][j] += tau*t*u
    for j, b in enumerate(B):
        labels.append((sum(row[j] for row in cells), flag(1, a0), flag(0, b)))
        for i, a in enumerate(A):
            labels.append(((1-4*rho)/(p*q)-2*cells[i][j],
                           flag(F(1, 2), a), flag(0, b)))
    print(f'Graph fraction {rho}. Padded labels {len(labels)}.')
    return labels, flag(F(1, 2), a0), flag(2*rho, b0)


def encode(x, root):
    y = tuple((a-b)/2**25 for a, b in zip(x, root))
    n = len(x)+1
    v = tuple(F(1, n)+s for s in (*y, -sum(y)))
    assert min(v) > 0 and sum(v) == 1
    return v


def scaled(rows):
    den = math.lcm(*(z.denominator for row in rows for z in row))
    return den, [[z.numerator*(den//z.denominator) for z in row] for row in rows]


def table(a_num, b_den):
    labels, a0, b0 = padded(a_num, b_den)
    assert all(w > 0 for w, a, b in labels)
    rows = [(w, encode(a, a0), encode(b, b0)) for w, a, b in labels]
    # Integer multiplication checks every normalized row of the entire table.
    d, left = scaled([tuple(w*x for x in a) for w, a, b in rows])
    e, right = scaled([b for w, a, b in rows])
    n, m = len(left[0]), len(right[0])
    for u in zip(*left):
        for v in zip(*right):
            assert sum(a*b for a, b in zip(u, v))*n*m == d*e
    print(f'All {n} × {m} input rows are positive and normalize exactly.')
    return rows


if __name__ == '__main__':
    assert __debug__
    parser = argparse.ArgumentParser()
    parser.add_argument('--export', type=Path, help='Write [mass, Alice posterior, Bob posterior] rational triples.')
    parser.add_argument('--power', type=F, default=F(1), help='Positive rational tail exponent such as 2/3.')
    args = parser.parse_args()
    if args.power <= 0:
        parser.error('Expected a positive tail exponent.')
    for c in range(48):
        z = F(1,2**c)
        for j in range(60):
            h = F(1,2**j)
            assert 2*z*z-3*h*z+h*h == 2*(z-h)*(z-h/2) >= 0
            assert (2*z*z-3*h*z+h*h == 0) == (j == c or j == c-1)
    print('Checked 2,880 dyadic counter inequalities and their active constraints.')
    sink_check()
    print('Checked all 40 sink terminals, recurrences through L = 1728 and 500 deadlines.')
    print(f'Building the table for exponent {args.power}.')
    result = table(args.power.numerator, args.power.denominator)
    if args.export:
        args.export.write_text(json.dumps(result, default=str)+'\n')
