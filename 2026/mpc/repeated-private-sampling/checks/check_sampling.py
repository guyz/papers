"""Verify the one-draw obstruction and construct private protocols for 2 and 3 draws.

Run with python3 check_sampling.py. All calculations use exact rational numbers.
"""

from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import product

terms = (-2, -1, 2)
matrix = ((8, 231, 1), (231, 4185, 2730), (1, 2730, 1479))
total = sum(map(sum, matrix))
weights = {(i, j): F(matrix[r][s], total)
           for r, i in enumerate(terms) for s, j in enumerate(terms)}
inputs = tuple(product((-1, 1), repeat=2))


def t(i):
    return (F(2)**i-1)/(F(2)**i+1)


def law(a, b, i, j):
    return weights[i, j]*(1+a*t(i))*(1+b*t(j))


def obstruction():
    assert total == 11596
    for a, b in inputs:
        values = [law(a, b, *label) for label in weights]
        assert sum(values) == 1 and min(values) > 0
    hinge = lambda i: max(F(0), t(i)+F(1, 3))
    end = sum(w*hinge(i)*hinge(j) for (i, j), w in weights.items())
    gap = hinge(0)**2-end
    assert gap == F(16, 225*total) > 0
    print(f"One draw: initial potential 1/9, terminal {end}, deficit {gap}.")


def split(v):
    """Split the symmetric law into a row-balanced matrix and its transpose."""
    idx = sorted({i for i, j in v if i})
    w = {(i, j): v[i, j]*t(i)*t(j) for i, j in product(idx, repeat=2)}
    demand = {i: -sum(w[i, j] for j in idx) for i in idx}
    assert sum(demand.values()) == 0
    margins = []
    for mask in range(1, 2**len(idx)-1):
        part = {i for r, i in enumerate(idx) if (mask >> r) & 1}
        margin = sum(abs(w[i, j]) for i in part for j in idx if j not in part)
        margin -= abs(sum(demand[i] for i in part))
        assert margin >= 0
        margins.append(margin)
    print(f"  {len(margins)} nontrivial cuts, minimum slack {min(margins)}.")

    # The residual capacity starts at |w| in either direction.
    start, end = "source", "sink"
    vertices = [start, *idx, end]
    residual = defaultdict(F, {pair: abs(z) for pair, z in w.items()})
    for i, d in demand.items():
        if d > 0:
            residual[start, i] = d
        else:
            residual[i, end] = -d
    while any(residual[start, i] for i in idx):
        parent, queue = {start: None}, deque([start])
        while queue and end not in parent:
            i = queue.popleft()
            for j in vertices:
                if j not in parent and residual[i, j] > 0:
                    parent[j] = i
                    queue.append(j)
        assert end in parent
        path, item = [], end
        while item != start:
            path.append((parent[item], item))
            item = parent[item]
        gap = min(residual[edge] for edge in path)
        for i, j in path:
            residual[i, j] -= gap
            residual[j, i] += gap
    q = {}
    for (i, j), z in v.items():
        if i and j:
            f = abs(w[i, j])-residual[i, j]
            q[i, j] = (z+f/(t(i)*t(j)))/2
        elif i == j:
            q[i, j] = z/2
        else:
            q[i, j] = z if i else F(0)
    grid = [0, *idx]
    for i, j in v:
        assert 0 <= q[i, j] and q[i, j]+q[j, i] == v[i, j]
    for i in grid:
        assert sum(q[i, j]*t(j) for j in grid) == 0
    assert sum(q.values()) == F(1, 2)
    assert sum(q[i, j]*t(i) for i, j in q) == 0
    return q, grid


def verify(k):
    print(f"{k} draws:")
    rows = []
    v = defaultdict(F)
    for labels in product(weights, repeat=k):
        i, j = (sum(pair[h] for pair in labels) for h in (0, 1))
        target = {}
        for a, b in inputs:
            prob = F(1)
            for label in labels:
                prob *= law(a, b, *label)
            target[a, b] = prob
        mass = sum(target.values())/4
        for a, b in inputs:
            assert target[a, b] == mass*(1+a*t(i))*(1+b*t(j))
        v[i, j] += mass
        rows.append((i, j, mass, target))
    assert sum(v.values()) == 1 and all(z > 0 for z in v.values())
    q, grid = split(v)
    r = {i: sum(q[i, j] for j in grid) for i in grid}
    for a in (-1, 1):
        assert sum(2*r[i]*(1+a*t(i)) for i in grid) == 1
        for i in grid:
            assert r[i] > 0
            assert sum(q[i, j]*(1+a*t(j))/r[i] for j in grid) == 1
    for i, j in v:
        assert sum(z/v[i, j] for h, l, z, _ in rows if (h, l) == (i, j)) == 1
    # Include the order coin, both coordinate messages and the output labels.
    # The conditional probability of each transcript given the output must
    # be identical for all four inputs.
    for i, j, mass, target in rows:
        order_probs = set()
        for (a, b), expected in target.items():
            ab = F(1, 2)*2*r[i]*(1+a*t(i))*q[i, j]*(1+b*t(j))/r[i]
            ba = F(1, 2)*2*r[j]*(1+b*t(j))*q[j, i]*(1+a*t(i))/r[j]
            label_choice = mass/v[i, j]
            assert (ab+ba)*label_choice == expected
            order_probs.add(ab*label_choice/expected)
        assert order_probs == {q[i, j]/v[i, j]}
    print(f"  Verified {len(rows)} ordered outputs on all four input pairs.")
    print("  The distribution of the speaker order given each output is input-independent.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    obstruction()
    verify(2)
    verify(3)
