"""Three finite protocols. Exhaust the tapes, adaptive histories, labels and replay sets."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def ip(x, y):
    return (x & y).bit_count() % 2


def single(x, y, ra, rb):
    return (), (x,), (y,)


def adaptive(x, y, ra, rb):
    # A fresh private pad hides the first selected answer in a public message.
    # The parties permute the second pair of calls using that message.
    message = ra ^ rb ^ (x & y & 1)
    choices = x & 1, (x >> 1) ^ message
    a = tuple(int(h == k) for k in choices for h in range(2))
    b = (rb, rb ^ (y & 1), rb ^ (message & (y >> 1)), rb ^ ((1-message) & (y >> 1)))
    return (message,), a, b


# With H = [1 1 1 1 1 1], every pair is a good support.
COLUMNS = (0, 0, 1, 2, 4, 7)
REPS = {COLUMNS[i] ^ COLUMNS[j]: (i, j) for i, j in combinations(range(6), 2)}
assert set(REPS) == set(range(8))


def direct(x, y, ra, rb):
    a = tuple(int(i in REPS[x]) for i in range(6))
    b = tuple(ip(c, y) ^ rb for c in COLUMNS)
    return (), a, b


def verify(protocol, m, na, nb):
    N = 1 << m
    D = N+1
    # Unconditional view masses and fixed-tape laws on the opposite side.
    P, Q = Counter(), Counter()
    alice, bob = defaultdict(Counter), defaultdict(Counter)
    boxes, aw, bw = defaultdict(dict), {}, {}
    worlds = 0
    for x, y, ra, rb in product(range(N), range(N), range(na), range(nb)):
        t, a, b = protocol(x, y, ra, rb)
        q = len(a)
        ts = tuple(i*j for i, j in zip(a, b, strict=True))
        assert sum(ts) % 2 == ip(x, y)
        u, v = (x, ra, t, a, ts), (y, rb, t, b)
        p = F(1+(x == 0), D*N*na*nb)
        P[u] += p
        Q[v] += p
        alice[x, y, ra][u] += 1
        bob[x, y, rb][v] += 1
        total = 0
        for l in product(*[(j,) if i else (None, j) for i, j in zip(a, b)]):
            z = t, l
            r = F(1, 2**a.count(0))
            A = prod(1 if i else F(1, 2) if k is None else F(1, 4) for i, k in zip(a, l))
            B = prod(F(1, 3) if k is None else F(2, 3) for k in l)
            assert r*r == F(3, 2)**q*A*B
            assert aw.setdefault((z, u), A) == A
            assert bw.setdefault((z, v), B) == B
            assert (u, v) not in boxes[z]
            boxes[z][u, v] = p*r
            total += r
        assert total == 1
        worlds += 1

    for x, y, ra in alice:
        for yy in range(N):
            if ip(x, y) == ip(x, yy):
                assert alice[x, y, ra] == alice[x, yy, ra]
    for x, y, rb in bob:
        assert bob[x, y, rb] == bob[0, y, rb]

    total = left = right = 0
    for z, cells in boxes.items():
        U, V = {u for u, v in cells}, {v for u, v in cells}
        assert len(cells) == len(U)*len(V)
        X, Y = {u[0] for u in U}, {v[0] for v in V}
        assert all(len({ip(x, y) for y in Y}) == 1 for x in X)
        assert len(X)*len(Y) <= N
        scale = F(len(U)*len(V), na*nb*N*D)
        assert all(N*scale*(1+(u[0] == 0))**2 / len(U) <= 2*len(Y)*P[u] for u in U)
        assert all(D*scale / len(V) <= len(X)*Q[v] for v in V)
        AZ = sum(P[u]*aw[z, u] for u in U)
        BZ = sum(Q[v]*bw[z, v] for v in V)
        pz = sum(cells.values())
        # The original posterior factorization and the independent squared bound.
        ma, mb = Counter(), Counter()
        for (u, v), p in cells.items():
            ma[u] += p
            mb[v] += p
        assert all(p*pz == ma[u]*mb[v] for (u, v), p in cells.items())
        assert D*pz**2 <= 2*F(3, 2)**q*AZ*BZ
        total += pz
        left += AZ
        right += BZ
    assert total == 1 and left <= 1 and right <= 1
    assert D <= 2*F(3, 2)**q*left*right
    print(protocol.__name__, worlds, 'executions,', len(boxes), 'descriptions,',
          sum(map(len, boxes.values())), 'marked executions, budgets', left, right)


if __name__ == '__main__':
    verify(single, 1, 1, 1)
    verify(adaptive, 2, 2, 2)
    verify(direct, 3, 1, 2)
