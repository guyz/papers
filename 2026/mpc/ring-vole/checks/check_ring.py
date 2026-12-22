"""Deterministic algebra tests over tiny negacyclic rings. No security estimates."""
from fractions import Fraction
from itertools import product
from random import Random

rng = Random(50791)


def mul(x, y):
    n = len(x)
    z = [0] * n
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            k = i + j
            z[k % n] += (-1 if k >= n else 1) * a * b
    return tuple(z)


def add(*rows):
    return tuple(map(sum, zip(*rows)))


def scale(a, row):
    return tuple(a * x for x in row)


def sub(x, y):
    return add(x, scale(-1, y))


def dot(x, y):
    return add(*(mul(a, b) for a, b in zip(x, y)))


def reduce_ring(x, q):
    return tuple(a % q for a in x)


def exact_collision(n, Q, P):
    """Enumerate every binary pad pair and count all possible bases by convolution."""
    q = 2**Q
    pads = list(product((0, 1), repeat=n))
    ring = list(product(range(q), repeat=n))
    # Distribution of A * (rho-rho') for a single pad, over all bases and pads.
    freq = {}
    for u, v, a in product(pads, pads, ring):
        delta = reduce_ring(mul(a, sub(u, v)), q)
        freq[delta] = freq.get(delta, 0) + 1
    cur = {(0,) * n: 1}
    for _ in range(P):
        nxt = {}
        for x, i in cur.items():
            for y, j in freq.items():
                z = reduce_ring(add(x, y), q)
                nxt[z] = nxt.get(z, 0) + i * j
        cur = nxt
    measured = Fraction(q**n * cur[(0,) * n], sum(cur.values())) - 1
    predicted = sum(Fraction(2**(j-1), 2**(j*P)) for j in range(1, n+1))
    predicted += Fraction(2**(n*Q) - 2**n, 2**(P*n))
    assert measured == predicted


def run(n, M, y, N, b, L, P, crs=None):
    B, q, m = 2**b, 2**(b*L), 2*L
    zero, one = (0,) * N, (1,) + (0,) * (N-1)

    def red(x):
        return reduce_ring(x, q)

    def uniform():
        return tuple(rng.randrange(q) for _ in range(N))

    def short():
        return tuple(rng.randrange(-1, 2) for _ in range(N))

    def digits(x):
        out = [tuple((a // B**k) % B for a in x) for k in range(L)]
        assert add(*(scale(B**k, a) for k, a in enumerate(out))) == x
        return out

    def agrees(S, R, target, err):
        assert red(sub(S, R)) == red(add(target, err))

    r = 1
    while N * L * 2**r < n:
        r += 1
    if crs is None:
        crs = ([uniform() for _ in range(m)], [uniform() for _ in range(L+P)])
    aa, A = crs
    cols = [digits(a) for a in aa]
    x = [rng.randrange(M) for _ in range(n)]
    x[0], x[-1] = M-1, 1
    padded = x + [0] * (N*L*2**r - n)
    entries = [tuple(padded[i:i+N]) for i in range(0, len(padded), N)]
    tree = [[entries[i:i+L] for i in range(0, len(entries), L)]]
    for _ in range(r):
        stage = []
        for i in range(0, len(tree[-1]), 2):
            z = tree[-1][i] + tree[-1][i+1]
            stage.append([dot(column, z) for column in zip(*cols)])
        tree.append(stage)
    tree.reverse()
    v = tree[0][0] + [tuple(rng.randrange(2) for _ in range(N)) for _ in range(P)]
    h = red(dot(A, v))
    # The receiver only uses the public bases and y in message generation.
    secrets = [short() for _ in range(r)]
    tau = (2*q*y + M) // (2*M)
    targets = [[red(scale(B**k, s)) for k in range(L)] for s in secrets]
    targets.append([scale(tau, one)])
    # Compare a direct table with the punctured-tag expansion for an arbitrary pad.
    gamma = rng.randrange(q)
    masked = (tau + gamma) % q
    roots = {}
    for j, c in product(range(L), repeat=2):
        t = short()
        e = [short() for _ in A]
        V = [red(add(mul(t, a), e[i], targets[0][c] if i == j else zero))
             for i, a in enumerate(A)]
        roots[j, c] = t, V, e
    tables = []
    for level, s in enumerate(secrets):
        tab = {}
        for j, c in product(range(m), range(len(targets[level+1]))):
            U = [uniform() for _ in range(L)]
            F, e = [short() for _ in U], [short() for _ in range(m)]
            W = [red(add(mul(s, a), f)) for a, f in zip(U, F)]
            C = [red(sub(add(dot(W, col), e[i]),
                         targets[level+1][c] if i == j else zero))
                 for i, col in enumerate(cols)]
            if level == r-1:
                unshifted = [red(add(dot(W, col), e[i])) for i, col in enumerate(cols)]
                hardwired = unshifted[:]
                hardwired[j] = red(add(hardwired[j], scale(gamma, one)))
                expanded = hardwired[:]
                expanded[j] = red(sub(expanded[j], scale(masked, one)))
                assert expanded == C
                for other in [0, 1, q-1]:
                    assert red(sub(hardwired[j], scale(other, one))) == red(
                        sub(unshifted[j], scale((other-gamma) % q, one)))
            tab[j, c] = [digits(a) for a in U], C, F, e
        tables.append(tab)
    alpha = rng.randrange(q)

    # Check each root identity before expanding.
    current = {}
    for (j, c), (t, V, e) in roots.items():
        S, R, err = red(dot(V, v)), red(mul(t, h)), dot(e, v)
        agrees(S, R, mul(v[j], targets[0][c]), err)
        current[j, c] = S, R, err
    states = [current]
    H = M * (m*N*(B-1))**r
    bound = N * (L*H + P)
    for level, tab in enumerate(tables):
        bound = N*L*L*(B-1)*bound + N*(L+m)*H
        nxt = []
        for pos, cur in enumerate(states):
            parent = tree[level][pos]
            z = tree[level+1][2*pos] + tree[level+1][2*pos+1]
            children = [{}, {}]
            for (j, c), (D, C, F, e) in tab.items():
                def transfer(which):
                    return add(*(mul(D[a][k], cur[a, k][which])
                                 for a, k in product(range(L), repeat=2)))
                S = red(sub(transfer(0), dot(C, z)))
                R = red(transfer(1))
                err = sub(transfer(2), add(dot(F, parent), dot(e, z)))
                agrees(S, R, mul(z[j], targets[level+1][c]), err)
                assert max(map(abs, err)) <= bound
                children[j//L][j % L, c] = S, R, err
            nxt += children
        states = nxt
    assert n*M*(bound+M+1) < q

    def convert(a):
        return M * ((a+alpha) % q) // q

    actual = []
    for state in states:
        for j in range(L):
            S, R, err = state[j, 0]
            actual.extend((convert(a)-convert(b)) % M for a, b in zip(S, R))
    assert actual[:n] == [a*y % M for a in x]
    return crs, r


if __name__ == "__main__":
    for N, Q, P in [(2, 2, 1), (2, 3, 5), (4, 2, 3)]:
        exact_collision(N, Q, P)
    print("3 exhaustive pad collision counts passed, including nonunit differences.")
    # Independent check of the conversion inequality on all shifts.
    count = 0
    for q, M in product([8, 16, 32], range(2, 10)):
        for x, y, err in product(range(M), range(M), range(-3, 4)):
            raw = x * ((2*q*y+M)//(2*M)) + err
            fail = sum((M*((a+raw) % q)//q - M*a//q - x*y) % M != 0
                       for a in range(q))
            residual = abs(M*raw - q*x*y)
            assert fail <= min(q, residual)
            if residual < q:
                assert fail == residual
            count += 1
    print(f"{count} scalar cases passed for every dither.")
    for n, M, N, b, L, P in [(7, 6, 2, 8, 10, 12), (131, 17, 4, 8, 15, 20),
                              (271, 32, 4, 8, 16, 23)]:
        setup = None
        for y in [0, M-1, 1]:
            setup, r = run(n, M, y, N, b, L, P, setup)
        print(f"3 invocations and affine table checks passed under one CRS for n={n}, M={M}, depth={r}.")
