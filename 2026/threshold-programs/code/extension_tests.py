"""Standalone checks of the threshold-program extensions. Python 3.10+."""
from itertools import product
from random import Random
from typing import NamedTuple

rng = Random(391537)

class Shift(NamedTuple):
    """d + 2^q floor((a x+c)/2^k), where 0 <= c < 2^k."""
    a: int
    c: int
    k: int
    d: int
    q: int

    def __call__(self, x):
        return self.d + (((self.a * x + self.c) >> self.k) << self.q)


def normalize(a, c, k, d, q, R):
    v, z = divmod(c, 1 << k)
    d += v << q
    K = (2 * R).bit_length()
    if k > K:
        if z >= R:
            gap = (1 << k) - z
            z = (1 << K) - gap if gap <= R else R
        k = K
    return Shift(a, z, k, d, q)


def shift_edge(a, c, m, k, R):
    if m >= k:
        return Shift(a,0,0,c >> k,m-k)
    return normalize(a, c >> m, k-m, 0, 0, R)


def shift_cat(f, g, R):
    a, c, k, d, q = f
    b, t, j, u, r = g
    intercept = b * c + ((1 << k) - 1 if b == -1 else 0)
    v = b * d + t
    if q >= j:
        return normalize(a*b, intercept, k, u + ((v >> j) << r), r+q-j, R)
    return normalize(a*b, intercept + ((v >> q) << k), k+j-q, u, r, R)


def check_shifts():
    count = 0
    for R in (1, 2, 3, 7, 8, 15, 31):
        for a, c, m, k in product((-1, 0, 1),range(-60,61,7),range(5),range(10)):
            f = shift_edge(a, c, m, k, R)
            for x in range(-R, R+1):
                assert f(x) == (a*(x << m) + c) >> k
                count += 1
    print('individual edge evaluations', count)
    count = 0
    for _ in range(25000):
        R = rng.randrange(1, 96)
        def sample():
            return shift_edge(rng.choice((-1, 0, 1)), rng.randrange(-512, 512),
                              rng.randrange(6), rng.randrange(15), R)
        f, g = sample(), sample()
        fg = shift_cat(f, g, R)
        assert 0 <= fg.c < (1 << fg.k) and fg.k <= (2*R).bit_length()
        for x in range(-R, R+1):
            if -R <= f(x) <= R:
                assert fg(x) == g(f(x))
                count += 1
    print('compositions on valid pairs', count)


def check_circuits():
    """Circuits of AND/OR gates with at most two incoming wires, counting duplicates."""
    gates = 0
    for _ in range(500):
        s = rng.randrange(2, 36)
        depth = rng.randrange(2, 15)
        incoming = [rng.randrange(3) for _ in range(s)]
        pos = [8 ** (s - 1 - j) for j in range(s)]
        def packed(counts):
            return sum(v * u for v, u in zip(counts, pos))
        base = 8**s
        X = packed(incoming)
        Z = X * base
        for _ in range(depth):
            Y = 0
            q = [rng.randrange(1, 3) for _ in range(s)]
            wires = [[rng.randrange(s) for _ in range(rng.randrange(3))]
                     for _ in range(s)]
            A = [0]*s
            for j, ws in enumerate(wires):
                for i in ws:
                    A[i] += pos[j]
            bits = [incoming[i] >= q[i] for i in range(s)]
            incoming = [sum(bits[i] for i in ws) for ws in wires]
            for i in range(s):
                D = pos[i]
                cost = q[i] * D
                assert (X >= cost) == bits[i]
                if X >= cost:
                    X -= cost
                    Y += A[i]
                if X >= D:
                    X -= D
                D *= base
                cost = q[i] * D - A[i]
                assert cost > 0 and (Z >= cost) == bits[i]
                if Z >= cost:
                    Z -= cost
                if Z >= D:
                    Z -= D
                assert 0 <= X < base and 0 <= Y < base and 0 <= Z < base*base
                gates += 1
            X, Y = Y, X
            assert X == packed(incoming) and Z == X and Y == 0
            for _ in range(3*s):
                Z *= 2
                assert Z < base * base
    print('gates checked in both simulations', gates)


class Record(NamedTuple):
    end: int
    path: tuple
    prefix: tuple
    coarse: tuple


def trace_grid(mode, n, w=4):
    """Direct simulation of all rows with full path lists for checking.
    In real mode use integer multiples of 2^(-frac) for estimates and
    multiples of 2^(-frac-n*w) for exact arithmetic.
    """
    U = 1 << w
    H = (n-1).bit_length()
    L = max(2, H)
    real = mode == 'real'
    M = 4*(L+2) if real else L
    E = [0]*(n+1)
    for i in reversed(range(n)):
        E[i] = E[i+1] + (rng.randrange(3) if mode == 'mix' else 0)
    A = [1 << e for e in E]
    R = (n+1)*U*A[0]
    radii = [(i+1)*U*A[0]//A[i] for i in range(n+1)]
    t = [rng.randrange(1-U, U) for _ in range(n)]
    x0 = rng.randrange(1-U, U)
    edge = {}
    for i, b in product(range(n), (0, 1)):
        succ = rng.choice((i+1, i+1, rng.randrange(i+1, n+1)))
        c = rng.randrange(1-U, U)
        if real:
            edge[i, b] = rng.randrange(-U, U+1), c, succ
        else:
            m = rng.randrange(1 + E[i] - E[i+1])
            k = rng.choice((0, 0, rng.randrange(w+L+1)))
            edge[i, b] = shift_edge(rng.choice((-1, 1, 0)), c, m, k, R), succ
    if real and n % 3 == 0:  # a true equality at the second instruction
        edge[0,int(x0 >= t[0])] = (0,t[1],1)
    p = 6
    bot = (4*M-1).bit_length() + p if real else 0
    frac = bot + (8*n*(R+1)).bit_length() if real else 0
    scale = 1 << frac
    ex = 1 << (n*w) if real else 1
    S = max(1, (((n+2)*U*A[0]-1)//M).bit_length())
    def go(entry, x):
        if real:
            a, c, j = edge[entry]
            y, rem = divmod(a*x, U)
            assert rem == 0
            return j, y+c*scale*ex
        f, j = edge[entry]
        return j, f(x)
    def finish(path,x):
        if real:
            a, c = scale, 0
            for step in path:
                b, d, _ = edge[step]
                a, c = b*a//U, d*scale + b*c//U
            return (a*x)//scale + c
        f = Shift(1, 0, 0, 0, 0)
        for step in path:
            f = shift_cat(f, edge[step][0], R)
        return f(x)
    def gap(i,x):
        return A[i]*max(x-t[i]*scale, t[i]*scale-x-(0 if real else 1))
    def center(row, h):
        i, b, r = row
        if i == 0:
            return x0*scale
        g = r*h//A[i]
        y = t[i]*scale + (g if b else -1-g)
        return min(max(y, -radii[i]*scale), radii[i]*scale)
    def route(i, x, path):
        for step in path:
            assert step == (i, int(x >= t[i]*scale*ex))
            i, x = go(step, x)
        return i, x

    rows = [(0, int(x0 >= t[0]), 0)] + list(product(range(1, n), (0, 1), range(5*M+1)))
    prev = []
    count = 0
    for s in range(S+bot+1):
        h = scale >> (s-S) if s >= S else scale << (S-s)
        D = M*h
        cur = []
        for l in range(H+1):
            table = {}
            for row in rows:
                i, b, r = row
                hi = min(n, ((i >> l)+1) << l)
                x = center(row, h)
                if s == 0 or l == 0:
                    v = Record(edge[i,b][-1], ((i,b),), (), (i,b,r//2))
                else:
                    left = cur[l-1][row]
                    v = left
                    mid = (i >> l << l) + (1 << (l-1))
                    if i < mid <= v.end < hi:
                        ext = prev[l][left.coarse]
                        assert ext.end >= mid
                        tmp = left.prefix + ext.path
                        assert tmp[:len(left.path)] == left.path
                        v = Record(ext.end, tmp, left.prefix, left.coarse)
                        if v.end < hi:
                            y = finish(tmp, x)
                            j = v.end
                            g = gap(j, y)
                            if (not real and h == 1) or 2*g > 3*D:
                                high = y >= t[j]*scale
                                index = (g+h//2)//h
                                assert 0 <= index <= 5*M
                                right = cur[l-1][j, int(high), index]
                                v = Record(right.end, tmp+right.path,
                                           tmp+right.prefix, right.coarse)
                u, state = i, x*ex
                loss = (2 if real else 1)*l*h
                for a, step in enumerate(v.path):
                    assert step == (u, int(state >= t[u]*scale*ex))
                    if a and (real or h > 1):
                        g = abs(state-t[u]*scale*ex) if real else gap(u,state)
                        assert 2*g >= (3*D-loss)*ex
                    u, state = go(step, state)
                assert u == v.end
                assert abs(state - ex*finish(v.path, x)) <= (ex*(scale >> bot)//8 if real else 0)
                if u < hi:
                    assert real or h > 1
                    g = abs(state-t[u]*scale*ex) if real else gap(u,state)
                    assert 2*g <= (3*D+loss)*ex
                elif s:
                    tail = prev[l][v.coarse]
                    assert v.prefix+tail.path == v.path
                    u, y = route(i,x*ex,v.prefix)
                    assert v.coarse[0]==u
                    dist = A[u]*abs(y-center(v.coarse,2*h)*ex)
                    assert 2*dist <= (loss+2*h)*ex
                table[row] = v
                count += 1
            cur.append(table)
        prev = cur
    root = cur[-1][rows[0]]
    i, y = route(0, x0*scale*ex, root.path)
    if i < n:
        assert real and abs(y-t[i]*scale*ex) < ex*(scale >> p)
    return count, i < n


def check_grids():
    for mode in ('mix','real'):
        count = stops = 0
        for _ in range(50):
            total, stopped = trace_grid(mode, rng.randrange(2, 13), w=3)
            count += total
            stops += int(stopped)
        print(mode, 'grid records', count, 'certified early stops', stops)


if __name__ == '__main__':
    check_shifts()
    check_circuits()
    check_grids()
