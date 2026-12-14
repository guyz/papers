#!/usr/bin/env python3
"""Referee's independent finite checks for paper.tex. Standard library only.

1. Lemma 2.2 (ordered majority sum): accuracy as a polynomial identity, small (d,h).
2. Section 4 explicit pass with d=h=2: GU = F(u,v) + old output on all 16384 assignments.
3. Equation (A.2) with the printed binomial weights, random multilinear f.
4. Appendix A (flag argument): the evaluation identity (A.1), the detection bound,
   the level bound p+1 <= m-q, the profile invariant and the child counts.
5. Lemma 3.1 homogenization on the paper's two-slot example over F_32.
6. Interpolation identity (B.1) from F_8 into F_16.
"""
import itertools, random, sys
from math import comb, ceil, log2

random.seed(20261214)
par = lambda x: bin(x).count("1") & 1

# ---------------------------------------------------------------- 1, 2
def majority_monomials(k):
    """Monomials (as frozensets of positions 0..2k-2) of the multilinear majority on 2k-1 bits."""
    m = 2 * k - 1
    mons = []
    for A in range(1 << m):
        # Moebius coefficient: XOR of maj over subsets of A
        c = 0
        S = A
        while True:
            c ^= 1 if bin(S).count("1") >= k else 0
            if S == 0:
                break
            S = (S - 1) & A
        if c:
            mons.append(frozenset(j for j in range(m) if A >> j & 1))
    return mons

def block_words(k, start, i, pad_to):
    """F_{i,k} on positions start.., padded to length pad_to. A word maps position -> 'u' or i."""
    if k == 0:
        return []
    m = 2 * k - 1
    words = []
    for A in majority_monomials(k):
        w = {}
        for j in range(pad_to):
            w[start + j] = i if (j < m and j in A) else "u"
        words.append(w)
    return words

def ordered_words(d, h, s):
    """All words of the sum (2.3) for singleton groups with majority blocks. Returned with repetition."""
    out = []
    def rec(i, start, budget, acc):
        if i == d:
            w = dict(acc)
            for j in range(start, s):
                w[j] = "u"
            out.append(w)
            return
        for e in range(budget):
            l = 2 * e + 1
            for w in block_words(e + 1, start, i, l) + block_words(e, start, i, l):
                acc2 = dict(acc); acc2.update(w)
                rec(i + 1, start + l, budget - e, acc2)
    rec(0, 0, h, {})
    return out

def expand_words(words, d, s):
    """Substitute v_{ji} = b_{ji} + u_j g_i. Result: dict T(frozenset of u positions) -> set of
    monomials in g,b (frozensets), all multilinear, coefficients mod 2."""
    coeff = {}
    for w in words:
        A = [j for j in range(s) if w[j] != "u"]
        for mask in range(1 << len(A)):
            R = [A[t] for t in range(len(A)) if mask >> t & 1]          # positions taking the pad
            T = frozenset(j for j in range(s) if j not in R)
            mon = frozenset([("b", j, w[j]) for j in R] + [("g", w[j]) for j in A if j not in R])
            c = coeff.setdefault(T, set())
            c ^= {mon}
    return coeff

def check_lemma_2_2():
    for d, h in [(1, 1), (1, 2), (2, 1), (2, 2), (3, 2), (2, 3), (1, 3), (3, 3), (4, 2)]:
        s = d + 2 * h - 2
        words = ordered_words(d, h, s)
        coeff = expand_words(words, d, s)
        G = frozenset(("g", i) for i in range(d))
        for T, c in coeff.items():
            if len(T) == s:
                assert c == {G}, (d, h, "leading")
            elif len(T) > s - h:
                assert not c, (d, h, T)
        # one more position: the tail pads the sum
        coeff = expand_words(ordered_words(d, h, s + 1), d, s + 1)
        for T, c in coeff.items():
            assert (c == {G}) if len(T) == s + 1 else (not c or len(T) <= s + 1 - h)
        print(f"  Lemma 2.2 d={d} h={h} s={s}: {len(words)} words, accuracy holds as a polynomial identity")

def check_pass_exhaustive():
    d = h = 2; s = 4
    words = ordered_words(d, h, s)
    n = 0
    for bits in itertools.product((0, 1), repeat=d + s + d * s):
        g = bits[:d]; u = bits[d:d + s]; b = bits[d + s:]
        B = lambda j, i: b[j * d + i]
        F = 0; old = 0
        for w in words:
            term = 1
            for j in range(s):
                term &= u[j] if w[j] == "u" else (B(j, w[j]) ^ (u[j] & g[w[j]]))
            F ^= term
            A = [j for j in range(s) if w[j] != "u"]
            for mask in range(1 << len(A)):
                R = [A[t] for t in range(len(A)) if mask >> t & 1]
                if len(R) < h:
                    continue
                t2 = 1
                for j in A:
                    t2 &= B(j, w[j]) if j in R else g[w[j]]
                for j in range(s):
                    if j not in R:
                        t2 &= u[j]
                old ^= t2
        assert (g[0] & g[1] & u[0] & u[1] & u[2] & u[3]) == (F ^ old)
        n += 1
    print(f"  explicit pass d=h=2: GU = F(u,v) + old output on all {n} assignments "
          f"(this includes every identification of repeated labels)")

# ---------------------------------------------------------------- 3
def a_coef(r, d, l):
    top = d - 1 - (r - l)
    return sum(comb(l, q) for q in range(0, top + 1)) % 2 if top >= 0 else 0

def b_coef(r, d, l):
    u = r - d + 1
    return sum(a_coef(r, d, v) * (comb(r - l, v - l) if v >= l else 0) for v in range(u, r + 1)) % 2

def check_layers():
    for u in range(1, 5):
        for d in range(1, 5):
            r = u + d - 1
            for _ in range(40):
                fS = [random.randrange(2) for _ in range(1 << r)]
                def f(z):
                    v = 0; S = z
                    while True:
                        v ^= fS[S]
                        if S == 0: break
                        S = (S - 1) & z
                    return v
                rhs = 0
                for z in range(1 << r):
                    l = bin(z).count("1")
                    if l >= u and a_coef(r, d, l):
                        rhs ^= f(z)
                    if l >= d and b_coef(r, d, l):
                        rhs ^= fS[z]
                    if l < u:
                        assert a_coef(r, d, l) == 0
                assert rhs == fS[0], (u, d)
    print("  (A.2) holds with the printed a_l, b_l for all 1 <= u,d <= 4 (40 random f each)")

# ---------------------------------------------------------------- 4
class Stats:
    splits = 0; maxlevel = 0; terms = 0

def in_span(vecs, x):
    basis = []
    for v in vecs:
        for bv in basis:
            v = min(v, v ^ bv)
        if v:
            basis.append(v)
    for bv in basis:
        x = min(x, x ^ bv)
    return x == 0

def solve(rows, rhs):
    """A point v with par(rows[i] & v) = rhs[i]. Rows are independent."""
    piv = []
    for r0, c0 in zip(rows, rhs):
        r, c = r0, c0
        for (pr, pc, pb) in piv:
            if r >> pb & 1:
                r ^= pr; c ^= pc
        assert r
        pb = (r & -r).bit_length() - 1
        piv.append((r, c, pb))
    v = 0
    for (r, c, pb) in reversed(piv):
        if par(r & v) ^ c:
            v ^= 1 << pb
    for r0, c0 in zip(rows, rhs):
        assert par(r0 & v) == c0
    return v

def flag_expand(h, D):
    k = h - 1
    m = 24 * h + 3 * ceil(log2(D)) if D > 1 else 24 * h
    out = {}

    def Eval(x, forms, active, deg, basis, q, P):
        # profile invariant at the start of a round
        for l in range(len(basis) + 1):
            outside = sum(1 for i in active if not in_span(basis[:l], forms[i]))
            assert outside * 4 ** l <= P * 3 ** l, ("profile", q, l)
        items = [(0, tuple(forms))]
        if deg == 0:
            return items
        return items + Diff(x, 0, forms, active, deg, basis, q, P, -1)

    def Diff(x, y, forms, active, deg, basis, q, P, prev_level):
        w = x ^ y
        if all(par(bv & w) == 0 for bv in basis):
            return []                                   # zero direction in the quotient
        I = [i for i in active if par(forms[i] & w)]
        U = len(I)
        if U <= 1:
            frozen = I[0] if U else None
            act2 = [i for i in active if i != frozen]
            l0 = next(i for i, bv in enumerate(basis) if par(bv & w))
            basis2 = basis[:l0] + [bv ^ (basis[l0] if par(bv & w) else 0) for bv in basis[l0 + 1:]]
            sub = Eval(x, forms, act2, deg - 1, basis2, q + 1, 128 * P)
            return [(z, f) for (z, f) in sub] + [(z ^ w, f) for (z, f) in sub]
        Stats.splits += 1
        T = U - 1; d = -(-T // 4); a = T // 8; U1 = U - d; u = d + a; r = u + d - 1
        assert r + a <= U1 and r <= U
        p = 0
        while 4 ** p * T < 8 * P * 3 ** p:
            p += 1
        assert p > prev_level, "levels must increase on a branch"
        assert p + 1 <= len(basis), ("level", p, len(basis), q)
        Stats.maxlevel = max(Stats.maxlevel, p)
        outside = sum(1 for i in active if not in_span(basis[:p], forms[i]))
        assert outside <= a, ("outside", outside, a)
        v = solve(basis[:p + 1], [0] * p + [1])
        mu = basis[p]
        if par(mu & w):
            c = next(bv for bv in basis[:p] if par(bv & w))
            mu ^= c
        assert par(mu & v) == 1 and par(mu & w) == 0
        I0 = I[:r]
        res = []
        for mask in range(1 << r):
            sel = [I0[t] for t in range(r) if mask >> t & 1]
            l = len(sel)
            if l >= d and b_coef(r, d, l):
                f2 = list(forms)
                for i in sel: f2[i] = mu
                assert sum(1 for i in active if par(f2[i] & w)) <= U1
                res += Diff(x, y, f2, active, deg, basis, q, P, p)
            if l >= u and a_coef(r, d, l):
                f2 = list(forms)
                for i in sel: f2[i] ^= mu
                assert sum(1 for i in active if par(f2[i] & v)) <= U1
                assert sum(1 for i in active if par(f2[i] & (w ^ v))) <= U1
                res += Diff(x, x ^ v, f2, active, deg, basis, q, P, p)
                res += Diff(x ^ v, y, f2, active, deg, basis, q, P, p)
        return res

    basis = [1 << i for i in range(m)]
    items = Eval(1, [1] * D, list(range(D)), k, basis, 0, D)
    for it in items:
        out[it] = out.get(it, 0) ^ 1
    lst = [it for it, c in out.items() if c]
    for (t, forms) in lst:
        assert sum(par(f & t) for f in forms) <= k, "detection bound"
    return m, lst

def check_flag():
    for h, D in [(1, 3), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 2), (3, 3), (3, 4)]:
        Stats.splits = 0; Stats.maxlevel = 0
        m, lst = flag_expand(h, D)
        k = h - 1
        low = max(Stats.maxlevel + 6, 12)
        bad = 0
        for trial in range(400):
            nterms = random.randrange(1, 5)
            terms = []
            for _ in range(nterms):
                deg = random.randrange(0, k + 1)
                coords = random.sample(range(low), deg)
                ys = [random.getrandbits(low) | (random.getrandbits(m) if random.random() < .3 else 0)
                      for _ in range(D)]
                if random.random() < .5:
                    ys = [y | 1 for y in ys]
                if random.random() < .5 and deg:
                    coords[0] = 0
                terms.append((coords, ys))
            def g(t, forms):
                val = 0
                for coords, ys in terms:
                    v1 = 1
                    for c in coords: v1 &= t >> c & 1
                    for f, y in zip(forms, ys): v1 &= par(f & y)
                    val ^= v1
                return val
            lhs = g(1, [1] * D)
            rhs = 0
            for (t, forms) in lst:
                rhs ^= g(t, forms)
            bad += lhs != rhs
        assert bad == 0, (h, D, bad)
        print(f"  flag expansion h={h} D={D} m={m}: {len(lst)} summands, {Stats.splits} splits, "
              f"top level {Stats.maxlevel}; identity (A.1) on 400 random g, at most {k} detecting forms")

# ---------------------------------------------------------------- 5, 6
class GF:
    def __init__(self, n, poly):
        self.n = n; self.poly = poly; self.size = 1 << n
    def mul(self, a, b):
        r = 0
        while b:
            if b & 1: r ^= a
            b >>= 1; a <<= 1
            if a >> self.n & 1: a ^= self.poly
        return r
    def pw(self, a, e):
        r = 1
        while e:
            if e & 1: r = self.mul(r, a)
            a = self.mul(a, a); e >>= 1
        return r
    def inv(self, a):
        return self.pw(a, self.size - 2)

def check_row_example():
    K = GF(5, 0b100101); m = 5; Q = 31
    P = [3, 5, 6]
    R = [(8, 16)] + [(e, 16) for e in P] + [(8, e) for e in P]      # exponents (alpha_1, alpha_2)
    assert max(a + b for a, b in R) < Q
    ej = [1 << j for j in range(m)]
    pi = lambda x: x & 1                                             # linear, fixes 1
    count = 0
    for g1, g2 in itertools.product((0, 1), repeat=2):
        for pads in range(1 << 10):
            b = [[pads >> (2 * j + i) & 1 for i in range(2)] for j in range(m)]
            vals = []
            for ubits in range(1 << m):
                u = [ubits >> j & 1 for j in range(m)]
                zeta = 0; V = [0, 0]
                for j in range(m):
                    if not u[j]: zeta ^= ej[j]
                    for i, gi in enumerate((g1, g2)):
                        if b[j][i] ^ (u[j] & gi): V[i] ^= ej[j]
                acc = 0
                for (a1, a2) in R:
                    acc ^= K.mul(K.pw(zeta, Q - a1 - a2), K.mul(K.pw(V[0], a1), K.pw(V[1], a2)))
                vals.append(pi(acc)); count += 1
            assert vals[(1 << m) - 1] == 0                           # zeta = 0
            # Moebius coefficients of degree 5 and 4
            def coef(Tm):
                c = 0; S = Tm
                while True:
                    c ^= vals[S]
                    if S == 0: break
                    S = (S - 1) & Tm
                return c
            assert coef(31) == (g1 & g2)
            for j in range(m):
                assert coef(31 ^ (1 << j)) == 0
    print(f"  two-slot row example over F_32: accuracy 2 on five positions, {count} evaluations")

def check_interpolation():
    A = GF(3, 0b1011); E = GF(4, 0b10011)
    v = 3; M = 3
    pts = list(range(1, 1 + 1 + M * (v - 1)))                         # 7 distinct points of F_16
    pi = lambda c: (c >> 1) & 1 ^ (c & 1)                             # a linear functional with pi(1)=1
    theta_pow = [A.pw(2, dd) for dd in range(M * (v - 1) + 1)]
    def pmul(p, q):
        r = [0] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, bq in enumerate(q):
                r[i + j] ^= E.mul(a, bq)
        return r
    omega = []
    for x in pts:
        num = [1]; den = 1
        for y in pts:
            if y != x:
                num = pmul(num, [y, 1]); den = E.mul(den, x ^ y)
        dinv = E.inv(den)
        lag = [E.mul(c, dinv) for c in num]
        w = 0
        for dd, c in enumerate(lag):
            if pi(theta_pow[dd]): w ^= c
        omega.append(w)
    def rep(c, x):                                                   # [c](x) in E
        r = 0
        for dd in range(v):
            if c >> dd & 1: r ^= E.pw(x, dd)
        return r
    for c1, c2, c3 in itertools.product(range(8), repeat=3):
        lhs = pi(A.mul(c1, A.mul(c2, c3)))
        rhs = 0
        for x, w in zip(pts, omega):
            rhs ^= E.mul(w, E.mul(rep(c1, x), E.mul(rep(c2, x), rep(c3, x))))
        assert rhs == lhs
    print("  (B.1): pi(c1 c2 c3) over F_8 equals the 7-point sum over F_16 for all 512 triples")

if __name__ == "__main__":
    print("1."); check_lemma_2_2()
    print("2."); check_pass_exhaustive()
    print("3."); check_layers()
    print("4."); check_flag()
    print("5."); check_row_example()
    print("6."); check_interpolation()
    print("ALL CHECKS PASSED")
