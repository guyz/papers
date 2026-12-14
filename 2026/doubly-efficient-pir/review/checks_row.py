#!/usr/bin/env python3
"""Referee's check of the three properties of the row weights W (Appendix B.2).

V is identified with A = F_2[x]/(f), f irreducible of degree m = 24h + 3*ceil(log D),
e = 1 and phi = coefficient of x^0. The list of Lemma A.1 comes from checks.flag_expand.
Letters: blank, or 2^l for l < m. With q(blank) = sigma(t), q(2^l) = (sigma_hat (1+t))^(2^l)
and W(theta) = pi(sum over the list of prod_i q_i(theta_i)), the script checks
  (1) W = 0 on every word with at least h blanks,
  (2) the sum of all weights is 1,
  (3) for nonblank letters c_i on a nonempty set S with wt(sum c_i) < h, the weights of the
      words fixed on S sum to 0.
Sums over a full alphabet in a slot are taken by distributivity. Trace duality is tested directly.
"""
import os, sys, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from checks import flag_expand, par, GF

random.seed(99)

def pmod(a, f):
    df = f.bit_length()
    while a.bit_length() >= df:
        a ^= f << (a.bit_length() - df)
    return a

def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a

def irreducible(m):
    primes = [q for q in range(2, m + 1) if m % q == 0 and all(q % r for r in range(2, q))]
    low = 3
    while True:
        f = (1 << m) | low
        K = GF(m, f)
        s = 2; ok = True; pw = {}
        for i in range(1, m + 1):
            s = K.mul(s, s); pw[i] = s
        if s == 2 and all(pgcd(pw[m // q] ^ 2, f) == 1 for q in primes):
            return f
        low += 2

def check(h, D, max_S=3):
    m, lst = flag_expand(h, D)
    f = irreducible(m); K = GF(m, f)
    def trace(z):
        s = 0
        for _ in range(m):
            s ^= z; z = K.mul(z, z)
        assert s in (0, 1)
        return s
    # dual basis: dual[j] with Tr(dual[j] * x^i) = [i == j]
    xp = [1]
    for _ in range(2 * m):
        xp.append(K.mul(xp[-1], 2))
    trx = [trace(z) for z in xp]
    rows = [(sum(trx[i + j] << i for i in range(m)), 1 << j) for j in range(m)]
    piv = {}
    for r, tag in rows:                                # Gaussian elimination, keeping the combination
        for pb in sorted(piv, reverse=True):
            if r >> pb & 1:
                r ^= piv[pb][0]; tag ^= piv[pb][1]
        pb = r.bit_length() - 1
        assert r, "trace form must be nondegenerate"
        for k2 in list(piv):
            if piv[k2][0] >> pb & 1:
                piv[k2] = (piv[k2][0] ^ r, piv[k2][1] ^ tag)
        piv[pb] = (r, tag)
    # now each piv[pb] = (1 << pb, tag): sum over j in tag of (row j) = unit vector pb
    # row j applied to a = sum a_i x^i gives Tr(a x^j). We need a with Tr(a x^j) = s_j: solve M a = s.
    Minv_cols = {pb: tag for pb, (r, tag) in piv.items()}        # M symmetric, so M^{-1} is too
    def hat(s):
        a = 0
        for j in range(m):
            if s >> j & 1:
                a ^= Minv_cols[j]
        return a
    for _ in range(50):
        s = random.getrandbits(m); z = random.getrandbits(m)
        assert trace(K.mul(hat(s), z)) == par(s & z), "trace duality"
    # per list item and slot: table over letters, index 0 = blank, index l+1 = letter 2^l
    tabs = []
    for (t, forms) in lst:
        item = []
        for s in forms:
            base = K.mul(hat(s), t ^ 1)
            row = [par(s & t)]
            y = base
            for l in range(m):
                row.append(y); y = K.mul(y, y)
            assert y == base
            tot = 0
            for v in row: tot ^= v
            assert tot == par(s & 1), "the letters of a slot must sum to sigma(1)"
            item.append((row, tot))
        tabs.append(item)
    pi = lambda z: z & 1
    def Wsum(fixed):
        """fixed: dict slot -> letter index. Other slots are summed over the alphabet."""
        acc = 0
        for item in tabs:
            v = 1
            for i in range(D):
                v = K.mul(v, item[i][0][fixed[i]] if i in fixed else item[i][1])
                if v == 0: break
            acc ^= v
        return pi(acc)
    assert Wsum({}) == 1                                               # property 2
    n1 = 0
    if h <= D:                                                         # property 1
        for nb in range(h, D + 1):
            for blanks in itertools.combinations(range(D), nb):
                rest = [i for i in range(D) if i not in blanks]
                for letters in itertools.product(range(1, m + 1), repeat=len(rest)) if len(rest) <= 2 else \
                        (tuple(random.randrange(1, m + 1) for _ in rest) for _ in range(2000)):
                    fx = {i: 0 for i in blanks}; fx.update(dict(zip(rest, letters)))
                    assert Wsum(fx) == 0; n1 += 1
    n3 = 0
    for size in range(1, min(D, max_S) + 1):                           # property 3
        for S in itertools.combinations(range(D), size):
            for ls in itertools.product(range(m), repeat=size):
                if bin(sum(1 << l for l in ls)).count("1") < h:
                    assert Wsum({i: l + 1 for i, l in zip(S, ls)}) == 0; n3 += 1
    # the complementary case must not vanish identically, otherwise the test would be empty
    nz = 0
    for _ in range(300):
        size = random.randrange(1, D + 1)
        S = random.sample(range(D), size)
        nz += Wsum({i: random.randrange(1, m + 1) for i in S})
    print(f"  h={h} D={D} m={m}: {len(lst)} list entries; property 1 on {n1} words, property 2, "
          f"property 3 on {n3} fixings (sets of size <= {min(D, max_S)}); "
          f"{nz}/300 random fixings have nonzero total weight")

if __name__ == "__main__":
    for h, D, ms in [(2, 2, 2), (2, 3, 3), (2, 4, 3), (2, 5, 2), (3, 2, 2), (3, 3, 2), (3, 4, 2), (4, 3, 2)]:
        check(h, D, ms)
    print("ROW WEIGHT CHECKS PASSED")
