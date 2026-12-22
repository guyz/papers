"""Finite checks for the packing dimensions, trees and product shares."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from functools import reduce
from operator import xor

if not __debug__:
    raise RuntimeError("Run without -O so the checks execute")


def parity(values):
    return reduce(xor, values, 0)


def dimensions():
    # Check the base counts and inequalities without floating-point rounding.
    for b in range(2, 3001):
        d = b + 1
        a = comb(d, 2) + comb(d, 3)
        m = a + d
        assert m <= b**3 and d <= b**2
        assert Fraction(m, a) == 1 + Fraction(6, b * (b + 2))
    # k is the bit length parameter in Section 3. Include both sides of jumps.
    cases = {j for i in range(1, 401) for j in (2**i-1, 2**i, 2**i+1) if j >= 2}
    for k in cases:
        b = 2
        while 2**(b*b) < k:
            b += 1
        w = K = m = a = 1
        base = comb(b+1, 2) + comb(b+1, 3)
        while w*b <= k:
            w *= b
            K *= b+1
            a *= base
            m *= base+b+1
        assert w <= k < w*b and K <= k**2 and a <= m <= k**3
        assert m*w*K <= k**5 or b == 2
    print("Dimension bounds for 2,999 bases and", len(cases), "values of k passed.")


def tree():
    # Each node has its own distinct symbolic basis vector. Knowing a seed
    # lets its holder expand that node. Check which nodes are reached.
    cases = 0
    for width in range(1, 10):
        for path in product((0, 1), repeat=width):
            known = set()
            target = 0
            for level, bit in enumerate(path, 1):
                children = {2*i+c for i in known for c in (0, 1)}
                opposite = range(1-bit, 2**level, 2)
                received = parity(1 << i for i in opposite)
                sibling = received ^ parity(1 << i for i in children if i % 2 != bit)
                target = 2*target + bit
                assert sibling == 1 << (target ^ 1)
                known = children | {sibling.bit_length()-1}
                assert known == set(range(2**level)) - {target}
            cases += 1
    print("Sibling recovery passed for", cases, "paths at depths 1 through 9.")


def frame(d):
    # Evaluate the base reconstruction on a representative of every label.
    coords = tuple(range(d))
    choices = list(combinations(coords, 2)) + list(combinations(coords, 3))
    tables = [(j,) for j in coords] + choices
    def mask(row):
        return sum(1 << j for j in row)
    def normalize(i, x):
        return x ^ mask(i) if x & (1 << i[0]) else x
    def quadratic(s, x):
        f = [0]*d
        if len(s) == 2:
            f[s[0]] = (x >> s[1]) & 1
        for tri in (a for a in choices if len(a) == 3 and set(s) <= set(a)):
            for j in tri:
                p, q = (v for v in tri if v != j)
                f[j] ^= (x >> p) & (x >> q) & 1
        return f
    # Store a whole a-by-d matrix as one integer with d bits per row.
    matrix = {}
    for x in range(2**d):
        forms = [quadratic(s,x) for s in choices]
        for row in tables:
            v = 0
            for j, s in enumerate(choices):
                value = (x if s == row else 0)
                if parity(forms[j][p] for p in row):
                    value ^= mask(s)
                v |= value << (d*j)
            label = (row, normalize(row,x))
            assert matrix.setdefault(label, v) == v
    for x in range(2**d):
        for j, s in enumerate(choices):
            active = [s] + [(p,) for p in s]
            assert parity(matrix[row, normalize(row,x)] for row in active) == x << (d*j)
    return choices,tables,normalize,matrix


def batch():
    for d in range(3, 9):
        frame(d)
    print("All base labels and basis choices passed for dimensions 3 through 8.")
    d = 3
    choices, tables, normalize, matrix = frame(d)
    cases = 0
    for x in range(1 << d):
        missing = [normalize(row, x) for row in tables]
        for u in range(1 << len(choices)):
            weights = [parity(((u >> j) & 1) for j,s in enumerate(choices)
                              if row == s or (len(row) == 1 and row[0] in s)) for row in tables]
            target = sum(x << (j*d) for j in range(len(choices)) if u >> j & 1)
            observed = set()
            for hidden in range(1 << len(tables)):
                # Subtract the common off-path contribution on both sides.
                corrections = tuple((hidden >> i & 1) ^ bit for i,bit in enumerate(weights))
                observed.add(corrections)
                v = parity(matrix[row, missing[i]] for i,row in enumerate(tables) if hidden >> i & 1)
                z = parity(matrix[row, missing[i]] for i,row in enumerate(tables) if corrections[i])
                assert v ^ z == target
                cases += 1
            assert len(observed) == 1 << len(tables)
    print("Parity completion and missing-stream bijections passed for", cases, "block assignments.")


def replies():
    for u, v, selected in product((0,1), repeat=3):
        answers = set()
        for other in (0,1):
            h0,h1 = (selected, other) if not u else (other, selected)
            msg = v ^ h0 ^ h1
            assert selected ^ (u & msg) ^ h0 == u*v
            assert msg ^ v ^ selected == other
            answers.add(msg)
        assert answers == {0,1}
    print("All bit replies and opposite-branch completions passed.")


def selection():
    # Evaluate the packed selection over GF(4), with x^2 = x + 1.
    def mul(a, b):
        return (a if b & 1 else 0) ^ ((a << 1) ^ (7 if a & 2 else 0) if b & 2 else 0)

    def evaluate(poly, x):
        r = 0
        for coefficient in reversed(poly):
            r = mul(r, x) ^ coefficient
        return r

    # t = 1, so the returned polynomial has degree at most 2. Three
    # nonzero evaluations determine it. Condition on one helper's shares
    # and the receiver's tape and compare all possible unchosen chunks.
    from collections import Counter
    for bit, selected, selector_slope in product(range(2), range(4), range(4)):
        for receiver in (1, 2, 3):
            laws = []
            for unchosen in range(4):
                law = Counter()
                for c1, c2, d1 in product(range(4), repeat=3):
                    u = (selected if bit == 0 else unchosen, c1, c2)
                    d = (selected ^ unchosen, d1)
                    s = (bit, selector_slope)
                    ret = tuple(evaluate(u, x) ^ mul(evaluate(s, x), evaluate(d, x))
                                for x in (1, 2, 3))
                    assert parity(ret) == selected
                    law[evaluate(u, receiver), evaluate(d, receiver), ret] += 1
                laws.append(law)
            assert all(law == laws[0] for law in laws)
    print("GF(4) selection gives identical receiver views for every unchosen chunk.")


if __name__ == "__main__":
    dimensions()
    tree()
    batch()
    replies()
    selection()
