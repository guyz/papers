"""Independent arithmetic and finite identity checks for the two-server communication schedule. Run with Python 3.10+."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, log2
from random import Random


def fib_pair(k):
    if k == 0:
        return 0, 1
    x, y = fib_pair(k // 2)
    a, b = x * (2 * y - x), x * x + y * y
    return (a, b) if k % 2 == 0 else (b, a + b)


def check_powers():
    # The inequalities use integer arithmetic. Printed values are decimal approximations.
    # phi^k = F_k phi + F_{k-1}. Compare against 2^v by squaring.
    def phi_below(k, v):
        f, g = fib_pair(k)
        rhs = 2 * (2**v - g) + f
        return rhs > 0 and 5 * f * f < rhs * rhs
    den = 10**6
    assert phi_below(den, 694242) and not phi_below(den, 694241)
    grow = Q(694242, den)
    rates = {}
    for k, v in ((4, 678071), (3, 584962), (2, 415037)):
        base = (k + 1)**den
        assert (base << v) < (2 * k)**den < (base << (v + 1))
        rates[k] = (Q(v, den), Q(v + 1, den))
    stage = {4: Q('.2017'), 3: Q('.5'), 2: Q('1.3753')}
    cutoff = {4: Q('.2769'), 3: Q('.9165'), 2: Q('2.8328')}
    switch = Q('.799')
    a = 1 + Q(1, 100000)
    for k in (4, 3, 2):
        ends = list(range(4, k - 1, -1))
        time = sum(stage[j] for j in ends)
        end_small = 1 - sum(stage[j] * rates[j][1] for j in ends)
        end_big = 1 - sum(stage[j] * rates[j][0] for j in ends)
        if k != 2:
            heavy = 1 + time * grow - cutoff[k]
            assert 0 < heavy < end_small and time < switch
            print(f'k={k}  heavy exponent <= {float(heavy):.9f}, count exponent <= {float(end_big):.9f}')
        else:
            assert end_big < 0
            print(f'k=2  exponent on final s-1 <= {float(end_big):.9f}')
    f = 1 + switch * grow
    ell = f + sum(stage.values()) - switch
    assert f < Q('1.5548') and ell < cutoff[2]
    e = max(3 * (a + Q('1.5548')), 2 * (a + cutoff[2]))
    j = max((k - 1) * (a + cutoff[k]) for k in cutoff)
    up = 2 * a + 2 * e + 2 * j
    down = a + 2 * cutoff[2]
    assert up < 25 and down < 7
    print(f'weighted caps {float(f):.9f}, {float(ell):.9f}. A, J, upload, download exponents before o(1):')
    print(' '.join(f'{float(x):.9f}' for x in (e, j, up, down)))
    rho = 1 / log2(4 / 3)
    b = 17 / 16
    up_1 = 8*b + 6*(1+rho)
    down_1 = b + 2*(1+rho)
    print('original estimates, then three-chunk with m rounded to n^29:')
    print(up_1, down_1, 5*29+3*b+6*(1+2*rho), 29+2*(1+2*rho)+2*down_1)


def bit(p, i):
    return (p >> i) & 1 if i >= 0 else 0


def mul(p, q):
    out = 0
    while q:
        out ^= p << ((q & -q).bit_length() - 1)
        q &= q - 1
    return out


def square(p):
    out = 0
    while p:
        out ^= 1 << (2 * ((p & -p).bit_length() - 1))
        p &= p - 1
    return out


def check_masks():
    # Test both shifts on a single row with all dyadic constraints.
    # Random R blocks are generated one at a time by overlapping adjacent blocks.
    rng = Random(41729)
    m, a, b = 2, 8, 16
    bound = max(a**3, b**2)
    mask = (1 << m) - 1
    tests = 0
    for u in (0, 1, 2, 3):
        p, power = [0], [1]
        for r in range(1, bound + 1):
            p.append(rng.getrandbits(m*r + 1) if r % 2 else square(p[r//2]))
            power.append(mul(power[-1], u))
        packed = []
        for r in range(bound):
            accum, residual = 0, p[r+1]
            for k in range(r + 1):
                section = (p[r] >> (k*m)) & mask
                raw = residual if k == r else (residual & mask) | (rng.getrandbits(m) << m)
                residual = (residual ^ raw) >> m
                assert raw.bit_length() <= (2*m if k < r else m + 1)
                s = raw ^ mul(u, section)
                accum ^= s << (m*k)
            assert accum == p[r+1] ^ mul(u, p[r])
            packed.append(accum)
        for shift, radix, limit in ((a, a*a, a*a), (b, b, b)):
            for e in (1, shift, limit-1, limit):
                # The first shift uses a single slot on input e<=a.
                # The second shift uses ordinary radix b at all exponents.
                t = 0
                for r in range(e * shift):
                    v = e * shift - 1 - r
                    high, low = divmod(v, radix)
                    assert high < shift and low < radix
                    if shift == a and e <= a:
                        assert high == 0
                    residue = power[high]
                    for _ in range(radix.bit_length() - 1):
                        residue = square(residue)
                    assert mul(residue, power[low]) == power[v]
                    t ^= mul(power[v], packed[r])
                assert t == p[e * shift]
                for _ in range(32):
                    h = rng.getrandbits(shift - 2*m)
                    i = rng.randrange(0, m*e + 1)
                    c = rng.randrange(shift)
                    assert bit(mul(h, t), shift*i + c) == (bit(h, c) & bit(p[e], i))
                    tests += 1
    print(f'passed {tests} two-shift packed-mask tests, including vanished exponents')


def check_tensor():
    tbl = [('00 01','10 00','00'), ('00 02','20','00 10'), ('00 11','10 01','01'),
           ('00 12','20 01','01 10'), ('00','10 20','00 01')]
    actual = set()
    for row in tbl:
        for triple in product(*(s.split() for s in row)):
            actual.symmetric_difference_update({triple})
    exact, extras = set(), set()
    for x, y, z in actual:
        if x[1] == y[0] and y[1] == z[0] and z[1] == x[0]:
            exact.add((x,y,z))
        else:
            assert x[1] != '0' and y[0] == '0' or (x[1] == y[0] and z[0] == '1' and y[1] == '0')
            extras.add((x,y,z))
    assert len(exact) == len(extras) == 6
    for d in range(6, 451):
        m = (5*d + 5)//6
        w = sum(comb(d,v) * 4**v for v in range(m, d+1))
        maps = sum(comb(d+1,v) * 4**v for v in range(m, d+1))
        assert w <= 5 * comb(d,m) * 4**m
        assert maps < 24 * w
    print('checked tensor monomials and gate-count sums for d=6,...,450')


if __name__ == '__main__':
    check_powers()
    check_masks()
    check_tensor()
