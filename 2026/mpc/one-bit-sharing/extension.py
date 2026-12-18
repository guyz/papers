from fractions import Fraction as Q
from itertools import combinations, product
from math import log2


def exponent_certificate():
    # In the difficult range set P=7(1+z)/9 and R=P-z. We need
    # P^d R^w <= z^a and H_2(a/d)>w/d, with exact integer checks.
    bounds = [(22, 4, 15, Q(2,7), Q(11,25)),
              (53, 11, 39, Q(11,25), Q(1,2)),
              (29, 7, 23, Q(1,2), Q(1))]
    for d, a, w, lo, hi in bounds:
        assert 2**w * a**a * (d-a)**(d-a) < d**d
        # Derivative of log(g) times z(1+z)(7-2z).
        A, B, C = -2*d-2*w+2*a, 7*d-2*w-5*a, -7*a
        assert A < 0 and C < 0
        # No local maximum in [lo,hi], either it is decreasing or the
        # only stationary point there can be a minimum.
        assert B*B < 4*A*C or A*hi*hi+B*hi+C > 0
        def g(z):
            return (7*(1+z)/9)**d * ((7-2*z)/9)**w / z**a
        assert max(g(lo), g(hi)) < 1
        print(f'Price interval [{lo}, {hi}] passes, max endpoint g = {float(max(g(lo),g(hi))):.9f}')
    print(f'One-bit exponent {log2(9/7):.12f}, change from v1 {0.464-log2(9/7):.12f}')


def rank(rows, p):
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            b = v[i]
            if not b:
                continue
            if i not in basis:
                basis[i] = [x * pow(b, -1, p) % p for x in v]
                break
            v = [(x-b*y) % p for x, y in zip(v, basis[i])]
    return len(basis)


def kernel_restrictions():
    # Verify surjectivity of restriction on the summation kernels.
    # The rank increase when adjoining coordinates read by F equals
    # the dimension of the restriction of the full kernel.
    dims = [range(2), range(3), range(2), range(2)]
    domains = list(product(*dims))
    cases = 0
    for q in (1, 2):
        slots = [(I, t) for k in range(q+1) for I in combinations(range(len(dims)), k)
                 for t in product(*(dims[i] for i in I))]
        def row(x):
            return [int(tuple(x[i] for i in I) == t) for I, t in slots]
        matrix = [row(x) for x in domains]
        for p in (2, 3):
            base = rank(matrix, p)
            for masks in product(*(range(1, 2**len(d)) for d in dims)):
                available = [r for x, r in zip(domains, matrix)
                             if all(m >> i & 1 for i, m in zip(x, masks))]
                read = [j for j, col in enumerate(zip(*available)) if any(col)]
                unit = [[int(i == j) for i in range(len(slots))] for j in read]
                actual = rank(matrix + unit, p) - base
                assert actual == len(read) - rank(available, p)
                cases += 1
    print(f'Restriction of random decompositions across F2 and F3 passes {cases} rank tests')


def syndromes():
    # Three two-player pieces, one chosen per piece. Test all nonzero
    # one-row matrices including ones whose complementary columns can fail.
    # Each column of the policy is ANY subset of the eight possible rows.
    # Once every visible header has residual coefficient one on the same
    # unknown key, any collection of such columns is jointly masked.
    positions = list(product((0,1), repeat=3))
    rows = [sum(1 << (2*i+t) for i,t in enumerate(x)) for x in positions]
    def parity(x):
        return x.bit_count() & 1
    for d, t in product(range(64), repeat=2):
        distance = (d ^ t).bit_count()
        assert ((distance % 3 == 0) and (distance % 4 == 0)) == (d == t)
    count = multi = 0
    for hs in product((1,2,3), repeat=3):
        checks = [h << (2*i) for i,h in enumerate(hs)]
        valid = [x for x in rows if all(h & ~x for h in checks)]
        def syndrome(d):
            return sum(parity(h & d) << i for i,h in enumerate(checks))
        def decode(j,x):
            return sum((h & ~x) for i,h in enumerate(checks) if j >> i & 1)
        for x in valid:
            assert all(not (decode(j,x) & x) for j in range(8))
        for f in range(64):
            visible = [x for x in valid if not x & ~f]
            if not visible:
                continue
            missing = 63 ^ f
            j = syndrome(missing)
            assert all(decode(j,x) == missing for x in visible)
            for column in range(256):
                designated = [x for i,x in enumerate(rows) if x in valid and (column >> i & 1)]
                def coeff(d):
                    return int(all(x & d for x in designated))
                if all(x not in designated for x in visible):
                    assert all(coeff(decode(j,x)) == 1 for x in visible)
                    multi += int(len(visible)>1)
                for x in set(visible).intersection(designated):
                    assert all(coeff(decode(jj,x)) == 0 for jj in range(8))
                count += 1
    print(f'Syndrome and diagonal checks pass {count} cases, including {multi} with multiple forbidden visible rows')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    exponent_certificate()
    kernel_restrictions()
    syndromes()
