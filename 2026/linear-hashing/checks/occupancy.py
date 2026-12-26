"""A finite certificate for the 244-bit obstruction. Only integer arithmetic
is used in the decisions. The map can be any balanced map with 2^244 outputs.
"""
from math import comb
from fractions import Fraction


def partitions(k):
    """Stirling numbers of the second kind, including zero blocks."""
    c = [1]
    for _ in range(k):
        c = [0] + [c[j-1] + j*c[j] for j in range(1, len(c))] + [c[-1]]
    return c


def convolution(a):
    out = [0] * (2 * len(a) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(a):
            out[i+j] += x*y
    return out


def exact_moments(p, m, s):
    # An ordered list with j distinct labels has (s)_j realizations.
    # Multiply all normalized moments of order k by s^k to get integers.
    falling = [1]
    for j in range(2*p):
        falling.append(falling[-1]*(s-j))

    def evaluate(coeffs):
        k = len(coeffs) - 1
        return sum((c*falling[j]) << (m*(k-j)) for j, c in enumerate(coeffs))

    c = partitions(p)
    a = evaluate(c)
    b = evaluate(partitions(2*p))
    # Distinct bins require disjoint labels, so use the convolution of the
    # partition counts with a single falling factorial for both bins.
    d = evaluate(convolution(c))
    N = 1 << m
    assert d <= a*a
    assert N*a*a <= b+(N-1)*d
    return a, b, d


def check_small():
    from itertools import product
    for m, s in [(1, 4), (2, 3)]:
        N = 1 << m
        pairs = [(xs.count(0)*N, xs.count(1)*N)
                 for xs in product(range(N), repeat=s)]
        for p in range(2, 8):
            a, b, d = exact_moments(p, m, s)
            assert a*len(pairs) == sum(x**p for x, _ in pairs)
            assert b*len(pairs) == sum(x**(2*p) for x, _ in pairs)
            assert d*len(pairs) == sum((x*y)**p for x, y in pairs)
    print("Full enumeration agrees with both one-bin moments and the mixed moment.")


def certify():
    p, n, m = 128, 512, 244
    s, N = 1 << 256, 1 << m
    a, b, d = exact_moments(p, m, s)
    den = s**p
    variance_num = b+(N-1)*d-N*a*a
    assert 5*a > 24*den
    assert b < (1 << 29)*den**2
    assert variance_num <= b
    # Doubling the Chebyshev upper bound pays for conditioning on
    # distinct inputs, because the union bound on repeats is below 1/2.
    assert 2*comb(s, 2) < 1 << n
    assert 2*100*variance_num < N*(a-4*den)**2
    assert 2021**p < 4*2000**p
    assert 99*21 > 2000
    print("For 244 output bits, the exact unconditioned mean of A lies in",
          f"[{(a*1000)//den}/1000, {(a*1000)//den+1}/1000).")
    print("The conditional probability of A below 4 is less than 1/100.")
    print("A fixed support exists with expected norm excess above 1/100.")
    # Independent arithmetic for the two bounds in the manuscript.
    assert Fraction(9, 8)**p >= 8192
    assert (Fraction(512, 503)+Fraction(1,64))**2/128 < Fraction(835, 100000)
    assert Fraction(128,2*8192)/(1-Fraction(128,2048)) == Fraction(1,120)
    print("The numerical upper bounds for 13 bits of loss and length 243 pass.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without python -O so that assertions are enabled.")
    check_small()
    certify()
