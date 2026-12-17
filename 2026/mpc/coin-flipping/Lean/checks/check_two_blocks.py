"""Exact constants and finite two-path variation identities for the coin-flipping paper."""
from fractions import Fraction as Q
from math import comb
from itertools import product
from math import isqrt


def constants():
    p = Q(8, 5)
    s = Q(1, 6)
    c = Q(31, 25)
    # For u >= 1/2, (p-1)u^(p-2) <= (3/5)2^(2/5) < 1.
    assert (p - 1)**5 * 2**2 < 1
    # Tangent slope divided by p*s^(p-1) equals 13/5 - 5^(3/5).
    assert (p - 1)/s - 1 == Q(13, 5)
    assert Q(13, 5)**5 < 5**3
    # Bound the intercept by separately bounding its two radicals.
    a = 1 + s*(p - 1)
    b = s*(p - 1) + p*(2 - p)
    assert (a, b) == (Q(11, 10), Q(37, 50))
    assert (1 - s)**3 < Q(897, 1000)**5
    assert s**3 < Q(342, 1000)**5
    assert a*Q(897, 1000) + b*Q(342, 1000) < c
    # a0^35 < 2^-16 and m >= (7/4) log_2 r suffice.
    assert Q(3, 5)**8 < Q(4417, 10000)**5
    assert Q(2, 5)**8 < Q(2309, 10000)**5
    assert Q(4417, 10000) + c*Q(2309, 10000) < Q(7284, 10000)
    assert Q(7284, 10000)**35 < Q(1, 2)**16
    assert Q(16, 35)*Q(7, 4) == p/2
    assert (1 - p/2)/Q(7, 2) == Q(2, 35)
    print("Taylor, contraction and prefactor inequalities passed")


def path_info(path, cap):
    # In integer units of 1/den. Thresholds are selected from the one path alone.
    variation = [0]
    for prev, cur in zip(path, path[1:]):
        variation.append(variation[-1] + abs(cur - prev))
    last = max(t for t, a in enumerate(variation) if a <= cap)
    crossings = []
    for u in range(1, cap+1):
        t = next((t for t, a in enumerate(variation) if a >= u), None)
        if t is not None:
            crossings.append((t, 1 if path[t] > path[t-1] else -1))
    return path, last, crossings


def paths():
    den, r = 2, 4
    cap = den*(1 + isqrt(r-1))
    cases = truncated = 0
    sample = [path_info(z, cap) for z in product(range(den+1), repeat=r+1)]
    for (x, lx, tx), (y, ly, ty) in product(sample, repeat=2):
        last = min(lx, ly)
        for b in (0, den):
            # Products are in units of 1/den^2 throughout. The cap multiplier
            # cancels the uniform threshold probability in the integer sums.
            direct_x = sum((b-y[t-1])*(x[t]-x[t-1]) for t in range(1, last+1))
            direct_y = sum((b-x[t])*(y[t]-y[t-1]) for t in range(1, last+1))
            assert direct_x == sum((b-y[t-1])*s for t, s in tx if t <= last)
            assert direct_y == sum((b-x[t])*s for t, s in ty if t <= last)
            assert direct_x + direct_y == (b-x[0])*(b-y[0]) - (b-x[last])*(b-y[last])
            cases += 1
            truncated += int(last < r)
    assert 0 < truncated < cases
    print(f"{cases:,} product and threshold checks passed, including {truncated:,} truncated paths")


def sampling():
    # C_p * rho^(p-1) <= 1/2. Eliminate fractional powers by raising to k.
    for k in range(2, 65):
        rho = Q(1, 4**k)
        assert 2**k*rho == Q(1, 2)**k
        assert 1 - rho + rho/2 == 1 - rho/2
        assert rho * 4 * 4**k == 4
    # Check the one-prefix signed expectation against a full expansion.
    # The identity is polynomial in the prefix probability q, so test several
    # rational values. The prefix and suffix distributions must stay distinct.
    m = 4
    leaves = tuple((3*i*i + i + 1) % 7 - 3 for i in range(2**m))
    cases = 0
    for q, rho in product([Q(1, 5), Q(3, 7), Q(2, 3)], [Q(1, 16), Q(1, 4), Q(1, 2)]):
        def law(v, n, rate):
            return rate**v.bit_count() * (1-rate)**(n-v.bit_count())

        def node(w, depth):
            size = m-depth
            return sum(law(j, size, rho)*leaves[(w << size) + j] for j in range(2**size))

        for depth in range(m):
            direct = sampled = 0
            for w in range(2**depth):
                prob = law(w, depth, q)
                left, right = node(2*w, depth+1), node(2*w+1, depth+1)
                assert node(w, depth) == (1-rho)*left + rho*right
                # Any bounded function of the excluded child may serve as f.
                f = left**3/27
                direct += prob*f*right
                size = m-depth-1
                for j in range(2**size):
                    sampled += prob*law(j, size, rho)*f*leaves[((2*w+1) << size) + j]
            assert direct == sampled
            cases += 1
    # Verify the empirical-mean second moment for independent Bernoulli lists.
    for size in range(1,13):
        for u in range(11):
            prob = Q(u, 10)
            var = sum(comb(size, j) * prob**j * (1-prob)**(size-j) *
                      (Q(j, size)-prob)**2 for j in range(size+1))
            assert var == prob*(1-prob)/size <= Q(1, 4*size)
    print(f"63 contraction parameters, {cases} weighted recursion cases and 132 sample variances passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    constants()
    paths()
    sampling()
