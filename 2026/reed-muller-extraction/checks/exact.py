"""Exact finite checks for the projections and slice expansion. Python 3.10+."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def columns(m, r):
    rows = [s for s in range(1 << m) if s.bit_count() <= r]
    return [sum(1 << i for i, s in enumerate(rows) if s & x == s)
            for x in range(1 << m)], 1 << len(rows)


def bias_step(w, h, a, b):
    return [(b-a)*x + a*w[i ^ h] for i, x in enumerate(w)]


def weights(cols, size, p):
    w = [1] + [0]*(size-1)
    for h in cols:
        w = bias_step(w, h, p.numerator, p.denominator)
    assert sum(w) == p.denominator ** len(cols)
    return w


def transform(values):
    w = list(values)
    d = 1
    while d < len(w):
        for i in range(0, len(w), 2*d):
            for j in range(i, i+d):
                w[j], w[j+d] = w[j]+w[j+d], w[j]-w[j+d]
        d *= 2
    return w


def projection(cols, size, p):
    w = weights(cols, size, p)
    f = [Q(x-w[i ^ 1], x+w[i ^ 1]) if x else Q(0) for i, x in enumerate(w)]
    assert all(f[i ^ 1] == -x for i, x in enumerate(f))
    a = sum(x*y for x, y in zip(f, w)) / sum(w)
    assert a == sum(x*x*y for x, y in zip(f, w)) / sum(w)
    return f, a


def xor_split(d, r, u, v):
    h, size = columns(d, r)
    f, av = projection(h[1:], size, v)
    _, au = projection(h[1:], size, u)
    b = weights(h[1:], size, u)
    t = (v-u)/(1-2*u)
    rho2 = (1-2*u)**2 * t*(1-t)/(v*(1-v))
    assert rho2 == (v-u)*(1-u-v)/(v*(1-v))
    z = weights(h[1:], size, t)
    # Condition on the added flips and compute the second moment directly.
    second = Q(0)
    for j in range(size):
        mean = sum(x*f[i ^ j] for i, x in enumerate(b))/sum(b)
        ms = sum(x*f[i ^ j]**2 for i, x in enumerate(b))/sum(b)
        assert mean**2 <= au*ms
        second += z[j]*mean**2/sum(z)
    # Compute the biased Fourier coefficients by enumerating all assignments.
    inputs = [0]
    for col in h[1:]:
        inputs += [x ^ col for x in inputs]
    c = [f[y] for y in inputs]
    step = 1
    while step < len(c):
        for i in range(0, len(c), 2*step):
            for j in range(i, i+step):
                x, y = c[j], c[j+step]
                c[j], c[j+step] = (1-v)*x+v*y, y-x
        step *= 2
    e = [x*x*(v*(1-v))**i.bit_count() for i, x in enumerate(c)]
    assert sum(e) == av and c[0] == av
    assert sum(x*rho2**i.bit_count() for i, x in enumerate(e)) == second
    assert second <= au*av
    hn, large = columns(d+1, r)
    _, an = projection(hn[1:], large, v)
    assert an <= (av + av**2)/2
    for D in range(len(h)):
        low = sum(x for i, x in enumerate(e) if i.bit_count() <= D)
        assert low*rho2**D <= au*av
        assert an <= av*(au/rho2**D + Q(1, D+2))
    # Test the reproducing identity for every hyperplane, including points
    # outside its span in the ambient syndrome group.
    for normal in range(1, len(hn)):
        inside = [k for i, k in enumerate(hn[1:], 1) if (i & normal).bit_count()%2 == 0]
        outside = [k for i, k in enumerate(hn[1:], 1) if (i & normal).bit_count()%2]
        local, val = projection(inside, large, v)
        assert val == av
        res = [x*(1-y) for x, y in zip(weights(inside, large, v), local)]
        for k in outside:
            res = bias_step(res, k, v.numerator, v.denominator)
        assert res[::2] == res[1::2]
    return len(hn)-1


def gram_check(k):
    # Choose g proportional to integer amplitudes. This makes both moments
    # of the projected square root rational for these synthetic laws.
    size = 1 << k
    w = [1+(j*j+13*j+5) % 19 for j in range(size)]
    den = sum(x*x for x in w)
    spectrum = transform(w)
    gram = transform([x*x for x in w])
    dist = Q(sum(abs(size*x*x-den) for x in w), size*den)
    for cut in range(k+1):
        low = [i for i in range(size) if i.bit_count() <= cut]
        u = transform([x if i in low else 0 for i, x in enumerate(spectrum)])
        tau = 1-Q(sum(spectrum[i]**2 for i in low), size*den)
        assert tau == Q(sum((size*x-y)**2 for x, y in zip(w, u)), size*size*den)
        off = max(sum(abs(gram[i ^ j]) for j in low if j != i) for i in low)
        xi = Q(off, den)
        second = Q(sum((x*y)**2 for x, y in zip(w, u)), size*den**2)
        assert second <= (1+xi)*(1-tau)
        var = Q(sum((x*y-den)**2 for x, y in zip(w, u)), size*den**2)
        assert var <= tau+xi
        # Compare dist to sqrt(tau)+sqrt(tau+xi) without floating point.
        assert max(Q(0), dist**2-2*tau-xi)**2 <= 4*tau*(tau+xi)


def grid(r, p, t, a):
    h, size = columns(4, r)
    B = 1 << t
    w = weights(h, size, p)
    den = sum(w)
    ft = transform(w)
    survive = set(range(size))
    supports = [[i for i, col in enumerate(h) if (c & col).bit_count()%2]
                for c in range(size)]
    assert all(Q(ft[c], den) == (1-2*p)**len(s) for c, s in enumerate(supports))
    for shift in [0, t]:
        parts = [[k for i, k in enumerate(h) if (i >> shift) % B == j] for j in range(B)]
        eps = Q(0)
        for part in parts:
            x, y = weights(part, size, p), weights(part, size, Q(1, 2))
            dx, dy = sum(x), sum(y)
            eps = max(eps, sum(abs(Q(v, dx)-Q(u, dy)) for v, u in
                               zip(x, y) if v or u))
        keep = {i for i, s in enumerate(supports) if len({(x >> shift) % B for x in s}) <= a}
        survive &= keep
        # Compute all retained signed terms in physical space, with no use
        # of Walsh multipliers. The factors all have a common denominator.
        total = [0]*size
        b = p.denominator
        for count in range(a+1):
            for chosen in combinations(range(B), count):
                acc = [1] + [0]*(size-1)
                for j, part in enumerate(parts):
                    biased = flat = acc
                    for k in part:
                        flat = bias_step(flat, k, b//2, b)
                        if j in chosen:
                            biased = bias_step(biased, k, p.numerator, b)
                    acc = [x-y for x, y in zip(biased, flat)] if j in chosen else flat
                total = [x+y for x, y in zip(total, acc)]
        assert transform(total) == [x if c in keep else 0 for c, x in enumerate(ft)]
        assert Q(sum(abs(x-y) for x, y in zip(total, w)), den) <= sum(
            comb(B, j)*eps**j for j in range(a+1, B+1))
    assert max(len(supports[i]) for i in survive) <= 16*Q(a, B)**2
    return len(survive) > 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    cases = [(Q(1, 12), Q(1, 8)), (Q(1, 7), Q(1, 4)), (Q(1, 4), Q(7, 16))]
    n = sum(xor_split(d, r, u, v) for d in (2, 3) for r in range(d) for u, v in cases)
    print(f"Projection identities on {n} hyperplanes and 15 exact bias splits passed.")
    for k in range(1, 8):
        gram_check(k)
    print("35 rational Gram and variation tests passed on synthetic laws.")
    cnt = sum(grid(r, p, t, a) for r in range(3) for p in [Q(1, 4), Q(3, 8), Q(7, 16)]
              for t, a in [(1, 1), (2, 1), (2, 2)])
    assert cnt > 0
    print(f"27 exact slice tests passed. Nonconstant frequencies survived in {cnt}.")
