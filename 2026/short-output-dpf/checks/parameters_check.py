"""Integer checks of the rounded communication bounds in Sections 5 and 6."""
from math import isqrt


def ceildiv(a, b):
    return (a + b - 1) // b


def ceillog(a):
    return (a - 1).bit_length()


def blocks(w, r):
    scale = r*r
    L = ceillog(ceildiv(2*scale + w, scale))
    s = r // 8
    h = ceildiv(1024*w*L, scale)
    g = ceildiv(w, h*s)
    d = g*h
    ell = ceillog(h + 1)
    p = 2*s + ceillog(d)
    k = d*(s + ell) + p
    assert ell <= 12*L and d*r <= 27*w and s*d >= w
    assert 2*p <= r and 2*g*ell <= r
    assert (k - w)*r <= 512*w*L


def offset(w, r):
    s = ceildiv(10*w, r)
    d = ceildiv(w, s) + 1
    p = 2*s + ceillog(d)
    k = d*s + p
    assert (d - 1)*s >= w
    assert 5*d + p <= r
    assert (k - w)*r <= 45*w


def dense(J, b):
    # Exact powers allow all comparisons without floating-point tails.
    bits = J*b
    k = 1 << bits
    d, e = divmod(k, b)
    q = 1 << b
    T = 1 << (bits - b)
    B = 2*T
    assert d > q and B < d
    # d and 2T^2/(dq^4) each exceed k^(1-6/J) on this grid.
    scale = 1 << (bits - 6*b)
    assert d > scale and 2*T*T > d*q**4*scale
    # Replacing Bertrand's prime by 2d only increases the bound.
    color = e + 6*d + ceillog(d*q*q + 1) + B*ceillog(2*d)
    assert color*bits <= 7*J*k


if __name__ == "__main__":
    counts = [0, 0, 0]
    for b in list(range(21, 160)) + [192, 256, 320, 512, 768, 1024]:
        for w in [2**b - 1, 2**b, 2**b + 1, 3*2**(b-1) + 3]:
            for j, (start, end, check) in enumerate([
                    (64*ceillog(w), isqrt(w), blocks),
                    (16*(isqrt(w-1)+1), w//ceillog(w), offset)]):
                if start > end:
                    continue
                for r in {start + (end-start)*i//12 for i in range(13)}:
                    check(w, r)
                    counts[j] += 1
    for J in [7, 13, 20, 32, 100]:
        for b in [24, 28, 32, 48, 64]:
            dense(J, b)
            counts[2] += 1
    print("Rounded block choices", counts[0])
    print("Rounded offset choices", counts[1])
    print("Dense choices with integral powers", counts[2])
    print("All integer parameter checks passed.")
