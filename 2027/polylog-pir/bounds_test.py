"""Check the discrete schedules, exponents and direction of the tradeoffs."""
from math import log2, ceil, floor, comb

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')


def ceil_div(x, y):
    return (x+y-1)//y


def integer_cap(a, b, x, strict=False):
    left, right, j = 1,x,0
    while left < right or (strict and left == right):
        left *= a
        right *= b
        j += 1
    return j


def guard(n, b):
    B = (n-1).bit_length()
    t = ceil_div(n,b)
    k0 = integer_cap(160,159,B)
    k1 = integer_cap(4,3,n)
    L = (21*t+1) << (k0+k1+7)
    r = (L-1).bit_length()
    h0 = (n+1).bit_length()**3
    length = t >= B * max(160,8*r)
    tree = length and (32+4*r)*r*(h0+1)**r <= 8*h0**(r+1)
    return (tree, t, B, k0, k1, r)


def schedule():
    ncases = 0
    for k in range(2,257):
        for s in range(k,10000):
            q = s//k
            z = s-(k-1)*ceil_div(q,2)
            assert 2*k*(z-k+1) <= (k+1)*(s-k+1)
            assert 8*z <= 7*s
            ncases += 1
    print("Verified grouped shrinkage",ncases)
    for logn in (4,8,12,16,30,40,62,95,120,200,400,1000):
        n = 2**logn
        for k in [2,3,4,7,21,64]:
            late = integer_cap(2*k,k+1,n,True)+k
            t = ceil_div(n,max(1,logn//16))
            s = t
            early = integer_cap(160,159,logn)
            for _ in range(early):
                if s*logn <= t or s < 160:
                    break
                s -= s//80
            assert s*logn <= t or s<160
            steps = 0
            while s>1:
                group = k if s>=k else 2
                s -= (group-1)*ceil_div(s//group,2)
                steps += 1
            assert steps <= late
    for k,den,upbound,downbound in [(2,16,29,8),(4,64,37,6)]:
        a = 1+1/den
        ell = 1+1/log2(2*k/(k+1))
        upload = (2*k+4)*a+(2*k+2)*ell
        download = a+2*ell
        assert upload<upbound and download<downbound
        print(f"k={k}, packed upload exponent {upload:.8f}, download exponent {download:.8f}")
        if k==2:
            assert 9*a+8*ell < 37
            print(f"Unpacked unit steps have upload exponent bound {9*a+8*ell:.8f}")
    for B in range(6,1000):
        p=B//3
        b=p*B
        n=1<<B
        assert (5**p)**3 <= n**3
        if B>=300:
            t=ceil_div(n,b)
            assert 5**p*b*B < t
        q=floor(log2(B)/3)
        if q>=2:
            assert (5**q*q*B) <= B**2
    for r in range(1,101):
        assert comb(2*r+1,r) <= 2*4**r


def practicality():
    for n in range(4,1025):
        for b in {max(1,n.bit_length()-1),max(1,(n.bit_length()-1)//16),
                  max(1,(n.bit_length()-1)//64)}:
            assert not guard(n,b)[0]
    for b in (1,2,5):
        ok,t,B,k0,k1,r = guard(40,b)
        print(f"n=40, b={b}, t={t}, B={B}, k0={k0}, k1={k1}, ceil(log2 L)={r}, passes guard={ok}")
    side=1<<20
    upload=download=2*side
    print("Matrix PIR at 2^40 database bits, bytes up and down",upload//8,download//8)
    print("Full database fallback in bytes",side**2//8)


if __name__ == '__main__':
    schedule()
    practicality()
    print('All parameter checks passed.')
