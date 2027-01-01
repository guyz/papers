"""Exact verification of the seven-stage schedule. Run with assertions on."""
from fractions import Fraction as Q
from math import gcd

if not __debug__:
    raise RuntimeError("Use Python without -O")
# Cumulative times times 1000, weights times 100000, logarithms times 10000.
stages = [
    (2, 5, 229, 157025, 6510),
    (1, 2, 745, 161809, 6943),
    (3, 5, 1110, 181252, 8580),
    (2, 3, 1324, 183935, 8792),
    (3, 4, 1551, 192772, 9469),
    (4, 5, 1673, 196604, 9753),
    (1, 1, 2090, 200000, 10000),
]
a, A, length = map(Q, ("1.00001", "7.524", "2.761"))

def old_bound(time):
    ans, last = Q(1), Q(0)
    for b,h,stop,num,g in stages:
        end = Q(stop,1000)
        ans += max(0, min(end,time)-last)*Q(g,10000)
        last = end
    return ans

last = Q(0)
for b,h,stop,num,g in stages:
    lam = Q(num,100000)
    assert gcd(b,h) == 1 and 1 <= b <= h and lam**10000 <= 2**g
    def w(j):
        if j==h:
            return Q(1)
        return (int(j+b>h)+w(1+(j+b-1)%h))/lam
    weights = [w(i) for i in range(1,h+1)]
    assert min(weights)>Q(2,5) and sorted(weights)==weights
    for j in range(1,h+1):
        total = int(j+b>h)+w(1+(j+b-1)%h)
        assert total <= lam*w(j)
    for e in range(1,2**h):
        for z in range(2**b * e):
            t1,t0 = divmod(z,2**h)
            assert t1<2**h
            assert sum(w(d.bit_length()) for d in (t0,t1) if d) <= lam*w(e.bit_length())
    t = Q(stop,1000)
    x = old_bound(t)+a
    assert last<A*b/(h+b) and x < A*b/(h+b)
    last=A*b/(h+b)
    print(f"({b},{h})  length plus a {float(x):.8f} < shift {float(last):.8f}  weights",*(f"{float(z):.6f}" for z in weights))

def contraction(x,y):
    # Verify a six-decimal enclosure for log2(x).
    b=10**6
    assert (x.denominator**b << y) < x.numerator**b < (x.denominator**b << (y+1))
    return Q(y,b),Q(y+1,b)
r4,r3,r2=[contraction(x,y) for x,y in [(Q(8,5),678071),(Q(3,2),584962),(Q(4,3),415037)]]
t4,t3,t2=map(Q,(".1905",".682","2.09"))
f4,f3=map(Q,(".2539",".88095"))
upper4=1-t4*r4[0]
lower4=1-t4*r4[1]
upper3=upper4-(t3-t4)*r3[0]
lower3=lower4-(t3-t4)*r3[1]
assert old_bound(t4)-f4<Q(".87012")<lower4
assert old_bound(t3)-f3<Q(".58265")<lower3
assert upper3-(t2-t3)*r2[0]<-Q(".00105")
assert old_bound(t2)<length
J=max(3*(a+f4),2*(a+f3),a+length)
up=2*(a+A+J)
down=a+2*length
assert up==Q("24.57186") and down==Q("6.52201")
print("Upper exponent on remaining count minus one",float(upper3-(t2-t3)*r2[0]))
print("Upload and download exponents before o(1)",float(up),float(down))
