"""Check the example of Theorem 1.1 with exact rational and quadratic arithmetic."""
import json
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict

data = json.loads(Path(__file__).with_name("matrix.json").read_text())
M = [[F(z) for z in r] for r in data["M"]]
ZERO, ONE = (F(0), F(0)), (F(1), F(0))


def q(z):
    return (F(z), F(0))


def add(x, y):
    return (x[0]+y[0], x[1]+y[1])


def scale(x, c):
    return (c*x[0], c*x[1])


def mul(x, y):
    a,b = x
    c,d = y
    return (a*c+2*b*d, a*d+b*c)


def total(pairs):
    ans = ZERO
    for z in pairs:
        ans = add(ans,z)
    return ans


def nonnegative(z):
    a,b = z
    if b == 0:
        return a >= 0
    if b > 0:
        return a >= 0 or 2*b*b >= a*a
    return a >= 0 and a*a >= 2*b*b


def plus_identity(A, size, zero, one):
    h,w = len(A),len(A[0])
    return [row+[zero]*size for row in A] + [
        [zero]*w + [one if i==j else zero for j in range(size)]
        for i in range(size)]


def witness(name):
    return [[tuple(map(F,z)) for z in row] for row in data[name]]


def check_factor(A, W, H):
    assert len(A)==len(W) and len(W[0])==len(H) and len(H[0])==len(A[0])
    for mat in [W,H]:
        assert all(len(r)==len(mat[0]) for r in mat)
        for col in zip(*mat):
            assert all(nonnegative(z) for z in col) and total(col)==ONE
    for i,row in enumerate(A):
        for j,z in enumerate(row):
            assert total(mul(w,h[j]) for w,h in zip(W[i],H)) == q(z)


def bits(n):
    return (n-1).bit_length()


W0,H0 = witness("W"),witness("H")
check_factor(M,W0,H0)
print("Verified the 6 by 11 matrix and its 5-term factorization over Q(sqrt(2)).")
A = plus_identity(M,3,F(0),F(1))
n,m = len(A),len(A[0])
d = bits(n) + bits(m)
L = 1 << d
assert (n, m, d, L) == (9, 14, 8, 256)
assert all(sum(col) == 1 for col in zip(*A))
P = [[x/m for x in row] for row in A]
a = [sum(row) for row in P]
b = [sum(col) for col in zip(*P)] + [F(0)]*(L-m)
assert sum(a) == sum(b) == 1

# Each sign has one cell group and one auxiliary group.
# All ordinary input coordinates follow the reference input.
def records():
    for sign in (1, -1):
        for t in range(2):
            flags = tuple((1-2*t)*int(s == sign) for s in (1, -1))
            if t == 0:
                for i in range(n):
                    for j in range(m):
                        if P[i][j]:
                            u = tuple(int(k == i) for k in range(n))
                            v = tuple(sign*int(k == j) for k in range(L))
                            yield (sign, i, j), P[i][j]/4, u+flags, (sign,)+v
            else:
                for ell in range(L):
                    v = tuple(sign*((L+1)*int(k == ell)-1) for k in range(L))
                    yield (sign, ell), (b[ell]+1)/(4*(L+1)), (0,)*n+flags, (sign,)+v


labels = list(records())
weights = {key: p for key,p,_,_ in labels}
assert len(labels) == len(weights) == 628
assert sum(weights.values()) == 1 and min(weights.values()) > 0
x0 = [x/2 for x in a] + [F(0), F(0)]
# For each input i, the sum of pF(i) and all first moments of Y
# under pF(i) certify normalization at every Bob input simultaneously.
assert all(min(y) > -2*(L+1) for _,_,_,y in labels)
for i in range(-1,n+2):
    sums = [F(0)]*(L+1)
    rowsum = F(0)
    for _,p,x,y in labels:
        pf = p if i < 0 else p*(1+(x[i]-x0[i])/4)
        assert pf > 0
        rowsum += pf
        for j, value in enumerate(y):
            if value:
                sums[j] += pf*value
    assert rowsum == 1 and not any(sums)
print(f"Verified positivity and normalization for all {(n+3)*(L+2)} input pairs and {len(weights)} outputs.")


def construction(W, H):
    check_factor(A, W, H)
    recovered = defaultdict(lambda: ZERO)
    for s, row in enumerate(H):
        # Column stochasticity gives pi_s*q_s(j) = H[s,j]/m.
        pi = scale(total(row), F(1,m))
        assert pi != ZERO and nonnegative(pi)
        for sign in (1,-1):
            for j, entry in enumerate(row):
                for i in range(n):
                    z = mul(W[i][s], entry)
                    if z != ZERO:
                        recovered[sign,i,j] = add(recovered[sign,i,j],scale(z,F(1,4*m)))
            for ell in range(L):
                joint = scale(row[ell], F(1,m)) if ell < m else ZERO
                z = scale(add(joint,pi), F(1,4*(L+1)))
                assert z != ZERO and nonnegative(z)
                recovered[sign,ell] = add(recovered[sign,ell], z)
    assert dict(recovered) == {key:q(p) for key,p in weights.items()}
    return bits(len(H)) + 2 + d


real = construction(plus_identity(W0,3,ZERO,ONE), plus_identity(H0,3,ZERO,ONE))
rational = construction([[q(int(i == j)) for j in range(n)] for i in range(n)],
                        [[q(x) for x in row] for row in A])
assert (real, rational) == (13,14)
print("Verified every reference output mass in the 13-bit and 14-bit constructions.")
print("Minimal ranks use Theorem 2 of Chistikov et al. The general cost formula is checked in Lean.")
