from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import csv


def sampling():
    # Coordinates before the affine probability-simplex embedding.
    zero = (0,0)
    e = [(1,0),(0,1)]
    w = [(-2,1),(1,-2)]
    marks = []
    for i in range(2):
        marks.extend([(w[i],zero),(w[i],e[1-i]),(zero,w[i]),(e[i],w[i])])
    marks.append((e[0],e[0]))
    weights = [Q(m,60) for m in (12,4,4,8,8,1,6,2,15)]
    def law(x):
        return [Q(4+t,12) for t in (*x, -sum(x))]
    def potential(x,y):
        xnorm = sum(map(abs,x))
        ynorm = sum(map(abs,y))
        a = 0
        for i in range(2):
            j = 1-i
            a += max(0,x[i])*max(0,ynorm-y[i]-5*y[j])
            a += max(0,-x[i])*max(0,ynorm-y[j])
            a += max(0,y[i])*max(0,xnorm-x[j]-5*x[i])
            a += max(0,-y[i])*max(0,xnorm-x[i])
        return a
    assert all(potential(x,y)==0 for x,y in marks)
    assert sum(m for m, (x,y) in zip(weights,marks) if zero not in (x,y)) == Q(1,2)
    def kernel(masses):
        return [[9*a*law(x)[i]*law(y)[j] for a,(x,y) in zip(masses, marks)]
                for i,j in product(range(3),repeat=2)]
    table = kernel(weights)
    assert all(sum(row)==1 and min(row)>0 for row in table)
    for z in range(9):
        a = [row[z] for row in table]
        assert sum(a)/9 == weights[z]
        assert all(a[0]*a[3*i+j]==a[3*i]*a[j] for i,j in product(range(3),repeat=2))
    assert min(map(min,table)) == Q(1,160)
    with Path(__file__).with_name('nine-label-table.csv').open(newline='') as f:
        rows = csv.reader(f)
        assert next(rows) == ['Alice','Bob','A00','A01','B00','B01','A10','A11','B10','B11','U']
        assert [[Q(x) for x in row] for row in rows] == [
            [i,j,*row] for (i,j), row in zip(product(range(3),repeat=2),table)]
    # A successful entry at depth N is exactly the terminal mass at U
    # plus the first N stages. Check the residual on every input pair.
    for N in range(1,65):
        got = [Q(0)]*8 + [Q(1,4)]
        for n in range(N):
            q = Q(1,2**(n+2))
            for j,a in enumerate([q*(1-2*q),q*q,q*(1-4*q),2*q*q]):
                got[4*(n%2)+j] += a
        s = 1-Q(1,2**(N+1))
        assert sum(got) == s*s
        root = [Q(int(i==N%2), 2**(N+1)-1) for i in range(2)]
        for (i,j), target, good in zip(product(range(3),repeat=2),table,kernel(got)):
            assert sum(good)==9*s*s*law(root)[i]*law(root)[j]
            residual = [x-y for x,y in zip(target,good)]
            assert min(residual)>=0 and sum(residual)<Q(9,2**N)
    print(f'Nine labels pass rank, normalization, zero potential and 64 truncations on all inputs, minimum entry {min(map(min,table))}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    sampling()
