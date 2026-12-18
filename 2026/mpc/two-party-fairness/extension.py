from fractions import Fraction as Q
from itertools import product


def fairness():
    # Check the two explicit Boolean families. Column order is star followed
    # by (u_i, u'_i, v_i, v'_i) for i = 0,...,n. Multiply the witnesses
    # by 2^n so almost all computations are integer.
    for n in range(1, 65):
        m = 4*n+5
        b = 2**n
        for family in (0, 1):
            rows = []
            for i in range(n+1):
                u = 1+4*i
                rows.extend([(u,u+2), (u+1,u+3), (u+1,u+2)])
            rows.extend((1+4*i,2+4*i,7+4*i) for i in range(n))
            rows.append((0,3+4*n*family))
            if family:
                rows.append((3,))
            # The complement applied to the v-indicator divided by
            # 2n+1 has every component equal to one.
            assert all(sum(j%4 in (0,3) and j!=0 for j in r)==1 for r in rows)
            z = [1 if not family else b]
            for i in range(n+1):
                z.extend([2**i,2**i,-2**i,-2**i])
            assert sum(z) == z[0]
            defects = [sum(z[j] for j in r) for r in rows]
            if not family:
                assert not any(defects)
                w = [b,b,0]*(n+1) + [0]*n + [b]
                w[0] -= b
                for i in range(n):
                    for pos,sign in [(3*(n+1)+i,1),(3*i+3,-1),(3*i,1),(3*i+2,-1)]:
                        w[pos] += (b >> (i+1))*sign
                sums = [0]*m
                for coeff,r in zip(w,rows):
                    for j in r:
                        sums[j] += coeff
                assert sums == [b-int(j == 4*n+1) for j in range(m)]
                assert Q(-sum(sums),b*m) == -1+Q(1,b*m)
            else:
                assert len(rows)==m and defects==[0]*(m-1)+[-1]
                # Full rank modulo 2 proves nonsingularity over Q.
                pivots = {}
                for r in rows:
                    v = sum(1 << j for j in r)
                    while v and v.bit_length() in pivots:
                        v ^= pivots[v.bit_length()]
                    assert v
                    pivots[v.bit_length()] = v
                assert len(pivots) == m

    # Compute all attainable residual entries directly using a shared
    # matrix M and the decompositions in the paper. Exercise constant rows
    # and columns as well as full alphabets.
    count = 0
    for r,m in product(range(1,4),repeat=2):
        for bits in product((0,1), repeat=r*m):
            M = [bits[i*m:(i+1)*m] for i in range(r)]
            A, B = list(map(set,M)), list(map(set,zip(*M)))
            m1 = sum(1 in col for col in B)
            z = list(range(1,m))
            z.append(1-sum(z))
            d = [sum(t*w for t,w in zip(row,z)) for row in M]
            square = 0
            for x,y in product(range(r),range(m)):
                for a,b in product(A[x],B[y]):
                    joint = int(a == M[x][y] == b)
                    left = b*sum((M[x][j]==a)*(int(j==y)-z[j]) for j in range(m))
                    right = (1-a)*(M[x][y]==b)
                    err = joint-left-right
                    assert err == b*(2*a-1)*d[x]
                    square += err*err
            assert square == m1*sum(len(ax)*v*v for ax,v in zip(A,d))
            assert square <= 2*m*sum(v*v for v in d)
            count += 1
    print(f'Fairness witnesses pass for both families at 64 sizes and corrected residual formula on {count} Boolean tables')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    fairness()
