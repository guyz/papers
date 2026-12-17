"""Check all 24 wells, both coordinate systems and sample points on the curve."""
from fractions import Fraction as Q

M = ((Q(1,2),0,0,0),(0,Q(1,4),0,0),
     (Q(1,2),-Q(3,4),1,0),(0,Q(3,2),0,1))


def apply(v):
    return tuple(sum(a*b for a,b in zip(row,v,strict=True)) for row in M)


def point(i, v):
    return (tuple(v[j] if k == i else Q(0) for k in range(3) for j in range(4)),
            tuple(Q(k == i) for k in range(3)))


def rows(pair):
    x, y = pair
    return (x+(0,)*3, (0,)*12+y)


def exit_at(current, next_point):
    return tuple(tuple(2*a-b for a,b in zip(u,v,strict=True))
                 for u,v in zip(current,next_point,strict=True))


def project(A):
    return tuple(row[:11]+row[12:14] for row in A)


def restore(A):
    return tuple(row[:11]+(Q(i == 0)-sum(row[:11]),) +
                 row[11:]+(Q(i == 1)-sum(row[11:]),)
                 for i,row in enumerate(A))


def wells():
    points = set()
    for i in range(3):
        k = (i+1)%3
        for l in range(4):
            e = tuple(Q(j == l) for j in range(4))
            x, y = point(i,e)
            u, v = point(k,apply(e))
            p, _ = point(k,e)
            points.add(rows(exit_at((x,y),(u,y))))
            points.add(rows(exit_at((p,y),(p,v))))
    assert len(points) == len({project(A) for A in points}) == 24
    assert all(restore(project(A)) == A for A in points)
    print("24 rational wells, 24 distinct projections, all affine lifts exact")


def intervals():
    count = 0
    for k in range(3,41):
        for ratio in (Q(3,4), Q(1), Q(5,4), Q(11,8)):
            t = ratio/2**k
            b = tuple(x/3 for x in (2*t,Q(15,16),t*t-2*t+Q(15,16),Q(9,8)-t*t))
            assert sum(b) == 1 and min(b)>0
            for n in range(42):
                q = Q(1,2**n)
                A = rows(point(n%3,b))
                assert restore(project(A)) == A and sum(b) == 1
                assert b[2] == ((t-q)**2-q*q/16)/3
                assert (min(b)<0) == (n == k and ratio == 1)
                assert (b[2] == 0) == (n == k and ratio in (Q(3,4), Q(5,4)))
                b = apply(b)
                count += 1
    print(count, "rational orbit checks including both endpoints")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    wells()
    intervals()
