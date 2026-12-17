"""Checks over the rationals for the finite private sampling construction."""
from fractions import Fraction as Q
from itertools import combinations, product


def check_graph():
    a = [(0, 3+i) for i in range(4)] + [(3+i, 2) for i in range(4)]
    a += [(1, 7+i) for i in range(4)] + [(7+i, 0) for i in range(4)]
    a += [(2, 0), (11, 1)]
    assert len(set(a)) == 18 and not any(i == j for i, j in a)
    for edges in (a, [(j, i) for i, j in a]):
        near = [{i} | {v for u, v in edges if u == i} for i in range(12)]
        assert all(len(u & v) <= 1 for u, v in combinations(near, 2))
    original = 12*(len(a)-1) + 6 + 5 + 1
    enlarged = original+3
    assert (original, enlarged, (enlarged+1)*69) == (216, 219, 15180)
    q = Q(0)
    for n in range(50):
        assert q == (1-Q(1,4)**n)/3
        b = [q, 2*q, q*q, 2*q*q, 4*q*q]
        assert b[2]+b[4]-2*b[3] == q*q
        assert q < (1+q)/4 < Q(1,3)
        q = (1+q)/4
    print("Graph incidence, alphabet counts and 50 exact slice parameters passed.")


def check_weights(k):
    # A two-way rational split tree, followed by the three isolated pairs.
    old = list(product([-k, 1], [-2*k, 3]))
    a = 4+sum(abs(x) for x,y in old)
    b = 4+sum(abs(y) for x,y in old)
    old += [(a*i,b*i) for i in (1,2,3)]
    m = len(old)
    w = [0]*4+[3,-3,1]
    t = [Q(1 if x<0 else k,k+1)*Q(3 if y<0 else 2*k,2*k+3)
         for x,y in old[:4]]+[0,0,0]
    g, r = Q(1,4*m), Q(1,3)
    M = 3*(4+sum(abs(x) for x,y in old))
    beta = r/(4*M)
    alpha = g*beta/(32*M*M)
    diff = [alpha*(u-v)/(1-alpha) for u,v in zip(w,t)]
    vs = [(-2,0),(-1,0),(-2,1)]
    rhs = (Q(2,3), -g*sum(y for x,y in old)/Q(3,4))
    labels = [((0,0),(1,0),alpha/2)]
    labels += [(v,rhs,(1-alpha)*3*r/4) for v in vs]
    for i,(x,y) in enumerate(old):
        d = diff[i]
        c = (-1-x,2,x)
        assert sum(c)==1 and abs(d)<=g*beta/2
        px = beta + d/g
        m0 = alpha*w[i]/2+(1-alpha)*g*beta/2
        assert 0<px<1 and m0==alpha*t[i]/2+(1-alpha)*g*px/2
        labels.append(((0,x),(0,y),m0))
        for j,v in enumerate(vs):
            py = g+d*c[j]/r
            fij = r-px*c[j]
            target = g*(2*r-beta*c[j])/2
            assert min(py,fij)>0 and (g*fij+r*py)/2==target
            labels.append((v,(0,y),(1-alpha)*target))
    assert min(z for x,y,z in labels)>0
    X = ((1-alpha)*(-2+r),(1-alpha)*r)
    Y = (Q(1,2),0)
    L = 4+sum(abs(x[i]-X[i]) for x,y,z in labels for i in range(2))
    R = 4+sum(abs(y[i]-Y[i]) for x,y,z in labels for i in range(2))
    def lift(v,o,n):
        return [1]+[1+Q(t-u)/n for t,u in zip(v,o)]
    cells = [[[z*lift(x,X,L)[i]*lift(y,Y,R)[j] for x,y,z in labels]
              for j in range(3)] for i in range(3)]
    assert all(min(row)>0 and sum(row)==1 for block in cells for row in block)
    for i,j,h in product(range(3),range(3),range(len(labels))):
        assert cells[i][j][h]*cells[0][0][h] == cells[i][0][h]*cells[0][j][h]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    check_graph()
    for k in list(range(1,17))+[2**120+7]:
        check_weights(k)
    print("Signed interpolation, both branch laws, cancellation and rank-one tables passed on 17 instances.")
