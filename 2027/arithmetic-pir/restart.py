"""Discharge a preexisting H and use fresh masks on marked continuations.

For two one-digit words, projection to the first word is valid on a
strict majority. Thus one pair can be left intact on the residual.
Use two fresh slots for the factors of each marked term. Ordinary
branches are evaluated directly. The power parameters check the local
identities. This is not a construction of the full query distribution.
"""
from collections import Counter
from random import Random
from check import add, mul, coeff, pw, spread, lift

rng = Random(603551)
stats = Counter()


def run(p, a):
    ring = p**a
    def vec(n):
        return [rng.randrange(ring) for _ in range(n)]
    W = vec(4)
    Q = p
    while Q <= len(W):
        Q *= p
    power = pw(W, Q+1, ring)
    approx = coeff(power, Q)
    approx2 = coeff(power, 2+3*Q)
    delta = (W[0]*W[1]-approx) % ring
    delta2 = (W[2]*W[3]-approx2) % ring
    assert delta % p == delta2 % p == 0
    D = delta//p
    A2 = (approx2 + p*(delta2//p)) % ring

    # Slot zero, with a padding one. Only nonnegative shifts occur.
    g = rng.randrange(2)
    U = [g, 1]
    M = p
    while M <= 4+2*6:
        M *= p
    H = vec(3)
    powers = [[1]]
    for _ in range(M):
        powers.append(mul(powers[-1], U, ring))
    P = [[0]]+[vec(2*i+1) for i in range(1, M)]
    P.append(add(spread(P[1], M), vec(2*M+1), ring, p))
    B = (P[1][0]+p*vec(1)[0]) % ring
    Y = (B+approx*g) % ring
    F = [0]
    for i in range(M):
        row = add(P[i+1], vec(len(P[i+1])), ring, p)
        S = add(row, mul(U, P[i], ring), ring, -1)
        F = add(F, mul(lift(powers[M-i-1],p), S, ring),ring)
    error = add([B], F, ring, -1)[:3]
    assert all(d % p == 0 for d in error)
    low = [d//p for d in error]

    # The second pair has a new dictionary. Use fresh polynomial masks
    # on two digits and re-use each fixed slot across its occurrences.
    w = W[2:]
    e = Q+1
    wp = [[1]]
    for _ in range(e):
        wp.append(mul(wp[-1], w, ring))
    diff = (A2-coeff(wp[e],Q)) % ring
    assert diff % p == 0
    def slot(bit):
        x = [[-bit]]+[vec(2*h+1) for h in range(1,e+1)]
        y = [add(xx,v,ring,bit) for xx,v in zip(x,wp)]
        step = [None]
        for h in range(1,e+1):
            k = add(x[h],mul(w,x[h-1],ring),ring,-1)
            assert k == add(y[h],mul(w,y[h-1],ring),ring,-1)
            step.append(k)
        return x, step
    def restart(x,y):
        total = 0
        xd = [((x>>i)&1) for i in range((ring-1).bit_length())]
        yd = [((y>>j)&1) for j in range((ring-1).bit_length())]
        xs, ys = list(map(slot,xd)), list(map(slot,yd))
        for i,(X,u) in enumerate(xs):
            for j,(Z,z) in enumerate(ys):
                success = 0
                stops = -coeff(X[e],Q)*yd[j]
                for h in range(1,e+1):
                    stops -= coeff(mul(u[h],Z[e-h],ring),Q)
                    for l in range(1,e-h+1):
                        success += coeff(mul(mul(u[h],z[l],ring),wp[e-h-l],ring),Q)
                correction = diff*xd[i]*yd[j] if a>2 else 0
                value = success+stops+correction
                assert p*(value-A2*xd[i]*yd[j]) % ring == 0
                total += value << (i+j)
                stats['fresh two-digit walks'] += 1
        return total
    ordinary = mul(F, H, ring)
    for c in range(3):
        marked = 0
        for h in range(c+1):
            marked -= restart(low[h], H[c-h])
            stats['absorption restarts'] += 1
        marked += restart(g,H[c])*D
        stats['fusion restarts'] += 1
        result = (Y*H[c]-ordinary[c])*A2 + p*marked
        want = g*H[c]*W[0]*W[1]*A2
        assert (result-want) % ring == 0
        stats['recombined coefficients'] += 1
        stats['nonzero marked sums'] += bool((p*marked)%ring)


for prime, exponent in [(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]:
    for _ in range(8):
        run(prime,exponent)
for key in sorted(stats):
    print(key, stats[key])
