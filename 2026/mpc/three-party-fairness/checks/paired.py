"""Exact checks of the private-output construction on four parties.

All four inputs and outputs are bits.  Draw one random Y with probability
(1+2*x0)/(4*(1+x1)) of one.  Output (Y, Y xor x1, x2, x3).  This has
private dependent outputs and zero-probability output coordinates.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from check import coordinates, directions, in_dir, residual

n, P = 4, 15               # subsets are bit masks
eta = Q(1, 1024)
allx = tuple(range(16))
stats = Counter()


@lru_cache(None)
def parts(A):
    return tuple(x for x in allx if x & A == x)


def complement(A):
    return A ^ P


def check_families():
    # Enumerate the entire downward closed families, except those
    # containing the full set or missing the empty set.
    for subset in range(1, 1 << P, 2):
        family = [a for a in allx if subset & (1 << a)]
        if not all(set(parts(a)) <= set(family) for a in family):
            continue
        if any(a & b and a | b == P for a in family for b in family):
            continue
        stats["admissible families"] += 1
        for T in family:
            visible = [f for f in family if f and f | T == P]
            assert visible == ([P ^ T] if P ^ T in family else [])
            if visible:
                assert all(t == T or T & t != T for t in family)
            if T:
                possible = [a ^ T for a in family if a & T == T]
                assert not any(a | b == P ^ T for a in possible for b in possible)
                stats["nonempty identified sets"] += 1


def law(x):
    h = Q(1 + 2*(x & 1), 4*(1 + ((x >> 1) & 1)))
    return ((x & 14, 1-h), ((x & 14) ^ 3, h))


@lru_cache(None)
def marginal(x, H, a):
    return sum((w for u, w in law(x) if (u & H) == a), Q(0))


@lru_cache(None)
def mu(x, F, a):
    H = P ^ F
    return sum(marginal((x & H) | t, H, a) for t in parts(F))/len(parts(F))


@lru_cache(None)
def delta(x, F, T, a, b):
    j = sum((w for u, w in law(x)
             if (u & (P ^ F)) == a and (u & T) == b), Q(0))
    return j - mu(x, F, a)*marginal(x, T, b)


@lru_cache(None)
def coords(H):
    return tuple(product(parts(H), repeat=2))


@lru_cache(None)
def generators(H):
    return tuple(tuple(marginal(y | t, H, a) for y, a in coords(H))
                 for t in parts(P ^ H))


@lru_cache(None)
def basis(H):
    return directions(generators(H))


@lru_cache(None)
def projected(T, xb, b):
    H = P ^ T
    v = tuple(delta(y | xb, T, T, a, b) for y, a in coords(H))
    return dict(zip(coords(H), residual(v, basis(H))))


@lru_cache(None)
def C(x, F, T, a, b):
    H = P ^ F
    if F == T:
        return projected(T, x & T, b)[x & H, a]
    return (delta(x, F, T, a, b) -
            (marginal(x, H, a) - mu(x, F, a))*mu(x, P ^ T, b))


@lru_cache(None)
def feasible(H, target):
    vs = tuple(set(generators(H)))
    for d in range(1, len(vs)+1):
        for subset in combinations(vs, d):
            weights = coordinates([v + (Q(1),) for v in subset], target + (Q(1),))
            if weights is not None and all(w >= 0 for w in weights):
                return True
    return False


def check_corrections():
    for T in range(1, P):
        H = P ^ T
        for y, a in coords(H):
            r = tuple(C(y | t, T, T, a, b) for t, b in coords(T))
            assert in_dir(r, basis(T))
            if any(r):
                stats["nonzero projected rows"] += 1
        for t, b in coords(T):
            v = tuple(delta(y | t, T, T, a, b) - C(y | t, T, T, a, b)
                      for y, a in coords(H))
            assert in_dir(v, basis(H))
        for F in parts(T)[1:]:
            for x in allx:
                for a in parts(P ^ F):
                    assert not sum(C(x, F, T, a, b) for b in parts(T))
                for b in parts(T):
                    assert not sum(C(x, F, T, a, b) for a in parts(P ^ F))
        # The next check compares all first refusals and all possible
        # incoming edges. Their source and target are both observable.
        for t, b in coords(T):
            rb = mu(t, H, b)
            if not rb:
                continue
            for c in (None, *parts(T)):
                if c is not None and not mu(t, H, c):
                    continue
                adjusted = []
                for y, a in coords(H):
                    x = y | t
                    incoming = (Q(0) if c is None else
                                eta/(1-eta)*rb/mu(t, H, c)*C(x, H, H, c, a))
                    discrepancy = eta*(C(x, T, T, a, b) -
                                       delta(x, T, T, a, b)) + incoming
                    adjusted.append(mu(x, T, a) + discrepancy/((1-eta)*rb))
                    if incoming:
                        stats["nonzero incoming entries"] += 1
                assert feasible(H, tuple(adjusted))
                stats["equal-set mixtures"] += 1
        for F in parts(T)[1:-1]:
            for x in allx:
                for a, b in product(parts(P ^ F), parts(T)):
                    rb = mu(x, H, b)
                    if not rb:
                        continue
                    v = mu(x, F, a) + eta*(C(x, F, T, a, b) -
                         delta(x, F, T, a, b))/((1-eta)*rb)
                    weights = [((1-Q(int(t == (x & F)))*eta*len(parts(F))) /
                                (1-eta)/len(parts(F))) for t in parts(F)]
                    assert min(weights) >= 0 and sum(weights) == 1
                    expected = sum(w*marginal((x & (P ^ F)) | t, P ^ F, a)
                                   for w, t in zip(weights, parts(F)))
                    assert expected == v
                    stats["proper-subset entries"] += 1


def check_density():
    # Bound the sum of worst per-term density ratios without even
    # restricting the paired cuts to form a single family.
    upper = Q(0)
    for x in allx:
        total = Q(0)
        for T in range(1, P):
            for F in parts(T)[1:]:
                worst = Q(0)
                for a, b in product(parts(P ^ F), parts(T)):
                    p = mu(x, F, a)*mu(x, P ^ T, b)
                    if p:
                        worst = max(worst, abs(C(x, F, T, a, b))/p)
                    else:
                        assert not C(x, F, T, a, b)
                total += worst*2*eta/(1-eta)**2
        upper = max(upper, total)
    assert upper < 1
    print("Upper bound on absolute perturbation density", upper)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check_families()
    check_corrections()
    check_density()
    for key in sorted(stats):
        print(key, stats[key])
