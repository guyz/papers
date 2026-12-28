"""Check real transition masses and independently recover ideal mixtures.

The main table is f(x,y,z) = [x = y*z] on 3 by 2 by 2 inputs. This
uses nonzero signed slice corrections, nonzero backup covariance and a
forced predecessor. Check every corruption/recovery order and all
histories whose observed labels are immediate and first two observed
predecessors are ones. Omit any fresh independent next-block factor.
Use --randomized to add the fourth row p(3,y,z)=(1+y*z)/3.
No numerical LP solver is used.
"""
from sys import argv
from itertools import permutations, product, combinations
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from check import directions, face, project, mean, in_dir, sub, coordinates, examine


sigma = F(1, 64)
alpha = F(1, 2**100)
domains = (range(3), range(2), range(2))
data = {w: F(w[0] == w[1]*w[2]) for w in product(*domains)}
if '--randomized' in argv:
    domains = (range(4), range(2), range(2))
    for v, w in product((0, 1), (0, 1)):
        data[3, v, w] = F(1+v*w, 3)
bits = (0, 1)
stats = Counter()


def prob(p, b):
    return p if b else 1-p


def fixed_or_mean(p):
    return F(1, 2) if p in bits else p


def interpretation(p, b):
    return p if p in bits else F(b)


def col(i, w):
    return tuple(data[tuple(x if a == i else w[a] for a in range(3))]
                 for x in domains[i])


vertices = {i: tuple(sorted(set(col(i, w) for w in data))) for i in range(3)}
d = {i: mean([col(i, w) for w in data]) for i in range(3)}
dirs = {i: directions(vertices[i]) for i in range(3)}
active = {i: not in_dir(sub(tuple(interpretation(p, 1) for p in d[i]),
                                d[i]), dirs[i]) for i in range(3)}
assert active == {0: True, 1: False, 2: False}


@lru_cache(None)
def feasible(i, target):
    """Look for an explicit probability mixture of complement inputs."""
    vs = vertices[i]
    for n in range(1, len(target)+2):
        for basis in combinations(vs, n):
            weights = coordinates([v+(F(1),) for v in basis], target+(F(1),))
            if weights is not None and min(weights) >= 0:
                return True
    return False


def make_cols(i, j, k, z):
    return tuple(tuple(data[tuple(dict(zip((i, j, k), (x, y, z)))[t]
                                 for t in range(3))]
                       for x in domains[i]) for y in domains[j])


def make_delta(i, cols):
    m = mean(cols)
    return project(cols, m, face(vertices[i], m))


def observations(row):
    # p is the P_i(A) bit. a,b are J_i(A), P_i(B).
    # v,w are B_j, B_k. l is J_i(B) in the next block.
    for p, a, b in product(bits, repeat=3):
        for v, w in (product(bits, repeat=2) if row >= 1 else [(None, None)]):
            for l in (bits if row >= 2 else [None]):
                yield p, a, b, v, w, l


def law(i, j, k, y, z, row, obs):
    p, a, b, v, w, l = obs
    cols = make_cols(i, j, k, z)
    u = cols[y]
    h = mean(cols)
    g = mean(tuple(zip(*cols)))[y]
    dq = make_delta(i, cols)[y]
    rev = tuple(vv[y] for vv in make_delta(j, tuple(zip(*cols))))
    cov = project(tuple(mean(make_cols(i, j, k, zz)) for zz in domains[k]),
                  d[i], dirs[i])[z]
    ej = fixed_or_mean(d[j][y])
    ek = fixed_or_mean(d[k][z])

    def mean_b(s, val):
        return F(0) if any(active[t] for t in range(3) if t != s) else val

    # Probabilities of the exposed immediate histories under O, Q and
    # the absolute scalar factors of the two possible signed measures.
    ordinary = ej*ek*sigma**3*prob(g, p)*prob(g, a)*prob(g, b)
    negative = alpha*prob(g, p)*prob(0 if active[i] else g, a)
    negative *= (int(b == 0) if active[i] else sigma*prob(g, b))
    direct = alpha*prob(g, p)*(int(a == b == 1)-int(a == b == 0))
    reverse = alpha*(2*p-1)*prob(g, a)*prob(g, b)
    if row >= 1:
        ordinary *= prob(ej, v)*prob(ek, w)
        negative *= prob(mean_b(j, ej), v)*prob(mean_b(k, ek), w)
        reverse *= int(v == w == 0)
    if row >= 2:
        ordinary *= sigma*prob(g, l)
        negative *= sigma*prob(g, l)
        reverse *= prob(g, l)
    if not ordinary:
        assert not negative
        return
    assert ordinary > negative
    trans = []
    uncommitted = []
    refusal = [[], []]
    for x, ux in enumerate(u):
        if row == 0:
            commit = alpha*prob(g, p)*int(a == b)*prob(ux, a)
        elif row == 1:
            commit = alpha*prob(g, p)*int(a == b == v == w)*prob(ux, a)
        else:
            # A previous true transition gives identical honest outputs
            # at the later positions, canceling from both sides.
            commit = F(0)
        terminal = [F(0), F(0)]
        pending = [F(0), F(0)]
        actual = [F(0), F(0)]
        base = d[i][x]

        def component(weight, hazard, final, pred, covariance=F(0)):
            """Generate the observed bit, joint predecessor mass and
            terminal joint law using the stipulated random experiment."""
            if not weight:
                return
            for bit in bits:
                fin = hazard*prob(final, bit)
                dummy = (1-hazard)*prob(ek, bit)
                terminal[bit] += weight*fin
                pending[bit] += weight*dummy
                actual[bit] += weight*(fin+dummy)*pred
                # An edge requires odd parity and L>2. Explicitly
                # average the 2x2 Bernoulli law over that event.
                if covariance:
                    event = (1-hazard)**2/2
                    edge = 2*hazard*covariance/(1-hazard)**2
                    assert min(prob(ek, r)*prob(pred, s) +
                               (edge if r == s else -edge)
                               for r, s in product(bits, repeat=2)) >= 0
                    actual[bit] += weight*event*(2*bit-1)*edge

        component(ordinary, sigma, h[x], base, cov[x])
        if row == 0:
            component(commit-negative, 1, h[x], interpretation(base, 1))
        elif row == 1:
            component(commit, 1, a, interpretation(base, 1))
            component(-negative, 1, 0 if active[j] else h[x], interpretation(base, 1))
        elif row == 2 and active[j]:
            component(-negative, 1, 0, interpretation(base, 0))
        else:
            forced = active[j] or active[k]
            component(-negative, sigma, h[x], F(0) if forced else base,
                      F(0) if forced else cov[x])
        change = (direct*dq[x] if row == 0 else
                  reverse*rev[x] if row in (1, 2) else F(0))
        component(change, 1, 1, interpretation(base, int(row < 2)))
        component(-change, 1, 0, interpretation(base, int(row < 2)))
        if change:
            stats["nonzero signed coordinate"] += 1
        if commit:
            stats["positive committed coordinate"] += 1
        mass = sum(terminal)-commit
        assert mass > 0
        trans.append((mass, *pending))
        uncommitted.append((terminal[1]-commit*a)/mass)
        for bit in bits:
            assert 0 <= actual[bit] <= terminal[bit]+pending[bit]
            refusal[bit].append((actual[bit]-bit*terminal[bit])/pending[bit])
    assert len(set(trans)) == 1
    assert feasible(i, tuple(uncommitted))
    for vec in refusal:
        assert feasible(i, tuple(vec))
    stats["joint history "+str(row+1)] += 1
    stats["feasible distributions"] += 3


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    assert examine(tuple(map(len, domains)), data.values()) == "passes"
    for order in permutations(range(3)):
        i, j, k = order
        for y, z in product(domains[j], domains[k]):
            for row in range(4):
                for obs in observations(row):
                    law(i, j, k, y, z, row, obs)
    for key, val in sorted(stats.items()):
        print(key, val)
