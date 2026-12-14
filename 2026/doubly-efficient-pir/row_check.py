"""Small tests of flag histories, row weights, and the masked-product identity."""
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

rand = Random(261201006)


def bitset(x):
    while x:
        yield x & -x
        x &= x - 1


def parity(x):
    return x.bit_count() & 1


def remove(x, i):
    # i is a one-hot mask.
    return (x & (i-1)) | ((x >> 1) & -i)


def insert(x, i):
    return (x & (i-1)) | ((x & -i) << 1)


def subsets_through(x, max_size):
    digits = tuple(bitset(x))
    for q in range(min(len(digits), max_size)+1):
        for support in combinations(digits, q):
            yield sum(support)


@lru_cache(None)
def layers(U):
    T = U-1
    d, a = (T+3)//4, T//8
    u = d+a
    r = u+d-1
    assert r+a <= U-d
    A = {v for v in range(u, r+1)
         if sum(comb(v, t) for t in range(d-(r-v))) % 2}
    B = {s for s in range(d, r+1)
         if sum(comb(r-s, v-s) for v in A if v >= s) % 2}
    return d, a, r, A, B


def check_layers():
    # By symmetry a test on every monomial support size tests every monomial.
    n = 0
    for U in range(2, 513):
        d, a, r, A, B = layers(U)
        for s in range(r+1):
            assert ((sum(comb(r-s, v-s) for v in A if v >= s)
                     + int(s in B)) & 1) == int(s == 0)
            n += 1
    print("Layer identity: %d support-size cases, U = 2..512" % n)


def move(w, U, D, q):
    # Standard coordinate flag. Everything is fixed from the global data.
    P = 128**q * D
    p = 0
    while (U-1)*4**p < 8*P*3**p:
        p += 1
    v = 1 << p
    assert w & (v-1)
    mu = v ^ ((w & -w) if w & v else 0)
    assert parity(mu & w) == 0 and parity(mu & v) == 1
    return v, mu


def flag_paths(D, h):
    """Direct expansion, including duplicate evaluations as separate paths."""
    m = 24*h+3*(D-1).bit_length()

    def evaluate(x, sigma, q):
        yield (), 0, sigma
        if q < h-1 and x:
            yield from split(x, 0, sigma, q)

    def split(x, y, sigma, q):
        w = x ^ y
        if not w:
            return
        I = [i for i,s in enumerate(sigma) if s is not None and parity(s & w)]
        U = len(I)
        if U < 2:
            f = I[0] if I else -1
            k = w & -w
            sx = remove(x ^ (w if x & k else 0), k)
            ss = tuple(None if i == f or s is None else remove(s,k)
                       for i,s in enumerate(sigma))
            for trail, z, tau in evaluate(sx, ss, q+1):
                for form, s in zip(tau, ss):
                    assert (form is None) == (s is None)
                pull = []
                for i,s in enumerate(tau):
                    if s is None:
                        pull.append(sigma[i])
                    else:
                        s = insert(s,k)
                        pull.append(s ^ (k if parity(s & w) else 0))
                for sign in (0, 1):
                    yield (("Q",w,f,sign),)+trail, insert(z,k) ^ (sign*w), tuple(pull)
            return
        d, a, r, A, B = layers(U)
        v, mu = move(w, U, D, q)
        assert v < 1 << (m-q)
        assert sum(s is not None and s >= v for s in sigma) <= a
        for op, sizes in enumerate((B,A,A)):
            for size in sizes:
                for chosen in combinations(I[:r], size):
                    child = list(sigma)
                    for i in chosen:
                        child[i] = mu if op == 0 else sigma[i]^mu
                    xx = x^v if op == 2 else x
                    yy = x^v if op == 1 else y
                    assert sum(s is not None and parity(s & (xx^yy))
                               for s in child) <= U-d
                    record = ("S",U,I[r-1],op,size,w,q)
                    for trail, z, tau in split(xx,yy,tuple(child),q):
                        yield (record,)+trail,z,tau

    return evaluate(1,(1,)*D,0)


def local_list(record, D, i):
    """Reconstruct one slot from the transcript only."""
    def visit(at, s, counts):
        if at == len(record):
            yield s, counts
            return
        action, *items = record[at]
        if action == "Q":
            w, f, sign = items
            if parity(w & s) != int(f == i):
                return
            if f == i:
                tail = 3*sum(step[0]=="S" for step in record[at+1:])
                yield s, counts + (0,)*tail
            else:
                k = w & -w
                for t,c in visit(at+1, remove(s,k), counts):
                    t = insert(t,k)
                    yield t ^ (k if parity(w & t) else 0), c
            return
        U, end, op, size, w, q = items
        _, mu = move(w, U, D, q)
        member = parity(s & w)
        if end == i and not member:
            return
        active = int(member and i <= end)
        for choose in range(active+1):
            t = (mu if op == 0 else s^mu) if choose else s
            yield from visit(at+1,t,counts+(member,active,choose))
    return list(visit(0,1,()))


def count_target(record):
    return tuple(x for item in record if item[0] == "S"
                 for x in (item[1],layers(item[1])[2],item[4]))


def check_paths(D, h):
    groups = defaultdict(Counter)
    # The parity set encodes all coefficients of all multilinear functions
    # of the forms, of Boolean degree <= h-1 in the point, simultaneously.
    odd = set()
    for rec,t,sigma in flag_paths(D,h):
        assert sum(parity(s & t) for s in sigma) < h
        groups[rec,t][sigma] += 1
        for u in subsets_through(t,h-1):
            for basis in product(*(bitset(s) for s in sigma)):
                odd.symmetric_difference_update([(u,basis)])
    assert odd == {(u,(1,)*D) for u in subsets_through(1,h-1)}
    seen = {}
    for (rec,t),direct in groups.items():
        assert seen.setdefault(rec,t) == t
        c = count_target(rec)
        reconstruction = Counter()
        histories = [local_list(rec,D,i) for i in range(D)]
        def match(j, need, selected):
            if j == D:
                if not any(need):
                    reconstruction[selected] += 1
                return
            for form, vec in histories[j]:
                if all(0 <= u-v < D-j for u,v in zip(need,vec)):
                    match(j+1, tuple(u-v for u,v in zip(need,vec)), selected+(form,))
        match(0, c, ())
        assert direct == reconstruction
    print("Flag h=%d D=%d: %d evaluations, %d records, full tensor and slot counts OK"
          % (h,D,sum(sum(a.values()) for a in groups.values()),len(groups)))
    return groups


def xors(items):
    z = 0
    for v in items:
        z ^= v
    return z


class Field:
    def __init__(self, modulus):
        self.modulus = modulus
        self.n = 1 << (modulus.bit_length()-1)

    @lru_cache(None)
    def mul(self, x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x & self.n:
                x ^= self.modulus
            y >>= 1
        return z

    def prod(self, seq):
        z = 1
        for x in seq:
            z = self.mul(x,z)
        return z

    def power(self, x, k):
        z = 1
        while k:
            if k & 1:
                z = self.mul(z,x)
            k >>= 1
            x = self.mul(x,x)
        return z

    def inv(self, x):
        assert x
        y = self.power(x,self.n-2)
        assert self.mul(x,y) == 1
        return y

    def eval_bits(self, c, x):
        return xors(self.power(x,b.bit_length()-1) for b in bitset(c))


A = Field(0b111)          # GF(4)
K = Field(0b1000011)      # GF(64)
E = Field(0x11b)          # GF(256)


@lru_cache(None)
def grid(n, coeff):
    """Lagrange weights for a linear functional given by binary 'coeff'."""
    assert n <= E.n
    result = []
    for x in range(n):
        den = 1
        p = [1]
        for y in range(n):
            if x == y:
                continue
            den = E.mul(den,x^y)
            p = [E.mul(y,t)^s for t,s in zip(p+[0],[0]+p)]
        yield_item = E.mul(E.inv(den),xors(t for j,t in enumerate(p) if coeff>>j & 1))
        if yield_item:
            result.append((x,yield_item))
    return result


def proj_grid(F, factors):
    n = 1 + (F.n.bit_length()-2)*factors
    pi = sum((F.power(2,j) & 1)<<j for j in range(n))
    return grid(n,pi)


def check_grids():
    for F in (A,K,E):
        for x in range(1,F.n):
            F.inv(x)
    for F in (A,K):
        for n in range(1,7):
            for _ in range(50):
                t = [rand.randrange(F.n) for i in range(n)]
                assert F.prod(t)&1 == xors(
                    E.prod([w]+[E.eval_bits(s,x) for s in t])
                    for x,w in proj_grid(F,n))
    print("Projection interpolation: 600 exact products OK")


def toy_weights():
    """h=D=2, one split. Use just the two active flag levels.
    The split direction is 2 in GF(4) instead of the large reserved level.
    Compare direct expansion with the count grid, including the projection.
    """
    def trace(x):
        return x ^ A.mul(x,x)

    def letter(t,s,c):
        if c == 0:
            return parity(t & s)
        hat, = [a for a in range(4)
                if all(trace(A.mul(a,x)) == parity(s & x) for x in range(4))]
        return A.power(A.mul(hat,1^t),c)

    # The first of the two slots is the only active prefix member.
    # Branches (x,y) are (1,0), (1,3), (3,0). Each endpoint
    # lifts the zero evaluation on its 1-dimensional quotient.
    direct = [(0,1,1),(1,2,1),(0,2,1),(0,3,1),(2,3,1),(3,3,1),(0,3,1)]
    letters = list(product(range(3), repeat=2))
    W = {(c,d):xors(A.mul(letter(t,s,c),letter(t,r,d)) for t,s,r in direct)&1
         for c,d in letters}
    assert W[0,0] == 0 and sum(W.values())%2 == 1
    # Evaluate local sums, before selecting the weight-one coefficient.
    factors = []
    for k,(t,s,r) in enumerate(direct):
        for xx,v in proj_grid(A,2):
            for zz,w in (grid(3,2) if k else [(0,1)]):
                left = []
                right = []
                for a in range(3):
                    val = E.eval_bits(letter(t,1,a),xx)
                    if k:
                        val ^= E.mul(zz,E.eval_bits(letter(t,s,a),xx))
                    left.append(val)
                    right.append(E.eval_bits(letter(t,r,a),xx))
                factors.append((E.mul(v,w),left,right))
    for c,d in letters:
        assert W[c,d] == xors(E.prod((v,l[c],r[d])) for v,l,r in factors)
    R = set()
    for (c,d),v in W.items():
        if v:
            for a,b in product([8*c] if c else [3,5,6],[8*d] if d else [3,5,6]):
                R.symmetric_difference_update([(a,b)])
    assert any(a.bit_count()>1 or b.bit_count()>1 for a,b in R)
    for g in product(range(2),repeat=2):
        support = set()
        for a,b in R:
            for k,j in product(subsets_through(a,6) if g[0] else [a],
                               subsets_through(b,6) if g[1] else [b]):
                support.symmetric_difference_update([(k,j)])
        assert ((0,0) in support) == bool(g[0]*g[1])
        assert all((a+b).bit_count() != 1 for a,b in support)
    print("Reduced gap-two instance: every word, count grid, and every translated monomial OK")
    return W, factors, R


def all_record_check(D, h):
    """Generate guessed global descriptions, including impossible ones.
    Reject via local conditions only, then compare with the exact multiset.
    """
    m = 24*h+3*(D-1).bit_length()

    def desc(x, q, active):
        yield (),0
        if x and q < h-1:
            yield from step(x,0,q,active,len(active))

    def step(x, y, q, active, bound):
        w = x^y
        if not w:
            return
        k = w & -w
        projected = remove(x ^ (w if x & k else 0),k)
        for f in (-1,)+active:
            keep = tuple(i for i in active if i != f)
            for tail,z in desc(projected,q+1,keep):
                for sign in (0,1):
                    yield (("Q",w,f,sign),)+tail,insert(z,k)^(w*sign)
        for U in range(2,bound+1):
            d,_,r,A,B = layers(U)
            p = 0
            while (U-1)*4**p < 8*(128**q)*D*3**p:
                p += 1
            if p >= m-q or not (w & ((1<<p)-1)):
                continue
            v = 1<<p
            for op,allowed in enumerate((B,A,A)):
                a,b = (x^v if op == 2 else x, x^v if op==1 else y)
                for tail,z in step(a,b,q,active,U-d):
                    for end in active[r-1:]:
                        for size in allowed:
                            yield (("S",U,end,op,size,w,q),)+tail,z

    direct = Counter(flag_paths(D,h))
    obtained = Counter()
    total = 0
    for rec,t in desc(1,0,tuple(range(D))):
        total += 1
        c = count_target(rec)
        lists = []
        for i in range(D):
            options = local_list(rec,D,i)
            if not options:
                break
            lists.append(options)
        else:
            for choice in product(*lists):
                if c == tuple(map(sum, zip(*(b for s,b in choice)))):
                    obtained[rec,t,tuple(s for s,b in choice)] += 1
    assert obtained == direct
    print("All global guesses h=%d D=%d: %d descriptions filtered to %d evaluations OK"
          % (h,D,total,sum(obtained.values())))



def row_anf(R):
    # Smaller concrete parameters than the existence bounds. This row
    # has degree 24, hence 5 incoming bits suffice for its homogenization.
    F = Field(0b100101)
    powers = [[F.power(x,k) for k in range(32)] for x in range(32)]
    values = [[[xors(F.prod((powers[31^u][31-i-j],powers[x][i],powers[y][j]))
                     for i,j in R)&1 for y in range(32)] for x in range(32)] for u in range(32)]
    cnt=0
    for a,b,g,h in product(range(32),range(32),range(2),range(2)):
        z=[values[u][a^(u*g)][b^(u*h)] for u in range(32)]
        for j in range(5):
            for k in range(32):
                if k>>j&1:
                    z[k] ^= z[k^(1<<j)]
        assert z[31]==g*h
        assert not any(z[31^(1<<j)] for j in range(5))
        cnt+=32
    print(f"Gap-two row on five incoming bits: all {cnt} assignments, top two layers OK")

if __name__ == "__main__":
    check_layers()
    for params in [(1,4),(2,2),(2,6),(2,9),(3,3),(3,4),(3,5),(4,3)]:
        check_paths(params[1],params[0])
    all_record_check(4,2)
    all_record_check(3,3)
    check_grids()
    W,weighted,R=toy_weights()
    row_anf(R)
