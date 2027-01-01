"""Finite tests for main.tex. Run with Python 3.10+ and assertions enabled.

The checks exercise each transformation at small sizes. The early tests
use singleton majorities as leaves, without importing the large row lemma.
Polynomials in one variable are bit strings, least significant bit first.
"""
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import product, combinations
from operator import xor
from random import Random

if not __debug__:
    raise RuntimeError("Please run Python without -O")
rng = Random(20270101)
rb = rng.getrandbits


def parity(xs):
    return reduce(xor, xs, 0)


def bit(a, i):
    return (a >> i) & 1 if i >= 0 else 0


def ones(a):
    while a:
        v = a & -a
        yield v.bit_length() - 1
        a ^= v


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask


def mul(a, b):
    if a.bit_count()>b.bit_count():
        a,b = b,a
    return parity(b << j for j in ones(a))


def powlist(x, k):
    out = [1]
    for _ in range(k):
        out.append(mul(out[-1], x))
    return out


def prod(values):
    return reduce(mul, values, 1)


def stretch(x, m):
    return parity(1 << (i*m) for i in ones(x))


def anf(values):
    a = list(values)
    for j in range((len(a)-1).bit_length()):
        for i in range(len(a)):
            if bit(i, j):
                a[i] ^= a[i ^ (1 << j)]
    return a


def random_row(m, M):
    """Sample from the equation space, allowing arbitrary dependencies in a row."""
    P = [0]
    R = []
    for j in range(1, M*M+1):
        P.append(stretch(P[j//M], M) if j % M == 0 else rb(m*j+1))
        kmax = m*(j-1)
        a = [rb(m+1) for _ in range(kmax+1)]
        missing = P[j] ^ parity(v << k for k, v in enumerate(a))
        for d in ones(missing):
            k = min(kmax, d)
            a[k] ^= 1 << (d-k)
        assert parity(v << k for k, v in enumerate(a)) == P[j]
        R.append(a)
    return P, R


def absorb(m, M, U, row, e, i, c, H):
    """Explicitly split both powers of a single consumed pad into slots."""
    P, R = row
    powers = powlist(U, M)
    result = 0
    for r in range(e*M):
        w, v = divmod(e*M-1-r, M)
        for k, z in enumerate(R[r]):
            S = z ^ (U * bit(P[r], k))
            Hnext = mul(S, H)
            assert Hnext.bit_length() <= M
            for j in ones(powers[v]):
                for l in ones(powers[w]):
                    cnext = M*i+c-k-j-M*l
                    if 0 <= cnext < M:
                        result ^= bit(Hnext, cnext)
    return result


def masks():
    counts = Counter()
    for m, M in [(1, 4), (2, 8), (3, 8)]:
        for _ in range(5):
            P, R = random_row(m, M)
            U = rb(m)
            up = powlist(U, M*M)
            # Check both multiplier values, including the r=0 adjustment.
            for a in [0, 1]:
                for r, rs in enumerate(R):
                    for k, z in enumerate(rs):
                        C = z ^ a*U*bit(up[r], k)
                        Pc = P[r] ^ a*up[r]
                        assert z ^ U*bit(P[r], k) == C ^ U*bit(Pc, k)
                        counts["local token"] += 1
                # Product of several formal tokens with cross terms in X.
                HH = [1]
                H = 1
                for _ in range((M-1)//m):
                    r = rng.randrange(M*M)
                    k = rng.randrange(len(R[r]))
                    z = R[r][k]
                    C = z ^ a*U*bit(up[r], k)
                    x = bit(P[r] ^ a*up[r], k)
                    HH = [b ^ d for b, d in zip([mul(C, v) for v in HH]+[0],
                                               [0]+[x*v for v in HH])]
                    H = mul(H, z ^ U*bit(P[r], k))
                    for c in range(M):
                        res = parity(bit(up[j], v)*bit(h, c-v)
                                     for j, h in enumerate(HH) for v in range(m*j+1))
                        assert res == bit(H, c)
                        counts["owner switch"] += 1
            for e in range(1, M+1):
                for i in range(m*e+1):
                    c = rng.randrange(M)
                    H = rb(M-m)
                    assert absorb(m,M,U,(P,R),e,i,c,H) == bit(P[e],i)*bit(H,c)
                    counts["two-slot expansion"] += 1
    print("Mask and coefficient identities", dict(counts))


@cache
def majority_monomials(k):
    m = 2*k-1
    return [i for i,v in enumerate(anf(x.bit_count() >= k for x in range(1<<m))) if v]


def length(d,h):
    return d + 2*h - 2 if h else 0


def early(d, h, x, V):
    """Binary interval composition, with all leaves evaluated by majority."""
    if h == 0:
        return 0
    s = length(d,h)
    mask = (1 << s) - 1
    if d == 1:
        return parity((V[0] & j) == j and (x & (mask ^ j)) == (mask ^ j)
                      for j in majority_monomials(h))
    a = d//2
    v = 0
    for e in range(h):
        l = length(a,e+1)
        t = length(a,e)
        pad = ((1<<l)-1) ^ ((1<<t)-1)
        L = early(a,e+1,x,V) ^ (early(a,e,x,V) * ((x & pad)==pad))
        v ^= L * early(d-a,h-e,x>>l,tuple(z>>l for z in V[a:]))
    return v


def intervals():
    count = 0
    for d in range(1,6):
        for h in range(1,4):
            s = length(d,h)
            for _ in range(12):
                g = rb(d)
                b = [rb(s) for i in range(d)]
                # Include coincident old slots and coincident masks.
                if rb(1):
                    g = ((1<<d)-1)*rb(1)
                    b = [b[0]]*d
                values = [early(d,h,x,tuple(b[i] ^ (bit(g,i)*x) for i in range(d)))
                          for x in range(1<<s)]
                f = anf(values)
                assert f[-1] == (g == (1<<d)-1)
                assert all(not q or j.bit_count() <= s-h for j,q in enumerate(f[:-1]))
                for x in range(1<<s):
                    assert parity(f[j] for j in subsets(x)) == values[x]
                    count += 1
    print("Ordered reductions over all incoming bit strings", count)


@cache
def basis(live):
    """Eliminate leading monomials in the pair basis on this live set."""
    indices = tuple(ones(live))
    subsets_ = tuple(subsets(live))
    majority = {s: (2*s.bit_count()>len(indices)) for s in subsets_}
    out = []
    for s in subsets_:
        top = parity(majority[a] for a in subsets(s))
        if top:
            pick = list(ones(s))
            required = sum(1<<i for i in pick[::2])
            optional = s ^ required
            remove = s ^ (1<<pick[-1] if len(pick)%2 else 0)
            for x in subsets_:
                majority[x] ^= (x & s) == required
            for more in subsets(optional):
                out.append((required | more,live ^ remove))
    assert not any(majority.values())
    return out


def decoder(q,d):
    """Generate monomials of the word decoder by parity of states."""
    states = {((1<<q)-1,(0,)*q):1}
    for i in range(d):
        layer = defaultdict(int)
        for (live,words),v in states.items():
            if not v:
                continue
            for sel,remain in basis(live):
                if remain:
                    updated = tuple(w | (bit(sel,j)<<i) for j,w in enumerate(words))
                    layer[remain,updated] ^= v
        states = layer
    result = defaultdict(int)
    for (_,words),v in states.items():
        assert sum(w.bit_count() for w in words) <= d+q-1
        result[words] ^= v
    return [w for w,v in result.items() if v]


def tensor():
    trials = 0
    correct = 0
    for q,d in [(1,3),(2,3),(3,3),(4,2),(5,2)]:
        terms = decoder(q,d)
        for words in product(range(1<<d),repeat=q):
            guess,n = Counter(words).most_common(1)[0]
            if n*2<=q:
                continue
            actual = parity(all((i&x)==i for i,x in zip(term,words)) for term in terms)
            assert actual == (guess == (1<<d)-1)
            correct += 1
        for _ in range(40):
            g = rb(d)
            I = [[rb(1) for _ in range(1<<d)] for j in range(q)]
            A = [r[0] for r in I]
            D = [[v ^ (A[j]*((i&g)==i)) for i,v in enumerate(r)] for j,r in enumerate(I)]
            for mask in range(1<<q):
                if mask == 0:
                    result = parity(all(I[j][w] for j,w in enumerate(term)) for term in terms)
                else:
                    val = parity(all(D[j][w] if bit(mask,j) else A[j]*((g&w)==w)
                                     for j,w in enumerate(term)) for term in terms)
                    if mask.bit_count()*2<q:
                        assert val == 0
                    else:
                        result ^= val
                trials += 1
            assert result == all(A)*(g == (1<<d)-1)
    print("Majority promise inputs", correct, "and tensor terms", trials)


def maps(W, E, g, X, powers):
    """One-pair maps with separate access to the two sides of the mask.

    Return the full incoming polynomial and coefficients for each small
    power of W in the correction. Use dynamic programming on the counters.
    """
    Y = [[b ^ powers[r]*v for r,b in enumerate(row)] for v,row in zip(g,X)]
    def step(forward, row, w):
        nxt = defaultdict(int)
        for e,acc in forward.items():
            for r in range(1,e+1):
                nxt[e-r] ^= mul(acc,row[r]^mul(w,row[r-1]))
        return nxt
    forward = {E:1}
    for row in Y:
        assert row[0] == 0
        forward = step(forward,row,W)
    incoming = parity(mul(acc,powers[e]) for e,acc in forward.items())
    # Keep the explicit powers formal in the failure prefix.
    paths = {(E,0):1}
    coeffs = [0]*(len(g)+1)
    for i,row in enumerate(X):
        nxt = defaultdict(int)
        for (e,k),acc in paths.items():
            if all(g[i+1:]):
                coeffs[k] ^= mul(acc,row[e])
            for r in range(1,e+1):
                nxt[e-r,k] ^= mul(acc,row[r])
                nxt[e-r,k+1] ^= mul(acc,row[r-1])
        paths = nxt
    return incoming,coeffs


def walk():
    count = 0
    for _ in range(210):
        u,d = rng.randrange(1,5),rng.randrange(5)
        L = max(d,2)
        W = rb(u)
        Q = 1 << (u*L).bit_length()
        f,h = rng.randrange(L+1),rng.randrange(L+1)
        E = f+Q*h
        powers = powlist(W,max(E,d,f,h))
        assert powers[E] == mul(powers[f],stretch(powers[h],Q))
        g = [rb(1) for _ in range(d)]
        X = [[v]+[rb(u*r+1) for r in range(1,E+1)] for v in g]
        if d>=2 and rb(1):
            X[1]=X[0]
            g[1]=g[0]
        I,C = maps(W,E,g,X,powers)
        assert I ^ parity(mul(c,powers[k]) for k,c in enumerate(C)) == powers[E]*all(g)
        count += 1
    print("Fused pairs and separated unit-step maps", count)


def toy_pir():
    """Four one-bit blocks, all targets, all assignments and all unit records.

    Only a single late pair is needed when both owners have nonempty words
    and Bob has at least two factors. Finish the raw pads locally on Alice's
    side, algebraically contracting their deferred mask expansions.
    """
    units = 0
    u,Q = 8,32
    E = 1+Q
    for alpha in range(16):
        y = rb(u)
        W = y ^ sum(1 << (2*i+bit(alpha,i)) for i in range(4))
        B = [[bit(y,j)]+[rb(u*r+1) for r in range(1,E+1)] for j in range(u)]
        powers = powlist(W,E)
        @cache
        def lookup(left):
            return maps(W,E,[bit(y,j) for j in left],[B[j] for j in left],powers)
        db = rb(16)
        result_db = 0
        for z in range(16):
            idx = [2*i+bit(z,i) for i in range(4)]
            a0,b0,weights = 0,0,0
            for assign in range(16):
                left = tuple(j for i,j in enumerate(idx) if not bit(assign,i))
                right = [j for i,j in enumerate(idx) if bit(assign,i)]
                ans = all(bit(y,j) for j in left)
                if not right:
                    a0 ^= ans
                elif len(right)==1:
                    weights ^= ans << right[0]
                elif not left:
                    b0 ^= all(bit(W,j) for j in right)
                else:
                    I,C = lookup(left)
                    b = right[0]+Q*right[1]
                    extra = right[2:]
                    b0 ^= bit(I,b)*all(bit(W,j) for j in extra)
                    if extra:
                        assert not any(C[1:])
                        weights ^= bit(C[0],b) << extra[0]
                    else:
                        a0 ^= bit(C[0],b)
                        assert not any(C[2:])
                        for k in range(u):
                            weights ^= bit(C[1],b-k) << k
            value = a0 ^ b0 ^ ((weights & W).bit_count() % 2)
            assert value == (z==alpha)
            result_db ^= value * bit(db,z)
            units += 1
        assert result_db == bit(db,alpha)
    print("Four-block PIR target and record pairs",units,"and databases",16)


def privacy():
    """Exhaust a tiny three-server transcript and three-party holder layout."""
    pair = [(0,1),(0,2),(1,2)]
    views = [[Counter() for _ in range(3)] for _ in range(2)]
    keys = [[Counter() for _ in range(3)] for _ in range(4)]
    trials = 0
    for alpha,a,b,r in product(range(2),range(4),range(4),range(8)):
        q = [a,b,a^b^(1<<alpha)]
        chats = [[v] for v in q]
        for k,(i,j) in enumerate(pair):
            B = bit(r,k)
            chats[i].append(B)
            chats[j].append(B ^ (bit(q[i],0)*bit(q[j],1)))
        for idx,(i,j) in enumerate(pair):
            views[alpha][idx][tuple(chats[i]+chats[j])] += 1
        for beta,s in product(range(2),range(8)):
            ks = [[] for _ in range(3)]
            for j in range(3):
                for off in (1,2):
                    i = (j+off)%3
                    ks[i].append((tuple(chats[j]),bit(s,j) ^ (beta*(off==2))))
            for i in range(3):
                keys[2*alpha+beta][i][tuple(ks[i])] += 1
            for z in (0,1):
                assert parity(bit(chat[0],z)*w for key in ks for chat,w in key) == beta*(z==alpha)
            trials += 1
    assert views[0] == views[1]
    assert all(k == keys[0] for k in keys)
    for t in range(1,5):
        V = set(range(2*t+1))
        holders = [V-set(T) for T in combinations(V,t)]
        assert all(S & T for S in holders for T in holders)
    print("Exact three-party toy key tuples",trials,"and holder intersections through nine parties")


def elementary():
    count = 0
    for h,mod in [(1,3),(2,7),(3,11),(4,19),(5,37)]:
        J = (1<<h)-1
        def field(x,y):
            ans = 0
            while y:
                if y & 1:
                    ans ^= x
                y >>= 1
                x <<= 1
                if x>J:
                    x ^= mod
            return ans
        for a in range(1,J+1):
            for trial in range(6):
                g = rb(a) if trial else (1<<a)-1
                b = [rb(h) for _ in range(a)]
                values = []
                for x in range(1<<h):
                    v = 1
                    for _ in range(J-a):
                        v = field(v,J^x)
                    for i in range(a):
                        v = field(v,b[i] ^ x*bit(g,i))
                    values.append((v&1)^((x==J) and all(bit(g,i) for i in range(a))))
                assert anf(values)[J] == 0
                count += 1
    print("Elementary group maps with vanishing top coefficient",count)


def two_pass():
    """Exercise a two-pair correction, absorption, and a second paired step.

    Both scans use the same row names. Enumerate every symbolic coefficient
    of the emitted power, including slots that happen to evaluate to zero.
    Terminal mask bits can be used directly since no later pass reads them.
    """
    m,M,u,Q = 2,8,2,8
    E = Q+1
    count = 0
    switch = 0
    rows = [(r,j) for r in range(1,E+1) for j in range(u*r+1)]
    full = {j:random_row(m,M) for j in (0,E)}
    P = {(r,j):[0]+[rb(m*k+1) for k in range(1,M)] for r,j in rows}
    for j in full:
        P[E,j] = full[j][0]
    for U,W in product(range(4),repeat=2):
        up = powlist(U,M)
        wp = powlist(W,E)
        @cache
        def slot(e,i):
            g = bit(up[e],i)
            return g, [g]+[parity(bit(P[r,j][e],i)<<j for j in range(u*r+1))
                            for r in range(1,E+1)]
        @cache
        def second(names):
            g,X = zip(*(slot(*name) for name in names))
            return maps(W,E,g,X,wp)
        for i in range(m):
            g = bit(U,i)
            A = {j:bit(wp[E],j) for j in full}
            B = {j:bit(P[E,j][1],i) for j in full}
            C = {j:B[j] ^ A[j]*g for j in full}
            # Strict majority on two one-bit words is their product.
            value = (C[0]*C[E]) ^ (B[0]*B[E])
            for j in full:
                other = E-j
                q,R = full[j]
                total = 0
                for r in range(M):
                    v = M-1-r
                    for k,z in enumerate(R[r]):
                        S = z ^ U*bit(q[r],k)
                        c0 = z ^ A[j]*U*bit(up[r],k)
                        c1 = bit(q[r]^A[j]*up[r],k)
                        for l in range(m*v+1):
                            c = M*i-k-l
                            if not 0<=c<M:
                                continue
                            names = (((v,l),) if v else ()) + ((1,i),)
                            I,D = second(names)
                            via_client = bit(c0,c) ^ c1*bit(U,c)
                            alice = parity(bit(mul(wp[f],coeff),other)
                                           for f,coeff in enumerate(D))
                            bob = bit(I,other)
                            assert via_client == bit(S,c)
                            total ^= (bob*via_client) ^ (alice*bit(S,c))
                            count += 1
                            switch += bob*via_client
                assert total == B[j]*A[other]*g
                value ^= total
            assert value == g*A[0]*A[E]
    assert switch
    print("Two-pass summands",count,"including nonzero Bob exits",switch)



if __name__ == "__main__":
    masks()
    intervals()
    tensor()
    walk()
    toy_pir()
    privacy()
    elementary()
    two_pass()
    print("All finite checks passed.")
