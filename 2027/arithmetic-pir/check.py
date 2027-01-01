"""Finite checks of the identities in the paper. No security assumptions."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod
from random import Random

rng = Random(561602)
counts = Counter()


def add(a, b, r, scale=1):
    ans = [0] * max(len(a), len(b))
    ans[:len(a)] = a
    for i,x in enumerate(b):
        ans[i] += scale*x
    return [x % r for x in ans]


def mul(a, b, r):
    ans = [0] * (len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            ans[i+j] += x*y
    return [x % r for x in ans]


def pw(a, k, r):
    z = [1]
    for _ in range(k):
        z = mul(a,z,r)
    return z


def spread(a, m):
    ret = [0]*(m*(len(a)-1)+1)
    ret[::m] = a
    return ret


def randvec(n, r):
    return [rng.randrange(r) for _ in range(n)]


def digits(p, k):
    return product(range(p),repeat=k)


def lift(x,p):
    return [z%p for z in x]


def coeff(x,j):
    return x[j] if 0 <= j < len(x) else 0


def absorb(p,r):
    # Exhaust whole coefficient windows, including an already attached H.
    m, M = 1, (p if p>2 else 4)
    U = randvec(m+1,r)
    w = rng.randrange(r)
    h = randvec(M-m,r)
    powers = [[1]]
    for i in range(M*M):
        powers.append(mul(powers[-1],U,r))
    B = [[0]]
    for i in range(1,M*M+1):
        v = randvec(i*m+1,r)
        if i%M == 0:
            v = add(spread(B[i//M],M),v,r,p)
        B.append(v)
    C = [add(b,u,r,w) for b,u in zip(B,powers)]
    bare = [[0]]
    for i in range(M):
        # Fresh free lifts for the rounded row.
        X = add(B[i+1],randvec((i+1)*m+1,r),r,p)
        Y = add(X,lift(powers[i+1],p),r,w)
        assert lift(Y,p)==lift(C[i+1],p)
        bare.append(X)
    terms = []
    for j in range(M*M):
        ans = [0]
        # Only the diagonal sum of the R entries is constrained mod p.
        target = add(B[j+1],randvec(len(B[j+1]),r),r,p)
        for k in range(len(B[j])):
            R = randvec(m+1,r)
            if k==0:
                remainder = target.copy()
            R[0] = remainder[0]
            if k==len(B[j])-1:
                R = remainder
            remainder = add(remainder,R,r,-1)[1:]
            RC = add(R,U,r,w*powers[j][k])
            S = add(R,U,r,-B[j][k])
            assert S == add(RC,U,r,-C[j][k])
            ans = add(ans,[0]*k+S,r)
        assert not any(remainder)
        assert lift(ans,p)==lift(add(B[j+1],mul(B[j],U,r),r,-1),p)
        terms.append(ans)
    for e in range(1,M+1):
        parts = [0]
        for j in range(e*M):
            a,b = divmod(e*M-1-j,M)
            D = mul(lift(powers[b],p),spread(lift(powers[a],p),M),r)
            parts=add(parts,mul(terms[j],D,r),r)
        T = spread(bare[e],M)
        delta = add(T,parts,r,-1)
        assert all(x%p==0 for x in delta)
        err = [x//p for x in delta]
        allparts = mul(parts,h,r)
        extra = mul(err,h,r)
        for i,x in enumerate(bare[e]):
            for c in range(M):
                idx=M*i+c
                assert (x*coeff(h,c)-coeff(allparts,idx)-p*coeff(extra,idx))%r==0
                counts['absorption coefficients']+=1
                counts['nonzero absorption corrections']+=bool((p*coeff(extra,idx))%r)


def walk(p,r):
    # True ring rows with arbitrary powers and both stopping signs.
    W = randvec(3,r)
    Q=p**2
    f,g=rng.randrange(1,3),rng.randrange(1,3)
    if 2*f>=Q: f=1
    X=pw(W,f,r)
    Y=pw(W,g,r)
    E=f+Q*g
    U=pw(W,E,r)
    for i,x in enumerate(X):
        for j,y in enumerate(Y):
            err=(x*y-coeff(U,i+Q*j))%r
            assert err%p==0
            counts['fusion coefficients']+=1
            counts['nonzero fusion corrections']+=bool(err)
    e=min(E,6)
    P=[pw(W,i,r) for i in range(e+1)]
    d=4
    G=randvec(d,p)
    X=[[[-v%r]]+[randvec(len(P[j]),r) for j in range(1,e+1)] for v in G]
    Y=[[add(X[i][a],P[a],r,G[i]) for a in range(e+1)] for i in range(d)]
    def Kr(T,a,j):
        return add(T[a][j],mul(W,T[a][j-1],r),r,-1)
    for a in range(d):
        for k in range(1,e+1):
            assert Kr(X,a,k)==Kr(Y,a,k)
    # Emit one list for complete paths, and an explicit count of
    # the W factors on all stopped paths.
    def paths(ids,k,stopped):
        if not ids:
            return [0] if stopped else P[k]
        i,*rest=ids
        ans=[0]
        if stopped:
            ans=add(ans,X[i][k],r,-prod(G[j] for j in rest))
        for j in range(1,k+1):
            value=paths(rest,k-j,stopped)
            ans=add(ans,mul(Kr(X if stopped else Y,i,j),value,r),r)
        return ans
    for size in range(5):
        ids=[rng.randrange(d) for _ in range(size)]
        z=add(paths(ids,e,True),paths(ids,e,False),r)
        assert z==[a*prod(G[i] for i in ids)%r for a in P[e]]
        counts['walks']+=1


def lagrange(vals,p,r):
    ans=[0]*p
    for i,y in enumerate(vals):
        poly=[1]
        for j in range(p):
            if j!=i:
                poly=mul(poly,[-j,1],r)
                y=y*pow(i-j,-1,r)%r
        ans=add(ans,poly,r,y)
    return ans


def majority(v):
    for x in set(v):
        if 2*v.count(x)>len(v): return x
    return 0


@lru_cache(None)
def paired(p,r,q):
    # Build the inverse table by tensor interpolation and eliminate from
    # large to small supports. The leading coefficient of a pair is one.
    lut={v:majority(v) for v in digits(p,q)}
    for i in range(q):
        for fixed in digits(p,q-1):
            def key(a):
                return fixed[:i]+(a,)+fixed[i:]
            row=lagrange([lut[key(x)] for x in range(p)],p,r)
            for a,y in enumerate(row): lut[key(a)]=y
    basis=[]
    for exp in sorted(lut,key=lambda x:-sum(y>0 for y in x)):
        coef=lut[exp]
        if not coef: continue
        active=[i for i,x in enumerate(exp) if x]
        pairs=list(zip(active[::2],active[1::2]))
        basis.append((coef,exp,pairs))
        lower={exp:1}
        for i,j in pairs:
            z=exp[i]+exp[j]
            row=lagrange([pow(x,z,r) for x in range(p)],p,r)
            for y,v in list(lower.items()):
                for k,b in enumerate(row):
                    out=list(y)
                    out[i]=0
                    out[j]=k
                    out=tuple(out)
                    lower[out]=(lower.get(out,0)-v*b)%r
        for key,b in lower.items(): lut[key]=(lut[key]-coef*b)%r
    assert not any(lut.values())
    return basis


def phi(words,p,r):
    if not words: return 0
    if not words[0]: return 1
    z=[w[0] for w in words]
    total=0
    for c,e,pairs in paired(p,r,len(z)):
        live=set(range(len(z)))
        for i,j in pairs:
            c=c*(pow(z[i],e[i],r)-pow(z[j],e[i],r))*pow(z[j],e[j],r)%r
            live.difference_update([i,j])
        if c:
            for i in live: c=c*pow(z[i],e[i],r)%r
            if c:
                total+=c*phi(tuple(w[1:] for i,w in enumerate(words) if i in live),p,r)
    return total%r


def check_majority(p,r):
    for q in range(1,5):
        for w in digits(p,q):
            if any(2*w.count(x)>q for x in w):
                assert phi(tuple((v,) for v in w),p,r)==majority(w)
                counts['scalar majorities']+=1
    for words in product(list(digits(p,2)),repeat=3):
        if len(set(words))==3: continue
        assert phi(words,p,r)==prod(max(words,key=words.count))%r
        counts['word majorities']+=1
    for _ in range(60):
        words=[tuple(randvec(3,p))]*4+[tuple(randvec(3,p)) for _ in range(3)]
        rng.shuffle(words)
        if p==2:
            assert phi(tuple(words),p,r)==prod(max(words,key=words.count))%r
            counts['word majorities']+=1


def thin():
    # A, B, C indices are matrix row-column pairs.
    terms=Counter()
    for a,b,c in [
        ([(0,1),(1,1)],[(10,1),(0,1)],[(0,1)]),
        ([(0,1),(2,1)],[(20,1)],[(0,1),(10,-1)]),
        ([(0,1),(11,1)],[(10,1),(1,-1)],[(1,1)]),
        ([(0,1),(12,1)],[(20,1),(1,1)],[(1,1),(10,1)]),
        ([(0,-1)],[(10,1),(20,1)],[(0,1),(1,1)])]:
        for (i,x),(j,y),(k,z) in product(a,b,c):
            terms[i,j,k]+=x*y*z
    trace=Counter()
    for (i,j,k),coef in terms.items():
        if not coef: continue
        first = int(i%10!=0)-int(j//10!=0)
        second = int(k//10!=0)-int(j%10!=0)
        assert (first,second)>=(0,0)
        if (first,second)==(0,0): trace[i,j,k]=coef
        counts['signed tensor nonzeros']+=1
    assert trace==Counter({(0,0,0):1,(0,1,10):1,(1,10,0):1,(2,20,0):1,(11,10,1):1,(12,20,1):1})


if __name__=="__main__":
    thin()
    for p,r in [(2,4),(2,8),(3,9),(3,27),(5,25)]:
        for _ in range(5): absorb(p,r)
        for _ in range(20): walk(p,r)
        check_majority(p,r)
    for k,c in sorted(counts.items()): print(k,c)
