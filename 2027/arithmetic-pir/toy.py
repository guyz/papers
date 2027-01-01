"""A four-block specialization using a full late walk of length two.

This small case uses neither the early packet machinery nor a restart.
There is one paired step, so Alice's last two masks can be evaluated
locally with the only remaining W factor passed to the client.
"""
from random import Random
from collections import Counter
from itertools import combinations
from math import prod
from check import mul,add,coeff
from numpy import asarray, convolve, zeros

rng = Random(801943)
tally=Counter()

def generate(alpha,p,r):
    y=[rng.randrange(r) for _ in range(8)]
    W=[(int((alpha>>i)&1==z)-y[2*i+z])%r for i in range(4) for z in (0,1)]
    slots=[b for x in y for b in [(x>>j)&1 for j in range((r-1).bit_length())]]
    Q=p
    while Q<=8:Q*=p
    E=Q+1
    powers=[[1]]
    for _ in range(E):
        powers.append(mul(powers[-1],W,r))
    # One mask at each pair (slot,row), reused for all 16 addresses.
    old=[]
    new=[]
    for g in slots:
        B=[[-g%r]]+[[rng.randrange(r) for _ in row] for row in powers[1:]]
        C=[add(a,z,r,g) for a,z in zip(B,powers)]
        old.append(B)
        new.append(C)
    weights={('const',):1}
    for i in range(8):
        weights['old',i]=y[i]
        weights['in',i]=W[i]
        for j in range(8):
            diff=(W[i]*W[j]-coeff(powers[E],i+Q*j))%r
            assert diff%p==0
            weights['carry',i,j]=diff//p
            tally['nonzero pair corrections']+=int(diff!=0)
    # Recombine bit slots locally. The step below is bilinear in
    # the two named slots, so this equals expansion over their digits.
    def combine(rows):
        d=(r-1).bit_length()
        return [[sum((1<<j)*asarray(rows[i*d+j][cost],dtype="int64") for j in range(d))%r
                 for cost in range(E+1)] for i in range(8)]
    return (y,combine(old)),(W,combine(new)),weights,Q


def alice(qa,z,p,r,Q):
    y,B=qa
    E=Q+1
    lookup=[2*i+((z>>i)&1) for i in range(4)]
    ans=Counter()
    ans['const',]+=prod(y[i] for i in lookup)
    for i in lookup:
        ans['in',i]+=prod(y[k] for k in lookup if k!=i)
    for u,v in combinations(lookup,2):
        i,j=[h for h in lookup if h not in (u,v)]
        b=i+Q*j
        ans['carry',i,j]+=p*y[u]*y[v]
        X,Z=B[u],B[v]
        ans['const',]-=int(X[E][b])*y[v]
        # After a first step, the second occurrence stops. X_0=-g.
        direct=zeros(7*E+1,dtype="int64")
        low=zeros(7*(E-1)+1,dtype="int64")
        for cost in range(1,E+1):
            direct+=convolve(X[cost],Z[E-cost])
            low+=convolve(X[cost-1],Z[E-cost])
        ans['const',]-=int(direct[b])
        for l in range(8):
            ans['in',l]+=int(coeff(low,b-l))
    return {k:v%r for k,v in ans.items()}


def bob(qb,z,p,r,Q):
    W,Y=qb
    E=Q+1
    lookup=[2*i+((z>>i)&1) for i in range(4)]
    ans=Counter()
    ans['const',]+=prod(W[i] for i in lookup)
    for i in lookup:
        ans['old',i]+=prod(W[k] for k in lookup if k!=i)
    for u,v in combinations(lookup,2):
        i,j=[h for h in lookup if h not in (u,v)]
        b=i+Q*j
        A,B=Y[u],Y[v]
        # Sum the second walk by telescoping on the Bob side.
        for cost in range(1,E+1):
            K=A[cost]-convolve(W,A[cost-1])
            ans['const',]+=int(convolve(K,B[E-cost])[b])
    return {k:v%r for k,v in ans.items()}


def dot(a,b,r):
    return sum(x*b[k] for k,x in a.items())%r


def run(alpha,p,r):
    qa,qb,c,Q=generate(alpha,p,r)
    rows=[(alice(qa,z,p,r,Q),bob(qb,z,p,r,Q)) for z in range(16)]
    for z,(a,b) in enumerate(rows):
        assert (dot(a,c,r)+dot(b,c,r))%r==int(z==alpha)
        tally['unit identities']+=1
    # Split the decoder across each of two complementary holder pairs.
    beta=rng.randrange(r)
    splits=[]
    for _ in range(2):
        left={k:rng.randrange(r) for k in c}
        right={k:(beta*c[k]-v)%r for k,v in left.items()}
        splits.append((left,right))
    for z,row in enumerate(rows):
        value=sum(dot(row[k],s,r) for k in range(2) for s in splits[k])%r
        assert value==beta*int(z==alpha)
        tally['four-holder point evaluations']+=1
    for _ in range(16):
        data=[rng.randrange(r) for _ in rows]
        ra,rb=Counter(),Counter()
        for x,(a,b) in zip(data,rows):
            for idx,v in a.items():ra[idx]+=x*v
            for idx,v in b.items():rb[idx]+=x*v
        assert (dot(ra,c,r)+dot(rb,c,r))%r==data[alpha]
        tally['database answers']+=1


if __name__=='__main__':
    for p,r in ((2,4),(2,8),(3,9),(3,27),(5,25)):
        for alpha in range(16):run(alpha,p,r)
        print('all 16 targets passed modulo',r,flush=True)
    for k,v in sorted(tally.items()):print(k,v)
