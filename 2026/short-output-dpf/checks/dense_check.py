"""Independent tests for the dense translation graph, including unranking."""
from collections import Counter
from itertools import product
from math import isqrt
from random import Random

def length(b,q):
    return 1 << (min(b+1,q-b).bit_length()-1)

def cost(b,q):
    return q.bit_length() - length(b,q).bit_length()

def energy(x):
    return sum(t*t for t in x)

def prime(n):
    p = n+1
    while any(p%i == 0 for i in range(2,isqrt(p)+1)):
        p += 1
    return p

def color(x,b,q,B,p):
    return (tuple(u//length(v,q) for u,v in zip(x,b)),
            sum(u*v for u,v in zip(x,b)),
            tuple(sum(u*pow(i+1,j,p) for i,u in enumerate(x))%p for j in range(B)))

class Band:
    def __init__(self,d,q,T,budget):
        assert q>1 and q&(q-1)==0
        self.d,self.q,self.T,self.budget = d,q,T,budget
        self.mid6 = d*(q-1)*(2*q-1)
        self.table = [Counter({(0,0):1})]
        for _ in range(d):
            tot = Counter()
            for (a,c),n in self.table[-1].items():
                for v in range(q):
                    tot[a+v*v,c+cost(v,q)] += n
            self.table.append(tot)

    def num(self,rest,base=0,spent=0):
        return sum(n for (a,c),n in self.table[rest].items()
                   if abs(6*(a+base)-self.mid6)<=6*self.T and c+spent<=self.budget)

    def decode(self,i):
        assert 0<=i<self.num(self.d)
        base = spent = 0
        digits=[]
        for t in reversed(range(self.d)):
            for v in range(self.q):
                size=self.num(t,base+v*v,spent+cost(v,self.q))
                if i<size:
                    digits.append(v)
                    base+=v*v
                    spent+=cost(v,self.q)
                    break
                i-=size
            else:
                raise AssertionError("invalid rank")
        assert i==0
        return tuple(digits)

    def good(self,x):
        return (abs(6*energy(x)-self.mid6)<=6*self.T and
                sum(cost(v,self.q) for v in x)<=self.budget)

def test_graph(d,q,T,maximum):
    band = Band(d,q,T,maximum)
    allv = list(product(range(q),repeat=d))
    shifts = [v for v in allv if band.good(v)]
    assert 1<len(shifts)==band.num(d)
    assert [band.decode(i) for i in range(len(shifts))]==shifts
    p = prime(max(q,d))
    # For each test, compute colors from both ends independently.
    translates = {a:{x:tuple((i+j)%q for i,j in zip(x,a)) for x in allv} for a in shifts}
    assert all(len(set(v.values()))==len(allv) for v in translates.values())
    for b in shifts:
        left = {x:color(x,b,q,2*T,p) for x in allv}
        right = {tuple((i+j)%q for i,j in zip(x,b)):left[x] for x in allv}
        for a in shifts:
            for x,r in translates[a].items():
                assert (left[x]==right[r]) == (a==b)
    print(f"Band d={d}, q={q}, T={T}, tag budget {maximum}: {len(shifts)} shifts, "
          f"{len(shifts)**2*len(allv)} comparisons and all ranks passed.")

def test_syndrome():
    rng = Random(28781)
    for _ in range(2000):
        d = rng.randrange(3,48)
        q = 1<<rng.randrange(2,9)
        p = prime(max(d,q))
        n = rng.randrange(1,min(d,8)+1)
        a = tuple(rng.randrange(q) for _ in range(d))
        b = list(a)
        for i in rng.sample(range(d),n):
            b[i]=(b[i]+rng.randrange(1,q))%q
        assert color(a,a,q,n,p)[2]!=color(b,a,q,n,p)[2]
    print("2000 random tests of the power sums passed.")

def boundary():
    for j in range(1,11):
        q = 2**j
        for b in range(q):
            size=length(b,q)
            assert 0<=b-size+1<=b<=b+size-1<q
        assert sum(2**(cost(b,q)/2) for b in range(q))/q <= 4
    print("Interval endpoints and the moment estimate checked through q=1024.")

if __name__=='__main__':
    boundary()
    test_syndrome()
    for args in ((3,4,1,5),(4,4,1,8),(2,8,3,6),(3,8,1,8),(6,2,1,6)):
        test_graph(*args)
