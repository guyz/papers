"""Exercise the mask handoff, including queries where many coefficients coincide."""
from random import Random
from functools import cache
from itertools import product
from collections import Counter
from math import prod
from functools import reduce
from operator import xor

def parity(items):
    return reduce(xor,items,0)

def toggle(target, item):
    if item in target:
        target.remove(item)
    else:
        target.add(item)

def bit(x, j):
    return (x>>j)&1 if j>=0 else 0

@cache
def pwr(U, d):
    if d==0:
        return 1
    return parity(pwr(U,d-1)<<j for j in range(U.bit_length()) if bit(U,j))

stats=Counter()
class Query:
    def __init__(self,U,W,m,u,L,seed,correlated):
        self.U,self.W,self.m,self.u,self.L=U,W,m,u,L
        self.M=1<<(m*L).bit_length()
        self.Q=1<<(u*L).bit_length()
        self.seed=seed
        self.correlated=correlated

    def g(self, slot):
        return bit(pwr(self.U,slot[0]),slot[1])

    def w(self, row):
        return bit(pwr(self.W,row[0]),row[1])

    @cache
    def B(self,row,r):
        M,m=self.M,self.m
        if r==0: return 0
        if r%M==0:
            return sum(bit(self.B(row,r//M), i) << (M*i) for i in range(m*(r//M)+1))
        # Rows may be perfectly correlated. Correctness must still hold.
        group=0 if self.correlated else 100001*row[0]+row[1]
        return Random(190000003*self.seed+1009*group+r).getrandbits(m*r+1)

    @cache
    def RB(self,row,r):
        lim=self.m*r
        group=0 if self.correlated else 100001*row[0]+row[1]
        rng=Random(550000007*self.seed+3001*group+r)
        # Split P into a sum of shifted R's. Ensure all m+1 digits can be nonzero.
        rem=self.B(row,r+1)
        polys=[]
        for k in range(lim):
            low=(rem&1)+(rng.getrandbits(self.m)<<1)
            rem=(rem^low)>>1
            polys.append(low)
        assert rem<(1<<(self.m+1))
        polys.append(rem)
        return tuple(polys)

    def X(self,slot,f,j):
        return (self.g(slot) if j==0 else 0) if f==0 else bit(self.B((f,j),slot[0]),slot[1])

    def Y(self,slot,f,j):
        return self.X(slot,f,j)^self.w((f,j))*self.g(slot)

    @cache
    def tokens(self,bob,row,r,k):
        # An exit is guessed before any reductions. Keep individual terminal
        # monomials with coefficient one; other terminal paths have zero weight.
        R=self.RB(row,r)[k]
        P=bit(self.B(row,r),k)
        if bob:
            shift=self.w(row)*bit(pwr(self.U,r),k)
            R=R^(shift*self.U)
            P=P^shift
        out=set()
        for a in range(self.m+1):
            if bit(R,a): toggle(out,(a,0))
        if P:
            if bob: toggle(out,(0,1))
            else:
                for a in range(self.m):
                    if bit(self.U,a): toggle(out,(a,0))
        return out

    @cache
    def absorb(self,bob,row,slot,c,last):
        # Do not filter an intermediate old slot by its value, even when it is zero.
        m,M=self.m,self.M
        e,i=slot
        assert 1<=e<=M and 0<=i<=m*e and 0<=c<M
        out=set()
        for r in range(e*M):
            w,v=divmod(e*M-1-r,M)
            for j in range(m*v+1):
                if last and not self.g((v,j)): continue
                for l in range(m*w+1):
                    if last and not self.g((w,l)): continue
                    born=() if last else tuple(name for name in ((v,j),(w,l)) if name[0])
                    base=M*i+c-j-M*l
                    for k in range(max(0,base-M+1),min(m*r,base)+1):
                        for z,x in self.tokens(bob,row,r,k):
                            toggle(out,(born,base-k,z,x))
                            stats['nonzero token edges']+=1
        return out

    @cache
    def direct(self,slots,e,b):
        if b<0: return 0
        if not slots: return self.w((e,b))
        res=0
        for r in range(1,e+1):
            for j in range(min(self.u*r,b)+1):
                if self.Y(slots[0],r,j): res^=self.direct(slots[1:],e-r,b-j)
            for j in range(min(self.u*(r-1),b)+1):
                if self.Y(slots[0],r-1,j):
                    for t in range(min(self.u,b-j+1)):
                        if bit(self.W,t): res^=self.direct(slots[1:],e-r,b-j-t)
        return res

    @cache
    def corrected(self,slots,e,b):
        # Return a list of outputs. A missing row label denotes an unchanged slot.
        if not slots: return ()
        out=[]
        for j in range(min(b,self.u*e)+1):
            head=(((e,j) if e else None,slots[0]),)
            out.append((head+tuple((None,z) for z in slots[1:]),0,b-j))
        for r in range(1,e+1):
            for count in (0,1):
                f=r-count
                for j in range(min(b,self.u*f)+1):
                    head=(((f,j) if f else None,slots[0]),)
                    for tail,a,b1 in self.corrected(slots[1:],e-r,b-j):
                        out.append((head+tail,a+count,b1))
        return tuple(out)

    def emit(self,labels,bob,old_c,old_z,old_x,last):
        layer={((),old_c,old_z,old_x)}
        for row,slot in labels:
            nxt=set()
            for word,c,z,x in layer:
                if row is None:
                    if not last or self.g(slot):
                        toggle(nxt,(word if last else word+(slot,),c,z,x))
                else:
                    for new,c1,dz,dx in self.absorb(bob,row,slot,c,last):
                        toggle(nxt,(word+new,c1,z+dz,x+dx))
            layer=nxt
        return layer

    def run(self,slots,incoming,early=False):
        # Three incoming factors give two reductions. For the early variant
        # use F=v11(v22) times its right padding, of accuracy one.
        assert len(incoming)==3
        coords=set()
        def bob_exit(c,z,x):
            if c>=z and c-z<=x*self.m:
                stats['Bob after absorption' if x or z else 'Bob paths']+=1
                toggle(coords,(True,x,c-z))
        for bob in (False,True):
            layer={(slots,incoming,0,0,0)}
            for step in range(2):
                nxt=set()
                for G,U,c,z,x in layer:
                    assert len(U)==3-step and len(G)<=self.L
                    if not G:
                        if bob and all(map(self.w,U)): bob_exit(c,z,x)
                        continue
                    last=step==1
                    if step==0 and early:
                        assert len(G)<=2 and all(f==1 for f,j in U)
                        if bob and (all(self.Y(slot,*row) for row,slot in zip(U,G))
                                    and all(map(self.w,U[len(G):]))): bob_exit(c,z,x)
                        variants=[]
                        # Keep each proper subset of at most two prefix positions,
                        # requiring the tail positions. A shorter input is terminal.
                        for keep in product((False,True),repeat=len(G)):
                            if all(keep): continue
                            rest=tuple(row for row,k in zip(U,keep) if k)+U[len(G):]
                            labels=tuple((None if k else row,slot) for row,k,slot in zip(U,keep,G))
                            variants.append((labels,rest))
                    else:
                        (a,j),(f,l)=U[:2]
                        e,b=a+self.Q*f,j+self.Q*l
                        assert self.w((e,b))==self.w((a,j))*self.w((f,l))
                        if bob and self.direct(G,e,b) and all(map(self.w,U[2:])): bob_exit(c,z,x)
                        variants=[(labels,((power,degree),)+U[2:]) for labels,power,degree in self.corrected(G,e,b) if degree<=self.u*power]
                    for labels,rest in variants:
                        done=len(rest)==1
                        if done and bob: continue
                        for word,c1,z1,x1 in self.emit(labels,bob,c,z,x,done):
                            if done:
                                if z1==c1:
                                    stats['Alice after absorption']+=1
                                    toggle(coords,(False,*rest[0]))
                            else:
                                if z1!=c1 or x1: stats['deferred check']+=1
                                toggle(nxt,(word,rest,c1,z1,x1))
                layer=nxt
            assert not layer
        got=parity(self.g((f,j)) if bob else self.w((f,j)) for bob,f,j in coords)
        want=prod(map(self.g,slots))*prod(map(self.w,incoming))
        assert got==want, (self.__dict__,slots,incoming,early,got,want,coords)
        stats['records']+=1
        stats['ones']+=want

if __name__=='__main__':
    for seed in (1,2,3):
      for m,u,L,slots in [(1,1,4,((1,0),(1,0))), (2,2,2,((1,1),)),(2,2,2,((1,0),))]:
        for U,W in product(range(1<<m),range(1<<u)):
            Q=Query(U,W,m,u,L,seed,seed==1)
            for js in product(range(u),repeat=3):
                for early in (False,True):
                    Q.run(slots,tuple((1,j) for j in js),early)
            # Clear per-query memoization and retain only polynomial powers.
            for f in (Q.direct,Q.corrected,Q.absorb,Q.tokens,Q.B,Q.RB): f.cache_clear()
        print(m,u,L,slots,seed,stats,flush=True)
