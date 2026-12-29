"""One group element from each of three servers.

Exhaustive algebra tests and a coefficient-level implementation. The RNG used
for tests is deterministic. Use fresh, independent uniform bits and trits in
the mathematical protocol.
"""
from itertools import product,combinations
from random import Random

# Three arrays of shape 8 x 3. A column of each response uses a cyclic shift.
C = [
    [(1,1,0),(0,0,0),(0,0,0),(0,0,1),(-1,0,0),(0,1,0),(1,0,1),(1,0,0)],
    [(0,-1,-1),(0,0,1),(1,1,0),(-1,0,0),(0,0,0),(0,1,0),(0,-1,0),(0,0,0)],
    [(0,0,0),(-1,0,0),(0,-1,-1),(0,0,0),(0,0,1),(-1,0,-1),(0,-1,0),(0,0,-1)]
]

# The leaf permutations in Su's table (page 2).
P = [list(range(16)), [14,15,12,13,8,9,11,10,2,3,0,1,4,5,7,6],
     [0,1,2,3,6,7,5,4,14,15,13,12,8,9,10,11]]
BITS = (0,1)
TRITS = (0,1,2)


def z(h,v,w):
    return 4*h + 2*w + (v ^ w)


def shift(t,h,v,w,a):
    if t == 1:
        return h^a, v^a, w^(a & (1 ^ (h & v)))
    if t == 2:
        return h, v^a, w^(a & h & (1 ^ v))
    return h,v,w


def pair_state(h,v,w):
    # Two sibling pairs, one in each quarter of the same half.
    return 4*h+w, 4*h+2+(v^w)



def active(y_at_target):
    # Column 1 is the only column without a guaranteed unit.
    return int(y_at_target==1)


def server_coefficient(t,left,right,y):
    return C[t][z(*left)][y] - C[t][z(*right)][(y+1)%3]


def decode_sign(seed,y_at_target):
    k=active(y_at_target)
    a=sum(C[t][z(*seed[k])][(y_at_target+k)%3] for t in TRITS)
    return -a if k else a


def verify_tables():
    states=list(product(BITS,repeat=3))
    for t in TRITS:
        for s in states:
            u=pair_state(*s)
            after=tuple(sorted(P[t].index(2*j)//2 for j in u))
            assert pair_state(*shift(t,*s,1))==after
    D=[[sum(C[t][x][y] for t in TRITS) for y in TRITS]for x in range(8)]
    assert all(abs(r[0])==abs(r[2])==1 for r in D)
    for s,y,a,b in product(states,TRITS,BITS,BITS):
        got=sum(C[t][z(*shift(t,*s,a))][(y+t*b)%3]for t in TRITS)
        assert got==(0 if a or b else D[z(*s)][y])
    non=target=0
    for l,r,y,yt,a,b in product(states,states,TRITS,TRITS,BITS,BITS):
        if a==b==0 and y!=yt:continue
        k=active(yt)
        ans=sum(server_coefficient(t,shift(t,*l,a if k==0 else 1),
                                  shift(t,*r,a if k==1 else 1),(y+t*b)%3) for t in TRITS)
        if a or b:
            non+=1
            assert ans==0
        else:
            target+=1
            assert ans==decode_sign((l,r),yt) and abs(ans)==1
    print('Base table 96 cases. Combined nontarget cases',non,'target cases',target)
    vals=set(server_coefficient(t,l,r,y)for t,l,r,y in product(TRITS,states,states,TRITS))
    print('Individual signed multiplicities',sorted(vals))


def exhaustive_privacy():
    # Full function spaces on two rows. Each mask is encoded by its values.
    states=list(product(BITS,repeat=3))
    single=list(product(states,states,TRITS))
    for target in range(2):
        views=[set() for _ in TRITS]
        for seed in product(single,repeat=2):
            l,r,yt=seed[target]
            k=active(yt)
            out=[0,0]
            for t in TRITS:
                local=[]
                for i,(x,u,y) in enumerate(seed):
                    a=b=int(i!=target)
                    triple=(shift(t,*x,a if k==0 else 1),shift(t,*u,a if k==1 else 1),(y+t*b)%3)
                    local.append(triple)
                    out[i]+=server_coefficient(t,*triple)
                views[t].add(tuple(local))
            assert out[target]==decode_sign((l,r),yt) and out[1-target]==0
        assert all(len(view)==len(single)**2 for view in views)
    print('Every server sees each of',len(single)**2,'queries once for each target on two rows.')


def add(x,y,p=2):
    assert len(x)==len(y)
    return [(a+b)%p for a,b in zip(x,y)]


def dot(x,y,p=2):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))%p


def cube(x,y,z):
    return [a*b*c for a in x for b in y for c in z]


def plus_or_inverse(t,state,a,unit,inverse=False):
    h,v,w=state
    h1=add(h,a) if t==1 else h
    v1=add(v,a) if t else v
    left,right=(h1,v1) if inverse else (h,v)
    if t==1:
        w=add(w,add(cube(a,unit,unit),cube(a,left,right)))
    if t==2:
        w=add(w,cube(a,left,add(unit,right)))
    return h1,v1,w


class Subsets:
    """Su's inclusion controls, deliberately retaining redundant coefficients."""
    def __init__(self,labels,d,base2=2,base3=3):
        assert all(len(v)==base2*base3-1 for v in labels)
        def incidence(r):
            cols=[set()]+list(map(set,combinations(range(1,d+1),r)))
            return [[int(u<=v) for u in cols]for v in labels]
        self.F,self.G=incidence(base2-1),incidence(base3-1)
        self.triples=[cube(x,x,x) for x in self.F]
        self.p,self.q=len(self.F[0]),len(self.G[0])
        self.unit=[1]+[0]*(self.p-1)

    def random_seed(self,rng):
        def binary():
            return tuple([rng.randrange(2) for _ in range(n)]for n in (self.p,self.p,self.p**3))
        return binary(),binary(),[rng.randrange(3) for _ in range(self.q)]

    def at(self,seed,i):
        x,u,y=seed
        def evaluate(s):
            return dot(s[0],self.F[i]),dot(s[1],self.F[i]),dot(s[2],self.triples[i])
        return evaluate(x),evaluate(u),dot(y,self.G[i],3)

    def query(self,t,seed,target,inverse=False):
        x,u,y=seed
        a=self.F[target]
        b=[1]+[(-v)%3 for v in self.G[target][1:]]
        y1=add(y,[(-t if inverse else t)*v for v in b],3)
        k=active(dot(y1 if inverse else y,self.G[target],3))
        return (plus_or_inverse(t,x,a if k==0 else self.unit,self.unit,inverse),
                plus_or_inverse(t,u,a if k==1 else self.unit,self.unit,inverse),y1)

    def answer(self,t,q,data):
        return sum(server_coefficient(t,*self.at(q,i))*x for i,x in enumerate(data))


def full_tests():
    system=Subsets([set(map(int,s)) for s in ('12345','12678','12367','12346')],8)
    rng=Random(2912)
    tested=0
    for j in range(4):
        for _ in range(128):
            seed=system.random_seed(rng)
            left,right,yt=system.at(seed,j)
            sign=decode_sign((left,right),yt)
            data=[rng.randrange(-10**16,10**16)for _ in range(4)]
            answers=[]
            for t in TRITS:
                q=system.query(t,seed,j)
                assert system.query(t,q,j,True)==seed
                answers.append(system.answer(t,q,data))
            assert sign*sum(answers)==data[j]
            for modulus in (2,3,4,5,6,8,30,2**64):
                assert sign*sum(a%modulus for a in answers)%modulus==data[j]%modulus
            tested+=1
    print('Integer end-to-end trials',tested,'reductions modulo small or composite orders',8*tested,
          'inversions',3*tested)


if __name__=='__main__':
    verify_tables()
    exhaustive_privacy()
    full_tests()
