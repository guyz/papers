"""Exercise the thin matrix circuits with several independent GF(2) lanes.

The finite tests vary the weights to keep the alphabet small while testing
both binary outer dimensions and the affine restriction. The asymptotic
choice of weights is checked separately by integer arithmetic.
"""
from itertools import combinations, product
from random import Random
from math import comb
from operator import xor
from functools import reduce

if not __debug__:
    raise RuntimeError("Run without -O")
rng = Random(20270101)
lanes = 64

# Each tuple lists the input symbols contributing to a particular output.
# The order of output symbols is 0,1,2,3,4.
A = ((0,), (0, 1), (0, 2), (0, 3), (0, 4))
B = ((2, 3), (2, 0), (3,), (2, 1), (3, 1))
C = ((0, 1), (0,), (0, 2), (1,), (1, 2))
def parity(values):
    return reduce(xor, values, 0)

def image(rows, i):
    return sum(((r & i).bit_count() & 1) << j for j, r in enumerate(rows))

def independent(rows, space):
    codes = [image(rows, x) for x in space]
    return len(set(codes)) == 1 << len(rows)

def choose(d, h, sets, spaces):
    rows = []
    left = list(sets)
    for j in range(h):
        def retained(r):
            return [s for s in left if independent(rows + [r], spaces[s])]
        kept, row = max((len(retained(r)), r) for r in range(1 << d))
        left = retained(row)
        rows.append(row)
    assert len(left) * 4 >= len(sets)
    return rows, left

def transpose(mapping):
    return tuple(tuple(j for j, ids in enumerate(mapping) if i in ids)
                 for i in range(1 + max(max(ids) for ids in mapping)))

def apply(table, mapping, d, m, reverse=False):
    # Transform one mode at a time. Compare each intermediate support
    # count against the exact high-weight tail in the proof.
    size = sum(comb(d, i)*4**i for i in range(m,d+1))
    mat = transpose(mapping) if reverse else mapping
    adj = transpose(mat)
    for axis in (reversed(range(d)) if reverse else range(d)):
        out = {}
        for name, val in table.items():
            for j in adj[name[axis]]:
                nxt = name[:axis]+(j,)+name[axis+1:]
                length = axis if reverse else axis + 1
                capacity = sum(x!=0 for x in nxt[:length]) + d-length
                if mapping == A:
                    capacity = sum(x!=0 for x in nxt)
                if capacity >= m:
                    out[nxt] = out.get(nxt,0) ^ val
        assert len(out) <= size
        table = out
    return table

def contraction(first, second, third_mapping, embedding, d, m, shape):
    wire = {s: value & second[s] for s,value in first.items() if s in second}
    out = apply(wire,third_mapping,d,m,reverse=True)
    answer = [[0]*shape[1] for i in range(shape[0])]
    for key,(i,j) in embedding.items():
        answer[i][j] ^= out.get(key,0)
    return answer

def bits(index, positions):
    return sum(((index >> a)&1)<<b for a,b in enumerate(positions))

def instance(d,m):
    w=(d-m)//2
    spaces, affine={}, {}
    for s in combinations(range(d),m):
        spaces[s]=[bits(i,s) for i in range(1<<m)]
        rest=[v for v in range(d) if v not in s]
        affine[s]=[sum(1<<rest[2*j+((k>>j)&1)] for j in range(w)) for k in range(1<<w)]
    H, seats = choose(d,m,spaces,spaces)
    G, seated = choose(d,w,seats,affine)
    mids=[(s,j) for s in seated for j in range(1<<m)]
    # Keep a power of two, with at least as many columns as guaranteed.
    I,J,K=1<<m,1<<(len(mids).bit_length()-1),1<<w
    assert J >= (1<<m)*comb(d,m)/32
    embA,embB,embC={},{},{}
    for num,(s,t) in enumerate(mids[:J]):
        mid={v:1+((t>>j)&1) for j,v in enumerate(s)}
        for i in spaces[s]:
            key=tuple(mid[j]+2*((i>>j)&1) if j in s else 0 for j in range(d))
            embA[key]=(image(H,i),num)
        for k in affine[s]:
            key=tuple(mid[j]+1 if j in s else (k>>j)&1 for j in range(d))
            embB[key]=(num,image(G,k))
    for seq in product(range(3),repeat=d):
        if seq.count(2)==w:
            i=sum((v==1)<<j for j,v in enumerate(seq))
            k=sum((v==2)<<j for j,v in enumerate(seq))
            embC[seq]=(image(G,k),image(H,i))
    assert len(embA)==len(set(embA.values()))==I*J
    assert len(embB)==len(set(embB.values()))==J*K
    def random_matrix(a,b):
        return [[rng.getrandbits(lanes) for _ in range(b)] for _ in range(a)]
    X,Y,Z=random_matrix(I,J), random_matrix(J,K), random_matrix(K,I)
    def transformed(matrix,mapping,embed):
        return apply({key:matrix[i][j] for key,(i,j) in embed.items()},mapping,d,m)
    L=transformed(X,A,embA)
    Q=transformed(Y,B,embB)
    R=transformed(Z,C,embC)
    xy=contraction(L,Q,C,embC,d,m,(K,I))
    yz=contraction(Q,R,A,embA,d,m,(I,J))
    zx=contraction(R,L,B,embB,d,m,(J,K))
    for i,j in product(range(I),range(J)):
        assert yz[i][j]==parity(Y[j][k]&Z[k][i] for k in range(K))
    for j,k in product(range(J),range(K)):
        assert zx[j][k]==parity(Z[k][i]&X[i][j] for i in range(I))
    for k,i in product(range(K),range(I)):
        assert xy[k][i]==parity(X[i][j]&Y[j][k] for j in range(J))
    # Every label can have a different response destination.
    labels=[rng.randrange(3) for k in range(K)]
    for target in range(3):
        assert parity(xy[k][i]&Z[k][i] for k,i in product(range(K),range(I))
                      if labels[k]==target)==parity(
            X[i][j]&Y[j][k]&Z[k][i] for i,j,k in product(range(I),range(J),range(K))
            if labels[k]==target)
    print("modes, weights, dense dimensions",d,m,w,(I,J,K),flush=True)
    return lanes*(I*J+J*K+K*I)

def sizes():
    for d in range(12,501):
        m=(5*d+5)//6
        tail=sum(comb(d,i)*4**i for i in range(m,d+1))
        assert tail<=5*comb(d,m)*4**m
        assert 3**d<=tail
        assert m+(comb(d,m).bit_length()-1)-4<=2*d
    for l in range(250,100000):
        d=l//4
        m=(5*d+5)//6
        assert 100*((d-m)//2)>=l
    print("Tail and width bounds passed")

if __name__=="__main__":
    cases=[(3,1),(4,2),(5,1),(5,3),(6,2),(6,4),(7,3),(7,5),(7,6)]
    print("Scalar output comparisons across all three orientations",
          sum(instance(d,m) for d,m in cases))
    sizes()
