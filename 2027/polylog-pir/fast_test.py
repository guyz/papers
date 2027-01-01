"""Tests of simultaneous removal, sparse packing, and decoding tags."""
from collections import Counter
from itertools import product
from random import Random
from check import parity, mul, prod, bit, powlist, ones
from independent_handoff import Query
from independent_majority import majority_coeffs

if not __debug__:
    raise RuntimeError("Run without -O")
rng = Random(736)
stats=Counter()

def expanded(query, rho, slot, R0):
    m,M,U=query.m,query.M,query.U
    e,i=slot
    up=powlist(U,M)
    terms={}
    for r in range(e*M):
        w,v=divmod(e*M-1-r,M)
        for k,poly in enumerate(query.RB(rho,r)):
            S=poly ^ (U*bit(query.B(rho,r),k))
            for j,l in product(ones(up[v]),ones(up[w])):
                delta=k+j+M*l-M*i
                if delta>=-R0:
                    terms[delta]=terms.get(delta,0)^S
    return {d:p for d,p in terms.items() if p}

def batch(m,L,seed):
    T=m*L
    R=T+m
    q=Query(rng.getrandbits(m),1,m,1,L,seed,seed%2==1)
    q.M=1<<(T+L*R).bit_length()
    entries=[]
    for row in [(1,0),(2,1)]:
        for e,i in [(1,0),(1,m),(2,m),(2,2*m)]:
            terms=expanded(q,row,(e,i),R)
            mask=bit(q.B(row,e),i)
            F=parity(s<<(d+R) for d,s in terms.items())
            assert bit(F,R)==mask
            for j in ones(F):
                assert j-R==0 or j-R>=q.M or -R<=j-R<-T
                stats["negative tail"]+=j-R<-T
            entries.append((terms,F,mask))
    for ell in range(L+1):
        for seq in product(entries,repeat=ell):
            H=rng.getrandbits(m*(L-ell)+1)
            poly=mul(H,prod(s[1] for s in seq))
            expected=H*int(all(s[2] for s in seq))
            assert ((poly>>(ell*R))&((1<<(T+1))-1))==expected
            choices={0:H}
            for terms,F,mask in seq:
                updated={}
                for j,old in choices.items():
                    for d,S in terms.items():
                        updated[j+d]=updated.get(j+d,0)^mul(S,old)
                choices={j:p for j,p in updated.items() if p}
            for c in range(T+1):
                value=parity(bit(P,c-d) for d,P in choices.items() if 0<=c-d<=T)
                assert value==bit(expected,c)
                stats["checked coefficients"]+=1
            stats["batch"]+=1
    for fn in (q.RB,q.B):
        fn.cache_clear()

def majority():
    for r in range(1,12):
        coeffs=majority_coeffs(r)
        assert [s for s in coeffs if s.bit_count()<2]==[1<<((r-1)//2)]
        stats["majority sizes"]+=1

def endpoint():
    wrong=0
    for x,y,g in product(range(2),repeat=3):
        distinct={(1,2,1,1,0):g,(1,3,1,1,0):g}
        answer=parity(value*{2:x,3:y}[key[1]] for key,value in distinct.items())
        assert answer == g*(x^y)
        wrong+=answer!=((g^g)*x)
    assert wrong==2
    stats["untagged failures reproduced"]=wrong

def pack_deferred():
    for _ in range(400):
        b=rng.randint(1,5)
        w=rng.randint(2*b,20)
        k=w//b
        t=rng.randint(1,400)
        positions=[i for i in range(t) if rng.random()<.18]
        packs=[]
        for lo in range(0,t,w):
            pos=[i for i in positions if lo<=i<lo+w]
            packs.extend(pos[i:i+k] for i in range(0,len(pos),k))
        assert [i for pack in packs for i in pack]==positions
        assert len(packs)*k<=((t+w-1)//w)*k+len(positions)
        assert all(len(pack)*b<=w and pack[-1]//w==pack[0]//w for pack in packs)
        stats["packed subsequences"]+=1

if __name__=="__main__":
    for m,L in [(1,2),(2,2),(1,3),(2,3)]:
        for i in range(3):
            batch(m,L,i+1)
    assert stats["negative tail"]
    majority()
    endpoint()
    pack_deferred()
    print(dict(stats))
