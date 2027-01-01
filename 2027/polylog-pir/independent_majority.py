from independent_handoff import *
from itertools import combinations

def indexes(S):
    return [i for i in range(S.bit_length()) if (S>>i)&1]

def subs(S):
    t=S
    while True:
        yield t
        if not t: return
        t=(t-1)&S

@cache
def majority_coeffs(q):
    # Solve in truth-table coordinates rather than converting to ANF.
    columns={}
    for subset in range(1<<q):
        ids=indexes(subset)
        pattern=sum(1<<i for i in ids[::2])
        col=sum(1<<x for x in range(1<<q) if (x&subset)==pattern)
        data=1<<subset
        while col:
            p=col.bit_length()-1
            if p not in columns:
                columns[p]=(col,data)
                break
            a,b=columns[p]
            col^=a
            data^=b
        else:
            raise AssertionError('singular basis')
    col=sum(1<<x for x in range(1<<q) if 2*x.bit_count()>q)
    data=0
    while col:
        a,b=columns[col.bit_length()-1]
        col^=a
        data^=b
    return indexes(data)

@cache
def phi(q,d):
    layers={((1<<q)-1,(0,)*q)}
    for at in range(d):
        new=set()
        for live,words in layers:
            alive=indexes(live)
            for basis in majority_coeffs(len(alive)):
                chosen=[alive[i] for i in indexes(basis)]
                chosen_len=len(chosen)
                drop=chosen[:2*(chosen_len//2)]
                left=live - sum(1<<j for j in drop)
                if not left: continue
                required=sum(1<<j for j in chosen[::2])
                free=sum(1<<j for j in chosen[1::2])
                for optional in subs(free):
                    pick=required+optional
                    next_words=tuple(w+(((pick>>j)&1)<<at) for j,w in enumerate(words))
                    toggle(new,(left,next_words))
        layers=new
    out=set()
    for live,words in layers:
        assert sum(w.bit_count() for w in words)<=q-1+d
        toggle(out,words)
    return out

rng=Random(37)
def one(q,d,trials):
    monomials=phi(q,d)
    print('q, d, Φ terms',q,d,len(monomials),flush=True)
    first=(1<<q)-1
    for trial in range(trials):
        U,W=(3,3) if trial%3==0 else (rng.randrange(4),rng.randrange(4))
        qry=Query(U,W,2,2,max(3,d),trial,trial%2==0)
        slots=[(1,rng.randrange(2)) for _ in range(d)]
        if trial%2: slots=slots[:1]*d
        G=prod(qry.g(slot) for slot in slots)
        values=[]
        for i in range(q):
            a,b=1,rng.randrange(2)
            f,j=(0,0) if (trial+i)%3==1 else (1,rng.randrange(2))
            if (trial+i)%7==0: a,b,f,j=0,0,0,0
            e,degree=a+qry.Q*f,b+qry.Q*j
            A=qry.w((a,b))*qry.w((f,j))
            assert A==qry.w((e,degree))
            values.append((e,degree,A))

        @cache
        def correction(remaining,e,b,a):
            if not remaining: return 0
            slot=remaining[0]
            ans=0
            for j in range(min(qry.u*e,b)+1):
                ans^=qry.X(slot,e,j)*qry.w((a,b-j))*prod(qry.g(z) for z in remaining[1:])
            for r in range(1,e+1):
                for k in (0,1):
                    for j in range(min(qry.u*(r-k),b)+1):
                        if qry.X(slot,r-k,j):
                            ans^=correction(remaining[1:],e-r,b-j,a+k)
            return ans

        @cache
        def coefficients(pair,mask):
            selected=tuple(slots[j] for j in indexes(mask))
            e,b,A=values[pair]
            I=qry.direct(selected,e,b)
            Aeval=A*prod(qry.g(slot) for slot in selected)
            D=correction(selected,e,b,0)
            assert I^D==Aeval
            return I,D,Aeval
        res=0
        masks={}
        for words in monomials:
            triples=[coefficients(j,words[j]) for j in range(q)]
            res^=prod(i for i,_,_ in triples)
            # Every choice of D vs A eval is expanded independently.
            options={0}
            for j,(i,delta,good) in enumerate(triples):
                options=({x+(1<<j) for x in options} if delta else set()) | (options if good else set())
            for x in options:
                masks[x]=masks.get(x,0)^1
        for x,p in masks.items():
            if x==0: continue
            if 2*x.bit_count()<q:
                assert p==0
            else:
                res^=p
        expected=G*prod(A for e,b,A in values)
        assert res==expected
        stats['nonzero tensor checks']+=expected
        stats['tensor checks']+=1
        stats['visited maps']+=coefficients.cache_info().currsize
        for fn in (qry.direct,qry.corrected,qry.absorb,qry.tokens,qry.B,qry.RB):fn.cache_clear()
        coefficients.cache_clear()
        correction.cache_clear()
    print(stats,flush=True)

if __name__=='__main__':
    for q,d,trials in [(1,0,20),(2,4,15),(3,4,20),(4,3,20),(5,3,15),(6,2,20),(7,2,10)]:
        one(q,d,trials)
