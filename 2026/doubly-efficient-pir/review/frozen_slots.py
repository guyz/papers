"""Regression test for global guesses that reuse inactive slots in Lemma A.1."""
from checks_local import branches, constrained, Invalid
from collections import Counter, defaultdict

def reject_invalid(G,h,d,m):
    try:
        _, out, _ = constrained(G,h,d,m)
    except Invalid:
        return
    assert not out, G

def run():
    # The third slot is frozen in round one. A cutoff of 2 (zero-based)
    # in the second round used to be accepted by the supplementary checker.
    example=(('diff',), ('split',6,2,'A',2), ('split',2,0,'B',1),
             ('term',2), ('diff',), ('split',4,2,'S',1),
             ('split',3,3,'S',1), ('split',2,4,'A',1),
             ('term',4), ('stop',), ('lift',1), ('lift',1))
    h,d = 3,6
    m,paths = branches(h,d)
    genuine=defaultdict(list)
    for t, forms, G, hist in paths:
        genuine[G].append((t,tuple(zip(forms,hist))))
    assert example not in genuine
    reject_invalid(example,h,d,m)
    invalid=set()
    for G,expected in genuine.items():
        t,got,_=constrained(G,h,d,m)
        assert Counter((t,x) for x in got)==Counter(expected)
        frozen=[]
        for i,e in enumerate(G):
            if e[0] not in ('split','term'):
                continue
            col=2 if e[0]=='split' else 1
            for idx in frozen:
                variant=G[:i]+(e[:col]+(idx,)+e[col+1:],)+G[i+1:]
                assert variant not in genuine
                invalid.add(variant)
            if e[0]=='term' and e[1] is not None:
                frozen.append(e[1])
    assert example in invalid
    for G in invalid:
        reject_invalid(G,h,d,m)
    print(f"Frozen-slot regression h=3 D=6: {len(paths)} branches in {len(genuine)} valid records, {len(invalid)} distinct invalid records rejected")

if __name__=='__main__':
    run()
