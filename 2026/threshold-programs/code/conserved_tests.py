"""Simulate layer updates with ordinary conserved transfers only."""
import random

def run():
    rng = random.Random(189126)
    n = steps = positives = negatives = 0
    for _ in range(1000):
        s = rng.randrange(1,41)
        P = 8**s
        val = [8**(s-1-j) for j in range(s)]
        def encode(inp):
            return sum(x * y for x, y in zip(inp, val))
        cnt = [rng.randrange(3) for _ in range(s)]
        bal = [encode(cnt), 0, 8*P*P-encode(cnt)]
        def move(i,j,c):
            nonlocal steps
            steps += 1
            assert c>0
            ok = bal[i]>=c
            if ok:
                bal[i]-=c
                bal[j]+=c
            assert min(bal)>=0 and sum(bal)==8*P*P
            return ok
        for l in range(rng.randrange(2,25)):
            qs = [rng.randrange(1,3) for _ in range(s)]
            yes = [count >= q for count,q in zip(cnt,qs)]
            inputs = [[rng.randrange(s) for _ in range(rng.randrange(3))] for j in range(s)]
            cnt = [sum(yes[i] for i in ws) for ws in inputs]
            wire = [0]*s
            for j,ws in enumerate(inputs):
                for i in ws:
                    wire[i]+=val[j]
            for i in range(s):
                n+=1
                D = val[i]*(P if l%2 else 1)
                F = D*qs[i]
                A = wire[i]*(1 if l%2 else P)
                if l%2 == 0:
                    if A:
                        assert move(2,0,A-F)
                        bit=move(0,1,A)
                        assert move(0,2,A-F) != bit
                    else:
                        bit=move(0,2,F)
                    move(0,2,D)
                else:
                    bit=move(1,0,F)
                    assert move(0,2,F-A) == bit
                    move(1,2,D)
                assert bit==yes[i]
                positives+=int(bit)
                negatives+=int(not bit)
            assert bal[l%2]==0
            assert bal[1-l%2]==encode(cnt)*(1 if l%2 else P)
    print('Conserved transfers:', steps, 'gates:', n, 'accepted:', positives, 'declined:', negatives)

if __name__=='__main__': run()
