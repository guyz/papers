"""An independent two-round wire-level challenge to the 2017 candidate.
Use Python 3.10+ with assertions enabled. No imports from earlier tests.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod, lcm

if not __debug__:
    raise RuntimeError("Run without -O")

A = ["11110", "01011", "11111", "00101", "10001"]
B = ["11000", "10001", "10010", "00111", "01010"]
G = [-3, 0, 5, 0, -2]
K = [[-4,26,-24,-4,6], [-8,22,-28,12,2], [0]*5, [58,-27,-22,48,-57], [-2,-7,-2,8,3]]
T = range(5)
bits = (0,1)
hazards = ((1,F(1,11)), (2,F(10,121)), (3,F(100,121)))
# Each visible slot has a sender ciphertext / tag and receiver pad / two tags.
slots = list(product(bits, repeat=5))
packages = list(product(slots, repeat=2))


def masses(x,y):
    p = [F(A[x].count(str(i)),5) for i in bits]
    q = [F(sum(int(B[z][y])==i for z in T),5) for i in bits]
    col = [[F(1,5) + (2*v-1)*G[w]*int(y!=2)/(200*q[v])
            for w in T] for v in bits]
    row = [[F(11,50) - F(int(z==x),10) - (2*u-1)*K[x][z]/(1000*p[u])
            for z in T] if p[u] else None for u in bits]
    for law in col+row:
        assert law is None or (sum(law)==1 and min(law)>=0)
    J = [[q[v]*sum(col[v][w] for w in T if int(A[x][w])==u)
          for v in bits] for u in bits]
    assert list(map(sum,J)) == p and list(map(sum,zip(*J))) == q
    return p,q,col,row,J


def real_schedules(x,y,m):
    p,q,_,_,J = m
    out = Counter()
    for k,hazard in hazards:
        for pairs in product(list(product(bits,repeat=2)),repeat=k-1):
            for a0,last in product(bits,repeat=2):
                w = hazard * p[a0] * q[last] * prod(J[u][v] for u,v in pairs)
                if not w: continue
                alice = (a0,)+tuple(u for u,v in pairs)+(int(A[x][y]),)*(3-k)
                bob = tuple(v for u,v in pairs)+(last,)+(int(B[x][y]),)*(3-k)
                out[alice,bob] += w
    assert sum(out.values())==1
    return out


def local_schedules(alice,x,y,m):
    p,q,col,row,_ = m
    out = Counter()
    for k,hazard in hazards:
        for hist in product(bits,repeat=k):
            w = hazard * prod((p if alice else q)[u] for u in hist)
            if not w: continue
            answer = int((A if alice else B)[x][y])
            out[k,hist+(answer,)*(3-k)] += w
    assert sum(out.values())==1
    return out


def ideal_ones(alice,x,y,m,k,obs,sent):
    # sent = -1 indicates preparation blocked, otherwise count valid releases.
    p,q,col,row,_ = m
    if sent == -1: return (q if alice else p)[1]
    if alice:
        if k <= min(2,sent+1): return int(B[x][y])
        if sent == 2: return q[1]
        return sum(row[obs[sent+1]][z] for z in T if int(B[z][y]))
    if k <= sent: return int(A[x][y])
    if sent == 0: return p[1]
    return sum(col[obs[sent-1]][w] for w in T if int(A[x][w]))


def policy(alice,pkg,obs):
    # The simulated adversary can examine all future keys at initialization.
    # Feed in only currently visible labels. Both games reject altered releases.
    state = obs[0]+sum((n+1)*v for n,v in enumerate(pkg[0]+pkg[1]))
    messages = [obs[0]]
    if state%11==0: return (obs[0],"block"),-1
    for i,(c,t,mask,t0,t1) in enumerate(pkg):
        if alice:
            enc = obs[i+1]^mask
            tag = (t0,t1)[enc]
            messages.append(("in",enc,tag))
            state = state*3 + 2*enc + tag
        action = (state+2*c+t+i)%9
        out = (None, ("short",c), (c,1-t), (1-c,t))[action] if action<4 else (c,t)
        messages.append(("out",out))
        if out!=(c,t): return tuple(messages),i
        if not alice:
            enc = obs[i+1]^mask
            tag = (t0,t1)[enc]
            messages.append(("in",enc,tag))
            state = state*7 + 2*enc + tag
        state += 5
    return tuple(messages),2


def check_views():
    entries = 0
    checked = 0
    paths = Counter()
    for x,y in product(T,repeat=2):
        m = masses(x,y)
        schedules = real_schedules(x,y,m)
        for alice in (False,True):
            local = local_schedules(alice,x,y,m)
            # Precompute exact masses for all possible decisions, independently
            # in the two worlds. Keep the corrupt backup and raw message transcript.
            real,ideal = [],[]
            for (a,b),w in schedules.items():
                obs,hon = (a,b) if alice else (b,a)
                first = (m[1] if alice else m[0])[1]
                real.append((obs,w,[w*first]+[w*z for z in hon]))
            for (k,obs),w in local.items():
                ideal.append((obs,w,[w*ideal_ones(alice,x,y,m,k,obs,s) for s in range(-1,3)]))
            den = lcm(*(v.denominator for _,w,ws in real+ideal for v in [w]+ws))
            def scale(rows):
                return [(obs,int(w*den),[int(v*den) for v in ws]) for obs,w,ws in rows]
            real,ideal = scale(real),scale(ideal)
            for pkg in packages:
                decisions = {obs:policy(alice,pkg,obs) for obs in product(bits,repeat=3)}
                def project(rows):
                    law = Counter()
                    for obs,w,ws in rows:
                        transcript,sent = decisions[obs]
                        mass = ws[sent+1]
                        law[transcript,1]+=mass
                        law[transcript,0]+=w-mass
                    return law
                real_law = project(real)
                ideal_law = project(ideal)
                assert real_law == ideal_law, (x,y,alice,pkg)
                assert sum(real_law.values())==den and min(real_law.values())>=0
                entries += sum(v>0 for v in real_law.values())
                checked += 1
                paths.update((alice,s) for _,s in decisions.values())
    assert set(paths)==set(product((False,True),range(-1,3)))
    print(checked,'conditional package laws agree,',entries,'positive joint transcript/output masses.')


def check_tags():
    # Conditional on a sender's view and actual bit, each other tag is fresh.
    for z in bits:
        for c,t,guess in product(bits,repeat=3):
            candidates=[]
            for pad,t0,t1 in product(bits,repeat=3):
                if z^pad==c and (t0,t1)[c]==t:
                    candidates.append((t0,t1)[1-c])
            assert sorted(candidates)==[0,1] and candidates.count(guess)==1
    print('A changed ciphertext succeeds with probability 1/2 for a one-bit tag.')


def mutations():
    p,q,col,_,J = masses(0,0)
    # Accept A1, observe (B0,B1)=(1,0), then reject A2.
    # B1=0 excludes a first-round special release on this input.
    real = (1-hazards[0][1])*J[1][1]*q[0]
    wrong = (1-hazards[0][1])*q[1]*q[0]*sum(col[0][w] for w in T if int(A[0][w]))
    gaps = (real-wrong,(1-p[1])/11,(1-q[1])/11)
    assert gaps == (F(1,110),F(1,55),F(2,55))
    print('Detected latest-label, early-submission and uniform-substitute errors.',
          'Event gaps',', '.join(map(str,gaps)))


if __name__=='__main__':
    check_tags()
    mutations()
    check_views()
