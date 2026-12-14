#!/usr/bin/env python3
"""Referee's check of the representation claim in Lemma A.1 (histories with count constraints).

For small (h, D) the flag expansion is run with full bookkeeping. Every branch gives a global
record (the data listed under "Recording the global choices") and one local history per slot.
The script then checks, for every global record that occurs:
  * the final point is computed from the record alone,
  * the per-slot lists, generated one slot at a time from the record alone, combined under the
    count constraints (totals U, r, l at every split), give exactly the branches with that
    record, with no repetition.
It also perturbs records at random and checks that a record that does not occur yields nothing.
"""
import os, sys, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from checks import par, in_span, solve, a_coef, b_coef
from math import ceil, log2

random.seed(4242)

class Invalid(Exception):
    pass

def split_params(U):
    T = U - 1; d = -(-T // 4); a = T // 8; u = d + a; r = u + d - 1
    return T, d, a, u, r

def level(P, T):
    p = 0
    while 4 ** p * T < 8 * P * 3 ** p:
        p += 1
    return p

def canon(basis, w, p):
    """v and mu from the flag, w and p alone."""
    if p + 1 > len(basis):
        raise Invalid
    v = solve(basis[:p + 1], [0] * p + [1])
    mu = basis[p]
    if par(mu & w):
        cands = [bv for bv in basis[:p] if par(bv & w)]
        if not cands:
            raise Invalid
        mu ^= cands[0]
    return v, mu

def quotient(basis, w):
    l0 = next(i for i, bv in enumerate(basis) if par(bv & w))
    return basis[:l0] + [bv ^ (basis[l0] if par(bv & w) else 0) for bv in basis[l0 + 1:]]

def nonzero(basis, w):
    return any(par(bv & w) for bv in basis)

# ------------------------------------------------------------ the expansion with bookkeeping
def branches(h, D):
    k = h - 1
    m = 24 * h + (3 * ceil(log2(D)) if D > 1 else 0)

    def Eval(x, forms, active, deg, basis, q, P, ev, hist):
        items = [(0, tuple(forms), ev + (("stop",),), hist)]
        if deg == 0:
            return items
        return items + Diff(x, 0, forms, active, deg, basis, q, P, ev + (("diff",),), hist)

    def Diff(x, y, forms, active, deg, basis, q, P, ev, hist):
        w = x ^ y
        if not nonzero(basis, w):
            return []
        I = [i for i in active if par(forms[i] & w)]
        U = len(I)
        if U <= 1:
            frozen = I[0] if U else None
            sub = Eval(x, forms, [i for i in active if i != frozen], deg - 1,
                       quotient(basis, w), q + 1, 128 * P, ev + (("term", frozen),), hist)
            return [(z ^ (w if bit else 0), f, e2 + (("lift", bit),), h2)
                    for (z, f, e2, h2) in sub for bit in (0, 1)]
        T, d, a, u, r = split_params(U)
        p = level(P, T)
        v, mu = canon(basis, w, p)
        I0 = I[:r]; z0 = I0[-1]
        res = []
        for mask in range(1 << r):
            sel = [I0[t] for t in range(r) if mask >> t & 1]
            l = len(sel)
            h2 = tuple(hist[i] + ((int(i in I), int(i in I0), int(i in sel)),) for i in range(D))
            if l >= d and b_coef(r, d, l):
                f2 = list(forms)
                for i in sel: f2[i] = mu
                res += Diff(x, y, f2, active, deg, basis, q, P, ev + (("split", U, z0, "S", l),), h2)
            if l >= u and a_coef(r, d, l):
                f2 = list(forms)
                for i in sel: f2[i] ^= mu
                res += Diff(x, x ^ v, f2, active, deg, basis, q, P, ev + (("split", U, z0, "A", l),), h2)
                res += Diff(x ^ v, y, f2, active, deg, basis, q, P, ev + (("split", U, z0, "B", l),), h2)
        return res

    basis = [1 << i for i in range(m)]
    return m, Eval(1, [1] * D, list(range(D)), k, basis, 0, D, (), tuple(() for _ in range(D)))

# ------------------------------------------------------------ replay from the record alone
def replay(G, h, D, m):
    """Returns (final point, list of global step data). Raises Invalid for an impossible record."""
    k = h - 1
    basis = [1 << i for i in range(m)]
    x, y = 1, None
    deg, q, P = k, 0, D
    # An earlier frozen index is no longer eligible for either global role.
    # Enforce this before the local procedure skips inactive slots.
    active = set(range(D))
    stack = []; steps = []; t = None
    expect = "eval"
    for e in G:
        if e[0] == "lift":
            if expect != "lift" or not stack:
                raise Invalid
            w = stack.pop()
            if e[1]: t ^= w
            continue
        if expect == "lift":
            raise Invalid
        if e[0] == "stop":
            if expect != "eval": raise Invalid
            t = 0; expect = "lift"
        elif e[0] == "diff":
            if expect != "eval" or deg == 0: raise Invalid
            y = 0; expect = "diff"
        elif e[0] == "split":
            if expect != "diff": raise Invalid
            _, U, z0, typ, l = e
            w = x ^ y
            if not nonzero(basis, w) or U < 2: raise Invalid
            if z0 not in active or U > len(active): raise Invalid
            T, d, a, u, r = split_params(U)
            p = level(P, T)
            v, mu = canon(basis, w, p)
            if typ == "S":
                if not (d <= l <= r and b_coef(r, d, l)): raise Invalid
            else:
                if not (u <= l <= r and a_coef(r, d, l)): raise Invalid
            steps.append(("split", w, mu, typ, z0, U, r, l))
            if typ == "A": y = x ^ v
            elif typ == "B": x = x ^ v
        elif e[0] == "term":
            if expect != "diff": raise Invalid
            w = x ^ y
            if not nonzero(basis, w): raise Invalid
            if e[1] is not None:
                if e[1] not in active: raise Invalid
                active.remove(e[1])
            steps.append(("term", w, e[1]))
            stack.append(w); basis = quotient(basis, w)
            q += 1; P *= 128; deg -= 1; expect = "eval"
        else:
            raise Invalid
    if expect != "lift" or stack:
        raise Invalid
    return t, steps

def local_list(i, steps):
    """All local histories of slot i under the record: (final form, indicator vector)."""
    states = [(1, True, ())]
    for st in steps:
        nxt = []
        if st[0] == "split":
            _, w, mu, typ, z0, U, r, l = st
            for (s, act, ind) in states:
                if not act:
                    nxt.append((s, act, ind + ((0, 0, 0),))); continue
                inI = par(s & w)
                if i == z0 and not inI:
                    continue
                inI0 = inI and i <= z0
                nxt.append((s, act, ind + ((inI, int(inI0), 0),)))
                if inI0:
                    nxt.append((mu if typ == "S" else s ^ mu, act, ind + ((inI, 1, 1),)))
        else:
            _, w, frozen = st
            for (s, act, ind) in states:
                if not act:
                    nxt.append((s, act, ind)); continue
                det = par(s & w)
                if i == frozen:
                    if det: nxt.append((s, False, ind))
                elif not det:
                    nxt.append((s, act, ind))
        states = nxt
    return [(s, ind) for (s, act, ind) in states]

def constrained(G, h, D, m):
    t, steps = replay(G, h, D, m)
    lists = [local_list(i, steps) for i in range(D)]
    targets = [(st[5], st[6], st[7]) for st in steps if st[0] == "split"]
    flat = tuple(x for tg in targets for x in tg)
    partial = [((0,) * len(flat), ())]
    for L in lists:                                   # slot by slot, dropping sums that overshoot
        nxt = []
        for sums, combo in partial:
            for item in L:
                add = tuple(x for tri in item[1] for x in tri)
                ns = tuple(a + b for a, b in zip(sums, add))
                if all(a <= b for a, b in zip(ns, flat)):
                    nxt.append((ns, combo + (item,)))
        partial = nxt
    out = [combo for sums, combo in partial if sums == flat]
    return t, out, max((len(L) for L in lists), default=0)

def perturb(G, D):
    G = list(G)
    idx = [i for i, e in enumerate(G) if e[0] in ("split", "term", "lift")]
    if not idx:
        return tuple(G)
    i = random.choice(idx); e = G[i]
    if e[0] == "split":
        _, U, z0, typ, l = e
        c = random.randrange(4)
        if c == 0: U = random.randrange(2, D + 1)
        elif c == 1: z0 = random.randrange(D)
        elif c == 2: typ = random.choice("SAB")
        else: l = random.randrange(0, D + 1)
        G[i] = ("split", U, z0, typ, l)
    elif e[0] == "term":
        G[i] = ("term", random.choice([None] + list(range(D))))
    else:
        G[i] = ("lift", 1 - e[1])
    return tuple(G)

def run():
    for h, D in [(2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (2, 9), (3, 2), (3, 3), (3, 4), (3, 5), (4, 3)]:
        m, br = branches(h, D)
        byG = {}
        for (t, forms, G, hist) in br:
            byG.setdefault(G, []).append((t, tuple(zip(forms, hist))))
        maxloc = 0
        for G, lst in byG.items():
            t, out, ml = constrained(G, h, D, m)
            maxloc = max(maxloc, ml)
            assert all(tt == t for tt, _ in lst), "final point must depend on the record alone"
            actual = sorted(x for _, x in lst)
            assert len(set(actual)) == len(actual), "a branch occurs twice"
            assert sorted(out) == actual, ("local description differs", h, D, G)
        spurious = tried = 0
        Gs = list(byG)
        for _ in range(3000):
            G2 = perturb(random.choice(Gs), D)
            if G2 in byG:
                continue
            tried += 1
            try:
                _, out, _ = constrained(G2, h, D, m)
            except Invalid:
                continue
            spurious += len(out)
        assert spurious == 0
        shared = sum(1 for lst in byG.values() if len(lst) > 1)
        print(f"  h={h} D={D} m={m}: {len(br)} branches, {len(byG)} records ({shared} with several branches), "
              f"longest slot list {maxloc}; "
              f"local descriptions reproduce every record; {tried} perturbed records give nothing")
    print("LOCAL DESCRIPTION CHECKS PASSED")

if __name__ == "__main__":
    run()
