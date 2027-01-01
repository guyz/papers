"""Regressions for Section 6.

A small push simulation uses F=product(v_ii) times the tail (accuracy 1).
The main paper uses larger, more efficient early maps. Here the goal is
to exercise prediction, parity, bypass delivery and end-of-input checks.
The independent tests cover the actual pair and grid maps.
"""
from itertools import product
from collections import Counter
from math import prod
from independent_handoff import Query, toggle, parity

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

counts = Counter()


def terminal(d, s):
    if not d:
        return 'Bob'
    if s <= 1:
        return 'Alice'
    return None


def cases():
    # With three servers and all blocks assigned to server 3, the
    # preceding insertion has d=s=0. There must be one term of value 1.
    assert terminal(0, 0) == 'Bob'
    assert terminal(0, 1) == 'Bob'
    assert terminal(1, 0) == terminal(1, 1) == 'Alice'
    assert terminal(1, 2) is None
    assert (1 ^ 1) != 1
    # A pad can emit no slots yet have a nonzero deferred coefficient.
    q = Query(0, 1, 1, 1, 3, 11, False)
    rho = next((i, 0) for i in range(1, 15) if q.B((i, 0), 1) & 1)
    r = q.M - 1
    assert q.RB(rho, r)[0] & 1
    assert (0, 0) in q.tokens(False, rho, r, 0)
    assert ((), 0, 0, 0) in q.absorb(False, rho, (1, 0), 0, False)
    print("Empty product priority and zero-slot nonzero bypass passed")


def plans(d, s):
    # Each plan predicts the second pass and (if needed) a terminal test.
    t = terminal(d, s)
    if t:
        yield t, "end", 0
        return
    assert 0 < d <= s <= 2
    yield "Bob", "direct", 0
    for keep in range((1 << d) - 1):
        for owner in ("Alice", "Bob"):
            yield owner, "correction", keep


def remainder(u, d, keep):
    return tuple(row for i, row in enumerate(u)
                 if i >= d or (keep >> i) & 1)


def deliver(q, plan, u, i, slot, c):
    # A second machine consumes one slot immediately. A successor
    # at the final terminal only needs to know whether it saw a slot.
    owner, kind, keep = plan
    if kind == "direct":
        if q.Y(slot, *u[i]):
            yield c, 0, 0, False
    elif kind == "end" or (keep >> i) & 1:
        if owner == "Alice" and q.g(slot):
            yield c, 0, 0, True
    else:
        bob = owner == "Bob"
        for born, nc, z, x in q.absorb(bob, u[i], slot, c, False):
            if bob:
                if not born:
                    yield nc, z, x, False
            elif all(map(q.g, born)):
                yield nc, z, x, bool(born)


def run(q, g, u):
    assert len(g) == 2 and len(u) == 3 and q.L >= 3
    out = set()
    if all(q.Y(slot, *row) for row, slot in zip(u, g)) and q.w(u[2]):
        toggle(out, ("Bob", 0, 0))
    for first_keep in range(3):
        rem = remainder(u, len(g), first_keep)
        # Exponent-one inputs emit at most one ordinary slot per pad.
        for promised_n in range(3):
            for plan in plans(promised_n, len(rem)):
                owner, kind, keep = plan
                bob = owner == "Bob"
                rest = rem if kind == "end" else remainder(rem, promised_n, keep)
                if kind == "direct" and not all(map(q.w, rem[promised_n:])):
                    continue
                if kind != "direct" and bob and not all(map(q.w, rest)):
                    continue
                if kind == "correction":
                    assert len(rest) <= 1
                # i, c_old, immutable promise, running c, z, x, nonempty
                states = {(0, 0, c, c, 0, 0, False) for c in range(q.M)}
                for a, name in enumerate(g):
                    nxt = set()
                    for i, c0, promise, c, z, x, seen in states:
                        if (first_keep >> a) & 1:
                            options = [((name,), c0, 0, 0)]
                        else:
                            options = q.absorb(bob, u[a], name, c0, False)
                        for born, new_c0, z0, x0 in options:
                            assert len(born) <= 1
                            if i + len(born) > promised_n:
                                counts["rejected excess"] += 1
                                continue
                            if born:
                                steps = deliver(q, plan, rem, i, born[0], c)
                            else:
                                steps = [(c, 0, 0, False)]
                            for nc, z1, x1, new in steps:
                                candidate = (i+len(born), new_c0, promise, nc,
                                             z+z0+z1, x+x0+x1, seen or new)
                                counts["merged equal pairs"] += candidate in nxt
                                toggle(nxt, candidate)
                    states = nxt
                # End marker for the first machine, even for promised_n=0.
                for i, c0, promise, c, z, x, seen in states:
                    if i != promised_n or c0 != promise:
                        counts["end marker rejections"] += 1
                        continue
                    if kind == "correction" and terminal(int(seen),len(rest)) != owner:
                        continue
                    if promise != c:
                        counts["changed running index"] += 1
                    if bob:
                        if 0 <= c-z <= q.m*x:
                            toggle(out, (owner, x, c-z))
                            counts["Bob exits"] += 1
                    elif c == z and not x:
                        toggle(out, (owner, *(rest[0] if rest else (0,0))))
                        counts["Alice exits"] += 1
    value = parity(q.g((e,j)) if who=="Bob" else q.w((e,j))
                   for who,e,j in out)
    want = prod(map(q.g,g))*prod(map(q.w,u))
    assert value == want, (q.U, q.W, g, u, out)
    counts["products"] += 1
    counts["nonzero targets"] += want


if __name__ == "__main__":
    cases()
    for old, fresh in product(range(2), range(4)):
        for seed in (2,3):
            q = Query(old, fresh, 1, 2, 3, seed, seed==2)
            for indices in product(range(2), repeat=3):
                run(q, ((1,0),(1,0)), tuple((1,i) for i in indices))
            for fn in (q.absorb,q.tokens,q.RB,q.B):
                fn.cache_clear()
    # This case forces a positive intermediate index and subsequent changes.
    q = Query(3, 3, 2, 2, 3, 10, False)
    run(q, ((1, 1), (1, 0)), ((1, 1), (1, 1), (1, 0)))
    for k in ("merged equal pairs", "changed running index",
              "end marker rejections", "rejected excess", "Alice exits",
              "Bob exits", "nonzero targets"):
        assert counts[k] > 0
    print(counts)
