"""Check the ordered one-mask identity on both sides of the prescribed cut.

Use one bit of a Python integer per assignment to the incoming positions
and old packet values. For each fixed exterior assignment, the left and
right sides are functions of disjoint sets of packet variables.
"""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

rng = Random(176011)
counts = Counter()


def factors(packet, e):
    """Enumerate packet labels in the padded first difference."""
    width = 2 * e + 1
    for k in (e + 1, e):
        if k == 0:
            continue
        for total in range(k, 2 * k):
            if comb(total - 1, k - 1) % 2 == 0:
                continue
            for positions in combinations(range(2 * k - 1), total):
                yield tuple(packet if i in positions else None for i in range(width))


def words(d, h, s):
    for exps in product(range(h), repeat=d):
        if sum(exps) >= h:
            continue
        for intervals in product(*(factors(j, e) for j, e in enumerate(exps))):
            slots = sum(intervals, ())
            assert len(slots) <= s
            yield slots + (None,) * (s - len(slots))


def truth(i, n):
    """An alternating bit pattern encoding the i-th variable."""
    width = 1 << i
    mask = (1 << width) - 1
    return (mask << width) * (((1 << (1 << n)) - 1) // ((1 << (2 * width)) - 1))


def ordered_transfer(d, h, cut, tied):
    s = 4 * h
    n = d + s
    full = (1 << (1 << n)) - 1
    old = [truth(i, n) for i in range(d)]
    incoming = [truth(d + (i // 2 if tied else i), n) for i in range(s)]
    # Equal names see the same pad. Each packet's pad can vary arbitrarily
    # with its old packet index, independently of the incoming bit value.
    pads = {}
    for i in range(s):
        for j in range(d):
            key = (i // 2 if tied else i, j)
            if key not in pads:
                pads[key] = rng.choice([0, full, old[j], full ^ old[j]])
    want = full
    for val in old + incoming:
        want &= val

    got = 0
    for word in words(d, h, s):
        taken = [(i, j) for i, j in enumerate(word) if j is not None]
        packets = [j for _, j in taken]
        assert packets == sorted(packets)
        left = right = exterior = full
        for i, j in enumerate(word):
            if j is None:
                exterior &= incoming[i]
                continue
            pad = pads[i // 2 if tied else i, j]
            shifted = pad ^ (incoming[i] & old[j])
            if j < cut:
                left &= shifted
            else:
                right &= shifted
        got ^= left & exterior & right
        counts["successful terms"] += 1

        # A selected raw pad drops its incoming position. Every other
        # selected position contributes its packet and one incoming bit.
        for missing in range(h, len(taken) + 1):
            for dropped in combinations(taken, missing):
                left = right = full
                residual = exterior
                for i, j in taken:
                    if (i, j) in dropped:
                        value = pads[i // 2 if tied else i, j]
                    else:
                        value = old[j]
                        residual &= incoming[i]
                    if j < cut:
                        left &= value
                    else:
                        right &= value
                got ^= left & residual & right
                counts["correction terms"] += 1
    assert want == got
    counts["assignment lanes"] += 1 << n
    counts["ordered expansions"] += 1


if __name__ == "__main__":
    for d in range(2, 5):
        for h in (2, 3):
            for cut in range(1, d):
                for tied in [False, True]:
                    ordered_transfer(d, h, cut, tied)
    for item, count in sorted(counts.items()):
        print(item, count)
