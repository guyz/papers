"""Test the alternating segment factorization on small interleaved weighted machines."""
from collections import Counter
from functools import cache
from itertools import combinations

H = 6
SIZE = 1 << H
ALL = (1 << SIZE) - 1
BITS = [0] + [sum(((z >> j) & 1) << z for z in range(SIZE)) for j in range(H)]
# Current label zero denotes a stream which has yet to read its first position.
CASES = [((1, 1, 4, 6), (2, 3, 3, 5)), ((2, 2, 5), (1, 3, 4, 4, 6)),
         ((2, 3, 5, 5), (2, 4, 5, 6)), ((), (1, 2, 4, 4)), ((), ())]


def permitted_skips(stream, pos):
    return pos == 0 or (pos == 1 and stream == 1)


@cache
def fix_zero(table, label):
    m = 1 << (label - 1)
    return sum(((table >> (z & ~m)) & 1) << z for z in range(SIZE))


def check(streams):
    def step_bit(val, source, bit):
        return ((2 * val + 1 + source + bit) % 3, bool(val != 2 or bit == source))

    # Direct recursion does not use checkpoints, current labels or a factorization.
    @cache
    def direct(z, i, j, val):
        if (i, j) == tuple(map(len, streams)):
            return int(val != 1)
        total = 0
        for s, pos in enumerate((i, j)):
            if pos == len(streams[s]):
                continue
            label = streams[s][pos]
            a, b = i + (s == 0), j + (s == 1)
            if permitted_skips(s, pos):
                total ^= direct(z, a, b, val)
            next_val, valid = step_bit(val, s, (z >> (label - 1)) & 1)
            if valid:
                total ^= direct(z, a, b, next_val)
        return total

    @cache
    def segment(i, j, val, left, right, pending):
        # Each result is the weighted sum over a whole segment, represented by a truth table.
        # The pending read starts the NEXT segment if the current label must change.
        labels = (left, right)
        sums = Counter()
        if (i, j) == tuple(map(len, streams)):
            assert pending == -1
            if val != 1:
                sums[None] = ALL
        for s, pos in enumerate((i, j)):
            if pos == len(streams[s]) or pending not in (-1, s):
                continue
            label = streams[s][pos]
            a, b = i + (s == 0), j + (s == 1)
            if pending == -1 and permitted_skips(s, pos):
                for t, weight in segment(a, b, val, left, right, -1):
                    sums[t] ^= weight
            if label != labels[s]:
                assert pending == -1 and label > labels[s]
                endpoint = (i, j, val, label if s == 0 else left, label if s == 1 else right, s)
                sums[endpoint] ^= ALL
                continue
            for bit in range(2):
                value, valid = step_bit(val, s, bit)
                if not valid:
                    continue
                cond = BITS[label] if bit else ALL ^ BITS[label]
                for t, weight in segment(a, b, value, left, right, -1):
                    sums[t] ^= weight & cond
        out = tuple((state, table) for state, table in sums.items() if table)
        for _, truth in out:
            for label in range(1, H+1):
                if label not in labels:
                    assert fix_zero(truth, label) == truth
        return out

    groups = Counter()
    stats = Counter()

    def join(state, trace, edges):
        labels = state[3:5]
        trace = trace + (labels,)
        assert len(trace) <= 2 * H + 1
        for destination, weight in segment(*state):
            if destination is not None:
                join(destination, trace, edges + (weight,))
                continue
            present = {tuple(sorted(pair)) for pair in trace if min(pair) > 0}
            x, y = next(pair for pair in combinations(range(1, H+1), 2) if pair not in present)
            left = right = ALL
            for (a, b), table in zip(trace, edges + (weight,), strict=True):
                assert x not in (a, b) or y not in (a, b)
                if y in (a, b):
                    right &= fix_zero(table, x)
                else:
                    left &= fix_zero(table, y)
            groups[x, y] ^= left & right
            stats['checkpoint lists'] += 1

    join((0, 0, 0, 0, 0, -1), (), ())
    answer = 0
    for group in groups.values():
        answer ^= group
    expected = sum(direct(z, 0, 0, 0) << z for z in range(SIZE))
    assert expected == answer
    print(f'{streams}: {stats["checkpoint lists"]} lists, {len(groups)} interval pairs, {answer.bit_count()} ones in {SIZE} values')


if __name__ == '__main__':
    for case in CASES:
        check(case)
