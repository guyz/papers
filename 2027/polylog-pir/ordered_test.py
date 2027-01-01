"""Independent finite check of a cut inside the two-factor insertion.

Run with Python 3.9 or later.  Each client sample has two weight-bearing
answers, one per owner.  We compare all coordinates before decoding and
then check decoding.  The old inputs are two different finite generators.
The reference implementation expands an entire old word at once. The
second implementation folds all weighted histories at a boundary before
it sees any output of the second generator.

Only the late pass with one pair is exercised. The arrays are a sample
of their relevant rows and degrees. They can be extended to the full
space by choosing any legal higher polynomials and splitting each sum.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from random import Random

m = u = 2
L, M, Q = 3, 8, 8
E = Q + 1
b = 1  # Incoming word uses positions (1, 0).
assert M > m * L and Q > u * L


def xor_in(values, entry):
    if entry in values:
        values.remove(entry)
    else:
        values.add(entry)


def bit(poly, i):
    return (poly >> i) & 1 if i >= 0 else 0


def ones(poly):
    while poly:
        yield (poly & -poly).bit_length() - 1
        poly &= poly - 1


def multiply(left, right):
    result = 0
    for shift in ones(left):
        result ^= right << shift
    return result


@lru_cache(None)
def power(poly, exponent):
    return 1 if not exponent else multiply(poly, power(poly, exponent - 1))


def valid_words(producer):
    for word, length, scalar in producer:
        if len(word) == length and scalar:
            yield word


def left(x):
    return [((), 0, 1), ((x,), 1, 1), ((1,), 1, 1), ((1,), 1, 1),
            ((x ^ 1,), 0, 1), ((x,), 1, 0)]


def right(y):
    return [((), 0, 1), ((1 ^ y,), 1, 1), ((y, 1 ^ y), 2, 1),
            ((y, y), 2, 1), ((y, 0), 1, 1), ((1 ^ y,), 1, 0)]


def make_array(seed):
    # Unpacked array. Only these powers and incoming degrees are reached.
    array = {}
    rng = Random(seed)
    for exponent, degree in product(range(1, E + 1), range(b + 1)):
        powers = [0] + [rng.getrandbits(m * i + 1) for i in range(1, M)]
        powers.append(sum(1 << (M * k) for k in ones(powers[1])))
        aux = []
        for r in range(M):
            row = [rng.getrandbits(m + 1) for _ in range(m * r + 1)]
            difference = powers[r + 1]
            for k, entry in enumerate(row):
                difference ^= entry << k
            for index in ones(difference):
                k = min(index, m * r)
                row[k] ^= 1 << (index - k)
            check = 0
            for k, entry in enumerate(row):
                check ^= entry << k
            assert check == powers[r + 1]
            aux.append(row)
        array[exponent, degree] = powers, aux
    return array


def trial(seed, U, W, stats):
    array = make_array(seed)

    def raw(i, r, j):
        return bit(array[r, j][0][1], i) if r else bit(U, i) * int(j == 0)

    def shifted(i, r, j):
        return raw(i, r, j) ^ (bit(power(W, r), j) & bit(U, i))

    # Literal expansion of the exceptional event that absorption of a raw
    # sequence yielded no ordinary old slot. This forces r=M-1 in every
    # absorption. Store both whole products as polynomials, encoding
    # Z^z X^x at position z+M*x. No degree in Z reaches M here.
    @lru_cache(None)
    def no_slots(history):
        partial = {0: (1, 1)}
        for i, f, j in history:
            new = {}
            row, aux = array[f, j]
            w = bit(power(W, f), j)
            for c, (H, Hhat) in partial.items():
                for k, R in enumerate(aux[M - 1]):
                    dest = M * i + c - k
                    if not 0 <= dest < M:
                        continue
                    p = bit(row[M - 1], k)
                    t = bit(power(U, M - 1), k)
                    S = R ^ (U * p)
                    Shat = (R ^ (U * w * t)) ^ ((p ^ (w * t)) << M)
                    old, oldhat = new.get(dest, (0, 0))
                    new[dest] = (old ^ multiply(H, S), oldhat ^ multiply(Hhat, Shat))
            partial = new
        result = set()
        empty_value = 0
        for c, (H, Hhat) in partial.items():
            empty_value ^= bit(H, c)
            for j in range(L + 1):
                for v in range(min(m * j, c) + 1):
                    if bit(Hhat, c - v + M * j):
                        xor_in(result, ('B', j, v))
        assert empty_value == sum(bit(power(U, j), v) for _, j, v in result) % 2
        return empty_value, result

    @lru_cache(None)
    def direct(word):
        # The I branch is evaluated as a product of whole K polynomials.
        terms = {E: 1}
        for i in word:
            nxt = {}
            for remaining, value in terms.items():
                for r in range(1, remaining + 1):
                    K = 0
                    for j in range(b + 1):
                        val = raw(i, r, j)
                        for a in range(j + 1):
                            val ^= bit(W, a) & raw(i, r - 1, j - a)
                        K |= val << j
                    dest = remaining - r
                    nxt[dest] = nxt.get(dest, 0) ^ multiply(value, K)
            terms = nxt
        result = set()
        if sum(bit(multiply(power(W, e), p), b) for e, p in terms.items()) % 2:
            xor_in(result, ('B', 0, 0))
        # D fixes the entire prefix and then chooses its stop. Every
        # correction has at most one remaining incoming factor. Its total
        # value is the original raw product by telescoping. Subtract cases
        # with no ordinary slots from Alice and assign those cases to Bob.
        def visit(position, e, degree, a, history):
            if position == len(word):
                return
            i = word[position]
            for j in range(degree + 1 if e else 1):
                tail = degree - j
                if tail > u * a:
                    continue
                selected = history + ((i, e, j),)
                alice = int(all(raw(*item) for item in selected)
                            and all(bit(U, z) for z in word[position + 1:]))
                if position + 1 == len(word) and all(f for _, f, _ in selected):
                    empty, contributions = no_slots(selected)
                    alice ^= empty
                    if bit(power(W, a), tail):
                        result.symmetric_difference_update(contributions)
                if alice:
                    xor_in(result, ('A', a, tail))
            for r in range(1, e + 1):
                for w in (0, 1):
                    for j in range(degree + 1 if r > w else 1):
                        visit(position + 1, e - r, degree - j, a + w,
                              history + ((i, r - w, j),))
        visit(0, E, b, 0, ())
        return result

    @lru_cache(None)
    def absorb(owner, i, f, j, c):
        # Streamed path. Choose each local S monomial now and retain just
        # the new coefficient index, degree increments and nonempty flag.
        result = set()
        if f == 0:
            if owner == 'A' and j == 0 and bit(U, i):
                result.add((c, 0, 0, True))
            return result
        row, aux = array[f, j]
        w = bit(power(W, f), j)
        for r in range(M):
            v = M - 1 - r
            if owner == 'B' and v:
                continue
            for k, R in enumerate(aux[r]):
                p = bit(row[r], k)
                t = bit(power(U, r), k)
                if owner == 'A':
                    poly = R ^ U * p
                else:
                    poly = (R ^ U * w * t) ^ ((p ^ w * t) << M)
                for z in ones(power(U, v)):
                    dest = M * i + c - k - z
                    if 0 <= dest < M:
                        for term in ones(poly):
                            xor_in(result, (dest, term % M, term // M, v != 0))
        return result

    def step(state, i):
        d, count, owner, e, degree, a, c, z, x, nonempty = state
        out = set()
        if count >= d:
            return out
        if owner == 'I':
            for r in range(1, e + 1):
                for j in range(degree + 1):
                    k = shifted(i, r, j)
                    for u0 in range(j + 1):
                        k ^= bit(W, u0) & shifted(i, r - 1, j - u0)
                    if k:
                        xor_in(out, (d, count + 1, owner, e - r, degree - j, 0,
                                     0, 0, 0, False))
            return out
        if e < 0:
            if owner == 'A' and bit(U, i):
                out.add((d, count + 1, owner, e, degree, a, c, z, x, True))
            return out
        # r=0 is the unique stop. Direct and continuing X_0 terms
        # retain their old slot. They cannot lead to the empty output.
        for r in range(1 if d == count+1 else e + 1):
            for explicit in range(2 if r else 1):
                f = r - explicit if r else e
                for j in range(degree + 1 if f else 1):
                    for dest, dz, dx, kept in absorb(owner, i, f, j, c):
                        xor_in(out, (d, count + 1, owner, e-r if r else -1,
                                     degree-j, a+explicit, dest, z+dz, x+dx,
                                     nonempty or kept))
        return out

    def finish(state):
        d, count, owner, e, degree, a, c, z, x, nonempty = state
        if d != count:
            return set()
        if owner == 'I':
            return {('B', 0, 0)} if bit(power(W, e), degree) else set()
        if e >= 0 or degree > u * a:
            return set()
        if owner == 'A':
            return {('A', a, degree)} if nonempty and c == z else set()
        if 0 <= c - z <= m * x and bit(power(W, a), degree):
            return {('B', x, c - z)}
        return set()

    def advance(states, words):
        out = set()
        for word, length, scalar in words:
            layer = states.copy()
            for i in word:
                nxt = set()
                for state in layer:
                    nxt.symmetric_difference_update(step(state, i))
                layer = nxt
            # A predicted length or scalar may reject only after delivery.
            if len(word) == length and scalar:
                out.symmetric_difference_update(layer)
        return out

    initial = {(d, 0, owner, E, b, 0, 0, 0, 0, False)
               for d in range(L + 1) for owner in ('I', 'A', 'B') if d or owner == 'I'}

    def prefix(x):
        return advance(initial, left(x))

    @lru_cache(None)
    def continue_word(state, word):
        if state[0] != state[1] + len(word):
            return frozenset()
        if not word:
            return finish(state)
        result = set()
        for child in step(state, word[0]):
            result.symmetric_difference_update(continue_word(child, word[1:]))
        return result

    @lru_cache(None)
    def suffix(state, y):
        result = set()
        for word in valid_words(right(y)):
            result.symmetric_difference_update(continue_word(state, word))
        return result

    for x, y in product(range(2), repeat=2):
        expected = set()
        target = 0
        for old1, old2 in product(valid_words(left(x)), valid_words(right(y))):
            expected.symmetric_difference_update(direct(old1 + old2))
            target ^= bit(power(W, E), b) & int(all(bit(U, i) for i in old1 + old2))
        boundary = prefix(x)
        got = set()
        for state in boundary:
            got.symmetric_difference_update(suffix(state, y))
        decoded = sum(bit(power(W if owner == 'A' else U, j), v)
                      for owner, j, v in got) % 2
        assert expected == got, (seed, U, W, x, y, expected ^ got)
        assert decoded == target
        stats['vectors'] += 1
        stats['nonzero_vectors'] += bool(got)
        stats['nonzero_decodings'] += target
        stats['prefix_states_with_intermediate_degree_mismatch'] += sum(
            s[6] != s[7] for s in boundary)
        stats['nonconstant_B_coordinates'] += sum(
            owner == 'B' and j > 0 for owner, j, v in got)
        stats['nonconstant_A_coordinates'] += sum(
            owner == 'A' and j > 0 for owner, j, v in got)


if __name__ == '__main__':
    totals = Counter()
    for args in product(range(2), range(4), range(4)):
        trial(*args, totals)
    print(dict(totals))
