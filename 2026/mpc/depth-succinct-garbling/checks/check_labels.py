"""Check algebra on a two-coefficient ring with one binary digest split.

These dimensions speed up exact integer checks. They have no security
interpretation. NumPy int64 overflow is compatible with reduction modulo 2^62.
Only the test's nonterminal offsets use the middle half of the interval to
keep the tiny example away from lift boundaries. The protocol samples full
uniform offsets. Lean checks the single-coefficient rounding identity.
"""

import itertools
import numpy as np

L = 62
Q = 1 << L
P = 1 << 12
SHIFT = L - 12
DELTA = 1 << SHIFT
MASK = Q - 1
WIDTH = 2 * L
RNG = np.random.default_rng(1543)


def draw(*shape, top=Q, low=0):
    return RNG.integers(low, top, size=(*shape, 2), dtype=np.int64)


def small(*shape):
    return draw(*shape, low=-1, top=2)


def product(a, b):
    ar, ai = a[..., 0], a[..., 1]
    br, bi = b[..., 0], b[..., 1]
    return np.stack([ar * br - ai * bi, ai * br + ar * bi], axis=-1) & MASK


def contraction(spec, a, b):
    def pair(i, j):
        return np.einsum(spec, a[..., i], b[..., j], optimize=True)
    return np.stack([pair(0, 0) - pair(1, 1),
                     pair(0, 1) + pair(1, 0)], axis=-1) & MASK


def digits(a):
    return (a[..., None, :] >> np.arange(L)[:, None]) & 1


def center(a, p=Q):
    return ((a + p // 2) & (p - 1)) - p // 2


def gadget(a):
    return (a[..., None, :] << np.arange(L)[:, None]) & MASK


def label(k, s, h):
    z = center(product(s, h))
    l = (k + z) & (P - 1)
    assert np.array_equal(l - k, z), 'bad lift in test'
    return l


def switch(source, target):
    a = draw(L)
    c = (product(source, a) + small(L) - gadget(target)) & MASK
    return digits(a[SHIFT]), c[SHIFT]


def reader(source, target, addresses, basis, clear):
    records = {}
    for j in sorted(addresses):
        a = draw(L, L)
        f = small(L, L)
        c = (contraction('oi,ji->jo', product(source, a) + f, basis)
             + small(WIDTH, L))
        c[j] -= gadget(target)
        records[j] = digits(a), contraction('jo,j->o', c, clear)
    return records


def refresh(k_next, evaluator, matrix_row, formal):
    g = contraction('...i,i->...', matrix_row, formal)
    alpha = draw(*g.shape[:-1])
    correction = ((((g + alpha) & MASK) >> SHIFT) - k_next) & (P - 1)
    l = ((((evaluator + alpha) & MASK) >> SHIFT) - correction) & (P - 1)
    return l, correction


def execute(bits):
    global RNG
    RNG = np.random.default_rng(1543)
    basis = digits(draw(WIDTH))
    p = np.zeros((WIDTH, 2), dtype=np.int64)
    p[:4, 0] = 1, *bits
    x = contraction('ji,j->i', basis, p)
    secret = small(3)
    k = draw(3, L, low=P // 4, top=3 * P // 4)
    labels = label(k, secret[:, None, :], x)
    public = []
    for gates in [[(4, 1, 2), (5, 3, 3)], [(6, 4, 5), (7, 1, 5)],
                  [(8, 3, 6), (9, 2, 7)], None]:
        # With slot zero fixed to one, terminal products are copies.
        targets = [4, 8, 9, 4]
        queries = ([(i, 0) for i in targets] if gates is None
                   else [(0, 0)] + [(a, b) for _, a, b in gates])
        w, bridge, end = small(3)
        a = draw(L)
        c0 = (product(secret[1], a) + small(L)) & MASK
        c1 = (product(secret[2], a) + small(L)) & MASK
        c2 = (product(secret[2], c0) + small(L) - gadget(w)) & MASK
        left = labels[1]
        right = labels[2]
        # E and G are computed by two separate traces. Only E uses clear bits.
        def outer(r, s):
            return product(r[:, None, :], s[None, :, :])
        e = (product(outer(x, right)[:, :, None, :], c0)
             + product(outer(left, x)[:, :, None, :], c1)
             - product(outer(x, x)[:, :, None, :], c2)
             - product(outer(left, right)[:, :, None, :], a)) & MASK
        formal = np.concatenate([k[0], outer(k[1], k[2]).reshape(-1, 2)])
        rd_r = reader(w, bridge, {j for i, j in queries}, basis, p)
        rd_l = reader(bridge, end, {i for i, j in queries}, basis, p)

        def read(i, j):
            mr, cr = rd_r[j]
            ml, cl = rd_l[i]
            u = contraction('ojb,ijb->io', mr, e) - product(x[:, None, :], cr)
            v = contraction('oif,if->o', ml, u) - product(p[j], cl)
            # Left matrix is retained until the switch projects a gadget row.
            right_coeff = -contraction('fjb,b->fj', mr, a)
            return v, ml, right_coeff

        reads = {q: read(*q) for q in queries}

        def project(query, ds):
            v, ml, right_coeff = reads[query]
            e_word = contraction('o,o->', ds, v)
            lhs = contraction('o,oif->if', ds, ml)
            coeffs = contraction('if,fj->ij', lhs, right_coeff)
            return e_word, coeffs.reshape(-1, 2)

        if gates is None:
            for i in targets:
                t = draw(top=2)
                k_out = draw(top=P)
                ds, correction = switch(end, t)
                e_word, coeffs = project((i, 0), ds)
                e_word -= product(p[i], correction)
                tag, d = refresh(k_out, e_word, coeffs, formal[L:])
                assert np.array_equal(tag, (k_out + product(t, p[i])) % P)
                public.append(d)
                keys = draw(2, top=2)
                pads = np.array([k_out, k_out + t]) & 1
                bridge_words = keys ^ pads
                assert np.array_equal(bridge_words[p[i, 0]] ^ (tag & 1),
                                      keys[p[i, 0]])
            break

        new_p = p.copy()
        for idx, i, j in gates:
            new_p[idx, 0] = 1 - p[i, 0] * p[j, 0]
        new_x = contraction('ji,j->i', basis, new_p)
        next_secret = small(3)
        next_k = draw(3, L, low=P // 4, top=3 * P // 4)
        new_labels = []
        for lane in range(3):
            carry, cc = switch(secret[0], next_secret[lane])
            ds, sc = switch(end, next_secret[lane])
            f = contraction('o,io->i', carry, gadget(labels[0])) - product(x, cc)
            matrix = np.zeros((L, L + L * L, 2), dtype=np.int64)
            matrix[np.arange(L), np.arange(L)] = (
                (carry << np.arange(L)[:, None]).sum(axis=0) & MASK)
            one_e, one_g = project((0, 0), ds)
            for idx, i, j in gates:
                gate_e, gate_g = project((i, j), ds)
                ev = one_e - gate_e - product(new_p[idx], sc)
                f += product(basis[idx], ev)
                matrix[:, L:] += product(basis[idx, :, None, :], one_g - gate_g)
            l, d = refresh(next_k[lane], f, matrix, formal)
            assert np.array_equal(l, label(next_k[lane], next_secret[lane], new_x))
            new_labels.append(l)
            public.append(d)
        p, x, labels, secret, k = new_p, new_x, new_labels, next_secret, next_k
    return np.concatenate([x.reshape(-1) for x in public])


def check_boundaries():
    p, delta = 8, 16
    q = p * delta
    for x in range(1 - p, p):
        bad_lifts = sum((k + x) % p - k != x for k in range(p))
        assert bad_lifts == abs(x)
        for error in range(-delta, delta + 1):
            # A + alpha traverses every residue for any fixed A.
            bad_rounds = sum(((a + delta * x + error) % q // delta -
                              a // delta - x) % p != 0 for a in range(q))
            assert bad_rounds == p * abs(error)
    print('All scalar lift and refresh boundary counts agree.')


def check_tree():
    """Read all weighted leaves using a single set of hints per depth."""
    length, depth = 5, 3
    width = 2 * length
    top = 1 << length
    mask = top - 1

    def bits_of(z):
        return (z[..., None, :] >> np.arange(length)[:, None]) & 1

    def times_g(z):
        return (z[..., None, :] << np.arange(length)[:, None]) & mask

    basis = bits_of(draw(width, top=top))
    leaves = draw(1 << depth, length, top=top)
    tree = [leaves]
    for _ in range(depth):
        children = tree[-1].reshape(-1, width, 2)
        tree.append(contraction('ji,nj->ni', basis, children) & mask)
    weights = draw(3, top=top)
    keys = draw(depth + 1, top=top)
    hints = []
    for source, target in zip(keys, keys[1:]):
        a = draw(width, length, length, top=top)
        c = contraction('joi,ki->jko', product(source, a), basis)
        c[np.arange(width), np.arange(width)] -= times_g(target)
        hints.append((bits_of(a), c & mask))
    for weight in weights:
        root = product(tree[-1][0], weight) & mask
        a0 = draw(length, length, top=top)
        b0 = (a0 + times_g(product(root, keys[0]))) & mask
        for leaf in range(1 << depth):
            a, b = a0, b0
            for step, (mat, c) in enumerate(hints):
                level = depth - step - 1
                node = leaf >> level
                start = length * (node % 2)
                block = slice(start, start + length)
                z = tree[level].reshape(-1, width, 2)[node // 2]
                z = product(z, weight) & mask
                a = contraction('joif,if->jo', mat[block], a) & mask
                b = (contraction('joif,if->jo', mat[block], b) -
                     contraction('jko,k->jo', c[block], z)) & mask
                assert np.array_equal((b - a) & mask,
                                      times_g(product(z[block], keys[step + 1])))
            assert np.array_equal(z[block], product(weight, leaves[leaf]) & mask)
    print('All 40 leaves passed at three reader depths under three weights.')


if __name__ == '__main__':
    check_boundaries()
    check_tree()
    reference = None
    for bits in itertools.product((0, 1), repeat=3):
        core = execute(bits)
        if reference is not None:
            assert np.array_equal(core, reference)
        reference = core
    print('All 8 selections passed. Three layers, skip wires, four output occurrences.')
    print('Every refreshed label agrees. Precomputed corrections coincide across selections.')
