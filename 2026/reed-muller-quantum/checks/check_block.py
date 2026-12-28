"""Finite checks of the proposed block-decoding argument. Run with Python and NumPy."""

import itertools as it
import numpy as np

rng = np.random.default_rng(20261228)
tol = 2e-9


def kron(items):
    out = np.ones((1, 1), dtype=complex)
    for x in items:
        out = np.kron(out, x)
    return out


def adj(a):
    return a.conj().T


def inner(tau, a, b):
    return np.trace(tau @ adj(a) @ b)


def norm2(tau, a):
    return inner(tau, a, a).real


def close(a, b):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def rm1(d):
    return np.array([[b ^ ((a & x).bit_count() % 2) for x in range(2**d)]
                     for b in (0, 1) for a in range(2**d)])


def outputs(code, states, sites):
    return np.array([kron(states[row[i]] for i in sites) for row in code])


def minimizer(d, states):
    code = rm1(d)
    obs = outputs(code, states, range(1, 2**d))
    avg = obs.mean(axis=0)
    diff = ((1 - 2*code[:, 0])[:, None, None] * obs).mean(axis=0)
    vals, unitary = np.linalg.eigh(avg)
    m = unitary @ (2*(adj(unitary) @ diff @ unitary) /
                   (vals[None, :] + vals[:, None])) @ adj(unitary)
    close(avg @ m + m @ avg, 2*diff)
    residual = np.eye(len(m)) - m
    assert np.linalg.eigvalsh(residual)[0] >= -tol
    a = norm2(obs[0], residual)
    close(np.trace(obs[0] @ residual), a)
    for state, word in zip(obs, code):
        close(norm2(state, np.eye(len(m)) - (-1)**int(word[0])*m), a)
    return residual, a


def local_basis(state):
    basis = []
    for v in [np.eye(2)] + list(np.eye(4).reshape(4, 2, 2)):
        v = v.astype(complex)
        for w in basis:
            v -= inner(state, w, v)*w
        length = norm2(state, v)**0.5
        if length > 1e-8:
            basis.append(v/length)
    close([[inner(state, a, b) for b in basis] for a in basis], np.eye(4))
    return basis


def check_weighted_estimate(state, residual, a):
    base = local_basis(state)
    tau = kron([state]*3)
    inverse = np.linalg.inv(tau)
    inv = np.linalg.inv(state)
    ell = max(np.linalg.norm(v, 2) for b in base
              for v in (b, adj(b), inv @ b @ state, state @ adj(b) @ inv))
    k = 20*ell**2
    labels = list(it.product(range(4), repeat=3))
    matrices = [kron(base[i] for i in label) for label in labels]
    degrees = np.count_nonzero(labels, axis=1)
    coeff = np.array([inner(tau, b, residual) for b in matrices])
    close(np.vdot(coeff, coeff), a)
    for d in range(4):
        keep = degrees <= d
        low = np.vdot(coeff[keep], coeff[keep]).real
        assert low <= k**d*a**1.5 + tol
        for trial in range(9):
            co = (rng.normal(size=64) + 1j*rng.normal(size=64)) if trial else coeff
            co = co * keep / np.linalg.norm(co * keep)
            op = sum(c*b for c, b in zip(co, matrices))
            close(norm2(tau, op), 1)
            t = op @ tau @ adj(op) @ inverse
            value = np.trace(tau @ adj(op) @ residual @ op)
            close(inner(tau, t, residual), value)
            assert abs(inner(tau, op, residual))**2 <= a * value.real + tol
            assert value.real <= (a*norm2(tau, t))**0.5 + tol
            close(norm2(tau, t), np.trace(tau @ (inverse @ op @ tau) @
                                           adj(op) @ op @ (tau @ adj(op) @ inverse)))
            # Evaluate the scalar fourth moment without the final uniform bound.
            mass = {}
            for c, label in zip(co, labels):
                s = tuple(i for i, j in enumerate(label) if j)
                mass[s] = mass.get(s, 0) + abs(c)
            fourth = 0
            for sample in it.product((2, -0.5), repeat=3):
                prob = np.prod([0.2 if v == 2 else 0.8 for v in sample])
                val = sum(b*np.prod([sample[i] for i in s]) for s, b in mass.items())
                fourth += prob*val**4
            assert norm2(tau, t) <= ell**(4*d)*fourth + tol
            assert fourth**0.5 <= sum(5**len(s)*b**2 for s, b in mass.items()) + tol


def check_planes(states):
    residual, a = minimizer(2, states)
    check_weighted_estimate(states[0], residual, a)
    big, b = minimizer(3, states)
    average = np.zeros_like(big)
    for mask in range(1, 8):
        plane = [x for x in range(1, 8) if (x & mask).bit_count() % 2 == 0]
        order = plane + [x for x in range(1, 8) if x not in plane]
        perm = [order.index(i) for i in range(1, 8)]
        tensor = np.kron(residual, np.eye(16)).reshape([2]*14)
        average += tensor.transpose(perm + [i+7 for i in perm]).reshape(128, 128)/7
    trial = norm2(kron([states[0]]*7), average)
    assert b <= trial + tol and trial <= (a+a*a)/2 + tol
    return a, trial, b


def pgm(weighted):
    vals, vecs = np.linalg.eigh(weighted.sum(axis=0))
    invsqrt = (vecs * (1/np.sqrt(vals))) @ adj(vecs)
    return invsqrt @ weighted @ invsqrt


def check_decoding(states):
    code = rm1(2)
    theta, eta = 0.3, 0.07
    first = np.zeros((2, 3, 3), dtype=complex)
    first[:, :2, :2] = (1-theta)*((1-eta)*states + eta*np.eye(2)/2)
    first[:, 2, 2] = theta
    weighted = outputs(code, first, range(4)) / len(code)
    measure = pgm(weighted)
    close(measure.sum(axis=0), np.eye(81))
    bit_errors = []
    for i in range(4):
        groups = [code[:, i] == b for b in (0, 1)]
        bit_obs = np.array([weighted[g].sum(axis=0) for g in groups])
        bit_meas = np.array([measure[g].sum(axis=0) for g in groups])
        close(bit_meas, pgm(bit_obs))
        success = np.trace(bit_obs @ bit_meas, axis1=1, axis2=2).sum().real
        optimum = (1 + np.abs(np.linalg.eigvalsh(bit_obs[0]-bit_obs[1])).sum())/2
        assert optimum**2 <= success + tol
        bit_errors.append(1-success)
    close(bit_errors, np.mean(bit_errors))

    # For RM(1,2) a radius-two list can contain multiple words.
    _, vecs = np.linalg.eigh(states[0]-states[1])
    probs = np.array([np.diag(adj(vecs) @ rho @ vecs).real for rho in states])
    z = np.sqrt(probs[0]*probs[1]).sum()
    assert 0 < z < 1
    radius = 2
    dist = np.count_nonzero(code[:, None] != code[None, :], axis=2)
    for x, truth in enumerate(code):
        possible = np.flatnonzero((dist[x] > 0) & (dist[x] <= 2*radius))
        upper = ((1-theta+theta*z)**dist[x, possible]).sum()
        union, bound = 0, 0
        for mask in it.product((0, 1), repeat=4):
            sites = np.flatnonzero(mask)
            probability = theta**sum(mask) * (1-theta)**(4-sum(mask))
            wins = np.zeros(len(possible))
            for obs in it.product((0, 1), repeat=len(sites)):
                likelihood = np.prod(probs[code[:, sites], np.array(obs, dtype=int)], axis=1)
                beats = likelihood[possible] >= likelihood[x] - 1e-14
                wins += likelihood[x]*beats
                if any(beats):
                    union += probability * likelihood[x]
            subdist = np.count_nonzero(code[possible][:, sites] != truth[sites], axis=1)
            assert np.all(wins <= z**subdist + tol)
            bound += probability * (z**subdist).sum()
        close(bound, upper)
        assert union <= upper + tol
    return np.mean(bit_errors)


if __name__ == "__main__":
    flip = np.diag([1, -1])
    for p, c in [(0.67, 0.19+0.27j), (0.33, -0.40+0.11j), (0.78, 0.17-0.20j)]:
        zero = np.array([[p, c], [c.conjugate(), 1-p]])
        one = flip @ zero @ flip
        assert np.linalg.eigvalsh(zero)[0] > 0
        assert np.linalg.norm(zero @ one - one @ zero) > 0.01
        states = np.array([zero, one])
        a, trial, b = check_planes(states)
        error = check_decoding(states)
        print(f"p={p:.2f}   risk at d=2 {a:.8f}   plane average {trial:.8f}"
              f"   optimum at d=3 {b:.8f}   flagged PGM bit error {error:.8f}")
    print("Finite checks passed for three noncommuting mixed-state channels.")
