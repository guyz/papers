"""Numerically compare both sides of the duality and the coherent phase average."""
from itertools import product
import numpy as np
from check_block import kron, adj, close

rng = np.random.default_rng(6343919)


def sqrt_positive(a):
    d, u = np.linalg.eigh(a)
    assert d.min() > -2e-9
    # Taking a square root amplifies roundoff in numerical null spaces.
    d[d < np.finfo(float).eps*len(d)*d.max()] = 0
    result = (u * np.sqrt(d)) @ adj(u)
    close(result @ result, a)
    return result


def trnorm(a):
    return np.abs(np.linalg.eigvalsh(a)).sum()


def direct_sum(blocks):
    d = len(blocks[0])
    result = np.zeros((d*len(blocks),)*2, dtype=complex)
    for i, block in enumerate(blocks):
        result[i*d:(i+1)*d, i*d:(i+1)*d] = block
    return result


def density():
    a = rng.normal(size=(2,2)) + 1j*rng.normal(size=(2,2))
    a = a @ adj(a)
    return a/np.trace(a)


def check_source(states):
    # RM(1,2) monomial rows.
    h = np.array([[1,1,1,1],[0,0,1,1],[0,1,0,1]])
    words = np.array(list(product((0,1), repeat=3)))
    xset = np.array(list(product((0,1), repeat=4)))
    A = np.vstack([sqrt_positive(x) for x in states])
    flip = np.diag([1,1,-1,-1])
    code = (words @ h) % 2
    mats = [kron([A if v == 0 else flip @ A for v in c])/np.sqrt(8) for c in code]
    L = np.hstack(mats)
    gram = adj(L) @ L
    walsh = (-1.)**((words @ words.T) % 2)/np.sqrt(8)
    transform = np.kron(walsh, np.eye(16))
    syndromes = ((xset @ h.T) % 2) @ np.array([4,2,1])
    sub = [kron([states[b] for b in x]) for x in xset]
    exact = [sum(sub[i] for i in range(16) if syndromes[i] == j) for j in range(8)]
    close(transform @ gram @ transform, direct_sum(exact))
    average = kron([sum(states)]*4)/8
    Delta = direct_sum([average]*8)
    d = trnorm(gram-Delta)
    close(d, sum(trnorm(y-average) for y in exact))
    root = sqrt_positive(gram)
    block = direct_sum([root[16*i:16*i+16,16*i:16*i+16] for i in range(8)])
    p = np.linalg.norm(root-block)**2
    # Independent computation from the output-space polar factor.
    u, s, vh = np.linalg.svd(L, full_matrices=False)
    polar = (u * (s>1e-10)) @ vh
    probabilities = np.array([[np.linalg.norm(adj(polar[:,16*j:16*j+16]) @ x)**2
                               for j in range(8)] for x in mats])
    close(probabilities.sum(axis=1), np.ones(8)/8)
    close(1-8*np.diag(probabilities), np.full(8,p))
    assert p <= d+1e-8 and d <= 2*np.sqrt(p)+p+1e-8
    # Slice averaging and its support multiplier. The side registers are retained.
    for first, second in [([0,1],[2,3]), ([0,2],[1,3])]:
        def projection(positions):
            shifts = sorted(set(int(((np.array(bits) @ h[:,positions].T)%2) @ [4,2,1])
                                for bits in product((0,1), repeat=2)))
            return np.mean([np.eye(8)[np.arange(8)^j] for j in shifts],axis=0)
        E, F = projection(first), projection(second)
        close(E @ F, np.ones((8,8))/8)
        keep = E + F - E @ F
        wanted = np.logical_or(~code[:,first].any(axis=1), ~code[:,second].any(axis=1))
        close(walsh @ keep @ walsh, np.diag(wanted.astype(float)))
        residual = np.einsum("ij,jkl->ikl", np.eye(8)-keep, np.array(exact))
        factors = []
        for positions, proj in [(first,E),(second,F)]:
            cells = np.zeros((8,4,4),dtype=complex)
            for bits in product((0,1), repeat=2):
                idx = int(((np.array(bits) @ h[:,positions].T)%2) @ [4,2,1])
                cells[idx] += kron([states[b] for b in bits])
            centered = cells-np.einsum("ij,jkl->ikl",proj,cells)
            factors.append(sum(trnorm(z) for z in centered))
        assert sum(trnorm(z) for z in residual) <= np.prod(factors) + 1e-8
    print(f"Trace defect {d:.8f}, pretty-good word error {p:.8f}")


def check_phase():
    # A qubit isometry, a nonuniform input and distinct cosets with the same F.
    q, _ = np.linalg.qr(rng.normal(size=(4,2))+1j*rng.normal(size=(4,2)))
    xset = list(product((0,1),repeat=3))
    xset = [x for x in xset if sum(x)%2 == 0]
    labels = [x[0] for x in xset]
    weights = np.array([np.prod([0.73 if v==0 else 0.27 for v in x]) for x in xset])
    for j in [0,1]:
        mask = np.equal(labels,j)
        weights[mask] /= 2*weights[mask].sum()
    vectors = [kron([q[:,i] for i in x]).reshape([2]*6).transpose(0,2,4,1,3,5).reshape(8,8)
               for x in xset]
    # Computational basis measurement with four grouped estimates.
    effects = [np.diag((np.arange(8)%4==i).astype(float)) for i in range(4)]
    err = 1-sum(w*np.linalg.norm(M@psi)**2 for w,M,psi in zip(weights,effects,vectors))
    diff = []
    for u in product((0,1),repeat=3):
        actual = np.zeros((2,4,8,8),dtype=complex)
        ideal = np.zeros_like(actual)
        for i,(x,w,psi,j) in enumerate(zip(xset,weights,vectors,labels)):
            vec = ((-1)**int(np.dot(x,u)))*np.sqrt(w)*psi
            ideal[j,i] += vec
            for z,M in enumerate(effects):
                actual[j,z] += M @ vec
        close(np.linalg.norm(actual),1)
        close(np.linalg.norm(ideal),1)
        re = np.einsum('rabe,sabf->resf', ideal, ideal.conj()).reshape(16,16)
        expected = direct_sum([sum(w * (psi.T @ psi.conj())
                                     for w,psi,l in zip(weights,vectors,labels) if l==j)
                               for j in [0,1]])
        close(re,expected)
        diff.append(np.linalg.norm(actual-ideal)**2)
    close(np.mean(diff),2*err)
    print("Checked the coherent measurement and environment marginal for all eight phases.")


if __name__ == '__main__':
    for p in (0.13,0.5,0.81):
        check_source([p*density(), (1-p)*density()])
    check_source([np.diag([0.5,0]), np.diag([0,0.5])])
    check_phase()
