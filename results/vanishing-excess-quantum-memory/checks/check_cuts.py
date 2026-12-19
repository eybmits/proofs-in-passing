"""Seeded numerical stress tests of the finite cut and mask estimates.

Requires Python 3.10+ and NumPy. See check_exact.py for integer-only tests.
Floating point output is never used in a proof.
"""
from itertools import product
import numpy as np


rng = np.random.default_rng(20261219)
tol = 4e-9
adj = lambda x: np.swapaxes(x.conj(), -1, -2)
op = lambda x: np.linalg.norm(x, ord=2)


def gaussian(*shape):
    return rng.standard_normal(shape) + 1j * rng.standard_normal(shape)


def near(x, y):
    np.testing.assert_allclose(x, y, atol=tol, rtol=tol)


def root(x):
    w, u = np.linalg.eigh(x)
    assert w.min() >= -tol
    return (u * np.sqrt(w.clip(0))[..., None, :]) @ adj(u)


def channel(d):
    # Two symbol outcomes and two Kraus operators per outcome.
    q, _ = np.linalg.qr(gaussian(4*d, d))
    a = q.reshape(2, 2, d, d)
    near((adj(a) @ a).sum((0, 1)), np.eye(d))
    # Solve the linear stationarity equations with trace one.
    ch = sum(np.kron(k, k.conj()) for Ks in a for k in Ks)
    mat = np.vstack((ch - np.eye(d*d), np.eye(d).reshape(1, -1)))
    vec = np.zeros(d*d+1)
    vec[-1] = 1
    rho = np.linalg.lstsq(mat, vec, rcond=None)[0].reshape(d, d)
    near(adj(rho), rho)
    near(np.trace(rho), 1)
    near((a @ rho @ adj(a)).sum((0, 1)), rho)
    assert np.linalg.eigvalsh(rho).min() > 0
    return rho, a


def instrument_test(d, l, k):
    rho, a = channel(d)
    states, effects = [rho], [np.eye(d)]
    for _ in range(l):
        states = [(Ks @ S @ adj(Ks)).sum(0) for S in states for Ks in a]
    for _ in range(k):
        effects = [(adj(Ks) @ B @ Ks).sum(0) for Ks in a for B in effects]
    A, B = np.array(states), np.array(effects)
    near(A.sum(0), rho)
    near(B.sum(0), np.eye(d))
    P = np.einsum('yji,xij->yx', B, A).real
    word_law = [rho]
    for _ in range(l+k):
        word_law = [(Ks @ S @ adj(Ks)).sum(0) for S in word_law for Ks in a]
    near(P, np.trace(word_law, axis1=1, axis2=2).reshape(2**l, 2**k).T)
    T = (root(B)[:, None] @ root(A)[None, :]).transpose(0, 2, 1, 3)
    T = T.reshape(2**k*d, 2**l*d)
    near(block_mass(T, 2**k, 2**l), P)
    v, u = np.linalg.eigh(rho)
    near(np.linalg.svd(T, compute_uv=False)[:d]**2, v[::-1])
    entropy = -v @ np.log2(v)
    for r in range(1, d+1):
        p = u[:, -r:] @ adj(u[:, -r:])
        Q = np.einsum('yji,xij->yx', B, p @ A @ p).real
        tail = v[:d-r].sum()
        near(Q.sum(), 1-tail)
        assert np.all(Q.sum(0) <= P.sum(0)+tol)
        assert np.all(Q.sum(1) <= P.sum(1)+tol)
        assert Q.min() >= -tol and np.linalg.matrix_rank(Q, tol=tol) <= r*r
        h2 = np.sum((np.sqrt(P) - np.sqrt(Q.clip(0)))**2)
        assert h2 <= tail+tol
        assert np.sum(np.abs(P-Q)) <= 2*np.sqrt(max(tail, 0))+tol
        assert tail*np.log2(r+1) <= entropy+tol
        X = rng.standard_normal(Q.shape)
        assert np.sum(X*(P-Q))**2 <= 2*tail*np.sum(X**2*(P+Q))+tol


def block_mass(T, rows, cols):
    t = T.reshape(rows, T.shape[0]//rows, cols, T.shape[1]//cols)
    return np.sum(np.abs(t)**2, axis=(1, 3))


def grouped_mask_test(m, h, blocks):
    """Truncate a full amplitude and restrict to unequally sized label groups."""
    ell = m+h-1
    N, M, q = 2**m, 2**ell, 2**h
    p = 1/q
    x = np.array(list(product([0, 1], repeat=m)))
    y = np.array(list(product([0, 1], repeat=ell)))
    f = sum(2**j*((y[:, j:j+m] @ x.T)%2) for j in range(h))
    C = (np.arange(q)[None, :, None] == f[:, None, :]).reshape(M*q, N)
    F = C.astype(float)-p
    near(F.T @ F, np.eye(N)*M*(1-p))
    P = (np.where(C, p*p, p+p*p)/(N*M))
    near(P.sum(), 1)
    near(P[C].sum(), p*p)
    # Add an unlabelled row and column, with unequal marginals.
    P = np.pad(0.94*P, ((0,1), (0,1)))
    P[-1, :-1] = 0.02/N
    P[:-1, -1] = 0.03/(M*q)
    P[-1, -1] = 0.01
    near(P.sum(), 1)
    # Concentrate a little mass on a tiny exceptional rectangle.
    Q = P*(1-0.7*p)
    Q[0,0] += 0.7*p
    tv = np.abs(P-Q).sum()/2
    assert tv <= 0.7*p+tol
    cap_row, cap_col = P.sum(1)[:-1].max(), P.sum(0)[:-1].max()
    row = Q.sum(1)[:-1] <= 2*cap_row
    col = Q.sum(0)[:-1] <= 2*cap_col
    assert Q.sum(0)[:-1][~col].sum() <= 2*tv+tol
    assert Q.sum(1)[:-1][~row].sum() <= 2*tv+tol
    assert Q[:-1, :-1][C].sum() <= p*p+tv+tol
    assert np.any(~row) and np.any(~col)
    # The label block dimensions vary independently for rows and columns.
    l = rng.integers(1, blocks+1, size=M*q+1)
    k = rng.integers(1, blocks+1, size=N+1)
    rows = np.repeat(np.arange(len(l)), l)
    cols = np.repeat(np.arange(len(k)), k)
    Z = gaussian(len(rows), len(cols))
    ind = np.ix_(rows, cols)
    norm = np.zeros_like(Q)
    np.add.at(norm, ind, np.abs(Z)**2)
    T = Z*np.sqrt((Q/norm)[ind])
    measured = np.zeros_like(Q)
    np.add.at(measured, ind, np.abs(T)**2)
    near(measured, Q)
    part = np.ix_(np.append(row,False)[rows], np.append(col,False)[cols])
    idx = np.ix_(rows[part[0].ravel()], cols[part[1].ravel()])
    good = np.ix_(row,col)
    near(np.sum(np.abs(T[part])**2), Q[:-1,:-1][good].sum())
    U, a, V = np.linalg.svd(T, full_matrices=False)
    for count in (1, 2, len(a)//2):
        H = ((U[:, :count]*a[:count]) @ V[:count])[part]
        R = 1/a[count-1]**2
        bound = 2*np.sqrt(R*cap_row*cap_col*M*(1-p))
        assert op(F[idx]*H) <= bound+tol
        for r in (count,len(a)-1):
            Tr = ((U[:, :r]*a[:r]) @ V[:r])[part]
            assert abs(np.vdot(F[idx]*H, Tr)) <= bound*np.sqrt(r)+tol
            lhs = abs(np.vdot(C[idx]*H, T[part]-Tr))**2
            rhs = np.linalg.norm(C[idx]*H)**2 * np.sum(a[r:]**2)
            assert lhs <= rhs + tol

            # Check the selection and truncation estimate with the
            # actual pairings, retaining the full singular tail.
            mu = np.linalg.norm(T[part])**2
            e = np.linalg.norm(C[idx]*T[part])**2
            eta = max(abs(np.vdot(F[idx]*H, H)), abs(np.vdot(F[idx]*H, Tr)))
            loss = np.sum(a[count:]**2)
            lower = 1-loss-(np.sqrt(max(0.,1-mu))+np.sqrt(loss))**2
            assert np.vdot(H, Tr).real >= lower-tol
            gap = max(0.,p*lower-eta-np.sqrt(e*(p+eta)))
            assert np.sum(a[r:]**2) >= gap*gap/(p+eta)-tol


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for d_, l_, k_ in product([2, 3, 5, 7], [1, 3, 4], [1, 2, 4]):
        instrument_test(d_, l_, k_)
    print('36 stationary complex instrument tests passed, including unequal windows')
    # A non-spectral projection need not preserve column domination.
    rho = np.diag([1., 0.])
    proj = np.full((2, 2), 0.5)
    effect = np.diag([0., 1.])
    near(np.trace(effect @ rho), 0)
    near(np.trace(effect @ proj @ rho @ proj), 1/4)
    print('Negative control reproduced failure of column domination without commutation')

    for m_, h_ in [(4,1), (4,2), (5,2), (4,3)]:
        grouped_mask_test(m_, h_, 3)
    print('Rectangular masks, trimmed marginals and variable group sizes passed')
