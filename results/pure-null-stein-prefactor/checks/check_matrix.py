"""Small complex-matrix diagnostics, with an independent spectral dual.

Run with Python, numpy and scipy. No downloaded data or SDP package.
This checks finite instances to floating-point tolerance only.
"""

from math import exp

import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.special import expit


def tensor_power(x: np.ndarray, n: int) -> np.ndarray:
    out = x
    for _ in range(1, n):
        out = np.kron(out, x)
    return out


def spectral_dual(u: np.ndarray, sigma: np.ndarray, p: float) -> float:
    """Maximize b*p - tr[(b|u><u| - sigma)_+] directly.

    Testing with u bounds this objective by <u,sigma u> - b*(1-p).
    Thus b beyond the selected upper endpoint cannot improve upon b=0.
    No resolvent equation, score coordinates or moment identity is used.
    """
    rho = np.outer(u, u.conj())
    limit = float(np.vdot(u, sigma @ u).real / (1 - p))

    def obj(b: float) -> float:
        eig = np.linalg.eigvalsh(b * rho - sigma)
        return float(np.maximum(0, eig).sum() - b * p)

    fit = minimize_scalar(obj, method="bounded", bounds=(0, limit),
                          options={"xatol": 1e-14, "maxiter": 300})
    assert fit.success
    return -fit.fun


def threshold_test(u: np.ndarray, sigma: np.ndarray, p: float) -> tuple[float, str]:
    """Interior projector or the scaled endpoint effect for small powers."""
    eig, basis = np.linalg.eigh(sigma)
    weights = abs(basis.conj().T @ u)**2
    assert min(eig) > 0 and abs(weights.sum() - 1) < 2e-12
    v_inf = np.linalg.solve(sigma, u)
    inv = float(np.vdot(u, v_inf).real)
    limit = inv**2 / float(np.vdot(v_inf, v_inf).real)
    if p <= limit + 1e-12:
        v = v_inf / np.linalg.norm(v_inf)
        effect = (p / limit) * np.outer(v, v.conj())
        value = p / inv
        tag = "endpoint"
    else:
        def curve(log_t: float) -> float:
            f = expit(-log_t - np.log(eig))
            return float((weights @ f)**2 / (weights @ f**2) - p)

        log_t = brentq(curve, -35, 40, xtol=2e-14)
        T = exp(log_t)
        v = np.linalg.solve(np.eye(len(u)) + T * sigma, u)
        A = float(np.vdot(u, v).real)
        B = float(np.vdot(v, v).real)
        effect = np.outer(v, v.conj()) / B
        value = (A - B) / (T * B)
        H = np.outer(u, u.conj()) - T * A * sigma
        spectrum = np.linalg.eigvalsh(H)
        assert np.all(spectrum[:-1] < 0)
        assert abs(spectrum[-1] - A) < 2e-11
        assert np.linalg.norm(H @ v - A * v) < 2e-11
        tag = "interior"

    effect_spec = np.linalg.eigvalsh(effect)
    assert min(effect_spec) > -2e-11 and max(effect_spec) < 1 + 2e-11
    assert abs(np.vdot(u, effect @ u) - p) < 2e-11
    assert abs(np.trace(sigma @ effect) - value) < 2e-11
    return value, tag


def main() -> None:
    rng = np.random.default_rng(20261219)
    cases = (
        # repeated eigenvalues with zeros in the amplitude vector
        ((.40, .40, .12, .08), (.6, 0, .4, 0), (1, 2, 3)),
        # uniform amplitudes and a binary lattice
        ((.9, .1), (.5, .5), (1, 2, 3, 4, 5)),
        # three noncommensurate spectral values
        ((.51, .33, .16), (.23, .18, .59), (1, 2, 3, 4)),
        # null in one degenerate eigenspace, V=0 as a negative control
        ((.48, .26, .26), (0, .69, .31), (1, 2)),
    )
    counts = {"interior": 0, "endpoint": 0}
    max_gap = 0.0
    for eig, probs, copies in cases:
        d = len(eig)
        unitary, _ = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d)))
        s = unitary @ np.diag(eig) @ unitary.conj().T
        phases = np.exp(2j * np.pi * rng.random(d))
        v = unitary @ (np.sqrt(probs) * phases)
        for n in copies:
            u, sigma = tensor_power(v, n), tensor_power(s, n)
            denom = sum(w / a**2 for w, a in zip(probs, eig))
            endpoint = (sum(w / a for w, a in zip(probs, eig))**2 / denom)**n
            targets = [.05, .25, .6, .9, .97]
            if 1e-3 < endpoint < .999:
                targets += [endpoint, endpoint * .99, endpoint + .01 * (1 - endpoint)]
            for p in targets:
                dual = spectral_dual(u, sigma, p)
                primal, tag = threshold_test(u, sigma, p)
                gap = abs(primal - dual)
                assert gap < 2e-8, (eig, probs, n, p, dual, primal, gap)
                if len({a for a, w in zip(eig, probs) if w}) == 1:
                    assert abs(primal - p * .26**n) < 1e-12
                counts[tag] += 1
                max_gap = max(max_gap, gap)
    print(f"Checked {sum(counts.values())} complex-matrix cases: {counts}")
    print(f"Maximum absolute difference against numerical spectral dual {max_gap:.3g}")


if __name__ == "__main__":
    main()
