"""Finite-copy vs. asymptotic Stein thresholds. Run with numpy and scipy.

The model is a sum of independent Bernoulli scores with specified gaps and
probabilities. Normalize diagonal weights 2^{-score} to realize each model as
a density matrix. This translates all scores by the same amount, which
cancels from both measured and predicted residuals. Probabilities are the
squared amplitudes of the pure state. No quantum system of exponential size
is constructed. These are floating-point diagnostics.
"""

from dataclasses import dataclass
from math import cos, exp, log, log2, pi, sin, sqrt
from statistics import NormalDist

import numpy as np
from scipy.optimize import brentq
from scipy.special import expit
from scipy.stats import binom

L = log(2)
LAM = pi / L
NORMAL = NormalDist()


@dataclass(frozen=True)
class Case:
    name: str
    components: tuple[tuple[float, float], ...]
    h: float | None
    eps: float
    sizes: tuple[int, ...]

    def cumulants(self) -> tuple[float, float, float]:
        mean = var = k3 = 0.0
        for d, r in self.components:
            v = d * d * r * (1 - r)
            mean += d * r
            var += v
            k3 += d * v * (1 - 2 * r)
        return mean, var, k3


def phase_functions(h: float | None, y: float) -> tuple[float, float]:
    """P and J from Fourier coefficients instead of the real-axis sum."""
    if h is None:
        return 0.0, 1 / L
    p, lj = 0.0, 1.0
    for j in range(1, 2000):
        w = 2 * pi * j / h
        e = exp(-LAM * w)
        if e < 1e-23:
            break
        csch = 2 * e / (1 - e * e)
        p += 2 * LAM * csch * sin(w * y)
        lj += 2 * LAM * csch * w * cos(w * y)
    else:
        raise ValueError("span too wide for this diagnostic")
    return p, lj / L


def prediction(case: Case, n: int) -> tuple[float, float]:
    mean, var, k3 = case.cumulants()
    z = NORMAL.inv_cdf(case.eps)
    p, phi = 1 - case.eps, NORMAL.pdf(z)
    mu = k3 / (6 * var)
    m = mu * (1 - z * z)
    s, N = sqrt(var), sqrt(n * var)
    v = 0 if case.h is None else (n * mean + N * z - m) % case.h

    def solve(y: float) -> float:
        P, J = phase_functions(case.h, y)
        return y + P - J - v

    width = 4 + 2 * (case.h or 0)
    y = brentq(solve, v - width, v + width)
    c = y - v - m
    _, J = phase_functions(case.h, y)
    first = c + log2(s * p / (phi * J))
    return c, first


def finite_copy(case: Case, n: int) -> tuple[float, float]:
    """Numerical solution of the original acceptance equation.

    Retain the binomial mass within 12 standard deviations plus 12 outcomes
    on each side per component. Check omitted mass separately via CDF and SF.
    """
    _, var, _ = case.cumulants()
    z = NORMAL.inv_cdf(case.eps)
    p = 1 - case.eps
    x = np.array([-sqrt(n * var) * z])
    weights = np.array([1.0])
    for gap, r in case.components:
        center = n * r
        width = 12 * sqrt(n * r * (1 - r)) + 12
        lower = max(0, int(center - width))
        upper = min(n, int(center + width) + 1)
        omitted = binom.cdf(lower - 1, n, r) + binom.sf(upper, n, r)
        assert omitted < 1e-20
        js = np.arange(lower, upper + 1)
        component = binom.pmf(js, n, r)
        x = (x[:, None] + gap * (js - center)).ravel()
        weights = (weights[:, None] * component).ravel()
    assert abs(weights.sum() - 1) < 1e-8
    weights /= weights.sum()

    def constraint(c: float) -> float:
        f = expit(L * (x - c))
        A = (weights * f).sum()
        B = (weights * f * f).sum()
        return A**2 - p * B

    c = brentq(constraint, -60, 60, xtol=2e-13)
    f = expit(L * (x - c))
    B = (weights * f**2).sum()
    K = (weights * f * expit(-L * (x - c))).sum()
    assert abs(constraint(c)) / B < 2e-12

    # Optimize the published harmonic lower bound independently and
    # compare the exact finite-n sandwich for the harmonic bound.
    def harmonic_constraint(t: float) -> float:
        g = expit(L * (x - t))
        return (weights * g * (2 - g)).sum() - p

    t = brentq(harmonic_constraint, -60, 60, xtol=2e-13)
    first_opt = (weights * f).sum()
    first_harm = (weights * expit(L * (x - t))).sum()
    ratio = 2 ** (c - t) * (p - first_harm) * B / K
    assert t < c
    assert first_opt - 1e-10 <= ratio <= first_harm + 1e-10 < p
    return c, c + log2(B / (sqrt(n) * K))


def main() -> None:
    sizes = (256, 1024, 4096, 16384)
    cases = (
        Case("median-even", ((8, .5),), 8, .5, (2500, 10000, 40000)),
        Case("median-odd", ((8, .5),), 8, .5, (2501, 10001, 40001)),
        Case("skew-low", ((12, .23),), 12, .11, sizes),
        Case("skew-high", ((6, .07),), 6, .93, sizes),
        Case("lattice-gaps", ((10, .4), (15, .12)), 5, .76, sizes[:3]),
        Case("nonlattice", ((8, .31), (8 * sqrt(2), .21)), None, .18, sizes[:3]),
        Case("near-lattice", ((8, .5), (16 + 1e-6 * sqrt(2), .5)), None, .5, sizes[:3]),
    )
    print("case              n      c_n      c_*    finite   formula   difference")
    for case in cases:
        for n in case.sizes:
            c, actual = finite_copy(case, n)
            opt, leading = prediction(case, n)
            error = actual - leading
            print(f"{case.name:15s} {n:5d} {c:8.4f} {opt:8.4f} {actual:9.5f} "
                  f"{leading:9.5f} {error:11.5f}")
            if case.name != "near-lattice":
                # Regression thresholds for these particular parameter values.
                assert abs(error) < 0.3
                if n == case.sizes[-1]:
                    assert abs(error) < 0.05
    print("The last three rows illustrate slow convergence near a lattice.")


if __name__ == "__main__":
    main()
