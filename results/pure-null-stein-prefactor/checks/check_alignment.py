"""Diagnostic of the exceptional median alignment in the three-point example.

Use only the Fourier phase functions for the prediction. Independently
obtain the finite-copy value by polynomial convolution and scalar dual
maximization. Non-certified floating-point tests, including the tuned t.
"""
from math import log2, sqrt
from statistics import NormalDist

import numpy as np
from scipy.fft import irfft, next_fast_len, rfft
from scipy.optimize import brentq, minimize_scalar
from scipy.special import expit

from check_asymptotics import L, phase_functions


def phase(h, v):
    def equation(y):
        p, j = phase_functions(h, y)
        return y + p - j - v

    y = brentq(equation, v - 4 * h - 4, v + 4 * h + 4, xtol=2e-14)
    _, j = phase_functions(h, y)
    return y - v - log2(j), y, j


def alignment(h, t):
    mean_correction = h * 15 * t / (0.25 + 20 * t)
    return phase(h, -mean_correction)[0] - phase(h, h / 2 - mean_correction)[0]


def predicted(h, t, n):
    variance = 0.25 + 20 * t
    mean_correction = h * 15 * t / variance
    c = -mean_correction + log2(h * sqrt(variance) / (2 * NormalDist().pdf(0)))
    return c + phase(h, (n % 2) * h / 2 - mean_correction)[0]


def actual(h, t, n):
    # Probability generating polynomial for {0, 1, 5} raised to power n.
    law = np.array([0.5 + 4 * t, 0.5 - 5 * t, 0, 0, 0, t])
    assert abs(sum(law) - 1) < 1e-14 and min(law) >= 0
    size = next_fast_len(5 * n + 1, real=True)
    raw = irfft(rfft(law, n=size) ** n, n=size)[: 5 * n + 1]
    assert abs(sum(raw) - 1) < 1e-10
    assert np.abs(raw[raw < 0]).sum() < 1e-9
    keep = raw > 1e-14
    w = raw[keep]
    assert abs(w.sum() - 1) < 1e-9
    w /= w.sum()
    x = h * (np.flatnonzero(keep) - n / 2)

    def loss(c):
        a = w @ expit(L * (x - c))
        return 2 ** (-c) * (1 - 0.5 / a)

    dual = minimize_scalar(loss, bounds=(-3 * h, 3 * h), method="bounded",
                           options={"xatol": 1e-11})
    assert dual.success and -3 * h + 0.1 < dual.x < 3 * h - 0.1
    assert dual.fun < 0
    return -log2(-sqrt(n) * dual.fun)


def check_truncation():
    """Compare direct finite real-space sums to the infinite Fourier series."""
    for h in (0.25, 1, 3, 5, 8, 12, 16):
        for fraction in (0, 0.07, 0.25, 0.5, 0.73, 0.98, 1):
            y = h * fraction
            p, j = phase_functions(h, y)
            w = y + p - j
            for M in (1, 4, int(25 / h) + 1):
                grid = np.arange(-M, M + 1) * h
                u = L * (grid - y)
                truncated_j = h * np.sum(expit(u) * expit(-u))
                truncated_w = h * np.sum(expit(L * grid) - expit(u)) - truncated_j
                tail = h * 2 ** (-M * h) * (1 + 2 ** (-h)) / (1 - 2 ** (-h))
                delta = 1 / (1 + 2 ** (h / 2))
                assert -1e-12 <= j - truncated_j <= tail + 1e-12
                assert truncated_j >= h * delta ** 2 - 1e-12
                assert abs(w - truncated_w) <= (1 + L * h) * tail + 1e-12
    print("147 real-space truncations compared to the Fourier evaluations.")


def main():
    check_truncation()
    h = 8.0
    # m/h grows from 0 to 1/2 as t increases from 0 to 1/40.
    root = brentq(lambda t: alignment(h, t), 0.0, 1 / 40, xtol=1e-15)
    assert abs(alignment(h, root)) < 1e-11
    print(f"alignment t={root:.15f}")
    # Differential check of the formula used to count exceptional phases.
    step = 1e-5
    for v in np.linspace(-h, 2 * h, 101):
        _, _, j = phase(h, v)
        derivative = (phase(h, v + step)[0] - phase(h, v - step)[0]) / (2 * step)
        assert abs(derivative - (1 / (L * j) - 1)) < 3e-7
    print("     t            n       dual      predicted   sqrt(n)*(difference)")
    for t in (root, 0.020, 0.061):
        for n in (256, 257, 2048, 2049, 16384, 16385):
            got = actual(h, t, n)
            target = predicted(h, t, n)
            err = sqrt(n) * (got - target)
            print(f"{t:.10f} {n:6}  {got:11.7f} {target:11.7f} {err:12.7f}")
            assert abs(err) < 12


if __name__ == "__main__":
    main()
