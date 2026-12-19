#!/usr/bin/env python3
"""Replay in the orthonormal Fock basis and the original physical phase.

Use signed radicals with exact rational coefficients for the Hamiltonian,
the block solves and the density matrix. Only real channel overlaps enter
this script. The independent channels.py also treats complex overlaps.
"""

from fractions import Fraction as Q
from itertools import product
from math import gcd
from collections import defaultdict

if not __debug__:
    raise SystemExit("Run Python without -O so that all exact checks are enabled.")


# Represent q times sqrt(r) with signed square-free r and sqrt(-1) = i.
# Addition checks that nonzero terms have the same radical.
class Radical:
    def __init__(self, q=0, r=1):
        self.q, self.r = Q(q), r if q else 1

    def __neg__(self):
        return Radical(-self.q, self.r)

    def __add__(self, other):
        y = coerce(other)
        if not self.q:
            return y
        if not y.q:
            return self
        assert self.r == y.r, (self, y)
        return Radical(self.q + y.q, self.r)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, other):
        y = coerce(other)
        g = gcd(self.r, y.r)
        if self.r < 0 and y.r < 0:
            g = -g
        return Radical(g * self.q * y.q, (self.r * y.r) // (g * g))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = coerce(other)
        return self * Radical(1 / (y.q * y.r), y.r)

    def dagger(self):
        return -self if self.r < 0 else self

    def __eq__(self, other):
        y = coerce(other)
        return self.q == y.q and self.r == y.r

    def __repr__(self):
        return str(self.q) if self.r == 1 else f"{self.q}*sqrt({self.r})"


def coerce(v):
    return v if isinstance(v, Radical) else Radical(v)


def root(n):
    assert n >= 1
    k = 2
    while k * k <= n:
        if n % (k * k) == 0:
            return k * root(n // (k * k))
        k += 1
    return Radical(1, n)


IMAG = Radical(1, -1)


def solve(A, y):
    # The Sylvester matrix has positive Hermitian part, so all leading
    # principal minors are nonzero and no pivot exchanges are needed.
    B = [a + [b] for a, b in zip(A, y)]
    for j in range(len(B)):
        B[j] = [v / B[j][j] for v in B[j]]
        for k, r in enumerate(B):
            if k != j and r[j] != 0:
                B[k] = [v - r[j] * w for v, w in zip(r, B[j])]
    x = [r[-1] for r in B]
    assert all(sum(a * b for a, b in zip(row, x)) == b for row, b in zip(A, y))
    return x


def moments(xi=1, upper=2, sign=-15, order=8, M=8):
    """Return coefficient lists for the mean and pair moments.

    M is a total excitation cutoff and xi is a real overlap. The exchange
    and decay upper transition has weight upper times sqrt(2). The control
    keeps its sqrt(2) ratio and drive z = sign times i/sqrt(55).
    """
    H = defaultdict(Radical)
    drive = defaultdict(Radical)
    d = [Radical(0), Radical(1), upper * root(2)]
    g = root(55) / 7
    z = IMAG * sign / root(55)
    sectors = [[(m - s, s) for s in range(min(m, 2) + 1)] for m in range(M + 1)]
    states = sum(sectors, [])
    for ell, s in states:
        i = ell, s
        if s > 0:
            k = ell + 1, s - 1
            H[i, k] = H[k, i] = g * root(ell + 1) * d[s]
            k = ell, s - 1
            drive[i, k] = z * root(s)
            drive[k, i] = drive[i, k].dagger()
        if ell > 0:
            k = ell - 1, s
            drive[i, k] = drive[k, i] = root(ell)

    def damp(i):
        ell, s = i
        return ell + Q(5, 7) * d[s] * d[s]

    def sylv(i, j, p, q):
        r = Radical()
        if i == p and j == q:
            r = damp(i) + damp(j)
        if j == q:
            r += IMAG * H[i, p]
        if i == p:
            r -= IMAG * H[q, j]
        return r

    def source(i, j):
        a, b = i
        c, h = j
        t = -IMAG * sum(
            drive[i, k] * prev[k, j] - prev[i, k] * drive[k, j] for k in states
        )
        t += 2 * root(a + 1) * root(c + 1) * rho[(a + 1, b), (c + 1, h)]
        if b < 2 and h < 2:
            t += (
                Q(10, 7)
                * d[b + 1]
                * d[h + 1]
                * (1 if b == h else xi)
                * rho[(a, b + 1), (c, h + 1)]
            )
        return t

    vacuum = (0, 0)
    rho = defaultdict(Radical)
    rho[vacuum, vacuum] = Radical(1)
    first = []
    second = []
    print(
        "xi", xi, "upper multiplier", upper, "drive phase numerator", sign, "cutoff", M
    )
    for k in range(1, order + 1):
        # For this order the drive acts on the preceding coefficient.
        # The recycling terms at the same order are available in descending
        # sector sum. Solve all non-vacuum Sylvester equations.
        prev, rho = rho, defaultdict(Radical)
        for t in range(2 * M, 0, -1):
            for m in range(max(0, t - M), min(t, M) + 1):
                pairs = list(product(sectors[m], sectors[t - m]))
                y = [source(i, j) for i, j in pairs]
                if all(b == 0 for b in y):
                    continue
                A = [[sylv(i, j, p, q) for p, q in pairs] for i, j in pairs]
                rho.update(zip(pairs, solve(A, y)))
        rho[vacuum, vacuum] = -sum(rho[i, i] for i in states if i != vacuum)
        assert source(vacuum, vacuum) == 0
        assert sum(rho[i, i] for i in states) == 0
        assert all(
            rho[i, j] == rho[j, i].dagger() for i, j in product(states, repeat=2)
        )
        if k == 1:
            print("coherences", rho[(1, 0), vacuum], rho[(0, 1), vacuum])
        first.append(sum(i[0] * rho[i, i] for i in states))
        second.append(sum(i[0] * (i[0] - 1) * rho[i, i] for i in states))
        if k % 2 == 0:
            print(k, first[-1], second[-1])
        else:
            assert first[-1] == second[-1] == 0
    return first, second


if __name__ == "__main__":
    a, b = moments()
    assert a[1] == Q(49, 81) and b[3] == b[5] == 0
    assert b[7] == Q(
        6514846097501164807384569567602093, 27585256979795040521190793260748800
    )
    assert b[7].r == 1 and b[7].q >= Q(230021324701, 26444919025800) > 0
    normalized = b[7] / (a[1] * a[1] * a[1] * a[1])
    assert normalized == Q(
        7414636731728491981119584341773, 4204428742538491163113975500800
    )
    print("Quadratic coefficient in mean photon number", normalized)
    assert moments(M=4) == (a, b)
    for x in [Q(-1, 5), 0, 1]:
        a, b = moments(xi=x, order=6, M=3)
        assert b[5] == (1 - x) * Q(148120091, 7918602120)
    assert moments(sign=15, order=4, M=2)[1][3] == Q(8357881, 1679616)
    assert moments(upper=1, order=4, M=2)[1][3] == Q(2401, 6561)
    print("Physical-basis checks passed.")
