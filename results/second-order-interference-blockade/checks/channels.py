#!/usr/bin/env python3
"""Independent real and imaginary dyad calculation for complex overlaps.

Use the physical drive z = -15i/sqrt(55). Kets are scaled by sqrt(ell!) h_s
with h = (1, 1/sqrt(55), sqrt(2)/55). The matter jump d has weights
(1,4)/sqrt(55), so its dissipator is 2/77 times that of the (1,4) shift.
The trace includes the squared ket weights. Cutoff three suffices through
degree six by counting drive shifts in the proof.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise SystemExit("Run Python without -O so that all exact checks are enabled.")


def add(*terms):
    out = defaultdict(F)
    for multiplier, row in terms:
        for i, x in row.items():
            out[i] += multiplier * x
    return {i: x for i, x in out.items() if x}


def eliminate(matrix, rhs):
    """Sparse elimination with row pivoting. Keep all entries exact."""
    a = [dict(row) for row in matrix]
    b = list(rhs)
    n = len(b)
    for k in range(n):
        pivot = next(j for j in range(k, n) if a[j].get(k))
        a[k], a[pivot] = a[pivot], a[k]
        b[k], b[pivot] = b[pivot], b[k]
        x = F(a[k][k])
        a[k] = {j: y / x for j, y in a[k].items()}
        b[k] /= x
        for i in range(k + 1, n):
            if k in a[i]:
                t = a[i][k]
                a[i] = add((1, a[i]), (-t, a[k]))
                b[i] -= t * b[k]
    for k in reversed(range(n)):
        b[k] -= sum((x * b[j] for j, x in a[k].items() if j > k), F(0))
    assert all(isinstance(z, F) for z in b)
    assert apply(matrix, b) == list(rhs)
    return b


def apply(a, x):
    return [sum((c * x[j] for j, c in row.items()), F(0)) for row in a]


def master(limit, imaginary=-15):
    states = [(m - s, s) for m in range(limit + 1) for s in range(min(m, 2) + 1)]
    weight = {
        (ell, s): factorial(ell) * (F(1), F(1, 55), F(2, 55**2))[s] for ell, s in states
    }
    pairs = sorted(
        ((i, j) for i in states for j in states), key=lambda ij: sum(ij[0]) + sum(ij[1])
    )
    idx = {p: 2 * k for k, p in enumerate(pairs)}
    assert idx[(0, 0), (0, 0)] == 0
    # Columns of H0 and the drive store (target, real part, imaginary part).
    h0 = defaultdict(list)
    drive = defaultdict(list)
    jumps = [dict(), dict()]
    for ell, s in states:
        i = ell, s
        if ell:
            jumps[0][i] = ((ell - 1, s), F(ell))
            drive[i].append(((ell - 1, s), F(ell), F(0)))
        if s:
            jumps[1][i] = ((ell, s - 1), F((1, 4)[s - 1]))
            # g a^dagger d, with g=sqrt(55)/7.
            h0[i].append(((ell + 1, s - 1), F((1, 4)[s - 1], 7), F(0)))
            drive[i].append(((ell, s - 1), F(0), F(-imaginary * s, 55)))
        if ell and s < 2:
            # g d^dagger a, including the photon annihilation factor ell.
            h0[i].append(((ell - 1, s + 1), F(55 * (s + 1) * ell, 7), F(0)))
        if ell + s < limit:
            drive[i].append(((ell + 1, s), F(1), F(0)))
            if s < 2:
                drive[i].append(((ell, s + 1), F(0), F(imaginary)))
    for op in [drive, h0]:
        for i in states:
            for j, x, y in op[i]:
                scale = weight[j] / weight[i]
                assert (i, scale * x, -scale * y) in op[j]

    def rows():
        return [defaultdict(F) for _ in range(2 * len(pairs))]

    def add(a, p, q, i, j, x, y):
        # Add x+iy times the dyad at (i,j) to the output dyad at (p,q).
        u, v = idx[p, q], idx[i, j]
        if x:
            a[u][v] += x
            a[u + 1][v + 1] += x
        if y:
            a[u][v + 1] -= y
            a[u + 1][v] += y

    def commutator(op):
        a = rows()
        for i, j in pairs:
            # -i H |i><j| + i |i><j| H
            for p, x, y in op[i]:
                add(a, p, j, i, j, y, -x)
            for q, x, y in op[j]:
                add(a, i, q, i, j, y, x)
        return a

    zero = commutator(h0)
    first = commutator(drive)
    for jump, rate in zip(jumps, [F(2), F(2, 77)]):
        # Reconstruct the anticommutator from the actual jump matrix.
        norm2 = {i: x * x * weight[p] / weight[i] for i, (p, x) in jump.items()}
        for i, j in pairs:
            damping = -rate * (norm2.get(i, 0) + norm2.get(j, 0)) / 2
            add(zero, i, j, i, j, damping, 0)
            if i in jump and j in jump:
                (p, x), (q, y) = jump[i], jump[j]
                add(zero, p, q, i, j, rate * x * y, 0)
    trace = [{idx[i, i] + s: value for i, value in weight.items()} for s in (0, 1)]
    for op in [zero, first]:
        for part in trace:
            test = defaultdict(F)
            for row, w in part.items():
                for j, value in op[row].items():
                    test[j] += w * value
            assert not any(test.values())
    return zero, first, trace, idx, weight


def test(real, imag):
    assert real**2 + imag**2 <= 1
    zero, first, trace, idx, weight = master(3)
    for ((n, s), (k, t)), source in idx.items():
        if not (s and t and s != t):
            continue
        target = idx[(n, s - 1), (k, t - 1)]
        # In these ket coordinates the matter jump has coefficients 1,4
        # and rate 2/77. The coefficient from each crossed term is 8/77.
        rate = F(8, 77)
        assert zero[target][source] == zero[target + 1][source + 1] == rate
        assert not zero[target][source + 1] and not zero[target + 1][source]
        phase = imag if s == 1 else -imag
        zero[target][source] = zero[target + 1][source + 1] = rate * real
        zero[target][source + 1] = -rate * phase
        zero[target + 1][source] = rate * phase
    aug = trace + zero[2:]
    rho = [F(1)] + [F(0)] * (len(zero) - 1)
    pairs = []
    for degree in range(1, 7):
        rhs = [-x for x in apply(first, rho)]
        rho = eliminate(aug, [F(0), F(0)] + rhs[2:])
        assert apply(zero, rho) == rhs
        assert apply(trace, rho) == [0, 0]
        for (i, j), p in idx.items():
            q = idx[j, i]
            assert rho[p] == rho[q] and rho[p + 1] == -rho[q + 1]
        pairs.append(
            sum(w * i[0] * (i[0] - 1) * rho[idx[i, i]] for i, w in weight.items())
        )
        if degree == 1:
            photon = idx[(1, 0), (0, 0)]
            matter = idx[(0, 1), (0, 0)]
            assert rho[photon : photon + 2] == [0, F(7, 9)]
            assert rho[matter : matter + 2] == [F(-112, 9), 0]
        if degree == 2:
            assert sum(w * i[0] * rho[idx[i, i]] for i, w in weight.items()) == F(
                49, 81
            )
    assert not any(pairs[:5])
    assert pairs[5] == F(148120091, 7918602120) * (1 - real)
    print(
        "overlap (real,imag) =",
        real,
        imag,
        "pair coefficient at degree six =",
        pairs[5],
    )


if __name__ == "__main__":
    for re, im in [
        (1, 0),
        (0, 0),
        (0, 1),
        (F(3, 5), F(4, 5)),
        (F(3, 5), F(-4, 5)),
        (F(-1, 4), F(-2, 3)),
        (F(99, 101), F(20, 101)),
    ]:
        test(re, im)
    print("Complex overlap checks passed.")
