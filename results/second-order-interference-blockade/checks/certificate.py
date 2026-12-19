#!/usr/bin/env python3
"""Check the three-coordinate reduction and the six-coordinate dual certificate."""

from fractions import Fraction
from itertools import product

if not __debug__:
    raise SystemExit("Run Python without -O so that all exact checks are enabled.")


G49 = [
    [0, 0, 0, 0, 0, 0],
    [49, -49, 49, 0, 0, 0],
    [-105, -55, -35, 0, 0, 0],
    [0, 98, 0, -98, 98, 0],
    [0, -105, 49, -55, -84, 49],
    [0, 0, -420, 0, -440, -280],
]
V9 = [9, -7, -16, 0, 7, 13]
A9 = [-7, 0, 7, 0, 0, -7]
R1_9 = [-16, 7, 0, 0, 0, 0]
R2_9 = [0, 0, 13, 0, -7, 0]
R9 = [x + y for x, y in zip(R1_9, R2_9)]
# W6 is the full six-coordinate witness used by Lean.
W6 = [
    [184877, 792330, 369754, 1241660, 1056440, 184877],
    [792330, 4383540, 1584660, 8990520, 5515440, 792330],
    [369754, 1584660, 739508, 2483320, 2112880, 369754],
    [1241660, 8990520, 2483320, 29508080, 10764320, 1241660],
    [1056440, 5515440, 2112880, 10764320, 7024640, 1056440],
    [184877, 792330, 369754, 1241660, 1056440, 184877],
]
DEN = 142197120

# Three-coordinate reduction. M2_49 is 49 times the scaled ket block.
M2_49 = [[98, -98, 0], [55, 84, -49], [0, 440, 280]]
F = [[0, 0, 0, 1, 0, 0], [0, 1, 0, 0, 1, 0], [1, Fraction(-10, 7), 2, 0, 0, 1]]
W = [
    [29508080, 10764320, 1241660],
    [10764320, 7024640, 1056440],
    [1241660, 1056440, 184877],
]
h = [0, -7, 26]


def matvec(A, v):
    return [sum(x * y for x, y in zip(row, v)) for row in A]


def reduced():
    for i, j in product(range(3), range(6)):
        assert sum(F[i][k] * G49[k][j] for k in range(6)) == -sum(
            M2_49[i][k] * F[k][j] for k in range(3)
        )
    for v in [V9, A9, R9]:
        assert matvec(F, v) == [0, 0, 0]
    assert matvec(F, R2_9) == h
    assert matvec(F, R1_9) == [-x for x in h]
    for i, j in product(range(3), repeat=2):
        assert W[i][j] == W[j][i]
        assert sum(M2_49[k][i] * W[k][j] + W[i][k] * M2_49[k][j] for k in range(3)) == (
            49 * DEN * (i == j == 0)
        )
    assert sum(x * y for x, y in zip(h, matvec(W, h))) == 84640052
    for i, j in product(range(6), repeat=2):
        assert W6[i][j] == sum(
            F[r][i] * W[r][s] * F[s][j] for r, s in product(range(3), repeat=2)
        )


if __name__ == "__main__":
    reduced()
    for i, j in product(range(6), repeat=2):
        assert W6[i][j] == W6[j][i]
        assert sum(G49[k][i] * W6[k][j] + W6[i][k] * G49[k][j] for k in range(6)) == (
            -49 * DEN * (i == j == 3)
        )
    for v in [V9, A9, R9]:
        assert all(sum(x * y for x, y in zip(row, v)) == 0 for row in W6)
    print("All projection and dual identities passed.")
    split = sum(R2_9[i] * W6[i][j] * R2_9[j] for i, j in product(range(6), repeat=2))
    print("Upper transition quadratic form =", split)
    c6 = Fraction(2 * 14 * split, 11 * 81 * DEN)
    assert c6 == Fraction(148120091, 7918602120)
    print("Pair coefficient at degree six =", c6, "times (1 - Re(overlap)).")
    coeff = c6 / Fraction(49, 81) ** 3
    assert coeff == Fraction(101979, 1206920)
    print(
        "Linear coefficient in mean photon number =", coeff, "times (1 - Re(overlap))."
    )
