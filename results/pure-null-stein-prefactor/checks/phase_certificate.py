"""Rigorous separation of the two Stein corrections for (|+>, diag(256,1)/257).

Run with Python 3.10+ and no dependencies. All comparisons use exact Fractions.
The decimal display of the common-shifted residual is for orientation only.
"""

from fractions import Fraction as Q
import math

H = 8
B = Q(2**H)
M = 7
ONE = Q(1)
FOUR = Q(4)


def enclose(v: int, steps: int = 36) -> tuple[Q, Q, Q, Q]:
    # The variable r = 2^c lies in [1,4]. For v=0 or h/2 the primitive
    # P(v) vanishes. Evaluate (W(v+c)-v)/h by the integral of each term.
    assert v in (0, H // 2)
    a = [Q(2**v) * B ** (-j) for j in range(-M, M + 1)]
    tail_r = Q(2**v) * B ** (-M - 1) / (1 - 1 / B)
    tail_l = Q(1, 2**v) * B ** (-M - 1) / (1 - 1 / B)
    # Right tail entails a_j < 1 and sum a_j = tail_r.
    # Left tail entails a_j > 1 and sum 1/a_j = tail_l.
    werr = 17 * tail_r + 3 * tail_l

    def sign(r: Q) -> int:
        assert ONE <= r <= FOUR
        partial = sum(1 / (1 + x) - (1 + 2 * r * x) / (1 + r * x)**2 for x in a)
        if partial < -werr:
            return -1
        if partial > werr:
            return 1
        raise ArithmeticError("Increase M to certify the sign")

    def jr(r: Q) -> Q:
        return H * sum(x / (1 + r * x)**2 for x in a)

    lo, hi = ONE, FOUR
    assert sign(lo) < 0 < sign(hi)
    for _ in range(steps):
        mid = (lo + hi) / 2
        if sign(mid) > 0:
            hi = mid
        else:
            lo = mid
    # J(v+c)/r decreases in r. Its omitted tail is positive and at most
    # H times the sum of right a_j and left 1/a_j, since r >= 1.
    lower = 1 / (jr(lo) + H * (tail_l + tail_r))
    upper = 1 / jr(hi)
    return lo, hi, lower, upper


def finite_gap_checks() -> None:
    """Check the rational estimates in the finite qubit gap proof and direct small-size instances."""
    assert Q(9, 16) < 6 / (3 + Q(1, 16))**2
    assert 3 * (Q(16, 19**2) + Q(16, 49**2) + Q(10, 9 * 4080)) < Q(5, 32)
    assert Q(1, 2) - Q(5, 32) == Q(11, 32)
    assert Q(5, 32) / (3 * Q(11, 32)) == Q(5, 33)
    assert Q(1, 6) / Q(5, 33) == Q(11, 10)

    # Sum unpaired finite spectral sites at T=3(257/16)^N.
    def trial(N: int) -> tuple[Q, Q]:
        A = B2 = Q(0)
        for k in range(N + 1):
            w = Q(math.comb(N, k), 2**N)
            f = 1 / (1 + 3 * Q(16**N, 256**k))
            A += w * f
            B2 += w * f * f
        return A, B2

    for n in (*range(16), 31, 63):
        a = Q(math.comb(2*n + 1, n + 1), 2**(2*n + 1))
        assert a == Q(math.comb(2*n + 2, n + 1), 2**(2*n + 2))
        A, B2 = trial(2*n + 1)
        assert A*A / B2 > Q(1, 2)
        assert (A - B2) / (3 * B2) < 5 * a / 33
        A, _ = trial(2*n + 2)
        assert (Q(1, 2) - A) / (3 * A) > a / 6
    print("Finite-gap constants and 18 adjacent pairs checked with exact fractions.")


def main() -> None:
    finite_gap_checks()
    even, odd = enclose(0), enclose(H // 2)
    assert even[3] < odd[2]
    print("Exact rational inequalities certified for the two phase factors.")
    scale = 10**8
    for v, data in zip((0, H // 2), (even, odd)):
        lo, hi, lower, upper = data
        lb = math.floor(scale * lower)
        ub = math.ceil(scale * upper)
        assert Q(lb, scale) < lower < upper < Q(ub, scale)
        print(f"v={v}  {lb}/{scale} < 2^F(v) < {ub}/{scale}")
        residual = math.log2(math.sqrt(2 * math.pi) * 2 * float((lower + upper) / 2))
        shift = math.log2(float((lo + hi) / 2))
        print(f"  approximate shift {shift:.8f} bits, residual {residual:.8f} bits")


if __name__ == "__main__":
    main()
