"""Integer consistency tests for the separate shift register.

Run with Python 3.10+ without optimization. Uses integer arithmetic only.
Every finite check is supplementary to the analytical estimates.
"""
from itertools import product


def bit(word: int, k: int, j: int) -> int:
    """Coordinate 0 is the oldest bit."""
    assert 0 <= j < k
    return (word >> (k - j - 1)) & 1


def bias_bit(register: int, k: int, m: int) -> int:
    return (bit(register, k, 0) + sum(
        bit(register, k, b) * bit(register, k, k - b)
        for b in range(1, m + 1))) % 2


def check_process(k: int, m: int) -> None:
    assert 3 * m <= k
    d = 2 ** k
    cursor = range(d)
    a, b = 2, 5  # bias a/b
    bias = [bias_bit(x, k, m) for x in cursor]

    # Sum all incoming weights and verify state update explicitly.
    incoming = [0] * d
    for x in cursor:
        for y in range(2):
            incoming[(2 * x + y) % d] += b + a * (-1) ** (bias[x] ^ y)
    assert incoming == [2 * b] * d

    # Compare predictive laws at the newest differing position by appending
    # a shared string of zeroes which has strictly positive probability.
    for x in cursor:
        for xp in range(x):
            z = x ^ xp
            q = k - (z & -z).bit_length()
            assert 0 <= q < k
            u, v = (x << q) % d, (xp << q) % d
            assert u ^ v == d // 2 and bias[u] != bias[v]

    # Compute probabilities by explicit forward state updates, independent
    # of the cut expression. Test both coordinate permutations and all moments.
    columns = [0] * d
    signs_by_column = [bytearray(d) for _ in cursor]
    signs_masses = [0] * d
    moments = [0] * k
    pair = [[0] * k for _ in range(k)]
    for x in cursor:
        row_seen = bytearray(d)
        row_mass = 0
        for y in cursor:
            r, w, mass = x, 0, 1
            for j in range(k):
                c = bit(y, k, j)
                u = c ^ bias[r]
                w = 2 * w + u
                mass *= b + a if u == 0 else b - a
                r = (2 * r + c) % d
                if m <= j < 2 * m:
                    # The time windows in the simple proof.
                    v = bit(x, k, j) ^ c
                    for t in range(1, m + 1):
                        v ^= bit(x, k, j + t) & bit(y, k, j - t)
                    assert u == v
            assert r == y
            assert not row_seen[w] and not signs_by_column[y][w]
            signs_by_column[y][w] = row_seen[w] = 1
            row_mass += mass
            columns[y] += mass
            signs_masses[w] += mass
        assert row_mass == (2 * b) ** k and all(row_seen)
    assert columns == [(2 * b) ** k] * d and all(map(all, signs_by_column))

    for w, mass in enumerate(signs_masses):
        assert mass == d * (b + a) ** (k - w.bit_count()) * (b - a) ** w.bit_count()
        for i in range(k):
            wi = (-1) ** bit(w, k, i)
            moments[i] += wi * mass
            for j in range(k):
                pair[i][j] += wi * (-1) ** bit(w, k, j) * mass
    den = d * (2 * b) ** k
    assert sum(signs_masses) == den
    assert all(t * b == a * den for t in moments)
    for i, j in product(range(k), repeat=2):
        assert pair[i][j] * b * b == den * (b * b if i == j else a * a)
    print(f'K={k}, m={m}, checked {d*d} adjacent block pairs, both marginals, '
          'predictive distinction, two permutations and all sign moments through order two')


def gf2_rank(rows: list[int]) -> int:
    pivots = {}
    for y in rows:
        while y:
            col = y.bit_length()
            if col in pivots:
                y ^= pivots[col]
            else:
                pivots[col] = y
                break
    return len(pivots)


def cross_rows(k: int, m: int, j: int) -> list[int]:
    """Build the cross matrix using actual time locations relative to 0."""
    rows = [0] * k
    for b in range(1, m + 1):
        first, second = sorted((j - k + b, j - b))
        if first < 0 <= second:
            rows[k + first] ^= 1 << second
    return rows


def check_ranks(k: int, m: int, all_subsets: bool) -> None:
    mats = [cross_rows(k, m, j) for j in range(k)]
    ranks = [gf2_rank(a) for a in mats]
    assert ranks == [min(m, j, k - 1 - j) for j in range(k)]
    assert sum(ranks) == m * (k - m - 1)
    for i in range(k):
        for j in range(i):
            both = [a ^ b for a, b in zip(mats[i], mats[j])]
            assert gf2_rank(both) >= max(ranks[i], ranks[j])
    if all_subsets:
        # Gray-order traversal checks all products of the sign matrices.
        accumulator = [0] * k
        prev = 0
        for t in range(1, 1 << k):
            g = t ^ (t >> 1)
            flip = (prev ^ g).bit_length() - 1
            accumulator = [a ^ b for a, b in zip(accumulator, mats[flip])]
            assert gf2_rank(accumulator) >= min(
                ranks[j] for j in range(k) if (g >> j) & 1)
            prev = g
    print(f'K={k}, m={m}, all pair ranks' +
          (f' and {(1 << k)-1} nonempty subset ranks' if all_subsets else ''))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for K in range(3, 10):
        check_process(K, K // 3)
    for m_ in (1, 2, 3, 4, 5, 8, 24, 64):
        check_ranks(3*m_, m_, all_subsets=(m_ <= 5))
