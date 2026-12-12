#!/usr/bin/env python3
"""
Pure-Python-stdlib zero-float verifier for exact rational 3-copy SU(2) + PPT
LDL^T infeasibility certificates for a supplied detection depth (K = 2).
Adapted from Chucheng Xiang, pi-qec-t3-exact, MIT, commit a749faf1a911ca17505086b22d49a340f5b09651.
The allowed (n, depth) pairs refer to the current target and validation controls.

Dependencies: Python 3 standard library only (`gzip`, `json`, `math`, `fractions`,
`functools`, `pathlib`, `sys`, `time`). Zero third-party packages and zero floats.

Regenerates all angular-momentum Racah 6j, S_3 representation, lifted detection,
MacWilliams, and partial-time-reversal coefficients from integer factorials and verifies:
  1. y^T b < 0 (exact Fraction)
  2. Every scalar multiplier lam_i >= 0 (exact Fraction)
  3. Every PPT dual block Q_k has all exact rational LDL^T pivots strictly > 0
  4. Every seed slack block S_J has all exact rational LDL^T pivots strictly > 0
"""
import gzip
import json
import math
import sys
import time
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


_F = [math.factorial(k) for k in range(250)]


def _tri(a2: int, b2: int, c2: int) -> bool:
    return (
        a2 >= 0
        and b2 >= 0
        and c2 >= 0
        and (a2 + b2 + c2) % 2 == 0
        and a2 + b2 >= c2
        and a2 + c2 >= b2
        and b2 + c2 >= a2
    )


@lru_cache(maxsize=None)
def _d2(a2: int, b2: int, c2: int) -> Fraction:
    if not _tri(a2, b2, c2):
        return Fraction(0)
    return Fraction(
        _F[(a2 + b2 - c2) // 2] * _F[(a2 - b2 + c2) // 2] * _F[(-a2 + b2 + c2) // 2],
        _F[(a2 + b2 + c2) // 2 + 1],
    )


@lru_cache(maxsize=None)
def _srac(j1: int, j2: int, j3: int, j4: int, j5: int, j6: int) -> Fraction:
    if not (_tri(j1, j2, j3) and _tri(j1, j5, j6) and _tri(j4, j2, j6) and _tri(j4, j5, j3)):
        return Fraction(0)
    a1 = (j1 + j2 + j3) // 2
    a2 = (j1 + j5 + j6) // 2
    a3 = (j4 + j2 + j6) // 2
    a4 = (j4 + j5 + j3) // 2
    b1 = (j1 + j2 + j4 + j5) // 2
    b2 = (j2 + j3 + j5 + j6) // 2
    b3 = (j3 + j1 + j6 + j4) // 2
    zlo = max(a1, a2, a3, a4)
    zhi = min(b1, b2, b3)
    if zlo > zhi:
        return Fraction(0)
    s = Fraction(0)
    for z in range(zlo, zhi + 1):
        den = (
            _F[z - a1]
            * _F[z - a2]
            * _F[z - a3]
            * _F[z - a4]
            * _F[b1 - z]
            * _F[b2 - z]
            * _F[b3 - z]
        )
        t = Fraction(_F[z + 1], den)
        s = s - t if (z & 1) else s + t
    return s


def _dyadic_qd(t_sq: Fraction):
    bl = t_sq.numerator.bit_length() - t_sq.denominator.bit_length()
    m = -(bl // 2)
    q = Fraction(1 << m, 1) if m >= 0 else Fraction(1, 1 << (-m))
    d = t_sq * q * q
    while d < 1:
        q *= 2
        d *= 4
    while d >= 4:
        q /= 2
        d /= 4
    assert 1 <= d < 4
    return q, d


def _check_ldlt_pos(M):
    m = len(M)
    L = [[Fraction(0)] * m for _ in range(m)]
    D = [Fraction(0)] * m
    for j in range(m):
        dj = M[j][j]
        for k in range(j):
            if L[j][k] != 0:
                dj -= L[j][k] * L[j][k] * D[k]
        assert dj > 0, f"Non-positive LDL^T pivot at col {j}: {dj}"
        D[j] = dj
        L[j][j] = Fraction(1)
        inv = Fraction(1) / dj
        for i in range(j + 1, m):
            s = M[i][j]
            for k in range(j):
                if L[i][k] != 0 and L[j][k] != 0:
                    s -= L[i][k] * L[j][k] * D[k]
            L[i][j] = s * inv
    return D


def verify_3copy_cert(cert_path: Path) -> None:
    t0 = time.time()
    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)

    n = cert["n"]
    d_err = cert["depth"]
    assert (n, d_err) in {(18, 4), (26, 5), (27, 5), (28, 5)}
    K = cert["K"]
    assert K == 2
    N = n + 1
    den = cert["round_den"]
    assert isinstance(den,int) and den>0
    assert len(cert["eq13_meta"]) == len(cert["y_eq13_nums"])

    J2_list = list(range(n % 2, 3 * n + 1, 2))
    I_J = {J2: list(range(abs(J2 - n) // 2, min(n, (J2 + n) // 2) + 1)) for J2 in J2_list}
    a_map = {J2: {a: i for i, a in enumerate(I_J[J2])} for J2 in J2_list}

    q_map, d_map = {}, {}
    for J2 in J2_list:
        for a in I_J[J2]:
            tsq = Fraction(2 * a + 1) * _d2(n, n, 2 * a) * _d2(n, J2, 2 * a)
            q_map[(J2, a)], d_map[(J2, a)] = _dyadic_qd(tsq)

    sign_n = -1 if (n % 2 == 1) else 1
    Rp_map = {}
    W_map = {}
    pos_a_map = {}
    for J2 in J2_list:
        ia = I_J[J2]
        dim = len(ia)
        D_diag = [1 if (n - a) % 2 == 0 else -1 for a in ia]
        pos_cols = [i for i, sv in enumerate(D_diag) if sv == 1]
        pos_a_map[J2] = [ia[i] for i in pos_cols]

        Rp = [[Fraction(0)] * dim for _ in range(dim)]
        for r, a in enumerate(ia):
            qa = q_map[(J2, a)]
            for c, b in enumerate(ia):
                sr = _srac(n, n, 2 * a, n, J2, 2 * b)
                if sr != 0:
                    Rp[r][c] = (
                        sign_n
                        * (q_map[(J2, b)] / qa)
                        * (2 * b + 1)
                        * _d2(n, n, 2 * b)
                        * _d2(n, J2, 2 * b)
                        * sr
                    )
        Rp_map[J2] = Rp

        I_m = [[Fraction(1 if i == j else 0) for j in range(dim)] for i in range(dim)]
        D_m = [[Fraction(D_diag[i] if i == j else 0) for j in range(dim)] for i in range(dim)]
        DR = [[D_diag[i] * Rp[i][j] for j in range(dim)] for i in range(dim)]
        RD = [[Rp[i][j] * D_diag[j] for j in range(dim)] for i in range(dim)]
        DRD = [[DR[i][j] * D_diag[j] for j in range(dim)] for i in range(dim)]
        W_map[J2] = [[[G[i][c] for c in pos_cols] for i in range(dim)] for G in (I_m, D_m, Rp, DR, RD, DRD)]

    f_mat = [[Fraction(0)] * N for _ in range(N)]
    M_mat = [[Fraction(0)] * N for _ in range(N)]
    for l in range(N):
        dl2 = _d2(n, n, 2 * l)
        sl = -1 if (l % 2 == 1) else 1
        for a in range(N):
            sr = _srac(n, n, 2 * a, n, n, 2 * l)
            if sr != 0:
                sna = -1 if ((n + a) % 2 == 1) else 1
                fv = sna * (2 * l + 1) * _d2(n, n, 2 * a) * dl2 * sr
                f_mat[l][a] = fv
                M_mat[l][a] = sl * fv

    def c_Jab_l(J2, a, b, l):
        sr = _srac(2 * a, n, J2, n, 2 * b, 2 * l)
        if sr == 0:
            return Fraction(0)
        sg = -1 if ((b + (n + J2) // 2) % 2 == 1) else 1
        return sg * (J2 + 1) * q_map[(J2, a)] * q_map[(J2, b)] * _d2(n, J2, 2 * a) * _d2(n, J2, 2 * b) * sr

    y0 = Fraction(cert["y0_num"], den)
    rhs = y0 * Fraction(K ** 3)
    assert rhs < 0, f"y^T b >= 0: {rhs}"

    lam = [Fraction(v, den) for v in cert["lam_nums"]]
    assert len(lam) == 3 * N
    assert all(v >= 0 for v in lam), "Negative scalar multiplier"

    Q_by_key = {}
    q_piv_total = 0
    min_q = None
    for blk in cert["Q_blocks"]:
        J2, par, m_p = blk["J2"], blk["par"], blk["m_p"]
        assert par in {"even","odd"} and (J2,par) not in Q_by_key
        par_list = [a for a in I_J[J2] if (a % 2 == (0 if par == "even" else 1))]
        assert len(par_list) == m_p
        Qm = [[Fraction(0)] * m_p for _ in range(m_p)]
        idx = 0
        for r in range(m_p):
            for c in range(r, m_p):
                v = Fraction(blk["upper_tri_nums"][idx], den)
                Qm[r][c] = Qm[c][r] = v
                idx += 1
        assert idx == len(blk["upper_tri_nums"])
        pivs = _check_ldlt_pos(Qm)
        q_piv_total += len(pivs)
        pmin = min(pivs)
        min_q = pmin if min_q is None or pmin < min_q else min_q
        Q_by_key[(J2, par)] = (par_list, Qm)

    C_Z = {J2: [[Fraction(0)] * len(I_J[J2]) for _ in range(len(I_J[J2]))] for J2 in J2_list}

    for J2 in J2_list:
        for idx, a in enumerate(I_J[J2]):
            C_Z[J2][idx][idx] += y0 * (J2 + 1) * d_map[(J2, a)]

    for meta, y_num in zip(cert["eq13_meta"], cert["y_eq13_nums"]):
        l, a, b, ds_str = meta
        assert 0 <= l <= d_err, f"Invalid detection rank l={l} > depth={d_err}"
        assert 0 <= a <= n and 0 <= b <= n and abs(a - b) <= l <= a + b
        if y_num == 0:
            continue
        ds_a, ds_b = ds_str.split("/")
        yi_sc = Fraction(y_num, den) * Fraction(int(ds_a), int(ds_b))
        for J2 in J2_list:
            am = a_map[J2]
            if a in am and b in am:
                cv = c_Jab_l(J2, a, b, l)
                if cv == 0:
                    continue
                w = yi_sc * cv
                ia, ib = am[a], am[b]
                rp_a = Rp_map[J2][ia]
                cz_b = C_Z[J2][ib]
                for k_i, r_ak in enumerate(rp_a):
                    if r_ak != 0:
                        cz_b[k_i] += w * r_ak
                cz_b[ia] -= w / Fraction(K)

    mu_A = [Fraction(0)] * N
    for l in range(N):
        mu_A[l] -= lam[l]
        lb = lam[N + l]
        if lb != 0:
            mu_A[l] += lb / Fraction(K)
            for a in range(N):
                mu_A[a] -= lb * M_mat[l][a]
        ls = lam[2 * N + l]
        if ls != 0:
            for a in range(N):
                mu_A[a] -= ls * M_mat[l][a] * (1 if a % 2 == 0 else -1)

    for a in range(N):
        mza = sum(mu_A[l] * f_mat[l][a] for l in range(N)) / Fraction(K)
        if mza != 0:
            for J2 in J2_list:
                am = a_map[J2]
                if a in am:
                    C_Z[J2][am[a]][am[a]] += mza * (J2 + 1) * d_map[(J2, a)]

    for a in range(N):
        par = "even" if a % 2 == 0 else "odd"
        for b in range(a, N):
            if (b - a) % 2 != 0:
                continue
            valid_J2 = [J2 for J2 in J2_list if a in a_map[J2] and b in a_map[J2]]
            ls = list(range(abs(a - b), min(n, a + b) + 1))
            mult = Fraction(2 if a != b else 1)
            q_sc = []
            for J2 in valid_J2:
                pl, Qm = Q_by_key[(J2, par)]
                qv = Qm[pl.index(a)][pl.index(b)] * mult
                q_sc.append(qv / (Fraction(J2 + 1) * d_map[(J2, a)] * d_map[(J2, b)]))
            c_mat = [[c_Jab_l(J2, a, b, l) for l in ls] for J2 in valid_J2]
            u_l = []
            for il, l in enumerate(ls):
                ksq = (
                    Fraction((2 * a + 1) * (2 * b + 1))
                    * _d2(n, n, 2 * a)
                    * _d2(n, n, 2 * b)
                    * _d2(2 * a, 2 * b, 2 * l)
                    * _d2(n, n, 2 * l)
                )
                wl = Fraction((2 * l + 1) * (-1 if l % 2 == 1 else 1)) * ksq
                acc = sum(q_sc[i] * c_mat[i][il] for i in range(len(valid_J2)) if q_sc[i] != 0 and c_mat[i][il] != 0)
                u_l.append(acc * wl)
            for k_j, Jp2 in enumerate(valid_J2):
                acc = sum(u_l[il] * c_mat[k_j][il] for il in range(len(ls)) if u_l[il] != 0 and c_mat[k_j][il] != 0)
                if acc != 0:
                    C_Z[Jp2][a_map[Jp2][a]][a_map[Jp2][b]] -= acc

    s_piv_total = 0
    min_s = None
    for J2 in J2_list:
        p = len(pos_a_map[J2])
        if p == 0:
            continue
        CZ = C_Z[J2]
        dim = len(CZ)
        CZ_sym = [[(CZ[i][j] + CZ[j][i]) / Fraction(2) for j in range(dim)] for i in range(dim)]
        SJ = [[Fraction(0)] * p for _ in range(p)]
        for W in W_map[J2]:
            tmp = [[sum(CZ_sym[i][k] * W[k][j] for k in range(dim)) for j in range(p)] for i in range(dim)]
            for r in range(p):
                for c in range(r, p):
                    SJ[r][c] += sum(W[i][r] * tmp[i][c] for i in range(dim))
        for r in range(p):
            for c in range(r, p):
                SJ[r][c] /= Fraction(6)
                SJ[c][r] = SJ[r][c]
        pivs = _check_ldlt_pos(SJ)
        s_piv_total += len(pivs)
        pmin = min(pivs)
        min_s = pmin if min_s is None or pmin < min_s else min_s

    dt = time.time() - t0
    print(
        f"[PASS] 3-Copy SU(2)+PPT LDL^T (n = {n}, depth = {d_err}): verified in {dt:.2f}s | "
        f"y^T b = {rhs} (< 0), lam = {len(lam)} (>= 0), "
        f"Q_pivs = {q_piv_total} (min {float(min_q):.9g} > 0), S_pivs = {s_piv_total} (min {float(min_s):.9g} > 0).",
        flush=True,
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run the verifier with Python assertions enabled.")
    for filename in sys.argv[1:]:
        verify_3copy_cert(Path(filename))
