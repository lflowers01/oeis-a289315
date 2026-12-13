#!/usr/bin/env python3
# Copyright 2026 Lucas Flowers.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Standalone pure-Python verifier for OeisA289315 (OEIS A289315, A289314, A005321).

Independently verifies:
  1. Direct combinatorial enumeration of n x n upper-triangular Fishburn matrices
     with entries in {0, ..., q - 1} (no zero row, no zero column) for small (q, n)
     against [x^n] F_q(x).
  2. Exact OEIS sequence prefixes for A005321 (q=2, n=0..15), A289314 (q=3, n=0..13),
     and A289315 (q=4, n=0..12), plus rational boundary forms at q in {1, 0, -1}.
  3. Universal polynomial identities in Z[q] and Z[q][x] (q-binomial absorption,
     3-term catalytic weight step, even J-fraction contraction, odd CF1 == CF2
     continuant equality).
  4. Formal power-series checks for q in {-2, -1, 0, 1, 2, 3, 4, 5, 6} through
     degree N = 30: literal nested truncations sFracTailEval vs P_{n+1} Q_{n+1}^(-1),
     division-free unit tails G_m and D_m, exact X^m-adic remainder rates +(prod c_j) x^m
     (plus negative-control sign check), and closed Hankel determinants m = 0..16.
  5. Finite companion evaluations outside comparator.json (Mobius x = z/(1+z) q = 2
     obstruction, untransformed series rational S-fraction coefficient s_3(q) =
     -(q - 1)^3(q + 1)/(q - 2) and q = 3 prefix, Koekoek-Swarttouw Sec. 3.13 formal
     q-Meixner specialization at Q = 1/q, b = 1, c = -1, shifted Hankel determinants,
     two-parameter (q, y)-Fubini S-fraction, and direct inverse binomial transform
     of F_q(x) matching A005327 at q = 2).

Uses only the Python 3 standard library (`python -I verify/verify_oeis_a289315.py --selfcheck`).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import math
import time
from typing import Callable, List, Sequence

Q_TEST_VALUES = (-2, -1, 0, 1, 2, 3, 4, 5, 6)
DEFAULT_DEGREE = 30

OEIS_FULL_DATA = {
    2: [
        1, 1, 2, 10, 122, 3346, 196082, 23869210, 5939193962, 2992674197026,
        3037348468846562, 6189980791404487210, 25285903982959247885402,
        206838285372171652078912306, 3386147595754801373061066905042,
        110909859519858523995273393471390010,
    ],
    3: [
        1, 2, 12, 264, 19632, 4606752, 3311447232, 7202118117504,
        47151987852663552, 927337336972381327872,
        54741643544083873448266752, 9696222929066933463021344262144,
        5152757080697434799933013959862300672,
        8215035458438940398186389046297459974152192,
    ],
    4: [
        1, 3, 36, 2052, 505764, 511718148, 2088275673636, 34176650317115652,
        2239082850356711468964, 586908388119824949146284548,
        615402202729113953115253336166436,
        2581165458211746544190089033131172341252,
        43304685245392697816407075492352986194550240164,
    ],
}


def zp_trim(p: List[int]) -> List[int]:
    i = len(p)
    while i > 0 and p[i - 1] == 0:
        i -= 1
    return p[:i]


def zp_qpow(e: int) -> List[int]:
    return [0] * e + [1]


def zp_add(a: Sequence[int], b: Sequence[int]) -> List[int]:
    n = max(len(a), len(b))
    return zp_trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def zp_sub(a: Sequence[int], b: Sequence[int]) -> List[int]:
    n = max(len(a), len(b))
    return zp_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)])


def zp_mul(a: Sequence[int], b: Sequence[int]) -> List[int]:
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return zp_trim(out)


def zp_pow(a: Sequence[int], e: int) -> List[int]:
    res = [1]
    base = list(a)
    k = e
    while k > 0:
        if k & 1:
            res = zp_mul(res, base)
        base = zp_mul(base, base)
        k >>= 1
    return res


def q_minus_1_pow(i: int) -> List[int]:
    return zp_sub(zp_qpow(i), [1])


def cf1_c_poly(m: int) -> List[int]:
    k = (m + 1) // 2
    return zp_mul(zp_qpow(k - 1), q_minus_1_pow(k)) if m % 2 == 1 else zp_pow(q_minus_1_pow(k), 2)


def cf2_d_poly(m: int) -> List[int]:
    if m == 0:
        return q_minus_1_pow(1)
    k = (m + 1) // 2
    return zp_mul(zp_qpow(k), q_minus_1_pow(k)) if m % 2 == 1 else zp_mul(q_minus_1_pow(k + 1), q_minus_1_pow(k))


def j_den_poly(k: int) -> List[int]:
    return cf1_c_poly(1) if k == 0 else zp_add(cf1_c_poly(2 * k), cf1_c_poly(2 * k + 1))


def j_num_poly(k: int) -> List[int]:
    return zp_mul(cf1_c_poly(2 * k - 1), cf1_c_poly(2 * k))


def zqx_sub(a: Sequence[List[int]], b: Sequence[List[int]]) -> List[List[int]]:
    n = max(len(a), len(b))
    out = [zp_sub(a[i] if i < len(a) else [], b[i] if i < len(b) else []) for i in range(n)]
    while out and not out[-1]:
        out.pop()
    return out


def zqx_mul_x_scalar(p: Sequence[List[int]], c: List[int], power: int = 1) -> List[List[int]]:
    if not p or not c:
        return []
    out = [[] for _ in range(power)] + [zp_mul(c, coeff) for coeff in p]
    while out and not out[-1]:
        out.pop()
    return out


def ps_add(a: Sequence[int], b: Sequence[int]) -> List[int]:
    return [x + y for x, y in zip(a, b)]


def ps_sub(a: Sequence[int], b: Sequence[int]) -> List[int]:
    return [x - y for x, y in zip(a, b)]


def ps_mul(a: Sequence[int], b: Sequence[int], size: int) -> List[int]:
    out = [0] * size
    for i in range(size):
        ai = a[i]
        if ai:
            for j in range(size - i):
                out[i + j] += ai * b[j]
    return out


def ps_inv_unit1(a: Sequence[int], size: int) -> List[int]:
    assert a[0] == 1
    inv = [0] * size
    inv[0] = 1
    for n in range(1, size):
        inv[n] = -sum(a[k] * inv[n - k] for k in range(1, n + 1))
    return inv


def poly_to_ps(p: Sequence[int], size: int) -> List[int]:
    return list(p[:size]) if len(p) >= size else list(p) + [0] * (size - len(p))


def s_frac_tail_eval(coeff_fn: Callable[[int], int], k: int, n: int, size: int) -> List[int]:
    if n == 0:
        return [1] + [0] * (size - 1)
    sub = s_frac_tail_eval(coeff_fn, k + 1, n - 1, size)
    ck = coeff_fn(k)
    denom = [1] + [-ck * v for v in sub[:-1]]
    return ps_inv_unit1(denom, size)


def bareiss_det(mat: List[List[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    a = [row[:] for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if a[k][k] == 0:
            swap_row = next((r for r in range(k + 1, n) if a[r][k] != 0), None)
            if swap_row is None:
                return 0
            a[k], a[swap_row] = a[swap_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * pivot - a[i][k] * a[k][j]) // prev_pivot
            a[i][k] = 0
        prev_pivot = pivot
    return sign * a[n - 1][n - 1]


def count_fishburn_matrices_bruteforce(q: int, n: int) -> int:
    """Count n x n upper-triangular matrices over {0, ..., q - 1} with no zero row or column."""
    if n == 0:
        return 1
    coords = [(i, j) for i in range(n) for j in range(i, n)]
    count = 0
    for vals in itertools.product(range(q), repeat=len(coords)):
        row_ok = [False] * n
        col_ok = [False] * n
        for (i, j), v in zip(coords, vals):
            if v != 0:
                row_ok[i] = True
                col_ok[j] = True
        if all(row_ok) and all(col_ok):
            count += 1
    return count


def verify_symbolic_zq(max_m: int) -> dict:
    assert cf1_c_poly(1) == cf2_d_poly(0)
    assert zp_add(cf1_c_poly(1), cf1_c_poly(2)) == cf2_d_poly(1)
    for k in range(1, max_m + 1):
        assert zp_mul(cf1_c_poly(2 * k), cf1_c_poly(2 * k + 1)) == zp_mul(cf2_d_poly(2 * k - 1), cf2_d_poly(2 * k))
        assert zp_add(cf1_c_poly(2 * k + 1), cf1_c_poly(2 * k + 2)) == zp_add(cf2_d_poly(2 * k), cf2_d_poly(2 * k + 1))
        assert j_num_poly(k) == zp_mul(zp_qpow(k - 1), zp_pow(q_minus_1_pow(k), 3))

    qb: List[List[List[int]]] = [[[] for _ in range(max_m + 3)] for _ in range(max_m + 3)]
    for n in range(max_m + 3):
        qb[n][0] = [1]
        for k in range(1, n + 1):
            qb[n][k] = zp_add(zp_mul(zp_qpow(k), qb[n - 1][k]), qb[n - 1][k - 1])
    qf: List[List[int]] = [[1]]
    for i in range(1, max_m + 3):
        qf.append(zp_mul(qf[-1], q_minus_1_pow(i)))

    for m in range(max_m + 2):
        for k in range(m):
            assert zp_mul(q_minus_1_pow(k + 1), qb[m][k + 1]) == zp_mul(q_minus_1_pow(m - k), qb[m][k])

    def w_poly(m: int, k: int) -> List[int]:
        return [] if (k < 0 or k > m) else zp_mul(zp_pow(qb[m][k], 2), qf[m - k])

    for m in range(max_m + 1):
        for k in range(max_m + 1):
            lhs = zp_sub(w_poly(m + 1, k), zp_mul(q_minus_1_pow(m), w_poly(m, k)))
            rhs = zp_add(w_poly(m, k - 1), zp_add(zp_mul(j_den_poly(k), w_poly(m, k)), zp_mul(j_num_poly(k + 1), w_poly(m, k + 1))))
            assert lhs == rhs

    P1: List[List[List[int]]] = [[], [[1]]]
    Q1: List[List[List[int]]] = [[[1]], [[1]]]
    for m in range(1, max_m + 1):
        cm = cf1_c_poly(m)
        P1.append(zqx_sub(P1[-1], zqx_mul_x_scalar(P1[-2], cm, 1)))
        Q1.append(zqx_sub(Q1[-1], zqx_mul_x_scalar(Q1[-2], cm, 1)))

    P2: List[List[List[int]]] = [[], [[1]], [[1], cf2_d_poly(0)]]
    Q2: List[List[List[int]]] = [[[1]], [[1]], [[1]]]
    for m in range(2, max_m + 1):
        dm1 = cf2_d_poly(m - 1)
        P2.append(zqx_sub(P2[-1], zqx_mul_x_scalar(P2[-2], dm1, 1)))
        Q2.append(zqx_sub(Q2[-1], zqx_mul_x_scalar(Q2[-2], dm1, 1)))

    PJ: List[List[List[int]]] = [[], [[1]]]
    QJ: List[List[List[int]]] = [[[1]], [[1], zp_sub([], j_den_poly(0))]]
    for k in range(1, max_m // 2 + 1):
        bk, lk = j_den_poly(k), j_num_poly(k)
        PJ.append(zqx_sub(zqx_sub(PJ[-1], zqx_mul_x_scalar(PJ[-1], bk, 1)), zqx_mul_x_scalar(PJ[-2], lk, 2)))
        QJ.append(zqx_sub(zqx_sub(QJ[-1], zqx_mul_x_scalar(QJ[-1], bk, 1)), zqx_mul_x_scalar(QJ[-2], lk, 2)))

    for k in range(max_m // 2 + 1):
        assert P1[2 * k] == PJ[k] and Q1[2 * k] == QJ[k]
    for k in range((max_m + 1) // 2):
        assert P1[2 * k + 1] == P2[2 * k + 1] and Q1[2 * k + 1] == Q2[2 * k + 1]

    return {
        "qbinom_absorption_max_m": max_m + 1,
        "catalytic_weight_step_max_m": max_m,
        "even_jfrac_and_odd_cf1_cf2_max_m": max_m,
    }


def verify_for_q(q: int, deg: int) -> dict:
    size = deg + 1

    def c_val(m: int) -> int:
        k = (m + 1) // 2
        return (q ** (k - 1)) * (q ** k - 1) if m % 2 == 1 else (q ** k - 1) ** 2

    def d_val(m: int) -> int:
        if m == 0:
            return q - 1
        k = (m + 1) // 2
        return (q ** k) * (q ** k - 1) if m % 2 == 1 else (q ** (k + 1) - 1) * (q ** k - 1)

    def b_val(k: int) -> int:
        return c_val(1) if k == 0 else c_val(2 * k) + c_val(2 * k + 1)

    def lam_val(k: int) -> int:
        return c_val(2 * k - 1) * c_val(2 * k)

    ext_size = 2 * deg + 3
    ext_basis: List[List[int]] = [[1] + [0] * (ext_size - 1)]
    ext_qfall: List[int] = [1]
    ext_qb = [[0] * (ext_size + 1) for _ in range(ext_size + 1)]
    for n in range(ext_size + 1):
        ext_qb[n][0] = 1
        for k in range(1, n + 1):
            ext_qb[n][k] = (q ** k) * ext_qb[n - 1][k] + ext_qb[n - 1][k - 1]
    for i in range(1, ext_size):
        ai = q ** i - 1
        ext_qfall.append(ext_qfall[-1] * ai)
        den_inv = ps_inv_unit1([1, ai] + [0] * (ext_size - 2), ext_size)
        ext_basis.append(ps_mul(ext_basis[-1], [0] + den_inv[:-1], ext_size))

    basis = [row[:size] for row in ext_basis[: size + 1]]
    for n in range(deg):
        an1 = q ** (n + 1) - 1
        inner = ps_sub(basis[n], [an1 * v for v in basis[n + 1]])
        assert basis[n + 1] == [0] + inner[:-1]

    Fq = [0] * size
    for n in range(size):
        for d in range(n, size):
            Fq[d] += ext_qfall[n] * basis[n][d]

    if q == 1:
        assert Fq == [1] + [0] * deg
    elif q == 0:
        assert Fq == [1, -1] + [0] * (deg - 1)
    elif q == -1:
        assert Fq == [1] + [-2 * (2 ** (d - 1)) for d in range(1, size)]
    if q in OEIS_FULL_DATA:
        pref = OEIS_FULL_DATA[q]
        assert Fq[: len(pref)] == pref

    # Mobius x = z/(1+z) check & q = 2 obstruction [z^2](1 - G_q(z)^(-1)) = q(q-1)(q-2)
    xz = [0] + [(-1) ** (k - 1) for k in range(1, size)]
    Fq_of_z = [0] * size
    xz_pow = [1] + [0] * deg
    for n in range(size):
        if Fq[n]:
            for d in range(n, size):
                Fq_of_z[d] += Fq[n] * xz_pow[d]
        if n < deg:
            xz_pow = ps_mul(xz_pow, xz, size)
    Gz = [0] * size
    g_term = [1] + [0] * deg
    for n in range(size):
        Gz = ps_add(Gz, g_term)
        if n < deg:
            den_inv = ps_inv_unit1([1, q ** (n + 1)] + [0] * (size - 2), size)
            g_term = ps_mul(g_term, [0] + [(q ** (n + 1) - 1) * v for v in den_inv[:-1]], size)
    assert Fq_of_z == Gz
    inv_Gz = ps_inv_unit1(Gz, size)
    assert -inv_Gz[2] == q * (q - 1) * (q - 2)

    # Catalytic array R_{m,k} vs q-binomial column series Ctilde_k
    R = [[0] * (deg + 3) for _ in range(size)]
    R[0][0] = 1
    for m in range(deg):
        for k in range(m + 2):
            R[m + 1][k] = (R[m][k - 1] if k > 0 else 0) + b_val(k) * R[m][k] + lam_val(k + 1) * R[m][k + 1]
    assert [R[m][0] for m in range(size)] == Fq

    Ctilde: List[List[int]] = []
    for k in range(deg + 3):
        col_full = [0] * ext_size
        for n in range(k, k + size):
            w_nk = (ext_qb[n][k] ** 2) * ext_qfall[n - k]
            if w_nk:
                for d in range(n, k + size):
                    col_full[d] += w_nk * ext_basis[n][d]
        assert all(col_full[d] == 0 for d in range(k))
        unit_k = col_full[k : k + size]
        assert unit_k[0] == 1
        Ctilde.append(unit_k)
        if k <= deg:
            for m in range(k, size):
                assert unit_k[m - k] == R[m][k]

    # Division-free unit tails J_k, G_m, D_m
    max_k = deg // 2 + 2
    J = [Ctilde[0][:] if k == 0 else ps_mul(Ctilde[k], ps_inv_unit1(Ctilde[k - 1], size), size) for k in range(max_k + 1)]
    G: List[List[int]] = [[0] * size, J[0][:]]
    for k in range(1, max_k + 1):
        G2k = [1] + [c_val(2 * k) * v for v in J[k][:-1]]
        G.append(G2k)
        if k < max_k:
            G.append(ps_mul(J[k], ps_inv_unit1(G2k, size), size))
    for m in range(1, deg + 1):
        assert ps_mul(G[m], [1] + [-c_val(m) * v for v in G[m + 1][:-1]], size) == [1] + [0] * deg

    Jtilde = [ps_mul(G[2 * k + 1], G[2 * k + 2], size) for k in range(max_k - 1)]
    D: List[List[int]] = [[0] * size, Jtilde[0][:]]
    for k in range(1, max_k - 1):
        D2k = [1] + [d_val(2 * k) * v for v in Jtilde[k][:-1]]
        D.append(D2k)
        D.append(ps_mul(Jtilde[k], ps_inv_unit1(D2k, size), size))
    assert [1] + [d_val(0) * v for v in D[1][:-1]] == Fq
    for m in range(1, deg - 1):
        assert ps_mul(D[m], [1] + [-d_val(m) * v for v in D[m + 1][:-1]], size) == [1] + [0] * deg

    # Continuants, literal nested sFracTailEval bridge, and X^m-adic remainder rates
    P1, Q1 = [[0], [1]], [[1], [1]]
    for m in range(1, deg + 1):
        cm = c_val(m)
        P1.append(zp_sub(P1[-1], [0] + [cm * v for v in P1[-2]]) or [0])
        Q1.append(zp_sub(Q1[-1], [0] + [cm * v for v in Q1[-2]]) or [0])
    P2, Q2 = [[0], [1], [1, d_val(0)]], [[1], [1], [1]]
    for m in range(2, deg + 1):
        dm1 = d_val(m - 1)
        P2.append(zp_sub(P2[-1], [0] + [dm1 * v for v in P2[-2]]) or [0])
        Q2.append(zp_sub(Q2[-1], [0] + [dm1 * v for v in Q2[-2]]) or [0])

    prod_c, prod_d = 1, 1
    for m in range(deg + 1):
        p1_ps, q1_ps = poly_to_ps(P1[m], size), poly_to_ps(Q1[m], size)
        rem1 = ps_sub(ps_mul(Fq, q1_ps, size), p1_ps)
        assert all(rem1[d] == 0 for d in range(m)) and rem1[m] == prod_c
        conv1 = ps_mul(p1_ps, ps_inv_unit1(q1_ps, size), size)
        assert conv1[:m] == Fq[:m]
        if m <= 14 and m >= 1:
            assert s_frac_tail_eval(c_val, 1, m - 1, size) == conv1
        if m < deg:
            prod_c *= c_val(m + 1)

        p2_ps, q2_ps = poly_to_ps(P2[m], size), poly_to_ps(Q2[m], size)
        rem2 = ps_sub(ps_mul(Fq, q2_ps, size), p2_ps)
        assert all(rem2[d] == 0 for d in range(m)) and rem2[m] == prod_d
        conv2 = ps_mul(p2_ps, ps_inv_unit1(q2_ps, size), size)
        assert conv2[:m] == Fq[:m]
        if m <= 14 and m >= 1:
            trunc2 = [1] + [0] * deg if m == 1 else [1] + [d_val(0) * v for v in s_frac_tail_eval(d_val, 1, m - 2, size)[:-1]]
            assert trunc2 == conv2
        if m < deg:
            prod_d *= d_val(m)

    if q == 4:
        # Negative controls: sign-flipped (-1)^m * prod c_j remainders (odd m) and perturbed partial numerators
        for odd_m in (1, 3, 5):
            odd_rem = ps_sub(ps_mul(Fq, poly_to_ps(Q1[odd_m], size), size), poly_to_ps(P1[odd_m], size))[odd_m]
            neg_prod = -math.prod(c_val(j) for j in range(1, odd_m + 1))
            assert odd_rem == -neg_prod and odd_rem != neg_prod
        pert_c1 = s_frac_tail_eval(lambda m: c_val(m) + (1 if m == 1 else 0), 1, 4, size)
        pert_c2 = s_frac_tail_eval(lambda m: c_val(m) + (1 if m == 2 else 0), 1, 4, size)
        pert_d1 = [1] + [d_val(0) * v for v in s_frac_tail_eval(lambda m: d_val(m) + (1 if m == 1 else 0), 1, 3, size)[:-1]]
        assert pert_c1[1] != Fq[1] and pert_c2[2] != Fq[2] and pert_d1[2] != Fq[2]

    # Hankel determinants H_m and shifted Hankel determinants H^(1)_m
    max_hm = deg // 2 + 1
    hankel_sample = []
    for m in range(max_hm + 1):
        det_h = bareiss_det([[Fq[i + j] for j in range(m)] for i in range(m)])
        prod_form = 1
        for r in range(1, m):
            prod_form *= lam_val(r) ** (m - r)
        exp_q = math.comb(m, 3)
        fac_form = (q ** exp_q if exp_q > 0 else 1)
        for r in range(1, m):
            fac_form *= (q ** r - 1) ** (3 * (m - r))
        assert det_h == prod_form == fac_form
        if q >= 2:
            assert det_h > 0 and (m == 0 or c_val(m) > 0)
        if m <= 5:
            hankel_sample.append(det_h)

    for m in range(deg // 2 + 1):
        det_h1 = bareiss_det([[Fq[i + j + 1] for j in range(m)] for i in range(m)])
        expected_h1 = (q - 1) ** m
        for r in range(1, m):
            expected_h1 *= ((q ** r) * ((q ** r - 1) ** 2) * (q ** (r + 1) - 1)) ** (m - r)
        assert det_h1 == expected_h1

    return {
        "q": q,
        "Fq_first6": Fq[:6],
        "hankel_det_0_to_5": hankel_sample,
        "mobius_z2_coeff": -inv_Gz[2],
    }


def verify_companions() -> dict:
    # 1. Direct matrix enumeration vs [x^n] F_q(x)
    matrix_counts = {}
    for q, max_n in ((2, 4), (3, 3), (4, 3)):
        counts = [count_fishburn_matrices_bruteforce(q, n) for n in range(max_n + 1)]
        assert counts == OEIS_FULL_DATA[q][: max_n + 1]
        matrix_counts[str(q)] = counts

    # 2. Untransformed sum_{n>=0} ((q;q)_n / (qw;q)_n) w^n rational S-fraction check
    def fps_inv(a: List[Fraction]) -> List[Fraction]:
        inv = [Fraction(0)] * len(a)
        inv[0] = Fraction(1) / a[0]
        for d in range(1, len(a)):
            inv[d] = -sum(a[k] * inv[d - k] for k in range(1, d + 1)) / a[0]
        return inv

    def untransformed_sfrac(q_int: int, count: int, fsize: int) -> List[Fraction]:
        qf = Fraction(q_int)
        Hq = [Fraction(0)] * fsize
        for n in range(fsize):
            num = Fraction(1)
            for i in range(1, n + 1):
                num *= 1 - qf ** i
            term = [Fraction(0)] * n + [num] + [Fraction(0)] * (fsize - n - 1)
            for i in range(1, n + 1):
                c_i = qf ** i
                nt = [Fraction(0)] * fsize
                for d in range(fsize):
                    if term[d]:
                        pw = Fraction(1)
                        for k in range(fsize - d):
                            nt[d + k] += term[d] * pw
                            pw *= c_i
                term = nt
            Hq = [x + y for x, y in zip(Hq, term)]
        cur = Hq[:]
        coeffs: List[Fraction] = []
        for _ in range(count):
            inv_cur = fps_inv(cur)
            am = -inv_cur[1]
            coeffs.append(am)
            cur = [-inv_cur[j + 1] / am for j in range(len(cur) - 1)]
        return coeffs

    sfrac_h3 = [str(v) for v in untransformed_sfrac(3, 5, 7)]
    assert sfrac_h3 == ["-2", "-3", "-32", "-55", "-14976/55"]
    for q_int in (3, 4, 5, 6):
        qf = Fraction(q_int)
        s1, s2, s3 = untransformed_sfrac(q_int, 3, 5)
        assert s1 == -(qf - 1)
        assert s2 == -qf * (qf - 2)
        assert s3 == -((qf - 1) ** 3) * (qf + 1) / (qf - 2)

    # 3. Formal q-Meixner specialization (Koekoek-Swarttouw Sec. 3.13: Q=1/q, b=1, c=-1, v=1-Y)
    def qpoch_frac(a: Fraction, Q: Fraction, k: int) -> Fraction:
        out = Fraction(1)
        for j in range(k):
            out *= 1 - a * (Q ** j)
        return out

    def fpoly_mul(p1: Sequence[Fraction], p2: Sequence[Fraction]) -> List[Fraction]:
        out = [Fraction(0)] * (len(p1) + len(p2) - 1)
        for i, a in enumerate(p1):
            for j, b in enumerate(p2):
                out[i + j] += a * b
        return out

    for q_int in (2, 3, 4):
        Q = Fraction(1, q_int)
        m_deg = 12
        fq_rat = [Fraction(OEIS_FULL_DATA[q_int][d]) for d in range(m_deg + 1)]
        for k in range(6):
            p_vq = [Fraction(1)]
            for i in range(k):
                p_vq = fpoly_mul(p_vq, [1 - (Q ** i), Q ** i])
            mom_vq = sum(c * fq_rat[d] for d, c in enumerate(p_vq))
            assert mom_vq == (Q ** (-k)) * qpoch_frac(Q, Q, k)
        monic_m: List[List[Fraction]] = []
        for n in range(6):
            pn = [Fraction(0)] * (n + 1)
            p_vq = [Fraction(1)]
            for k in range(n + 1):
                if k > 0:
                    p_vq = fpoly_mul(p_vq, [1 - (Q ** (k - 1)), Q ** (k - 1)])
                wt = qpoch_frac(Q ** (-n), Q, k) / (qpoch_frac(Q, Q, k) ** 2) * (Q ** ((n + 1) * k))
                for d, cv in enumerate(p_vq):
                    pn[d] += wt * cv
            monic_m.append([c / pn[n] for c in pn])
            for r in range(n):
                prod_p = fpoly_mul(monic_m[n], [Fraction(0)] * r + [Fraction(1)])
                assert sum(c * fq_rat[d] for d, c in enumerate(prod_p)) == 0
        for k in range(4):
            bk_m = (q_int - 1) if k == 0 else ((q_int ** k - 1) ** 2 + (q_int ** k) * (q_int ** (k + 1) - 1))
            rhs_m = list(monic_m[k + 1])
            for d in range(len(monic_m[k])):
                rhs_m[d] += bk_m * monic_m[k][d]
            if k >= 1:
                lk_m = (q_int ** (k - 1)) * ((q_int ** k - 1) ** 3)
                for d in range(len(monic_m[k - 1])):
                    rhs_m[d] += lk_m * monic_m[k - 1][d]
            assert [Fraction(0)] + monic_m[k] == rhs_m

    # 4. Two-parameter (q, y)-Fubini S-fraction & direct inverse binomial transform (A005327 at q=2)
    for q in (2, 3, 4):
        for y in (-2, -1, 1, 2):
            deg = 10
            sz = deg + 1
            # q-Stirling S_q(n, k) = [k]_q S_q(n-1, k) + S_q(n-1, k-1)
            qint = [0] + [(q ** k - 1) // (q - 1) for k in range(1, sz)]
            qfac = [1]
            for k in range(1, sz):
                qfac.append(qfac[-1] * qint[k])
            Sq = [[0] * sz for _ in range(sz)]
            Sq[0][0] = 1
            for n in range(1, sz):
                for k in range(1, n + 1):
                    Sq[n][k] = qint[k] * Sq[n - 1][k] + Sq[n - 1][k - 1]
            fub = [sum(Sq[n][k] * qfac[k] * (y ** k) for k in range(n + 1)) for n in range(sz)]
            alpha = lambda m, q=q, y=y, qint=qint: (
                y * (q ** ((m + 1) // 2 - 1)) * qint[(m + 1) // 2]
                if m % 2 == 1
                else qint[m // 2] * (1 + y * (q ** (m // 2)))
            )
            assert s_frac_tail_eval(alpha, 1, deg, sz) == fub

        # Inverse binomial transform D_q(x) = (1/(1+x)) F_q(x/(1+x)) (A005327 at q = 2)
        deg = 10
        sz = deg + 1
        fq_indep = [0] * sz
        b_indep = [1] + [0] * deg
        qf_prod = 1
        for n in range(sz):
            for d in range(n, sz):
                fq_indep[d] += qf_prod * b_indep[d]
            if n < deg:
                ai = q ** (n + 1) - 1
                qf_prod *= ai
                den_inv = ps_inv_unit1([1, ai] + [0] * (sz - 2), sz)
                b_indep = ps_mul(b_indep, [0] + den_inv[:-1], sz)
        inv_binom_fq = [
            sum(((-1) ** (n - j)) * math.comb(n, j) * fq_indep[j] for j in range(n + 1))
            for n in range(sz)
        ]
        d_seq = [1]
        for n in range(1, sz):
            d_seq.append((q ** n - 1) * d_seq[-1] + (-1) ** n)
        assert inv_binom_fq == d_seq
        if q == 2:
            assert inv_binom_fq[:7] == [1, 0, 1, 6, 91, 2820, 177661]
        R_inv = [[0] * (deg + 3) for _ in range(sz)]
        R_inv[0][0] = 1
        for m in range(deg):
            for k in range(m + 2):
                bk = (q - 2) if k == 0 else ((q ** k - 1) ** 2 + (q ** k) * (q ** (k + 1) - 1) - 1)
                lk1 = (q ** k) * ((q ** (k + 1) - 1) ** 3)
                R_inv[m + 1][k] = (R_inv[m][k - 1] if k > 0 else 0) + bk * R_inv[m][k] + lk1 * R_inv[m][k + 1]
        assert [R_inv[m][0] for m in range(sz)] == inv_binom_fq

    return {
        "combinatorial_matrix_counts": matrix_counts,
        "untransformed_q3_sfrac_coeffs": sfrac_h3,
        "two_param_qfubini_and_a005327_verified": True,
    }


def run_verification(deg: int = DEFAULT_DEGREE) -> dict:
    t0 = time.perf_counter()
    sym = verify_symbolic_zq(max_m=deg)
    per_q = [verify_for_q(q, deg=deg) for q in Q_TEST_VALUES]
    comp = verify_companions()
    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "status": "PASS",
        "degree_verified": deg,
        "q_values_verified": list(Q_TEST_VALUES),
        "elapsed_seconds": elapsed,
        "symbolic_zq": sym,
        "per_q": per_q,
        "companions": comp,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Standalone verifier for OeisA289315.")
    parser.add_argument("--deg", type=int, default=DEFAULT_DEGREE)
    parser.add_argument("--selfcheck", action="store_true", help="Run all verification assertions.")
    parser.add_argument("--json", action="store_true", help="Print full JSON verification report.")
    args = parser.parse_args()
    report = run_verification(deg=args.deg)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"PASS: verified symbolic Z[q] identities, matrix counts, and q in {list(Q_TEST_VALUES)} "
            f"through degree N={args.deg} in {report['elapsed_seconds']}s."
        )


if __name__ == "__main__":
    main()
