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

Independently verifies at bounded finite indices (using optimization-safe runtime
checks that cannot be stripped by `python -O`, requiring `--deg >= 15`; default
`N = 30`):
  1. Numerical equality between brute-force counts of n x n upper-triangular
     Fishburn matrices over {0, ..., q - 1} (no zero row, no zero column) and
     [x^n] F_q(x) for (q=2, n<=4), (q=3, n<=3), and (q=4, n<=3); Jelinek's (2012)
     general combinatorial theorem remains external to Lean and Python.
  2. Exact OEIS prefixes for A005321 (q=2, n=0..15), A289314 (q=3, n=0..13), and
     A289315 (q=4, n=0..12), rational boundary forms at q in {1, 0, -1} through
     degree N, and comparison of computed values against hard-coded fixtures for
     Tables 2 and 4 (does not parse rendered PDF/TeX/Markdown tables).
  3. Exact polynomial comparisons in Z[q] and Z[q][x] at bounded indices:
     contraction identities (1 <= k <= N), q-binomial absorption (0 <= k < m <=
     N + 1), 3-term catalytic weight step (0 <= m, k <= N), even J-continuants
     (0 <= k <= N // 2), odd CF1 == CF2 continuants (0 <= k < (N + 1) // 2),
     and the degree-3 Remark 3.3 polynomial determinant h_1 h_3 - h_2^2 =
     q(q - 1)^5(q + 1).
  4. Formal power-series checks for q in {-2, -1, 0, 1, 2, 3, 4, 5, 6} through
     degree N: basis shift (0 <= n < N), catalytic column/unit series, unit tails
     G_m (1 <= m <= N) and D_m (1 <= m <= N - 2), continuant remainder and
     stabilization (0 <= m <= N), literal nested s_frac_tail_eval bridge
     (1 <= m <= 14), q = 4 negative controls, finite prefix comparison b_k(2) ==
     3 * 2^k * (2^k - 1) + 1 == A169726_PREFIX[k] for 0 <= k <= 7 (does not
     mechanically prove the combinatorial A169726 definition for all k), unshifted
     Hankel determinants (0 <= m <= N // 2 + 1), and shifted Hankel determinants
     (0 <= m <= N // 2).
  5. Finite companion evaluations outside comparator.json: Mobius x = z/(1+z)
     [z^2] obstruction, H_q(w) = G_q(-w) = F_q(-w/(1-w)) through degree 7 with
     rational S-fraction numerators s_1..s_3 (q in {3, 4, 5, 6}) and non-integral
     s_5(3) = -14976/55 and s_5(5) = -198400/63, Koekoek-Swarttouw Sec. 3.13
     q-Meixner specialization at Q = 1/q, b = 1, c = -1 (q in {2, 3, 4}: Newton
     moments k = 0..5, leading coefficient kappa_n = (-1)^n Q^(n^2)/(Q;Q)_n,
     L(p_0) = 1, L(Y^r p_n(Y)) = 0 for 0 <= r < n <= 5, and 3-term recurrence
     k = 0..3, plus CommRing Favard orthogonality L(p_m * p_n) == delta_{m,n} * Lambda_n
     and reciprocal continuants Q^(1)_{2n}(X) == reflect_n(p_n)(X)), proved (q, y)-Fubini
     S-fraction under S_q(n, k) = [k]_q S_q(n-1, k) + S_q(n-1, k-1) (q in {2, 3, 4},
     y in {-2, -1, 1, 2}, degree 10, plus exact y = -1 specialization), four-parameter
     factorized S-fraction F(t; q, a, b, c) and Jelinek Lemma 2.8 functional equation,
     and inverse binomial transform B_inv_q(x) = F_q(x/(1+x))/(1+x) (degree 10
     for q in {2, 3, 4}, matching hard-coded OEIS A005327(n + 1) prefix for q = 2,
     0 <= n <= 6; Hwang, Jin, and Schlosser 2023, Sec. 5.3).
  6. Wave 2 symbolic CommRing (Z[q,a,b,c], Z[q,y], Z[v,w], Z[q]) and integer checks
     scaled by --deg: fourParamOrthPoly_eq_newton_sum, qMeixnerPoly_eq_newton_sum,
     catWeight == fourParamWeight(q, 0, q - 1), four-parameter and (q, y)-Fubini
     Favard orthogonality, Newton moments, continuant reciprocity, fubini_hankel_det,
     fishburn_shifted_hankel_det, Zeng q-Charlier (y, 0, 1), Simion-Stanton q = 1
     Laguerre/Meixner, Simion-Stanton q-Laguerre (0, 1, 0) with 8-base identity
     [n]_{q^2, q} = q^(n-1)[n]_q, homogenized parameter scaling, Jelinek diagonal
     normalization G(t,v,w,v,w)/(t v), and falsification negative controls.

Uses only the Python 3 standard library (`python -I verify/verify_oeis_a289315.py --selfcheck`).
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import math
import sys
import time
from typing import Any, Callable, Dict, List, Sequence

Q_TEST_VALUES = (-2, -1, 0, 1, 2, 3, 4, 5, 6)
MIN_DEGREE = 15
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

# Stored k = 0..7 prefix of OEIS A169726 (offset 0) for finite comparison.
A169726_PREFIX_K0_TO_7 = [1, 7, 37, 169, 721, 2977, 12097, 48769]

# OEIS A005327 starts at index 1; [x^n] B_inv_2(x) matches A005327(n + 1) for n = 0..6.
A005327_FROM_INDEX_1 = {1: 1, 2: 0, 3: 1, 4: 6, 5: 91, 6: 2820, 7: 177661}

TABLE1_FIXTURE = {
    -1: {
        "Fq_0_to_6": [1, -2, -4, -8, -16, -32, -64],
        "cf1_1_to_6": [-2, 4, 0, 0, -2, 4],
        "cf2_0_to_5": [-2, 2, 0, 0, 0, 2],
    },
    0: {
        "Fq_0_to_6": [1, -1, 0, 0, 0, 0, 0],
        "cf1_1_to_6": [-1, 1, 0, 1, 0, 1],
        "cf2_0_to_5": [-1, 0, 1, 0, 1, 0],
    },
    1: {
        "Fq_0_to_6": [1, 0, 0, 0, 0, 0, 0],
        "cf1_1_to_6": [0, 0, 0, 0, 0, 0],
        "cf2_0_to_5": [0, 0, 0, 0, 0, 0],
    },
    2: {
        "Fq_0_to_6": [1, 1, 2, 10, 122, 3346, 196082],
        "cf1_1_to_6": [1, 1, 6, 9, 28, 49],
        "cf2_0_to_5": [1, 2, 3, 12, 21, 56],
    },
    3: {
        "Fq_0_to_6": [1, 2, 12, 264, 19632, 4606752, 3311447232],
        "cf1_1_to_6": [2, 4, 24, 64, 234, 676],
        "cf2_0_to_5": [2, 6, 16, 72, 208, 702],
    },
    4: {
        "Fq_0_to_6": [1, 3, 36, 2052, 505764, 511718148, 2088275673636],
        "cf1_1_to_6": [3, 9, 60, 225, 1008, 3969],
        "cf2_0_to_5": [3, 12, 45, 240, 945, 4032],
    },
}

TABLE2_FIXTURE = {
    -1: {
        "b_0_to_3": [-2, 4, -2, 4],
        "lam_1_to_3": [-8, 0, -8],
        "hankel_0_to_5": [1, 1, -8, 0, 0, 0],
    },
    0: {
        "b_0_to_3": [-1, 1, 1, 1],
        "lam_1_to_3": [-1, 0, 0],
        "hankel_0_to_5": [1, 1, -1, 0, 0, 0],
    },
    1: {
        "b_0_to_3": [0, 0, 0, 0],
        "lam_1_to_3": [0, 0, 0],
        "hankel_0_to_5": [1, 1, 0, 0, 0, 0],
    },
    2: {
        "b_0_to_3": [1, 7, 37, 169],
        "lam_1_to_3": [1, 54, 1372],
        "hankel_0_to_5": [1, 1, 1, 54, 4000752, 8003008282752000],
    },
    3: {
        "b_0_to_3": [2, 28, 298, 2836],
        "lam_1_to_3": [8, 1536, 158184],
        "hankel_0_to_5": [
            1, 1, 8, 98304, 191079873773568, 5134432241436001873894047744000,
        ],
    },
    4: {
        "b_0_to_3": [3, 69, 1233, 20289],
        "lam_1_to_3": [27, 13500, 4000752],
        "hankel_0_to_5": [
            1, 1, 27, 9841500, 14351604594516000000,
            22209569447475793771165946112000000000000,
        ],
    },
}


def require(cond: bool, msg: str = "verification check failed") -> None:
    if not cond:
        raise RuntimeError(msg)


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
    require(a[0] == 1, "ps_inv_unit1 requires unit constant coefficient 1")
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


def run_harness_selfcheck() -> dict:
    """Explicit harness self-test verifying optimization-safe failure detection and primitives."""
    caught = False
    try:
        require(False, "expected-selfcheck-probe")
    except RuntimeError:
        caught = True
    require(caught, "require(False) must raise RuntimeError even under python -O")
    require(bareiss_det([[3, 5], [2, 7]]) == 11, "bareiss_det 2x2 selfcheck")
    require(ps_inv_unit1([1, -2, 0, 0], 4) == [1, 2, 4, 8], "ps_inv_unit1 geometric series selfcheck")
    require(zp_mul([1, 1], [-1, 1]) == [-1, 0, 1], "zp_mul difference of squares selfcheck")
    return {
        "harness_selfcheck_passed": True,
        "python_optimize_level": int(sys.flags.optimize),
    }


def verify_symbolic_zq(max_m: int) -> dict:
    require(cf1_c_poly(1) == cf2_d_poly(0), "c_1 == d_0 in Z[q]")
    require(zp_add(cf1_c_poly(1), cf1_c_poly(2)) == cf2_d_poly(1), "c_1 + c_2 == d_1 in Z[q]")
    for k in range(1, max_m + 1):
        require(
            zp_mul(cf1_c_poly(2 * k), cf1_c_poly(2 * k + 1)) == zp_mul(cf2_d_poly(2 * k - 1), cf2_d_poly(2 * k)),
            f"CF1/CF2 product contraction at k={k}",
        )
        require(
            zp_add(cf1_c_poly(2 * k + 1), cf1_c_poly(2 * k + 2)) == zp_add(cf2_d_poly(2 * k), cf2_d_poly(2 * k + 1)),
            f"CF1/CF2 sum contraction at k={k}",
        )
        require(
            j_num_poly(k) == zp_mul(zp_qpow(k - 1), zp_pow(q_minus_1_pow(k), 3)),
            f"j_num_poly formula at k={k}",
        )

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
            require(
                zp_mul(q_minus_1_pow(k + 1), qb[m][k + 1]) == zp_mul(q_minus_1_pow(m - k), qb[m][k]),
                f"q-binomial absorption at (m={m}, k={k})",
            )

    def w_poly(m: int, k: int) -> List[int]:
        return [] if (k < 0 or k > m) else zp_mul(zp_pow(qb[m][k], 2), qf[m - k])

    for m in range(max_m + 1):
        for k in range(max_m + 1):
            lhs = zp_sub(w_poly(m + 1, k), zp_mul(q_minus_1_pow(m), w_poly(m, k)))
            rhs = zp_add(
                w_poly(m, k - 1),
                zp_add(zp_mul(j_den_poly(k), w_poly(m, k)), zp_mul(j_num_poly(k + 1), w_poly(m, k + 1))),
            )
            require(lhs == rhs, f"catalytic weight step at (m={m}, k={k})")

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
        require(P1[2 * k] == PJ[k] and Q1[2 * k] == QJ[k], f"even J-fraction continuant match at k={k}")
    for k in range((max_m + 1) // 2):
        require(P1[2 * k + 1] == P2[2 * k + 1] and Q1[2 * k + 1] == Q2[2 * k + 1], f"odd CF1/CF2 match at k={k}")

    # Bounded degree-3 symbolic Z[q] check for Remark 3.3: R_q(w) = F_tilde_q(-w)
    one_minus_q = zp_sub([1], zp_qpow(1))
    one_minus_q2 = zp_sub([1], zp_qpow(2))
    one_minus_q3 = zp_sub([1], zp_qpow(3))
    h1_sym = one_minus_q
    h2_sym = zp_add(zp_mul(one_minus_q, zp_qpow(1)), zp_mul(one_minus_q, one_minus_q2))
    h3_sym = zp_add(
        zp_mul(one_minus_q, zp_qpow(2)),
        zp_add(
            zp_mul(zp_mul(one_minus_q, one_minus_q2), zp_add(zp_qpow(1), zp_qpow(2))),
            zp_mul(zp_mul(one_minus_q, one_minus_q2), one_minus_q3),
        ),
    )
    require(h2_sym == zp_mul(q_minus_1_pow(1), [-1, -1, 1]), "h2(q) == (q-1)(q^2-q-1)")
    require(
        h3_sym == zp_sub([], zp_mul(q_minus_1_pow(1), [1, 1, 1, -2, -1, 1])),
        "h3(q) == -(q-1)(q^5 - q^4 - 2q^3 + q^2 + q + 1)",
    )
    s1_s2_sym = zp_sub(h2_sym, zp_pow(h1_sym, 2))
    require(
        s1_s2_sym == zp_mul(zp_qpow(1), zp_mul(q_minus_1_pow(1), [-2, 1])),
        "h_2 - h_1^2 == q(q-1)(q-2)",
    )
    det2_sym = zp_sub(zp_mul(h1_sym, h3_sym), zp_pow(h2_sym, 2))
    require(
        det2_sym == zp_mul(zp_qpow(1), zp_mul(zp_pow(q_minus_1_pow(1), 5), [1, 1])),
        "h_1 h_3 - h_2^2 == q(q-1)^5(q+1)",
    )

    return {
        "contraction_identities_max_k": max_m,
        "qbinom_absorption_max_m": max_m + 1,
        "catalytic_weight_step_max_m": max_m,
        "even_j_continuant_max_k": max_m // 2,
        "odd_cf1_cf2_continuant_max_odd_index": 2 * ((max_m + 1) // 2 - 1) + 1,
        "remark_5_3b_deg3_polynomial_check": True,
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

    if q == 2:
        for k, a169726_k in enumerate(A169726_PREFIX_K0_TO_7):
            closed_bk = 3 * (2 ** k) * (2 ** k - 1) + 1
            require(b_val(k) == closed_bk == a169726_k, f"b_{k}(2) == A169726_PREFIX[{k}] (k=0..7)")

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
        require(basis[n + 1] == [0] + inner[:-1], f"basis shift at q={q}, n={n}")

    Fq = [0] * size
    for n in range(size):
        for d in range(n, size):
            Fq[d] += ext_qfall[n] * basis[n][d]

    if q == 1:
        require(Fq == [1] + [0] * deg, "F_1(x) == 1")
    elif q == 0:
        require(Fq == [1, -1] + [0] * (deg - 1), "F_0(x) == 1 - x")
    elif q == -1:
        require(Fq == [1] + [-2 * (2 ** (d - 1)) for d in range(1, size)], "F_-1(x) == (1-4x)/(1-2x)")
    if q in OEIS_FULL_DATA:
        pref = OEIS_FULL_DATA[q]
        require(len(Fq) >= len(pref) and Fq[: len(pref)] == pref, f"OEIS prefix check at q={q}")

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
    require(Fq_of_z == Gz, f"Mobius G_q(z) == F_q(z/(1+z)) at q={q}")
    inv_Gz = ps_inv_unit1(Gz, size)
    require(-inv_Gz[2] == q * (q - 1) * (q - 2), f"Mobius [z^2] obstruction at q={q}")

    # Catalytic array R_{m,k} vs q-binomial column series Ctilde_k
    R = [[0] * (deg + 3) for _ in range(size)]
    R[0][0] = 1
    for m in range(deg):
        for k in range(m + 2):
            R[m + 1][k] = (R[m][k - 1] if k > 0 else 0) + b_val(k) * R[m][k] + lam_val(k + 1) * R[m][k + 1]
    require([R[m][0] for m in range(size)] == Fq, f"R_{{m,0}} == F_q at q={q}")

    Ctilde: List[List[int]] = []
    for k in range(deg + 3):
        col_full = [0] * ext_size
        for n in range(k, k + size):
            w_nk = (ext_qb[n][k] ** 2) * ext_qfall[n - k]
            if w_nk:
                for d in range(n, k + size):
                    col_full[d] += w_nk * ext_basis[n][d]
        require(all(col_full[d] == 0 for d in range(k)), f"C_k valuation >= k at q={q}, k={k}")
        unit_k = col_full[k : k + size]
        require(unit_k[0] == 1, f"Ctilde_k(0) == 1 at q={q}, k={k}")
        Ctilde.append(unit_k)
        if k <= deg:
            for m in range(k, size):
                require(unit_k[m - k] == R[m][k], f"Ctilde_k == R_{{m,k}} at q={q}, m={m}, k={k}")

    # Division-free unit tails J_k, G_m (1 <= m <= deg), D_m (1 <= m <= deg - 2)
    max_k = deg // 2 + 2
    J = [Ctilde[0][:] if k == 0 else ps_mul(Ctilde[k], ps_inv_unit1(Ctilde[k - 1], size), size) for k in range(max_k + 1)]
    G: List[List[int]] = [[0] * size, J[0][:]]
    for k in range(1, max_k + 1):
        G2k = [1] + [c_val(2 * k) * v for v in J[k][:-1]]
        G.append(G2k)
        if k < max_k:
            G.append(ps_mul(J[k], ps_inv_unit1(G2k, size), size))
    for m in range(1, deg + 1):
        require(
            ps_mul(G[m], [1] + [-c_val(m) * v for v in G[m + 1][:-1]], size) == [1] + [0] * deg,
            f"G_m tail unfolding at q={q}, m={m}",
        )

    Jtilde = [ps_mul(G[2 * k + 1], G[2 * k + 2], size) for k in range(max_k - 1)]
    D: List[List[int]] = [[0] * size, Jtilde[0][:]]
    for k in range(1, max_k - 1):
        D2k = [1] + [d_val(2 * k) * v for v in Jtilde[k][:-1]]
        D.append(D2k)
        D.append(ps_mul(Jtilde[k], ps_inv_unit1(D2k, size), size))
    require([1] + [d_val(0) * v for v in D[1][:-1]] == Fq, f"CF2 head unfolding at q={q}")
    for m in range(1, deg - 1):
        require(
            ps_mul(D[m], [1] + [-d_val(m) * v for v in D[m + 1][:-1]], size) == [1] + [0] * deg,
            f"D_m tail unfolding at q={q}, m={m}",
        )

    # Continuants (0 <= m <= deg) and literal nested sFracTailEval bridge (1 <= m <= 14)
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
        require(all(rem1[d] == 0 for d in range(m)) and rem1[m] == prod_c, f"CF1 remainder at q={q}, m={m}")
        conv1 = ps_mul(p1_ps, ps_inv_unit1(q1_ps, size), size)
        require(conv1[:m] == Fq[:m], f"CF1 convergent stabilization at q={q}, m={m}")
        if 1 <= m <= 14:
            require(s_frac_tail_eval(c_val, 1, m - 1, size) == conv1, f"CF1 nested bridge at q={q}, m={m}")
        if m < deg:
            prod_c *= c_val(m + 1)

        p2_ps, q2_ps = poly_to_ps(P2[m], size), poly_to_ps(Q2[m], size)
        rem2 = ps_sub(ps_mul(Fq, q2_ps, size), p2_ps)
        require(all(rem2[d] == 0 for d in range(m)) and rem2[m] == prod_d, f"CF2 remainder at q={q}, m={m}")
        conv2 = ps_mul(p2_ps, ps_inv_unit1(q2_ps, size), size)
        require(conv2[:m] == Fq[:m], f"CF2 convergent stabilization at q={q}, m={m}")
        if 1 <= m <= 14:
            trunc2 = (
                [1] + [0] * deg
                if m == 1
                else [1] + [d_val(0) * v for v in s_frac_tail_eval(d_val, 1, m - 2, size)[:-1]]
            )
            require(trunc2 == conv2, f"CF2 nested bridge at q={q}, m={m}")
        if m < deg:
            prod_d *= d_val(m)

    if q == 4:
        for odd_m in (1, 3, 5):
            odd_rem = ps_sub(ps_mul(Fq, poly_to_ps(Q1[odd_m], size), size), poly_to_ps(P1[odd_m], size))[odd_m]
            neg_prod = -math.prod(c_val(j) for j in range(1, odd_m + 1))
            require(odd_rem == -neg_prod and odd_rem != neg_prod, f"negative control sign at odd_m={odd_m}")
        pert_c1 = s_frac_tail_eval(lambda m: c_val(m) + (1 if m == 1 else 0), 1, 4, size)
        pert_c2 = s_frac_tail_eval(lambda m: c_val(m) + (1 if m == 2 else 0), 1, 4, size)
        pert_d1 = [
            1
        ] + [d_val(0) * v for v in s_frac_tail_eval(lambda m: d_val(m) + (1 if m == 1 else 0), 1, 3, size)[:-1]]
        require(
            pert_c1[1] != Fq[1] and pert_c2[2] != Fq[2] and pert_d1[2] != Fq[2],
            "negative control perturbed partial numerators",
        )

    # Hankel determinants H_m (0 <= m <= deg // 2 + 1) and shifted Hankel H^(1)_m (0 <= m <= deg // 2)
    max_hm = deg // 2 + 1
    hankel_sample = []
    for m in range(max_hm + 1):
        det_h = bareiss_det([[Fq[i + j] for j in range(m)] for i in range(m)])
        prod_form = 1
        for r in range(1, m):
            prod_form *= lam_val(r) ** (m - r)
        exp_q = math.comb(m, 3)
        fac_form = q ** exp_q if exp_q > 0 else 1
        for r in range(1, m):
            fac_form *= (q ** r - 1) ** (3 * (m - r))
        require(det_h == prod_form == fac_form, f"Hankel determinant formula at q={q}, m={m}")
        if q >= 2:
            require(det_h > 0 and (m == 0 or c_val(m) > 0), f"Hankel/CF1 positivity at q={q}, m={m}")
        if m <= 5:
            hankel_sample.append(det_h)

    for m in range(deg // 2 + 1):
        det_h1 = bareiss_det([[Fq[i + j + 1] for j in range(m)] for i in range(m)])
        expected_h1 = (q - 1) ** m
        for r in range(1, m):
            expected_h1 *= ((q ** r) * ((q ** r - 1) ** 2) * (q ** (r + 1) - 1)) ** (m - r)
        require(det_h1 == expected_h1, f"shifted Hankel determinant at q={q}, m={m}")

    return {
        "q": q,
        "Fq_first6": Fq[:6],
        "Fq_0_to_6": Fq[:7],
        "cf1_1_to_6": [c_val(m) for m in range(1, 7)],
        "cf2_0_to_5": [d_val(m) for m in range(6)],
        "b_0_to_3": [b_val(k) for k in range(4)],
        "lam_1_to_3": [lam_val(k) for k in range(1, 4)],
        "hankel_det_0_to_5": hankel_sample,
        "mobius_z2_coeff": -inv_Gz[2],
    }


def verify_table_fixtures(per_q_map: Dict[int, dict]) -> dict:
    for q, exp1 in TABLE1_FIXTURE.items():
        got = per_q_map[q]
        require(got["Fq_0_to_6"] == exp1["Fq_0_to_6"], f"Table 1 fixture Fq_0_to_6 mismatch at q={q}")
        require(got["cf1_1_to_6"] == exp1["cf1_1_to_6"], f"Table 1 fixture cf1_1_to_6 mismatch at q={q}")
        require(got["cf2_0_to_5"] == exp1["cf2_0_to_5"], f"Table 1 fixture cf2_0_to_5 mismatch at q={q}")
    for q, exp2 in TABLE2_FIXTURE.items():
        got = per_q_map[q]
        require(got["b_0_to_3"] == exp2["b_0_to_3"], f"Table 2 fixture b_0_to_3 mismatch at q={q}")
        require(got["lam_1_to_3"] == exp2["lam_1_to_3"], f"Table 2 fixture lam_1_to_3 mismatch at q={q}")
        require(got["hankel_det_0_to_5"] == exp2["hankel_0_to_5"], f"Table 2 fixture hankel_0_to_5 mismatch at q={q}")
    return {
        "table1_fixture_rows_matched": sorted(TABLE1_FIXTURE.keys()),
        "table2_fixture_rows_matched": sorted(TABLE2_FIXTURE.keys()),
    }


def verify_companions() -> dict:
    # 1. Small-(q, n) numerical Fishburn matrix enumeration vs [x^n] F_q(x)
    matrix_counts = {}
    for q, max_n in ((2, 4), (3, 3), (4, 3)):
        counts = [count_fishburn_matrices_bruteforce(q, n) for n in range(max_n + 1)]
        require(counts == OEIS_FULL_DATA[q][: max_n + 1], f"matrix count mismatch at q={q}")
        matrix_counts[str(q)] = counts

    # 2. H_q(w) = sum_{n>=0} ((q;q)_n / (qw;q)_n) w^n == G_q(-w) and rational S-fraction checks
    def fps_inv(a: List[Fraction]) -> List[Fraction]:
        inv = [Fraction(0)] * len(a)
        inv[0] = Fraction(1) / a[0]
        for d in range(1, len(a)):
            inv[d] = -sum(a[k] * inv[d - k] for k in range(1, d + 1)) / a[0]
        return inv

    def hq_and_sfrac(q_int: int, count: int, fsize: int) -> tuple[List[Fraction], List[Fraction]]:
        qf = Fraction(q_int)
        Hq = [Fraction(0)] * fsize
        Gz_neg = [Fraction(0)] * fsize
        for n in range(fsize):
            num_h = Fraction(1)
            num_g = Fraction(1)
            for i in range(1, n + 1):
                num_h *= 1 - qf ** i
                num_g *= qf ** i - 1
            term_h = [Fraction(0)] * n + [num_h] + [Fraction(0)] * (fsize - n - 1)
            term_g = [Fraction(0)] * n + [num_g * ((-1) ** n)] + [Fraction(0)] * (fsize - n - 1)
            for i in range(1, n + 1):
                c_i = qf ** i
                nt_h = [Fraction(0)] * fsize
                nt_g = [Fraction(0)] * fsize
                for d in range(fsize):
                    if term_h[d] or term_g[d]:
                        pw = Fraction(1)
                        for k in range(fsize - d):
                            nt_h[d + k] += term_h[d] * pw
                            nt_g[d + k] += term_g[d] * pw
                            pw *= c_i
                term_h = nt_h
                term_g = nt_g
            Hq = [x + y for x, y in zip(Hq, term_h)]
            Gz_neg = [x + y for x, y in zip(Gz_neg, term_g)]
        require(Hq == Gz_neg, f"H_q(w) == G_q(-w) check at q={q_int}")
        cur = Hq[:]
        coeffs: List[Fraction] = []
        for _ in range(count):
            inv_cur = fps_inv(cur)
            am = -inv_cur[1]
            coeffs.append(am)
            cur = [-inv_cur[j + 1] / am for j in range(len(cur) - 1)]
        return Hq, coeffs

    _, sfrac_h3_raw = hq_and_sfrac(3, 5, 8)
    _, sfrac_h5_raw = hq_and_sfrac(5, 5, 8)
    sfrac_h3 = [str(v) for v in sfrac_h3_raw]
    sfrac_h5 = [str(v) for v in sfrac_h5_raw]
    require(sfrac_h3 == ["-2", "-3", "-32", "-55", "-14976/55"], "H_3(w) S-fraction s_1..s_5")
    require(sfrac_h5 == ["-4", "-15", "-128", "-567", "-198400/63"], "H_5(w) S-fraction s_1..s_5")
    for q_int in (3, 4, 5, 6):
        qf = Fraction(q_int)
        _, (s1, s2, s3) = hq_and_sfrac(q_int, 3, 6)
        require(s1 == -(qf - 1), f"s_1(q) at q={q_int}")
        require(s2 == -qf * (qf - 2), f"s_2(q) at q={q_int}")
        require(s3 == -((qf - 1) ** 3) * (qf + 1) / (qf - 2), f"s_3(q) at q={q_int}")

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
            require(mom_vq == (Q ** (-k)) * qpoch_frac(Q, Q, k), f"q-Meixner (v;Q)_k moment at q={q_int}, k={k}")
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
            kappa_n = ((-1) ** n) * (Q ** (n * n)) / qpoch_frac(Q, Q, n)
            require(pn[n] == kappa_n and kappa_n != 0, f"q-Meixner leading kappa_{n} at q={q_int}")
            monic_m.append([c / kappa_n for c in pn])
            if n == 0:
                require(sum(c * fq_rat[d] for d, c in enumerate(monic_m[0])) == 1, f"L(p_0) == 1 at q={q_int}")
            else:
                require(sum(c * fq_rat[d] for d, c in enumerate(pn)) == 0, f"L(M_{n}) == 0 at q={q_int}")
            for r in range(n):
                prod_p = fpoly_mul(monic_m[n], [Fraction(0)] * r + [Fraction(1)])
                require(
                    sum(c * fq_rat[d] for d, c in enumerate(prod_p)) == 0,
                    f"moment functional annihilates Y^{r} p_{n}(Y) at q={q_int}",
                )
        for k in range(4):
            bk_m = (q_int - 1) if k == 0 else ((q_int ** k - 1) ** 2 + (q_int ** k) * (q_int ** (k + 1) - 1))
            rhs_m = list(monic_m[k + 1])
            for d in range(len(monic_m[k])):
                rhs_m[d] += bk_m * monic_m[k][d]
            if k >= 1:
                lk_m = (q_int ** (k - 1)) * ((q_int ** k - 1) ** 3)
                for d in range(len(monic_m[k - 1])):
                    rhs_m[d] += lk_m * monic_m[k - 1][d]
            require([Fraction(0)] + monic_m[k] == rhs_m, f"q-Meixner 3-term recurrence at q={q_int}, k={k}")

    # 4. Proved (q, y)-Fubini S-fraction (degree 10), 4-parameter S-fraction, Jelinek Lemma 2.8, Favard orthogonality, & B_inv_q(x)
    for q in (2, 3, 4):
        deg = 10
        sz = deg + 1
        qint = [0] + [(q ** k - 1) // (q - 1) for k in range(1, sz)]
        qfac = [1]
        for k in range(1, sz):
            qfac.append(qfac[-1] * qint[k])
        Sq = [[0] * sz for _ in range(sz)]
        Sq[0][0] = 1
        for n in range(1, sz):
            for k in range(1, n + 1):
                Sq[n][k] = qint[k] * Sq[n - 1][k] + Sq[n - 1][k - 1]
        for y in (-2, -1, 1, 2, 3, 5):
            fub = [sum(Sq[n][k] * qfac[k] * (y ** k) for k in range(n + 1)) for n in range(sz)]
            alpha = lambda m, q=q, y=y, qint=qint: (
                y * (q ** ((m + 1) // 2 - 1)) * qint[(m + 1) // 2]
                if m % 2 == 1
                else qint[m // 2] * (1 + y * (q ** (m // 2)))
            )
            require(s_frac_tail_eval(alpha, 1, deg, sz) == fub, f"(q, y)-Fubini S-fraction at q={q}, y={y}")
            if y == -1:
                for m in range(1, deg + 1):
                    k_idx = (m + 1) // 2
                    cm_expected = (q ** (k_idx - 1)) * (q ** k_idx - 1) if m % 2 == 1 else (q ** k_idx - 1) ** 2
                    require(
                        alpha(m) * (-(q - 1)) == cm_expected,
                        f"(q, -1)-Fubini substitution alpha_{m} * (-(q-1)) == c_{m}(q) at q={q}",
                    )
            # General-y Koekoek-Swarttouw q-Meixner check (Theorem 1.5(ii)): M_n(1 + (q-1)T; 1, y; Q)
            Q_fub = Fraction(1, q)
            y_frac = Fraction(y)
            fub_rat = [Fraction(val) for val in fub]
            p_fub: List[List[Fraction]] = [[Fraction(1)], [-y_frac, Fraction(1)]]
            for k_f in range(1, 5):
                bk_f = Fraction(y * (q ** k_f) * qint[k_f + 1] + qint[k_f] * (1 + y * (q ** k_f)))
                lk_f = Fraction(y * (q ** (k_f - 1)) * (qint[k_f] ** 2) * (1 + y * (q ** k_f)))
                nxt_f = [Fraction(0)] * (k_f + 2)
                for d_f, c_f in enumerate(p_fub[k_f]):
                    nxt_f[d_f + 1] += c_f
                    nxt_f[d_f] -= bk_f * c_f
                for d_f, c_f in enumerate(p_fub[k_f - 1]):
                    nxt_f[d_f] -= lk_f * c_f
                p_fub.append(nxt_f)
            for n_f in range(6):
                mn_poly = [Fraction(0)] * (n_f + 1)
                v_poch = [Fraction(1)]
                for k_f in range(n_f + 1):
                    if k_f > 0:
                        qj = Q_fub ** (k_f - 1)
                        v_poch = fpoly_mul(v_poch, [1 - qj, -Fraction(q - 1) * qj])
                    wt_f = (
                        qpoch_frac(Q_fub ** (-n_f), Q_fub, k_f)
                        / (qpoch_frac(Q_fub, Q_fub, k_f) ** 2)
                        * ((-Q_fub ** (n_f + 1) / y_frac) ** k_f)
                    )
                    for d_f, cv_f in enumerate(v_poch):
                        mn_poly[d_f] += wt_f * cv_f
                scale_f = (
                    (Q_fub ** (n_f * n_f))
                    / ((y_frac ** n_f) * qpoch_frac(Q_fub, Q_fub, n_f))
                    * (Fraction(1 - q) ** n_f)
                )
                expected_mn = [scale_f * c_f for c_f in p_fub[n_f]]
                require(mn_poly == expected_mn, f"general-y q-Meixner identity at q={q}, y={y}, n={n_f}")
                mom_mn = sum(c_f * fub_rat[d_f] for d_f, c_f in enumerate(mn_poly))
                require(
                    mom_mn == (Fraction(1) if n_f == 0 else Fraction(0)),
                    f"L^Fub(M_{n_f}) == delta_{n_f,0} at q={q}, y={y}",
                )

        # Inverse binomial transform B_inv_q(x) = F_q(x/(1+x))/(1+x); at q = 2, [x^n] B_inv_2(x) = A005327(n + 1)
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
        b_inv_q = [
            sum(((-1) ** (n - j)) * math.comb(n, j) * fq_indep[j] for j in range(n + 1))
            for n in range(sz)
        ]
        rec_seq = [1]
        for n in range(1, sz):
            rec_seq.append((q ** n - 1) * rec_seq[-1] + (-1) ** n)
        require(b_inv_q == rec_seq, f"B_inv_q recurrence at q={q}")
        if q == 2:
            for n in range(7):
                require(
                    b_inv_q[n] == A005327_FROM_INDEX_1[n + 1],
                    f"[x^{n}] B_inv_2(x) == A005327({n + 1}) offset-1 prefix check",
                )
        R_inv = [[0] * (deg + 3) for _ in range(sz)]
        R_inv[0][0] = 1
        for m in range(deg):
            for k in range(m + 2):
                bk = (q - 2) if k == 0 else ((q ** k - 1) ** 2 + (q ** k) * (q ** (k + 1) - 1) - 1)
                lk1 = (q ** k) * ((q ** (k + 1) - 1) ** 3)
                R_inv[m + 1][k] = (R_inv[m][k - 1] if k > 0 else 0) + bk * R_inv[m][k] + lk1 * R_inv[m][k + 1]
        require([R_inv[m][0] for m in range(sz)] == b_inv_q, f"B_inv_q J-fraction at q={q}")

    # 5. Four-parameter S-fraction F(t; q, a, b, c), Jelinek Lemma 2.8, and CommRing Favard/reciprocal checks
    def q_int_val(qv: int, n_idx: int) -> int:
        return sum(qv ** j for j in range(n_idx))

    def four_param_series(qv: int, av: int, bv: int, cv: int, sz: int) -> List[int]:
        basis_cur = [1] + [0] * (sz - 1)
        out_s = [0] * sz
        num_prod = 1
        for n_idx in range(sz):
            for d_idx in range(n_idx, sz):
                out_s[d_idx] += num_prod * basis_cur[d_idx]
            if n_idx < sz - 1:
                qi = q_int_val(qv, n_idx + 1)
                num_prod *= av + bv * qi
                den_inv = ps_inv_unit1([1, -(cv * qi)] + [0] * (sz - 2), sz)
                basis_cur = ps_mul(basis_cur, [0] + den_inv[:-1], sz)
        return out_s

    for (qv, av, bv, cv) in ((2, 1, 3, -2), (3, -1, 2, 1), (4, 0, 3, -3), (0, 2, -1, 3), (-1, 1, 2, -1)):
        sz4 = 11
        f4 = four_param_series(qv, av, bv, cv, sz4)
        alpha4 = lambda m, qv=qv, av=av, bv=bv, cv=cv: (
            0 if m == 0 else (
                (qv ** (m // 2)) * (av + bv * q_int_val(qv, m // 2 + 1))
                if m % 2 == 1
                else q_int_val(qv, m // 2) * (cv + bv * (qv ** (m // 2)))
            )
        )
        require(s_frac_tail_eval(alpha4, 1, sz4 - 1, sz4) == f4, f"4-param S-fraction at {(qv, av, bv, cv)}")
        for m_h in range(6):
            det4 = bareiss_det([[f4[i + j] for j in range(m_h)] for i in range(m_h)])
            exp_q4 = math.comb(m_h, 3)
            closed4 = (qv ** exp_q4 if exp_q4 > 0 else 1)
            for r_h in range(1, m_h):
                qr = q_int_val(qv, r_h)
                closed4 *= (qr * (av + bv * qr) * (cv + bv * (qv ** r_h))) ** (m_h - r_h)
            require(det4 == closed4, f"4-param Hankel det at {(qv, av, bv, cv)}, m={m_h}")

    # Jelinek Lemma 2.8 functional equation: (1 + v*t)*H(t, v, w) == 1 + (v + w + v*w)*t*H(t, v + w + v*w, w)
    for (vv, wv) in ((1, 1), (2, 3), (0, 3), (-2, 2)):
        szj = 11
        h_vw = four_param_series(1 + wv, 0, wv * (1 + vv), -wv, szj)
        vp = vv + wv + vv * wv
        h_next = four_param_series(1 + wv, 0, wv * (1 + vp), -wv, szj)
        lhs_j = ps_mul([1, vv] + [0] * (szj - 2), h_vw, szj)
        rhs_j = [1] + [vp * val for val in h_next[:-1]]
        require(lhs_j == rhs_j, f"Jelinek Lemma 2.8 functional eq at (v={vv}, w={wv})")

    # CommRing q-Meixner Favard orthogonality & reciprocal continuant Q^(1)_{2n}(X) == reflect_n(p_n)(X)
    for qv in (-1, 0, 1, 2, 3, 4):
        szm = 15
        fqm = four_param_series(qv, 0, qv - 1, -(qv - 1), szm)
        b_qm = lambda k, qv=qv: (qv ** k - 1) ** 2 + (qv ** k) * (qv ** (k + 1) - 1)
        l_qm = lambda k, qv=qv: (qv ** k) * ((qv ** (k + 1) - 1) ** 3)
        polys: List[List[int]] = [[1], [-b_qm(0), 1]]
        for n_p in range(1, 6):
            prev1, prev2 = polys[n_p], polys[n_p - 1]
            p_next = [0] * (n_p + 2)
            for d_p, c_p in enumerate(prev1):
                p_next[d_p + 1] += c_p
                p_next[d_p] -= b_qm(n_p) * c_p
            for d_p, c_p in enumerate(prev2):
                p_next[d_p] -= l_qm(n_p - 1) * c_p
            polys.append(p_next)
        q_conv: List[List[int]] = [[1], [1]]
        for m_c in range(1, 13):
            k_c = (m_c + 1) // 2
            cm_c = (qv ** (k_c - 1)) * (qv ** k_c - 1) if m_c % 2 == 1 else (qv ** k_c - 1) ** 2
            qn = list(q_conv[-1]) + [0] * max(0, len(q_conv[-2]) + 1 - len(q_conv[-1]))
            for d_c, val_c in enumerate(q_conv[-2]):
                qn[d_c + 1] -= cm_c * val_c
            q_conv.append(qn)
        for n_p in range(7):
            for j_p in range(n_p + 1):
                q2n_j = q_conv[2 * n_p][j_p] if j_p < len(q_conv[2 * n_p]) else 0
                require(q2n_j == polys[n_p][n_p - j_p], f"reciprocal Q_{{2*{n_p}}} at q={qv}, j={j_p}")
            for m_p in range(7):
                prod_mn = [0] * (n_p + m_p + 1)
                for i_p, a_p in enumerate(polys[m_p]):
                    for j_p, b_p in enumerate(polys[n_p]):
                        prod_mn[i_p + j_p] += a_p * b_p
                mom_val = sum(c_p * fqm[d_p] for d_p, c_p in enumerate(prod_mn))
                exp_norm = math.prod(l_qm(r_p) for r_p in range(n_p)) if m_p == n_p else 0
                require(mom_val == exp_norm, f"Favard orthogonality at q={qv}, m={m_p}, n={n_p}")

    return {
        "combinatorial_matrix_counts_small_qn": matrix_counts,
        "hq_eq_gq_minus_w_sfrac_q3_s1_to_s5": sfrac_h3,
        "hq_eq_gq_minus_w_sfrac_q5_s1_to_s5": sfrac_h5,
        "a169726_prefix_k0_to_7_matched": True,
        "qfubini_deg10_and_b_inv_2_a005327_n0_to_6_matched": True,
        "four_param_jelinek_and_commring_qmeixner_verified": True,
    }


class MPoly:
    """Exact sparse multivariate polynomial over Z in nvars indeterminates."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars: int, terms: Dict[tuple[int, ...], int] | None = None) -> None:
        self.nvars = nvars
        self.terms = {k: v for k, v in (terms or {}).items() if v != 0}

    @staticmethod
    def const(nvars: int, c: int) -> "MPoly":
        return MPoly(nvars, {(0,) * nvars: c} if c else {})

    @staticmethod
    def var(nvars: int, idx: int) -> "MPoly":
        exps = [0] * nvars
        exps[idx] = 1
        return MPoly(nvars, {tuple(exps): 1})

    def __bool__(self) -> bool:
        return bool(self.terms)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, int):
            return self == MPoly.const(self.nvars, other)
        if not isinstance(other, MPoly) or self.nvars != other.nvars:
            return False
        return self.terms == other.terms

    def __neg__(self) -> "MPoly":
        return MPoly(self.nvars, {k: -v for k, v in self.terms.items()})

    def __add__(self, other: "MPoly | int") -> "MPoly":
        if isinstance(other, int):
            other = MPoly.const(self.nvars, other)
        res = dict(self.terms)
        for k, v in other.terms.items():
            nv = res.get(k, 0) + v
            if nv:
                res[k] = nv
            else:
                res.pop(k, None)
        return MPoly(self.nvars, res)

    __radd__ = __add__

    def __sub__(self, other: "MPoly | int") -> "MPoly":
        if isinstance(other, int):
            other = MPoly.const(self.nvars, other)
        return self + (-other)

    def __rsub__(self, other: int) -> "MPoly":
        return MPoly.const(self.nvars, other) - self

    def __mul__(self, other: "MPoly | int") -> "MPoly":
        if isinstance(other, int):
            return MPoly(self.nvars) if other == 0 else MPoly(self.nvars, {k: v * other for k, v in self.terms.items()})
        res: Dict[tuple[int, ...], int] = {}
        for k1, v1 in self.terms.items():
            for k2, v2 in other.terms.items():
                k = tuple(a + b for a, b in zip(k1, k2))
                res[k] = res.get(k, 0) + v1 * v2
        return MPoly(self.nvars, res)

    __rmul__ = __mul__

    def __pow__(self, n: int) -> "MPoly":
        require(n >= 0, "MPoly exponent must be non-negative")
        res = MPoly.const(self.nvars, 1)
        base = self
        e = n
        while e > 0:
            if e & 1:
                res = res * base
            base = base * base
            e >>= 1
        return res

    def eval_at(self, vals: Sequence[int]) -> int:
        total = 0
        for exps, coeff in self.terms.items():
            term = coeff
            for v, e in zip(vals, exps):
                if e:
                    term *= v ** e
            total += term
        return total


def ring_up_trim(p: List[Any], zero: Any) -> List[Any]:
    out = list(p)
    while out and out[-1] == zero:
        out.pop()
    return out


def ring_up_add(p: Sequence[Any], q: Sequence[Any], zero: Any) -> List[Any]:
    n = max(len(p), len(q))
    return ring_up_trim([(p[i] if i < len(p) else zero) + (q[i] if i < len(q) else zero) for i in range(n)], zero)


def ring_up_sub(p: Sequence[Any], q: Sequence[Any], zero: Any) -> List[Any]:
    n = max(len(p), len(q))
    return ring_up_trim([(p[i] if i < len(p) else zero) - (q[i] if i < len(q) else zero) for i in range(n)], zero)


def ring_up_scale(c: Any, p: Sequence[Any], zero: Any) -> List[Any]:
    return ring_up_trim([c * x for x in p], zero)


def ring_up_mul(p: Sequence[Any], q: Sequence[Any], zero: Any) -> List[Any]:
    if not p or not q:
        return []
    res = [zero] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a != zero:
            for j, b in enumerate(q):
                if b != zero:
                    res[i + j] = res[i + j] + a * b
    return ring_up_trim(res, zero)


def ring_up_coeff(p: Sequence[Any], d: int, zero: Any) -> Any:
    return p[d] if 0 <= d < len(p) else zero


def ring_ps_mul(f: Sequence[Any], g: Sequence[Any], deg: int, zero: Any) -> List[Any]:
    res = [zero] * (deg + 1)
    for i in range(min(len(f), deg + 1)):
        fi = f[i]
        if fi != zero:
            for j in range(min(len(g), deg + 1 - i)):
                gj = g[j]
                if gj != zero:
                    res[i + j] = res[i + j] + fi * gj
    return res


def ring_ps_inv_unit(f: Sequence[Any], deg: int, zero: Any, one: Any) -> List[Any]:
    require(len(f) > 0 and f[0] == one, "ring_ps_inv_unit requires constant term 1")
    g = [zero] * (deg + 1)
    g[0] = one
    for n in range(1, deg + 1):
        s = zero
        for k in range(1, min(n + 1, len(f))):
            if f[k] != zero and g[n - k] != zero:
                s = s + f[k] * g[n - k]
        g[n] = -s
    return g


def ring_det_minor(mat: Sequence[Sequence[Any]], zero: Any, one: Any) -> Any:
    n = len(mat)
    if n == 0:
        return one
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = zero
    for j in range(n):
        entry = mat[0][j]
        if entry != zero:
            sub = [[mat[r][c] for c in range(n) if c != j] for r in range(1, n)]
            term = entry * ring_det_minor(sub, zero, one)
            total = total + term if (j % 2 == 0) else total - term
    return total


def r_qint(q: Any, n: int, zero: Any, one: Any) -> Any:
    res = zero
    p = one
    for _ in range(n):
        res = res + p
        p = p * q
    return res


def r_biparam_qint(p: Any, r: Any, n: int, zero: Any, one: Any) -> Any:
    if n <= 0:
        return zero
    total = zero
    for i in range(n):
        total = total + (p ** i) * (r ** (n - 1 - i))
    return total


def r_qfac(q: Any, n: int, zero: Any, one: Any) -> Any:
    res = one
    for i in range(1, n + 1):
        res = res * r_qint(q, i, zero, one)
    return res


def r_qfalling(q: Any, n: int, one: Any) -> Any:
    res = one
    for i in range(1, n + 1):
        res = res * (q ** i - one)
    return res


def r_qbinom_table(q: Any, nmax: int, zero: Any, one: Any) -> List[List[Any]]:
    qb = [[zero] * (nmax + 1) for _ in range(nmax + 1)]
    for n in range(nmax + 1):
        qb[n][0] = one
        for k in range(1, n + 1):
            qb[n][k] = (q ** k) * qb[n - 1][k] + qb[n - 1][k - 1]
    return qb


def r_qstirling_table(q: Any, nmax: int, zero: Any, one: Any) -> List[List[Any]]:
    st = [[zero] * (nmax + 1) for _ in range(nmax + 1)]
    st[0][0] = one
    qints = [r_qint(q, k, zero, one) for k in range(nmax + 1)]
    for n in range(1, nmax + 1):
        for k in range(1, n + 1):
            st[n][k] = qints[k] * st[n - 1][k] + st[n - 1][k - 1]
    return st


def r_fp_rising(q: Any, a: Any, b: Any, k: int, r: int, zero: Any, one: Any) -> Any:
    res = one
    for i in range(r):
        res = res * (a + b * r_qint(q, k + i + 1, zero, one))
    return res


def r_fp_coeff(q: Any, a: Any, b: Any, c: Any, m: int, zero: Any, one: Any) -> Any:
    if m == 0:
        return zero
    k = m // 2
    if m % 2 == 1:
        return (q ** k) * (a + b * r_qint(q, k + 1, zero, one))
    return r_qint(q, k, zero, one) * (c + b * (q ** k))


def r_fp_jden(q: Any, a: Any, b: Any, c: Any, k: int, zero: Any, one: Any) -> Any:
    return r_qint(q, k, zero, one) * (c + b * (q ** k)) + (q ** k) * (a + b * r_qint(q, k + 1, zero, one))


def r_fp_jlambda(q: Any, a: Any, b: Any, c: Any, k: int, zero: Any, one: Any) -> Any:
    return r_fp_coeff(q, a, b, c, 2 * k + 1, zero, one) * r_fp_coeff(q, a, b, c, 2 * (k + 1), zero, one)


def r_orth_polys(b_fn: Callable[[int], Any], lam_fn: Callable[[int], Any], nmax: int, zero: Any, one: Any) -> List[List[Any]]:
    ps = [[one]]
    if nmax >= 1:
        ps.append(ring_up_trim([-b_fn(0), one], zero))
    for n in range(nmax - 1):
        t1 = ring_up_mul([-b_fn(n + 1), one], ps[n + 1], zero)
        t2 = ring_up_scale(lam_fn(n), ps[n], zero)
        ps.append(ring_up_sub(t1, t2, zero))
    return ps


def r_fp_newton_basis(q: Any, c: Any, nmax: int, zero: Any, one: Any) -> List[List[Any]]:
    ns = [[one]]
    for k in range(nmax):
        ns.append(ring_up_mul([-c * r_qint(q, k, zero, one), one], ns[-1], zero))
    return ns


def r_fishburn_newton_basis(q: Any, nmax: int, zero: Any, one: Any) -> List[List[Any]]:
    ns = [[one]]
    for k in range(nmax):
        ns.append(ring_up_mul([q ** k - one, one], ns[-1], zero))
    return ns


def r_fp_gf_and_bases(q: Any, a: Any, b: Any, c: Any, deg: int, zero: Any, one: Any) -> tuple[List[Any], List[List[Any]]]:
    bases: List[List[Any]] = []
    cur = [one] + [zero] * deg
    bases.append(cur[:])
    gf = [zero] * (deg + 1)
    num = one
    for n in range(deg + 1):
        for d in range(n, deg + 1):
            if num != zero and cur[d] != zero:
                gf[d] = gf[d] + num * cur[d]
        if n < deg:
            qi = r_qint(q, n + 1, zero, one)
            num = num * (a + b * qi)
            inv = ring_ps_inv_unit([one, -c * qi], deg, zero, one)
            cur = [zero] + ring_ps_mul(cur, inv, deg, zero)[:-1]
            bases.append(cur[:])
    return gf, bases


def r_moment_func(s_ps: Sequence[Any], f_poly: Sequence[Any], zero: Any) -> Any:
    tot = zero
    for d, coeff in enumerate(f_poly):
        if coeff != zero:
            tot = tot + coeff * s_ps[d]
    return tot


def r_gen_conv_q(alpha_fn: Callable[[int], Any], mmax: int, zero: Any, one: Any) -> List[List[Any]]:
    qs = [[one], [one]]
    for m in range(mmax - 1):
        shifted = [zero] + ring_up_scale(alpha_fn(m + 1), qs[m], zero)
        qs.append(ring_up_sub(qs[m + 1], shifted, zero))
    return qs


def jelinek_raw_gf(v_el: Any, w_el: Any, x_el: Any, y_el: Any, deg_t: int, zero: Any, one: Any) -> List[Any]:
    vs = [v_el]
    xs = [x_el]
    for _ in range(max(0, deg_t - 1)):
        vs.append(vs[-1] + w_el + vs[-1] * w_el)
        xs.append(xs[-1] + y_el + xs[-1] * y_el)
    g = [zero] * (deg_t + 1)
    for i in range(deg_t - 1, -1, -1):
        num = [zero] * (deg_t + 1)
        num[1] = xs[i]
        for d in range(1, deg_t):
            if g[d] != zero:
                num[d + 1] = num[d + 1] + vs[i] * g[d]
        inv_den = ring_ps_inv_unit([one, vs[i]], deg_t, zero, one)
        g = ring_ps_mul(num, inv_den, deg_t, zero)
    return g


def verify_wave2_strengthenings(deg: int) -> dict:
    # 1. Symbolic Z[q, a, b, c] Newton expansion, moments, Favard orthogonality & reciprocity
    z0_4, z1_4 = MPoly.const(4, 0), MPoly.const(4, 1)
    q4, a4, b4, c4 = (MPoly.var(4, i) for i in range(4))
    nmax_fp = 5
    qb4 = r_qbinom_table(q4, nmax_fp + 2, z0_4, z1_4)
    fp_orth = r_orth_polys(
        lambda k: r_fp_jden(q4, a4, b4, c4, k, z0_4, z1_4),
        lambda k: r_fp_jlambda(q4, a4, b4, c4, k, z0_4, z1_4),
        nmax_fp, z0_4, z1_4,
    )
    fp_newton = r_fp_newton_basis(q4, c4, nmax_fp, z0_4, z1_4)

    def fp_wt4(m: int, k: int) -> MPoly:
        return z0_4 if (k < 0 or k > m) else qb4[m][k] * r_fp_rising(q4, a4, b4, k, m - k, z0_4, z1_4)

    def fp_ncoeff4(n: int, k: int) -> MPoly:
        if k < 0 or k > n:
            return z0_4
        sgn = -1 if (n - k) % 2 else 1
        return sgn * (q4 ** math.comb(n - k, 2)) * fp_wt4(n, k)

    for n in range(nmax_fp + 1):
        rhs_n: List[MPoly] = []
        for k in range(n + 1):
            rhs_n = ring_up_add(rhs_n, ring_up_scale(fp_ncoeff4(n, k), fp_newton[k], z0_4), z0_4)
        require(fp_orth[n] == rhs_n, f"fourParamOrthPoly_eq_newton_sum Z[q,a,b,c] at n={n}")
    for n in range(nmax_fp - 1):
        for k in range(n + 3):
            prev_u = z0_4 if k == 0 else fp_ncoeff4(n + 1, k - 1)
            rhs_u = (
                prev_u
                + (c4 * r_qint(q4, k, z0_4, z1_4) - r_fp_jden(q4, a4, b4, c4, n + 1, z0_4, z1_4)) * fp_ncoeff4(n + 1, k)
                - r_fp_jlambda(q4, a4, b4, c4, n, z0_4, z1_4) * fp_ncoeff4(n, k)
            )
            require(fp_ncoeff4(n + 2, k) == rhs_u, f"fourParamNewtonCoeff_step at n={n}, k={k}")

    s_fp, bases_fp = r_fp_gf_and_bases(q4, a4, b4, c4, 2 * nmax_fp + 1, z0_4, z1_4)
    for r in range(nmax_fp + 1):
        for k in range(nmax_fp + 1):
            require(
                r_moment_func(bases_fp[r], fp_newton[k], z0_4) == (z1_4 if r == k else z0_4),
                f"fourParam basis/Newton Kronecker duality at r={r}, k={k}",
            )
    for k in range(nmax_fp + 1):
        require(
            r_moment_func(s_fp, fp_newton[k], z0_4) == r_fp_rising(q4, a4, b4, 0, k, z0_4, z1_4),
            f"fourParamMoment_newtonBasis at k={k}",
        )
    for m in range(nmax_fp + 1):
        for n in range(nmax_fp + 1):
            val_mn = r_moment_func(s_fp, ring_up_mul(fp_orth[m], fp_orth[n], z0_4), z0_4)
            if m == n:
                lam_p = z1_4
                for r in range(n):
                    lam_p = lam_p * r_fp_jlambda(q4, a4, b4, c4, r, z0_4, z1_4)
                require(val_mn == lam_p, f"fourParam Favard norm at n={n}")
            else:
                require(val_mn == z0_4, f"fourParam Favard orthogonality at m={m}, n={n}")
        for r in range(m):
            require(r_moment_func(s_fp, [z0_4] * r + fp_orth[m], z0_4) == z0_4, f"fourParam X^{r} p_{m} == 0")

    qs_fp = r_gen_conv_q(lambda m: r_fp_coeff(q4, a4, b4, c4, m, z0_4, z1_4), 2 * nmax_fp, z0_4, z1_4)
    for n in range(nmax_fp - 1):
        rec_rhs = ring_up_sub(
            ring_up_mul([z1_4, -r_fp_jden(q4, a4, b4, c4, n + 1, z0_4, z1_4)], qs_fp[2 * (n + 1)], z0_4),
            [z0_4, z0_4] + ring_up_scale(r_fp_jlambda(q4, a4, b4, c4, n, z0_4, z1_4), qs_fp[2 * n], z0_4),
            z0_4,
        )
        require(qs_fp[2 * (n + 2)] == rec_rhs, f"genConv_even_rec at n={n}")
    for n in range(nmax_fp + 1):
        for j in range(n + 3):
            exp_c = ring_up_coeff(fp_orth[n], n - j, z0_4) if j <= n else z0_4
            require(ring_up_coeff(qs_fp[2 * n], j, z0_4) == exp_c, f"fourParamConvQ reciprocity at n={n}, j={j}")

    # Integer checks scaled by deg for fourParamOrthPoly_eq_newton_sum & qMeixnerPoly_eq_newton_sum & catWeight
    int_nmax = deg // 2
    for (qv, av, bv, cv) in ((2, 1, 3, -2), (3, -1, 2, 1), (4, 0, 3, -3), (0, 2, -1, 3), (-1, 1, 2, -1)):
        qbi = r_qbinom_table(qv, int_nmax, 0, 1)
        p_i = r_orth_polys(
            lambda k, qv=qv, av=av, bv=bv, cv=cv: r_fp_jden(qv, av, bv, cv, k, 0, 1),
            lambda k, qv=qv, av=av, bv=bv, cv=cv: r_fp_jlambda(qv, av, bv, cv, k, 0, 1),
            int_nmax, 0, 1,
        )
        nb_i = r_fp_newton_basis(qv, cv, int_nmax, 0, 1)
        for n in range(int_nmax + 1):
            rhs_i: List[int] = []
            for k in range(n + 1):
                sgn = -1 if (n - k) % 2 else 1
                wt = qbi[n][k] * r_fp_rising(qv, av, bv, k, n - k, 0, 1)
                c_nk = sgn * ((qv ** math.comb(n - k, 2)) if math.comb(n - k, 2) > 0 else 1) * wt
                rhs_i = ring_up_add(rhs_i, ring_up_scale(c_nk, nb_i[k], 0), 0)
            require(p_i[n] == rhs_i, f"int fourParamOrthPoly_eq_newton_sum at {(qv,av,bv,cv)}, n={n}")

    for qv in Q_TEST_VALUES:
        qbi_full = r_qbinom_table(qv, deg, 0, 1)
        for m in range(deg + 1):
            for k in range(m + 2):
                cat_w = 0 if k > m else (qbi_full[m][k] ** 2) * r_qfalling(qv, m - k, 1)
                fp_w = 0 if k > m else qbi_full[m][k] * r_fp_rising(qv, 0, qv - 1, k, m - k, 0, 1)
                require(cat_w == fp_w, f"int catWeight == fourParamWeight at q={qv}, m={m}, k={k}")
        qm_i = r_orth_polys(
            lambda k, qv=qv: (qv ** k - 1) ** 2 + (qv ** k) * (qv ** (k + 1) - 1),
            lambda k, qv=qv: (qv ** k) * ((qv ** (k + 1) - 1) ** 3),
            int_nmax, 0, 1,
        )
        nb_qm = r_fishburn_newton_basis(qv, int_nmax, 0, 1)
        for n in range(int_nmax + 1):
            rhs_qm: List[int] = []
            for k in range(n + 1):
                sgn = -1 if (n - k) % 2 else 1
                qexp = math.comb(n - k, 2)
                c_nk = sgn * ((qv ** qexp) if qexp > 0 else 1) * (qbi_full[n][k] ** 2) * r_qfalling(qv, n - k, 1)
                rhs_qm = ring_up_add(rhs_qm, ring_up_scale(c_nk, nb_qm[k], 0), 0)
            require(qm_i[n] == rhs_qm, f"int qMeixnerPoly_eq_newton_sum at q={qv}, n={n}")

    # 2. Symbolic Z[q] catWeight, qMeixnerPoly_eq_newton_sum, shifted Fishburn Hankel & q-Laguerre + 8-base
    z0_1, z1_1 = MPoly.const(1, 0), MPoly.const(1, 1)
    q1 = MPoly.var(1, 0)
    m_zq = min(deg, 16)
    qb1 = r_qbinom_table(q1, m_zq + 1, z0_1, z1_1)
    for n in range(m_zq):
        for k in range(n + 2):
            require(
                r_qint(q1, n + 1 - k, z0_1, z1_1) * qb1[n + 1][k] == r_qint(q1, n + 1, z0_1, z1_1) * qb1[n][k],
                f"qBinom_qInt_row_absorption Z[q] at n={n}, k={k}",
            )
    for m in range(m_zq + 1):
        for k in range(m + 2):
            cat_sym = z0_1 if k > m else (qb1[m][k] ** 2) * r_qfalling(q1, m - k, z1_1)
            fp_sym = z0_1 if k > m else qb1[m][k] * r_fp_rising(q1, z0_1, q1 - z1_1, k, m - k, z0_1, z1_1)
            require(cat_sym == fp_sym, f"symbolic catWeight == fourParamWeight(q,0,q-1) at m={m}, k={k}")

    nmax_qm_sym = 8
    qm_sym = r_orth_polys(
        lambda k: (q1 ** k - z1_1) ** 2 + (q1 ** k) * (q1 ** (k + 1) - z1_1),
        lambda k: (q1 ** k) * ((q1 ** (k + 1) - z1_1) ** 3),
        nmax_qm_sym, z0_1, z1_1,
    )
    fp_fish_sym = r_orth_polys(
        lambda k: r_fp_jden(q1, z0_1, q1 - z1_1, -(q1 - z1_1), k, z0_1, z1_1),
        lambda k: r_fp_jlambda(q1, z0_1, q1 - z1_1, -(q1 - z1_1), k, z0_1, z1_1),
        nmax_qm_sym, z0_1, z1_1,
    )
    nb_fish_sym = r_fishburn_newton_basis(q1, nmax_qm_sym, z0_1, z1_1)
    require(qm_sym == fp_fish_sym, "fourParamOrthPoly(q,0,q-1,-(q-1)) == qMeixnerPoly in Z[q]")
    require(nb_fish_sym == r_fp_newton_basis(q1, -(q1 - z1_1), nmax_qm_sym, z0_1, z1_1), "Newton basis match in Z[q]")
    for n in range(nmax_qm_sym + 1):
        rhs_qms: List[MPoly] = []
        for k in range(n + 1):
            sgn = -1 if (n - k) % 2 else 1
            c_nk = sgn * (q1 ** math.comb(n - k, 2)) * (qb1[n][k] ** 2) * r_qfalling(q1, n - k, z1_1)
            rhs_qms = ring_up_add(rhs_qms, ring_up_scale(c_nk, nb_fish_sym[k], z0_1), z0_1)
        require(qm_sym[n] == rhs_qms, f"qMeixnerPoly_eq_newton_sum Z[q] at n={n}")

    s_fish, _ = r_fp_gf_and_bases(q1, z0_1, q1 - z1_1, -(q1 - z1_1), 11, z0_1, z1_1)
    for m in range(6):
        d_sh = ring_det_minor([[s_fish[i + j + 1] for j in range(m)] for i in range(m)], z0_1, z1_1)
        fa = (q1 - z1_1) ** m
        fb = ((q1 - z1_1) ** m) * (q1 ** (m * (m - 1) * (m + 1) // 6))
        for r in range(1, m):
            base_r = ((q1 ** r - z1_1) ** 2) * (q1 ** (r + 1) - z1_1)
            fa = fa * (((q1 ** r) * base_r) ** (m - r))
            fb = fb * (base_r ** (m - r))
        require(d_sh == fa and d_sh == fb, f"fishburn_shifted_hankel_det Z[q] at m={m}")

    # Simion-Stanton q-Laguerre (0, 1, 0) & 8-base identity [n]_{q^2, q} = q^(n-1)[n]_q
    for n in range(1, deg + 1):
        bi_q = r_biparam_qint(q1 ** 2, q1, n, z0_1, z1_1)
        rhs_bi = (q1 ** (n - 1)) * r_qint(q1, n, z0_1, z1_1)
        require(bi_q == rhs_bi, f"8-base [n]_{{q^2, q}} == q^(n-1)[n]_q in Z[q] at n={n}")
        require(((q1 ** 2) - q1) * bi_q == (q1 ** (2 * n)) - (q1 ** n), f"8-base difference check at n={n}")
    for k in range(deg + 1):
        bk_8 = r_biparam_qint(q1 ** 2, q1, k + 1, z0_1, z1_1) + q1 * r_biparam_qint(q1 ** 2, q1, k, z0_1, z1_1)
        gk_8 = q1 * (r_biparam_qint(q1 ** 2, q1, k + 1, z0_1, z1_1) ** 2)
        require(
            bk_8 == r_fp_jden(q1, z0_1, z1_1, z0_1, k, z0_1, z1_1)
            and bk_8 == (q1 ** k) * (r_qint(q1, k + 1, z0_1, z1_1) + r_qint(q1, k, z0_1, z1_1)),
            f"Simion-Stanton 8-base beta_k match at k={k}",
        )
        require(
            gk_8 == r_fp_jlambda(q1, z0_1, z1_1, z0_1, k, z0_1, z1_1)
            and gk_8 == (q1 ** (2 * k + 1)) * (r_qint(q1, k + 1, z0_1, z1_1) ** 2),
            f"Simion-Stanton 8-base gamma_{{k+1}} match at k={k}",
        )
    s_qlag, _ = r_fp_gf_and_bases(q1, z0_1, z1_1, z0_1, 11, z0_1, z1_1)
    for d in range(12):
        require(s_qlag[d] == r_qfac(q1, d, z0_1, z1_1), f"q-Laguerre [X^{d}] == [d]_q! in Z[q]")
    qlag_orth = r_orth_polys(
        lambda k: r_fp_jden(q1, z0_1, z1_1, z0_1, k, z0_1, z1_1),
        lambda k: r_fp_jlambda(q1, z0_1, z1_1, z0_1, k, z0_1, z1_1),
        5, z0_1, z1_1,
    )
    for m in range(6):
        for n in range(6):
            v_ql = r_moment_func(s_qlag, ring_up_mul(qlag_orth[m], qlag_orth[n], z0_1), z0_1)
            exp_ql = z0_1 if m != n else (q1 ** (n * n)) * (r_qfac(q1, n, z0_1, z1_1) ** 2)
            require(v_ql == exp_ql, f"q-Laguerre Favard at m={m}, n={n}")
    for m in range(6):
        d_ql = ring_det_minor([[s_qlag[i + j] for j in range(m)] for i in range(m)], z0_1, z1_1)
        exp_dql = q1 ** (m * (m - 1) * (2 * m - 1) // 6)
        for r in range(m - 1):
            exp_dql = exp_dql * (r_qint(q1, r + 1, z0_1, z1_1) ** (2 * (m - 1 - r)))
        require(d_ql == exp_dql, f"q-Laguerre Hankel det Z[q] at m={m}")

    return verify_wave2_specializations(deg, nmax_fp, m_zq, nmax_qm_sym, fp_orth, fp_newton, qb4, s_fish)


def verify_wave2_specializations(
    deg: int,
    nmax_fp: int,
    m_zq: int,
    nmax_qm_sym: int,
    fp_orth: List[List[MPoly]],
    fp_newton: List[List[MPoly]],
    qb4: List[List[MPoly]],
    s_fish: List[MPoly],
) -> dict:
    z0_1, z1_1 = MPoly.const(1, 0), MPoly.const(1, 1)
    q1 = MPoly.var(1, 0)
    z0_2, z1_2 = MPoly.const(2, 0), MPoly.const(2, 1)
    q2, y2 = MPoly.var(2, 0), MPoly.var(2, 1)

    # 3. Symbolic Z[q, y] & integer (q, y)-Fubini Favard, Newton moments, reciprocity & fubini_hankel_det
    nmax_fub = 5
    s_fub, _ = r_fp_gf_and_bases(q2, z0_2, y2, z1_2, 2 * nmax_fub + 1, z0_2, z1_2)
    st2 = r_qstirling_table(q2, 2 * nmax_fub + 1, z0_2, z1_2)
    for d in range(2 * nmax_fub + 2):
        fub_st = z0_2
        for k in range(d + 1):
            fub_st = fub_st + st2[d][k] * r_qfac(q2, k, z0_2, z1_2) * (y2 ** k)
        require(s_fub[d] == fub_st, f"fubiniGF == fourParamGF(q,0,y,1) in Z[q,y] at d={d}")
    fub_orth = r_orth_polys(
        lambda k: r_fp_jden(q2, z0_2, y2, z1_2, k, z0_2, z1_2),
        lambda k: r_fp_jlambda(q2, z0_2, y2, z1_2, k, z0_2, z1_2),
        nmax_fub, z0_2, z1_2,
    )
    fub_newton = r_fp_newton_basis(q2, z1_2, nmax_fub, z0_2, z1_2)
    for k in range(nmax_fub + 1):
        require(
            r_moment_func(s_fub, fub_newton[k], z0_2) == r_qfac(q2, k, z0_2, z1_2) * (y2 ** k),
            f"fubiniMoment_newtonBasis Z[q,y] at k={k}",
        )
    for m in range(nmax_fub + 1):
        for n in range(nmax_fub + 1):
            v_f = r_moment_func(s_fub, ring_up_mul(fub_orth[m], fub_orth[n], z0_2), z0_2)
            exp_f = z0_2
            if m == n:
                exp_f = z1_2
                for r in range(n):
                    exp_f = exp_f * r_fp_jlambda(q2, z0_2, y2, z1_2, r, z0_2, z1_2)
            require(v_f == exp_f, f"fubini Favard Z[q,y] at m={m}, n={n}")
    qs_fub = r_gen_conv_q(lambda m: r_fp_coeff(q2, z0_2, y2, z1_2, m, z0_2, z1_2), 2 * nmax_fub, z0_2, z1_2)
    for n in range(nmax_fub + 1):
        for j in range(n + 3):
            exp_cf = ring_up_coeff(fub_orth[n], n - j, z0_2) if j <= n else z0_2
            require(ring_up_coeff(qs_fub[2 * n], j, z0_2) == exp_cf, f"fubini reciprocity Z[q,y] at n={n}, j={j}")
    for m in range(6):
        d_fub = ring_det_minor([[s_fub[i + j] for j in range(m)] for i in range(m)], z0_2, z1_2)
        exp_dfub = (q2 ** math.comb(m, 3)) * (y2 ** math.comb(m, 2))
        for r in range(m - 1):
            fac_r = (r_qint(q2, r + 1, z0_2, z1_2) ** 2) * (z1_2 + y2 * (q2 ** (r + 1)))
            exp_dfub = exp_dfub * (fac_r ** (m - 1 - r))
        require(d_fub == exp_dfub, f"fubini_hankel_det Z[q,y] at m={m}")
    for qv in (-1, 0, 1, 2, 3):
        for yv in (-2, -1, 0, 1, 2):
            s_fi, _ = r_fp_gf_and_bases(qv, 0, yv, 1, 12, 0, 1)
            for m in range(7):
                det_fi = bareiss_det([[s_fi[i + j] for j in range(m)] for i in range(m)])
                exp_fi = (qv ** math.comb(m, 3)) * (yv ** math.comb(m, 2))
                for r in range(m - 1):
                    exp_fi *= ((r_qint(qv, r + 1, 0, 1) ** 2) * (1 + yv * (qv ** (r + 1)))) ** (m - 1 - r)
                require(det_fi == exp_fi, f"int fubini_hankel_det at q={qv}, y={yv}, m={m}")

    # 4. Zeng (1995) q-Charlier (y, 0, 1) & Simion-Stanton (1994/1996) q=1 Laguerre/Meixner + int q-Laguerre
    s_zeng, _ = r_fp_gf_and_bases(q2, y2, z0_2, z1_2, 10, z0_2, z1_2)
    bell_nums = [1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147, 115975]
    for d, bval in enumerate(bell_nums):
        z_poly = z0_2
        for k in range(d + 1):
            z_poly = z_poly + st2[d][k] * (y2 ** k)
        require(s_zeng[d] == z_poly and s_zeng[d].eval_at((1, 1)) == bval, f"Zeng q-Bell at d={d}")
    for k in range(6):
        require(
            r_fp_jden(q2, y2, z0_2, z1_2, k, z0_2, z1_2) == r_qint(q2, k, z0_2, z1_2) + (q2 ** k) * y2
            and r_fp_jlambda(q2, y2, z0_2, z1_2, k, z0_2, z1_2) == y2 * (q2 ** k) * r_qint(q2, k + 1, z0_2, z1_2),
            f"Zeng q-Charlier Jacobi params at k={k}",
        )
    z_orth = r_orth_polys(
        lambda k: r_fp_jden(q2, y2, z0_2, z1_2, k, z0_2, z1_2),
        lambda k: r_fp_jlambda(q2, y2, z0_2, z1_2, k, z0_2, z1_2),
        5, z0_2, z1_2,
    )
    for k in range(6):
        require(r_moment_func(s_zeng, fub_newton[k], z0_2) == y2 ** k, f"Zeng Newton moment at k={k}")
    for m in range(6):
        for n in range(6):
            vz = r_moment_func(s_zeng, ring_up_mul(z_orth[m], z_orth[n], z0_2), z0_2)
            exp_vz = z0_2 if m != n else (y2 ** n) * (q2 ** math.comb(n, 2)) * r_qfac(q2, n, z0_2, z1_2)
            require(vz == exp_vz, f"Zeng q-Charlier Favard at m={m}, n={n}")
        dz = ring_det_minor([[s_zeng[i + j] for j in range(m)] for i in range(m)], z0_2, z1_2)
        exp_dz = (q2 ** math.comb(m, 3)) * (y2 ** math.comb(m, 2))
        for r in range(m - 1):
            exp_dz = exp_dz * (r_qint(q2, r + 1, z0_2, z1_2) ** (m - 1 - r))
        require(dz == exp_dz, f"Zeng q-Charlier Hankel det at m={m}")

    s_ss1, _ = r_fp_gf_and_bases(z1_1, z0_1, q1, z1_1, 10, z0_1, z1_1)
    a000670 = [1, 1, 3, 13, 75, 541, 4683, 47293, 545835]
    for d, fval in enumerate(a000670):
        require(s_ss1[d].eval_at((1,)) == fval, f"Simion-Stanton q=1 A000670 at d={d}")
    ss1_orth = r_orth_polys(
        lambda k: r_fp_jden(z1_1, z0_1, q1, z1_1, k, z0_1, z1_1),
        lambda k: r_fp_jlambda(z1_1, z0_1, q1, z1_1, k, z0_1, z1_1),
        5, z0_1, z1_1,
    )
    for k in range(6):
        require(
            r_fp_jden(z1_1, z0_1, q1, z1_1, k, z0_1, z1_1) == q1 * (k + 1) + (z1_1 + q1) * k
            and r_fp_jlambda(z1_1, z0_1, q1, z1_1, k, z0_1, z1_1) == q1 * (z1_1 + q1) * ((k + 1) ** 2),
            f"Simion-Stanton q=1 Jacobi params at k={k}",
        )
    for m in range(6):
        for n in range(6):
            v1 = r_moment_func(s_ss1, ring_up_mul(ss1_orth[m], ss1_orth[n], z0_1), z0_1)
            exp_v1 = z0_1 if m != n else ((q1 * (z1_1 + q1)) ** n) * (math.factorial(n) ** 2)
            require(v1 == exp_v1, f"Simion-Stanton q=1 Favard at m={m}, n={n}")
        d_ss1 = ring_det_minor([[s_ss1[i + j] for j in range(m)] for i in range(m)], z0_1, z1_1)
        exp_dss1 = (q1 * (z1_1 + q1)) ** math.comb(m, 2)
        for r in range(m - 1):
            exp_dss1 = exp_dss1 * (((r + 1) ** 2) ** (m - 1 - r))
        require(d_ss1 == exp_dss1, f"Simion-Stanton q=1 Hankel det at m={m}")

    for qv in Q_TEST_VALUES:
        for n in range(1, deg + 1):
            require(
                r_biparam_qint(qv ** 2, qv, n, 0, 1) == (qv ** (n - 1)) * r_qint(qv, n, 0, 1),
                f"int 8-base [n]_{{q^2,q}} at q={qv}, n={n}",
            )

    # 5. Homogenized scaling (symbolic Z[q,a,b,c,s] & integer through deg)
    z0_5, z1_5 = MPoly.const(5, 0), MPoly.const(5, 1)
    q5, a5, b5, c5, s5 = (MPoly.var(5, i) for i in range(5))
    gf_u, _ = r_fp_gf_and_bases(q5, a5, b5, c5, 5, z0_5, z1_5)
    gf_s, _ = r_fp_gf_and_bases(q5, s5 * a5, s5 * b5, s5 * c5, 5, z0_5, z1_5)
    for d in range(6):
        require(gf_s[d] == (s5 ** d) * gf_u[d], f"symbolic homogenized GF scaling at d={d}")
    for k in range(5):
        require(
            r_fp_jden(q5, s5 * a5, s5 * b5, s5 * c5, k, z0_5, z1_5) == s5 * r_fp_jden(q5, a5, b5, c5, k, z0_5, z1_5)
            and r_fp_jlambda(q5, s5 * a5, s5 * b5, s5 * c5, k, z0_5, z1_5)
            == (s5 ** 2) * r_fp_jlambda(q5, a5, b5, c5, k, z0_5, z1_5),
            f"symbolic homogenized Jacobi scaling at k={k}",
        )
    p_u = r_orth_polys(
        lambda k: r_fp_jden(q5, a5, b5, c5, k, z0_5, z1_5),
        lambda k: r_fp_jlambda(q5, a5, b5, c5, k, z0_5, z1_5),
        4, z0_5, z1_5,
    )
    p_s = r_orth_polys(
        lambda k: r_fp_jden(q5, s5 * a5, s5 * b5, s5 * c5, k, z0_5, z1_5),
        lambda k: r_fp_jlambda(q5, s5 * a5, s5 * b5, s5 * c5, k, z0_5, z1_5),
        4, z0_5, z1_5,
    )
    for n in range(5):
        for d in range(n + 1):
            require(
                ring_up_coeff(p_s[n], d, z0_5) == (s5 ** (n - d)) * ring_up_coeff(p_u[n], d, z0_5),
                f"symbolic homogenized orthPoly scaling at n={n}, d={d}",
            )
    s_fub_m1, _ = r_fp_gf_and_bases(q1, z0_1, -z1_1, z1_1, 11, z0_1, z1_1)
    for d in range(12):
        require(((-(q1 - z1_1)) ** d) * s_fub_m1[d] == s_fish[d], f"Fubini-to-Fishburn scaling in Z[q] at d={d}")
    for sv in (-2, 0, 1, 3):
        for (qv, av, bv, cv) in ((2, 1, 2, 1), (3, 0, 2, -1), (-1, 2, -1, 1)):
            g1, _ = r_fp_gf_and_bases(qv, av, bv, cv, deg, 0, 1)
            g2, _ = r_fp_gf_and_bases(qv, sv * av, sv * bv, sv * cv, deg, 0, 1)
            for d in range(deg + 1):
                require(g2[d] == (sv ** d) * g1[d], f"int homogenized scaling at s={sv}, d={d}")

    # 6. Jelinek diagonal normalization G(t,v,w,v,w)/(t*v) == jelinekDiagGF(v,w) & negative controls
    v2, w2 = q2, y2
    deg_jel = 7
    g_jel = jelinek_raw_gf(v2, w2, v2, w2, deg_jel, z0_2, z1_2)
    h_jel, _ = r_fp_gf_and_bases(z1_2 + w2, z0_2, w2 * (z1_2 + v2), -w2, deg_jel - 1, z0_2, z1_2)
    require(g_jel[0] == z0_2 and g_jel[1] == v2, "Jelinek G(t,v,w,v,w) = t*v + O(t^2)")
    g_div_tv: List[MPoly] = []
    for d in range(deg_jel):
        raw_c = g_jel[d + 1]
        require(all(exps[0] >= 1 for exps in raw_c.terms), f"v divides [t^{d+1}] G(t,v,w,v,w)")
        div_v = MPoly(2, {(exps[0] - 1, exps[1]): val for exps, val in raw_c.terms.items()})
        require(v2 * div_v == raw_c and div_v == h_jel[d], f"G(t,v,w,v,w)/(t*v) == jelinekDiagGF at d={d}")
        g_div_tv.append(div_v)
    vp2 = v2 + w2 + v2 * w2
    h_jel_vp, _ = r_fp_gf_and_bases(z1_2 + w2, z0_2, w2 * (z1_2 + vp2), -w2, deg_jel - 2, z0_2, z1_2)
    lhs_jel = ring_ps_mul([z1_2, v2], g_div_tv[: deg_jel - 1], deg_jel - 2, z0_2)
    rhs_jel = [z1_2] + [vp2 * x for x in h_jel_vp[:-1]]
    require(lhs_jel == rhs_jel, "G(t,v,w,v,w)/(t*v) satisfies Jelinek eq. (1.7) in Z[v,w]")
    for (vv, wv) in ((1, 1), (2, 3), (-2, 2), (3, -1)):
        vf, wf = Fraction(vv), Fraction(wv)
        g_rat = jelinek_raw_gf(vf, wf, vf, wf, 8, Fraction(0), Fraction(1))
        h_rat, _ = r_fp_gf_and_bases(1 + wf, Fraction(0), wf * (1 + vf), -wf, 7, Fraction(0), Fraction(1))
        require([g_rat[d + 1] / vf for d in range(8)] == h_rat, f"rational G/(t*v) match at {(vv, wv)}")

    # Negative controls
    bad_newton: List[MPoly] = []
    z0_4 = MPoly.const(4, 0)
    q4, a4, b4 = MPoly.var(4, 0), MPoly.var(4, 1), MPoly.var(4, 2)
    for k in range(3):
        sgn = -1 if (2 - k) % 2 else 1
        wt = qb4[2][k] * r_fp_rising(q4, a4, b4, k, 2 - k, z0_4, MPoly.const(4, 1))
        bad_newton = ring_up_add(bad_newton, ring_up_scale(sgn * wt, fp_newton[k], z0_4), z0_4)
    require(fp_orth[2] != bad_newton, "neg control: missing q^C(n-k,2) in Newton sum")
    bad_sh2 = ((q1 - z1_1) ** 4) * ((q1 ** 2) - z1_1)
    require(
        ring_det_minor([[s_fish[i + j + 1] for j in range(2)] for i in range(2)], z0_1, z1_1) != bad_sh2,
        "neg control: missing q^r in fishburn_shifted_hankel_det",
    )
    bad_jel = [z1_2 + g_div_tv[0]] + g_div_tv[1 : deg_jel - 1]
    bad_jel_vp = [z1_2 + h_jel_vp[0]] + h_jel_vp[1:]
    require(
        bad_jel[0] == 2 * z1_2
        and ring_ps_mul([z1_2, v2], bad_jel, deg_jel - 2, z0_2) != [z1_2] + [vp2 * x for x in bad_jel_vp[:-1]],
        "neg control: 1 + G/(t*v) has constant term 2 and violates eq. (1.7)",
    )
    require(
        r_biparam_qint(q1 ** 2, q1, 2, z0_1, z1_1) != (q1 ** 2) * r_qint(q1, 2, z0_1, z1_1),
        "neg control: wrong q^n exponent in Simion-Stanton 8-base identity",
    )
    require(
        ring_det_minor([[s_fub[i + j] for j in range(2)] for i in range(2)], z0_2, z1_2) != y2,
        "neg control: missing (1 + y*q) in fubini_hankel_det",
    )

    return {
        "symbolic_z_qabc_newton_favard_reciprocity_max_n": nmax_fp,
        "symbolic_zq_catweight_eq_fourparam_max_m": m_zq,
        "symbolic_zq_qmeixner_newton_max_n": nmax_qm_sym,
        "int_newton_sum_max_n": deg // 2,
        "symbolic_zqy_fubini_favard_hankel_max_m": 5,
        "zeng_qcharlier_and_simion_stanton_q1_qlaguerre_8base_max_n": deg,
        "homogenized_scaling_max_deg": deg,
        "jelinek_diagonal_G_over_tv_verified": True,
        "negative_controls_rejected": 5,
    }


def run_verification(deg: int = DEFAULT_DEGREE, selfcheck: bool = False) -> dict:
    if deg < MIN_DEGREE:
        raise ValueError(f"deg must be >= {MIN_DEGREE} so all stored OEIS and table fixtures fit (got {deg})")
    t0 = time.perf_counter()
    harness = (
        run_harness_selfcheck()
        if selfcheck
        else {"harness_selfcheck_passed": False, "python_optimize_level": int(sys.flags.optimize)}
    )
    sym = verify_symbolic_zq(max_m=deg)
    per_q = [verify_for_q(q, deg=deg) for q in Q_TEST_VALUES]
    tables = verify_table_fixtures({row["q"]: row for row in per_q})
    comp = verify_companions()
    wave2 = verify_wave2_strengthenings(deg=deg)
    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "status": "PASS",
        "mode": "selfcheck" if selfcheck else "verify",
        "degree_verified": deg,
        "min_supported_degree": MIN_DEGREE,
        "bounds": {
            "G_m_tail_max_m": deg,
            "D_m_tail_max_m": deg - 2,
            "nested_sfrac_bridge_max_m": 14,
            "hankel_det_max_m": deg // 2 + 1,
            "shifted_hankel_det_max_m": deg // 2,
            "a169726_prefix_max_k": 7,
            "b_inv_2_a005327_prefix_max_n": 6,
        },
        "q_values_verified": list(Q_TEST_VALUES),
        "elapsed_seconds": elapsed,
        "harness": harness,
        "symbolic_zq": sym,
        "table_fixtures": tables,
        "per_q": per_q,
        "companions": comp,
        "wave2_strengthenings": wave2,
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description=f"Standalone verifier for OeisA289315 (requires --deg >= {MIN_DEGREE})."
    )
    parser.add_argument("--deg", type=int, default=DEFAULT_DEGREE, help=f"Truncation degree (>= {MIN_DEGREE}).")
    parser.add_argument(
        "--selfcheck",
        action="store_true",
        help="Run harness primitive/failure-mode self-checks in addition to the bounded verification suite.",
    )
    parser.add_argument("--json", action="store_true", help="Print full JSON verification report.")
    args = parser.parse_args()
    if args.deg < MIN_DEGREE:
        parser.error(f"--deg must be at least {MIN_DEGREE} (got {args.deg})")
    report = run_verification(deg=args.deg, selfcheck=args.selfcheck)
    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"PASS ({report['mode']}): verified bounded Z[q] identities, Tables 2 and 4 fixtures, small matrix counts, "
            f"and q in {list(Q_TEST_VALUES)} through degree N={args.deg} in {report['elapsed_seconds']}s."
        )


if __name__ == "__main__":
    main()
