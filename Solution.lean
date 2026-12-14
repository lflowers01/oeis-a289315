/-
Copyright 2026 Lucas Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import OeisA289315.Defs
import OeisA289315.Catalytic
import OeisA289315.Convergents
import OeisA289315.Hankel

/-!
# Solution: Peter Bala's Continued-Fraction Conjectures for Generalized `q`-Fishburn Generating Functions (OEIS A289315, A289314, A005321)

Assembles and exports the verbatim definitions (`OeisA289315/Defs.lean`) together with complete,
division-free proofs of all nine target theorems in `Challenge.lean` / `comparator.json`.

*Primary sources of conjecture statements (retrieved `2026-12-13`):*
* Peter Bala posted the `q = 4, 3, 2` continued-fraction conjectures on
  [OEIS A289315](https://oeis.org/A289315) (Jul 3, 2017; `q = 4`; pinned
  <https://github.com/oeis/oeisdata/blob/f2bf7df1b8db4aa91a1db6d8888f4c24ae095528/seq/A289/A289315.seq>,
  blob `a9edca13d2214ec6d749e221568965efd6c45af6`),
  [OEIS A289314](https://oeis.org/A289314) (Jul 3, 2017; `q = 3`; pinned
  <https://github.com/oeis/oeisdata/blob/f2bf7df1b8db4aa91a1db6d8888f4c24ae095528/seq/A289/A289314.seq>,
  blob `1f79589aa82df311b0e2db6799c61191c14bf09b`), and
  [OEIS A005321](https://oeis.org/A005321) (Jul 6, 2017; `q = 2`, sequence entered by N. J. A. Sloane;
  pinned <https://github.com/oeis/oeisdata/blob/22f61a38082e35fa4d80f1b8c92d0874238bd522/seq/A005/A005321.seq>,
  blob `6a356df88434346f7e85bcdac9da3b984d48ac6d`);
  this file formulates and proves both continued fractions over an arbitrary `CommRing R`.

*Prior-art attribution:*
* Combinatorial Fishburn-matrix enumeration and rational-product generating series `F_q(X)`:
  T. L. Greenough (1976) for `q = 2` interval-order enumeration; V. Jovović (`OEIS A005321`,
  Mar 10, 2008) for the explicit `q = 2` rational-product o.g.f.; V. Jelínek (*J. Combin. Theory
  Ser. A* 119(3), 2012, Thm. 2.1 at `v = w = x = y = q - 1` plus the empty matrix, and Cor. 2.4 for
  `q = 2`; <https://doi.org/10.1016/j.jcta.2011.11.010>, <https://arxiv.org/abs/1106.2261v1>);
  V. Kruchinin (`OEIS A005321`, Oct 10, 2019, `q = 2` `q`-Stirling sum via `OEIS A139382`, pinned
  <https://github.com/oeis/oeisdata/blob/6f541bb38707f9468d7da5b1570fb6304d1bb088/seq/A139/A139382.seq>);
  and H.-K. Hwang, E. Y. Jin, and M. J. Schlosser (*Random Structures Algorithms* 62(2), 2023,
  §5.1 Table 1 & §§5.2–5.3; <https://doi.org/10.1002/rsa.21100>, <https://arxiv.org/abs/2012.13570v1>).
* Classical Stieltjes–Rogers catalytic arrays, S- and J-fraction contraction, Hankel determinants,
  `q`-Stirling continued fractions, and `q`-Meixner specialization (`Q = q⁻¹, b = 1, c = -1, Y = 1 - v`):
  T. J. Stieltjes (1889/1894), L. J. Rogers (1907, <https://doi.org/10.1112/plms/s2-4.1.72>),
  H. S. Wall (1948, Ch. I §4 & Ch. XI), P. Bala (2015, <https://oeis.org/A002439/a002439.pdf>, §1),
  P. Flajolet (1980), J. Zeng (1990/1995, <https://www.mat.univie.ac.at/~slc/opapers/s24zeng.html>,
  <https://doi.org/10.1016/0377-0427(93)e0211-4>), and R. Koekoek and R. F. Swarttouw (1998, §3.13,
  eqs. 3.13.1 & 3.13.4).
-/

@[expose] public section

namespace OeisA289315

open scoped Polynomial PowerSeries.WithPiTopology

/-- 1. Topological `HasSum` bridge in `PowerSeries.WithPiTopology`. -/
theorem fishburnGF_hasSum {R : Type*} [CommRing R] [TopologicalSpace R] (q : R) :
    HasSum (fishburnTerm q) (fishburnGF q) :=
  fishburnGF_hasSum_proof q

/-- 2. Literal nested-fraction and continuant equivalence with unit denominators. -/
theorem bala_continuant_eval_bridge {R : Type*} [CommRing R] (q : R) :
    (∀ m : ℕ, (cf1ConvQ q m).coeff 0 = 1 ∧ (cf2ConvQ q m).coeff 0 = 1) ∧
      (∀ n : ℕ,
        cf1TruncEval q n =
          (cf1ConvP q (n + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (cf1ConvQ q (n + 1) : PowerSeries R) 1 ∧
        cf2TruncEval q n =
          (cf2ConvP q (n + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (cf2ConvQ q (n + 1) : PowerSeries R) 1) :=
  bala_continuant_eval_bridge_proof q

/-- 3. Odd contraction equivalence between `CF1` and `CF2`. -/
theorem bala_cf1_cf2_contraction_eq {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf1ConvP q (2 * k + 1) = cf2ConvP q (2 * k + 1) ∧
      cf1ConvQ q (2 * k + 1) = cf2ConvQ q (2 * k + 1) ∧
      cf1TruncEval q (2 * k) = cf2TruncEval q (2 * k) :=
  bala_cf1_cf2_contraction_eq_proof q k

/-- 4. Resolution of Bala's first conjecture (`CF1`): parametric `CommRing` unit-tail unfolding
and exact `X^m`-adic convergent remainder rate `+(∏_{j=1}^m c_j) X^m + O(X^(m+1))`. -/
theorem bala_cf1_parametric {R : Type*} [CommRing R] (q : R) :
    (∃ G : ℕ → PowerSeries R,
      G 1 = fishburnGF q ∧
        ∀ m : ℕ, 1 ≤ m →
          PowerSeries.constantCoeff (G m) = 1 ∧
            G m = PowerSeries.invOfUnit
              (1 - PowerSeries.C (cf1Coeff q m) * PowerSeries.X * G (m + 1)) 1) ∧
      ∀ m : ℕ,
        (m : ℕ∞) ≤ PowerSeries.order (fishburnGF q * (cf1ConvQ q m : PowerSeries R) -
            (cf1ConvP q m : PowerSeries R)) ∧
          (∀ d < m,
            PowerSeries.coeff d (fishburnGF q * (cf1ConvQ q m : PowerSeries R) -
              (cf1ConvP q m : PowerSeries R)) = 0) ∧
          PowerSeries.coeff m (fishburnGF q * (cf1ConvQ q m : PowerSeries R) -
              (cf1ConvP q m : PowerSeries R)) =
            ∏ j ∈ Finset.range m, cf1Coeff q (j + 1) :=
  bala_cf1_parametric_proof q

/-- 5. Resolution of Bala's second conjecture (`CF2`): parametric `CommRing` unit-tail unfolding
and exact `X^m`-adic convergent remainder rate `+(∏_{j=0}^{m-1} d_j) X^m + O(X^(m+1))`. -/
theorem bala_cf2_parametric {R : Type*} [CommRing R] (q : R) :
    (∃ D : ℕ → PowerSeries R,
      fishburnGF q = 1 + PowerSeries.C (cf2Coeff q 0) * PowerSeries.X * D 1 ∧
        ∀ m : ℕ, 1 ≤ m →
          PowerSeries.constantCoeff (D m) = 1 ∧
            D m = PowerSeries.invOfUnit
              (1 - PowerSeries.C (cf2Coeff q m) * PowerSeries.X * D (m + 1)) 1) ∧
      ∀ m : ℕ,
        (m : ℕ∞) ≤ PowerSeries.order (fishburnGF q * (cf2ConvQ q m : PowerSeries R) -
            (cf2ConvP q m : PowerSeries R)) ∧
          (∀ d < m,
            PowerSeries.coeff d (fishburnGF q * (cf2ConvQ q m : PowerSeries R) -
              (cf2ConvP q m : PowerSeries R)) = 0) ∧
          PowerSeries.coeff m (fishburnGF q * (cf2ConvQ q m : PowerSeries R) -
              (cf2ConvP q m : PowerSeries R)) =
            ∏ j ∈ Finset.range m, cf2Coeff q j :=
  bala_cf2_parametric_proof q

/-- 6. Topological convergence of both `CF1` and `CF2` to `F_q(X)` in `PowerSeries.WithPiTopology`. -/
theorem bala_cf1_cf2_tendsto {R : Type*} [CommRing R] [TopologicalSpace R] (q : R) :
    Filter.Tendsto (cf1TruncEval q) Filter.atTop (nhds (fishburnGF q)) ∧
      Filter.Tendsto (cf2TruncEval q) Filter.atTop (nhds (fishburnGF q)) :=
  bala_cf1_cf2_tendsto_proof q

/-- 7. Closed Hankel determinant evaluation for `F_q(X)` over any `CommRing R`. -/
theorem fishburn_hankel_det {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (fishburnHankel q m).det =
        (∏ k ∈ Finset.range m,
          ∏ r ∈ Finset.range k, (cf1Coeff q (2 * r + 1) * cf1Coeff q (2 * (r + 1)))) ∧
      (fishburnHankel q m).det =
        q ^ (m * (m - 1) * (m - 2) / 6) *
          ∏ r ∈ Finset.range (m - 1), (q ^ (r + 1) - 1) ^ (3 * (m - 1 - r)) :=
  fishburn_hankel_det_proof q m

/-- 8. Named OEIS specializations (`A005321` at `q = 2`, `A289314` at `q = 3`, `A289315` at `q = 4`,
and all integers `q ≥ 2`). -/
theorem bala_oeis_a005321_a289314_a289315 :
    (∀ q : ℤ, 2 ≤ q →
      Filter.Tendsto (cf1TruncEval q) Filter.atTop (nhds (fishburnGF q)) ∧
        Filter.Tendsto (cf2TruncEval q) Filter.atTop (nhds (fishburnGF q)) ∧
        ∀ n d : ℕ, d ≤ n →
          PowerSeries.coeff d (cf1TruncEval q n) = fishburnSeq q d ∧
          PowerSeries.coeff d (cf2TruncEval q n) = fishburnSeq q d) ∧
    Filter.Tendsto (cf1TruncEval (4 : ℤ)) Filter.atTop (nhds (fishburnGF (4 : ℤ))) ∧
    Filter.Tendsto (cf2TruncEval (4 : ℤ)) Filter.atTop (nhds (fishburnGF (4 : ℤ))) ∧
    Filter.Tendsto (cf1TruncEval (3 : ℤ)) Filter.atTop (nhds (fishburnGF (3 : ℤ))) ∧
    Filter.Tendsto (cf2TruncEval (3 : ℤ)) Filter.atTop (nhds (fishburnGF (3 : ℤ))) ∧
    Filter.Tendsto (cf1TruncEval (2 : ℤ)) Filter.atTop (nhds (fishburnGF (2 : ℤ))) ∧
    Filter.Tendsto (cf2TruncEval (2 : ℤ)) Filter.atTop (nhds (fishburnGF (2 : ℤ))) :=
  bala_oeis_a005321_a289314_a289315_proof

/-- 9. Concrete OEIS prefix and degenerate rational boundary locks (`q = 2, 3, 4, 1, 0, -1`). -/
theorem fishburn_initial_values_and_boundary_locks :
    (a005321 0 = 1 ∧ a005321 1 = 1 ∧ a005321 2 = 2 ∧ a005321 3 = 10 ∧
      a005321 4 = 122 ∧ a005321 5 = 3346) ∧
    (a289314 0 = 1 ∧ a289314 1 = 2 ∧ a289314 2 = 12 ∧ a289314 3 = 264 ∧
      a289314 4 = 19632 ∧ a289314 5 = 4606752) ∧
    (a289315 0 = 1 ∧ a289315 1 = 3 ∧ a289315 2 = 36 ∧ a289315 3 = 2052 ∧
      a289315 4 = 505764 ∧ a289315 5 = 511718148) ∧
    fishburnGF (1 : ℤ) = 1 ∧
    fishburnGF (0 : ℤ) = 1 - PowerSeries.X ∧
    (1 - 2 * PowerSeries.X) * fishburnGF (-1 : ℤ) = 1 - 4 * PowerSeries.X :=
  fishburn_initial_values_and_boundary_locks_proof

end OeisA289315
