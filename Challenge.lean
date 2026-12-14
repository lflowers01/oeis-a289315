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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Int

/-!
# Challenge: Peter Bala's Continued-Fraction Conjectures for Generalized `q`-Fishburn Generating Functions (OEIS A289315, A289314, A005321)

*Primary sources of conjecture statements (retrieved `2026-12-13`):*
* Peter Bala, [OEIS A289315](https://oeis.org/A289315) (Jul 3, 2017; `revision = 28`,
  `2026-05-30`, `"Two conjectural continued fractions for the o.g.f."`; pinned
  <https://github.com/oeis/oeisdata/blob/f2bf7df1b8db4aa91a1db6d8888f4c24ae095528/seq/A289/A289315.seq>,
  blob `a9edca13d2214ec6d749e221568965efd6c45af6`), `q = 4`.
* Peter Bala, [OEIS A289314](https://oeis.org/A289314) (Jul 3, 2017; `revision = 30`,
  `2026-05-30`, `"Two conjectural continued fractions for the o.g.f."`; pinned
  <https://github.com/oeis/oeisdata/blob/f2bf7df1b8db4aa91a1db6d8888f4c24ae095528/seq/A289/A289314.seq>,
  blob `1f79589aa82df311b0e2db6799c61191c14bf09b`), `q = 3`.
* Peter Bala, [OEIS A005321](https://oeis.org/A005321) (Jul 6, 2017; `revision = 95`,
  `2026-10-23`, `"Two conjectural continued fractions for the o.g.f."`; pinned
  <https://github.com/oeis/oeisdata/blob/22f61a38082e35fa4d80f1b8c92d0874238bd522/seq/A005/A005321.seq>,
  blob `6a356df88434346f7e85bcdac9da3b984d48ac6d`), `q = 2`.

*Prior-art attribution for defining generating series and classical continued-fraction theory:*
* Defining rational-product generating series `F_q(X)` for `n × n` Fishburn matrices over
  `{0, ..., q - 1}`: T. L. Greenough (1976) and V. Jovović ([OEIS A005321](https://oeis.org/A005321),
  Mar 10, 2008) for `q = 2`; V. Jelínek, *Counting general and self-dual interval orders*,
  J. Combin. Theory Ser. A 119(3) (2012), 599–614
  (<https://doi.org/10.1016/j.jcta.2011.11.010>; <https://arxiv.org/abs/1106.2261v1>), Theorem 2.1
  & Corollary 2.4; and H.-K. Hwang, E. Y. Jin, and M. J. Schlosser,
  <https://doi.org/10.1002/rsa.21100> (<https://arxiv.org/abs/2012.13570v1>, §2.3).
* Classical Stieltjes–Rogers catalytic arrays, S- and J-fraction contraction, and Hankel determinants:
  T. J. Stieltjes (1889), L. J. Rogers (1907), H. S. Wall (1948), and P. Flajolet (1980).
-/

@[expose] public section

namespace OeisA289315

open scoped Polynomial PowerSeries.WithPiTopology

/-- The `n`-th product summand `X^n * ∏_{i=1}^n (q^i - 1) * (1 + (q^i - 1) X)⁻¹` of `F_q(X)`
in `PowerSeries R` over any commutative ring `R`. -/
noncomputable def fishburnTerm {R : Type*} [CommRing R] (q : R) (n : ℕ) : PowerSeries R :=
  PowerSeries.X ^ n *
    ∏ i ∈ Finset.range n,
      (PowerSeries.C (q ^ (i + 1) - 1) *
        PowerSeries.invOfUnit (1 + PowerSeries.C (q ^ (i + 1) - 1) * PowerSeries.X) 1)

/-- Generalized `q`-Fishburn ordinary generating function
`F_q(X) = ∑_{n ≥ 0} X^n ∏_{i=1}^n (q^i - 1) / (1 + (q^i - 1) X)` in `PowerSeries R`, defined
algebraically via its locally finite degree-`d` partial sums (`n ≤ d`). -/
noncomputable def fishburnGF {R : Type*} [CommRing R] (q : R) : PowerSeries R :=
  PowerSeries.mk fun d => ∑ n ∈ Finset.range (d + 1), PowerSeries.coeff d (fishburnTerm q n)

/-- Integer sequence specialization `a_q(n) = [X^n] F_q(X)` (`q = 2`: `A005321`, `q = 3`: `A289314`,
`q = 4`: `A289315`). -/
noncomputable def fishburnSeq (q : ℤ) (n : ℕ) : ℤ :=
  PowerSeries.coeff n (fishburnGF q)

noncomputable abbrev a005321 (n : ℕ) : ℤ := fishburnSeq 2 n
noncomputable abbrev a289314 (n : ℕ) : ℤ := fishburnSeq 3 n
noncomputable abbrev a289315 (n : ℕ) : ℤ := fishburnSeq 4 n

/-- `1`-indexed partial-numerator coefficient `c_m(q)` of Bala's first continued fraction `CF1`:
`c_{2k-1} = q^(k-1) * (q^k - 1)` and `c_{2k} = (q^k - 1)^2` (`k ≥ 1`). -/
def cf1Coeff {R : Type*} [CommRing R] (q : R) (m : ℕ) : R :=
  if m = 0 then 0
  else if m % 2 = 1 then q ^ (m / 2) * (q ^ (m / 2 + 1) - 1)
  else (q ^ (m / 2) - 1) ^ 2

/-- `0`-indexed partial-numerator coefficient `d_m(q)` of Bala's second continued fraction `CF2`:
`d_0 = q - 1`, `d_{2k-1} = q^k * (q^k - 1)`, and `d_{2k} = (q^(k+1) - 1) * (q^k - 1)` (`k ≥ 1`). -/
def cf2Coeff {R : Type*} [CommRing R] (q : R) (m : ℕ) : R :=
  if m = 0 then q - 1
  else if m % 2 = 1 then q ^ (m / 2 + 1) * (q ^ (m / 2 + 1) - 1)
  else (q ^ (m / 2 + 1) - 1) * (q ^ (m / 2) - 1)

/-- Literal nested evaluation of a finite subtractive Stieltjes tail
`1 / (1 - c_k X / (1 - c_{k+1} X / (... / (1 - c_{k+n-1} X))))` in `PowerSeries R`. -/
noncomputable def sFracTailEval {R : Type*} [CommRing R] (c : ℕ → R) : ℕ → ℕ → PowerSeries R
  | _, 0 => 1
  | k, n + 1 =>
    PowerSeries.invOfUnit
      (1 - PowerSeries.C (c k) * PowerSeries.X * sFracTailEval c (k + 1) n) 1

/-- `n`-th literal nested truncation of Bala's `CF1` in `PowerSeries R`:
`1 / (1 - c_1 X / (1 - c_2 X / (... / (1 - c_n X))))`. -/
noncomputable def cf1TruncEval {R : Type*} [CommRing R] (q : R) (n : ℕ) : PowerSeries R :=
  sFracTailEval (cf1Coeff q) 1 n

/-- `n`-th literal nested truncation of Bala's `CF2` in `PowerSeries R`:
`0 ↦ 1`, `n + 1 ↦ 1 + d_0 X / (1 - d_1 X / (... / (1 - d_n X)))`. -/
noncomputable def cf2TruncEval {R : Type*} [CommRing R] (q : R) : ℕ → PowerSeries R
  | 0 => 1
  | n + 1 => 1 + PowerSeries.C (cf2Coeff q 0) * PowerSeries.X * sFracTailEval (cf2Coeff q) 1 n

/-- Polynomial continuants `(P_m, Q_m)` of `CF1` (`m = 0` is `0/1`, `m = 1` is `1/1`). -/
noncomputable def cf1ConvP {R : Type*} [CommRing R] (q : R) : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | m + 2 => cf1ConvP q (m + 1) - Polynomial.C (cf1Coeff q (m + 1)) * Polynomial.X * cf1ConvP q m

noncomputable def cf1ConvQ {R : Type*} [CommRing R] (q : R) : ℕ → R[X]
  | 0 => 1
  | 1 => 1
  | m + 2 => cf1ConvQ q (m + 1) - Polynomial.C (cf1Coeff q (m + 1)) * Polynomial.X * cf1ConvQ q m

/-- Polynomial continuants `(P_m, Q_m)` of `CF2` (`m = 0` is `0/1`, `m = 1` is `1/1`,
`m = 2` is `(1 + d_0 X)/1`). -/
noncomputable def cf2ConvP {R : Type*} [CommRing R] (q : R) : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | 2 => 1 + Polynomial.C (cf2Coeff q 0) * Polynomial.X
  | m + 3 =>
    cf2ConvP q (m + 2) - Polynomial.C (cf2Coeff q (m + 1)) * Polynomial.X * cf2ConvP q (m + 1)

noncomputable def cf2ConvQ {R : Type*} [CommRing R] (q : R) : ℕ → R[X]
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | m + 3 =>
    cf2ConvQ q (m + 2) - Polynomial.C (cf2Coeff q (m + 1)) * Polynomial.X * cf2ConvQ q (m + 1)

/-- `m × m` Hankel matrix `([X^(i + j)] F_q(X))_{0 ≤ i, j < m}` over `R`. -/
noncomputable def fishburnHankel {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => PowerSeries.coeff (i.1 + j.1) (fishburnGF q)

/-- 1. Topological `HasSum` bridge in `PowerSeries.WithPiTopology`. -/
theorem fishburnGF_hasSum {R : Type*} [CommRing R] [TopologicalSpace R] (q : R) :
    HasSum (fishburnTerm q) (fishburnGF q) := by
  sorry

/-- 2. Literal nested-fraction and continuant equivalence with unit denominators. -/
theorem bala_continuant_eval_bridge {R : Type*} [CommRing R] (q : R) :
    (∀ m : ℕ, (cf1ConvQ q m).coeff 0 = 1 ∧ (cf2ConvQ q m).coeff 0 = 1) ∧
      (∀ n : ℕ,
        cf1TruncEval q n =
          (cf1ConvP q (n + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (cf1ConvQ q (n + 1) : PowerSeries R) 1 ∧
        cf2TruncEval q n =
          (cf2ConvP q (n + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (cf2ConvQ q (n + 1) : PowerSeries R) 1) := by
  sorry

/-- 3. Odd contraction equivalence between `CF1` and `CF2`. -/
theorem bala_cf1_cf2_contraction_eq {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf1ConvP q (2 * k + 1) = cf2ConvP q (2 * k + 1) ∧
      cf1ConvQ q (2 * k + 1) = cf2ConvQ q (2 * k + 1) ∧
      cf1TruncEval q (2 * k) = cf2TruncEval q (2 * k) := by
  sorry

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
            ∏ j ∈ Finset.range m, cf1Coeff q (j + 1) := by
  sorry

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
            ∏ j ∈ Finset.range m, cf2Coeff q j := by
  sorry

/-- 6. Topological convergence of both `CF1` and `CF2` to `F_q(X)` in `PowerSeries.WithPiTopology`. -/
theorem bala_cf1_cf2_tendsto {R : Type*} [CommRing R] [TopologicalSpace R] (q : R) :
    Filter.Tendsto (cf1TruncEval q) Filter.atTop (nhds (fishburnGF q)) ∧
      Filter.Tendsto (cf2TruncEval q) Filter.atTop (nhds (fishburnGF q)) := by
  sorry

/-- 7. Closed Hankel determinant evaluation for `F_q(X)` over any `CommRing R`. -/
theorem fishburn_hankel_det {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (fishburnHankel q m).det =
        (∏ k ∈ Finset.range m,
          ∏ r ∈ Finset.range k, (cf1Coeff q (2 * r + 1) * cf1Coeff q (2 * (r + 1)))) ∧
      (fishburnHankel q m).det =
        q ^ (m * (m - 1) * (m - 2) / 6) *
          ∏ r ∈ Finset.range (m - 1), (q ^ (r + 1) - 1) ^ (3 * (m - 1 - r)) := by
  sorry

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
    Filter.Tendsto (cf2TruncEval (2 : ℤ)) Filter.atTop (nhds (fishburnGF (2 : ℤ))) := by
  sorry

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
    (1 - 2 * PowerSeries.X) * fishburnGF (-1 : ℤ) = 1 - 4 * PowerSeries.X := by
  sorry

end OeisA289315
