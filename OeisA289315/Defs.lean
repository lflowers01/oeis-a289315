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
# Shared Definitions and Rational-Basis Helpers for `OeisA289315`

Contains the verbatim target definitions from `Challenge.lean` together with the division-free
Gaussian `q`-binomial, rational-basis product `basisTerm`, catalytic weight `catWeight`, and
catalytic column series `catColSeries` / `catUnitSeries` over any `CommRing R`.

*Prior-art attribution:*
* Combinatorial Fishburn-matrix enumeration and rational-product o.g.f. `F_q(X)`:
  T. L. Greenough (1976) for `q = 2` interval-order enumeration; V. Jovović (`OEIS A005321`,
  Mar 10, 2008) for the explicit `q = 2` rational-product o.g.f.; V. Jelínek (*J. Combin. Theory
  Ser. A* 119(3), 2012, Thm. 2.1 at `v = w = x = y = q - 1` plus the empty matrix, and Cor. 2.4 for
  `q = 2`; <https://doi.org/10.1016/j.jcta.2011.11.010>, <https://arxiv.org/abs/1106.2261v2>);
  and H.-K. Hwang, E. Y. Jin, and M. J. Schlosser (*Random Structures Algorithms* 62(2), 2023,
  §5.1 Table 1 & §5.2; <https://doi.org/10.1002/rsa.21100>, <https://arxiv.org/abs/2012.13570v1>).
* Conjectured Stieltjes continued fractions `CF1` and `CF2` at `q = 4, 3, 2`: Peter Bala (Jul 2017,
  OEIS A289315, A289314, A005321); the arbitrary `CommRing R` extension is proved here.
* Classical Stieltjes–Rogers catalytic arrays, S- and J-fraction contraction, Hankel determinants,
  and formal `q`-Meixner specialization (`Q = q⁻¹, b = 1, c = -1, Y = 1 - v`):
  T. J. Stieltjes (1889/1894), L. J. Rogers (1907, <https://doi.org/10.1112/plms/s2-4.1.72>),
  H. S. Wall (1948), P. Flajolet (1980), and R. Koekoek and R. F. Swarttouw (1998, §3.13,
  eqs. 3.13.1 & 3.13.4).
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

-- ============================================================================
-- Internal Division-Free `q`-Binomial & Rational-Basis Definitions
-- ============================================================================

/-- Gaussian `q`-binomial coefficient `[n choose k]_q` in `R`, defined division-free via Pascal's
recurrence `[n+1 choose k+1]_q = q^(k+1) * [n choose k+1]_q + [n choose k]_q`. -/
def qBinom {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => q ^ (k + 1) * qBinom q n (k + 1) + qBinom q n k

/-- Rising `q`-factor product `φ_n(q) = ∏_{i=1}^n (q^i - 1)` in `R`. -/
def qFalling {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, (q ^ (i + 1) - 1)

/-- Rational-product basis power series `B_n(X) = X^n * ∏_{i=1}^n (1 + (q^i - 1) X)⁻¹`. -/
noncomputable def basisTerm {R : Type*} [CommRing R] (q : R) (n : ℕ) : PowerSeries R :=
  PowerSeries.X ^ n *
    ∏ i ∈ Finset.range n,
      PowerSeries.invOfUnit (1 + PowerSeries.C (q ^ (i + 1) - 1) * PowerSeries.X) 1

/-- Polynomial catalytic weight `w_{m, k}(q) = [m choose k]_q^2 * φ_{m - k}(q)` for `k ≤ m`. -/
def catWeight {R : Type*} [CommRing R] (q : R) (m k : ℕ) : R :=
  if k ≤ m then qBinom q m k ^ 2 * qFalling q (m - k) else 0

/-- Even J-fraction linear coefficient `b_k(q) = (q^k - 1)^2 + q^k * (q^(k+1) - 1)` (`k ≥ 0`). -/
def jDen {R : Type*} [CommRing R] (q : R) (k : ℕ) : R :=
  (q ^ k - 1) ^ 2 + q ^ k * (q ^ (k + 1) - 1)

/-- Even J-fraction quadratic coefficient `λ_{k+1}(q) = c_{2k+1} * c_{2k+2} = q^k * (q^(k+1) - 1)^3`
(`0`-indexed by `k ≥ 0`, so `jLambda q k = c_{2k+1} * c_{2k+2}`). -/
def jLambda {R : Type*} [CommRing R] (q : R) (k : ℕ) : R :=
  cf1Coeff q (2 * k + 1) * cf1Coeff q (2 * (k + 1))

/-- Catalytic column generating series `C_k(X) = ∑_{n ≥ 0} w_{n, k}(q) B_n(X)` in `PowerSeries R`,
defined via locally finite degree-`d` partial sums (`n ≤ d`). -/
noncomputable def catColSeries {R : Type*} [CommRing R] (q : R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun d =>
    ∑ n ∈ Finset.range (d + 1), catWeight q n k * PowerSeries.coeff d (basisTerm q n)

/-- Shifted unit catalytic series `̃C_k(X)` with `[X^d] ̃C_k(X) = [X^(d + k)] C_k(X)`,
satisfying `C_k(X) = X^k * ̃C_k(X)` and `̃C_k(0) = 1`. -/
noncomputable def catUnitSeries {R : Type*} [CommRing R] (q : R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun d => PowerSeries.coeff (d + k) (catColSeries q k)

end OeisA289315
