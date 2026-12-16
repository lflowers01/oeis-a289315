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

public import OeisA289315.Hankel
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Four-Parameter Stieltjes Continued Fractions, `(q, y)`-Fubini Series & Jelinek Lemma 2.8

Establishes over any commutative ring `R` (`0` divisions by `q - 1` or `q`):
* Division-free `q`-integers `[n]_q = 1 + q + ... + q^(n-1)` and `[k+1]_q`-binomial absorption.
* The four-parameter Newton rational-basis generating series
  `fourParamGF q a b c = ∑_{n ≥ 0} (∏_{i=1}^n (a + b [i]_q)) X^n ∏_{i=1}^n (1 - c [i]_q X)⁻¹`,
  its three-term catalytic weight identity, unit-tail Stieltjes continued-fraction unfolding
  with `α_{2k-1} = q^(k-1) (a + b [k]_q)` and `α_{2k} = [k]_q (c + b q^k)`, exact `X^m`-adic
  convergent remainders, `WithPiTopology` convergence, and closed Hankel determinants.
* Complete resolution of the two-parameter `(q, y)`-Fubini Stieltjes continued fraction
  `fubiniGF q y = fourParamGF q 0 y 1`, Jelinek's (`arXiv:1106.2261v1`, Lemma 2.8) functional
  equation on the diagonal interval-order series, and specializations back to Bala's `CF1`/`CF2`.
-/

@[expose] public section

namespace OeisA289315

open scoped Polynomial PowerSeries.WithPiTopology

-- ============================================================================
-- Division-Free `q`-Integers, `q`-Factorials & `[k+1]_q`-Binomial Absorption
-- ============================================================================

/-- Division-free `q`-integer `[n]_q = ∑_{i=0}^{n-1} q^i` in any `CommRing R`. -/
def qInt {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, q ^ i

/-- Division-free `q`-factorial `[n]_q! = ∏_{i=1}^n [i]_q` in any `CommRing R`. -/
def qFactorial {R : Type*} [CommRing R] (q : R) (n : ℕ) : R :=
  ∏ i ∈ Finset.range n, qInt q (i + 1)

/-- Unweighted `q`-Stirling numbers of the second kind `S_q(n, k)` defined by
`S_q(0, 0) = 1`, `S_q(n+1, 0) = 0`, `S_q(0, k+1) = 0`, and
`S_q(n+1, k+1) = [k+1]_q * S_q(n, k+1) + S_q(n, k)`. -/
def qStirling {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => qInt q (k + 1) * qStirling q n (k + 1) + qStirling q n k

@[simp]
theorem qInt_zero {R : Type*} [CommRing R] (q : R) : qInt q 0 = 0 := by
  simp [qInt]

@[simp]
theorem qInt_one {R : Type*} [CommRing R] (q : R) : qInt q 1 = 1 := by
  simp [qInt]

theorem qInt_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qInt q (n + 1) = qInt q n + q ^ n :=
  Finset.sum_range_succ _ _

theorem qInt_succ' {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qInt q (n + 1) = 1 + q * qInt q n := by
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    calc
      qInt q (n + 1 + 1) = qInt q (n + 1) + q ^ (n + 1) := qInt_succ q (n + 1)
      _ = (1 + q * qInt q n) + q ^ (n + 1) := by rw [ih]
      _ = 1 + q * (qInt q n + q ^ n) := by rw [pow_succ]; ring
      _ = 1 + q * qInt q (n + 1) := by rw [← qInt_succ]

theorem q_sub_one_mul_qInt {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (q - 1) * qInt q n = q ^ n - 1 := by
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    rw [qInt_succ, mul_add, ih, pow_succ]
    ring

theorem qInt_add {R : Type*} [CommRing R] (q : R) (k r : ℕ) :
    qInt q (k + r) = qInt q k + q ^ k * qInt q r := by
  induction r with
  | zero => simp [qInt]
  | succ r ih =>
    rw [Nat.add_succ, qInt_succ, ih, qInt_succ, pow_add]
    ring

@[simp]
theorem qFactorial_zero {R : Type*} [CommRing R] (q : R) : qFactorial q 0 = 1 := rfl

theorem qFactorial_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qFactorial q (n + 1) = qFactorial q n * qInt q (n + 1) :=
  Finset.prod_range_succ _ _

/-- Division-free `[k+1]_q`-binomial absorption over any `CommRing R`:
`[k+1]_q * [m choose k+1]_q = [m - k]_q * [m choose k]_q` for `k ≤ m`. -/
theorem qBinom_qInt_absorption {R : Type*} [CommRing R] (q : R) (m k : ℕ) (hk : k ≤ m) :
    qInt q (k + 1) * qBinom q m (k + 1) = qInt q (m - k) * qBinom q m k := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qBinom, qInt]
  | succ m ih =>
    cases k with
    | zero =>
      have ih0 := ih 0 (Nat.zero_le m)
      simp only [Nat.zero_add, qInt_one, one_mul, Nat.sub_zero, qBinom_zero_right, mul_one] at ih0 ⊢
      calc
        qBinom q (m + 1) 1 = q * qBinom q m 1 + 1 := by simp [qBinom]
        _ = q * qInt q m + 1 := by rw [ih0]
        _ = qInt q (m + 1) := by rw [qInt_succ']; ring
    | succ j =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl : j = m := by omega
        simp [qBinom_eq_zero_of_lt q (Nat.lt_succ_self (j + 1)), qInt]
      · have hj1 : j + 1 ≤ m := by omega
        have hj0 : j ≤ m := by omega
        have ih_j := ih j hj0
        have ih_j1 := ih (j + 1) hj1
        have hsub1 : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
        have hsub2 : m - j = m - (j + 1) + 1 := by omega
        rw [hsub1]
        calc
          qInt q (j + 2) * qBinom q (m + 1) (j + 2)
            = q ^ (j + 2) * (qInt q (j + 2) * qBinom q m (j + 2)) +
                qInt q (j + 2) * qBinom q m (j + 1) := by
                simp only [qBinom]; ring
          _ = q ^ (j + 2) * (qInt q (m - (j + 1)) * qBinom q m (j + 1)) +
                qInt q (j + 2) * qBinom q m (j + 1) := by
                rw [ih_j1]
          _ = q ^ (j + 1) * qInt q (m - j) * qBinom q m (j + 1) +
                qInt q (j + 1) * qBinom q m (j + 1) := by
                rw [hsub2, show j + 2 = (j + 1) + 1 from rfl, pow_succ q (j + 1),
                  qInt_succ q (j + 1), qInt_succ' q (m - (j + 1))]
                ring
          _ = q ^ (j + 1) * qInt q (m - j) * qBinom q m (j + 1) +
                qInt q (m - j) * qBinom q m j := by
                rw [ih_j]
          _ = qInt q (m - j) * qBinom q (m + 1) (j + 1) := by
                simp only [qBinom]; ring

/-- Division-free row-absorption over any `CommRing R`:
`[n + 1 - k]_q * [n + 1 choose k]_q = [n + 1]_q * [n choose k]_q` for `k ≤ n + 1`. -/
theorem qBinom_qInt_row_absorption {R : Type*} [CommRing R] (q : R) (n k : ℕ) (hk : k ≤ n + 1) :
    qInt q (n + 1 - k) * qBinom q (n + 1) k = qInt q (n + 1) * qBinom q n k := by
  cases k with
  | zero => simp
  | succ j =>
    have hj : j ≤ n := Nat.le_of_succ_le_succ hk
    rw [Nat.succ_sub_succ n j]
    calc
      qInt q (n - j) * qBinom q (n + 1) (j + 1)
        = q ^ (j + 1) * qInt q (n - j) * qBinom q n (j + 1) +
            qInt q (n - j) * qBinom q n j := by
            simp only [qBinom]; ring
      _ = (qInt q (j + 1) + q ^ (j + 1) * qInt q (n - j)) * qBinom q n (j + 1) := by
            rw [← qBinom_qInt_absorption q n j hj]; ring
      _ = qInt q (n + 1) * qBinom q n (j + 1) := by
            rw [← qInt_add q (j + 1) (n - j), show j + 1 + (n - j) = n + 1 by omega]

-- ============================================================================
-- Four-Parameter Newton Basis, Catalytic Weights & Three-Term Step
-- ============================================================================

/-- 1-indexed partial numerators `α_m(q, a, b, c)` of the four-parameter S-fraction:
`α_{2k-1} = q^(k-1) * (a + b * [k]_q)` and `α_{2k} = [k]_q * (c + b * q^k)`. -/
def fourParamCoeff {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) : R :=
  if m = 0 then 0
  else if m % 2 = 1 then q ^ (m / 2) * (a + b * qInt q (m / 2 + 1))
  else qInt q (m / 2) * (c + b * q ^ (m / 2))

/-- 0-indexed contracted Jacobi linear coefficient `b_k(q, a, b, c)`. -/
def fourParamJDen {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) : R :=
  qInt q k * (c + b * q ^ k) + q ^ k * (a + b * qInt q (k + 1))

/-- 0-indexed contracted Jacobi quadratic coefficient `λ_k = α_{2k+1} * α_{2k+2}`. -/
def fourParamJLambda {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) : R :=
  fourParamCoeff q a b c (2 * k + 1) * fourParamCoeff q a b c (2 * (k + 1))

/-- Four-parameter rational Newton basis `B_n(X; q, c) = X^n * ∏_{i=1}^n (1 - c [i]_q X)⁻¹`. -/
noncomputable def fourParamBasis {R : Type*} [CommRing R] (q c : R) (n : ℕ) : PowerSeries R :=
  PowerSeries.X ^ n *
    ∏ i ∈ Finset.range n,
      PowerSeries.invOfUnit (1 - PowerSeries.C (c * qInt q (i + 1)) * PowerSeries.X) 1

/-- Rising numerator product `∏_{i=k+1}^{k+r} (a + b * [i]_q)`. -/
def fourParamRising {R : Type*} [CommRing R] (q a b : R) (k : ℕ) : ℕ → R
  | 0 => 1
  | r + 1 => fourParamRising q a b k r * (a + b * qInt q (k + r + 1))

/-- Rising product from `k + 1` to `m` (`1` when `m ≤ k`). -/
def fourParamNumProd {R : Type*} [CommRing R] (q a b : R) (k m : ℕ) : R :=
  fourParamRising q a b k (m - k)

/-- Single-`qBinom` catalytic weight `w_{m, k}(q, a, b) = [m choose k]_q * ∏_{i=k+1}^m (a + b [i]_q)`. -/
def fourParamWeight {R : Type*} [CommRing R] (q a b : R) (m k : ℕ) : R :=
  if k ≤ m then qBinom q m k * fourParamRising q a b k (m - k) else 0

theorem fourParamRising_succ_left {R : Type*} [CommRing R] (q a b : R) (k r : ℕ) :
    (a + b * qInt q (k + 1)) * fourParamRising q a b (k + 1) r =
      fourParamRising q a b k (r + 1) := by
  induction r with
  | zero =>
    simp [fourParamRising]
  | succ r ih =>
    calc
      (a + b * qInt q (k + 1)) * fourParamRising q a b (k + 1) (r + 1)
        = ((a + b * qInt q (k + 1)) * fourParamRising q a b (k + 1) r) *
            (a + b * qInt q (k + 1 + r + 1)) := by
            rw [fourParamRising, mul_assoc]
      _ = fourParamRising q a b k (r + 1) * (a + b * qInt q (k + (r + 1) + 1)) := by
            rw [ih, show k + 1 + r + 1 = k + (r + 1) + 1 by omega]
      _ = fourParamRising q a b k (r + 2) := rfl

theorem fourParamCoeff_odd {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    fourParamCoeff q a b c (2 * k + 1) = q ^ k * (a + b * qInt q (k + 1)) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [fourParamCoeff, h1, h2]

theorem fourParamCoeff_even {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    fourParamCoeff q a b c (2 * (k + 1)) = qInt q (k + 1) * (c + b * q ^ (k + 1)) := by
  have h0 : 2 * (k + 1) ≠ 0 := by omega
  have h1 : 2 * (k + 1) % 2 = 0 := by omega
  have h2 : 2 * (k + 1) / 2 = k + 1 := by omega
  simp [fourParamCoeff, h0, h1, h2]

theorem fourParamJDen_zero {R : Type*} [CommRing R] (q a b c : R) :
    fourParamJDen q a b c 0 = fourParamCoeff q a b c 1 := by
  simpa [fourParamJDen] using (fourParamCoeff_odd q a b c 0).symm

theorem fourParamJDen_succ {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    fourParamJDen q a b c (k + 1) =
      fourParamCoeff q a b c (2 * (k + 1)) + fourParamCoeff q a b c (2 * (k + 1) + 1) := by
  rw [fourParamJDen, fourParamCoeff_even, fourParamCoeff_odd]

theorem fourParamJLambda_eq {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    fourParamJLambda q a b c k =
      q ^ k * (a + b * qInt q (k + 1)) * qInt q (k + 1) * (c + b * q ^ (k + 1)) := by
  rw [fourParamJLambda, fourParamCoeff_odd, fourParamCoeff_even]
  ring

theorem fourParamWeight_of_gt {R : Type*} [CommRing R] (q a b : R) {m k : ℕ} (h : m < k) :
    fourParamWeight q a b m k = 0 := by
  simp [fourParamWeight, Nat.not_le.mpr h]

@[simp]
theorem fourParamWeight_self {R : Type*} [CommRing R] (q a b : R) (m : ℕ) :
    fourParamWeight q a b m m = 1 := by
  simp [fourParamWeight, fourParamRising]

@[simp]
theorem fourParamWeight_zero_right {R : Type*} [CommRing R] (q a b : R) (m : ℕ) :
    fourParamWeight q a b m 0 = fourParamRising q a b 0 m := by
  simp [fourParamWeight]

/-- Division-free Fishburn specialization of `fourParamRising`:
`∏_{i=k+1}^{k+r} (q^i - 1) = [k + r choose k]_q * ∏_{i=1}^r (q^i - 1)`. -/
theorem fourParamRising_fishburn_eq_qBinom_mul_qFalling {R : Type*} [CommRing R] (q : R)
    (k r : ℕ) :
    fourParamRising q 0 (q - 1) k r = qBinom q (k + r) k * qFalling q r := by
  induction r with
  | zero => simp [fourParamRising]
  | succ r ih =>
    have habs := congrArg ((q - 1) * ·) (qBinom_qInt_row_absorption q (k + r) k (by omega))
    have hsub : k + r + 1 - k = r + 1 := by omega
    have hlhs : (q - 1) * (qInt q (r + 1) * qBinom q (k + r + 1) k) =
        (q ^ (r + 1) - 1) * qBinom q (k + r + 1) k := by
      rw [← mul_assoc, q_sub_one_mul_qInt]
    have hrhs : (q - 1) * (qInt q (k + r + 1) * qBinom q (k + r) k) =
        (q ^ (k + r + 1) - 1) * qBinom q (k + r) k := by
      rw [← mul_assoc, q_sub_one_mul_qInt]
    rw [hsub, hlhs, hrhs] at habs
    rw [fourParamRising, ih, zero_add, q_sub_one_mul_qInt, Nat.add_succ, qFalling_succ]
    calc
      qBinom q (k + r) k * qFalling q r * (q ^ (k + r + 1) - 1)
        = ((q ^ (k + r + 1) - 1) * qBinom q (k + r) k) * qFalling q r := by ring
      _ = ((q ^ (r + 1) - 1) * qBinom q (k + r + 1) k) * qFalling q r := by rw [← habs]
      _ = qBinom q (k + r + 1) k * (qFalling q r * (q ^ (r + 1) - 1)) := by ring

/-- Exact identity between the symmetric Fishburn catalytic weight `catWeight q m k` and
the specialized four-parameter weight `fourParamWeight q 0 (q - 1) m k`. -/
theorem catWeight_eq_fourParamWeight {R : Type*} [CommRing R] (q : R) (m k : ℕ) :
    catWeight q m k = fourParamWeight q 0 (q - 1) m k := by
  unfold catWeight fourParamWeight
  split_ifs with h
  · rw [fourParamRising_fishburn_eq_qBinom_mul_qFalling, show k + (m - k) = m by omega]
    ring
  · rfl

/-- Three-term catalytic weight recurrence for `fourParamWeight` over any `CommRing R`. -/
theorem fourParamWeight_step {R : Type*} [CommRing R] (q a b c : R) (m k : ℕ) :
    fourParamWeight q a b (m + 1) k + c * qInt q m * fourParamWeight q a b m k =
      (if k = 0 then 0 else fourParamWeight q a b m (k - 1)) +
        fourParamJDen q a b c k * fourParamWeight q a b m k +
        fourParamJLambda q a b c k * fourParamWeight q a b m (k + 1) := by
  by_cases hgt : m + 1 < k
  · have hk0 : k ≠ 0 := by omega
    rw [ite_eq_right hk0, fourParamWeight_of_gt q a b hgt, fourParamWeight_of_gt q a b (by omega),
      fourParamWeight_of_gt q a b (by omega), fourParamWeight_of_gt q a b (by omega)]
    ring
  · replace hgt : k ≤ m + 1 := Nat.not_lt.mp hgt
    rcases eq_or_lt_of_le hgt with rfl | hlt
    · simp [fourParamWeight_of_gt q a b (Nat.lt_succ_self m),
        fourParamWeight_of_gt q a b (Nat.lt_succ_of_lt (Nat.lt_succ_self m))]
    · have hkm : k ≤ m := by omega
      have hlam : fourParamJLambda q a b c k * fourParamWeight q a b m (k + 1) =
          q ^ k * (c + b * q ^ (k + 1)) * qInt q (m - k) * fourParamWeight q a b m k := by
        rcases eq_or_lt_of_le hkm with heq | hlt'
        · subst heq
          rw [fourParamWeight_of_gt q a b (Nat.lt_succ_self k), Nat.sub_self, qInt_zero]
          ring
        · have hk1 : k + 1 ≤ m := by omega
          have habs := qBinom_qInt_absorption q m k hkm
          set r := m - (k + 1)
          have hr1 : m - k = r + 1 := by omega
          rw [hr1] at habs
          rw [fourParamJLambda_eq, fourParamWeight, ite_eq_left hk1,
            fourParamWeight, ite_eq_left hkm, show m - (k + 1) = r from rfl, hr1]
          calc
            q ^ k * (a + b * qInt q (k + 1)) * qInt q (k + 1) * (c + b * q ^ (k + 1)) *
                (qBinom q m (k + 1) * fourParamRising q a b (k + 1) r) =
              q ^ k * (c + b * q ^ (k + 1)) * (qInt q (k + 1) * qBinom q m (k + 1)) *
                ((a + b * qInt q (k + 1)) * fourParamRising q a b (k + 1) r) := by ring
            _ = q ^ k * (c + b * q ^ (k + 1)) * (qInt q (r + 1) * qBinom q m k) *
                  fourParamRising q a b k (r + 1) := by
                rw [habs, fourParamRising_succ_left]
            _ = q ^ k * (c + b * q ^ (k + 1)) * qInt q (r + 1) *
                  (qBinom q m k * fourParamRising q a b k (r + 1)) := by ring
      cases k with
      | zero =>
        simp only [↓reduceIte, zero_add, Nat.sub_zero, pow_zero, pow_one, one_mul] at hlam ⊢
        rw [hlam, fourParamWeight_zero_right, fourParamWeight_zero_right,
          fourParamRising, Nat.zero_add, fourParamJDen, qInt_zero, qInt_one, pow_zero,
          qInt_succ' q m]
        ring
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hw_succ : fourParamWeight q a b (m + 1) (j + 1) =
            fourParamWeight q a b m j +
              (q ^ (j + 1) * (a + b * qInt q (m + 1)) +
                b * q ^ (j + 1) * qInt q (j + 1)) * fourParamWeight q a b m (j + 1) := by
          have hj0 : j ≤ m := by omega
          have habs0 := qBinom_qInt_absorption q m j hj0
          set s := m - (j + 1)
          have hs1 : m - j = s + 1 := by omega
          have hs2 : m + 1 - (j + 1) = s + 1 := by omega
          have hm1_eq : m + 1 = (j + 1) + (s + 1) := by omega
          rw [hs1] at habs0
          rw [fourParamWeight, ite_eq_left (Nat.le_succ_of_le hkm), hs2,
            fourParamWeight, ite_eq_left hj0, hs1,
            fourParamWeight, ite_eq_left hkm, show m - (j + 1) = s from rfl,
            qBinom, fourParamRising, show j + 1 + s + 1 = m + 1 by omega]
          calc
            (q ^ (j + 1) * qBinom q m (j + 1) + qBinom q m j) *
                (fourParamRising q a b (j + 1) s * (a + b * qInt q (m + 1))) =
              q ^ (j + 1) * (a + b * qInt q (m + 1)) *
                  (qBinom q m (j + 1) * fourParamRising q a b (j + 1) s) +
                qBinom q m j * (fourParamRising q a b (j + 1) s * (a + b * qInt q (m + 1))) := by
              ring
            _ = q ^ (j + 1) * (a + b * qInt q (m + 1)) *
                  (qBinom q m (j + 1) * fourParamRising q a b (j + 1) s) +
                qBinom q m j * (fourParamRising q a b (j + 1) s *
                  (a + b * (qInt q (j + 1) + q ^ (j + 1) * qInt q (s + 1)))) := by
              conv_lhs => enter [2, 2, 2, 2, 2]; rw [hm1_eq, qInt_add]
            _ = q ^ (j + 1) * (a + b * qInt q (m + 1)) *
                  (qBinom q m (j + 1) * fourParamRising q a b (j + 1) s) +
                qBinom q m j * ((a + b * qInt q (j + 1)) * fourParamRising q a b (j + 1) s) +
                b * q ^ (j + 1) * (qInt q (s + 1) * qBinom q m j) *
                  fourParamRising q a b (j + 1) s := by
              ring
            _ = q ^ (j + 1) * (a + b * qInt q (m + 1)) *
                  (qBinom q m (j + 1) * fourParamRising q a b (j + 1) s) +
                qBinom q m j * fourParamRising q a b j (s + 1) +
                b * q ^ (j + 1) * (qInt q (j + 1) * qBinom q m (j + 1)) *
                  fourParamRising q a b (j + 1) s := by
              rw [fourParamRising_succ_left, ← habs0]
            _ = qBinom q m j * fourParamRising q a b j (s + 1) +
                (q ^ (j + 1) * (a + b * qInt q (m + 1)) +
                  b * q ^ (j + 1) * qInt q (j + 1)) *
                  (qBinom q m (j + 1) * fourParamRising q a b (j + 1) s) := by
              ring
        set s := m - (j + 1)
        have hm_eq : m = (j + 1) + s := by omega
        have hm1_eq : m + 1 = (j + 2) + s := by omega
        have hqm : qInt q m = qInt q (j + 1) + q ^ (j + 1) * qInt q s := by
          conv_lhs => rw [hm_eq]
          exact qInt_add q (j + 1) s
        have hqm1 : qInt q (m + 1) =
            qInt q (j + 1) + q ^ (j + 1) + q ^ (j + 1) * q * qInt q s := by
          conv_lhs => rw [hm1_eq]
          rw [qInt_add q (j + 2) s, show j + 2 = (j + 1) + 1 from rfl,
            qInt_succ q (j + 1), pow_succ q (j + 1)]
        have hjden : fourParamJDen q a b c (j + 1) =
            qInt q (j + 1) * (c + b * q ^ (j + 1)) +
              q ^ (j + 1) * (a + b * (qInt q (j + 1) + q ^ (j + 1))) := by
          rw [fourParamJDen, qInt_succ q (j + 1)]
        rw [hlam, hw_succ, hqm1, hqm, hjden, pow_succ q (j + 1)]
        ring

-- ============================================================================
-- Four-Parameter Catalytic Column Series, Unit Tails & Convergent Remainders
-- ============================================================================

theorem constantCoeff_fourParamUnitProd {R : Type*} [CommRing R] (q c : R) (n : ℕ) :
    PowerSeries.constantCoeff
      (∏ i ∈ Finset.range n,
        PowerSeries.invOfUnit (1 - PowerSeries.C (c * qInt q (i + 1)) * PowerSeries.X) 1) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun _ _ => by simp

theorem coeff_fourParamBasis_of_lt {R : Type*} [CommRing R] (q c : R) {d n : ℕ} (h : d < n) :
    PowerSeries.coeff d (fourParamBasis q c n) = 0 := by
  rw [fourParamBasis, PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr h)]

@[simp]
theorem coeff_fourParamBasis_self {R : Type*} [CommRing R] (q c : R) (n : ℕ) :
    PowerSeries.coeff n (fourParamBasis q c n) = 1 := by
  rw [fourParamBasis, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_fourParamUnitProd]

@[simp]
theorem fourParamBasis_zero {R : Type*} [CommRing R] (q c : R) : fourParamBasis q c 0 = 1 := by
  simp [fourParamBasis]

/-- Rational Newton-basis shift identity:
`B_{n+1}(X; q, c) = X * (B_n(X; q, c) + c * [n+1]_q * B_{n+1}(X; q, c))`. -/
theorem fourParamBasis_succ_shift {R : Type*} [CommRing R] (q c : R) (n : ℕ) :
    fourParamBasis q c (n + 1) =
      PowerSeries.X *
        (fourParamBasis q c n +
          PowerSeries.C (c * qInt q (n + 1)) * fourParamBasis q c (n + 1)) := by
  set u : PowerSeries R := 1 - PowerSeries.C (c * qInt q (n + 1)) * PowerSeries.X
  have hu : u * PowerSeries.invOfUnit u 1 = 1 :=
    PowerSeries.mul_invOfUnit u 1 (by simp [u])
  have hstep : fourParamBasis q c (n + 1) =
      PowerSeries.X * fourParamBasis q c n * PowerSeries.invOfUnit u 1 := by
    unfold fourParamBasis
    rw [pow_succ, Finset.prod_range_succ]
    ring
  have hmul : u * fourParamBasis q c (n + 1) = PowerSeries.X * fourParamBasis q c n := by
    calc
      u * fourParamBasis q c (n + 1)
        = PowerSeries.X * fourParamBasis q c n * (u * PowerSeries.invOfUnit u 1) := by
            rw [hstep]; ring
      _ = PowerSeries.X * fourParamBasis q c n := by rw [hu, mul_one]
  calc
    fourParamBasis q c (n + 1)
      = u * fourParamBasis q c (n + 1) +
          PowerSeries.X * PowerSeries.C (c * qInt q (n + 1)) * fourParamBasis q c (n + 1) := by
          simp only [u]; ring
    _ = PowerSeries.X * fourParamBasis q c n +
          PowerSeries.X * PowerSeries.C (c * qInt q (n + 1)) * fourParamBasis q c (n + 1) := by
          rw [hmul]
    _ = PowerSeries.X *
          (fourParamBasis q c n +
            PowerSeries.C (c * qInt q (n + 1)) * fourParamBasis q c (n + 1)) := by
          ring

/-- Four-parameter catalytic column series `C_k(X; q, a, b, c)`. -/
noncomputable def fourParamColSeries {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun d =>
    ∑ n ∈ Finset.range (d + 1),
      fourParamWeight q a b n k * PowerSeries.coeff d (fourParamBasis q c n)

/-- Four-parameter generating series `F(X; q, a, b, c) = C_0(X; q, a, b, c)`. -/
noncomputable def fourParamGF {R : Type*} [CommRing R] (q a b c : R) : PowerSeries R :=
  fourParamColSeries q a b c 0

/-- Shifted unit catalytic series `̃C_k(X; q, a, b, c)` with `[X^d] ̃C_k = [X^(d+k)] C_k`. -/
noncomputable def fourParamUnitSeries {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    PowerSeries R :=
  PowerSeries.mk fun d => PowerSeries.coeff (d + k) (fourParamColSeries q a b c k)

theorem coeff_fourParamColSeries_of_lt {R : Type*} [CommRing R] (q a b c : R) {d k : ℕ}
    (h : d < k) :
    PowerSeries.coeff d (fourParamColSeries q a b c k) = 0 := by
  rw [fourParamColSeries, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [fourParamWeight_of_gt q a b (by omega), zero_mul]

@[simp]
theorem coeff_fourParamColSeries_self {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    PowerSeries.coeff k (fourParamColSeries q a b c k) = 1 := by
  rw [fourParamColSeries, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [fourParamWeight_of_gt q a b hn, zero_mul]

@[simp]
theorem constantCoeff_fourParamUnitSeries {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    PowerSeries.constantCoeff (fourParamUnitSeries q a b c k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, fourParamUnitSeries, PowerSeries.coeff_mk,
    Nat.zero_add, coeff_fourParamColSeries_self]

theorem fourParamColSeries_eq_X_pow_mul_unit {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    fourParamColSeries q a b c k = PowerSeries.X ^ k * fourParamUnitSeries q a b c k := by
  ext d
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [fourParamUnitSeries, PowerSeries.coeff_mk, Nat.sub_add_cancel h]
  · exact coeff_fourParamColSeries_of_lt q a b c (Nat.lt_of_not_ge h)

theorem fourParamGF_eq_fourParamUnitSeries_zero {R : Type*} [CommRing R] (q a b c : R) :
    fourParamGF q a b c = fourParamUnitSeries q a b c 0 := by
  rw [fourParamGF, fourParamColSeries_eq_X_pow_mul_unit, pow_zero, one_mul]

theorem coeff_succ_fourParamColSeries {R : Type*} [CommRing R] (q a b c : R) (k d : ℕ) :
    PowerSeries.coeff (d + 1) (fourParamColSeries q a b c k) =
      (if k = 0 then 0 else PowerSeries.coeff d (fourParamColSeries q a b c (k - 1))) +
        fourParamJDen q a b c k * PowerSeries.coeff d (fourParamColSeries q a b c k) +
        fourParamJLambda q a b c k * PowerSeries.coeff d (fourParamColSeries q a b c (k + 1)) := by
  have hstep_coeff (m : ℕ) :
      PowerSeries.coeff (d + 1) (fourParamBasis q c (m + 1)) =
        PowerSeries.coeff d (fourParamBasis q c m) +
          (c * qInt q (m + 1)) * PowerSeries.coeff d (fourParamBasis q c (m + 1)) := by
    conv_lhs => rw [fourParamBasis_succ_shift]
    rw [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_C_mul]
  have hlhs :
      PowerSeries.coeff (d + 1) (fourParamColSeries q a b c k) =
        ∑ m ∈ Finset.range (d + 1),
          (fourParamWeight q a b (m + 1) k + c * qInt q m * fourParamWeight q a b m k) *
            PowerSeries.coeff d (fourParamBasis q c m) := by
    rw [fourParamColSeries, PowerSeries.coeff_mk, Finset.sum_range_succ']
    have h0 : fourParamWeight q a b 0 k * PowerSeries.coeff (d + 1) (fourParamBasis q c 0) = 0 := by
      simp [PowerSeries.coeff_one]
    rw [h0, add_zero]
    simp_rw [hstep_coeff, mul_add, Finset.sum_add_distrib]
    have hshift :
        ∑ x ∈ Finset.range (d + 1),
            fourParamWeight q a b (x + 1) k *
              ((c * qInt q (x + 1)) * PowerSeries.coeff d (fourParamBasis q c (x + 1))) =
          ∑ m ∈ Finset.range (d + 1),
            (c * qInt q m * fourParamWeight q a b m k) *
              PowerSeries.coeff d (fourParamBasis q c m) := by
      conv_lhs => rw [Finset.sum_range_succ]
      rw [coeff_fourParamBasis_of_lt q c (Nat.lt_succ_self d), mul_zero, mul_zero, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [qInt_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hlhs]
  simp_rw [fourParamWeight_step, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · split_ifs with hk0
      · simp
      · rw [fourParamColSeries, PowerSeries.coeff_mk]
    · rw [fourParamColSeries, PowerSeries.coeff_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
  · rw [fourParamColSeries, PowerSeries.coeff_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

theorem fourParamColSeries_rec {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    fourParamColSeries q a b c k =
      (if k = 0 then 1 else PowerSeries.X * fourParamColSeries q a b c (k - 1)) +
        PowerSeries.C (fourParamJDen q a b c k) * PowerSeries.X * fourParamColSeries q a b c k +
        PowerSeries.C (fourParamJLambda q a b c k) * PowerSeries.X *
          fourParamColSeries q a b c (k + 1) := by
  ext (_ | d)
  · cases k with
    | zero => simp [fourParamColSeries, fourParamRising]
    | succ k => simp [coeff_fourParamColSeries_of_lt q a b c (Nat.zero_lt_succ k)]
  · rw [coeff_succ_fourParamColSeries]
    simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    split_ifs with hk0
    · simp [PowerSeries.coeff_one]
    · simp

theorem fourParamUnitSeries_rec_zero {R : Type*} [CommRing R] (q a b c : R) :
    (1 - PowerSeries.C (fourParamJDen q a b c 0) * PowerSeries.X) * fourParamUnitSeries q a b c 0 -
      PowerSeries.C (fourParamJLambda q a b c 0) * PowerSeries.X ^ 2 *
        fourParamUnitSeries q a b c 1 = 1 := by
  have h0 := fourParamColSeries_rec q a b c 0
  simp only [↓reduceIte, fourParamColSeries_eq_X_pow_mul_unit, pow_zero, Nat.zero_add,
    one_mul] at h0
  calc
    (1 - PowerSeries.C (fourParamJDen q a b c 0) * PowerSeries.X) * fourParamUnitSeries q a b c 0 -
        PowerSeries.C (fourParamJLambda q a b c 0) * PowerSeries.X ^ 2 *
          fourParamUnitSeries q a b c 1 =
      fourParamUnitSeries q a b c 0 -
        (PowerSeries.C (fourParamJDen q a b c 0) * PowerSeries.X * fourParamUnitSeries q a b c 0 +
          PowerSeries.C (fourParamJLambda q a b c 0) * PowerSeries.X ^ 2 *
            fourParamUnitSeries q a b c 1) := by
      ring
    _ = (1 + PowerSeries.C (fourParamJDen q a b c 0) * PowerSeries.X *
            fourParamUnitSeries q a b c 0 +
          PowerSeries.C (fourParamJLambda q a b c 0) * PowerSeries.X *
            (PowerSeries.X ^ 1 * fourParamUnitSeries q a b c 1)) -
        (PowerSeries.C (fourParamJDen q a b c 0) * PowerSeries.X * fourParamUnitSeries q a b c 0 +
          PowerSeries.C (fourParamJLambda q a b c 0) * PowerSeries.X ^ 2 *
            fourParamUnitSeries q a b c 1) := by
      conv_lhs => enter [1]; rw [h0]
    _ = 1 := by ring

theorem fourParamUnitSeries_rec_succ {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    (1 - PowerSeries.C (fourParamJDen q a b c (k + 1)) * PowerSeries.X) *
        fourParamUnitSeries q a b c (k + 1) -
      PowerSeries.C (fourParamJLambda q a b c (k + 1)) * PowerSeries.X ^ 2 *
        fourParamUnitSeries q a b c (k + 2) =
      fourParamUnitSeries q a b c k := by
  apply PowerSeries.X_pow_mul_cancel (k := k + 1)
  have hk := fourParamColSeries_rec q a b c (k + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    fourParamColSeries_eq_X_pow_mul_unit] at hk
  calc
    PowerSeries.X ^ (k + 1) *
        ((1 - PowerSeries.C (fourParamJDen q a b c (k + 1)) * PowerSeries.X) *
            fourParamUnitSeries q a b c (k + 1) -
          PowerSeries.C (fourParamJLambda q a b c (k + 1)) * PowerSeries.X ^ 2 *
            fourParamUnitSeries q a b c (k + 2)) =
      PowerSeries.X ^ (k + 1) * fourParamUnitSeries q a b c (k + 1) -
        PowerSeries.C (fourParamJDen q a b c (k + 1)) * PowerSeries.X *
          (PowerSeries.X ^ (k + 1) * fourParamUnitSeries q a b c (k + 1)) -
        PowerSeries.C (fourParamJLambda q a b c (k + 1)) * PowerSeries.X *
          (PowerSeries.X ^ (k + 2) * fourParamUnitSeries q a b c (k + 2)) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
      ring
    _ = PowerSeries.X ^ (k + 1) * fourParamUnitSeries q a b c k := by
      conv_lhs => enter [1, 1]; rw [hk]
      rw [pow_succ]
      ring

/-- J-fraction unit tail ratios for the four-parameter series. -/
noncomputable def fourParamJTail {R : Type*} [CommRing R] (q a b c : R) : ℕ → PowerSeries R
  | 0 => fourParamUnitSeries q a b c 0
  | k + 1 =>
    fourParamUnitSeries q a b c (k + 1) * PowerSeries.invOfUnit (fourParamUnitSeries q a b c k) 1

@[simp]
theorem constantCoeff_fourParamJTail {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    PowerSeries.constantCoeff (fourParamJTail q a b c k) = 1 := by
  cases k <;> simp [fourParamJTail]

theorem fourParamJTail_mul_eq_one {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    fourParamJTail q a b c k *
      (1 - PowerSeries.C (fourParamJDen q a b c k) * PowerSeries.X -
        PowerSeries.C (fourParamJLambda q a b c k) * PowerSeries.X ^ 2 *
          fourParamJTail q a b c (k + 1)) = 1 := by
  cases k with
  | zero =>
    have hu : fourParamUnitSeries q a b c 0 *
        PowerSeries.invOfUnit (fourParamUnitSeries q a b c 0) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    unfold fourParamJTail
    calc
      fourParamUnitSeries q a b c 0 *
          (1 - PowerSeries.C (fourParamJDen q a b c 0) * PowerSeries.X -
            PowerSeries.C (fourParamJLambda q a b c 0) * PowerSeries.X ^ 2 *
              (fourParamUnitSeries q a b c 1 *
                PowerSeries.invOfUnit (fourParamUnitSeries q a b c 0) 1)) =
        (1 - PowerSeries.C (fourParamJDen q a b c 0) * PowerSeries.X) *
            fourParamUnitSeries q a b c 0 -
          PowerSeries.C (fourParamJLambda q a b c 0) * PowerSeries.X ^ 2 *
            fourParamUnitSeries q a b c 1 *
            (fourParamUnitSeries q a b c 0 *
              PowerSeries.invOfUnit (fourParamUnitSeries q a b c 0) 1) := by ring
      _ = 1 := by rw [hu, mul_one, fourParamUnitSeries_rec_zero]
  | succ k =>
    have huk : fourParamUnitSeries q a b c k *
        PowerSeries.invOfUnit (fourParamUnitSeries q a b c k) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hu' : fourParamUnitSeries q a b c (k + 1) *
        PowerSeries.invOfUnit (fourParamUnitSeries q a b c (k + 1)) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    unfold fourParamJTail
    calc
      fourParamUnitSeries q a b c (k + 1) *
          PowerSeries.invOfUnit (fourParamUnitSeries q a b c k) 1 *
          (1 - PowerSeries.C (fourParamJDen q a b c (k + 1)) * PowerSeries.X -
            PowerSeries.C (fourParamJLambda q a b c (k + 1)) * PowerSeries.X ^ 2 *
              (fourParamUnitSeries q a b c (k + 2) *
                PowerSeries.invOfUnit (fourParamUnitSeries q a b c (k + 1)) 1)) =
        ((1 - PowerSeries.C (fourParamJDen q a b c (k + 1)) * PowerSeries.X) *
            fourParamUnitSeries q a b c (k + 1) -
          PowerSeries.C (fourParamJLambda q a b c (k + 1)) * PowerSeries.X ^ 2 *
            fourParamUnitSeries q a b c (k + 2) *
            (fourParamUnitSeries q a b c (k + 1) *
              PowerSeries.invOfUnit (fourParamUnitSeries q a b c (k + 1)) 1)) *
          PowerSeries.invOfUnit (fourParamUnitSeries q a b c k) 1 := by ring
      _ = fourParamUnitSeries q a b c k *
            PowerSeries.invOfUnit (fourParamUnitSeries q a b c k) 1 := by
          rw [hu', mul_one, fourParamUnitSeries_rec_succ]
      _ = 1 := huk

/-- Four-parameter S-fraction unit tail series `G_m(X; q, a, b, c)`. -/
noncomputable def fourParamTail {R : Type*} [CommRing R] (q a b c : R) : ℕ → PowerSeries R :=
  sTail (fourParamCoeff q a b c) (fourParamJTail q a b c)

theorem fourParamTail_spec {R : Type*} [CommRing R] (q a b c : R) :
    fourParamTail q a b c 1 = fourParamGF q a b c ∧
      ∀ m : ℕ, 1 ≤ m →
        PowerSeries.constantCoeff (fourParamTail q a b c m) = 1 ∧
          fourParamTail q a b c m = PowerSeries.invOfUnit
            (1 - PowerSeries.C (fourParamCoeff q a b c m) * PowerSeries.X *
              fourParamTail q a b c (m + 1)) 1 := by
  refine ⟨(fourParamGF_eq_fourParamUnitSeries_zero q a b c).symm, fun m hm => ?_⟩
  refine sTail_unfold (fourParamCoeff q a b c) (fourParamJTail q a b c)
    (constantCoeff_fourParamJTail q a b c) ?_ ?_ m hm
  · simpa [fourParamJDen_zero, fourParamJLambda] using fourParamJTail_mul_eq_one q a b c 0
  · intro k
    simpa [fourParamJDen_succ, fourParamJLambda] using fourParamJTail_mul_eq_one q a b c (k + 1)

-- ============================================================================
-- Continuants, Exact Remainders, Convergence & Closed Hankel Determinants
-- ============================================================================

noncomputable def fourParamConvP {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) : R[X] :=
  genConv (fourParamCoeff q a b c) 0 1 1 m

noncomputable def fourParamConvQ {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) : R[X] :=
  genConv (fourParamCoeff q a b c) 1 1 1 m

noncomputable def fourParamTruncEval {R : Type*} [CommRing R] (q a b c : R) (n : ℕ) :
    PowerSeries R :=
  sFracTailEval (fourParamCoeff q a b c) 1 n

theorem fourParamConvP_succ_succ {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) :
    fourParamConvP q a b c (m + 2) =
      fourParamConvP q a b c (m + 1) -
        Polynomial.C (fourParamCoeff q a b c (m + 1)) * Polynomial.X *
          fourParamConvP q a b c m := by
  simp [fourParamConvP, genConv, Nat.add_comm 1 m]

theorem fourParamConvQ_succ_succ {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) :
    fourParamConvQ q a b c (m + 2) =
      fourParamConvQ q a b c (m + 1) -
        Polynomial.C (fourParamCoeff q a b c (m + 1)) * Polynomial.X *
          fourParamConvQ q a b c m := by
  simp [fourParamConvQ, genConv, Nat.add_comm 1 m]

theorem fourParam_continuant_bridge {R : Type*} [CommRing R] (q a b c : R) :
    (∀ m : ℕ, (fourParamConvQ q a b c m).coeff 0 = 1) ∧
      ∀ n : ℕ, fourParamTruncEval q a b c n =
        (fourParamConvP q a b c (n + 1) : PowerSeries R) *
          PowerSeries.invOfUnit (fourParamConvQ q a b c (n + 1) : PowerSeries R) 1 :=
  ⟨fun m => genConv_coeff_zero_one (fourParamCoeff q a b c) 1 m,
    fun n => sFracTailEval_eq_genConv (fourParamCoeff q a b c) 1 n⟩

theorem fourParam_remainder_pair {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    (fourParamGF q a b c * (fourParamConvQ q a b c (2 * k) : PowerSeries R) -
        (fourParamConvP q a b c (2 * k) : PowerSeries R) =
      PowerSeries.C (∏ j ∈ Finset.range (2 * k), fourParamCoeff q a b c (j + 1)) *
        PowerSeries.X ^ (2 * k) * fourParamUnitSeries q a b c k) ∧
    (fourParamGF q a b c * (fourParamConvQ q a b c (2 * k + 1) : PowerSeries R) -
        (fourParamConvP q a b c (2 * k + 1) : PowerSeries R) =
      PowerSeries.C (∏ j ∈ Finset.range (2 * k + 1), fourParamCoeff q a b c (j + 1)) *
        PowerSeries.X ^ (2 * k + 1) *
        (fourParamUnitSeries q a b c k +
          PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X *
            fourParamUnitSeries q a b c (k + 1))) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [fourParamConvP, fourParamConvQ, genConv, fourParamGF_eq_fourParamUnitSeries_zero]
    · have hrec := fourParamUnitSeries_rec_zero q a b c
      rw [fourParamJDen_zero, fourParamJLambda] at hrec
      simp only [Nat.mul_zero, Nat.zero_add, Finset.range_one, Finset.prod_singleton,
        pow_one, fourParamConvP, fourParamConvQ, genConv, Polynomial.coe_one, mul_one,
        fourParamGF_eq_fourParamUnitSeries_zero]
      calc
        fourParamUnitSeries q a b c 0 - 1 =
            fourParamUnitSeries q a b c 0 -
              ((1 - PowerSeries.C (fourParamCoeff q a b c 1) * PowerSeries.X) *
                  fourParamUnitSeries q a b c 0 -
                PowerSeries.C (fourParamCoeff q a b c 1 * fourParamCoeff q a b c 2) *
                  PowerSeries.X ^ 2 * fourParamUnitSeries q a b c 1) := by rw [hrec]
        _ = PowerSeries.C (fourParamCoeff q a b c 1) * PowerSeries.X *
              (fourParamUnitSeries q a b c 0 +
                PowerSeries.C (fourParamCoeff q a b c 2) * PowerSeries.X *
                  fourParamUnitSeries q a b c 1) := by
            simp only [map_mul]; ring
  | succ k ih =>
    have heven :
        fourParamGF q a b c * (fourParamConvQ q a b c (2 * (k + 1)) : PowerSeries R) -
            (fourParamConvP q a b c (2 * (k + 1)) : PowerSeries R) =
          PowerSeries.C (∏ j ∈ Finset.range (2 * (k + 1)), fourParamCoeff q a b c (j + 1)) *
            PowerSeries.X ^ (2 * (k + 1)) * fourParamUnitSeries q a b c (k + 1) := by
      have hlin :
          fourParamGF q a b c * (fourParamConvQ q a b c (2 * (k + 1)) : PowerSeries R) -
              (fourParamConvP q a b c (2 * (k + 1)) : PowerSeries R) =
            (fourParamGF q a b c * (fourParamConvQ q a b c (2 * k + 1) : PowerSeries R) -
                (fourParamConvP q a b c (2 * k + 1) : PowerSeries R)) -
              PowerSeries.C (fourParamCoeff q a b c (2 * k + 1)) * PowerSeries.X *
                (fourParamGF q a b c * (fourParamConvQ q a b c (2 * k) : PowerSeries R) -
                  (fourParamConvP q a b c (2 * k) : PowerSeries R)) := by
        rw [show 2 * (k + 1) = (2 * k) + 2 by omega,
          fourParamConvP_succ_succ, fourParamConvQ_succ_succ]
        simp only [coe_sub_ps, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
        ring
      rw [hlin, ih.2, ih.1,
        show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Finset.prod_range_succ _ (2 * k + 1), Finset.prod_range_succ _ (2 * k),
        show (2 * k + 1) + 1 = 2 * (k + 1) by omega]
      simp only [map_mul, pow_succ]
      ring
    refine ⟨heven, ?_⟩
    have hlin2 :
        fourParamGF q a b c * (fourParamConvQ q a b c (2 * (k + 1) + 1) : PowerSeries R) -
            (fourParamConvP q a b c (2 * (k + 1) + 1) : PowerSeries R) =
          (fourParamGF q a b c * (fourParamConvQ q a b c (2 * (k + 1)) : PowerSeries R) -
              (fourParamConvP q a b c (2 * (k + 1)) : PowerSeries R)) -
            PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X *
              (fourParamGF q a b c * (fourParamConvQ q a b c (2 * k + 1) : PowerSeries R) -
                (fourParamConvP q a b c (2 * k + 1) : PowerSeries R)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega,
        fourParamConvP_succ_succ, fourParamConvQ_succ_succ]
      simp only [coe_sub_ps, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
        show (2 * k + 1) + 1 = 2 * (k + 1) by omega]
      ring
    have hrec := fourParamUnitSeries_rec_succ q a b c k
    rw [fourParamJDen_succ, fourParamJLambda] at hrec
    have hstep_unit :
        (1 - PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X) *
            fourParamUnitSeries q a b c (k + 1) - fourParamUnitSeries q a b c k =
          PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1) + 1)) * PowerSeries.X *
            (fourParamUnitSeries q a b c (k + 1) +
              PowerSeries.C (fourParamCoeff q a b c (2 * (k + 2))) * PowerSeries.X *
                fourParamUnitSeries q a b c (k + 2)) := by
      calc
        (1 - PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X) *
            fourParamUnitSeries q a b c (k + 1) - fourParamUnitSeries q a b c k =
          (1 - PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X) *
              fourParamUnitSeries q a b c (k + 1) -
            ((1 - PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1)) +
                  fourParamCoeff q a b c (2 * (k + 1) + 1)) * PowerSeries.X) *
                fourParamUnitSeries q a b c (k + 1) -
              PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1) + 1) *
                  fourParamCoeff q a b c (2 * (k + 2))) *
                PowerSeries.X ^ 2 * fourParamUnitSeries q a b c (k + 2)) := by rw [hrec]
        _ = _ := by simp only [map_add, map_mul]; ring
    rw [hlin2, heven, ih.2,
      Finset.prod_range_succ _ (2 * (k + 1)),
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.prod_range_succ _ (2 * k + 1),
      show (2 * k + 1) + 1 = 2 * (k + 1) by omega]
    calc
      PowerSeries.C ((∏ x ∈ Finset.range (2 * k + 1), fourParamCoeff q a b c (x + 1)) *
            fourParamCoeff q a b c (2 * (k + 1))) *
          PowerSeries.X ^ (2 * (k + 1)) * fourParamUnitSeries q a b c (k + 1) -
        PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X *
          (PowerSeries.C (∏ j ∈ Finset.range (2 * k + 1), fourParamCoeff q a b c (j + 1)) *
            PowerSeries.X ^ (2 * k + 1) *
            (fourParamUnitSeries q a b c k +
              PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X *
                fourParamUnitSeries q a b c (k + 1))) =
        PowerSeries.C (∏ x ∈ Finset.range (2 * k + 1), fourParamCoeff q a b c (x + 1)) *
          PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X ^ (2 * (k + 1)) *
          ((1 - PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X) *
              fourParamUnitSeries q a b c (k + 1) -
            fourParamUnitSeries q a b c k) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        simp only [map_mul]
        ring
      _ = _ := by
        rw [hstep_unit, pow_succ]
        simp only [map_mul]
        ring

theorem fourParam_parametric {R : Type*} [CommRing R] (q a b c : R) :
    (∃ G : ℕ → PowerSeries R,
      G 1 = fourParamGF q a b c ∧
        ∀ m : ℕ, 1 ≤ m →
          PowerSeries.constantCoeff (G m) = 1 ∧
            G m = PowerSeries.invOfUnit
              (1 - PowerSeries.C (fourParamCoeff q a b c m) * PowerSeries.X * G (m + 1)) 1) ∧
      ∀ m : ℕ,
        (m : ℕ∞) ≤ PowerSeries.order (fourParamGF q a b c *
            (fourParamConvQ q a b c m : PowerSeries R) -
            (fourParamConvP q a b c m : PowerSeries R)) ∧
          (∀ d < m,
            PowerSeries.coeff d (fourParamGF q a b c *
              (fourParamConvQ q a b c m : PowerSeries R) -
              (fourParamConvP q a b c m : PowerSeries R)) = 0) ∧
          PowerSeries.coeff m (fourParamGF q a b c *
              (fourParamConvQ q a b c m : PowerSeries R) -
              (fourParamConvP q a b c m : PowerSeries R)) =
            ∏ j ∈ Finset.range m, fourParamCoeff q a b c (j + 1) := by
  refine ⟨⟨fourParamTail q a b c, fourParamTail_spec q a b c⟩, fun m => ?_⟩
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine order_and_coeff_of_eq_X_pow_mul (2 * k)
      (∏ j ∈ Finset.range (2 * k), fourParamCoeff q a b c (j + 1))
      (u := PowerSeries.C (∏ j ∈ Finset.range (2 * k), fourParamCoeff q a b c (j + 1)) *
        fourParamUnitSeries q a b c k) ?_ (by simp)
    rw [(fourParam_remainder_pair q a b c k).1]; ring
  · refine order_and_coeff_of_eq_X_pow_mul (2 * k + 1)
      (∏ j ∈ Finset.range (2 * k + 1), fourParamCoeff q a b c (j + 1))
      (u := PowerSeries.C (∏ j ∈ Finset.range (2 * k + 1), fourParamCoeff q a b c (j + 1)) *
        (fourParamUnitSeries q a b c k +
          PowerSeries.C (fourParamCoeff q a b c (2 * (k + 1))) * PowerSeries.X *
            fourParamUnitSeries q a b c (k + 1))) ?_ (by simp)
    rw [(fourParam_remainder_pair q a b c k).2]; ring

theorem coeff_fourParamTruncEval_eq_of_le {R : Type*} [CommRing R] (q a b c : R)
    (n d : ℕ) (hdn : d ≤ n) :
    PowerSeries.coeff d (fourParamTruncEval q a b c n) =
      PowerSeries.coeff d (fourParamGF q a b c) := by
  have hbr := fourParam_continuant_bridge q a b c
  have hQ_inv :
      (fourParamConvQ q a b c (n + 1) : PowerSeries R) *
        PowerSeries.invOfUnit (fourParamConvQ q a b c (n + 1) : PowerSeries R) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1
      (by simpa [Polynomial.constantCoeff_coe] using hbr.1 (n + 1))
  have hdiff :
      fourParamGF q a b c - fourParamTruncEval q a b c n =
        (fourParamGF q a b c * (fourParamConvQ q a b c (n + 1) : PowerSeries R) -
          (fourParamConvP q a b c (n + 1) : PowerSeries R)) *
          PowerSeries.invOfUnit (fourParamConvQ q a b c (n + 1) : PowerSeries R) 1 := by
    rw [hbr.2 n]
    calc
      fourParamGF q a b c -
          (fourParamConvP q a b c (n + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (fourParamConvQ q a b c (n + 1) : PowerSeries R) 1 =
        fourParamGF q a b c *
            ((fourParamConvQ q a b c (n + 1) : PowerSeries R) *
              PowerSeries.invOfUnit (fourParamConvQ q a b c (n + 1) : PowerSeries R) 1) -
          (fourParamConvP q a b c (n + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (fourParamConvQ q a b c (n + 1) : PowerSeries R) 1 := by
        rw [hQ_inv, mul_one]
      _ = _ := by ring
  have hz : PowerSeries.coeff d (fourParamGF q a b c - fourParamTruncEval q a b c n) = 0 := by
    rw [hdiff, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [((fourParam_parametric q a b c).2 (n + 1)).2.1 ij.1 (by omega), zero_mul]
  rw [map_sub, sub_eq_zero] at hz
  exact hz.symm

theorem fourParam_tendsto {R : Type*} [CommRing R] [TopologicalSpace R] (q a b c : R) :
    Filter.Tendsto (fourParamTruncEval q a b c) Filter.atTop (nhds (fourParamGF q a b c)) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro d
  exact tendsto_atTop_of_eventually_const fun n (hdn : d ≤ n) =>
    coeff_fourParamTruncEval_eq_of_le q a b c n d hdn

-- ============================================================================
-- Four-Parameter Rogers–Stieltjes Table & Closed Hankel Determinant
-- ============================================================================

def fourParamLamProd {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) : R :=
  ∏ r ∈ Finset.range k, fourParamJLambda q a b c r

def fourParamTable {R : Type*} [CommRing R] (q a b c : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, k =>
    (if k = 0 then 0 else fourParamTable q a b c d (k - 1)) +
      fourParamJDen q a b c k * fourParamTable q a b c d k +
      fourParamJLambda q a b c k * fourParamTable q a b c d (k + 1)

theorem coeff_fourParamColSeries_eq_table {R : Type*} [CommRing R] (q a b c : R) (d k : ℕ) :
    PowerSeries.coeff d (fourParamColSeries q a b c k) = fourParamTable q a b c d k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => exact coeff_fourParamColSeries_self q a b c 0
    | succ k => exact coeff_fourParamColSeries_of_lt q a b c (Nat.zero_lt_succ k)
  | succ d ih =>
    rw [coeff_succ_fourParamColSeries, fourParamTable, ih, ih]
    split_ifs with hk0 <;> simp [ih]

theorem fourParamTable_of_lt {R : Type*} [CommRing R] (q a b c : R) {d k : ℕ} (h : d < k) :
    fourParamTable q a b c d k = 0 := by
  rw [← coeff_fourParamColSeries_eq_table]
  exact coeff_fourParamColSeries_of_lt q a b c h

@[simp]
theorem fourParamTable_self {R : Type*} [CommRing R] (q a b c : R) (k : ℕ) :
    fourParamTable q a b c k k = 1 := by
  rw [← coeff_fourParamColSeries_eq_table]
  exact coeff_fourParamColSeries_self q a b c k

theorem fourParamTable_bil_expand {R : Type*} [CommRing R] (q a b c : R) (M i j : ℕ)
    (hi : i < M) :
    (∑ k ∈ Finset.range (M + 1),
        fourParamTable q a b c (i + 1) k * fourParamLamProd q a b c k *
          fourParamTable q a b c j k) =
      (∑ r ∈ Finset.range M,
          fourParamTable q a b c i r * fourParamLamProd q a b c r *
            fourParamJLambda q a b c r * fourParamTable q a b c j (r + 1)) +
        (∑ k ∈ Finset.range (M + 1),
          fourParamJDen q a b c k * fourParamTable q a b c i k *
            fourParamLamProd q a b c k * fourParamTable q a b c j k) +
        (∑ r ∈ Finset.range M,
          fourParamTable q a b c i (r + 1) * fourParamLamProd q a b c r *
            fourParamJLambda q a b c r * fourParamTable q a b c j r) := by
  simp_rw [fourParamTable, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
      fourParamLamProd, Finset.prod_range_succ]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · rw [Finset.sum_range_succ,
      fourParamTable_of_lt q a b c (Nat.lt_succ_of_lt hi), mul_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

theorem fourParamTable_bil_step_symm {R : Type*} [CommRing R] (q a b c : R) (M i j : ℕ)
    (hi : i < M) (hj : j < M) :
    (∑ k ∈ Finset.range (M + 1),
        fourParamTable q a b c (i + 1) k * fourParamLamProd q a b c k *
          fourParamTable q a b c j k) =
      ∑ k ∈ Finset.range (M + 1),
        fourParamTable q a b c i k * fourParamLamProd q a b c k *
          fourParamTable q a b c (j + 1) k := by
  have hcomm :
      (∑ k ∈ Finset.range (M + 1),
          fourParamTable q a b c i k * fourParamLamProd q a b c k *
            fourParamTable q a b c (j + 1) k) =
        ∑ k ∈ Finset.range (M + 1),
          fourParamTable q a b c (j + 1) k * fourParamLamProd q a b c k *
            fourParamTable q a b c i k :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hcomm, fourParamTable_bil_expand q a b c M i j hi,
    fourParamTable_bil_expand q a b c M j i hj]
  have h1 : (∑ r ∈ Finset.range M,
        fourParamTable q a b c i r * fourParamLamProd q a b c r *
          fourParamJLambda q a b c r * fourParamTable q a b c j (r + 1)) =
      ∑ r ∈ Finset.range M,
        fourParamTable q a b c j (r + 1) * fourParamLamProd q a b c r *
          fourParamJLambda q a b c r * fourParamTable q a b c i r :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ k ∈ Finset.range (M + 1),
        fourParamJDen q a b c k * fourParamTable q a b c i k *
          fourParamLamProd q a b c k * fourParamTable q a b c j k) =
      ∑ k ∈ Finset.range (M + 1),
        fourParamJDen q a b c k * fourParamTable q a b c j k *
          fourParamLamProd q a b c k * fourParamTable q a b c i k :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (∑ r ∈ Finset.range M,
        fourParamTable q a b c i (r + 1) * fourParamLamProd q a b c r *
          fourParamJLambda q a b c r * fourParamTable q a b c j r) =
      ∑ r ∈ Finset.range M,
        fourParamTable q a b c j r * fourParamLamProd q a b c r *
          fourParamJLambda q a b c r * fourParamTable q a b c i (r + 1) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3]; ring

theorem fourParamTable_hankel_entry_aux {R : Type*} [CommRing R] (q a b c : R) (M i j : ℕ)
    (hM : i + j < M) :
    (∑ k ∈ Finset.range (M + 1),
        fourParamTable q a b c i k * fourParamLamProd q a b c k *
          fourParamTable q a b c j k) = fourParamTable q a b c (i + j) 0 := by
  induction i generalizing j with
  | zero =>
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp [fourParamTable, fourParamLamProd]
    · intro k _; simp [fourParamTable]
  | succ i ih =>
    rw [fourParamTable_bil_step_symm q a b c M i j (by omega) (by omega),
      ih (j + 1) (by omega), show i + (j + 1) = i + 1 + j by omega]

noncomputable def fourParamHankel {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => PowerSeries.coeff (i.1 + j.1) (fourParamGF q a b c)

def fourParamLowerMatrix {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i k => fourParamTable q a b c i.1 k.1

theorem fourParamHankel_eq_LDL {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) :
    fourParamHankel q a b c m =
      fourParamLowerMatrix q a b c m *
        Matrix.diagonal (fun k : Fin m => fourParamLamProd q a b c k.1) *
        (fourParamLowerMatrix q a b c m).transpose := by
  ext i j
  simp only [fourParamHankel, fourParamLowerMatrix, Matrix.mul_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply]
  have hdiag : ∀ k : Fin m,
      (∑ x : Fin m, fourParamTable q a b c i.1 x.1 *
          if x = k then fourParamLamProd q a b c x.1 else 0) =
        fourParamTable q a b c i.1 k.1 * fourParamLamProd q a b c k.1 := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk; simp [hxk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  simp_rw [hdiag]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => fourParamTable q a b c i.1 k * fourParamLamProd q a b c k *
      fourParamTable q a b c j.1 k) m]
  have htrunc : ∀ N, i.1 < N →
      (∑ k ∈ Finset.range N,
          fourParamTable q a b c i.1 k * fourParamLamProd q a b c k *
            fourParamTable q a b c j.1 k) =
        ∑ k ∈ Finset.range (i.1 + 1),
          fourParamTable q a b c i.1 k * fourParamLamProd q a b c k *
            fourParamTable q a b c j.1 k := by
    intro N hN
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range, Nat.not_lt] at hk
    rw [fourParamTable_of_lt q a b c hk, zero_mul, zero_mul]
  rw [fourParamGF, coeff_fourParamColSeries_eq_table, htrunc m i.2,
    ← htrunc (i.1 + j.1 + 1 + 1) (by omega),
    fourParamTable_hankel_entry_aux q a b c (i.1 + j.1 + 1) i.1 j.1 (by omega)]

theorem double_prod_eq {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    (∏ k ∈ Finset.range m, ∏ r ∈ Finset.range k, f r) =
      ∏ r ∈ Finset.range (m - 1), f r ^ (m - 1 - r) := by
  induction m with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.prod_range_succ _ (n + 1), ih]
      simp only [Nat.add_sub_cancel]
      rw [Finset.prod_range_succ f n,
        Finset.prod_range_succ (fun r => f r ^ (n + 1 - r)) n,
        show n + 1 - n = 1 by omega, pow_one, ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [← pow_succ, show n - r + 1 = n + 1 - r by omega]

theorem fourParam_hankel_det {R : Type*} [CommRing R] (q a b c : R) (m : ℕ) :
    (fourParamHankel q a b c m).det =
        (∏ k ∈ Finset.range m,
          ∏ r ∈ Finset.range k,
            (fourParamCoeff q a b c (2 * r + 1) * fourParamCoeff q a b c (2 * (r + 1)))) ∧
      (fourParamHankel q a b c m).det =
        q ^ (m * (m - 1) * (m - 2) / 6) *
          ∏ r ∈ Finset.range (m - 1),
            (qInt q (r + 1) * (a + b * qInt q (r + 1)) * (c + b * q ^ (r + 1))) ^
              (m - 1 - r) := by
  have hdet_L : (fourParamLowerMatrix q a b c m).det = 1 := by
    have hlow : (fourParamLowerMatrix q a b c m).IsLowerTriangular := fun i j hij =>
      fourParamTable_of_lt q a b c (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij))
    rw [Matrix.det_of_isLowerTriangular _ hlow]
    exact Finset.prod_eq_one fun i _ => fourParamTable_self q a b c i.1
  have hdet : (fourParamHankel q a b c m).det =
      ∏ k ∈ Finset.range m, fourParamLamProd q a b c k := by
    rw [fourParamHankel_eq_LDL, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      hdet_L, one_mul, mul_one, Matrix.det_diagonal,
      Fin.prod_univ_eq_prod_range (fourParamLamProd q a b c) m]
  refine ⟨hdet, hdet.trans ?_⟩
  have hinner : ∀ k : ℕ,
      fourParamLamProd q a b c k =
        q ^ (∑ r ∈ Finset.range k, r) *
          ∏ r ∈ Finset.range k,
            (qInt q (r + 1) * (a + b * qInt q (r + 1)) * (c + b * q ^ (r + 1))) := by
    intro k
    unfold fourParamLamProd
    have hfac : ∀ r, fourParamJLambda q a b c r =
        q ^ r * (qInt q (r + 1) * (a + b * qInt q (r + 1)) * (c + b * q ^ (r + 1))) := fun r => by
      rw [fourParamJLambda_eq]; ring
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range]
  simp_rw [hinner]
  rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range, double_sum_range_id_eq_div_six,
    double_prod_eq]

-- ============================================================================
-- `(q, y)`-Fubini Resolution, Jelinek Lemma 2.8 & Bala Specializations
-- ============================================================================

/-- Two-parameter `(q, y)`-Fubini generating series `Φ_{q, y}(X)`. -/
noncomputable def fubiniGF {R : Type*} [CommRing R] (q y : R) : PowerSeries R :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), qStirling q n k * qFactorial q k * y ^ k

/-- Factorized S-fraction partial numerators `α_m(q, y)` of `Φ_{q, y}(X)`. -/
def fubiniCoeff {R : Type*} [CommRing R] (q y : R) (m : ℕ) : R :=
  fourParamCoeff q 0 y 1 m

theorem coeff_fourParamBasis_one_eq_qStirling {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    PowerSeries.coeff n (fourParamBasis q 1 k) = qStirling q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qStirling]
    | succ k => simpa [qStirling] using coeff_fourParamBasis_of_lt q 1 (Nat.zero_lt_succ k)
  | succ n ih =>
    cases k with
    | zero => simp [qStirling, PowerSeries.coeff_one]
    | succ k =>
      rw [fourParamBasis_succ_shift, PowerSeries.coeff_succ_X_mul, map_add,
        PowerSeries.coeff_C_mul, one_mul, ih k, ih (k + 1), qStirling]
      ring

theorem fourParamRising_fubini {R : Type*} [CommRing R] (q y : R) (k : ℕ) :
    fourParamRising q 0 y 0 k = qFactorial q k * y ^ k := by
  induction k with
  | zero => simp [fourParamRising, qFactorial]
  | succ k ih =>
    rw [fourParamRising, ih, qFactorial_succ, pow_succ]
    simp only [zero_add]; ring

theorem fubiniGF_eq_fourParamGF {R : Type*} [CommRing R] (q y : R) :
    fubiniGF q y = fourParamGF q 0 y 1 := by
  ext n
  simp only [fubiniGF, fourParamGF, fourParamColSeries, PowerSeries.coeff_mk,
    fourParamWeight_zero_right, fourParamRising_fubini, coeff_fourParamBasis_one_eq_qStirling]
  refine Finset.sum_congr rfl fun _ _ => by ring

theorem fubini_sfrac_parametric {R : Type*} [CommRing R] (q y : R) :
    (∃ G : ℕ → PowerSeries R,
      G 1 = fubiniGF q y ∧
        ∀ m : ℕ, 1 ≤ m →
          PowerSeries.constantCoeff (G m) = 1 ∧
            G m = PowerSeries.invOfUnit
              (1 - PowerSeries.C (fubiniCoeff q y m) * PowerSeries.X * G (m + 1)) 1) ∧
      ∀ m : ℕ,
        (m : ℕ∞) ≤ PowerSeries.order (fubiniGF q y *
            (fourParamConvQ q 0 y 1 m : PowerSeries R) -
            (fourParamConvP q 0 y 1 m : PowerSeries R)) ∧
          (∀ d < m,
            PowerSeries.coeff d (fubiniGF q y *
              (fourParamConvQ q 0 y 1 m : PowerSeries R) -
              (fourParamConvP q 0 y 1 m : PowerSeries R)) = 0) ∧
          PowerSeries.coeff m (fubiniGF q y *
              (fourParamConvQ q 0 y 1 m : PowerSeries R) -
              (fourParamConvP q 0 y 1 m : PowerSeries R)) =
            ∏ j ∈ Finset.range m, fubiniCoeff q y (j + 1) := by
  simpa [fubiniGF_eq_fourParamGF, fubiniCoeff] using fourParam_parametric q 0 y 1

theorem fubini_sfrac_tendsto {R : Type*} [CommRing R] [TopologicalSpace R] (q y : R) :
    Filter.Tendsto (sFracTailEval (fubiniCoeff q y) 1) Filter.atTop (nhds (fubiniGF q y)) := by
  have h : sFracTailEval (fubiniCoeff q y) 1 = fourParamTruncEval q 0 y 1 := by
    funext n
    rfl
  rw [h, fubiniGF_eq_fourParamGF]
  exact fourParam_tendsto q 0 y 1

theorem fourParamBasis_neg_q_sub_one {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    fourParamBasis q (-(q - 1)) n = basisTerm q n := by
  unfold fourParamBasis basisTerm
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hq : -(q - 1) * qInt q (i + 1) = -(q ^ (i + 1) - 1) := by
    rw [neg_mul, q_sub_one_mul_qInt]
  rw [hq, map_neg, neg_mul, sub_neg_eq_add]

theorem fourParamRising_mul_q_sub_one {R : Type*} [CommRing R] (q u : R) (n : ℕ) :
    fourParamRising q 0 ((q - 1) * u) 0 n = u ^ n * qFalling q n := by
  induction n with
  | zero => simp [fourParamRising, qFalling]
  | succ n ih =>
    have hq : 0 + (q - 1) * u * qInt q (0 + n + 1) = u * (q ^ (n + 1) - 1) := by
      calc
        0 + (q - 1) * u * qInt q (0 + n + 1) = u * ((q - 1) * qInt q (n + 1)) := by
          simp only [Nat.zero_add]; ring
        _ = u * (q ^ (n + 1) - 1) := by rw [q_sub_one_mul_qInt]
    rw [fourParamRising, hq, ih, pow_succ, qFalling_succ]; ring

theorem fishburnGF_eq_fourParamGF {R : Type*} [CommRing R] (q : R) :
    fishburnGF q = fourParamGF q 0 (q - 1) (-(q - 1)) := by
  ext d
  have hr : ∀ n, fourParamRising q 0 (q - 1) 0 n = qFalling q n := fun n => by
    simpa using fourParamRising_mul_q_sub_one q 1 n
  simp only [fishburnGF, fourParamGF, fourParamColSeries, PowerSeries.coeff_mk,
    fourParamWeight_zero_right, hr, fourParamBasis_neg_q_sub_one,
    fishburnTerm_eq_qFalling_mul_basisTerm, PowerSeries.coeff_C_mul]

theorem fourParamGF_jelinek_shift {R : Type*} [CommRing R] (q u : R) :
    (1 + PowerSeries.C (u - 1) * PowerSeries.X) *
        fourParamGF q 0 ((q - 1) * u) (-(q - 1)) =
      1 + PowerSeries.C (u * q - 1) * PowerSeries.X *
        fourParamGF q 0 ((q - 1) * (u * q)) (-(q - 1)) := by
  ext (_ | d)
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      fourParamGF_eq_fourParamUnitSeries_zero]
  · have hcoeff : ∀ (v : R) (k : ℕ),
        PowerSeries.coeff k (fourParamGF q 0 ((q - 1) * v) (-(q - 1))) =
          ∑ n ∈ Finset.range (k + 1),
            v ^ n * qFalling q n * PowerSeries.coeff k (basisTerm q n) := fun v k => by
      simp only [fourParamGF, fourParamColSeries, PowerSeries.coeff_mk,
        fourParamWeight_zero_right, fourParamRising_mul_q_sub_one, fourParamBasis_neg_q_sub_one]
    have hstep_b (m : ℕ) :
        PowerSeries.coeff (d + 1) (basisTerm q (m + 1)) =
          PowerSeries.coeff d (basisTerm q m) -
            (q ^ (m + 1) - 1) * PowerSeries.coeff d (basisTerm q (m + 1)) := by
      conv_lhs => rw [basisTerm_succ_shift]
      rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul]
    simp only [add_mul, one_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
      zero_add]
    rw [hcoeff u (d + 1), hcoeff u d, hcoeff (u * q) d, Finset.sum_range_succ']
    have h0 : u ^ 0 * qFalling q 0 * PowerSeries.coeff (d + 1) (basisTerm q 0) = 0 := by
      simp [PowerSeries.coeff_one]
    rw [h0, add_zero]
    have hsplit (x : ℕ) :
        u ^ (x + 1) * qFalling q (x + 1) *
            PowerSeries.coeff (d + 1) (basisTerm q (x + 1)) =
          u ^ (x + 1) * (qFalling q x * (q ^ (x + 1) - 1)) *
              PowerSeries.coeff d (basisTerm q x) -
            u ^ (x + 1) * (qFalling q x * (q ^ (x + 1) - 1)) *
              ((q ^ (x + 1) - 1) * PowerSeries.coeff d (basisTerm q (x + 1))) := by
      rw [hstep_b, qFalling_succ]
      ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hshift :
        (∑ x ∈ Finset.range (d + 1),
            u ^ (x + 1) * (qFalling q x * (q ^ (x + 1) - 1)) *
              ((q ^ (x + 1) - 1) * PowerSeries.coeff d (basisTerm q (x + 1)))) =
          ∑ m ∈ Finset.range (d + 1),
            u ^ m * (q ^ m - 1) * qFalling q m * PowerSeries.coeff d (basisTerm q m) := by
      conv_lhs => rw [Finset.sum_range_succ]
      rw [coeff_basisTerm_of_lt q (Nat.lt_succ_self d), mul_zero, mul_zero, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, sub_self, mul_zero, zero_mul, add_zero, qFalling_succ]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hshift, Finset.mul_sum, Finset.mul_sum]
    rw [← sub_eq_zero]
    calc
      (∑ x ∈ Finset.range (d + 1),
            u ^ (x + 1) * (qFalling q x * (q ^ (x + 1) - 1)) *
              PowerSeries.coeff d (basisTerm q x) -
          ∑ m ∈ Finset.range (d + 1),
            u ^ m * (q ^ m - 1) * qFalling q m * PowerSeries.coeff d (basisTerm q m) +
          ∑ x ∈ Finset.range (d + 1),
            (u - 1) * (u ^ x * qFalling q x * PowerSeries.coeff d (basisTerm q x))) -
        ∑ x ∈ Finset.range (d + 1),
          (u * q - 1) * ((u * q) ^ x * qFalling q x * PowerSeries.coeff d (basisTerm q x)) =
        ∑ m ∈ Finset.range (d + 1),
          (u ^ (m + 1) * (q ^ (m + 1) - 1) - u ^ m * (q ^ m - 1) +
            (u - 1) * u ^ m - (u * q - 1) * (u * q) ^ m) *
            (qFalling q m * PowerSeries.coeff d (basisTerm q m)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [pow_succ u m, pow_succ q m, mul_pow]
        ring

/-- Normalized diagonal interval-order series `H(X; v, w)` of Jelinek (`arXiv:1106.2261v1`). -/
noncomputable def jelinekDiagGF {R : Type*} [CommRing R] (v w : R) : PowerSeries R :=
  fourParamGF (1 + w) 0 (w * (1 + v)) (-w)

/-- Jelinek's Lemma 2.8 functional equation (`arXiv:1106.2261v1`, `eq-rek2` at `x = v, y = w`). -/
theorem jelinek_lemma_2_8_feq {R : Type*} [CommRing R] (v w : R) :
    (1 + PowerSeries.C v * PowerSeries.X) * jelinekDiagGF v w =
      1 + PowerSeries.C (v + w + v * w) * PowerSeries.X *
        jelinekDiagGF (v + w + v * w) w := by
  have h := fourParamGF_jelinek_shift (1 + w) (1 + v)
  have h1 : (1 + v : R) - 1 = v := by ring
  have h2 : (1 + w - 1) * (1 + v) = w * (1 + v) := by ring
  have h3 : -(1 + w - 1) = -w := by ring
  have h4 : (1 + v) * (1 + w) - 1 = v + w + v * w := by ring
  have h5 : (1 + w - 1) * ((1 + v) * (1 + w)) = w * (1 + (v + w + v * w)) := by ring
  rw [h1, h2, h3, h4, h5] at h
  exact h

theorem fishburnGF_eq_one_add_cf2_fourParamGF {R : Type*} [CommRing R] (q : R) :
    fishburnGF q =
      1 + PowerSeries.C (q - 1) * PowerSeries.X *
        fourParamGF q 0 (q * (q - 1)) (-(q - 1)) := by
  have h := fourParamGF_jelinek_shift q 1
  have h1 : (1 : R) - 1 = 0 := sub_self 1
  have h2 : (q - 1) * (1 : R) = q - 1 := mul_one (q - 1)
  have h3 : (1 : R) * q - 1 = q - 1 := by ring
  have h4 : (q - 1) * ((1 : R) * q) = q * (q - 1) := by ring
  rw [h1, h2, h3, h4, ← fishburnGF_eq_fourParamGF, map_zero, zero_mul, add_zero, one_mul] at h
  exact h

-- ============================================================================
-- Closed Fubini & Shifted Fishburn Hankel Determinants, Zeng / Simion-Stanton
-- Specializations, and Homogenized Parameter Scaling
-- ============================================================================

theorem sum_range_id_eq_div_two (m : ℕ) :
    (∑ r ∈ Finset.range m, r) = m * (m - 1) / 2 := by
  rw [← two_mul_sum_range_id m, Nat.mul_comm 2, Nat.mul_div_cancel _ (by decide)]

theorem sum_range_sub_eq_sum_range_succ (n : ℕ) :
    (∑ r ∈ Finset.range n, (n - r)) = ∑ r ∈ Finset.range (n + 1), r := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ' (fun r => k + 1 - r) k]
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih, Finset.sum_range_succ _ (k + 1)]

theorem sum_range_sub_eq_choose_two (m : ℕ) :
    (∑ r ∈ Finset.range (m - 1), (m - 1 - r)) = m * (m - 1) / 2 := by
  cases m with
  | zero => rfl
  | succ n =>
    simp only [Nat.add_sub_cancel]
    rw [sum_range_sub_eq_sum_range_succ, sum_range_id_eq_div_two]
    simp

theorem sum_range_mul_sub_eq_div_six (m : ℕ) :
    (∑ r ∈ Finset.range (m - 1), r * (m - 1 - r)) = m * (m - 1) * (m - 2) / 6 := by
  rw [← double_sum_range_id_eq_div_six m]
  induction m with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ _ (n + 1), ← ih]
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (fun r => r * (n + 1 - r)) n,
        Finset.sum_range_succ (fun r => r) n,
        show n + 1 - n = 1 by omega, Nat.mul_one, ← add_assoc, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hsub : n + 1 - r = (n - r) + 1 := by omega
      rw [hsub]; ring

theorem choose_three_add_choose_two_eq (m : ℕ) :
    m * (m - 1) * (m - 2) / 6 + m * (m - 1) / 2 = m * (m - 1) * (m + 1) / 6 := by
  rw [← double_sum_range_id_eq_div_six m, ← sum_range_id_eq_div_two m]
  have h6 :
      6 * ((∑ k ∈ Finset.range m, ∑ r ∈ Finset.range k, r) + ∑ r ∈ Finset.range m, r) =
        m * (m - 1) * (m + 1) := by
    rw [mul_add, six_mul_double_sum_range_id,
      show 6 * (∑ r ∈ Finset.range m, r) = 3 * (2 * (∑ r ∈ Finset.range m, r)) by ring,
      two_mul_sum_range_id]
    cases m with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ l =>
        have h1 : l + 1 + 1 - 1 = l + 1 := by omega
        have h2 : l + 1 + 1 - 2 = l := by omega
        rw [h1, h2]; ring
  rw [← h6, Nat.mul_comm 6, Nat.mul_div_cancel _ (by decide)]

theorem sum_range_two_mul_add_one (k : ℕ) :
    (∑ r ∈ Finset.range k, (2 * r + 1)) = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem six_mul_sum_range_sq (m : ℕ) :
    6 * (∑ k ∈ Finset.range m, k ^ 2) = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => rfl
    | succ l =>
      have h1 : l + 1 - 1 = l := by omega
      have h2 : 2 * (l + 1) - 1 = 2 * l + 1 := by omega
      have h3 : l + 1 + 1 - 1 = l + 1 := by omega
      have h4 : 2 * (l + 1 + 1) - 1 = 2 * l + 3 := by omega
      rw [h1, h2, h3, h4]; ring

theorem sum_range_sq_eq_div_six (m : ℕ) :
    (∑ k ∈ Finset.range m, k ^ 2) = m * (m - 1) * (2 * m - 1) / 6 := by
  rw [← six_mul_sum_range_sq m, Nat.mul_comm 6, Nat.mul_div_cancel _ (by decide)]

/-- `m × m` Hankel matrix `([X^(i + j)] Φ_{q, y}(X))_{0 ≤ i, j < m}` of the `(q, y)`-Fubini series. -/
noncomputable def fubiniHankel {R : Type*} [CommRing R] (q y : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => PowerSeries.coeff (i.1 + j.1) (fubiniGF q y)

/-- Closed Hankel determinant for the `(q, y)`-Fubini series `Φ_{q, y}(X)` over any `CommRing R`. -/
theorem fubini_hankel_det {R : Type*} [CommRing R] (q y : R) (m : ℕ) :
    (fubiniHankel q y m).det =
        (∏ k ∈ Finset.range m,
          ∏ r ∈ Finset.range k, (fubiniCoeff q y (2 * r + 1) * fubiniCoeff q y (2 * (r + 1)))) ∧
      (fubiniHankel q y m).det =
        q ^ (m * (m - 1) * (m - 2) / 6) * y ^ (m * (m - 1) / 2) *
          ∏ r ∈ Finset.range (m - 1),
            (qInt q (r + 1) ^ 2 * (1 + y * q ^ (r + 1))) ^ (m - 1 - r) := by
  have hH : fubiniHankel q y m = fourParamHankel q 0 y 1 m := by
    ext i j
    simp [fubiniHankel, fourParamHankel, fubiniGF_eq_fourParamGF]
  rw [hH]
  refine ⟨(fourParam_hankel_det q 0 y 1 m).1, (fourParam_hankel_det q 0 y 1 m).2.trans ?_⟩
  have hfac : ∀ r : ℕ,
      (qInt q (r + 1) * (0 + y * qInt q (r + 1)) * (1 + y * q ^ (r + 1))) ^ (m - 1 - r) =
        y ^ (m - 1 - r) * (qInt q (r + 1) ^ 2 * (1 + y * q ^ (r + 1))) ^ (m - 1 - r) :=
    fun r => by rw [← mul_pow]; congr 1; ring
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range, sum_range_sub_eq_choose_two, ← mul_assoc]

/-- Shifted `m × m` Fishburn Hankel matrix `([X^(i + j + 1)] F_q(X))_{0 ≤ i, j < m}`. -/
noncomputable def fishburnShiftedHankel {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => PowerSeries.coeff (i.1 + j.1 + 1) (fishburnGF q)

/-- Closed shifted Hankel determinant `det([X^(i + j + 1)] F_q(X))_{0 ≤ i, j < m}` over any `CommRing R`.
Gives both the grouped product form matching `(4.38)` of the companion paper and the factored `q`-power form. -/
theorem fishburn_shifted_hankel_det {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (fishburnShiftedHankel q m).det =
        (q - 1) ^ m *
          (∏ r ∈ Finset.range (m - 1),
            (q ^ (r + 1) * (q ^ (r + 1) - 1) ^ 2 * (q ^ (r + 2) - 1)) ^ (m - 1 - r)) ∧
      (fishburnShiftedHankel q m).det =
        (q - 1) ^ m * q ^ (m * (m - 1) * (m + 1) / 6) *
          ∏ r ∈ Finset.range (m - 1),
            ((q ^ (r + 1) - 1) ^ 2 * (q ^ (r + 2) - 1)) ^ (m - 1 - r) := by
  have hmat :
      fishburnShiftedHankel q m =
        Matrix.diagonal (fun _ : Fin m => q - 1) *
          fourParamHankel q 0 (q * (q - 1)) (-(q - 1)) m := by
    ext i j
    simp only [fishburnShiftedHankel, fourParamHankel, Matrix.mul_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      conv_lhs => rw [fishburnGF_eq_one_add_cf2_fourParamGF]
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero _), zero_add,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    · intro x _ hxi
      simp [Ne.symm hxi]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hdet_scale :
      (fishburnShiftedHankel q m).det =
        (q - 1) ^ m * (fourParamHankel q 0 (q * (q - 1)) (-(q - 1)) m).det := by
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal,
      Fin.prod_univ_eq_prod_range (fun _ => q - 1) m, Finset.prod_const, Finset.card_range]
  have hlam : ∀ r : ℕ,
      fourParamCoeff q 0 (q * (q - 1)) (-(q - 1)) (2 * r + 1) *
          fourParamCoeff q 0 (q * (q - 1)) (-(q - 1)) (2 * (r + 1)) =
        q ^ (r + 1) * (q ^ (r + 1) - 1) ^ 2 * (q ^ (r + 2) - 1) := by
    intro r
    rw [fourParamCoeff_odd, fourParamCoeff_even]
    have h1 : 0 + q * (q - 1) * qInt q (r + 1) = q * (q ^ (r + 1) - 1) := by
      calc
        0 + q * (q - 1) * qInt q (r + 1) = q * ((q - 1) * qInt q (r + 1)) := by ring
        _ = q * (q ^ (r + 1) - 1) := by rw [q_sub_one_mul_qInt]
    have h2 :
        qInt q (r + 1) * (-(q - 1) + q * (q - 1) * q ^ (r + 1)) =
          (q ^ (r + 1) - 1) * (q ^ (r + 2) - 1) := by
      calc
        qInt q (r + 1) * (-(q - 1) + q * (q - 1) * q ^ (r + 1)) =
            ((q - 1) * qInt q (r + 1)) * (q ^ (r + 1) * q - 1) := by ring
        _ = (q ^ (r + 1) - 1) * (q ^ (r + 2) - 1) := by
            rw [q_sub_one_mul_qInt, ← pow_succ]
    rw [h1, h2, pow_succ]
    ring
  have hformA :
      (fishburnShiftedHankel q m).det =
        (q - 1) ^ m *
          ∏ r ∈ Finset.range (m - 1),
            (q ^ (r + 1) * (q ^ (r + 1) - 1) ^ 2 * (q ^ (r + 2) - 1)) ^ (m - 1 - r) := by
    rw [hdet_scale, (fourParam_hankel_det q 0 (q * (q - 1)) (-(q - 1)) m).1]
    simp_rw [hlam]
    rw [double_prod_eq]
  refine ⟨hformA, hformA.trans ?_⟩
  have hsplit : ∀ r : ℕ,
      (q ^ (r + 1) * (q ^ (r + 1) - 1) ^ 2 * (q ^ (r + 2) - 1)) ^ (m - 1 - r) =
        q ^ ((r + 1) * (m - 1 - r)) *
          ((q ^ (r + 1) - 1) ^ 2 * (q ^ (r + 2) - 1)) ^ (m - 1 - r) := fun r => by
    rw [mul_assoc (q ^ (r + 1)), mul_pow, pow_mul]
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range, ← mul_assoc]
  congr 2
  have hexp :
      (∑ r ∈ Finset.range (m - 1), (r + 1) * (m - 1 - r)) =
        m * (m - 1) * (m + 1) / 6 := by
    have hadd :
        (∑ r ∈ Finset.range (m - 1), (r + 1) * (m - 1 - r)) =
          (∑ r ∈ Finset.range (m - 1), r * (m - 1 - r)) +
            ∑ r ∈ Finset.range (m - 1), (m - 1 - r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hadd, sum_range_mul_sub_eq_div_six, sum_range_sub_eq_choose_two,
      choose_three_add_choose_two_eq]
  rw [hexp]

@[simp]
theorem qInt_one_left {R : Type*} [CommRing R] (n : ℕ) : qInt (1 : R) n = (n : R) := by
  simp [qInt]

@[simp]
theorem qFactorial_one_left {R : Type*} [CommRing R] (n : ℕ) :
    qFactorial (1 : R) n = (Nat.factorial n : R) := by
  induction n with
  | zero => simp [qFactorial]
  | succ n ih =>
    rw [qFactorial_succ, ih, qInt_one_left, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring

/-- Zeng's (1995) `q`-Bell / unweighted `q`-Stirling ordinary generating function
`∑_{n ≥ 0} (∑_{k=0}^n S_q(n, k) y^k) X^n`. -/
noncomputable def qBellGF {R : Type*} [CommRing R] (q y : R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.range (n + 1), qStirling q n k * y ^ k

/-- Partial numerators `α_m(q, y, 0, 1)` of Zeng's `q`-Charlier S-fraction. -/
def qCharlierCoeff {R : Type*} [CommRing R] (q y : R) (m : ℕ) : R :=
  fourParamCoeff q y 0 1 m

/-- `m × m` Hankel matrix of Zeng's `q`-Bell series `qBellGF q y`. -/
noncomputable def qBellHankel {R : Type*} [CommRing R] (q y : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => PowerSeries.coeff (i.1 + j.1) (qBellGF q y)

theorem fourParamRising_zeng {R : Type*} [CommRing R] (q y : R) (k : ℕ) :
    fourParamRising q y 0 0 k = y ^ k := by
  induction k with
  | zero => simp [fourParamRising]
  | succ k ih =>
    rw [fourParamRising, ih, pow_succ]
    ring

theorem qBellGF_eq_fourParamGF {R : Type*} [CommRing R] (q y : R) :
    qBellGF q y = fourParamGF q y 0 1 := by
  ext n
  simp only [qBellGF, fourParamGF, fourParamColSeries, PowerSeries.coeff_mk,
    fourParamWeight_zero_right, fourParamRising_zeng, coeff_fourParamBasis_one_eq_qStirling]
  refine Finset.sum_congr rfl fun _ _ => by ring

/-- Zeng (1995) unweighted `q`-Stirling / `q`-Charlier specialization `(a, b, c) = (y, 0, 1)`
over any `CommRing R`: identifies `qBellGF q y` with `fourParamGF q y 0 1`, extracts the
`q`-Charlier S-fraction and Jacobi parameters, establishes unit-tail unfolding and exact
convergent remainders, and evaluates `det (qBellHankel q y m)`. -/
theorem zeng_qCharlier_sfrac {R : Type*} [CommRing R] (q y : R) :
    qBellGF q y = fourParamGF q y 0 1 ∧
      (∀ k : ℕ,
        qCharlierCoeff q y (2 * k + 1) = q ^ k * y ∧
          qCharlierCoeff q y (2 * (k + 1)) = qInt q (k + 1) ∧
          fourParamJDen q y 0 1 k = qInt q k + q ^ k * y ∧
          fourParamJLambda q y 0 1 k = q ^ k * y * qInt q (k + 1)) ∧
      (∃ G : ℕ → PowerSeries R,
        G 1 = qBellGF q y ∧
          ∀ m : ℕ, 1 ≤ m →
            PowerSeries.constantCoeff (G m) = 1 ∧
              G m = PowerSeries.invOfUnit
                (1 - PowerSeries.C (qCharlierCoeff q y m) * PowerSeries.X * G (m + 1)) 1) ∧
      (∀ m : ℕ,
        (m : ℕ∞) ≤ PowerSeries.order (qBellGF q y *
            (fourParamConvQ q y 0 1 m : PowerSeries R) -
            (fourParamConvP q y 0 1 m : PowerSeries R)) ∧
          PowerSeries.coeff m (qBellGF q y *
              (fourParamConvQ q y 0 1 m : PowerSeries R) -
              (fourParamConvP q y 0 1 m : PowerSeries R)) =
            ∏ j ∈ Finset.range m, qCharlierCoeff q y (j + 1)) ∧
      (∀ m : ℕ,
        (qBellHankel q y m).det =
          q ^ (m * (m - 1) * (m - 2) / 6) * y ^ (m * (m - 1) / 2) *
            ∏ r ∈ Finset.range (m - 1), qInt q (r + 1) ^ (m - 1 - r)) := by
  have hparam := fourParam_parametric q y 0 1
  refine ⟨qBellGF_eq_fourParamGF q y, fun k => ?_, ?_, fun m => ?_, fun m => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qCharlierCoeff, fourParamCoeff_odd]; ring
    · rw [qCharlierCoeff, fourParamCoeff_even]; ring
    · rw [fourParamJDen]; ring
    · rw [fourParamJLambda_eq]; ring
  · simpa [← qBellGF_eq_fourParamGF, qCharlierCoeff] using hparam.1
  · rw [qBellGF_eq_fourParamGF]
    exact ⟨(hparam.2 m).1, (hparam.2 m).2.2⟩
  · have hH : qBellHankel q y m = fourParamHankel q y 0 1 m := by
      ext i j
      simp [qBellHankel, fourParamHankel, qBellGF_eq_fourParamGF]
    rw [hH, (fourParam_hankel_det q y 0 1 m).2]
    have hfac : ∀ r : ℕ,
        (qInt q (r + 1) * (y + 0 * qInt q (r + 1)) * (1 + 0 * q ^ (r + 1))) ^ (m - 1 - r) =
          y ^ (m - 1 - r) * qInt q (r + 1) ^ (m - 1 - r) :=
      fun r => by rw [← mul_pow]; congr 1; ring
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range, sum_range_sub_eq_choose_two, ← mul_assoc]

/-- Simion–Stanton (1994/1996) `q = 1` classical Laguerre/Meixner specialization of `fubiniGF`:
extracts the ordered-Bell/Stirling expansion, partial numerators, quadratic-in-`k` Jacobi
parameters `b_k = y(k+1) + (1+y)k` and `λ_k = y(1+y)(k+1)^2`, and closed Hankel determinant. -/
theorem simion_stanton_q1_laguerre_meixner {R : Type*} [CommRing R] (y : R) :
    fubiniGF (1 : R) y = fourParamGF (1 : R) 0 y 1 ∧
      (∀ n : ℕ,
        PowerSeries.coeff n (fubiniGF (1 : R) y) =
          ∑ k ∈ Finset.range (n + 1),
            qStirling (1 : R) n k * (Nat.factorial k : R) * y ^ k) ∧
      (∀ k : ℕ,
        fubiniCoeff (1 : R) y (2 * k + 1) = y * ((k : R) + 1) ∧
          fubiniCoeff (1 : R) y (2 * (k + 1)) = ((k : R) + 1) * (1 + y) ∧
          fourParamJDen (1 : R) 0 y 1 k = y * ((k : R) + 1) + (1 + y) * (k : R) ∧
          fourParamJLambda (1 : R) 0 y 1 k = y * (1 + y) * ((k : R) + 1) ^ 2) ∧
      (∀ m : ℕ,
        (fubiniHankel (1 : R) y m).det =
          y ^ (m * (m - 1) / 2) *
            ∏ r ∈ Finset.range (m - 1), (((r : R) + 1) ^ 2 * (1 + y)) ^ (m - 1 - r)) := by
  refine ⟨fubiniGF_eq_fourParamGF 1 y, fun n => ?_, fun k => ?_, fun m => ?_⟩
  · simp [fubiniGF]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fubiniCoeff, fourParamCoeff_odd, qInt_one_left, Nat.cast_add, Nat.cast_one, one_pow]
      ring
    · rw [fubiniCoeff, fourParamCoeff_even, qInt_one_left, Nat.cast_add, Nat.cast_one, one_pow]
      ring
    · rw [fourParamJDen, qInt_one_left, qInt_one_left, Nat.cast_add, Nat.cast_one, one_pow]
      ring
    · rw [fourParamJLambda_eq, qInt_one_left, Nat.cast_add, Nat.cast_one, one_pow, one_pow]
      ring
  · rw [(fubini_hankel_det (1 : R) y m).2, one_pow, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [qInt_one_left, Nat.cast_add, Nat.cast_one, one_pow, mul_one]

/-- Ordinary generating series `∑_{n ≥ 0} [n]_q! X^n` of the division-free `q`-factorials. -/
noncomputable def qFactorialGF {R : Type*} [CommRing R] (q : R) : PowerSeries R :=
  PowerSeries.mk fun n => qFactorial q n

/-- Partial numerators `α_m(q, 0, 1, 0)` of Simion–Stanton's `q`-Laguerre S-fraction. -/
def qLaguerreCoeff {R : Type*} [CommRing R] (q : R) (m : ℕ) : R :=
  fourParamCoeff q 0 1 0 m

/-- `m × m` Hankel matrix `([i + j]_q!)_{0 ≤ i, j < m}` of `qFactorialGF q`. -/
noncomputable def qFactorialHankel {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j => qFactorial q (i.1 + j.1)

theorem fourParamBasis_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    fourParamBasis q 0 n = PowerSeries.X ^ n := by
  unfold fourParamBasis
  have h1 : (∏ i ∈ Finset.range n,
      PowerSeries.invOfUnit (1 - PowerSeries.C ((0 : R) * qInt q (i + 1)) * PowerSeries.X) 1) = 1 :=
    Finset.prod_eq_one fun _ _ => by simp
  rw [h1, mul_one]

theorem qFactorialGF_eq_fourParamGF {R : Type*} [CommRing R] (q : R) :
    qFactorialGF q = fourParamGF q 0 1 0 := by
  ext d
  simp only [qFactorialGF, fourParamGF, fourParamColSeries, PowerSeries.coeff_mk,
    fourParamWeight_zero_right, fourParamRising_fubini, one_pow, mul_one]
  rw [Finset.sum_eq_single d]
  · rw [coeff_fourParamBasis_self, mul_one]
  · intro n hn hnd
    rw [Finset.mem_range] at hn
    have hlt : n < d := by omega
    rw [fourParamBasis_zero_right, ← mul_one (PowerSeries.X ^ n),
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), PowerSeries.coeff_one,
      ite_eq_right (by omega), mul_zero]
  · intro hd
    exact (hd (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim

/-- Simion–Stanton (1994) `q`-factorial `q`-Laguerre specialization `(a, b, c) = (0, 1, 0)`
over any `CommRing R`: identifies `qFactorialGF q = ∑ [n]_q! X^n` with `fourParamGF q 0 1 0`,
extracts `α_{2k+1} = q^k [k+1]_q`, `α_{2k+2} = q^(k+1) [k+1]_q`, `b_k`, and `λ_k`, establishes
unit-tail unfolding and exact convergent remainders, and proves the closed Hankel determinant
`q^(m(m-1)(2m-1)/6) * ∏_{r < m-1} [r+1]_q^(2(m-1-r))`. -/
theorem simion_stanton_qLaguerre_sfrac {R : Type*} [CommRing R] (q : R) :
    qFactorialGF q = fourParamGF q 0 1 0 ∧
      (∀ k : ℕ,
        qLaguerreCoeff q (2 * k + 1) = q ^ k * qInt q (k + 1) ∧
          qLaguerreCoeff q (2 * (k + 1)) = q ^ (k + 1) * qInt q (k + 1) ∧
          fourParamJDen q 0 1 0 k = q ^ k * (qInt q (k + 1) + qInt q k) ∧
          fourParamJLambda q 0 1 0 k = q ^ (2 * k + 1) * qInt q (k + 1) ^ 2) ∧
      (∃ G : ℕ → PowerSeries R,
        G 1 = qFactorialGF q ∧
          ∀ m : ℕ, 1 ≤ m →
            PowerSeries.constantCoeff (G m) = 1 ∧
              G m = PowerSeries.invOfUnit
                (1 - PowerSeries.C (qLaguerreCoeff q m) * PowerSeries.X * G (m + 1)) 1) ∧
      (∀ m : ℕ,
        (m : ℕ∞) ≤ PowerSeries.order (qFactorialGF q *
            (fourParamConvQ q 0 1 0 m : PowerSeries R) -
            (fourParamConvP q 0 1 0 m : PowerSeries R)) ∧
          PowerSeries.coeff m (qFactorialGF q *
              (fourParamConvQ q 0 1 0 m : PowerSeries R) -
              (fourParamConvP q 0 1 0 m : PowerSeries R)) =
            ∏ j ∈ Finset.range m, qLaguerreCoeff q (j + 1)) ∧
      (∀ m : ℕ,
        (qFactorialHankel q m).det =
          q ^ (m * (m - 1) * (2 * m - 1) / 6) *
            ∏ r ∈ Finset.range (m - 1), qInt q (r + 1) ^ (2 * (m - 1 - r))) := by
  have hparam := fourParam_parametric q 0 1 0
  have hlam : ∀ r : ℕ,
      fourParamCoeff q 0 1 0 (2 * r + 1) * fourParamCoeff q 0 1 0 (2 * (r + 1)) =
        q ^ (2 * r + 1) * qInt q (r + 1) ^ 2 := by
    intro r
    rw [fourParamCoeff_odd, fourParamCoeff_even]
    have hpow : q ^ r * q ^ (r + 1) = q ^ (2 * r + 1) := by
      rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega]
    calc
      q ^ r * (0 + 1 * qInt q (r + 1)) * (qInt q (r + 1) * (0 + 1 * q ^ (r + 1))) =
          (q ^ r * q ^ (r + 1)) * qInt q (r + 1) ^ 2 := by ring
      _ = q ^ (2 * r + 1) * qInt q (r + 1) ^ 2 := by rw [hpow]
  refine ⟨qFactorialGF_eq_fourParamGF q, fun k => ?_, ?_, fun m => ?_, fun m => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [qLaguerreCoeff, fourParamCoeff_odd]; ring
    · rw [qLaguerreCoeff, fourParamCoeff_even]; ring
    · rw [fourParamJDen]; ring
    · simpa [fourParamJLambda] using hlam k
  · simpa [← qFactorialGF_eq_fourParamGF, qLaguerreCoeff] using hparam.1
  · rw [qFactorialGF_eq_fourParamGF]
    exact ⟨(hparam.2 m).1, (hparam.2 m).2.2⟩
  · have hH : qFactorialHankel q m = fourParamHankel q 0 1 0 m := by
      ext i j
      simp [qFactorialHankel, fourParamHankel, ← qFactorialGF_eq_fourParamGF, qFactorialGF]
    rw [hH, (fourParam_hankel_det q 0 1 0 m).1]
    simp_rw [hlam]
    have hinner : ∀ k : ℕ,
        (∏ r ∈ Finset.range k, (q ^ (2 * r + 1) * qInt q (r + 1) ^ 2)) =
          q ^ (k ^ 2) * ∏ r ∈ Finset.range k, qInt q (r + 1) ^ 2 := fun k => by
      rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range, sum_range_two_mul_add_one]
    simp_rw [hinner]
    rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range, sum_range_sq_eq_div_six, double_prod_eq]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [← pow_mul]

theorem fourParamTable_scale {R : Type*} [CommRing R] (q a b c s : R) (d k : ℕ) :
    fourParamTable q (s * a) (s * b) (s * c) d k =
      s ^ (d - k) * fourParamTable q a b c d k := by
  induction d generalizing k with
  | zero =>
    cases k <;> simp [fourParamTable]
  | succ d ih =>
    by_cases hgt : d + 1 < k
    · rw [fourParamTable_of_lt _ _ _ _ hgt, fourParamTable_of_lt _ _ _ _ hgt, mul_zero]
    · replace hgt : k ≤ d + 1 := Nat.not_lt.mp hgt
      rcases eq_or_lt_of_le hgt with rfl | hlt
      · simp
      · have hkd : k ≤ d := by omega
        have hjden : fourParamJDen q (s * a) (s * b) (s * c) k = s * fourParamJDen q a b c k := by
          unfold fourParamJDen; ring
        have hjlam :
            fourParamJLambda q (s * a) (s * b) (s * c) k = s ^ 2 * fourParamJLambda q a b c k := by
          rw [fourParamJLambda_eq, fourParamJLambda_eq]; ring
        rw [fourParamTable, fourParamTable, hjden, hjlam, ih k, ih (k + 1)]
        have hmid :
            s * fourParamJDen q a b c k * (s ^ (d - k) * fourParamTable q a b c d k) =
              s ^ (d + 1 - k) * (fourParamJDen q a b c k * fourParamTable q a b c d k) := by
          have hexp : d + 1 - k = (d - k) + 1 := by omega
          rw [hexp, pow_succ]; ring
        have hthird :
            s ^ 2 * fourParamJLambda q a b c k *
                (s ^ (d - (k + 1)) * fourParamTable q a b c d (k + 1)) =
              s ^ (d + 1 - k) *
                (fourParamJLambda q a b c k * fourParamTable q a b c d (k + 1)) := by
          rcases eq_or_lt_of_le hkd with rfl | hlt'
          · rw [fourParamTable_of_lt q a b c (Nat.lt_succ_self k)]; ring
          · have hexp : d + 1 - k = (d - (k + 1)) + 2 := by omega
            rw [hexp, pow_add]; ring
        rw [hmid, hthird]
        cases k with
        | zero =>
          simp only [↓reduceIte, zero_add]
          ring
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, ih j]
          ring

/-- Homogenized parameter-scaling bridge over any `CommRing R`:
`[X^d] F(X; q, s*a, s*b, s*c) = s^d * [X^d] F(X; q, a, b, c)` (connecting `(q, y)`-Fubini
under `X ↦ X / y, y → ∞` to `qFactorialGF q = fourParamGF q 0 1 0` without division). -/
theorem coeff_fourParamGF_scale {R : Type*} [CommRing R] (q a b c s : R) (d : ℕ) :
    PowerSeries.coeff d (fourParamGF q (s * a) (s * b) (s * c)) =
      s ^ d * PowerSeries.coeff d (fourParamGF q a b c) := by
  simpa [fourParamGF, coeff_fourParamColSeries_eq_table] using fourParamTable_scale q a b c s d 0

end OeisA289315
