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
import Mathlib.Tactic.Ring

/-!
# Catalytic Column Series and Zero-Division Unit Tail Unfoldings (Lemmas L1–L5)

Establishes:
* **Lemma L1**: Rational-basis lower-degree vanishing, degree-`n` coefficient, shift identity,
  and `HasSum` equivalence for `fishburnGF`.
* **Lemma L2**: Division-free Gaussian `q`-binomial absorption over any `CommRing R`.
* **Lemma L3**: Three-term polynomial recurrence for `catWeight`.
* **Lemma L4**: Three-term recurrences for `catColSeries` and `catUnitSeries`.
* **Lemma L5**: Zero-division unit tail-series fixed-point unfoldings for Bala's `CF1` and `CF2`.
-/

@[expose] public section

namespace OeisA289315

open scoped Polynomial PowerSeries.WithPiTopology

/-- Helper: if `constantCoeff ψ = 1` and `φ * ψ = 1`, then `φ = invOfUnit ψ 1`. -/
theorem eq_invOfUnit_of_mul_eq_one {R : Type*} [CommRing R] {φ ψ : PowerSeries R}
    (h0 : PowerSeries.constantCoeff ψ = 1) (h : φ * ψ = 1) :
    φ = PowerSeries.invOfUnit ψ 1 :=
  calc
    φ = φ * (ψ * PowerSeries.invOfUnit ψ 1) := by
      rw [PowerSeries.mul_invOfUnit ψ 1 (by simpa using h0), mul_one]
    _ = (φ * ψ) * PowerSeries.invOfUnit ψ 1 := by rw [mul_assoc]
    _ = PowerSeries.invOfUnit ψ 1 := by rw [h, one_mul]

-- ============================================================================
-- Lemma L1: Rational-Product Basis & `HasSum` Bridge
-- ============================================================================

/-- Constant coefficient of the product of unit inverses in `basisTerm`. -/
theorem constantCoeff_basisUnitProd {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    PowerSeries.constantCoeff
      (∏ i ∈ Finset.range n,
        PowerSeries.invOfUnit (1 + PowerSeries.C (q ^ (i + 1) - 1) * PowerSeries.X) 1) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun _ _ => by simp

theorem coeff_basisTerm_of_lt {R : Type*} [CommRing R] (q : R) {d n : ℕ} (h : d < n) :
    PowerSeries.coeff d (basisTerm q n) = 0 := by
  rw [basisTerm, PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr h)]

@[simp]
theorem coeff_basisTerm_self {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    PowerSeries.coeff n (basisTerm q n) = 1 := by
  rw [basisTerm, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_basisUnitProd]

@[simp]
theorem basisTerm_zero {R : Type*} [CommRing R] (q : R) : basisTerm q 0 = 1 := by
  simp [basisTerm]

theorem fishburnTerm_eq_qFalling_mul_basisTerm {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    fishburnTerm q n = PowerSeries.C (qFalling q n) * basisTerm q n := by
  unfold fishburnTerm basisTerm qFalling
  rw [Finset.prod_mul_distrib, ← map_prod, mul_left_comm]

theorem coeff_fishburnTerm_of_lt {R : Type*} [CommRing R] (q : R) {d n : ℕ} (h : d < n) :
    PowerSeries.coeff d (fishburnTerm q n) = 0 := by
  rw [fishburnTerm_eq_qFalling_mul_basisTerm, PowerSeries.coeff_C_mul,
    coeff_basisTerm_of_lt q h, mul_zero]

theorem fishburnGF_hasSum_proof {R : Type*} [CommRing R] [TopologicalSpace R] (q : R) :
    HasSum (fishburnTerm q) (fishburnGF q) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [fishburnGF, PowerSeries.coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rw [Finset.mem_range, Nat.not_lt] at hn
  exact coeff_fishburnTerm_of_lt q hn

/-- One-line rational-basis shift identity:
`B_{n+1}(X) = X * (B_n(X) - (q^(n+1) - 1) * B_{n+1}(X))`. -/
theorem basisTerm_succ_shift {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    basisTerm q (n + 1) =
      PowerSeries.X *
        (basisTerm q n - PowerSeries.C (q ^ (n + 1) - 1) * basisTerm q (n + 1)) := by
  set u : PowerSeries R := 1 + PowerSeries.C (q ^ (n + 1) - 1) * PowerSeries.X
  have hu : u * PowerSeries.invOfUnit u 1 = 1 :=
    PowerSeries.mul_invOfUnit u 1 (by simp [u])
  have hstep : basisTerm q (n + 1) = PowerSeries.X * basisTerm q n * PowerSeries.invOfUnit u 1 := by
    unfold basisTerm
    rw [pow_succ, Finset.prod_range_succ]
    ring
  have hmul : u * basisTerm q (n + 1) = PowerSeries.X * basisTerm q n := by
    calc
      u * basisTerm q (n + 1)
        = PowerSeries.X * basisTerm q n * (u * PowerSeries.invOfUnit u 1) := by
            rw [hstep]; ring
      _ = PowerSeries.X * basisTerm q n := by rw [hu, mul_one]
  calc
    basisTerm q (n + 1)
      = u * basisTerm q (n + 1) -
          PowerSeries.X * PowerSeries.C (q ^ (n + 1) - 1) * basisTerm q (n + 1) := by
          simp only [u]; ring
    _ = PowerSeries.X * basisTerm q n -
          PowerSeries.X * PowerSeries.C (q ^ (n + 1) - 1) * basisTerm q (n + 1) := by
          rw [hmul]
    _ = PowerSeries.X *
          (basisTerm q n - PowerSeries.C (q ^ (n + 1) - 1) * basisTerm q (n + 1)) := by
          ring

-- ============================================================================
-- Lemma L2: Gaussian `q`-Binomials & Division-Free Absorption
-- ============================================================================

@[simp]
theorem qBinom_zero_right {R : Type*} [CommRing R] (q : R) (n : ℕ) : qBinom q n 0 = 1 := by
  cases n <;> rfl

theorem qBinom_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) {m k : ℕ} (h : m < k) :
    qBinom q m k = 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hmk : m < k := by omega
      simp [qBinom, ih (Nat.lt_succ_of_lt hmk), ih hmk]

@[simp]
theorem qBinom_self {R : Type*} [CommRing R] (q : R) (n : ℕ) : qBinom q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [qBinom, qBinom_eq_zero_of_lt q (Nat.lt_succ_self n), ih]

/-- Division-free `q`-binomial absorption in any `CommRing R`:
`(q^(k+1) - 1) * [m choose k+1]_q = (q^(m-k) - 1) * [m choose k]_q` for `k ≤ m`. -/
theorem qBinom_absorption {R : Type*} [CommRing R] (q : R) (m k : ℕ) (hk : k ≤ m) :
    (q ^ (k + 1) - 1) * qBinom q m (k + 1) = (q ^ (m - k) - 1) * qBinom q m k := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [qBinom]
  | succ m ih =>
    cases k with
    | zero =>
      have ih0 := ih 0 (Nat.zero_le m)
      simp only [Nat.zero_add, pow_one, Nat.sub_zero, qBinom_zero_right, mul_one] at ih0 ⊢
      calc
        (q - 1) * qBinom q (m + 1) 1
          = q * ((q - 1) * qBinom q m 1) + (q - 1) := by
              simp only [qBinom, qBinom_zero_right]; ring
        _ = q * (q ^ m - 1) + (q - 1) := by rw [ih0]
        _ = q ^ (m + 1) - 1 := by rw [pow_succ]; ring
    | succ j =>
      rcases eq_or_lt_of_le hk with heq | hlt
      · obtain rfl : j = m := by omega
        simp [qBinom_eq_zero_of_lt q (Nat.lt_succ_self (j + 1))]
      · have hj1 : j + 1 ≤ m := by omega
        have hj0 : j ≤ m := by omega
        have ih_j := ih j hj0
        have ih_j1 := ih (j + 1) hj1
        have hsub1 : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
        have hsub2 : m - j = m - (j + 1) + 1 := by omega
        rw [hsub1]
        calc
          (q ^ (j + 2) - 1) * qBinom q (m + 1) (j + 2)
            = q ^ (j + 2) * ((q ^ (j + 2) - 1) * qBinom q m (j + 2)) +
                (q ^ (j + 2) - 1) * qBinom q m (j + 1) := by
                simp only [qBinom]; ring
          _ = q ^ (j + 2) * ((q ^ (m - (j + 1)) - 1) * qBinom q m (j + 1)) +
                (q ^ (j + 2) - 1) * qBinom q m (j + 1) := by
                rw [ih_j1]
          _ = q ^ (j + 1) * (q ^ (m - j) - 1) * qBinom q m (j + 1) +
                (q ^ (j + 1) - 1) * qBinom q m (j + 1) := by
                rw [hsub2, pow_succ q (j + 1), pow_succ q (m - (j + 1))]
                ring
          _ = q ^ (j + 1) * (q ^ (m - j) - 1) * qBinom q m (j + 1) +
                (q ^ (m - j) - 1) * qBinom q m j := by
                rw [← ih_j]
          _ = (q ^ (m - j) - 1) * qBinom q (m + 1) (j + 1) := by
                simp only [qBinom]; ring

-- ============================================================================
-- Lemma L3: Three-Term Catalytic Weight Identity
-- ============================================================================

@[simp]
theorem qFalling_zero {R : Type*} [CommRing R] (q : R) : qFalling q 0 = 1 := rfl

theorem qFalling_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qFalling q (n + 1) = qFalling q n * (q ^ (n + 1) - 1) :=
  Finset.prod_range_succ _ _

theorem catWeight_of_gt {R : Type*} [CommRing R] (q : R) {m k : ℕ} (h : m < k) :
    catWeight q m k = 0 := by
  simp [catWeight, Nat.not_le.mpr h]

@[simp]
theorem catWeight_self {R : Type*} [CommRing R] (q : R) (m : ℕ) : catWeight q m m = 1 := by
  simp [catWeight]

@[simp]
theorem catWeight_zero_right {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    catWeight q m 0 = qFalling q m := by
  simp [catWeight]

theorem cf1Coeff_odd {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf1Coeff q (2 * k + 1) = q ^ k * (q ^ (k + 1) - 1) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [cf1Coeff, h1, h2]

theorem cf1Coeff_even {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf1Coeff q (2 * (k + 1)) = (q ^ (k + 1) - 1) ^ 2 := by
  have h0 : 2 * (k + 1) ≠ 0 := by omega
  have h1 : 2 * (k + 1) % 2 = 0 := by omega
  have h2 : 2 * (k + 1) / 2 = k + 1 := by omega
  simp [cf1Coeff, h0, h1, h2]

theorem cf2Coeff_zero {R : Type*} [CommRing R] (q : R) : cf2Coeff q 0 = q - 1 := rfl

theorem cf2Coeff_odd {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf2Coeff q (2 * k + 1) = q ^ (k + 1) * (q ^ (k + 1) - 1) := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [cf2Coeff, h1, h2]

theorem cf2Coeff_even {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf2Coeff q (2 * (k + 1)) = (q ^ (k + 2) - 1) * (q ^ (k + 1) - 1) := by
  have h0 : 2 * (k + 1) ≠ 0 := by omega
  have h1 : 2 * (k + 1) % 2 = 0 := by omega
  have h2 : 2 * (k + 1) / 2 = k + 1 := by omega
  simp [cf2Coeff, h0, h1, h2]

theorem jLambda_eq {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    jLambda q k = q ^ k * (q ^ (k + 1) - 1) ^ 3 := by
  rw [jLambda, cf1Coeff_odd, cf1Coeff_even]
  ring

theorem jDen_zero {R : Type*} [CommRing R] (q : R) : jDen q 0 = cf1Coeff q 1 := by
  simpa [jDen] using (cf1Coeff_odd q 0).symm

theorem jDen_succ {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    jDen q (k + 1) = cf1Coeff q (2 * (k + 1)) + cf1Coeff q (2 * (k + 1) + 1) := by
  rw [jDen, cf1Coeff_even, cf1Coeff_odd]

/-- Exact three-term recurrence for the catalytic weights `catWeight q m k` over any `CommRing R`. -/
theorem catWeight_step {R : Type*} [CommRing R] (q : R) (m k : ℕ) :
    catWeight q (m + 1) k - (q ^ m - 1) * catWeight q m k =
      (if k = 0 then 0 else catWeight q m (k - 1)) +
        jDen q k * catWeight q m k + jLambda q k * catWeight q m (k + 1) := by
  by_cases hgt : m + 1 < k
  · have hk0 : k ≠ 0 := by omega
    rw [ite_eq_right hk0, catWeight_of_gt q hgt, catWeight_of_gt q (by omega),
      catWeight_of_gt q (by omega), catWeight_of_gt q (by omega)]
    ring
  · replace hgt : k ≤ m + 1 := Nat.not_lt.mp hgt
    rcases eq_or_lt_of_le hgt with rfl | hlt
    · simp [catWeight_of_gt q (Nat.lt_succ_self m),
        catWeight_of_gt q (Nat.lt_succ_of_lt (Nat.lt_succ_self m))]
    · have hkm : k ≤ m := by omega
      cases k with
      | zero =>
        simp only [↓reduceIte, zero_add, catWeight_zero_right]
        cases m with
        | zero =>
          simp [catWeight_of_gt q (Nat.zero_lt_one), jDen, qFalling_succ]
        | succ m' =>
          have habs := qBinom_absorption q (m' + 1) 0 (Nat.zero_le _)
          simp only [Nat.zero_add, pow_one, Nat.sub_zero, qBinom_zero_right, mul_one] at habs
          have hlam : jLambda q 0 * catWeight q (m' + 1) 1 =
              (q - 1) * (q ^ (m' + 1) - 1) * qFalling q (m' + 1) := by
            have hle1 : 1 ≤ m' + 1 := by omega
            rw [jLambda_eq, catWeight, ite_eq_left hle1, Nat.succ_sub_one, qFalling_succ]
            calc
              q ^ 0 * (q ^ 1 - 1) ^ 3 * (qBinom q (m' + 1) 1 ^ 2 * qFalling q m') =
                  (q - 1) * ((q - 1) * qBinom q (m' + 1) 1) ^ 2 * qFalling q m' := by ring
              _ = (q - 1) * (q ^ (m' + 1) - 1) ^ 2 * qFalling q m' := by rw [habs]
              _ = (q - 1) * (q ^ (m' + 1) - 1) *
                    (qFalling q m' * (q ^ (m' + 1) - 1)) := by ring
          rw [hlam, qFalling_succ q (m' + 1), jDen]
          simp only [pow_zero, one_mul]
          rw [show m' + 1 + 1 = (m' + 1) + 1 from rfl, pow_succ q (m' + 1)]
          ring
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hlam : jLambda q (j + 1) * catWeight q m (j + 2) =
            (q ^ (j + 2) - 1) * (q ^ m - q ^ (j + 1)) * catWeight q m (j + 1) := by
          rcases eq_or_lt_of_le hkm with heq | hlt'
          · subst heq
            rw [catWeight_of_gt q (Nat.lt_succ_self (j + 1)), sub_self]
            ring
          · have hj2 : j + 2 ≤ m := by omega
            have habs := qBinom_absorption q m (j + 1) hkm
            set r := m - (j + 2)
            have hr1 : m - (j + 1) = r + 1 := by omega
            have hpow : q ^ (j + 1) * q ^ (r + 1) = q ^ m := by
              rw [← pow_add, show (j + 1) + (r + 1) = m by omega]
            rw [hr1] at habs
            rw [jLambda_eq, catWeight, ite_eq_left hj2, catWeight, ite_eq_left hkm,
              show m - (j + 2) = r from rfl, hr1, qFalling_succ]
            calc
              q ^ (j + 1) * (q ^ (j + 2) - 1) ^ 3 * (qBinom q m (j + 2) ^ 2 * qFalling q r) =
                  q ^ (j + 1) * (q ^ (j + 2) - 1) *
                    ((q ^ (j + 2) - 1) * qBinom q m (j + 2)) ^ 2 * qFalling q r := by ring
              _ = q ^ (j + 1) * (q ^ (j + 2) - 1) *
                    ((q ^ (r + 1) - 1) * qBinom q m (j + 1)) ^ 2 * qFalling q r := by rw [habs]
              _ = (q ^ (j + 2) - 1) * (q ^ (j + 1) * q ^ (r + 1) - q ^ (j + 1)) *
                    (qBinom q m (j + 1) ^ 2 * (qFalling q r * (q ^ (r + 1) - 1))) := by ring
              _ = (q ^ (j + 2) - 1) * (q ^ m - q ^ (j + 1)) *
                    (qBinom q m (j + 1) ^ 2 * (qFalling q r * (q ^ (r + 1) - 1))) := by rw [hpow]
        have hw_succ : catWeight q (m + 1) (j + 1) =
            (q ^ (j + 1) * (q ^ (m + 1) - q ^ (j + 1)) +
              2 * q ^ (j + 1) * (q ^ (j + 1) - 1)) * catWeight q m (j + 1) +
              catWeight q m j := by
          have hj0 : j ≤ m := by omega
          have habs0 := qBinom_absorption q m j hj0
          set s := m - (j + 1)
          have hs1 : m - j = s + 1 := by omega
          have hs2 : m + 1 - (j + 1) = s + 1 := by omega
          have hpow : q ^ (j + 1) * q ^ (s + 1) = q ^ (m + 1) := by
            rw [← pow_add, show (j + 1) + (s + 1) = m + 1 by omega]
          rw [hs1] at habs0
          rw [catWeight, ite_eq_left (Nat.le_succ_of_le hkm), hs2,
            catWeight, ite_eq_left hkm, show m - (j + 1) = s from rfl,
            catWeight, ite_eq_left hj0, hs1, qFalling_succ, qBinom]
          calc
            (q ^ (j + 1) * qBinom q m (j + 1) + qBinom q m j) ^ 2 *
                (qFalling q s * (q ^ (s + 1) - 1)) =
              q ^ (j + 1) * (q ^ (j + 1) * q ^ (s + 1) - q ^ (j + 1)) *
                  (qBinom q m (j + 1) ^ 2 * qFalling q s) +
                2 * q ^ (j + 1) * qBinom q m (j + 1) *
                  ((q ^ (s + 1) - 1) * qBinom q m j) * qFalling q s +
                qBinom q m j ^ 2 * (qFalling q s * (q ^ (s + 1) - 1)) := by ring
            _ = q ^ (j + 1) * (q ^ (m + 1) - q ^ (j + 1)) *
                  (qBinom q m (j + 1) ^ 2 * qFalling q s) +
                2 * q ^ (j + 1) * qBinom q m (j + 1) *
                  ((q ^ (j + 1) - 1) * qBinom q m (j + 1)) * qFalling q s +
                qBinom q m j ^ 2 * (qFalling q s * (q ^ (s + 1) - 1)) := by
                  rw [hpow, ← habs0]
            _ = (q ^ (j + 1) * (q ^ (m + 1) - q ^ (j + 1)) +
                  2 * q ^ (j + 1) * (q ^ (j + 1) - 1)) *
                  (qBinom q m (j + 1) ^ 2 * qFalling q s) +
                qBinom q m j ^ 2 * (qFalling q s * (q ^ (s + 1) - 1)) := by ring
        rw [hlam, hw_succ, jDen, pow_succ q m, pow_succ q (j + 1)]
        ring

-- ============================================================================
-- Lemma L4: Catalytic Column Series `catColSeries` & Unit Series `catUnitSeries`
-- ============================================================================

theorem fishburnGF_eq_catColSeries_zero {R : Type*} [CommRing R] (q : R) :
    fishburnGF q = catColSeries q 0 := by
  ext d
  simp only [fishburnGF, catColSeries, PowerSeries.coeff_mk, catWeight_zero_right,
    fishburnTerm_eq_qFalling_mul_basisTerm, PowerSeries.coeff_C_mul]

theorem coeff_catColSeries_of_lt {R : Type*} [CommRing R] (q : R) {d k : ℕ} (h : d < k) :
    PowerSeries.coeff d (catColSeries q k) = 0 := by
  rw [catColSeries, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun n hn => ?_
  rw [Finset.mem_range] at hn
  rw [catWeight_of_gt q (by omega), zero_mul]

@[simp]
theorem coeff_catColSeries_self {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    PowerSeries.coeff k (catColSeries q k) = 1 := by
  rw [catColSeries, PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [catWeight_of_gt q hn, zero_mul]

@[simp]
theorem constantCoeff_catUnitSeries {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    PowerSeries.constantCoeff (catUnitSeries q k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, catUnitSeries, PowerSeries.coeff_mk,
    Nat.zero_add, coeff_catColSeries_self]

theorem catColSeries_eq_X_pow_mul_unit {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    catColSeries q k = PowerSeries.X ^ k * catUnitSeries q k := by
  ext d
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [catUnitSeries, PowerSeries.coeff_mk, Nat.sub_add_cancel h]
  · exact coeff_catColSeries_of_lt q (Nat.lt_of_not_ge h)

theorem fishburnGF_eq_catUnitSeries_zero {R : Type*} [CommRing R] (q : R) :
    fishburnGF q = catUnitSeries q 0 := by
  rw [fishburnGF_eq_catColSeries_zero, catColSeries_eq_X_pow_mul_unit, pow_zero, one_mul]

/-- Three-term recurrence on coefficients `[X^(d+1)] C_k(X)`. -/
theorem coeff_succ_catColSeries {R : Type*} [CommRing R] (q : R) (k d : ℕ) :
    PowerSeries.coeff (d + 1) (catColSeries q k) =
      (if k = 0 then 0 else PowerSeries.coeff d (catColSeries q (k - 1))) +
        jDen q k * PowerSeries.coeff d (catColSeries q k) +
        jLambda q k * PowerSeries.coeff d (catColSeries q (k + 1)) := by
  have hstep_coeff (m : ℕ) :
      PowerSeries.coeff (d + 1) (basisTerm q (m + 1)) =
        PowerSeries.coeff d (basisTerm q m) -
          (q ^ (m + 1) - 1) * PowerSeries.coeff d (basisTerm q (m + 1)) := by
    conv_lhs => rw [basisTerm_succ_shift]
    rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul]
  have hlhs :
      PowerSeries.coeff (d + 1) (catColSeries q k) =
        ∑ m ∈ Finset.range (d + 1),
          (catWeight q (m + 1) k - (q ^ m - 1) * catWeight q m k) *
            PowerSeries.coeff d (basisTerm q m) := by
    rw [catColSeries, PowerSeries.coeff_mk, Finset.sum_range_succ']
    have h0 : catWeight q 0 k * PowerSeries.coeff (d + 1) (basisTerm q 0) = 0 := by
      simp [PowerSeries.coeff_one]
    rw [h0, add_zero]
    simp_rw [hstep_coeff, mul_sub, Finset.sum_sub_distrib]
    have hshift :
        ∑ x ∈ Finset.range (d + 1),
            catWeight q (x + 1) k * ((q ^ (x + 1) - 1) * PowerSeries.coeff d (basisTerm q (x + 1))) =
          ∑ m ∈ Finset.range (d + 1),
            ((q ^ m - 1) * catWeight q m k) * PowerSeries.coeff d (basisTerm q m) := by
      conv_lhs => rw [Finset.sum_range_succ]
      rw [coeff_basisTerm_of_lt q (Nat.lt_succ_self d), mul_zero, mul_zero, add_zero]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, sub_self, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hshift, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hlhs]
  simp_rw [catWeight_step, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · split_ifs with hk0
      · simp
      · rw [catColSeries, PowerSeries.coeff_mk]
    · rw [catColSeries, PowerSeries.coeff_mk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
  · rw [catColSeries, PowerSeries.coeff_mk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

/-- Three-term formal power series recurrence for `catColSeries q k`. -/
theorem catColSeries_rec {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    catColSeries q k =
      (if k = 0 then 1 else PowerSeries.X * catColSeries q (k - 1)) +
        PowerSeries.C (jDen q k) * PowerSeries.X * catColSeries q k +
        PowerSeries.C (jLambda q k) * PowerSeries.X * catColSeries q (k + 1) := by
  ext (_ | d)
  · cases k with
    | zero => simp [catColSeries]
    | succ k => simp [coeff_catColSeries_of_lt q (Nat.zero_lt_succ k)]
  · rw [coeff_succ_catColSeries]
    simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    split_ifs with hk0
    · simp [PowerSeries.coeff_one]
    · simp

/-- Base unit-series J-fraction step at `k = 0`. -/
theorem catUnitSeries_rec_zero {R : Type*} [CommRing R] (q : R) :
    (1 - PowerSeries.C (jDen q 0) * PowerSeries.X) * catUnitSeries q 0 -
      PowerSeries.C (jLambda q 0) * PowerSeries.X ^ 2 * catUnitSeries q 1 = 1 := by
  have h0 := catColSeries_rec q 0
  simp only [↓reduceIte, catColSeries_eq_X_pow_mul_unit, pow_zero, Nat.zero_add,
    one_mul] at h0
  calc
    (1 - PowerSeries.C (jDen q 0) * PowerSeries.X) * catUnitSeries q 0 -
        PowerSeries.C (jLambda q 0) * PowerSeries.X ^ 2 * catUnitSeries q 1 =
      catUnitSeries q 0 -
        (PowerSeries.C (jDen q 0) * PowerSeries.X * catUnitSeries q 0 +
          PowerSeries.C (jLambda q 0) * PowerSeries.X ^ 2 * catUnitSeries q 1) := by
      ring
    _ = (1 + PowerSeries.C (jDen q 0) * PowerSeries.X * catUnitSeries q 0 +
          PowerSeries.C (jLambda q 0) * PowerSeries.X * (PowerSeries.X ^ 1 * catUnitSeries q 1)) -
        (PowerSeries.C (jDen q 0) * PowerSeries.X * catUnitSeries q 0 +
          PowerSeries.C (jLambda q 0) * PowerSeries.X ^ 2 * catUnitSeries q 1) := by
      conv_lhs => enter [1]; rw [h0]
    _ = 1 := by ring

/-- Inductive unit-series J-fraction step for `k + 1`. -/
theorem catUnitSeries_rec_succ {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    (1 - PowerSeries.C (jDen q (k + 1)) * PowerSeries.X) * catUnitSeries q (k + 1) -
      PowerSeries.C (jLambda q (k + 1)) * PowerSeries.X ^ 2 * catUnitSeries q (k + 2) =
        catUnitSeries q k := by
  apply PowerSeries.X_pow_mul_cancel (k := k + 1)
  have hk := catColSeries_rec q (k + 1)
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
    catColSeries_eq_X_pow_mul_unit] at hk
  calc
    PowerSeries.X ^ (k + 1) *
        ((1 - PowerSeries.C (jDen q (k + 1)) * PowerSeries.X) * catUnitSeries q (k + 1) -
          PowerSeries.C (jLambda q (k + 1)) * PowerSeries.X ^ 2 * catUnitSeries q (k + 2)) =
      PowerSeries.X ^ (k + 1) * catUnitSeries q (k + 1) -
        PowerSeries.C (jDen q (k + 1)) * PowerSeries.X *
          (PowerSeries.X ^ (k + 1) * catUnitSeries q (k + 1)) -
        PowerSeries.C (jLambda q (k + 1)) * PowerSeries.X *
          (PowerSeries.X ^ (k + 2) * catUnitSeries q (k + 2)) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ]
      ring
    _ = PowerSeries.X ^ (k + 1) * catUnitSeries q k := by
      conv_lhs => enter [1, 1]; rw [hk]
      rw [pow_succ]
      ring

/-- Unified unit-series J-fraction recurrence combining `k = 0` and `k + 1`. -/
theorem catUnitSeries_rec {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    (1 - PowerSeries.C (jDen q k) * PowerSeries.X) * catUnitSeries q k -
      PowerSeries.C (jLambda q k) * PowerSeries.X ^ 2 * catUnitSeries q (k + 1) =
        if k = 0 then 1 else catUnitSeries q (k - 1) := by
  cases k with
  | zero => exact catUnitSeries_rec_zero q
  | succ k => exact catUnitSeries_rec_succ q k

-- ============================================================================
-- Lemma L5: Zero-Division Unit Tail-Series Unfoldings (`CF1` and `CF2`)
-- ============================================================================

/-- J-fraction unit tail ratios `J_0 = ̃C_0 = F_q` and `J_{k+1} = ̃C_{k+1} * ̃C_k⁻¹`. -/
noncomputable def jTail {R : Type*} [CommRing R] (q : R) : ℕ → PowerSeries R
  | 0 => catUnitSeries q 0
  | k + 1 => catUnitSeries q (k + 1) * PowerSeries.invOfUnit (catUnitSeries q k) 1

@[simp]
theorem constantCoeff_jTail {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    PowerSeries.constantCoeff (jTail q k) = 1 := by
  cases k <;> simp [jTail]

theorem jTail_mul_eq_one {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    jTail q k *
      (1 - PowerSeries.C (jDen q k) * PowerSeries.X -
        PowerSeries.C (jLambda q k) * PowerSeries.X ^ 2 * jTail q (k + 1)) = 1 := by
  cases k with
  | zero =>
    have hu : catUnitSeries q 0 * PowerSeries.invOfUnit (catUnitSeries q 0) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    unfold jTail
    calc
      catUnitSeries q 0 *
          (1 - PowerSeries.C (jDen q 0) * PowerSeries.X -
            PowerSeries.C (jLambda q 0) * PowerSeries.X ^ 2 *
              (catUnitSeries q 1 * PowerSeries.invOfUnit (catUnitSeries q 0) 1)) =
        (1 - PowerSeries.C (jDen q 0) * PowerSeries.X) * catUnitSeries q 0 -
          PowerSeries.C (jLambda q 0) * PowerSeries.X ^ 2 * catUnitSeries q 1 *
            (catUnitSeries q 0 * PowerSeries.invOfUnit (catUnitSeries q 0) 1) := by ring
      _ = 1 := by rw [hu, mul_one, catUnitSeries_rec_zero]
  | succ k =>
    have huk : catUnitSeries q k * PowerSeries.invOfUnit (catUnitSeries q k) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hu' : catUnitSeries q (k + 1) * PowerSeries.invOfUnit (catUnitSeries q (k + 1)) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    unfold jTail
    calc
      catUnitSeries q (k + 1) * PowerSeries.invOfUnit (catUnitSeries q k) 1 *
          (1 - PowerSeries.C (jDen q (k + 1)) * PowerSeries.X -
            PowerSeries.C (jLambda q (k + 1)) * PowerSeries.X ^ 2 *
              (catUnitSeries q (k + 2) * PowerSeries.invOfUnit (catUnitSeries q (k + 1)) 1)) =
        ((1 - PowerSeries.C (jDen q (k + 1)) * PowerSeries.X) * catUnitSeries q (k + 1) -
          PowerSeries.C (jLambda q (k + 1)) * PowerSeries.X ^ 2 * catUnitSeries q (k + 2) *
            (catUnitSeries q (k + 1) * PowerSeries.invOfUnit (catUnitSeries q (k + 1)) 1)) *
          PowerSeries.invOfUnit (catUnitSeries q k) 1 := by ring
      _ = catUnitSeries q k * PowerSeries.invOfUnit (catUnitSeries q k) 1 := by
          rw [hu', mul_one, catUnitSeries_rec_succ]
      _ = 1 := huk

/-- Generic division-free parity unfolding from a J-fraction unit-tail sequence `J` into a
1-indexed S-fraction unit-tail sequence `sTail a J`. -/
noncomputable def sTail {R : Type*} [CommRing R] (a : ℕ → R) (J : ℕ → PowerSeries R) (m : ℕ) :
    PowerSeries R :=
  if m = 0 then 1
  else if m = 1 then J 0
  else if m % 2 = 0 then
    1 + PowerSeries.C (a m) * PowerSeries.X * J (m / 2)
  else
    let e := 1 + PowerSeries.C (a (m - 1)) * PowerSeries.X * J (m / 2)
    J (m / 2) * PowerSeries.invOfUnit e 1

theorem sTail_one {R : Type*} [CommRing R] (a : ℕ → R) (J : ℕ → PowerSeries R) :
    sTail a J 1 = J 0 := rfl

theorem sTail_two_mul_succ {R : Type*} [CommRing R] (a : ℕ → R) (J : ℕ → PowerSeries R) (k : ℕ) :
    sTail a J (2 * (k + 1)) = 1 + PowerSeries.C (a (2 * (k + 1))) * PowerSeries.X * J (k + 1) := by
  have h0 : 2 * (k + 1) ≠ 0 := by omega
  have h1 : 2 * (k + 1) ≠ 1 := by omega
  have h2 : 2 * (k + 1) % 2 = 0 := by omega
  have h3 : 2 * (k + 1) / 2 = k + 1 := by omega
  simp [sTail, h0, h1, h2, h3]

theorem sTail_two_mul_succ_add_one {R : Type*} [CommRing R] (a : ℕ → R) (J : ℕ → PowerSeries R)
    (k : ℕ) :
    sTail a J (2 * (k + 1) + 1) =
      J (k + 1) * PowerSeries.invOfUnit (sTail a J (2 * (k + 1))) 1 := by
  have h3 : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
  have h4 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
  rw [sTail_two_mul_succ]
  simp [sTail, h3, h4]

theorem sTail_unfold {R : Type*} [CommRing R] (a : ℕ → R) (J : ℕ → PowerSeries R)
    (hJ_const : ∀ k, PowerSeries.constantCoeff (J k) = 1)
    (hJ0 : J 0 * (1 - PowerSeries.C (a 1) * PowerSeries.X -
      PowerSeries.C (a 1 * a 2) * PowerSeries.X ^ 2 * J 1) = 1)
    (hJk : ∀ k, J (k + 1) *
      (1 - PowerSeries.C (a (2 * (k + 1)) + a (2 * (k + 1) + 1)) * PowerSeries.X -
        PowerSeries.C (a (2 * (k + 1) + 1) * a (2 * (k + 2))) *
          PowerSeries.X ^ 2 * J (k + 2)) = 1)
    (m : ℕ) (hm : 1 ≤ m) :
    PowerSeries.constantCoeff (sTail a J m) = 1 ∧
      sTail a J m =
        PowerSeries.invOfUnit (1 - PowerSeries.C (a m) * PowerSeries.X * sTail a J (m + 1)) 1 := by
  have hconst : PowerSeries.constantCoeff (sTail a J m) = 1 := by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · simpa [sTail] using hJ_const 0
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [sTail_two_mul_succ]
        simp
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [sTail_two_mul_succ_add_one]
        simp [hJ_const]
  refine ⟨hconst, ?_⟩
  have hm1_const : PowerSeries.constantCoeff
      (1 - PowerSeries.C (a m) * PowerSeries.X * sTail a J (m + 1)) = 1 := by
    simp
  refine eq_invOfUnit_of_mul_eq_one hm1_const ?_
  rcases eq_or_lt_of_le hm with rfl | hgt
  · rw [sTail_one, show (1 + 1 : ℕ) = 2 * (0 + 1) from rfl, sTail_two_mul_succ]
    calc
      J 0 * (1 - PowerSeries.C (a 1) * PowerSeries.X *
          (1 + PowerSeries.C (a 2) * PowerSeries.X * J 1)) =
        J 0 * (1 - PowerSeries.C (a 1) * PowerSeries.X -
          PowerSeries.C (a 1 * a 2) * PowerSeries.X ^ 2 * J 1) := by
        simp only [map_mul]; ring
      _ = 1 := hJ0
  · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have he_inv :
          sTail a J (2 * (k' + 1)) * PowerSeries.invOfUnit (sTail a J (2 * (k' + 1))) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (by simp [sTail_two_mul_succ])
      rw [sTail_two_mul_succ_add_one]
      calc
        sTail a J (2 * (k' + 1)) *
            (1 - PowerSeries.C (a (2 * (k' + 1))) * PowerSeries.X *
              (J (k' + 1) * PowerSeries.invOfUnit (sTail a J (2 * (k' + 1))) 1)) =
          sTail a J (2 * (k' + 1)) -
            PowerSeries.C (a (2 * (k' + 1))) * PowerSeries.X * J (k' + 1) *
              (sTail a J (2 * (k' + 1)) *
                PowerSeries.invOfUnit (sTail a J (2 * (k' + 1))) 1) := by ring
        _ = 1 := by rw [he_inv, mul_one, sTail_two_mul_succ]; ring
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have he_inv :
          sTail a J (2 * (k' + 1)) * PowerSeries.invOfUnit (sTail a J (2 * (k' + 1))) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1 (by simp [sTail_two_mul_succ])
      rw [sTail_two_mul_succ_add_one,
        show 2 * (k' + 1) + 1 + 1 = 2 * (k' + 2) by omega, sTail_two_mul_succ a J (k' + 1)]
      calc
        J (k' + 1) * PowerSeries.invOfUnit (sTail a J (2 * (k' + 1))) 1 *
            (1 - PowerSeries.C (a (2 * (k' + 1) + 1)) * PowerSeries.X *
              (1 + PowerSeries.C (a (2 * (k' + 2))) * PowerSeries.X * J (k' + 2))) =
          (J (k' + 1) *
              (1 - PowerSeries.C (a (2 * (k' + 1)) + a (2 * (k' + 1) + 1)) * PowerSeries.X -
                PowerSeries.C (a (2 * (k' + 1) + 1) * a (2 * (k' + 2))) *
                  PowerSeries.X ^ 2 * J (k' + 2)) +
            PowerSeries.C (a (2 * (k' + 1))) * PowerSeries.X * J (k' + 1)) *
            PowerSeries.invOfUnit (sTail a J (2 * (k' + 1))) 1 := by
          simp only [map_add, map_mul]; ring
        _ = sTail a J (2 * (k' + 1)) * PowerSeries.invOfUnit (sTail a J (2 * (k' + 1))) 1 := by
          rw [hJk k', ← sTail_two_mul_succ a J k']
        _ = 1 := he_inv

/-- `CF1` unit tail series `G_m(X)` (`m ≥ 1`) over any `CommRing R`. -/
noncomputable def cf1Tail {R : Type*} [CommRing R] (q : R) : ℕ → PowerSeries R :=
  sTail (cf1Coeff q) (jTail q)

theorem cf1Tail_spec {R : Type*} [CommRing R] (q : R) :
    cf1Tail q 1 = fishburnGF q ∧
      ∀ m : ℕ, 1 ≤ m →
        PowerSeries.constantCoeff (cf1Tail q m) = 1 ∧
          cf1Tail q m = PowerSeries.invOfUnit
            (1 - PowerSeries.C (cf1Coeff q m) * PowerSeries.X * cf1Tail q (m + 1)) 1 := by
  refine ⟨(fishburnGF_eq_catUnitSeries_zero q).symm, fun m hm => ?_⟩
  refine sTail_unfold (cf1Coeff q) (jTail q) (constantCoeff_jTail q) ?_ ?_ m hm
  · simpa [jDen_zero, jLambda] using jTail_mul_eq_one q 0
  · intro k
    simpa [jDen_succ, jLambda] using jTail_mul_eq_one q (k + 1)

/-- Shifted J-fraction unit tails `̃J_k(X) = G_{2k+1}(X) * G_{2k+2}(X)` for `CF2`. -/
noncomputable def jTildeTail {R : Type*} [CommRing R] (q : R) (k : ℕ) : PowerSeries R :=
  cf1Tail q (2 * k + 1) * cf1Tail q (2 * k + 2)

theorem cf1Tail_mul_one_sub {R : Type*} [CommRing R] (q : R) (m : ℕ) (hm : 1 ≤ m) :
    cf1Tail q m * (1 - PowerSeries.C (cf1Coeff q m) * PowerSeries.X * cf1Tail q (m + 1)) = 1 := by
  have h := ((cf1Tail_spec q).2 m hm).2
  conv_lhs => enter [1]; rw [h]
  exact PowerSeries.invOfUnit_mul _ 1 (by simp)

theorem cf1_cf2_sum_one {R : Type*} [CommRing R] (q : R) :
    cf1Coeff q 1 + cf1Coeff q 2 = cf2Coeff q 1 := by
  rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, show (2 : ℕ) = 2 * (0 + 1) from rfl,
    cf1Coeff_odd, cf1Coeff_even, cf2Coeff_odd]
  ring

theorem cf1_cf2_prod {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf1Coeff q (2 * (k + 1)) * cf1Coeff q (2 * (k + 1) + 1) =
      cf2Coeff q (2 * k + 1) * cf2Coeff q (2 * (k + 1)) := by
  rw [cf1Coeff_even, cf1Coeff_odd, cf2Coeff_odd, cf2Coeff_even]
  simp only [pow_succ]
  ring

theorem cf1_cf2_sum_succ {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf1Coeff q (2 * (k + 1) + 1) + cf1Coeff q (2 * (k + 2)) =
      cf2Coeff q (2 * (k + 1)) + cf2Coeff q (2 * (k + 1) + 1) := by
  rw [cf1Coeff_odd, cf1Coeff_even, cf2Coeff_even, cf2Coeff_odd]
  simp only [pow_succ]
  ring

theorem jTildeTail_mul_eq_one {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    jTildeTail q k *
      (1 - PowerSeries.C (cf1Coeff q (2 * k + 1) + cf1Coeff q (2 * (k + 1))) * PowerSeries.X -
        PowerSeries.C (cf1Coeff q (2 * (k + 1)) * cf1Coeff q (2 * (k + 1) + 1)) *
          PowerSeries.X ^ 2 * jTildeTail q (k + 1)) = 1 := by
  have h1 := cf1Tail_mul_one_sub q (2 * k + 1) (by omega)
  have h2 := cf1Tail_mul_one_sub q (2 * (k + 1)) (by omega)
  have h3 := cf1Tail_mul_one_sub q (2 * (k + 1) + 1) (by omega)
  have h3_shift : cf1Tail q (2 * (k + 1) + 1) =
      1 + PowerSeries.C (cf1Coeff q (2 * (k + 1) + 1)) * PowerSeries.X *
        (cf1Tail q (2 * (k + 1) + 1) * cf1Tail q (2 * (k + 1) + 2)) := by
    calc
      cf1Tail q (2 * (k + 1) + 1) =
          cf1Tail q (2 * (k + 1) + 1) *
            (1 - PowerSeries.C (cf1Coeff q (2 * (k + 1) + 1)) * PowerSeries.X *
              cf1Tail q (2 * (k + 1) + 2)) +
          PowerSeries.C (cf1Coeff q (2 * (k + 1) + 1)) * PowerSeries.X *
            (cf1Tail q (2 * (k + 1) + 1) * cf1Tail q (2 * (k + 1) + 2)) := by ring
      _ = 1 + PowerSeries.C (cf1Coeff q (2 * (k + 1) + 1)) * PowerSeries.X *
            (cf1Tail q (2 * (k + 1) + 1) * cf1Tail q (2 * (k + 1) + 2)) := by rw [h3]
  unfold jTildeTail
  calc
    cf1Tail q (2 * k + 1) * cf1Tail q (2 * k + 2) *
        (1 - PowerSeries.C (cf1Coeff q (2 * k + 1) + cf1Coeff q (2 * (k + 1))) * PowerSeries.X -
          PowerSeries.C (cf1Coeff q (2 * (k + 1)) * cf1Coeff q (2 * (k + 1) + 1)) *
            PowerSeries.X ^ 2 * (cf1Tail q (2 * (k + 1) + 1) * cf1Tail q (2 * (k + 1) + 2))) =
      cf1Tail q (2 * k + 1) *
        (cf1Tail q (2 * (k + 1)) *
          (1 - PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X *
            (1 + PowerSeries.C (cf1Coeff q (2 * (k + 1) + 1)) * PowerSeries.X *
              (cf1Tail q (2 * (k + 1) + 1) * cf1Tail q (2 * (k + 1) + 2)))) -
          PowerSeries.C (cf1Coeff q (2 * k + 1)) * PowerSeries.X *
            cf1Tail q (2 * (k + 1))) := by
        simp only [map_add, map_mul, show 2 * k + 2 = 2 * (k + 1) by omega]; ring
    _ = cf1Tail q (2 * k + 1) *
          (cf1Tail q (2 * (k + 1)) *
            (1 - PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X *
              cf1Tail q (2 * (k + 1) + 1)) -
            PowerSeries.C (cf1Coeff q (2 * k + 1)) * PowerSeries.X *
              cf1Tail q (2 * (k + 1))) := by
        rw [← h3_shift]
    _ = cf1Tail q (2 * k + 1) *
          (1 - PowerSeries.C (cf1Coeff q (2 * k + 1)) * PowerSeries.X *
            cf1Tail q (2 * k + 1 + 1)) := by
        rw [h2, show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    _ = 1 := h1

/-- `CF2` unit tail series `D_m(X)` (`m ≥ 1`) over any `CommRing R`. -/
noncomputable def cf2Tail {R : Type*} [CommRing R] (q : R) : ℕ → PowerSeries R :=
  sTail (cf2Coeff q) (jTildeTail q)

theorem cf2Tail_spec {R : Type*} [CommRing R] (q : R) :
    fishburnGF q = 1 + PowerSeries.C (cf2Coeff q 0) * PowerSeries.X * cf2Tail q 1 ∧
      ∀ m : ℕ, 1 ≤ m →
        PowerSeries.constantCoeff (cf2Tail q m) = 1 ∧
          cf2Tail q m = PowerSeries.invOfUnit
            (1 - PowerSeries.C (cf2Coeff q m) * PowerSeries.X * cf2Tail q (m + 1)) 1 := by
  have hhead : fishburnGF q =
      1 + PowerSeries.C (cf2Coeff q 0) * PowerSeries.X * cf2Tail q 1 := by
    have h1 := cf1Tail_mul_one_sub q 1 le_rfl
    have hG1 : cf1Tail q 1 = fishburnGF q := (cf1Tail_spec q).1
    have hc0 : cf2Coeff q 0 = cf1Coeff q 1 := by
      simpa [cf2Coeff_zero] using (cf1Coeff_odd q 0).symm
    rw [cf2Tail, sTail_one, jTildeTail, hc0, ← hG1]
    calc
      cf1Tail q 1 =
          cf1Tail q 1 * (1 - PowerSeries.C (cf1Coeff q 1) * PowerSeries.X * cf1Tail q 2) +
            PowerSeries.C (cf1Coeff q 1) * PowerSeries.X * (cf1Tail q 1 * cf1Tail q 2) := by ring
      _ = 1 + PowerSeries.C (cf1Coeff q 1) * PowerSeries.X *
            (cf1Tail q 1 * cf1Tail q (2 * 0 + 2)) := by rw [h1]
  refine ⟨hhead, fun m hm => ?_⟩
  have hJT_const (k : ℕ) : PowerSeries.constantCoeff (jTildeTail q k) = 1 := by
    rw [jTildeTail, map_mul, ((cf1Tail_spec q).2 (2 * k + 1) (by omega)).1,
      ((cf1Tail_spec q).2 (2 * k + 2) (by omega)).1, mul_one]
  refine sTail_unfold (cf2Coeff q) (jTildeTail q) hJT_const ?_ ?_ m hm
  · have h0 := jTildeTail_mul_eq_one q 0
    simpa [cf1_cf2_sum_one, cf1_cf2_prod q 0] using h0
  · intro k
    have hk := jTildeTail_mul_eq_one q (k + 1)
    simpa [cf1_cf2_sum_succ q k, cf1_cf2_prod q (k + 1)] using hk

end OeisA289315
