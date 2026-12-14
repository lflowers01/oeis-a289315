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

public import OeisA289315.Catalytic
import Mathlib.Tactic.Ring

/-!
# Continuant Bridges, `CF1 = CF2` Odd Contraction, Exact `X^m`-Adic Rates & Boundary Locks (Lemmas L6–L8)

Establishes:
* **Lemma L6**: Literal nested-truncation evaluation equals `P_{n+1} * Q_{n+1}⁻¹` with unit
  denominators `(cf1ConvQ q m).coeff 0 = (cf2ConvQ q m).coeff 0 = 1`.
* **Lemma L7**: Coupled continuant invariant proving `(cf1ConvP, cf1ConvQ)` and `(cf2ConvP, cf2ConvQ)`
  agree at all odd indices `2 * k + 1` (and `cf1TruncEval q (2 * k) = cf2TruncEval q (2 * k)`).
* **Lemma L8**: Exact formal remainder formulas for `CF1` and `CF2`, degree-`m` coefficient and
  order lower bound, coefficient stabilization for `d ≤ n`, `WithPiTopology` `Tendsto`, and
  concrete OEIS/degenerate boundary evaluations (`q = 2, 3, 4, 1, 0, -1`).
-/

@[expose] public section

namespace OeisA289315

open scoped Polynomial PowerSeries.WithPiTopology

@[simp]
theorem coe_sub_ps {R : Type*} [CommRing R] (p r : R[X]) :
    ((p - r : R[X]) : PowerSeries R) = (p : PowerSeries R) - (r : PowerSeries R) :=
  (Polynomial.coeToPowerSeries.ringHom (R := R)).map_sub p r

@[simp]
theorem invOfUnit_one_eq_one {R : Type*} [CommRing R] :
    PowerSeries.invOfUnit (1 : PowerSeries R) 1 = 1 := by
  simpa using PowerSeries.mul_invOfUnit (1 : PowerSeries R) 1 (by simp)

-- ============================================================================
-- Lemma L6: General Continuant Shift/Linearity & Nested-Truncation Bridge
-- ============================================================================

/-- General two-step subtractive S-fraction continuant sequence starting from `(p0, p1)` at index `k`. -/
noncomputable def genConv {R : Type*} [CommRing R] (c : ℕ → R) (p0 p1 : R[X]) : ℕ → ℕ → R[X]
  | _, 0 => p0
  | _, 1 => p1
  | k, n + 2 =>
    genConv c p0 p1 k (n + 1) - Polynomial.C (c (k + n)) * Polynomial.X * genConv c p0 p1 k n

theorem genConv_shift_pair {R : Type*} [CommRing R] (c : ℕ → R) (p0 p1 : R[X]) (k n : ℕ) :
    (genConv c p0 p1 k (n + 1) =
      genConv c p1 (p1 - Polynomial.C (c k) * Polynomial.X * p0) (k + 1) n) ∧
    (genConv c p0 p1 k (n + 2) =
      genConv c p1 (p1 - Polynomial.C (c k) * Polynomial.X * p0) (k + 1) (n + 1)) := by
  induction n with
  | zero => simp [genConv]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change genConv c p0 p1 k (n + 2) -
        Polynomial.C (c (k + (n + 1))) * Polynomial.X * genConv c p0 p1 k (n + 1) =
      genConv c p1 (p1 - Polynomial.C (c k) * Polynomial.X * p0) (k + 1) (n + 1) -
        Polynomial.C (c (k + 1 + n)) * Polynomial.X *
          genConv c p1 (p1 - Polynomial.C (c k) * Polynomial.X * p0) (k + 1) n
    rw [ih.2, ih.1, show k + (n + 1) = k + 1 + n by omega]

theorem genConv_shift {R : Type*} [CommRing R] (c : ℕ → R) (p0 p1 : R[X]) (k n : ℕ) :
    genConv c p0 p1 k (n + 1) =
      genConv c p1 (p1 - Polynomial.C (c k) * Polynomial.X * p0) (k + 1) n :=
  (genConv_shift_pair c p0 p1 k n).1

theorem genConv_linear_pair {R : Type*} [CommRing R] (c : ℕ → R) (p0 p1 : R[X]) (k n : ℕ) :
    (genConv c p0 p1 k n = p0 * genConv c 1 0 k n + p1 * genConv c 0 1 k n) ∧
    (genConv c p0 p1 k (n + 1) = p0 * genConv c 1 0 k (n + 1) + p1 * genConv c 0 1 k (n + 1)) := by
  induction n with
  | zero => simp [genConv]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [genConv, ih.2, ih.1]
    ring

theorem genConv_linear {R : Type*} [CommRing R] (c : ℕ → R) (p0 p1 : R[X]) (k n : ℕ) :
    genConv c p0 p1 k n = p0 * genConv c 1 0 k n + p1 * genConv c 0 1 k n :=
  (genConv_linear_pair c p0 p1 k n).1

theorem genConv_coeff_zero_one {R : Type*} [CommRing R] (c : ℕ → R) (k n : ℕ) :
    (genConv c 1 1 k n).coeff 0 = 1 := by
  suffices (genConv c 1 1 k n).coeff 0 = 1 ∧ (genConv c 1 1 k (n + 1)).coeff 0 = 1 from this.1
  induction n with
  | zero => simp [genConv]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [← Polynomial.constantCoeff_coe]
    simp only [genConv, coe_sub_ps, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
      map_sub, map_mul, PowerSeries.constantCoeff_X, mul_zero, zero_mul, sub_zero,
      Polynomial.constantCoeff_coe, ih.2]

theorem cf1ConvP_eq_genConv {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    cf1ConvP q m = genConv (cf1Coeff q) 0 1 1 m := by
  suffices cf1ConvP q m = genConv (cf1Coeff q) 0 1 1 m ∧
      cf1ConvP q (m + 1) = genConv (cf1Coeff q) 0 1 1 (m + 1) from this.1
  induction m with
  | zero => simp [cf1ConvP, genConv]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    simp only [cf1ConvP, genConv, ih.2, ih.1, Nat.add_comm 1 m]

theorem cf1ConvQ_eq_genConv {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    cf1ConvQ q m = genConv (cf1Coeff q) 1 1 1 m := by
  suffices cf1ConvQ q m = genConv (cf1Coeff q) 1 1 1 m ∧
      cf1ConvQ q (m + 1) = genConv (cf1Coeff q) 1 1 1 (m + 1) from this.1
  induction m with
  | zero => simp [cf1ConvQ, genConv]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    simp only [cf1ConvQ, genConv, ih.2, ih.1, Nat.add_comm 1 m]

theorem cf2ConvP_succ_eq_genConv {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    cf2ConvP q (n + 1) =
      genConv (cf2Coeff q) 1 (1 + Polynomial.C (cf2Coeff q 0) * Polynomial.X) 1 n := by
  suffices cf2ConvP q (n + 1) =
      genConv (cf2Coeff q) 1 (1 + Polynomial.C (cf2Coeff q 0) * Polynomial.X) 1 n ∧
    cf2ConvP q (n + 2) =
      genConv (cf2Coeff q) 1 (1 + Polynomial.C (cf2Coeff q 0) * Polynomial.X) 1 (n + 1) from this.1
  induction n with
  | zero => simp [cf2ConvP, genConv]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [cf2ConvP, genConv, ih.2, ih.1, Nat.add_comm 1 n]

theorem cf2ConvQ_succ_eq_genConv {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    cf2ConvQ q (n + 1) = genConv (cf2Coeff q) 1 1 1 n := by
  suffices cf2ConvQ q (n + 1) = genConv (cf2Coeff q) 1 1 1 n ∧
      cf2ConvQ q (n + 2) = genConv (cf2Coeff q) 1 1 1 (n + 1) from this.1
  induction n with
  | zero => simp [cf2ConvQ, genConv]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    simp only [cf2ConvQ, genConv, ih.2, ih.1, Nat.add_comm 1 n]

theorem sFracTailEval_eq_genConv {R : Type*} [CommRing R] (c : ℕ → R) (k n : ℕ) :
    sFracTailEval c k n =
      (genConv c 0 1 k (n + 1) : PowerSeries R) *
        PowerSeries.invOfUnit (genConv c 1 1 k (n + 1) : PowerSeries R) 1 := by
  induction n generalizing k with
  | zero =>
    simp [sFracTailEval, genConv]
  | succ n ih =>
    set P' := genConv c 0 1 (k + 1) (n + 1)
    set Q' := genConv c 1 1 (k + 1) (n + 1)
    have hQ'_const : PowerSeries.constantCoeff (Q' : PowerSeries R) = 1 := by
      rw [Polynomial.constantCoeff_coe]
      exact genConv_coeff_zero_one c (k + 1) (n + 1)
    have hQ'_inv : PowerSeries.invOfUnit (Q' : PowerSeries R) 1 * (Q' : PowerSeries R) = 1 :=
      PowerSeries.invOfUnit_mul _ 1 (by simpa using hQ'_const)
    have hP_new : genConv c 0 1 k (n + 2) = Q' := by
      rw [genConv_shift, mul_zero, sub_zero]
    have hQ_new : genConv c 1 1 k (n + 2) = Q' - Polynomial.C (c k) * Polynomial.X * P' := by
      dsimp only [P', Q']
      rw [genConv_shift, mul_one, genConv_linear, genConv_linear c 1 1 (k + 1) (n + 1)]
      ring
    have hQnew_const : PowerSeries.constantCoeff (genConv c 1 1 k (n + 2) : PowerSeries R) = 1 := by
      rw [Polynomial.constantCoeff_coe]
      exact genConv_coeff_zero_one c k (n + 2)
    have hQnew_inv :
        (genConv c 1 1 k (n + 2) : PowerSeries R) *
          PowerSeries.invOfUnit (genConv c 1 1 k (n + 2) : PowerSeries R) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simpa using hQnew_const)
    rw [sFracTailEval, ih (k + 1), hP_new]
    symm
    refine eq_invOfUnit_of_mul_eq_one (by simp) ?_
    calc
      (Q' : PowerSeries R) * PowerSeries.invOfUnit (genConv c 1 1 k (n + 2) : PowerSeries R) 1 *
          (1 - PowerSeries.C (c k) * PowerSeries.X *
            ((P' : PowerSeries R) * PowerSeries.invOfUnit (Q' : PowerSeries R) 1)) =
        ((Q' : PowerSeries R) - PowerSeries.C (c k) * PowerSeries.X * (P' : PowerSeries R) *
            (PowerSeries.invOfUnit (Q' : PowerSeries R) 1 * (Q' : PowerSeries R))) *
          PowerSeries.invOfUnit (genConv c 1 1 k (n + 2) : PowerSeries R) 1 := by ring
      _ = (genConv c 1 1 k (n + 2) : PowerSeries R) *
            PowerSeries.invOfUnit (genConv c 1 1 k (n + 2) : PowerSeries R) 1 := by
          rw [hQ'_inv, mul_one, hQ_new]
          simp
      _ = 1 := hQnew_inv

theorem cf1ConvQ_coeff_zero {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (cf1ConvQ q m).coeff 0 = 1 := by
  rw [cf1ConvQ_eq_genConv]
  exact genConv_coeff_zero_one (cf1Coeff q) 1 m

theorem cf2ConvQ_coeff_zero {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (cf2ConvQ q m).coeff 0 = 1 := by
  cases m with
  | zero => simp [cf2ConvQ]
  | succ n =>
    rw [cf2ConvQ_succ_eq_genConv]
    exact genConv_coeff_zero_one (cf2Coeff q) 1 n

theorem bala_continuant_eval_bridge_proof {R : Type*} [CommRing R] (q : R) :
    (∀ m : ℕ, (cf1ConvQ q m).coeff 0 = 1 ∧ (cf2ConvQ q m).coeff 0 = 1) ∧
      (∀ n : ℕ,
        cf1TruncEval q n =
          (cf1ConvP q (n + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (cf1ConvQ q (n + 1) : PowerSeries R) 1 ∧
        cf2TruncEval q n =
          (cf2ConvP q (n + 1) : PowerSeries R) *
            PowerSeries.invOfUnit (cf2ConvQ q (n + 1) : PowerSeries R) 1) := by
  refine ⟨fun m => ⟨cf1ConvQ_coeff_zero q m, cf2ConvQ_coeff_zero q m⟩, fun n => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [cf1TruncEval, cf1ConvP_eq_genConv, cf1ConvQ_eq_genConv]
    exact sFracTailEval_eq_genConv (cf1Coeff q) 1 n
  · cases n with
    | zero =>
      simp [cf2TruncEval, cf2ConvP, cf2ConvQ]
    | succ n =>
      have hP : cf2ConvP q (n + 2) =
          cf2ConvQ q (n + 2) +
            Polynomial.C (cf2Coeff q 0) * Polynomial.X *
              genConv (cf2Coeff q) 0 1 1 (n + 1) := by
        rw [cf2ConvP_succ_eq_genConv, cf2ConvQ_succ_eq_genConv,
          genConv_linear (cf2Coeff q) 1 (1 + Polynomial.C (cf2Coeff q 0) * Polynomial.X) 1 (n + 1),
          genConv_linear (cf2Coeff q) 1 1 1 (n + 1)]
        ring
      have hQ_inv :
          (cf2ConvQ q (n + 2) : PowerSeries R) *
            PowerSeries.invOfUnit (cf2ConvQ q (n + 2) : PowerSeries R) 1 = 1 :=
        PowerSeries.mul_invOfUnit _ 1
          (by simpa [Polynomial.constantCoeff_coe] using cf2ConvQ_coeff_zero q (n + 2))
      rw [cf2TruncEval, sFracTailEval_eq_genConv (cf2Coeff q) 1 n, hP,
        ← cf2ConvQ_succ_eq_genConv q (n + 1)]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      calc
        1 + PowerSeries.C (cf2Coeff q 0) * PowerSeries.X *
            ((genConv (cf2Coeff q) 0 1 1 (n + 1) : PowerSeries R) *
              PowerSeries.invOfUnit (cf2ConvQ q (n + 2) : PowerSeries R) 1) =
          (cf2ConvQ q (n + 2) : PowerSeries R) *
              PowerSeries.invOfUnit (cf2ConvQ q (n + 2) : PowerSeries R) 1 +
            PowerSeries.C (cf2Coeff q 0) * PowerSeries.X *
              (genConv (cf2Coeff q) 0 1 1 (n + 1) : PowerSeries R) *
              PowerSeries.invOfUnit (cf2ConvQ q (n + 2) : PowerSeries R) 1 := by
          rw [hQ_inv]; ring
        _ = _ := by ring

-- ============================================================================
-- Lemma L7: Coupled `CF1`/`CF2` Continuant Invariant & Odd Contraction
-- ============================================================================

/-- Coupled polynomial continuant invariant for `CF1` and `CF2`:
`X2_{2k+1} = X1_{2k+1}` and `X2_{2k+2} = X1_{2k+2} + (q^(k+1) - 1) X * X1_{2k+1}`. -/
theorem cf1_cf2_convP_invariant {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf2ConvP q (2 * k + 1) = cf1ConvP q (2 * k + 1) ∧
      cf2ConvP q (2 * k + 2) =
        cf1ConvP q (2 * k + 2) +
          Polynomial.C (q ^ (k + 1) - 1) * Polynomial.X * cf1ConvP q (2 * k + 1) := by
  induction k with
  | zero =>
    simp [cf1ConvP, cf2ConvP, cf2Coeff_zero]
  | succ k ih =>
    have hodd : cf2ConvP q (2 * (k + 1) + 1) = cf1ConvP q (2 * (k + 1) + 1) := by
      have hd_sub : cf2Coeff q (2 * k + 1) - (q ^ (k + 1) - 1) = cf1Coeff q (2 * (k + 1)) := by
        rw [cf2Coeff_odd, cf1Coeff_even]
        ring
      change cf2ConvP q (2 * k + 2) -
          Polynomial.C (cf2Coeff q (2 * k + 1)) * Polynomial.X * cf2ConvP q (2 * k + 1) =
        cf1ConvP q (2 * k + 2) -
          Polynomial.C (cf1Coeff q (2 * (k + 1))) * Polynomial.X * cf1ConvP q (2 * k + 1)
      rw [ih.2, ih.1, ← hd_sub]
      simp only [map_sub]
      ring
    refine ⟨hodd, ?_⟩
    have hc_sub : cf1Coeff q (2 * (k + 1) + 1) - cf2Coeff q (2 * (k + 1)) = q ^ (k + 2) - 1 := by
      rw [cf1Coeff_odd, cf2Coeff_even]
      ring
    have hd_mul : cf2Coeff q (2 * (k + 1)) * (q ^ (k + 1) - 1) =
        (q ^ (k + 2) - 1) * cf1Coeff q (2 * (k + 1)) := by
      rw [cf2Coeff_even, cf1Coeff_even]
      ring
    have hstep1 : cf1ConvP q (2 * k + 2) - Polynomial.C (cf1Coeff q (2 * (k + 1))) * Polynomial.X *
        cf1ConvP q (2 * k + 1) = cf1ConvP q (2 * (k + 1) + 1) := rfl
    change cf2ConvP q (2 * (k + 1) + 1) -
        Polynomial.C (cf2Coeff q (2 * (k + 1))) * Polynomial.X * cf2ConvP q (2 * k + 2) =
      (cf1ConvP q (2 * (k + 1) + 1) -
          Polynomial.C (cf1Coeff q (2 * (k + 1) + 1)) * Polynomial.X * cf1ConvP q (2 * k + 2)) +
        Polynomial.C (q ^ (k + 2) - 1) * Polynomial.X * cf1ConvP q (2 * (k + 1) + 1)
    rw [hodd, ih.2]
    calc
      cf1ConvP q (2 * (k + 1) + 1) -
          Polynomial.C (cf2Coeff q (2 * (k + 1))) * Polynomial.X *
            (cf1ConvP q (2 * k + 2) +
              Polynomial.C (q ^ (k + 1) - 1) * Polynomial.X * cf1ConvP q (2 * k + 1)) =
        (cf1ConvP q (2 * (k + 1) + 1) -
            Polynomial.C (cf1Coeff q (2 * (k + 1) + 1)) * Polynomial.X *
              cf1ConvP q (2 * k + 2)) +
          Polynomial.C (cf1Coeff q (2 * (k + 1) + 1) - cf2Coeff q (2 * (k + 1))) *
            Polynomial.X * cf1ConvP q (2 * k + 2) -
          Polynomial.C (cf2Coeff q (2 * (k + 1)) * (q ^ (k + 1) - 1)) *
            Polynomial.X ^ 2 * cf1ConvP q (2 * k + 1) := by
        simp only [map_sub, map_mul]
        ring
      _ = (cf1ConvP q (2 * (k + 1) + 1) -
            Polynomial.C (cf1Coeff q (2 * (k + 1) + 1)) * Polynomial.X *
              cf1ConvP q (2 * k + 2)) +
          Polynomial.C (q ^ (k + 2) - 1) * Polynomial.X *
            (cf1ConvP q (2 * k + 2) -
              Polynomial.C (cf1Coeff q (2 * (k + 1))) * Polynomial.X *
                cf1ConvP q (2 * k + 1)) := by
        rw [hc_sub, hd_mul]
        simp only [map_mul]
        ring
      _ = _ := by rw [hstep1]

theorem cf1_cf2_convQ_invariant {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf2ConvQ q (2 * k + 1) = cf1ConvQ q (2 * k + 1) ∧
      cf2ConvQ q (2 * k + 2) =
        cf1ConvQ q (2 * k + 2) +
          Polynomial.C (q ^ (k + 1) - 1) * Polynomial.X * cf1ConvQ q (2 * k + 1) := by
  induction k with
  | zero =>
    have hc1 : cf1Coeff q 1 = q - 1 := by simpa using cf1Coeff_odd q 0
    refine ⟨rfl, ?_⟩
    change (1 : R[X]) = (1 - Polynomial.C (cf1Coeff q 1) * Polynomial.X * 1) +
      Polynomial.C (q ^ 1 - 1) * Polynomial.X * 1
    rw [hc1, pow_one]
    ring
  | succ k ih =>
    have hodd : cf2ConvQ q (2 * (k + 1) + 1) = cf1ConvQ q (2 * (k + 1) + 1) := by
      have hd_sub : cf2Coeff q (2 * k + 1) - (q ^ (k + 1) - 1) = cf1Coeff q (2 * (k + 1)) := by
        rw [cf2Coeff_odd, cf1Coeff_even]
        ring
      change cf2ConvQ q (2 * k + 2) -
          Polynomial.C (cf2Coeff q (2 * k + 1)) * Polynomial.X * cf2ConvQ q (2 * k + 1) =
        cf1ConvQ q (2 * k + 2) -
          Polynomial.C (cf1Coeff q (2 * (k + 1))) * Polynomial.X * cf1ConvQ q (2 * k + 1)
      rw [ih.2, ih.1, ← hd_sub]
      simp only [map_sub]
      ring
    refine ⟨hodd, ?_⟩
    have hc_sub : cf1Coeff q (2 * (k + 1) + 1) - cf2Coeff q (2 * (k + 1)) = q ^ (k + 2) - 1 := by
      rw [cf1Coeff_odd, cf2Coeff_even]
      ring
    have hd_mul : cf2Coeff q (2 * (k + 1)) * (q ^ (k + 1) - 1) =
        (q ^ (k + 2) - 1) * cf1Coeff q (2 * (k + 1)) := by
      rw [cf2Coeff_even, cf1Coeff_even]
      ring
    have hstep1 : cf1ConvQ q (2 * k + 2) - Polynomial.C (cf1Coeff q (2 * (k + 1))) * Polynomial.X *
        cf1ConvQ q (2 * k + 1) = cf1ConvQ q (2 * (k + 1) + 1) := rfl
    change cf2ConvQ q (2 * (k + 1) + 1) -
        Polynomial.C (cf2Coeff q (2 * (k + 1))) * Polynomial.X * cf2ConvQ q (2 * k + 2) =
      (cf1ConvQ q (2 * (k + 1) + 1) -
          Polynomial.C (cf1Coeff q (2 * (k + 1) + 1)) * Polynomial.X * cf1ConvQ q (2 * k + 2)) +
        Polynomial.C (q ^ (k + 2) - 1) * Polynomial.X * cf1ConvQ q (2 * (k + 1) + 1)
    rw [hodd, ih.2]
    calc
      cf1ConvQ q (2 * (k + 1) + 1) -
          Polynomial.C (cf2Coeff q (2 * (k + 1))) * Polynomial.X *
            (cf1ConvQ q (2 * k + 2) +
              Polynomial.C (q ^ (k + 1) - 1) * Polynomial.X * cf1ConvQ q (2 * k + 1)) =
        (cf1ConvQ q (2 * (k + 1) + 1) -
            Polynomial.C (cf1Coeff q (2 * (k + 1) + 1)) * Polynomial.X *
              cf1ConvQ q (2 * k + 2)) +
          Polynomial.C (cf1Coeff q (2 * (k + 1) + 1) - cf2Coeff q (2 * (k + 1))) *
            Polynomial.X * cf1ConvQ q (2 * k + 2) -
          Polynomial.C (cf2Coeff q (2 * (k + 1)) * (q ^ (k + 1) - 1)) *
            Polynomial.X ^ 2 * cf1ConvQ q (2 * k + 1) := by
        simp only [map_sub, map_mul]
        ring
      _ = (cf1ConvQ q (2 * (k + 1) + 1) -
            Polynomial.C (cf1Coeff q (2 * (k + 1) + 1)) * Polynomial.X *
              cf1ConvQ q (2 * k + 2)) +
          Polynomial.C (q ^ (k + 2) - 1) * Polynomial.X *
            (cf1ConvQ q (2 * k + 2) -
              Polynomial.C (cf1Coeff q (2 * (k + 1))) * Polynomial.X *
                cf1ConvQ q (2 * k + 1)) := by
        rw [hc_sub, hd_mul]
        simp only [map_mul]
        ring
      _ = _ := by rw [hstep1]

theorem bala_cf1_cf2_contraction_eq_proof {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    cf1ConvP q (2 * k + 1) = cf2ConvP q (2 * k + 1) ∧
      cf1ConvQ q (2 * k + 1) = cf2ConvQ q (2 * k + 1) ∧
      cf1TruncEval q (2 * k) = cf2TruncEval q (2 * k) := by
  have hP := (cf1_cf2_convP_invariant q k).1.symm
  have hQ := (cf1_cf2_convQ_invariant q k).1.symm
  have hbr := (bala_continuant_eval_bridge_proof q).2 (2 * k)
  refine ⟨hP, hQ, ?_⟩
  rw [hbr.1, hbr.2, hP, hQ]

-- ============================================================================
-- Lemma L8: Exact `X^m`-Adic Remainder Rates & `WithPiTopology` Convergence
-- ============================================================================

/-- Simultaneous closed remainder formula for `CF1` at `2 * k` and `2 * k + 1`. -/
theorem cf1_remainder_pair {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    (fishburnGF q * (cf1ConvQ q (2 * k) : PowerSeries R) -
        (cf1ConvP q (2 * k) : PowerSeries R) =
      PowerSeries.C (∏ j ∈ Finset.range (2 * k), cf1Coeff q (j + 1)) *
        PowerSeries.X ^ (2 * k) * catUnitSeries q k) ∧
    (fishburnGF q * (cf1ConvQ q (2 * k + 1) : PowerSeries R) -
        (cf1ConvP q (2 * k + 1) : PowerSeries R) =
      PowerSeries.C (∏ j ∈ Finset.range (2 * k + 1), cf1Coeff q (j + 1)) *
        PowerSeries.X ^ (2 * k + 1) *
        (catUnitSeries q k +
          PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X * catUnitSeries q (k + 1))) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [cf1ConvP, cf1ConvQ, fishburnGF_eq_catUnitSeries_zero]
    · have hrec := catUnitSeries_rec_zero q
      rw [jDen_zero, jLambda] at hrec
      simp only [Nat.mul_zero, Nat.zero_add, Finset.range_one, Finset.prod_singleton,
        pow_one, cf1ConvP, cf1ConvQ, Polynomial.coe_one, mul_one,
        fishburnGF_eq_catUnitSeries_zero]
      calc
        catUnitSeries q 0 - 1 =
            catUnitSeries q 0 -
              ((1 - PowerSeries.C (cf1Coeff q 1) * PowerSeries.X) * catUnitSeries q 0 -
                PowerSeries.C (cf1Coeff q 1 * cf1Coeff q 2) * PowerSeries.X ^ 2 *
                  catUnitSeries q 1) := by rw [hrec]
        _ = PowerSeries.C (cf1Coeff q 1) * PowerSeries.X *
              (catUnitSeries q 0 +
                PowerSeries.C (cf1Coeff q 2) * PowerSeries.X * catUnitSeries q 1) := by
            simp only [map_mul]; ring
  | succ k ih =>
    have heven :
        fishburnGF q * (cf1ConvQ q (2 * (k + 1)) : PowerSeries R) -
            (cf1ConvP q (2 * (k + 1)) : PowerSeries R) =
          PowerSeries.C (∏ j ∈ Finset.range (2 * (k + 1)), cf1Coeff q (j + 1)) *
            PowerSeries.X ^ (2 * (k + 1)) * catUnitSeries q (k + 1) := by
      have hlin :
          fishburnGF q * (cf1ConvQ q (2 * (k + 1)) : PowerSeries R) -
              (cf1ConvP q (2 * (k + 1)) : PowerSeries R) =
            (fishburnGF q * (cf1ConvQ q (2 * k + 1) : PowerSeries R) -
                (cf1ConvP q (2 * k + 1) : PowerSeries R)) -
              PowerSeries.C (cf1Coeff q (2 * k + 1)) * PowerSeries.X *
                (fishburnGF q * (cf1ConvQ q (2 * k) : PowerSeries R) -
                  (cf1ConvP q (2 * k) : PowerSeries R)) := by
        rw [show 2 * (k + 1) = (2 * k) + 2 by omega, cf1ConvP, cf1ConvQ]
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
        fishburnGF q * (cf1ConvQ q (2 * (k + 1) + 1) : PowerSeries R) -
            (cf1ConvP q (2 * (k + 1) + 1) : PowerSeries R) =
          (fishburnGF q * (cf1ConvQ q (2 * (k + 1)) : PowerSeries R) -
              (cf1ConvP q (2 * (k + 1)) : PowerSeries R)) -
            PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X *
              (fishburnGF q * (cf1ConvQ q (2 * k + 1) : PowerSeries R) -
                (cf1ConvP q (2 * k + 1) : PowerSeries R)) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, cf1ConvP, cf1ConvQ]
      simp only [coe_sub_ps, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
        show (2 * k + 1) + 1 = 2 * (k + 1) by omega]
      ring
    have hrec := catUnitSeries_rec_succ q k
    rw [jDen_succ, jLambda] at hrec
    have hstep_unit :
        (1 - PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X) * catUnitSeries q (k + 1) -
            catUnitSeries q k =
          PowerSeries.C (cf1Coeff q (2 * (k + 1) + 1)) * PowerSeries.X *
            (catUnitSeries q (k + 1) +
              PowerSeries.C (cf1Coeff q (2 * (k + 2))) * PowerSeries.X *
                catUnitSeries q (k + 2)) := by
      calc
        (1 - PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X) *
            catUnitSeries q (k + 1) - catUnitSeries q k =
          (1 - PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X) *
              catUnitSeries q (k + 1) -
            ((1 - PowerSeries.C (cf1Coeff q (2 * (k + 1)) + cf1Coeff q (2 * (k + 1) + 1)) *
                PowerSeries.X) * catUnitSeries q (k + 1) -
              PowerSeries.C (cf1Coeff q (2 * (k + 1) + 1) * cf1Coeff q (2 * (k + 2))) *
                PowerSeries.X ^ 2 * catUnitSeries q (k + 2)) := by rw [hrec]
        _ = _ := by simp only [map_add, map_mul]; ring
    rw [hlin2, heven, ih.2,
      Finset.prod_range_succ _ (2 * (k + 1)),
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.prod_range_succ _ (2 * k + 1),
      show (2 * k + 1) + 1 = 2 * (k + 1) by omega]
    calc
      PowerSeries.C ((∏ x ∈ Finset.range (2 * k + 1), cf1Coeff q (x + 1)) *
            cf1Coeff q (2 * (k + 1))) *
          PowerSeries.X ^ (2 * (k + 1)) * catUnitSeries q (k + 1) -
        PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X *
          (PowerSeries.C (∏ j ∈ Finset.range (2 * k + 1), cf1Coeff q (j + 1)) *
            PowerSeries.X ^ (2 * k + 1) *
            (catUnitSeries q k +
              PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X *
                catUnitSeries q (k + 1))) =
        PowerSeries.C (∏ x ∈ Finset.range (2 * k + 1), cf1Coeff q (x + 1)) *
          PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X ^ (2 * (k + 1)) *
          ((1 - PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X) *
              catUnitSeries q (k + 1) -
            catUnitSeries q k) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]
        simp only [map_mul]
        ring
      _ = _ := by
        rw [hstep_unit, pow_succ]
        simp only [map_mul]
        ring

/-- Helper extracting `(m : ℕ∞) ≤ order rem`, vanishing below `m`, and `[X^m] rem = a`
whenever `rem = X^m * u` with `constantCoeff u = a`. -/
theorem order_and_coeff_of_eq_X_pow_mul {R : Type*} [CommRing R] {rem u : PowerSeries R}
    (m : ℕ) (a : R) (hrem : rem = PowerSeries.X ^ m * u)
    (hu : PowerSeries.constantCoeff u = a) :
    (m : ℕ∞) ≤ PowerSeries.order rem ∧
      (∀ d < m, PowerSeries.coeff d rem = 0) ∧
      PowerSeries.coeff m rem = a := by
  have hlt : ∀ d < m, PowerSeries.coeff d rem = 0 := by
    intro d hd
    rw [hrem, PowerSeries.coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr hd)]
  refine ⟨PowerSeries.nat_le_order rem m hlt, hlt, ?_⟩
  rw [hrem, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hu]

theorem cf1_remainder_rate {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (m : ℕ∞) ≤ PowerSeries.order (fishburnGF q * (cf1ConvQ q m : PowerSeries R) -
        (cf1ConvP q m : PowerSeries R)) ∧
      (∀ d < m,
        PowerSeries.coeff d (fishburnGF q * (cf1ConvQ q m : PowerSeries R) -
          (cf1ConvP q m : PowerSeries R)) = 0) ∧
      PowerSeries.coeff m (fishburnGF q * (cf1ConvQ q m : PowerSeries R) -
          (cf1ConvP q m : PowerSeries R)) =
        ∏ j ∈ Finset.range m, cf1Coeff q (j + 1) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine order_and_coeff_of_eq_X_pow_mul (2 * k)
      (∏ j ∈ Finset.range (2 * k), cf1Coeff q (j + 1))
      (u := PowerSeries.C (∏ j ∈ Finset.range (2 * k), cf1Coeff q (j + 1)) * catUnitSeries q k)
      ?_ (by simp)
    rw [(cf1_remainder_pair q k).1]
    ring
  · refine order_and_coeff_of_eq_X_pow_mul (2 * k + 1)
      (∏ j ∈ Finset.range (2 * k + 1), cf1Coeff q (j + 1))
      (u := PowerSeries.C (∏ j ∈ Finset.range (2 * k + 1), cf1Coeff q (j + 1)) *
        (catUnitSeries q k +
          PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X * catUnitSeries q (k + 1)))
      ?_ (by simp)
    rw [(cf1_remainder_pair q k).2]
    ring

theorem prod_cf2Coeff_odd_eq_cf1Coeff {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    (∏ j ∈ Finset.range (2 * k + 1), cf2Coeff q j) =
      ∏ j ∈ Finset.range (2 * k + 1), cf1Coeff q (j + 1) := by
  induction k with
  | zero =>
    simpa [cf2Coeff_zero] using (cf1Coeff_odd q 0).symm
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
      Finset.prod_range_succ _ ((2 * k + 1) + 1), Finset.prod_range_succ _ (2 * k + 1),
      Finset.prod_range_succ _ ((2 * k + 1) + 1), Finset.prod_range_succ _ (2 * k + 1),
      ih]
    have hp := (cf1_cf2_prod q k).symm
    rw [show (2 * k + 1) + 1 = 2 * (k + 1) by omega,
      show 2 * (k + 1) + 1 = 2 * (k + 1) + 1 from rfl]
    calc
      (∏ x ∈ Finset.range (2 * k + 1), cf1Coeff q (x + 1)) *
          cf2Coeff q (2 * k + 1) * cf2Coeff q (2 * (k + 1)) =
        (∏ x ∈ Finset.range (2 * k + 1), cf1Coeff q (x + 1)) *
          (cf2Coeff q (2 * k + 1) * cf2Coeff q (2 * (k + 1))) := by ring
      _ = (∏ x ∈ Finset.range (2 * k + 1), cf1Coeff q (x + 1)) *
            (cf1Coeff q (2 * (k + 1)) * cf1Coeff q (2 * (k + 1) + 1)) := by rw [hp]
      _ = _ := by ring

theorem cf2_remainder_rate {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (m : ℕ∞) ≤ PowerSeries.order (fishburnGF q * (cf2ConvQ q m : PowerSeries R) -
        (cf2ConvP q m : PowerSeries R)) ∧
      (∀ d < m,
        PowerSeries.coeff d (fishburnGF q * (cf2ConvQ q m : PowerSeries R) -
          (cf2ConvP q m : PowerSeries R)) = 0) ∧
      PowerSeries.coeff m (fishburnGF q * (cf2ConvQ q m : PowerSeries R) -
          (cf2ConvP q m : PowerSeries R)) =
        ∏ j ∈ Finset.range m, cf2Coeff q j := by
  cases m with
  | zero =>
    refine order_and_coeff_of_eq_X_pow_mul 0 1 (u := catUnitSeries q 0) ?_ (by simp)
    simp [cf2ConvP, cf2ConvQ, fishburnGF_eq_catUnitSeries_zero]
  | succ m' =>
    rcases Nat.even_or_odd' m' with ⟨k, rfl | rfl⟩
    · rw [← (bala_cf1_cf2_contraction_eq_proof q k).1,
        ← (bala_cf1_cf2_contraction_eq_proof q k).2.1, prod_cf2Coeff_odd_eq_cf1Coeff]
      exact cf1_remainder_rate q (2 * k + 1)
    · show (2 * k + 2 : ℕ∞) ≤ PowerSeries.order (fishburnGF q * (cf2ConvQ q (2 * k + 2) : PowerSeries R) -
          (cf2ConvP q (2 * k + 2) : PowerSeries R)) ∧
        (∀ d < 2 * k + 2,
          PowerSeries.coeff d (fishburnGF q * (cf2ConvQ q (2 * k + 2) : PowerSeries R) -
            (cf2ConvP q (2 * k + 2) : PowerSeries R)) = 0) ∧
        PowerSeries.coeff (2 * k + 2) (fishburnGF q * (cf2ConvQ q (2 * k + 2) : PowerSeries R) -
            (cf2ConvP q (2 * k + 2) : PowerSeries R)) =
          ∏ j ∈ Finset.range (2 * k + 2), cf2Coeff q j
      have hrel :
          fishburnGF q * (cf2ConvQ q (2 * k + 2) : PowerSeries R) -
              (cf2ConvP q (2 * k + 2) : PowerSeries R) =
            (fishburnGF q * (cf1ConvQ q (2 * (k + 1)) : PowerSeries R) -
                (cf1ConvP q (2 * (k + 1)) : PowerSeries R)) +
              PowerSeries.C (q ^ (k + 1) - 1) * PowerSeries.X *
                (fishburnGF q * (cf1ConvQ q (2 * k + 1) : PowerSeries R) -
                  (cf1ConvP q (2 * k + 1) : PowerSeries R)) := by
        rw [(cf1_cf2_convP_invariant q k).2, (cf1_cf2_convQ_invariant q k).2,
          show 2 * k + 2 = 2 * (k + 1) by omega]
        simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
        ring
      set P_odd := ∏ j ∈ Finset.range (2 * k + 1), cf1Coeff q (j + 1)
      set u : PowerSeries R :=
        PowerSeries.C (P_odd * cf1Coeff q (2 * (k + 1))) * catUnitSeries q (k + 1) +
          PowerSeries.C ((q ^ (k + 1) - 1) * P_odd) *
            (catUnitSeries q k +
              PowerSeries.C (cf1Coeff q (2 * (k + 1))) * PowerSeries.X * catUnitSeries q (k + 1))
      have hfactor :
          fishburnGF q * (cf2ConvQ q (2 * k + 2) : PowerSeries R) -
              (cf2ConvP q (2 * k + 2) : PowerSeries R) =
            PowerSeries.X ^ (2 * k + 2) * u := by
        rw [hrel, (cf1_remainder_pair q (k + 1)).1, (cf1_remainder_pair q k).2]
        have hp1 :
            (∏ j ∈ Finset.range (2 * (k + 1)), cf1Coeff q (j + 1)) =
              P_odd * cf1Coeff q (2 * (k + 1)) := by
          simpa [P_odd, show (2 * k + 1) + 1 = 2 * (k + 1) by omega] using
            Finset.prod_range_succ (fun j => cf1Coeff q (j + 1)) (2 * k + 1)
        have hp0 : (∏ j ∈ Finset.range (2 * k + 1), cf1Coeff q (j + 1)) = P_odd := rfl
        dsimp only [u]
        rw [hp1, hp0, show 2 * (k + 1) = (2 * k + 1) + 1 from rfl,
          show 2 * k + 2 = (2 * k + 1) + 1 from rfl, pow_succ]
        simp only [map_mul]
        ring
      have hu0 : PowerSeries.constantCoeff u = ∏ j ∈ Finset.range (2 * k + 2), cf2Coeff q j := by
        have hc_add : cf1Coeff q (2 * (k + 1)) + (q ^ (k + 1) - 1) = cf2Coeff q (2 * k + 1) := by
          rw [cf1Coeff_even, cf2Coeff_odd]
          ring
        simp only [u, map_add, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
          constantCoeff_catUnitSeries, mul_zero, add_zero, mul_one]
        rw [show 2 * k + 2 = (2 * k + 1) + 1 from rfl, Finset.prod_range_succ,
          prod_cf2Coeff_odd_eq_cf1Coeff, ← hc_add]
        dsimp [P_odd]
        ring
      exact order_and_coeff_of_eq_X_pow_mul (2 * k + 2) _ hfactor hu0

theorem bala_cf1_parametric_proof {R : Type*} [CommRing R] (q : R) :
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
  ⟨⟨cf1Tail q, cf1Tail_spec q⟩, cf1_remainder_rate q⟩

theorem bala_cf2_parametric_proof {R : Type*} [CommRing R] (q : R) :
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
  ⟨⟨cf2Tail q, cf2Tail_spec q⟩, cf2_remainder_rate q⟩

/-- Universal coefficient stabilization `[X^d](cf1TruncEval q n) = [X^d](fishburnGF q)` and
`[X^d](cf2TruncEval q n) = [X^d](fishburnGF q)` for all `d ≤ n` over any `CommRing R`. -/
theorem coeff_truncEval_eq_of_le {R : Type*} [CommRing R] (q : R) (n d : ℕ) (hdn : d ≤ n) :
    PowerSeries.coeff d (cf1TruncEval q n) = PowerSeries.coeff d (fishburnGF q) ∧
      PowerSeries.coeff d (cf2TruncEval q n) = PowerSeries.coeff d (fishburnGF q) := by
  have hbr := bala_continuant_eval_bridge_proof q
  have hlt : d < n + 1 := Nat.lt_succ_of_le hdn
  have hmul_zero :
      ∀ (rem u : PowerSeries R), (∀ i < n + 1, PowerSeries.coeff i rem = 0) →
        PowerSeries.coeff d (rem * u) = 0 := by
    intro rem u hrem
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ij hij => ?_
    rw [Finset.mem_antidiagonal] at hij
    rw [hrem ij.1 (by omega), zero_mul]
  refine ⟨?_, ?_⟩
  · have hQ_inv :
        (cf1ConvQ q (n + 1) : PowerSeries R) *
          PowerSeries.invOfUnit (cf1ConvQ q (n + 1) : PowerSeries R) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1
        (by simpa [Polynomial.constantCoeff_coe] using (hbr.1 (n + 1)).1)
    have hdiff :
        fishburnGF q - cf1TruncEval q n =
          (fishburnGF q * (cf1ConvQ q (n + 1) : PowerSeries R) -
            (cf1ConvP q (n + 1) : PowerSeries R)) *
            PowerSeries.invOfUnit (cf1ConvQ q (n + 1) : PowerSeries R) 1 := by
      rw [(hbr.2 n).1]
      calc
        fishburnGF q -
            (cf1ConvP q (n + 1) : PowerSeries R) *
              PowerSeries.invOfUnit (cf1ConvQ q (n + 1) : PowerSeries R) 1 =
          fishburnGF q *
              ((cf1ConvQ q (n + 1) : PowerSeries R) *
                PowerSeries.invOfUnit (cf1ConvQ q (n + 1) : PowerSeries R) 1) -
            (cf1ConvP q (n + 1) : PowerSeries R) *
              PowerSeries.invOfUnit (cf1ConvQ q (n + 1) : PowerSeries R) 1 := by
          rw [hQ_inv, mul_one]
        _ = _ := by ring
    have hz : PowerSeries.coeff d (fishburnGF q - cf1TruncEval q n) = 0 := by
      rw [hdiff]
      exact hmul_zero _ _ (cf1_remainder_rate q (n + 1)).2.1
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm
  · have hQ_inv :
        (cf2ConvQ q (n + 1) : PowerSeries R) *
          PowerSeries.invOfUnit (cf2ConvQ q (n + 1) : PowerSeries R) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1
        (by simpa [Polynomial.constantCoeff_coe] using (hbr.1 (n + 1)).2)
    have hdiff :
        fishburnGF q - cf2TruncEval q n =
          (fishburnGF q * (cf2ConvQ q (n + 1) : PowerSeries R) -
            (cf2ConvP q (n + 1) : PowerSeries R)) *
            PowerSeries.invOfUnit (cf2ConvQ q (n + 1) : PowerSeries R) 1 := by
      rw [(hbr.2 n).2]
      calc
        fishburnGF q -
            (cf2ConvP q (n + 1) : PowerSeries R) *
              PowerSeries.invOfUnit (cf2ConvQ q (n + 1) : PowerSeries R) 1 =
          fishburnGF q *
              ((cf2ConvQ q (n + 1) : PowerSeries R) *
                PowerSeries.invOfUnit (cf2ConvQ q (n + 1) : PowerSeries R) 1) -
            (cf2ConvP q (n + 1) : PowerSeries R) *
              PowerSeries.invOfUnit (cf2ConvQ q (n + 1) : PowerSeries R) 1 := by
          rw [hQ_inv, mul_one]
        _ = _ := by ring
    have hz : PowerSeries.coeff d (fishburnGF q - cf2TruncEval q n) = 0 := by
      rw [hdiff]
      exact hmul_zero _ _ (cf2_remainder_rate q (n + 1)).2.1
    rw [map_sub, sub_eq_zero] at hz
    exact hz.symm

theorem bala_cf1_cf2_tendsto_proof {R : Type*} [CommRing R] [TopologicalSpace R] (q : R) :
    Filter.Tendsto (cf1TruncEval q) Filter.atTop (nhds (fishburnGF q)) ∧
      Filter.Tendsto (cf2TruncEval q) Filter.atTop (nhds (fishburnGF q)) := by
  refine ⟨?_, ?_⟩ <;> rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] <;> intro d
  · exact tendsto_atTop_of_eventually_const fun n (hdn : d ≤ n) =>
      (coeff_truncEval_eq_of_le q n d hdn).1
  · exact tendsto_atTop_of_eventually_const fun n (hdn : d ≤ n) =>
      (coeff_truncEval_eq_of_le q n d hdn).2

theorem bala_oeis_a005321_a289314_a289315_proof :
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
  ⟨fun q _ => ⟨(bala_cf1_cf2_tendsto_proof q).1, (bala_cf1_cf2_tendsto_proof q).2,
      fun n d hdn => coeff_truncEval_eq_of_le q n d hdn⟩,
    (bala_cf1_cf2_tendsto_proof (4 : ℤ)).1, (bala_cf1_cf2_tendsto_proof (4 : ℤ)).2,
    (bala_cf1_cf2_tendsto_proof (3 : ℤ)).1, (bala_cf1_cf2_tendsto_proof (3 : ℤ)).2,
    (bala_cf1_cf2_tendsto_proof (2 : ℤ)).1, (bala_cf1_cf2_tendsto_proof (2 : ℤ)).2⟩

-- ============================================================================
-- Computable Rogers–Stieltjes Table & OEIS / Boundary Locks
-- ============================================================================

/-- Computable Rogers–Stieltjes catalytic array `R_{d, k}(q) = [X^d] C_k(X)` over `R`. -/
def catTable {R : Type*} [CommRing R] (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, k =>
    (if k = 0 then 0 else catTable q d (k - 1)) +
      jDen q k * catTable q d k + jLambda q k * catTable q d (k + 1)

theorem coeff_catColSeries_eq_catTable {R : Type*} [CommRing R] (q : R) (d k : ℕ) :
    PowerSeries.coeff d (catColSeries q k) = catTable q d k := by
  induction d generalizing k with
  | zero =>
    cases k with
    | zero => exact coeff_catColSeries_self q 0
    | succ k => exact coeff_catColSeries_of_lt q (Nat.zero_lt_succ k)
  | succ d ih =>
    rw [coeff_succ_catColSeries, catTable, ih, ih]
    split_ifs with hk0 <;> simp [ih]

theorem coeff_fishburnGF_eq_catTable {R : Type*} [CommRing R] (q : R) (d : ℕ) :
    PowerSeries.coeff d (fishburnGF q) = catTable q d 0 := by
  rw [fishburnGF_eq_catColSeries_zero, coeff_catColSeries_eq_catTable]

theorem fishburnSeq_eq_catTable (q : ℤ) (n : ℕ) : fishburnSeq q n = catTable q n 0 :=
  coeff_fishburnGF_eq_catTable q n

theorem fishburn_initial_values_and_boundary_locks_proof :
    (a005321 0 = 1 ∧ a005321 1 = 1 ∧ a005321 2 = 2 ∧ a005321 3 = 10 ∧
      a005321 4 = 122 ∧ a005321 5 = 3346) ∧
    (a289314 0 = 1 ∧ a289314 1 = 2 ∧ a289314 2 = 12 ∧ a289314 3 = 264 ∧
      a289314 4 = 19632 ∧ a289314 5 = 4606752) ∧
    (a289315 0 = 1 ∧ a289315 1 = 3 ∧ a289315 2 = 36 ∧ a289315 3 = 2052 ∧
      a289315 4 = 505764 ∧ a289315 5 = 511718148) ∧
    fishburnGF (1 : ℤ) = 1 ∧
    fishburnGF (0 : ℤ) = 1 - PowerSeries.X ∧
    (1 - 2 * PowerSeries.X) * fishburnGF (-1 : ℤ) = 1 - 4 * PowerSeries.X := by
  have h1 : fishburnGF (1 : ℤ) = 1 := by
    have hr := catUnitSeries_rec_zero (1 : ℤ)
    have hb : jDen (1 : ℤ) 0 = 0 := by decide
    have hl : jLambda (1 : ℤ) 0 = 0 := by decide
    rw [hb, hl, ← fishburnGF_eq_catUnitSeries_zero] at hr
    simpa using hr
  have h0 : fishburnGF (0 : ℤ) = 1 - PowerSeries.X := by
    have hs := cf2Tail_spec (0 : ℤ)
    have hd0 : cf2Coeff (0 : ℤ) 0 = -1 := by decide
    have hd1 : cf2Coeff (0 : ℤ) 1 = 0 := by decide
    have hD1 : cf2Tail (0 : ℤ) 1 = 1 := by
      rw [(hs.2 1 le_rfl).2, hd1, map_zero, zero_mul, zero_mul, sub_zero]
      exact (one_mul _).symm.trans (PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp))
    rw [hs.1, hd0, hD1, map_neg, map_one]
    ring
  have hm1 : (1 - 2 * PowerSeries.X) * fishburnGF (-1 : ℤ) = 1 - 4 * PowerSeries.X := by
    have hs := cf1Tail_spec (-1 : ℤ)
    have hc1 : cf1Coeff (-1 : ℤ) 1 = -2 := by decide
    have hc2 : cf1Coeff (-1 : ℤ) 2 = 4 := by decide
    have hc3 : cf1Coeff (-1 : ℤ) 3 = 0 := by decide
    have hG3 : cf1Tail (-1 : ℤ) 3 = 1 := by
      rw [(hs.2 3 (by decide)).2, hc3, map_zero, zero_mul, zero_mul, sub_zero]
      exact (one_mul _).symm.trans (PowerSeries.mul_invOfUnit (1 : PowerSeries ℤ) 1 (by simp))
    have hG2 : cf1Tail (-1 : ℤ) 2 = PowerSeries.invOfUnit (1 - 4 * PowerSeries.X) 1 := by
      rw [(hs.2 2 (by decide)).2, hc2, hG3, mul_one]
      simp
    have hu4 :
        (1 - 4 * (PowerSeries.X : PowerSeries ℤ)) *
          PowerSeries.invOfUnit (1 - 4 * (PowerSeries.X : PowerSeries ℤ)) 1 = 1 :=
      PowerSeries.mul_invOfUnit _ 1 (by simp)
    have hmul1 := cf1Tail_mul_one_sub (-1 : ℤ) 1 le_rfl
    rw [hs.1, hc1, hG2, map_neg] at hmul1
    calc
      (1 - 2 * PowerSeries.X) * fishburnGF (-1 : ℤ) =
          fishburnGF (-1 : ℤ) *
            ((1 - 4 * PowerSeries.X) +
              2 * PowerSeries.X *
                ((1 - 4 * PowerSeries.X) *
                  PowerSeries.invOfUnit (1 - 4 * PowerSeries.X) 1)) := by
          rw [hu4]; ring
      _ = (1 - 4 * PowerSeries.X) *
            (fishburnGF (-1 : ℤ) *
              (1 - -PowerSeries.C (2 : ℤ) * PowerSeries.X *
                PowerSeries.invOfUnit (1 - 4 * PowerSeries.X) 1)) := by
          simp only [map_ofNat]; ring
      _ = 1 - 4 * PowerSeries.X := by rw [hmul1, mul_one]
  refine ⟨?_, ?_, ?_, h1, h0, hm1⟩
  · simp only [a005321, fishburnSeq_eq_catTable]; decide
  · simp only [a289314, fishburnSeq_eq_catTable]; decide
  · simp only [a289315, fishburnSeq_eq_catTable]; decide

end OeisA289315
