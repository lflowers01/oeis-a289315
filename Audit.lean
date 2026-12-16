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

public import Solution
public import OeisA289315.Convergents
public import OeisA289315.FourParam
public import OeisA289315.QMeixner

/-!
# Meaning, Non-Vacuity, Sign-Lock, and Axiom Inspection Audit for `OeisA289315`

In `namespace OeisA289315`, verifies:
1. Arithmetic sign lock (`+∏ c_j` vs `(-1)^m * ∏ c_j`) on concrete `q = 4, m = 1` witness
   (`OeisA289315.audit_cf1_sign_lock_q4_m1`).
2. Concrete OEIS partial-numerator sequences (`CF1` and `CF2`) at `q = 4` (`A289315`),
   `q = 3` (`A289314`), and `q = 2` (`A005321`).
3. Concrete Hankel determinant evaluations at `q = 4` for `m = 0, 1, 2, 3`.
4. Exported equality witness `OeisA289315.audit_fishburnSeq_eq_catTable` wrapping
   `OeisA289315.fishburnSeq_eq_catTable` (`OeisA289315/Convergents.lean`), identifying
   `fishburnSeq q n` with the computable Rogers–Stieltjes table entry `catTable q n 0`.
5. `#print axioms` commands reporting transitive axiom dependencies on all nine `comparator.json`
   headline theorems for inspection (`leanprover/comparator` enforces the selected axiom allowlist
   configured in `comparator.json`).
-/

@[expose] public section

namespace OeisA289315

open scoped Polynomial PowerSeries.WithPiTopology

/-- Arithmetic sign lock at `q = 4, m = 1`: `[X^1](F_4(X) * Q_1(X) - P_1(X)) = +3` (`+c_1`, not `-3`). -/
theorem audit_cf1_sign_lock_q4_m1 :
    PowerSeries.coeff 1
      (fishburnGF (4 : ℤ) * (cf1ConvQ (4 : ℤ) 1 : PowerSeries ℤ) -
        (cf1ConvP (4 : ℤ) 1 : PowerSeries ℤ)) = 3 := by
  rw [((bala_cf1_parametric (4 : ℤ)).2 1).2.2]
  decide

/-- Concrete Bala `CF1` and `CF2` partial-numerator locks at `q = 4` (`OEIS A289315`). -/
theorem audit_bala_a289315_cf_coeffs :
    (cf1Coeff (4 : ℤ) 1 = 3 ∧ cf1Coeff (4 : ℤ) 2 = 9 ∧
      cf1Coeff (4 : ℤ) 3 = 60 ∧ cf1Coeff (4 : ℤ) 4 = 225 ∧
      cf1Coeff (4 : ℤ) 5 = 1008 ∧ cf1Coeff (4 : ℤ) 6 = 3969) ∧
    (cf2Coeff (4 : ℤ) 0 = 3 ∧ cf2Coeff (4 : ℤ) 1 = 12 ∧
      cf2Coeff (4 : ℤ) 2 = 45 ∧ cf2Coeff (4 : ℤ) 3 = 240 ∧
      cf2Coeff (4 : ℤ) 4 = 945 ∧ cf2Coeff (4 : ℤ) 5 = 4032) := by
  decide

/-- Concrete Bala `CF1` and `CF2` partial-numerator locks at `q = 3` (`OEIS A289314`). -/
theorem audit_bala_a289314_cf_coeffs :
    (cf1Coeff (3 : ℤ) 1 = 2 ∧ cf1Coeff (3 : ℤ) 2 = 4 ∧
      cf1Coeff (3 : ℤ) 3 = 24 ∧ cf1Coeff (3 : ℤ) 4 = 64 ∧
      cf1Coeff (3 : ℤ) 5 = 234 ∧ cf1Coeff (3 : ℤ) 6 = 676) ∧
    (cf2Coeff (3 : ℤ) 0 = 2 ∧ cf2Coeff (3 : ℤ) 1 = 6 ∧
      cf2Coeff (3 : ℤ) 2 = 16 ∧ cf2Coeff (3 : ℤ) 3 = 72 ∧
      cf2Coeff (3 : ℤ) 4 = 208 ∧ cf2Coeff (3 : ℤ) 5 = 702) := by
  decide

/-- Concrete Bala `CF1` and `CF2` partial-numerator locks at `q = 2` (`OEIS A005321`). -/
theorem audit_bala_a005321_cf_coeffs :
    (cf1Coeff (2 : ℤ) 1 = 1 ∧ cf1Coeff (2 : ℤ) 2 = 1 ∧
      cf1Coeff (2 : ℤ) 3 = 6 ∧ cf1Coeff (2 : ℤ) 4 = 9 ∧
      cf1Coeff (2 : ℤ) 5 = 28 ∧ cf1Coeff (2 : ℤ) 6 = 49) ∧
    (cf2Coeff (2 : ℤ) 0 = 1 ∧ cf2Coeff (2 : ℤ) 1 = 2 ∧
      cf2Coeff (2 : ℤ) 2 = 3 ∧ cf2Coeff (2 : ℤ) 3 = 12 ∧
      cf2Coeff (2 : ℤ) 4 = 21 ∧ cf2Coeff (2 : ℤ) 5 = 56) := by
  decide

/-- Concrete Hankel determinant evaluations for `OEIS A289315` (`q = 4`, `m = 0..3`). -/
theorem audit_a289315_hankel_dets :
    (fishburnHankel (4 : ℤ) 0).det = 1 ∧
      (fishburnHankel (4 : ℤ) 1).det = 1 ∧
      (fishburnHankel (4 : ℤ) 2).det = 27 ∧
      (fishburnHankel (4 : ℤ) 3).det = 9841500 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [(fishburn_hankel_det (4 : ℤ) _).2] <;> decide

/-- Exported wrapper around `OeisA289315.fishburnSeq_eq_catTable` (`OeisA289315/Convergents.lean`),
identifying `fishburnSeq` with computable `catTable`. -/
theorem audit_fishburnSeq_eq_catTable (q : ℤ) (n : ℕ) :
    fishburnSeq q n = catTable q n 0 :=
  fishburnSeq_eq_catTable q n

/-- Concrete `(q, y)`-Fubini partial-numerator locks at `q = 2, y = 1` (`m = 1..4`). -/
theorem audit_fubini_q2_y1_coeffs :
    fubiniCoeff (2 : ℤ) (1 : ℤ) 1 = 1 ∧
      fubiniCoeff (2 : ℤ) (1 : ℤ) 2 = 3 ∧
      fubiniCoeff (2 : ℤ) (1 : ℤ) 3 = 6 ∧
      fubiniCoeff (2 : ℤ) (1 : ℤ) 4 = 15 := by
  decide

/-- Concrete degree-1 monic `q`-Meixner polynomial coefficient check at `q = 2`:
`p_1(Y) = Y - 1`. -/
theorem audit_qMeixnerPoly_q2_deg1 :
    (qMeixnerPoly (2 : ℤ) 1).coeff 0 = -1 ∧
      (qMeixnerPoly (2 : ℤ) 1).coeff 1 = 1 := by
  refine ⟨?_, ?_⟩
  · rw [qMeixnerPoly, orthPoly, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
      ite_eq_right (by decide), ite_eq_left rfl]
    decide
  · rw [qMeixnerPoly, orthPoly, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
      ite_eq_left rfl, ite_eq_right (by decide)]
    decide

/-- Concrete degree-2 `q`-Meixner Newton-expansion witness at `q = 2`:
`p_2(Y) = 6 N_0(Y) - 9 N_1(Y) + N_2(Y) = Y^2 - 8 Y + 6`. -/
theorem audit_qMeixnerPoly_q2_deg2_newton :
    (qMeixnerPoly (2 : ℤ) 2).coeff 0 = 6 ∧
      (qMeixnerPoly (2 : ℤ) 2).coeff 1 = -8 ∧
      (qMeixnerPoly (2 : ℤ) 2).coeff 2 = 1 := by
  rw [qMeixnerPoly_eq_newton_sum (2 : ℤ) 2, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [newtonBasis, mul_one, add_mul, mul_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero, Polynomial.coeff_X, Polynomial.coeff_C]
  decide

/-- Concrete shifted Fishburn Hankel determinant evaluations (`q = 4`, `m = 0..3`). -/
theorem audit_a289315_shifted_hankel_dets :
    (fishburnShiftedHankel (4 : ℤ) 0).det = 1 ∧
      (fishburnShiftedHankel (4 : ℤ) 1).det = 3 ∧
      (fishburnShiftedHankel (4 : ℤ) 2).det = 4860 ∧
      (fishburnShiftedHankel (4 : ℤ) 3).det = 1785641760000 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [(fishburn_shifted_hankel_det (4 : ℤ) _).1] <;> decide

/-- Concrete `(q, y)`-Fubini, Zeng `q`-Charlier, and Simion–Stanton `q`-Laguerre Hankel witnesses
at `q = 2, y = 1, m = 3`. -/
theorem audit_fubini_zeng_qLaguerre_hankel_q2_m3 :
    (fubiniHankel (2 : ℤ) (1 : ℤ) 3).det = 810 ∧
      (qBellHankel (2 : ℤ) (1 : ℤ) 3).det = 6 ∧
      (qFactorialHankel (2 : ℤ) 3).det = 288 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(fubini_hankel_det (2 : ℤ) (1 : ℤ) 3).2]; decide
  · rw [(zeng_qCharlier_sfrac (2 : ℤ) (1 : ℤ)).2.2.2.2 3]; decide
  · rw [(simion_stanton_qLaguerre_sfrac (2 : ℤ)).2.2.2.2 3]; decide

-- `#print axioms` reports transitive axiom dependencies for inspection;
-- `leanprover/comparator` enforces the allowlist configured in `comparator.json`:
#print axioms OeisA289315.fishburnGF_hasSum
#print axioms OeisA289315.bala_continuant_eval_bridge
#print axioms OeisA289315.bala_cf1_cf2_contraction_eq
#print axioms OeisA289315.bala_cf1_parametric
#print axioms OeisA289315.bala_cf2_parametric
#print axioms OeisA289315.bala_cf1_cf2_tendsto
#print axioms OeisA289315.fishburn_hankel_det
#print axioms OeisA289315.bala_oeis_a005321_a289314_a289315
#print axioms OeisA289315.fishburn_initial_values_and_boundary_locks
#print axioms OeisA289315.qBinom_qInt_row_absorption
#print axioms OeisA289315.fourParamRising_fishburn_eq_qBinom_mul_qFalling
#print axioms OeisA289315.catWeight_eq_fourParamWeight
#print axioms OeisA289315.fourParam_parametric
#print axioms OeisA289315.fourParam_tendsto
#print axioms OeisA289315.fourParam_hankel_det
#print axioms OeisA289315.fubiniGF_eq_fourParamGF
#print axioms OeisA289315.fubini_sfrac_parametric
#print axioms OeisA289315.fubini_sfrac_tendsto
#print axioms OeisA289315.fubini_hankel_det
#print axioms OeisA289315.jelinek_lemma_2_8_feq
#print axioms OeisA289315.fishburnGF_eq_fourParamGF
#print axioms OeisA289315.fishburnGF_eq_one_add_cf2_fourParamGF
#print axioms OeisA289315.fishburn_shifted_hankel_det
#print axioms OeisA289315.zeng_qCharlier_sfrac
#print axioms OeisA289315.simion_stanton_q1_laguerre_meixner
#print axioms OeisA289315.simion_stanton_qLaguerre_sfrac
#print axioms OeisA289315.coeff_fourParamGF_scale
#print axioms OeisA289315.genConv_even_rec
#print axioms OeisA289315.genConv_two_mul_coeff_orthPoly
#print axioms OeisA289315.qMeixnerPoly_orthogonality
#print axioms OeisA289315.fishburnMoment_newtonBasis
#print axioms OeisA289315.cf1ConvQ_two_mul_coeff
#print axioms OeisA289315.fourParamOrthPoly_orthogonality
#print axioms OeisA289315.fourParamConvQ_two_mul_coeff
#print axioms OeisA289315.fourParamBasisMoment_newtonBasis
#print axioms OeisA289315.fourParamMoment_newtonBasis
#print axioms OeisA289315.fubiniOrthPoly_orthogonality
#print axioms OeisA289315.fubiniMoment_newtonBasis
#print axioms OeisA289315.fubiniConvQ_two_mul_coeff
#print axioms OeisA289315.fourParamNewtonCoeff_step
#print axioms OeisA289315.fourParamOrthPoly_eq_newton_sum
#print axioms OeisA289315.qMeixnerPoly_eq_newton_sum

end OeisA289315
