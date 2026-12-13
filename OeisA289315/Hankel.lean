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

public import OeisA289315.Convergents
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring

/-!
# Closed Hankel Determinant Theorem via `L D Lᵀ` Factorization (Lemma L9)

Proves that the `m × m` Hankel matrix `fishburnHankel q m` factors as
`L * diagonal Λ * Lᵀ`, where `L = (catTable q i k)` is unit lower-triangular and
`Λ_k = ∏_{r < k} (c_{2r+1} c_{2r+2})`, yielding both the continuant-product determinant
and the factored `q^(m*(m-1)*(m-2)/6) * ∏_{r=1}^{m-1} (q^r - 1)^(3*(m-r))` evaluation.
-/

@[expose] public section

namespace OeisA289315

/-- Partial J-fraction weight product `Λ_k(q) = ∏_{r < k} jLambda q r`. -/
def lamProd {R : Type*} [CommRing R] (q : R) (k : ℕ) : R :=
  ∏ r ∈ Finset.range k, jLambda q r

@[simp]
theorem lamProd_zero {R : Type*} [CommRing R] (q : R) : lamProd q 0 = 1 := rfl

theorem lamProd_succ {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    lamProd q (k + 1) = lamProd q k * jLambda q k :=
  Finset.prod_range_succ _ _

theorem catTable_of_lt {R : Type*} [CommRing R] (q : R) {d k : ℕ} (h : d < k) :
    catTable q d k = 0 := by
  rw [← coeff_catColSeries_eq_catTable]
  exact coeff_catColSeries_of_lt q h

@[simp]
theorem catTable_self {R : Type*} [CommRing R] (q : R) (k : ℕ) : catTable q k k = 1 := by
  rw [← coeff_catColSeries_eq_catTable]
  exact coeff_catColSeries_self q k

/-- Three-part expansion of `∑ k < M + 1, catTable q (i + 1) k * lamProd q k * catTable q j k`
when `i < M`. -/
theorem catTable_bil_expand {R : Type*} [CommRing R] (q : R) (M i j : ℕ) (hi : i < M) :
    (∑ k ∈ Finset.range (M + 1), catTable q (i + 1) k * lamProd q k * catTable q j k) =
      (∑ r ∈ Finset.range M,
          catTable q i r * lamProd q r * jLambda q r * catTable q j (r + 1)) +
        (∑ k ∈ Finset.range (M + 1),
          jDen q k * catTable q i k * lamProd q k * catTable q j k) +
        (∑ r ∈ Finset.range M,
          catTable q i (r + 1) * lamProd q r * jLambda q r * catTable q j r) := by
  simp_rw [catTable, add_mul, Finset.sum_add_distrib]
  congr 1
  · congr 1
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel,
      lamProd_succ]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · rw [Finset.sum_range_succ]
    rw [catTable_of_lt q (Nat.lt_succ_of_lt hi), mul_zero, zero_mul, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- Self-adjointness of the catalytic step with respect to `lamProd q k`. -/
theorem catTable_bil_step_symm {R : Type*} [CommRing R] (q : R) (M i j : ℕ)
    (hi : i < M) (hj : j < M) :
    (∑ k ∈ Finset.range (M + 1), catTable q (i + 1) k * lamProd q k * catTable q j k) =
      ∑ k ∈ Finset.range (M + 1), catTable q i k * lamProd q k * catTable q (j + 1) k := by
  have hcomm :
      (∑ k ∈ Finset.range (M + 1), catTable q i k * lamProd q k * catTable q (j + 1) k) =
        ∑ k ∈ Finset.range (M + 1), catTable q (j + 1) k * lamProd q k * catTable q i k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hcomm, catTable_bil_expand q M i j hi, catTable_bil_expand q M j i hj]
  have h1 :
      (∑ r ∈ Finset.range M,
          catTable q i r * lamProd q r * jLambda q r * catTable q j (r + 1)) =
        ∑ r ∈ Finset.range M,
          catTable q j (r + 1) * lamProd q r * jLambda q r * catTable q i r :=
    Finset.sum_congr rfl fun r _ => by ring
  have h2 :
      (∑ k ∈ Finset.range (M + 1),
          jDen q k * catTable q i k * lamProd q k * catTable q j k) =
        ∑ k ∈ Finset.range (M + 1),
          jDen q k * catTable q j k * lamProd q k * catTable q i k :=
    Finset.sum_congr rfl fun k _ => by ring
  have h3 :
      (∑ r ∈ Finset.range M,
          catTable q i (r + 1) * lamProd q r * jLambda q r * catTable q j r) =
        ∑ r ∈ Finset.range M,
          catTable q j r * lamProd q r * jLambda q r * catTable q i (r + 1) :=
    Finset.sum_congr rfl fun r _ => by ring
  rw [h1, h2, h3]
  ring

/-- Rogers–Stieltjes Hankel entry decomposition:
`[X^(i + j)] F_q(X) = ∑_{k ≤ i} R_{i, k} Λ_k R_{j, k}`. -/
theorem catTable_hankel_entry_aux {R : Type*} [CommRing R] (q : R) (M i j : ℕ)
    (hM : i + j < M) :
    (∑ k ∈ Finset.range (M + 1), catTable q i k * lamProd q k * catTable q j k) =
      catTable q (i + j) 0 := by
  induction i generalizing j with
  | zero =>
    rw [Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp [catTable]
    · intro k _
      simp [catTable]
  | succ i ih =>
    rw [catTable_bil_step_symm q M i j (by omega) (by omega),
      ih (j + 1) (by omega), show i + (j + 1) = i + 1 + j by omega]

theorem catTable_hankel_entry {R : Type*} [CommRing R] (q : R) (m i j : ℕ) (hi : i < m) :
    (∑ k ∈ Finset.range m, catTable q i k * lamProd q k * catTable q j k) =
      PowerSeries.coeff (i + j) (fishburnGF q) := by
  have htrunc : ∀ N, i < N →
      (∑ k ∈ Finset.range N, catTable q i k * lamProd q k * catTable q j k) =
        ∑ k ∈ Finset.range (i + 1), catTable q i k * lamProd q k * catTable q j k := by
    intro N hN
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
    rw [Finset.mem_range, Nat.not_lt] at hk
    rw [catTable_of_lt q hk, zero_mul, zero_mul]
  rw [coeff_fishburnGF_eq_catTable, htrunc m hi,
    ← htrunc (i + j + 1 + 1) (by omega),
    catTable_hankel_entry_aux q (i + j + 1) i j (by omega)]

/-- Unit lower-triangular `m × m` catalytic matrix `L_m = (R_{i, k})_{0 ≤ i, k < m}`. -/
def catLowerMatrix {R : Type*} [CommRing R] (q : R) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i k => catTable q i.1 k.1

theorem fishburnHankel_eq_LDL {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    fishburnHankel q m =
      catLowerMatrix q m * Matrix.diagonal (fun k : Fin m => lamProd q k.1) *
        (catLowerMatrix q m).transpose := by
  ext i j
  simp only [fishburnHankel, catLowerMatrix, Matrix.mul_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply]
  have hdiag : ∀ k : Fin m,
      (∑ x : Fin m, catTable q i.1 x.1 * if x = k then lamProd q x.1 else 0) =
        catTable q i.1 k.1 * lamProd q k.1 := by
    intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hxk
      simp [hxk]
    · intro hk
      exact (hk (Finset.mem_univ k)).elim
  simp_rw [hdiag]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => catTable q i.1 k * lamProd q k * catTable q j.1 k) m]
  exact (catTable_hankel_entry q m i.1 j.1 i.2).symm

theorem det_catLowerMatrix {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (catLowerMatrix q m).det = 1 := by
  have hlow : (catLowerMatrix q m).IsLowerTriangular := by
    intro i j hij
    exact catTable_of_lt q (Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp hij))
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  exact Finset.prod_eq_one fun i _ => catTable_self q i.1

-- ============================================================================
-- Combinatorial Exponent Identities & Closed Hankel Evaluation
-- ============================================================================

theorem two_mul_sum_range_id (n : ℕ) :
    2 * (∑ r ∈ Finset.range n, r) = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => rfl
    | succ j =>
      simp only [Nat.add_sub_cancel]
      ring

theorem six_mul_double_sum_range_id (m : ℕ) :
    6 * (∑ k ∈ Finset.range m, ∑ r ∈ Finset.range k, r) = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih,
      show 6 * (∑ r ∈ Finset.range k, r) = 3 * (2 * (∑ r ∈ Finset.range k, r)) by ring,
      two_mul_sum_range_id]
    cases k with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ l =>
        have h1 : l + 1 + 1 - 1 = l + 1 := by omega
        have h2 : l + 1 + 1 - 2 = l := by omega
        have h3 : l + 1 + 1 + 1 - 1 = l + 2 := by omega
        have h4 : l + 1 + 1 + 1 - 2 = l + 1 := by omega
        rw [h1, h2, h3, h4]
        ring

theorem double_sum_range_id_eq_div_six (m : ℕ) :
    (∑ k ∈ Finset.range m, ∑ r ∈ Finset.range k, r) = m * (m - 1) * (m - 2) / 6 := by
  rw [← six_mul_double_sum_range_id m, Nat.mul_comm 6, Nat.mul_div_cancel _ (by decide)]

theorem double_prod_cube_eq {R : Type*} [CommRing R] (f : ℕ → R) (m : ℕ) :
    (∏ k ∈ Finset.range m, ∏ r ∈ Finset.range k, f r ^ 3) =
      ∏ r ∈ Finset.range (m - 1), f r ^ (3 * (m - 1 - r)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.prod_range_succ _ (n + 1), ih]
      simp only [Nat.add_sub_cancel]
      rw [Finset.prod_range_succ (fun r => f r ^ 3) n,
        Finset.prod_range_succ (fun r => f r ^ (3 * (n + 1 - r))) n]
      rw [show n + 1 - n = 1 by omega, Nat.mul_one, ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [← pow_add, show 3 * (n - r) + 3 = 3 * (n + 1 - r) by omega]

theorem prod_pow_eq_pow_sum_range {R : Type*} [CommRing R] (q : R) (f : ℕ → ℕ) (n : ℕ) :
    (∏ r ∈ Finset.range n, q ^ f r) = q ^ (∑ r ∈ Finset.range n, f r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, Finset.sum_range_succ, ih, pow_add]

theorem prod_lamProd_closed {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (∏ k ∈ Finset.range m, lamProd q k) =
      q ^ (m * (m - 1) * (m - 2) / 6) *
        ∏ r ∈ Finset.range (m - 1), (q ^ (r + 1) - 1) ^ (3 * (m - 1 - r)) := by
  have hinner : ∀ k : ℕ,
      lamProd q k =
        q ^ (∑ r ∈ Finset.range k, r) *
          ∏ r ∈ Finset.range k, (q ^ (r + 1) - 1) ^ 3 := by
    intro k
    unfold lamProd
    simp_rw [jLambda_eq]
    rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range]
  simp_rw [hinner]
  rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum_range,
    double_sum_range_id_eq_div_six, double_prod_cube_eq (fun r => q ^ (r + 1) - 1) m]

theorem fishburn_hankel_det_proof {R : Type*} [CommRing R] (q : R) (m : ℕ) :
    (fishburnHankel q m).det =
        (∏ k ∈ Finset.range m,
          ∏ r ∈ Finset.range k, (cf1Coeff q (2 * r + 1) * cf1Coeff q (2 * (r + 1)))) ∧
      (fishburnHankel q m).det =
        q ^ (m * (m - 1) * (m - 2) / 6) *
          ∏ r ∈ Finset.range (m - 1), (q ^ (r + 1) - 1) ^ (3 * (m - 1 - r)) := by
  have hdet : (fishburnHankel q m).det = ∏ k ∈ Finset.range m, lamProd q k := by
    rw [fishburnHankel_eq_LDL, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      det_catLowerMatrix, one_mul, mul_one, Matrix.det_diagonal,
      Fin.prod_univ_eq_prod_range (lamProd q) m]
  refine ⟨hdet, hdet.trans (prod_lamProd_closed q m)⟩

end OeisA289315
