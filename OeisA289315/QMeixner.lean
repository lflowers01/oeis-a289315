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
import Mathlib.Tactic.Ring

/-!
# Strengthened `q`-Meixner Orthogonal Polynomials, Newton Duality & Formal Favard Theorem

Establishes over any commutative ring `R` (`0` divisions):
* Generic monic three-term recurrence polynomials `orthPoly b lam n`, formal Favard orthogonality
  `L (p_m * p_n) = δ_{m, n} ∏_{r < n} lam r`, monomial annihilation `L (X^r * p_n) = 0` (`r < n`),
  and Rogers–Stieltjes column duality `L^(k)(p_n) = δ_{n, k}`.
* Monic Newton basis `newtonBasis q k = ∏_{i=0}^{k-1} (X + q^i - 1)`, Kronecker duality against
  the rational-basis functionals `basisMoment q r`, and `fishburnMoment q (newtonBasis q k) = φ_k(q)`.
* Full `q`-Meixner orthogonality `qMeixnerPoly_orthogonality` (`L(p_m * p_n) = δ_{m, n} Λ_n(q)` and
  `L(X^r * p_n) = 0` for `r < n`) and reciprocal polynomial duality `cf1ConvQ_two_mul_coeff`
  (`[X^j] Q^{(1)}_{2n}(X) = [X^{n - j}] p_n(X)` for `j ≤ n`) with even `CF1` continuants over `R`.
-/

@[expose] public section

namespace OeisA289315

open scoped Polynomial PowerSeries.WithPiTopology

-- ============================================================================
-- Generic Monic Three-Term Recurrence Polynomials & Formal Moment Functional
-- ============================================================================

/-- Generic monic three-term recurrence orthogonal polynomials `p_n(X) ∈ R[X]`:
`p_0 = 1`, `p_1 = X - b 0`, `p_{n+2} = (X - b (n + 1)) * p_{n+1} - lam n * p_n`. -/
noncomputable def orthPoly {R : Type*} [CommRing R] (b lam : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (b 0)
  | n + 2 =>
    (Polynomial.X - Polynomial.C (b (n + 1))) * orthPoly b lam (n + 1) -
      Polynomial.C (lam n) * orthPoly b lam n

/-- Monic `q`-Meixner orthogonal polynomials `p_n(X) ∈ R[X]` associated to `fishburnGF q`. -/
noncomputable abbrev qMeixnerPoly {R : Type*} [CommRing R] (q : R) : ℕ → R[X] :=
  orthPoly (jDen q) (jLambda q)

/-- Monic Newton / falling-factorial basis `N_k(X) = ∏_{i=0}^{k-1} (X + q^i - 1)` in `R[X]`. -/
noncomputable def newtonBasis {R : Type*} [CommRing R] (q : R) : ℕ → R[X]
  | 0 => 1
  | k + 1 => (Polynomial.X + Polynomial.C (q ^ k - 1)) * newtonBasis q k

/-- `R`-linear formal moment functional `L_S(f) = ∑_{d ∈ f.support} f.coeff d * [X^d] S`. -/
noncomputable def momentFunc {R : Type*} [CommRing R] (S : PowerSeries R) (f : R[X]) : R :=
  ∑ d ∈ f.support, f.coeff d * PowerSeries.coeff d S

/-- `q`-Fishburn moment functional `L(f) = momentFunc (fishburnGF q) f`. -/
noncomputable abbrev fishburnMoment {R : Type*} [CommRing R] (q : R) : R[X] → R :=
  momentFunc (fishburnGF q)

/-- Rational-basis functional `L_r(f) = momentFunc (basisTerm q r) f`. -/
noncomputable abbrev basisMoment {R : Type*} [CommRing R] (q : R) (r : ℕ) : R[X] → R :=
  momentFunc (basisTerm q r)

theorem momentFunc_eq_sum_of_subset {R : Type*} [CommRing R] (S : PowerSeries R)
    (f : R[X]) {s : Finset ℕ} (hs : f.support ⊆ s) :
    momentFunc S f = ∑ d ∈ s, f.coeff d * PowerSeries.coeff d S := by
  unfold momentFunc
  refine Finset.sum_subset hs fun d _ hd => ?_
  have hz : f.coeff d = 0 := by simpa [Polynomial.mem_support_iff] using hd
  rw [hz, zero_mul]

@[simp]
theorem momentFunc_zero {R : Type*} [CommRing R] (S : PowerSeries R) :
    momentFunc S 0 = 0 := by
  simp [momentFunc]

theorem momentFunc_add {R : Type*} [CommRing R] (S : PowerSeries R) (f g : R[X]) :
    momentFunc S (f + g) = momentFunc S f + momentFunc S g := by
  classical
  let s := f.support ∪ g.support
  have hfg : (f + g).support ⊆ s := by
    intro d hd
    rw [Polynomial.mem_support_iff, Polynomial.coeff_add] at hd
    rw [Finset.mem_union, Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    by_cases hf : f.coeff d = 0
    · refine Or.inr fun hg => hd ?_
      rw [hf, hg, add_zero]
    · exact Or.inl hf
  rw [momentFunc_eq_sum_of_subset S (f + g) hfg,
    momentFunc_eq_sum_of_subset S f Finset.subset_union_left,
    momentFunc_eq_sum_of_subset S g Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_add, add_mul]

theorem momentFunc_C_mul {R : Type*} [CommRing R] (S : PowerSeries R) (c : R) (f : R[X]) :
    momentFunc S (Polynomial.C c * f) = c * momentFunc S f := by
  have hcf : (Polynomial.C c * f).support ⊆ f.support := by
    intro d hd
    rw [Polynomial.mem_support_iff, Polynomial.coeff_C_mul] at hd
    rw [Polynomial.mem_support_iff]
    intro hz
    exact hd (by rw [hz, mul_zero])
  rw [momentFunc_eq_sum_of_subset S (Polynomial.C c * f) hcf, momentFunc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.coeff_C_mul, mul_assoc]

theorem momentFunc_sub {R : Type*} [CommRing R] (S : PowerSeries R) (f g : R[X]) :
    momentFunc S (f - g) = momentFunc S f - momentFunc S g := by
  have hneg : momentFunc S (-g) = -momentFunc S g := by
    have h1 := momentFunc_C_mul S (-1 : R) g
    simpa using h1
  rw [sub_eq_add_neg, momentFunc_add, hneg, sub_eq_add_neg]

theorem momentFunc_X_pow {R : Type*} [CommRing R] (S : PowerSeries R) (m : ℕ) :
    momentFunc S (Polynomial.X ^ m) = PowerSeries.coeff m S := by
  have hsub : (Polynomial.X ^ m : R[X]).support ⊆ {m} := by
    intro d hd
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hd
    rw [Finset.mem_singleton]
    by_contra hne
    exact hd (ite_eq_right hne)
  rw [momentFunc_eq_sum_of_subset S (Polynomial.X ^ m) hsub, Finset.sum_singleton,
    Polynomial.coeff_X_pow_self, one_mul]

theorem momentFunc_C {R : Type*} [CommRing R] (S : PowerSeries R) (c : R) :
    momentFunc S (Polynomial.C c) = c * PowerSeries.constantCoeff S := by
  have h := momentFunc_C_mul S c 1
  have h1 : momentFunc S 1 = PowerSeries.constantCoeff S := by
    simpa [pow_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] using momentFunc_X_pow S 0
  simpa [h1] using h

-- ============================================================================
-- Generic Formal Favard Orthogonality & Rogers–Stieltjes Column Duality
-- ============================================================================

theorem X_mul_orthPoly {R : Type*} [CommRing R] (b lam : ℕ → R) (n : ℕ) :
    Polynomial.X * orthPoly b lam n =
      orthPoly b lam (n + 1) + Polynomial.C (b n) * orthPoly b lam n +
        (if n = 0 then 0 else Polynomial.C (lam (n - 1)) * orthPoly b lam (n - 1)) := by
  cases n with
  | zero =>
    simp only [↓reduceIte, orthPoly]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, orthPoly]
    ring

theorem orthPoly_coeff_pair {R : Type*} [CommRing R] (b lam : ℕ → R) (n : ℕ) :
    ((orthPoly b lam n).coeff n = 1 ∧ ∀ d, n < d → (orthPoly b lam n).coeff d = 0) ∧
      ((orthPoly b lam (n + 1)).coeff (n + 1) = 1 ∧
        ∀ d, n + 1 < d → (orthPoly b lam (n + 1)).coeff d = 0) := by
  induction n with
  | zero =>
    refine ⟨⟨by simp [orthPoly], fun d hd => ?_⟩, ⟨?_, fun d hd => ?_⟩⟩
    · rw [orthPoly, Polynomial.coeff_one, ite_eq_right (by omega)]
    · simp [orthPoly, Polynomial.coeff_X]
    · rw [orthPoly, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  | succ n ih =>
    refine ⟨ih.2, ⟨?_, fun d hd => ?_⟩⟩
    · rw [orthPoly, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        ih.2.1, ih.2.2 (n + 2) (by omega), ih.1.2 (n + 2) (by omega)]
      ring
    · cases d with
      | zero => omega
      | succ d' =>
        rw [orthPoly, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          ih.2.2 d' (by omega), ih.2.2 (d' + 1) (by omega), ih.1.2 (d' + 1) (by omega)]
        ring

theorem orthPoly_coeff_self {R : Type*} [CommRing R] (b lam : ℕ → R) (n : ℕ) :
    (orthPoly b lam n).coeff n = 1 :=
  (orthPoly_coeff_pair b lam n).1.1

theorem orthPoly_coeff_of_gt {R : Type*} [CommRing R] (b lam : ℕ → R) {n d : ℕ} (h : n < d) :
    (orthPoly b lam n).coeff d = 0 :=
  (orthPoly_coeff_pair b lam n).1.2 d h

/-- Generic division-free formal Favard orthogonality over any `CommRing R`: any `R`-linear
functional `L` with `L(p_0) = 1` and `L(p_{n+1}) = 0` satisfies
`L(p_m * p_n) = δ_{m, n} * ∏_{r < n} lam r`. -/
theorem orthPoly_favard_orth {R : Type*} [CommRing R] (b lam : ℕ → R) (L : R[X] → R)
    (hadd : ∀ f g, L (f + g) = L f + L g)
    (hsmul : ∀ c f, L (Polynomial.C c * f) = c * L f)
    (h0 : L (orthPoly b lam 0) = 1)
    (hsucc : ∀ n, L (orthPoly b lam (n + 1)) = 0)
    (m n : ℕ) :
    L (orthPoly b lam m * orthPoly b lam n) =
      if m = n then ∏ r ∈ Finset.range n, lam r else 0 := by
  have hzero : L 0 = 0 := by
    have h := hsmul 0 0
    simpa using h
  have hsub : ∀ f g, L (f - g) = L f - L g := by
    intro f g
    have hneg : L (-g) = -L g := by
      have h := hsmul (-1 : R) g
      simpa using h
    rw [sub_eq_add_neg, hadd, hneg, sub_eq_add_neg]
  suffices
      (∀ n, L (orthPoly b lam m * orthPoly b lam n) =
          if m = n then ∏ r ∈ Finset.range n, lam r else 0) ∧
      (∀ n, L (orthPoly b lam (m + 1) * orthPoly b lam n) =
          if m + 1 = n then ∏ r ∈ Finset.range n, lam r else 0) from this.1 n
  induction m with
  | zero =>
    refine ⟨fun n => ?_, fun n => ?_⟩
    · cases n with
      | zero => simpa [orthPoly] using h0
      | succ k => simpa [orthPoly] using hsucc k
    · have hexp : orthPoly b lam 1 * orthPoly b lam n =
          orthPoly b lam (n + 1) + Polynomial.C (b n - b 0) * orthPoly b lam n +
            (if n = 0 then 0 else Polynomial.C (lam (n - 1)) * orthPoly b lam (n - 1)) := by
        calc
          orthPoly b lam 1 * orthPoly b lam n
            = Polynomial.X * orthPoly b lam n - Polynomial.C (b 0) * orthPoly b lam n := by
                rw [orthPoly]; ring
          _ = _ := by
                rw [X_mul_orthPoly, map_sub]
                ring
      rw [hexp, hadd, hadd, hsucc n, zero_add, hsmul]
      cases n with
      | zero =>
        simp [hzero]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsucc k, mul_zero, zero_add,
          hsmul]
        cases k with
        | zero => simp [h0]
        | succ j => simp [hsucc j]
  | succ m ih =>
    refine ⟨ih.2, fun n => ?_⟩
    have hexp : orthPoly b lam (m + 2) * orthPoly b lam n =
        orthPoly b lam (m + 1) * orthPoly b lam (n + 1) +
          Polynomial.C (b n - b (m + 1)) * (orthPoly b lam (m + 1) * orthPoly b lam n) +
          (if n = 0 then 0
            else Polynomial.C (lam (n - 1)) * (orthPoly b lam (m + 1) * orthPoly b lam (n - 1))) -
          Polynomial.C (lam m) * (orthPoly b lam m * orthPoly b lam n) := by
      calc
        orthPoly b lam (m + 2) * orthPoly b lam n
          = orthPoly b lam (m + 1) * (Polynomial.X * orthPoly b lam n) -
              Polynomial.C (b (m + 1)) * (orthPoly b lam (m + 1) * orthPoly b lam n) -
              Polynomial.C (lam m) * (orthPoly b lam m * orthPoly b lam n) := by
              rw [orthPoly]; ring
        _ = _ := by
              rw [X_mul_orthPoly, map_sub]
              split_ifs <;> ring
    rw [hexp, hsub, hadd, hadd, hsmul, hsmul, ih.2 (n + 1), ih.2 n, ih.1 n]
    have hmid : (b n - b (m + 1)) * (if m + 1 = n then ∏ r ∈ Finset.range n, lam r else 0) = 0 := by
      split_ifs with hmn
      · subst hmn; simp
      · simp
    have hcancel :
        (if m + 1 = n + 1 then ∏ r ∈ Finset.range (n + 1), lam r else 0) -
            lam m * (if m = n then ∏ r ∈ Finset.range n, lam r else 0) = 0 := by
      by_cases hmn : m = n
      · subst hmn
        simp [Finset.prod_range_succ, mul_comm]
      · simp [hmn]
    cases n with
    | zero =>
      simp only [↓reduceIte, hzero, hmid, add_zero]
      simpa using hcancel
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hsmul, ih.2 k, hmid, add_zero]
      have hthird :
          lam k * (if m + 1 = k then ∏ r ∈ Finset.range k, lam r else 0) =
            if m + 2 = k + 1 then ∏ r ∈ Finset.range (k + 1), lam r else 0 := by
        by_cases hmk : m + 1 = k
        · subst hmk
          simp [Finset.prod_range_succ, mul_comm]
        · have hmk1 : m + 2 ≠ k + 1 := by omega
          simp [hmk, hmk1]
      rw [hthird]
      calc
        (if m + 1 = k + 1 + 1 then ∏ r ∈ Finset.range (k + 1 + 1), lam r else 0) +
            (if m + 2 = k + 1 then ∏ r ∈ Finset.range (k + 1), lam r else 0) -
          lam m * (if m = k + 1 then ∏ r ∈ Finset.range (k + 1), lam r else 0) =
          ((if m + 1 = k + 1 + 1 then ∏ r ∈ Finset.range (k + 1 + 1), lam r else 0) -
            lam m * (if m = k + 1 then ∏ r ∈ Finset.range (k + 1), lam r else 0)) +
          (if m + 2 = k + 1 then ∏ r ∈ Finset.range (k + 1), lam r else 0) := by ring
        _ = if m + 2 = k + 1 then ∏ r ∈ Finset.range (k + 1), lam r else 0 := by
          rw [hcancel, zero_add]

/-- Monomial annihilation `L (X^r * p_n) = 0` for all `r < n` over any `CommRing R`. -/
theorem orthPoly_annihilate_pow_lt {R : Type*} [CommRing R] (b lam : ℕ → R) (L : R[X] → R)
    (hadd : ∀ f g, L (f + g) = L f + L g)
    (hsmul : ∀ c f, L (Polynomial.C c * f) = c * L f)
    (hsucc : ∀ n, L (orthPoly b lam (n + 1)) = 0) :
    ∀ {r n : ℕ}, r < n → L (Polynomial.X ^ r * orthPoly b lam n) = 0 := by
  intro r
  induction r with
  | zero =>
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simpa using hsucc k
  | succ r ih =>
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hrk : r < k := by omega
    have hexp : Polynomial.X ^ (r + 1) * orthPoly b lam (k + 1) =
        Polynomial.X ^ r * orthPoly b lam (k + 2) +
          Polynomial.C (b (k + 1)) * (Polynomial.X ^ r * orthPoly b lam (k + 1)) +
          Polynomial.C (lam k) * (Polynomial.X ^ r * orthPoly b lam k) := by
      calc
        Polynomial.X ^ (r + 1) * orthPoly b lam (k + 1) =
            Polynomial.X ^ r * (Polynomial.X * orthPoly b lam (k + 1)) := by
          rw [pow_succ]; ring
        _ = _ := by
          rw [X_mul_orthPoly b lam (k + 1)]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          ring
    rw [hexp, hadd, hadd, hsmul, hsmul, ih (by omega), ih (by omega), ih hrk]
    ring

/-- Generic Rogers–Stieltjes array `R_{d, k}` associated to Jacobi parameters `(b, lam)`. -/
def rsTable {R : Type*} [CommRing R] (b lam : ℕ → R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | d + 1, k =>
    (if k = 0 then 0 else rsTable b lam d (k - 1)) +
      b k * rsTable b lam d k + lam k * rsTable b lam d (k + 1)

/-- `k`-th column linear functional `L^(k)(f) = ∑_{d ∈ f.support} f.coeff d * R_{d, k}`. -/
noncomputable def rsColFunc {R : Type*} [CommRing R] (b lam : ℕ → R) (k : ℕ) (f : R[X]) : R :=
  ∑ d ∈ f.support, f.coeff d * rsTable b lam d k

theorem rsColFunc_eq_momentFunc {R : Type*} [CommRing R] (b lam : ℕ → R) (k : ℕ) (f : R[X]) :
    rsColFunc b lam k f = momentFunc (PowerSeries.mk fun d => rsTable b lam d k) f := by
  simp [rsColFunc, momentFunc]

theorem rsColFunc_add {R : Type*} [CommRing R] (b lam : ℕ → R) (k : ℕ) (f g : R[X]) :
    rsColFunc b lam k (f + g) = rsColFunc b lam k f + rsColFunc b lam k g := by
  simp only [rsColFunc_eq_momentFunc]
  exact momentFunc_add _ f g

theorem rsColFunc_sub {R : Type*} [CommRing R] (b lam : ℕ → R) (k : ℕ) (f g : R[X]) :
    rsColFunc b lam k (f - g) = rsColFunc b lam k f - rsColFunc b lam k g := by
  simp only [rsColFunc_eq_momentFunc]
  exact momentFunc_sub _ f g

theorem rsColFunc_C_mul {R : Type*} [CommRing R] (b lam : ℕ → R) (k : ℕ) (c : R) (f : R[X]) :
    rsColFunc b lam k (Polynomial.C c * f) = c * rsColFunc b lam k f := by
  simp only [rsColFunc_eq_momentFunc]
  exact momentFunc_C_mul _ c f

theorem rsColFunc_X_mul {R : Type*} [CommRing R] (b lam : ℕ → R) (k : ℕ) (f : R[X]) :
    rsColFunc b lam k (Polynomial.X * f) =
      (if k = 0 then 0 else rsColFunc b lam (k - 1) f) +
        b k * rsColFunc b lam k f + lam k * rsColFunc b lam (k + 1) f := by
  induction f using Polynomial.induction_on' with
  | add p g hp hg =>
    rw [mul_add, rsColFunc_add, hp, hg]
    split_ifs with hk0
    · rw [rsColFunc_add, rsColFunc_add]
      ring
    · rw [rsColFunc_add, rsColFunc_add, rsColFunc_add]
      ring
  | monomial d a =>
    have hmon : (Polynomial.monomial d a : R[X]) = Polynomial.C a * Polynomial.X ^ d := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    have hx : Polynomial.X * (Polynomial.C a * Polynomial.X ^ d) =
        Polynomial.C a * Polynomial.X ^ (d + 1) := by
      rw [pow_succ]; ring
    rw [hmon, hx]
    split_ifs with hk0
    · subst hk0
      rw [rsColFunc_C_mul, rsColFunc_C_mul, rsColFunc_C_mul,
        rsColFunc_eq_momentFunc, rsColFunc_eq_momentFunc, rsColFunc_eq_momentFunc,
        momentFunc_X_pow, momentFunc_X_pow, momentFunc_X_pow,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        rsTable, ite_eq_left rfl]
      ring
    · rw [rsColFunc_C_mul, rsColFunc_C_mul, rsColFunc_C_mul, rsColFunc_C_mul,
        rsColFunc_eq_momentFunc, rsColFunc_eq_momentFunc, rsColFunc_eq_momentFunc,
        rsColFunc_eq_momentFunc,
        momentFunc_X_pow, momentFunc_X_pow, momentFunc_X_pow, momentFunc_X_pow,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        rsTable, ite_eq_right hk0]
      ring

/-- Generic Rogers–Stieltjes column duality over any `CommRing R`:
`L^(k)(p_n) = δ_{n, k}` for all `n, k : ℕ`. -/
theorem rsTable_orthPoly_duality {R : Type*} [CommRing R] (b lam : ℕ → R) (n k : ℕ) :
    rsColFunc b lam k (orthPoly b lam n) = if n = k then 1 else 0 := by
  suffices
      (∀ k, rsColFunc b lam k (orthPoly b lam n) = if n = k then 1 else 0) ∧
      (∀ k, rsColFunc b lam k (orthPoly b lam (n + 1)) = if n + 1 = k then 1 else 0) from this.1 k
  induction n with
  | zero =>
    refine ⟨fun k => ?_, fun k => ?_⟩
    · rw [orthPoly, rsColFunc_eq_momentFunc, show (1 : R[X]) = Polynomial.X ^ 0 by simp,
        momentFunc_X_pow, PowerSeries.coeff_mk]
      cases k <;> simp [rsTable]
    · rw [orthPoly, rsColFunc_sub,
        show (Polynomial.X : R[X]) = Polynomial.X * 1 by simp, rsColFunc_X_mul,
        show Polynomial.C (b 0) = Polynomial.C (b 0) * (1 : R[X]) by simp, rsColFunc_C_mul]
      have h1 : ∀ j, rsColFunc b lam j 1 = if 0 = j then 1 else 0 := by
        intro j
        rw [rsColFunc_eq_momentFunc, show (1 : R[X]) = Polynomial.X ^ 0 by simp,
          momentFunc_X_pow, PowerSeries.coeff_mk]
        cases j <;> simp [rsTable]
      cases k with
      | zero =>
        simp [h1 0, h1 1]
      | succ j =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, h1 j, h1 (j + 1), h1 (j + 2)]
        cases j <;> simp
  | succ n ih =>
    refine ⟨ih.2, fun k => ?_⟩
    have hexp : orthPoly b lam (n + 2) =
        Polynomial.X * orthPoly b lam (n + 1) -
          Polynomial.C (b (n + 1)) * orthPoly b lam (n + 1) -
          Polynomial.C (lam n) * orthPoly b lam n := by
      rw [orthPoly]; ring
    rw [hexp, rsColFunc_sub, rsColFunc_sub, rsColFunc_X_mul, rsColFunc_C_mul, rsColFunc_C_mul,
      ih.2 k, ih.2 (k + 1), ih.1 k]
    have hmid :
        b k * (if n + 1 = k then (1 : R) else 0) -
          b (n + 1) * (if n + 1 = k then (1 : R) else 0) = 0 := by
      split_ifs with hnk
      · subst hnk; ring
      · ring
    have hlam :
        lam k * (if n + 1 = k + 1 then (1 : R) else 0) -
          lam n * (if n = k then (1 : R) else 0) = 0 := by
      by_cases hnk : n = k
      · subst hnk; simp
      · simp [hnk]
    cases k with
    | zero =>
      simp only [↓reduceIte, zero_add]
      calc
        b 0 * (if n + 1 = 0 then (1 : R) else 0) +
            lam 0 * (if n + 1 = 0 + 1 then (1 : R) else 0) -
            b (n + 1) * (if n + 1 = 0 then (1 : R) else 0) -
            lam n * (if n = 0 then (1 : R) else 0) =
          (b 0 * (if n + 1 = 0 then (1 : R) else 0) -
              b (n + 1) * (if n + 1 = 0 then (1 : R) else 0)) +
            (lam 0 * (if n + 1 = 0 + 1 then (1 : R) else 0) -
              lam n * (if n = 0 then (1 : R) else 0)) := by ring
        _ = if n + 2 = 0 then 1 else 0 := by
          rw [hmid, hlam]; simp
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ih.2 j]
      have hlead : (if n + 1 = j then (1 : R) else 0) = if n + 2 = j + 1 then 1 else 0 := by
        by_cases hnj : n + 1 = j <;> simp [hnj, show (n + 2 = j + 1) ↔ (n + 1 = j) by omega]
      rw [hlead]
      calc
        (if n + 2 = j + 1 then (1 : R) else 0) +
            b (j + 1) * (if n + 1 = j + 1 then (1 : R) else 0) +
            lam (j + 1) * (if n + 1 = j + 1 + 1 then (1 : R) else 0) -
            b (n + 1) * (if n + 1 = j + 1 then (1 : R) else 0) -
            lam n * (if n = j + 1 then (1 : R) else 0) =
          (if n + 2 = j + 1 then (1 : R) else 0) +
            (b (j + 1) * (if n + 1 = j + 1 then (1 : R) else 0) -
              b (n + 1) * (if n + 1 = j + 1 then (1 : R) else 0)) +
            (lam (j + 1) * (if n + 1 = j + 1 + 1 then (1 : R) else 0) -
              lam n * (if n = j + 1 then (1 : R) else 0)) := by ring
        _ = if n + 2 = j + 1 then 1 else 0 := by
          rw [hmid, hlam]; ring

-- ============================================================================
-- `q`-Meixner Orthogonality, Newton Duality & Continuant Reciprocity
-- ============================================================================

theorem catTable_eq_rsTable {R : Type*} [CommRing R] (q : R) (d k : ℕ) :
    catTable q d k = rsTable (jDen q) (jLambda q) d k := by
  induction d generalizing k with
  | zero =>
    cases k <;> rfl
  | succ d ih =>
    simp only [catTable, rsTable, ih]

theorem fishburnMoment_eq_rsColFunc_zero {R : Type*} [CommRing R] (q : R) (f : R[X]) :
    fishburnMoment q f = rsColFunc (jDen q) (jLambda q) 0 f := by
  unfold fishburnMoment momentFunc rsColFunc
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_fishburnGF_eq_catTable, catTable_eq_rsTable]

theorem fishburnMoment_qMeixnerPoly {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    fishburnMoment q (qMeixnerPoly q n) = if n = 0 then 1 else 0 := by
  rw [fishburnMoment_eq_rsColFunc_zero]
  exact rsTable_orthPoly_duality (jDen q) (jLambda q) n 0

theorem fishburnMoment_qMeixnerPoly_succ {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    fishburnMoment q (qMeixnerPoly q (n + 1)) = 0 := by
  simpa using fishburnMoment_qMeixnerPoly q (n + 1)

/-- Full division-free `q`-Meixner orthogonality over any `CommRing R`:
`L(p_m * p_n) = δ_{m, n} * Λ_n(q)` and `L(X^r * p_n) = 0` for `0 ≤ r < n`. -/
theorem qMeixnerPoly_orthogonality {R : Type*} [CommRing R] (q : R) (m n : ℕ) :
    fishburnMoment q (qMeixnerPoly q m * qMeixnerPoly q n) =
        (if m = n then lamProd q n else 0) ∧
      ∀ r < n, fishburnMoment q (Polynomial.X ^ r * qMeixnerPoly q n) = 0 := by
  refine ⟨?_, fun r hr => ?_⟩
  · simpa [lamProd] using
      orthPoly_favard_orth (jDen q) (jLambda q) (fishburnMoment q)
        (momentFunc_add (fishburnGF q)) (momentFunc_C_mul (fishburnGF q))
        (fishburnMoment_qMeixnerPoly q 0) (fishburnMoment_qMeixnerPoly_succ q) m n
  · exact orthPoly_annihilate_pow_lt (jDen q) (jLambda q) (fishburnMoment q)
      (momentFunc_add (fishburnGF q)) (momentFunc_C_mul (fishburnGF q))
      (fishburnMoment_qMeixnerPoly_succ q) hr

theorem newtonBasis_coeff_self_and_gt {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    (newtonBasis q k).coeff k = 1 ∧ ∀ d, k < d → (newtonBasis q k).coeff d = 0 := by
  induction k with
  | zero =>
    refine ⟨by simp [newtonBasis], fun d hd => ?_⟩
    rw [newtonBasis, Polynomial.coeff_one, ite_eq_right (by omega)]
  | succ k ih =>
    refine ⟨?_, fun d hd => ?_⟩
    · rw [newtonBasis, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul, ih.1, ih.2 (k + 1) (by omega)]
      ring
    · cases d with
      | zero => omega
      | succ d' =>
        rw [newtonBasis, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, ih.2 d' (by omega), ih.2 (d' + 1) (by omega)]
        ring

theorem basisMoment_shift {R : Type*} [CommRing R] (q : R) (r : ℕ) (f : R[X]) :
    basisMoment q (r + 1) ((Polynomial.X + Polynomial.C (q ^ (r + 1) - 1)) * f) =
      basisMoment q r f := by
  induction f using Polynomial.induction_on' with
  | add p g hp hg =>
    unfold basisMoment at hp hg ⊢
    rw [mul_add, momentFunc_add, hp, hg, momentFunc_add]
  | monomial d a =>
    have hmon : (Polynomial.monomial d a : R[X]) = Polynomial.C a * Polynomial.X ^ d := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    have hmul :
        (Polynomial.X + Polynomial.C (q ^ (r + 1) - 1)) * (Polynomial.C a * Polynomial.X ^ d) =
          Polynomial.C a * Polynomial.X ^ (d + 1) +
            Polynomial.C (a * (q ^ (r + 1) - 1)) * Polynomial.X ^ d := by
      rw [pow_succ, map_mul]
      ring
    have hcoeff :
        PowerSeries.coeff (d + 1) (basisTerm q (r + 1)) =
          PowerSeries.coeff d (basisTerm q r) -
            (q ^ (r + 1) - 1) * PowerSeries.coeff d (basisTerm q (r + 1)) := by
      conv_lhs => rw [basisTerm_succ_shift]
      rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_C_mul]
    rw [hmon, hmul]
    unfold basisMoment
    rw [momentFunc_add, momentFunc_C_mul, momentFunc_C_mul,
      momentFunc_C_mul, momentFunc_X_pow, momentFunc_X_pow, momentFunc_X_pow, hcoeff]
    ring

/-- Shifted linear-factor product `∏_{i=1}^r (X + q^i - 1)`. -/
noncomputable def newtonShiftProd {R : Type*} [CommRing R] (q : R) : ℕ → R[X]
  | 0 => 1
  | r + 1 => (Polynomial.X + Polynomial.C (q ^ (r + 1) - 1)) * newtonShiftProd q r

theorem basisMoment_mul_newtonShiftProd {R : Type*} [CommRing R] (q : R) (r : ℕ) (g : R[X]) :
    basisMoment q r (g * newtonShiftProd q r) = g.coeff 0 := by
  induction r generalizing g with
  | zero =>
    have hsub : g.support ⊆ Finset.range (g.natDegree + 1) := by
      intro d hd
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp d hd)
    simp only [newtonShiftProd, mul_one, basisMoment, basisTerm_zero]
    rw [momentFunc_eq_sum_of_subset 1 g hsub, Finset.sum_eq_single 0]
    · simp [PowerSeries.coeff_one]
    · intro d _ hd0
      simp [PowerSeries.coeff_one, hd0]
    · simp
  | succ r ih =>
    have hassoc :
        g * newtonShiftProd q (r + 1) =
          (Polynomial.X + Polynomial.C (q ^ (r + 1) - 1)) * (g * newtonShiftProd q r) := by
      rw [newtonShiftProd]; ring
    rw [hassoc, basisMoment_shift, ih]

theorem newtonBasis_succ_eq_X_mul_shiftProd {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    newtonBasis q (k + 1) = Polynomial.X * newtonShiftProd q k := by
  induction k with
  | zero =>
    simp [newtonBasis, newtonShiftProd]
  | succ k ih =>
    rw [newtonBasis, ih, newtonShiftProd]
    ring

theorem newtonShiftProd_factor_of_le {R : Type*} [CommRing R] (q : R) {r k : ℕ} (h : r ≤ k) :
    ∃ s : R[X], newtonShiftProd q k = s * newtonShiftProd q r := by
  induction k with
  | zero =>
    obtain rfl : r = 0 := by omega
    exact ⟨1, by simp⟩
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact ⟨1, by simp⟩
    · obtain ⟨s, hs⟩ := ih (by omega)
      refine ⟨(Polynomial.X + Polynomial.C (q ^ (k + 1) - 1)) * s, ?_⟩
      rw [newtonShiftProd, hs, mul_assoc]

/-- Kronecker duality `L_r(N_k) = δ_{r, k}` over any `CommRing R`. -/
theorem basisMoment_newtonBasis {R : Type*} [CommRing R] (q : R) (r k : ℕ) :
    basisMoment q r (newtonBasis q k) = if r = k then 1 else 0 := by
  rcases lt_trichotomy r k with hlt | rfl | hgt
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨s, hs⟩ := newtonShiftProd_factor_of_le q (r := r) (k := k') (by omega)
    rw [ite_eq_right (by omega), newtonBasis_succ_eq_X_mul_shiftProd, hs, ← mul_assoc,
      basisMoment_mul_newtonShiftProd, Polynomial.coeff_X_mul_zero]
  · rw [ite_eq_left rfl]
    have hsub : (newtonBasis q r).support ⊆ Finset.range (r + 1) := by
      intro d hd
      rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra hnot
      exact (Polynomial.mem_support_iff.mp hd)
        ((newtonBasis_coeff_self_and_gt q r).2 d (by omega))
    rw [basisMoment, momentFunc_eq_sum_of_subset _ _ hsub, Finset.sum_range_succ,
      Finset.sum_eq_zero]
    · rw [(newtonBasis_coeff_self_and_gt q r).1, coeff_basisTerm_self, zero_add, one_mul]
    · intro d hd
      rw [Finset.mem_range] at hd
      rw [coeff_basisTerm_of_lt q hd, mul_zero]
  · rw [ite_eq_right (by omega), basisMoment, momentFunc]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdk : d ≤ k := by
      by_contra hnot
      exact (Polynomial.mem_support_iff.mp hd)
        ((newtonBasis_coeff_self_and_gt q k).2 d (by omega))
    rw [coeff_basisTerm_of_lt q (by omega), mul_zero]

/-- Evaluation of `fishburnMoment q` on the Newton basis: `L(N_k) = φ_k(q)`. -/
theorem fishburnMoment_newtonBasis {R : Type*} [CommRing R] (q : R) (k : ℕ) :
    fishburnMoment q (newtonBasis q k) = qFalling q k := by
  have hsub : (newtonBasis q k).support ⊆ Finset.range (k + 1) := by
    intro d hd
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hnot
    exact (Polynomial.mem_support_iff.mp hd)
      ((newtonBasis_coeff_self_and_gt q k).2 d (by omega))
  rw [fishburnMoment, momentFunc_eq_sum_of_subset _ _ hsub]
  have hexpand : ∀ d ∈ Finset.range (k + 1),
      (newtonBasis q k).coeff d * PowerSeries.coeff d (fishburnGF q) =
        ∑ r ∈ Finset.range (k + 1),
          qFalling q r * ((newtonBasis q k).coeff d * PowerSeries.coeff d (basisTerm q r)) := by
    intro d hd
    rw [Finset.mem_range] at hd
    rw [fishburnGF, PowerSeries.coeff_mk]
    have htrunc :
        (∑ r ∈ Finset.range (d + 1), PowerSeries.coeff d (fishburnTerm q r)) =
          ∑ r ∈ Finset.range (k + 1), qFalling q r * PowerSeries.coeff d (basisTerm q r) := by
      simp_rw [fishburnTerm_eq_qFalling_mul_basisTerm, PowerSeries.coeff_C_mul]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
      rw [Finset.mem_range, Nat.not_lt] at hr
      rw [coeff_basisTerm_of_lt q hr, mul_zero]
    rw [htrunc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hinner : ∀ r ∈ Finset.range (k + 1),
      (∑ d ∈ Finset.range (k + 1),
          qFalling q r * ((newtonBasis q k).coeff d * PowerSeries.coeff d (basisTerm q r))) =
        qFalling q r * basisMoment q r (newtonBasis q k) := by
    intro r _
    rw [← Finset.mul_sum, basisMoment, momentFunc_eq_sum_of_subset _ _ hsub]
  rw [Finset.sum_congr rfl hinner]
  simp_rw [basisMoment_newtonBasis]
  rw [Finset.sum_eq_single k]
  · simp
  · intro r _ hrk
    simp [hrk]
  · intro hk
    exact (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim

-- ============================================================================
-- Reciprocal Polynomial Duality with Even `CF1` Continuant Denominators
-- ============================================================================

theorem cf1ConvQ_even_rec {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    cf1ConvQ q (2 * (n + 2)) =
      (1 - Polynomial.C (jDen q (n + 1)) * Polynomial.X) * cf1ConvQ q (2 * (n + 1)) -
        Polynomial.C (jLambda q n) * Polynomial.X ^ 2 * cf1ConvQ q (2 * n) := by
  have h1 : cf1ConvQ q (2 * n + 2) =
      cf1ConvQ q (2 * n + 1) -
        Polynomial.C (cf1Coeff q (2 * n + 1)) * Polynomial.X * cf1ConvQ q (2 * n) := by
    rw [show 2 * n + 2 = (2 * n) + 2 from rfl, cf1ConvQ]
  have h2 : cf1ConvQ q (2 * n + 3) =
      cf1ConvQ q (2 * n + 2) -
        Polynomial.C (cf1Coeff q (2 * n + 2)) * Polynomial.X * cf1ConvQ q (2 * n + 1) := by
    rw [show 2 * n + 3 = (2 * n + 1) + 2 from rfl, cf1ConvQ]
  have h3 : cf1ConvQ q (2 * n + 4) =
      cf1ConvQ q (2 * n + 3) -
        Polynomial.C (cf1Coeff q (2 * n + 3)) * Polynomial.X * cf1ConvQ q (2 * n + 2) := by
    rw [show 2 * n + 4 = (2 * n + 2) + 2 from rfl, cf1ConvQ]
  have hodd : cf1ConvQ q (2 * n + 1) =
      cf1ConvQ q (2 * n + 2) +
        Polynomial.C (cf1Coeff q (2 * n + 1)) * Polynomial.X * cf1ConvQ q (2 * n) := by
    rw [h1]; ring
  rw [show 2 * (n + 2) = 2 * n + 4 by omega, show 2 * (n + 1) = 2 * n + 2 by omega,
    h3, h2, hodd, jDen_succ, jLambda,
    show 2 * (n + 1) + 1 = 2 * n + 3 by omega, show 2 * (n + 1) = 2 * n + 2 by omega]
  simp only [map_add, map_mul]
  ring

/-- Exact reciprocal polynomial duality `[X^j] Q^{(1)}_{2n}(X) = [X^{n - j}] p_n(X)` (`j ≤ n`)
over any `CommRing R`. -/
theorem cf1ConvQ_two_mul_coeff {R : Type*} [CommRing R] (q : R) (n j : ℕ) :
    (cf1ConvQ q (2 * n)).coeff j =
      if j ≤ n then (qMeixnerPoly q n).coeff (n - j) else 0 := by
  suffices
      (∀ j, (cf1ConvQ q (2 * n)).coeff j =
        if j ≤ n then (qMeixnerPoly q n).coeff (n - j) else 0) ∧
      (∀ j, (cf1ConvQ q (2 * (n + 1))).coeff j =
        if j ≤ n + 1 then (qMeixnerPoly q (n + 1)).coeff (n + 1 - j) else 0) from this.1 j
  induction n with
  | zero =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · cases j with
      | zero => simp [cf1ConvQ, qMeixnerPoly, orthPoly]
      | succ j => simp [cf1ConvQ, Polynomial.coeff_one]
    · have h2 : cf1ConvQ q 2 = 1 - Polynomial.C (jDen q 0) * Polynomial.X := by
        rw [show (2 : ℕ) = 0 + 2 from rfl, cf1ConvQ, cf1ConvQ, cf1ConvQ, Nat.zero_add, jDen_zero]
        ring
      rw [show 2 * (0 + 1) = 2 from rfl, h2]
      cases j with
      | zero =>
        simp [qMeixnerPoly, orthPoly, Polynomial.coeff_X, Polynomial.coeff_C]
      | succ j =>
        cases j with
        | zero =>
          simp [qMeixnerPoly, orthPoly, Polynomial.coeff_one, Polynomial.coeff_X,
            Polynomial.coeff_C]
        | succ j =>
          rw [ite_eq_right (by omega), Polynomial.coeff_sub, Polynomial.coeff_one,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, ite_eq_right (by omega),
            ite_eq_right (by omega), mul_zero, sub_zero]
  | succ n ih =>
    refine ⟨ih.2, fun j => ?_⟩
    have hrec_p : qMeixnerPoly q (n + 2) =
        Polynomial.X * qMeixnerPoly q (n + 1) -
          Polynomial.C (jDen q (n + 1)) * qMeixnerPoly q (n + 1) -
          Polynomial.C (jLambda q n) * qMeixnerPoly q n := by
      rw [qMeixnerPoly, orthPoly]; ring
    rw [cf1ConvQ_even_rec]
    have hsub_mul :
        (1 - Polynomial.C (jDen q (n + 1)) * Polynomial.X) * cf1ConvQ q (2 * (n + 1)) -
            Polynomial.C (jLambda q n) * Polynomial.X ^ 2 * cf1ConvQ q (2 * n) =
          cf1ConvQ q (2 * (n + 1)) -
            Polynomial.C (jDen q (n + 1)) * (Polynomial.X * cf1ConvQ q (2 * (n + 1))) -
            Polynomial.C (jLambda q n) * (Polynomial.X * (Polynomial.X * cf1ConvQ q (2 * n))) := by
      ring
    rw [hsub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    cases j with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Polynomial.coeff_X_mul_zero, mul_zero,
        sub_zero, ih.2 0, orthPoly_coeff_self]
    | succ j1 =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
      cases j1 with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero, ih.2 1, ih.2 0,
          ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega, Nat.sub_zero,
          hrec_p, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
          orthPoly_coeff_of_gt (jDen q) (jLambda q) (Nat.lt_succ_self n), mul_zero, sub_zero]
      | succ d =>
        rw [Polynomial.coeff_X_mul, ih.2 (d + 2), ih.2 (d + 1), ih.1 d]
        by_cases hdn : d ≤ n
        · have hd1 : d + 1 ≤ n + 1 := by omega
          have hd2 : d + 2 ≤ n + 2 := by omega
          rw [ite_eq_left hd1, ite_eq_left hdn, ite_eq_left hd2,
            show n + 1 - (d + 1) = n - d by omega, show n + 2 - (d + 2) = n - d by omega,
            hrec_p, Polynomial.coeff_sub, Polynomial.coeff_sub,
            Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
          rcases eq_or_lt_of_le hdn with rfl | hlt
          · simp [show ¬(d + 2 ≤ d + 1) by omega]
          · obtain ⟨s, hs⟩ : ∃ s, n - d = s + 1 := ⟨n - d - 1, by omega⟩
            rw [ite_eq_left (show d + 2 ≤ n + 1 by omega),
              show n + 1 - (d + 2) = s by omega, hs, Polynomial.coeff_X_mul]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hdn,
            ite_eq_right (by omega)]
          ring

end OeisA289315
