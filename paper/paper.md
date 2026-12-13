# Stieltjes Continued Fractions and Hankel Determinants for Generalized q-Fishburn Generating Functions

**Author:** Lucas Flowers (Purdue University, West Lafayette, IN, USA; `flower58@purdue.edu`)  
**Date:** December 13, 2026  
**2020 Mathematics Subject Classification:** Primary `05A15`; Secondary `05A30`, `30B70`, `68V20`  
**arXiv Categories:** `math.CO`, `cs.LO`  
**Keywords:** Fishburn matrices, Stieltjes continued fractions, Jacobi continued fractions, Hankel determinants, q-binomial coefficients, OEIS A289315, Lean 4, formal verification  
**AI Assistance Note:** Under the direction of the human author (who takes sole responsibility for the content), `gemini-4-carbon` (Google DeepMind, via T3 Code's emulated Antigravity driver) carried out literature screening, algebraic proof construction, Lean 4 formalization, standalone Python verification, and manuscript drafting; `gemini-4-neon` (Google DeepMind) executed separate read-only prior-art and fallback editorial review audits; and `gpt-6.2-sol` (OpenAI Codex CLI, read-only) executed pre-submission editorial review; see Section 10.

---

## Abstract

For q in a commutative ring R, let F_q(x) = ∑_{n ≥ 0} x^n ∏_{i=1}^n (q^i − 1)/(1 + (q^i − 1)x) ∈ R⟦x⟧. For integers q ≥ 2, F_q(x) enumerates n × n upper-triangular matrices over {0, …, q − 1} with no zero row or column: primitive (0, 1) Fishburn matrices at q = 2 (OEIS A005321, distinct from the Fishburn numbers A022493) and (q − 1)-colored primitive Fishburn matrices at q = 3, 4 (OEIS A289314, A289315), by Greenough (1976) and Jovović (2008) at q = 2 and Jelínek (2012) for general q ≥ 2. Extending Peter Bala's July 2017 q ∈ {2, 3, 4} Stieltjes continued-fraction conjectures (CF1 and CF2) to every commutative ring R, we give a direct division-free rational-basis proof establishing unit tail unfoldings, exact degree-m convergent remainder coefficients, convergence in `PowerSeries.WithPiTopology`, and the Hankel determinant det([x^(i+j)] F_q(x))_{0 ≤ i, j < m} = q^(m(m − 1)(m − 2)/6) ∏_{r=1}^{m−1} (q^r − 1)^(3(m − r)) (whose contracted Jacobi fraction over ℚ(q) also corresponds to a formal specialization of the classical q-Meixner polynomials). All nine theorems selected by `comparator.json` are verified in Lean 4 (v4.36.0, Mathlib v4.36.0) with zero `sorry` or `native_decide` in `Solution.lean` and `OeisA289315/*.lean`.

---

## 1. Introduction

An n × n upper-triangular matrix over the nonnegative integers is called a *Fishburn matrix* of dimension n if every row and every column contains at least one nonzero entry. When entries are restricted to {0, 1}, one obtains *primitive (0, 1) Fishburn matrices*, which represent unlabeled interval orders without duplicated holdings [7] and are counted by dimension n in `OEIS A005321` (1, 1, 2, 10, 122, 3346, …) [12]; this dimension-counted sequence is distinct from the *Fishburn numbers* `OEIS A022493` (1, 1, 2, 5, 15, 53, …), which count arbitrary Fishburn matrices by total entry sum [5, 17]. More generally, for an integer q ≥ 2, restricting entries to {0, 1, …, q − 1} produces (q − 1)-colored primitive Fishburn matrices of dimension n, recorded at q = 3 in `OEIS A289314` (1, 2, 12, 264, 19632, …) [3] and at q = 4 in `OEIS A289315` (1, 3, 36, 2052, 505764, …) [4].

At q = 2, Greenough [7] enumerated unlabeled interval orders without duplicated holdings and Jovović [12] recorded the explicit rational-product ordinary generating function on `OEIS A005321`. For general integers q ≥ 2, specializing Theorem 2.1 of Jelínek [10] to v = w = x = y = q − 1 and adding 1 for the empty 0 × 0 matrix (with Corollary 2.4 of [10] recovering q = 2; see also Hwang, Jin, and Schlosser [9, Section 2.3 and Section 5.1, Table 1]) identifies the ordinary generating function of n × n Fishburn matrices over {0, …, q − 1} as the rational-product series

> F_q(x) = ∑_{n ≥ 0} x^n ∏_{i=1}^n (q^i − 1) / (1 + (q^i − 1)x) = ∑_{m ≥ 0} a_q(m) x^m.   (1)

In July 2017, Peter Bala conjectured on `OEIS A289315` [4], `OEIS A289314` [3], and `OEIS A005321` [12] that for q ∈ {2, 3, 4} (extended below to an arbitrary commutative ring R and q ∈ R), F_q(x) admits two infinite Stieltjes continued-fraction expansions:

> CF1:   F_q(x) = 1 / (1 − c_1(q)x / (1 − c_2(q)x / (1 − ···))),   with c_{2k−1}(q) = q^(k−1)(q^k − 1) and c_{2k}(q) = (q^k − 1)^2 (k ≥ 1),   (2)
>
> CF2:   F_q(x) = 1 + d_0(q)x / (1 − d_1(q)x / (1 − d_2(q)x / (1 − ···))),   with d_0(q) = q − 1, d_{2k−1}(q) = q^k(q^k − 1), and d_{2k}(q) = (q^(k+1) − 1)(q^k − 1) (k ≥ 1).   (3)

Unlike classical Heine ₂φ₁ ratio continued fractions [16, Chapter XVIII] or Euler-type ₂φ₀ series [13, Section 2.3], the variable x in (1) enters simultaneously inside every factor 1 + (q^i − 1)x and in the outer power x^n. Moreover, passing to z = x/(1 − x) via 1 + (q^i − 1)x = (1 − x)(1 + q^i z) encounters a degeneracy right at q = 2: the transformed series G_q(z) = F_q(z/(1 + z)) satisfies [z^2] (1 − G_q(z)⁻¹) = q(q − 1)(q − 2) = 0 at q = 2, so G_2(z) = 1 + z + z^2 + 7z^3 + ··· does not admit a regular Stieltjes continued fraction in z (Remark 5.3(a)).

In this paper we bypass formal variable substitutions and ring divisions altogether. Working directly over an arbitrary commutative ring R with any parameter q ∈ R, we expand a family of Rogers–Stieltjes catalytic column series C_k(x) in the rational basis B_n(x) = ∏_{i=1}^n x(1 + (q^i − 1)x)⁻¹ weighted by squared Gaussian q-binomials [n choose k]_q^2 ∏_{i=1}^{n−k} (q^i − 1), deduce a three-term x-adic recurrence from a division-free q-binomial absorption identity, and extract both continued fractions, their exact convergent remainder rates, and the closed Hankel determinants of F_q(x). All nine target statements in `Challenge.lean` are formalized and audited via `comparator.json` in Lean 4 (`v4.36.0`) against Mathlib (`v4.36.0`, arXiv categories `math.CO` and `cs.LO`).

**Theorem 1.1** (*Topological formal-sum bridge*). Over any commutative ring R equipped with any topology and any q ∈ R, the locally finite formal power series `fishburnGF q` ∈ R⟦X⟧ is the topological sum of `fishburnTerm q n` = X^n ∏_{i=1}^n (q^i − 1)(1 + (q^i − 1)X)⁻¹ in `PowerSeries.WithPiTopology` (`OeisA289315.fishburnGF_hasSum`).

**Theorem 1.2** (*Parametric resolution of Bala's CF1 and CF2 conjectures*). Let R be any commutative ring and let q ∈ R.
- (i) (*CF1*; `OeisA289315.bala_cf1_parametric`) There exists a sequence of formal power series G_m ∈ R⟦X⟧ (m ≥ 1) with G_1 = F_q, G_m(0) = 1, and G_m = (1 − c_m(q) X G_{m+1})⁻¹ for every m ≥ 1. Furthermore, the polynomial continuants (P^(1)_m, Q^(1)_m) of CF1 satisfy for every m ≥ 0:

  > F_q(X) Q^(1)_m(X) − P^(1)_m(X) = (∏_{j=1}^m c_j(q)) X^m + O(X^(m+1)).

- (ii) (*CF2*; `OeisA289315.bala_cf2_parametric`) There exists a sequence of formal power series D_m ∈ R⟦X⟧ (m ≥ 1) with F_q = 1 + d_0(q) X D_1, D_m(0) = 1, and D_m = (1 − d_m(q) X D_{m+1})⁻¹ for every m ≥ 1. Furthermore, the polynomial continuants (P^(2)_m, Q^(2)_m) of CF2 satisfy for every m ≥ 0:

  > F_q(X) Q^(2)_m(X) − P^(2)_m(X) = (∏_{j=0}^{m−1} d_j(q)) X^m + O(X^(m+1)).

**Theorem 1.3** (*Convergence of nested continued-fraction truncations*). Let R be any commutative ring equipped with any topology and let q ∈ R. Write `cf1TruncEval q n` and `cf2TruncEval q n` for the depth-n nested truncations of (2)–(3) in R⟦X⟧. Both sequences converge to F_q(X) along `Filter.atTop` in `PowerSeries.WithPiTopology` (`OeisA289315.bala_cf1_cf2_tendsto`), and their even-depth truncations and odd continuants coincide identically over R (`OeisA289315.bala_cf1_cf2_contraction_eq`).

**Theorem 1.4** (*Closed Hankel determinants*). Over any commutative ring R, for every q ∈ R and every m ∈ ℕ, the m × m Hankel matrix H_m(q) = ([X^(i+j)] F_q(X))_{0 ≤ i, j < m} satisfies

> det H_m(q) = ∏_{k=0}^{m−1} ∏_{r=1}^k (c_{2r−1}(q) c_{2r}(q)) = q^(m(m − 1)(m − 2)/6) ∏_{r=1}^{m−1} (q^r − 1)^(3(m − r))   (`OeisA289315.fishburn_hankel_det`).

**Corollary 1.5** (*OEIS specializations at q = 2, 3, 4 and all integers q ≥ 2*). For every integer q ≥ 2 and all d ≤ n, [X^d] `cf1TruncEval q n` = [X^d] `cf2TruncEval q n` = a_q(d), and both truncation sequences converge to F_q(X) in ℤ⟦X⟧, settling all six continued-fraction conjectures on `OEIS A005321` (q = 2), `OEIS A289314` (q = 3), and `OEIS A289315` (q = 4) (`OeisA289315.bala_oeis_a005321_a289314_a289315`).

**Prior work and scope of contribution.** Greenough [7] enumerated q = 2 unlabeled interval orders without duplicated holdings, Jovović [12] posted the explicit q = 2 rational-product o.g.f., and Jelínek [10, Theorem 2.1 and Corollary 2.4] proved (1) for general q ≥ 2; our Lean 4 formalization takes (1) as its algebraic starting point (citing Jelínek's combinatorial bijection as background and checking small-(q, n) matrix counts in `verify/verify_oeis_a289315.py`). Hwang, Jin, and Schlosser [9, Section 5.1, Table 1, and Section 5.2] tabulated F_q(z) across `A005321`, `A289314`, and `A289315` and proved saddle-point asymptotics a_q(n) ~ (q⁻¹; q⁻¹)_∞^2 q^(n(n+1)/2) and generalized Andresen–Kjeldsen recurrences without treating continued fractions; Zixuan He [8] gave a combinatorial core interpretation of those q = 2 Andresen–Kjeldsen polynomials; and Andrews and Jelínek [1] proved an earlier 2009 q-series conjecture of Bala on row-Fishburn matrices (`OEIS A158691`). The general connection between Stieltjes continued fractions, contracted Jacobi J-fractions, catalytic Stieltjes arrays, and Hankel determinants is classical from Stieltjes [15], Rogers [19], Wall [16, Chapters I and XI], and Flajolet [6] (see also [2, Section 1]); in particular, CF1 = CF2 alone is an elementary contraction identity. Moreover, over the rational function field ℚ(q), setting Q = q⁻¹, b = 1, c = −1, and Y = 1 − v in the classical q-Meixner polynomials of Koekoek and Swarttouw [18, Section 3.13, eqs. (3.13.1) and (3.13.4)] (a formal specialization outside the real positive-definite orthogonality interval c > 0) recovers the monic Jacobi recurrence parameters b_k(q), λ_k(q) and the moment functional of F_q(x) via (1; Q)_n = 0 (n > 0), from which polynomial coefficient identities specialize to commutative rings (Remark 3.6). While we found no prior explicit resolution linking this specialization to Bala's 2017 OEIS conjectures, the mathematical contribution here lies in constructing an explicit, self-contained, division-free rational-basis proof directly in R⟦X⟧ over any commutative ring R and verifying the complete development in Lean 4. Full audit details appear in Section 8.

---

## 2. Definitions and Conventions

We record the algebraic conventions fixed in `Challenge.lean` and `OeisA289315/Defs.lean` within namespace `OeisA289315`.

**Definition 2.1** (*Generating series, continued fractions, and Hankel matrices*). Let R be a commutative ring and let q ∈ R. Write R[X] and R⟦X⟧ for the univariate polynomial and formal power series rings over R. For any u ∈ R⟦X⟧ with constant coefficient u(0) = 1, write u⁻¹ = `invOfUnit u 1` ∈ R⟦X⟧ for the canonical formal power series inverse satisfying u · u⁻¹ = u⁻¹ · u = 1.
1. For n ∈ ℕ, define `fishburnTerm q n` = X^n ∏_{i=0}^{n−1} (q^(i+1) − 1)(1 + (q^(i+1) − 1)X)⁻¹ ∈ R⟦X⟧, and define F_q(X) = `fishburnGF q` ∈ R⟦X⟧ coefficientwise by setting [X^d] F_q(X) equal to ∑_{n=0}^d [X^d] `fishburnTerm q n`. For q ∈ ℤ, set a_q(n) = `fishburnSeq q n` = [X^n] F_q(X), with abbreviations `a005321` = a_2, `a289314` = a_3, and `a289315` = a_4.
2. Define `cf1Coeff q 0` = 0 and, for m ≥ 1, c_m(q) = `cf1Coeff q m` = q^⌊m/2⌋(q^(⌊m/2⌋+1) − 1) when m is odd and (q^(m/2) − 1)^2 when m is even. Define d_0(q) = `cf2Coeff q 0` = q − 1 and, for m ≥ 1, d_m(q) = `cf2Coeff q m` = q^(⌊m/2⌋+1)(q^(⌊m/2⌋+1) − 1) when m is odd and (q^(m/2+1) − 1)(q^(m/2) − 1) when m is even.
3. For any sequence c : ℕ → R, define the nested finite Stieltjes tail recursively by `sFracTailEval c k 0` = 1 and `sFracTailEval c k (n + 1)` = (1 − c(k) X `sFracTailEval c (k + 1) n`)⁻¹, which is well-defined because the denominator always has constant coefficient 1. Set `cf1TruncEval q n` = `sFracTailEval (c(q)) 1 n`, `cf2TruncEval q 0` = 1, and `cf2TruncEval q (n + 1)` = 1 + d_0(q) X `sFracTailEval (d(q)) 1 n`.
4. Define the polynomial continuants (P^(1)_m, Q^(1)_m) ∈ R[X]^2 of CF1 by (P^(1)_0, Q^(1)_0) = (0, 1), (P^(1)_1, Q^(1)_1) = (1, 1), and P^(1)_{m+2} = P^(1)_{m+1} − c_{m+1}(q) X P^(1)_m, Q^(1)_{m+2} = Q^(1)_{m+1} − c_{m+1}(q) X Q^(1)_m. Define (P^(2)_m, Q^(2)_m) ∈ R[X]^2 of CF2 by (P^(2)_0, Q^(2)_0) = (0, 1), (P^(2)_1, Q^(2)_1) = (1, 1), (P^(2)_2, Q^(2)_2) = (1 + d_0(q)X, 1), and P^(2)_{m+3} = P^(2)_{m+2} − d_{m+1}(q) X P^(2)_{m+1}, Q^(2)_{m+3} = Q^(2)_{m+2} − d_{m+1}(q) X Q^(2)_{m+1}.
5. For m ∈ ℕ, define the m × m Hankel matrix H_m(q) = `fishburnHankel q m` ∈ R^(m × m) with entries (H_m(q))_{i,j} = [X^(i+j)] F_q(X) for 0 ≤ i, j < m.

**Proposition 2.2** (*Restatement of Theorem 1.1*). Over any commutative ring R equipped with any topology and any q ∈ R, the product-topology formal power series space `PowerSeries.WithPiTopology` satisfies `HasSum (fishburnTerm q) (fishburnGF q)`.

*Proof.* Because `fishburnTerm q n` carries the factor X^n, we have [X^d] `fishburnTerm q n` = 0 whenever n > d. Consequently, for every finite set S ⊆ ℕ containing {0, 1, …, d}, [X^d] ∑_{n ∈ S} `fishburnTerm q n` = ∑_{n=0}^d [X^d] `fishburnTerm q n` = [X^d] `fishburnGF q`. In `PowerSeries.WithPiTopology` (the product topology across coefficient coordinates), convergence of a net of power series is equivalent to coordinatewise convergence of each degree-d coefficient; since the d-th coefficient of the finite-set partial sums is eventually constant and equal to [X^d] `fishburnGF q` in every topology on R, `HasSum` follows. ∎

**Proposition 2.3** (*OEIS prefixes and degenerate boundary evaluations*). In ℤ and ℤ⟦X⟧ (`OeisA289315.fishburn_initial_values_and_boundary_locks`):
- (i) For the OEIS specializations at q = 2, 3, 4: (a_2(0), …, a_2(5)) = (1, 1, 2, 10, 122, 3346), (a_3(0), …, a_3(5)) = (1, 2, 12, 264, 19632, 4606752), and (a_4(0), …, a_4(5)) = (1, 3, 36, 2052, 505764, 511718148).
- (ii) F_1(X) = 1, F_0(X) = 1 − X, and (1 − 2X) F_{−1}(X) = 1 − 4X.

*Proof.* Part (i) expands the finite sum ∑_{n=0}^d [X^d] `fishburnTerm q n` for 0 ≤ d ≤ 5 using (1 + uX)⁻¹ = ∑_{r ≥ 0} (−u)^r X^r. For (ii), at q = 1 every factor q^i − 1 = 0 kills n ≥ 1, leaving F_1(X) = 1. At q = 0, q^i − 1 = −1 gives `fishburnTerm 0 n` = (−X)^n (1 − X)^(−n); for n = 0 this is 1, while for n ≥ 1 the identity ∑_{n=1}^d (−X)^n (1 − X)^(−n) ≡ −X (mod X^(d+1)) telescopes via (−X/(1 − X)) / (1 + X/(1 − X)) = −X, giving F_0(X) = 1 − X. At q = −1, odd i = 1 has (−1)^1 − 1 = −2 whereas i = 2 has (−1)^2 − 1 = 0, so every term with n ≥ 2 vanishes identically and F_{−1}(X) = 1 − 2X(1 − 2X)⁻¹, whence (1 − 2X) F_{−1}(X) = 1 − 4X. ∎

**Table 1.** Initial terms a_q(n) = [X^n] F_q(X) and Stieltjes partial numerators c_m(q) (CF1) and d_m(q) (CF2) across degenerate and OEIS specializations.

| q | Series / OEIS | Initial coefficients a_q(0), …, a_q(6) | c_1, …, c_6 (CF1) | d_0, …, d_5 (CF2) |
|---:|:---|:---|:---|:---|
| −1 | (1 − 4x)/(1 − 2x) | 1, −2, −4, −8, −16, −32, −64 | −2, 4, 0, 0, −2, 4 | −2, 2, 0, 0, 0, 2 |
| 0 | 1 − x | 1, −1, 0, 0, 0, 0, 0 | −1, 1, 0, 1, 0, 1 | −1, 0, 1, 0, 1, 0 |
| 1 | 1 | 1, 0, 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0, 0 |
| 2 | `A005321` | 1, 1, 2, 10, 122, 3,346, 196,082 | 1, 1, 6, 9, 28, 49 | 1, 2, 3, 12, 21, 56 |
| 3 | `A289314` | 1, 2, 12, 264, 19,632, 4,606,752, 3,311,447,232 | 2, 4, 24, 64, 234, 676 | 2, 6, 16, 72, 208, 702 |
| 4 | `A289315` | 1, 3, 36, 2,052, 505,764, 511,718,148, 2,088,275,673,636 | 3, 9, 60, 225, 1008, 3969 | 3, 12, 45, 240, 945, 4032 |

**Remark 2.4** (*Remainder sign conventions and order lower bound*). In Wall's additive S-fraction 1/(1 + a_1 X/(1 + a_2 X/···)) with continuants P_{m+1} = P_m + a_m X P_{m−1}, the convergent remainder has degree-m coefficient (−1)^m ∏_{j=1}^m a_j [16, Chapter I]. For Bala's pure subtractive fraction CF1, a_j = −c_j (j ≥ 1), so (−1)^m ∏_{j=1}^m (−c_j) = +∏_{j=1}^m c_j; at q = 4 and m = 1, P^(1)_1 = Q^(1)_1 = 1 gives F_4(X) Q^(1)_1(X) − P^(1)_1(X) = +3X + 36X^2 + ··· = +c_1(4) X + O(X^2) (`Audit.audit_cf1_sign_lock_q4_m1`). By contrast, CF2 has a positive additive head +d_0 X (P^(2)_2 = 1 + d_0 X, Q^(2)_2 = 1, so F_q Q^(2)_1 − P^(2)_1 = F_q − 1 = +d_0 X + O(X^2) at m = 1) followed by subtractive denominator steps −d_1 X, −d_2 X, …, which likewise yields +(∏_{j=0}^{m−1} d_j) X^m + O(X^(m+1)) as derived directly in Theorem 4.4. Over an arbitrary commutative ring R (for example at q ∈ {1, 0, −1} or in rings with zero divisors), the product ∏_{j=1}^m c_j(q) or ∏_{j=0}^{m−1} d_j(q) can vanish, in which case order(F_q Q^(i)_m − P^(i)_m) strictly exceeds m.

---

## 3. Catalytic Rational-Basis Derivation

Throughout this section, R is an arbitrary commutative ring and q ∈ R. Our strategy is to embed F_q(X) as column k = 0 of a family of formal power series C_k(X) ∈ R⟦X⟧ (k ≥ 0) defined explicitly in a rational-product basis, prove a three-term X-adic recurrence for C_k(X) without dividing in R, and pass to unit ratios. Figure 1 summarizes the logical dependencies.

**Figure 1** (*Division-free proof architecture over an arbitrary commutative ring R; rendered via TikZ in `paper.pdf`*):
- **Inputs:** Rational basis B_n(X) and shift B_{n+1} = X(B_n − (q^(n+1) − 1)B_{n+1}) (Lemma 3.1), combined with Gaussian q-binomial absorption (q^(k+1) − 1)[m choose k+1]_q = (q^(m−k) − 1)[m choose k]_q (`qBinom_absorption`, Lemma 3.2).
- **Core recurrence:** Catalytic weight step (`catWeight_step`, Lemma 3.3) and shifted unit column series C̃_k(X) (`catColSeries_rec` and `catUnitSeries_rec`, Proposition 3.4).
- **Outputs:** Zero-division unit tails J_k, G_m, D_m and convergent remainder rates for CF1 and CF2 (Theorem 1.2), alongside the Rogers–Stieltjes L_m D_m L_m^T factorization for det H_m(q) (Theorem 1.4).

**Lemma 3.1** (*Rational-product basis and shift identity*). For i ≥ 1, set Δ_i(X) = 1 + (q^i − 1)X ∈ R⟦X⟧, and for n ∈ ℕ define B_n(X) = ∏_{i=1}^n (X Δ_i(X)⁻¹) ∈ R⟦X⟧ and φ_n(q) = ∏_{i=1}^n (q^i − 1) ∈ R, with B_0(X) = 1 and φ_0(q) = 1. Then:
- (i) [X^d] B_n(X) = 0 for all d < n, [X^n] B_n(X) = 1, and `fishburnTerm q n` = φ_n(q) B_n(X).
- (ii) For every n ∈ ℕ, B_{n+1}(X) = X(B_n(X) − (q^(n+1) − 1) B_{n+1}(X)).

*Proof.* Since B_n(X) = X^n ∏_{i=1}^n Δ_i(X)⁻¹ and each Δ_i(X)⁻¹ has constant term 1, [X^d] B_n(X) = 0 for d < n and [X^n] B_n(X) = 1; factoring ∏_{i=1}^n (q^i − 1) out of `fishburnTerm q n` gives φ_n(q) B_n(X). For (ii), B_{n+1}(X) = B_n(X) X Δ_{n+1}(X)⁻¹; multiplying by Δ_{n+1}(X) = 1 + (q^(n+1) − 1)X gives (1 + (q^(n+1) − 1)X) B_{n+1}(X) = X B_n(X), which rearranges to (ii). ∎

**Lemma 3.2** (*Division-free Gaussian q-binomial absorption*). Define [n choose k]_q ∈ R recursively by [n choose 0]_q = 1, [0 choose k+1]_q = 0, and

> [n+1 choose k+1]_q = q^(k+1) [n choose k+1]_q + [n choose k]_q.   (4)

Then [n choose n]_q = 1, [n choose k]_q = 0 for k > n, and for all m, k ∈ ℕ with k ≤ m:

> (q^(k+1) − 1) [m choose k+1]_q = (q^(m−k) − 1) [m choose k]_q   (`OeisA289315.qBinom_absorption`).   (5)

*Proof.* Induction on n gives [n choose k]_q = 0 for k > n and [n+1 choose n+1]_q = q^(n+1) · 0 + [n choose n]_q = 1. We prove (5) by induction on m. For m = 0, k ≤ 0 forces k = 0, where both sides equal 0. Assume (5) holds for m and let k ≤ m + 1. If k = m + 1, both sides vanish since [m+1 choose m+2]_q = 0 and q^0 − 1 = 0. If k = 0, expanding (4) at k = 0 gives (q − 1)[m+1 choose 1]_q = q(q − 1)[m choose 1]_q + (q − 1) = q(q^m − 1) + (q − 1) = q^(m+1) − 1 = (q^(m+1) − 1)[m+1 choose 0]_q. Finally, if k = j + 1 ≤ m, expand both sides via (4):
- (q^(j+2) − 1)[m+1 choose j+2]_q = q^(j+2)(q^(j+2) − 1)[m choose j+2]_q + (q^(j+2) − 1)[m choose j+1]_q,
- (q^(m−j) − 1)[m+1 choose j+1]_q = q^(j+1)(q^(m−j) − 1)[m choose j+1]_q + (q^(m−j) − 1)[m choose j]_q.

Applying the induction hypothesis at j + 1 ≤ m replaces (q^(j+2) − 1)[m choose j+2]_q by (q^(m−j−1) − 1)[m choose j+1]_q, and applying it at j ≤ m replaces (q^(m−j) − 1)[m choose j]_q by (q^(j+1) − 1)[m choose j+1]_q. Both expressions then become polynomial multiples of [m choose j+1]_q with identical coefficients: q^(j+2)(q^(m−j−1) − 1) + (q^(j+2) − 1) = q^(m+1) − 1 = q^(j+1)(q^(m−j) − 1) + (q^(j+1) − 1). ∎

**Lemma 3.3** (*Three-term catalytic weight recurrence*). For m, k ∈ ℕ, define the catalytic weight w_{m,k} = `catWeight q m k` ∈ R by w_{m,k} = [m choose k]_q^2 φ_{m−k}(q) for k ≤ m and 0 for k > m, and define the contracted Jacobi parameters for all k ≥ 0 by b_k(q) = (q^k − 1)^2 + q^k(q^(k+1) − 1) and λ_{k+1}(q) = c_{2k+1}(q) c_{2k+2}(q) = q^k(q^(k+1) − 1)^3. Notice that at k = 0, b_0(q) = q − 1 = c_1(q), while for k ≥ 1, b_k(q) = c_{2k}(q) + c_{2k+1}(q). Then for all m, k ∈ ℕ (interpreting w_{m,−1} = 0 at k = 0):

> w_{m+1,k} − (q^m − 1) w_{m,k} = w_{m,k−1} + b_k(q) w_{m,k} + λ_{k+1}(q) w_{m,k+1}   (`OeisA289315.catWeight_step`).   (6)

*Proof.* We check four exhaustive index regimes:
1. If k > m + 1, every weight in (6) vanishes, giving 0 = 0.
2. If k = m + 1, w_{m+1,m+1} = 1, w_{m,m+1} = 0, w_{m,m} = 1, and w_{m,m+2} = 0, giving 1 − 0 = 1 + 0 + 0.
3. If k = 0, w_{m+1,0} = φ_{m+1}(q) = (q^(m+1) − 1) w_{m,0} and b_0(q) = q − 1. For m = 0, w_{0,1} = 0 and (q − 1) − 0 = (q − 1) + 0. For m ≥ 1, Lemma 3.2 at k = 0 gives (q − 1)[m choose 1]_q = q^m − 1, so λ_1(q) w_{m,1} = (q − 1)^3 [m choose 1]_q^2 φ_{m−1}(q) = (q − 1)(q^m − 1)^2 φ_{m−1}(q) = (q − 1)(q^m − 1) w_{m,0}, matching w_{m+1,0} − (q^m − 1)w_{m,0} = ((q^(m+1) − 1) − (q^m − 1))w_{m,0} = ((q − 1) + (q − 1)(q^m − 1))w_{m,0}.
4. If 1 ≤ k ≤ m, we evaluate λ_{k+1}(q) w_{m,k+1} and w_{m+1,k} separately. When k = m, both w_{m,k+1} and (q^(k+1) − 1)(q^m − q^k)w_{m,k} vanish; when k < m, squaring (5) gives (q^(k+1) − 1)^2 [m choose k+1]_q^2 = (q^(m−k) − 1)^2 [m choose k]_q^2, and multiplying by q^k(q^(k+1) − 1)φ_{m−k−1}(q) with (q^(m−k) − 1)φ_{m−k−1}(q) = φ_{m−k}(q) yields λ_{k+1}(q) w_{m,k+1} = q^k(q^(k+1) − 1)(q^(m−k) − 1) w_{m,k} = (q^(k+1) − 1)(q^m − q^k) w_{m,k}. Meanwhile, expanding [m+1 choose k]_q^2 = (q^k [m choose k]_q + [m choose k−1]_q)^2, multiplying by φ_{m+1−k}(q) = (q^(m+1−k) − 1)φ_{m−k}(q), and rewriting the cross term via (q^(m+1−k) − 1)[m choose k−1]_q = (q^k − 1)[m choose k]_q (Lemma 3.2 at k − 1 ≤ m) gives w_{m+1,k} = (q^(2k)(q^(m+1−k) − 1) + 2q^k(q^k − 1)) w_{m,k} + w_{m,k−1} = q^k(q^(m+1) + q^k − 2) w_{m,k} + w_{m,k−1}. In R[q], q^k(q^(m+1) + q^k − 2) − (q^m − 1) = b_k(q) + (q^(k+1) − 1)(q^m − q^k) holds identically, establishing (6). ∎

**Proposition 3.4** (*Catalytic column and shifted unit series recurrences*). For each k ∈ ℕ, define C_k(X) = `catColSeries q k` ∈ R⟦X⟧ coefficientwise by [X^d] C_k(X) = ∑_{n=0}^d w_{n,k} [X^d] B_n(X), and define the shifted series C̃_k(X) = `catUnitSeries q k` ∈ R⟦X⟧ by [X^d] C̃_k(X) = [X^(d+k)] C_k(X).
- (i) (`OeisA289315.catColSeries_rec`) C_0(X) = F_q(X), [X^d] C_k(X) = 0 for d < k, [X^k] C_k(X) = 1, and for all k ≥ 0 (with C_{−1} = 0): (1 − b_k(q) X) C_k(X) − λ_{k+1}(q) X C_{k+1}(X) = δ_{k,0} + X C_{k−1}(X).
- (ii) (`OeisA289315.catUnitSeries_rec`) For every k ≥ 0, C_k(X) = X^k C̃_k(X), C̃_k(0) = 1, (1 − b_0(q) X) C̃_0(X) − λ_1(q) X^2 C̃_1(X) = 1, and (1 − b_k(q) X) C̃_k(X) − λ_{k+1}(q) X^2 C̃_{k+1}(X) = C̃_{k−1}(X) for every k ≥ 1.

*Proof.* Since w_{n,0} = φ_n(q), C_0(X) = F_q(X) by Lemma 3.1(i). Because w_{n,k} = 0 for n < k and [X^d] B_n(X) = 0 for d < n, every summand of C_k(X) vanishes in degrees d < k, while at d = k only n = k contributes w_{k,k}[X^k] B_k(X) = 1. Next, using w_{0,k} = δ_{k,0}, Lemma 3.1(ii) (B_{m+1} = X B_m − (q^(m+1) − 1) X B_{m+1}), an index shift on the locally finite sum, and Lemma 3.3, C_k(X) − δ_{k,0} = ∑_{m ≥ 0} w_{m+1,k} B_{m+1}(X) = X ∑_{m ≥ 0} (w_{m+1,k} − (q^m − 1) w_{m,k}) B_m(X) = X C_{k−1}(X) + b_k(q) X C_k(X) + λ_{k+1}(q) X C_{k+1}(X), proving (i). Part (ii) follows on writing C_r(X) = X^r C̃_r(X) and comparing coefficients at degree d + k to cancel X^k. ∎

**Corollary 3.5** (*Zero-division unit tail-series unfoldings*). Set J_0(X) = C̃_0(X) = F_q(X) and J_k(X) = C̃_k(X) C̃_{k−1}(X)⁻¹ ∈ R⟦X⟧ for k ≥ 1.
- (i) For every k ≥ 0, J_k(0) = 1 and J_k(X) = (1 − b_k(q) X − λ_{k+1}(q) X^2 J_{k+1}(X))⁻¹.
- (ii) Define G_1(X) = J_0(X), and for k ≥ 1 set G_{2k}(X) = 1 + c_{2k}(q) X J_k(X) and G_{2k+1}(X) = J_k(X) G_{2k}(X)⁻¹. Then G_1(X) = F_q(X), G_m(0) = 1, and G_m = (1 − c_m(q) X G_{m+1})⁻¹ for every m ≥ 1.
- (iii) Define J̃_k(X) = G_{2k+1}(X) G_{2k+2}(X) (k ≥ 0), D_1(X) = J̃_0(X), and for k ≥ 1 set D_{2k}(X) = 1 + d_{2k}(q) X J̃_k(X) and D_{2k+1}(X) = J̃_k(X) D_{2k}(X)⁻¹. Then F_q(X) = 1 + d_0(q) X D_1(X), D_m(0) = 1, and D_m = (1 − d_m(q) X D_{m+1})⁻¹ for every m ≥ 1.

*Proof.* For (i), multiplying Proposition 3.4(ii) by C̃_k(X)⁻¹ yields (1 − b_k X) − λ_{k+1} X^2 J_{k+1} = J_k⁻¹. For (ii), G_m(0) = 1 is immediate. At even index 2k (k ≥ 1), G_{2k}(1 − c_{2k} X G_{2k+1}) = G_{2k} − c_{2k} X J_k = 1. At m = 1, 1 − c_1 X G_2 = 1 − c_1 X(1 + c_2 X J_1) = 1 − b_0 X − λ_1 X^2 J_1 = J_0⁻¹ = G_1⁻¹. At odd index 2k + 1 (k ≥ 1), using b_k = c_{2k} + c_{2k+1} and λ_{k+1} = c_{2k+1} c_{2k+2}, G_{2k+1}⁻¹ = J_k⁻¹(1 + c_{2k} X J_k) = J_k⁻¹ + c_{2k} X = 1 − c_{2k+1} X(1 + c_{2k+2} X J_{k+1}) = 1 − c_{2k+1} X G_{2k+2}. For (iii), G_1 = (1 − c_1 X G_2)⁻¹ implies F_q = G_1 = 1 + c_1 X G_1 G_2 = 1 + d_0 X J̃_0 = 1 + d_0 X D_1. Moreover, using G_{2k+1}⁻¹ = 1 − c_{2k+1} X G_{2k+2} and G_{2k+2}⁻¹ = 1 − c_{2k+2} X G_{2k+3}, J̃_k⁻¹ = G_{2k+2}⁻¹ − c_{2k+1} X = 1 − (c_{2k+1} + c_{2k+2})X − c_{2k+2} c_{2k+3} X^2 J̃_{k+1}. Because c_1 + c_2 = d_1, c_{2k+1} + c_{2k+2} = d_{2k} + d_{2k+1} (k ≥ 1), and c_{2k+2} c_{2k+3} = d_{2k+1} d_{2k+2} (k ≥ 0) hold identically in R[q], repeating the argument of (ii) with (d_{2k}, d_{2k+1}, J̃_k) in place of (c_{2k}, c_{2k+1}, J_k) yields D_m = (1 − d_m X D_{m+1})⁻¹ for all m ≥ 1. ∎

**Remark 3.6** (*Classical q-Meixner specialization over ℚ(q)*). Over the rational function field ℚ(q), the Jacobi fraction of Corollary 3.5(i) also arises as a formal specialization of the q-Meixner polynomials in the q-Askey scheme [18, Section 3.13, eqs. (3.13.1) and (3.13.4)]: setting Q = q⁻¹, b = 1, c = −1, and Y = 1 − v in M_n(v; b, c; Q) = ₂φ₁(Q^(−n), v; bQ; Q, −Q^(n+1)/c) yields monic polynomials p_n(Y) obeying Y p_k(Y) = p_{k+1}(Y) + b_k(q) p_k(Y) + λ_k(q) p_{k−1}(Y). Because ∏_{i=0}^{n−1} (Y + q^i − 1) = q^(n(n−1)/2) (v; Q)_n for v = 1 − Y, the Newton resolvent expansion in the basis B_n(X) sends (v; Q)_n under the moment functional L(Y^m) = [X^m] F_q(X) to Q^(−n)(Q; Q)_n; applying L to (3.13.1) produces the terminating q-binomial identity (1; Q)_n = 0 for n > 0, identifying L as the formal orthogonality functional (outside the real positive-definite orthogonality regime c > 0, 0 < bQ < 1), after which universal ℤ[q] coefficient identities specialize to commutative rings. Constructing C_k(X) directly in R⟦X⟧ via Lemmas 3.1–3.3 avoids fraction-field localizations, Q = q⁻¹ inversions, and universal-ring transfer boilerplate in Lean 4.

---

## 4. Continuants, Contractions, and Convergence

We next connect the nested finite evaluations `cf1TruncEval` and `cf2TruncEval` to the polynomial continuants of Definition 2.1(4) and establish the exact X^m-adic remainder identities.

**Proposition 4.1** (*Continuant bridge and unit denominators*). For every commutative ring R and every q ∈ R (`OeisA289315.bala_continuant_eval_bridge`):
- (i) [X^0] Q^(1)_m = 1 and [X^0] Q^(2)_m = 1 for every m ∈ ℕ.
- (ii) For every n ∈ ℕ, `cf1TruncEval q n` = P^(1)_{n+1} (Q^(1)_{n+1})⁻¹ and `cf2TruncEval q n` = P^(2)_{n+1} (Q^(2)_{n+1})⁻¹ in R⟦X⟧.

*Proof.* Part (i) holds at m = 0, 1 (and m = 2 for Q^(2)) by definition and propagates to m + 2 (respectively m + 3) because subtracting c X Q does not alter the constant term. For (ii), define the shifted continuant pairs (A_n(k), B_n(k)) ∈ R[X]^2 for any sequence c : ℕ → R by (A_0(k), B_0(k)) = (1, 1) and (A_{n+1}(k), B_{n+1}(k)) = (B_n(k + 1), B_n(k + 1) − c(k) X A_n(k + 1)). Induction on n shows B_n(k)(0) = 1 and `sFracTailEval c k n` = A_n(k) B_n(k)⁻¹: at n + 1, (1 − c(k) X A_n(k + 1) B_n(k + 1)⁻¹)⁻¹ = B_n(k + 1)(B_n(k + 1) − c(k) X A_n(k + 1))⁻¹ = A_{n+1}(k) B_{n+1}(k)⁻¹. Matrix continuant associativity identifies (A_n(1), B_n(1)) for c(q) with (P^(1)_{n+1}, Q^(1)_{n+1}), and identifies (B_n(1) + d_0(q) X A_n(1), B_n(1)) for d(q) with (P^(2)_{n+2}, Q^(2)_{n+2}), completing (ii). ∎

**Proposition 4.2** (*Odd contraction equality CF1 = CF2*). For every commutative ring R, q ∈ R, and k ∈ ℕ, (P^(1)_{2k+1}, Q^(1)_{2k+1}) = (P^(2)_{2k+1}, Q^(2)_{2k+1}) in R[X]^2 and `cf1TruncEval q (2k)` = `cf2TruncEval q (2k)` in R⟦X⟧ (`OeisA289315.bala_cf1_cf2_contraction_eq`).

*Proof.* At k = 0, (P^(1)_1, Q^(1)_1) = (1, 1) = (P^(2)_1, Q^(2)_1). At k = 1, P^(1)_2 = 1 and Q^(1)_2 = 1 − c_1 X give P^(1)_3 = P^(1)_2 − c_2 X P^(1)_1 = 1 − c_2 X and Q^(1)_3 = 1 − (c_1 + c_2)X, while P^(2)_3 = (1 + d_0 X) − d_1 X = 1 + (d_0 − d_1)X and Q^(2)_3 = 1 − d_1 X; since d_0 = c_1 and d_1 = c_1 + c_2, we have d_0 − d_1 = −c_2 and (P^(1)_3, Q^(1)_3) = (P^(2)_3, Q^(2)_3). Generally, eliminating even-index continuants from the three-term recurrences produces the identical two-step relation for both Y_k = P^(i)_{2k+1} and Y_k = Q^(i)_{2k+1} (k ≥ 1): Y_{k+1} = (1 − (c_{2k+1} + c_{2k+2})X) Y_k − c_{2k} c_{2k+1} X^2 Y_{k−1} = (1 − (d_{2k} + d_{2k+1})X) Y_k − d_{2k−1} d_{2k} X^2 Y_{k−1}, since c_{2k+1} + c_{2k+2} = d_{2k} + d_{2k+1} and c_{2k} c_{2k+1} = d_{2k−1} d_{2k} in R[q]. Two-step induction gives (P^(1)_{2k+1}, Q^(1)_{2k+1}) = (P^(2)_{2k+1}, Q^(2)_{2k+1}), and Proposition 4.1(ii) at n = 2k gives `cf1TruncEval q (2k)` = `cf2TruncEval q (2k)`. ∎

**Lemma 4.3** (*Even J-fraction continuant contraction*). Define (P^J_k, Q^J_k) ∈ R[X]^2 by (P^J_0, Q^J_0) = (0, 1), (P^J_1, Q^J_1) = (1, 1 − b_0(q)X), and Y^J_{k+1} = (1 − b_k(q)X) Y^J_k − λ_k(q) X^2 Y^J_{k−1} for k ≥ 1. Then (P^(1)_{2k}, Q^(1)_{2k}) = (P^J_k, Q^J_k) for all k ≥ 0, and

> F_q(X) Q^J_k(X) − P^J_k(X) = (∏_{j=1}^{2k} c_j(q)) X^(2k) C̃_k(X).   (7)

*Proof.* Eliminating odd continuants Y^(1)_{2k−1} from Y^(1)_{2k+2} = Y^(1)_{2k+1} − c_{2k+1} X Y^(1)_{2k} and Y^(1)_{2k+1} = Y^(1)_{2k} − c_{2k} X Y^(1)_{2k−1} gives Y^(1)_{2k+2} = (1 − (c_{2k} + c_{2k+1})X) Y^(1)_{2k} − c_{2k−1} c_{2k} X^2 Y^(1)_{2k−2}, matching (P^J_k, Q^J_k). Next, we prove (7) by two-step induction on k. At k = 0, F_q · 1 − 0 = F_q = C̃_0. At k = 1, Proposition 3.4(ii) gives F_q(1 − b_0 X) − 1 = λ_1 X^2 C̃_1 = c_1 c_2 X^2 C̃_1. For k → k + 1 (k ≥ 1), setting R_r = F_q Q^J_r − P^J_r and applying Proposition 3.4(ii) yields R_{k+1} = (1 − b_k X) R_k − λ_k X^2 R_{k−1} = (∏_{j=1}^{2k} c_j) X^(2k) ((1 − b_k X) C̃_k − C̃_{k−1}) = (∏_{j=1}^{2k+2} c_j) X^(2k+2) C̃_{k+1}. ∎

**Theorem 4.4** (*Proof of Theorem 1.2*). Statements (i) and (ii) of Theorem 1.2 hold for every commutative ring R and q ∈ R.

*Proof.* Corollary 3.5(ii)–(iii) constructs the unit tail sequences G_m and D_m. It remains to prove the convergent remainder formulas. For CF1, write E^(1)_m = F_q Q^(1)_m − P^(1)_m. When m = 2k is even, Lemma 4.3 gives E^(1)_{2k} = (∏_{j=1}^{2k} c_j) X^(2k) C̃_k(X); since C̃_k(0) = 1, [X^d] E^(1)_{2k} = 0 for d < 2k (hence order(E^(1)_{2k}) ≥ 2k) and [X^(2k)] E^(1)_{2k} = ∏_{j=1}^{2k} c_j. When m = 2k + 1 is odd, rearranging Y^(1)_{2k+2} = Y^(1)_{2k+1} − c_{2k+1} X Y^(1)_{2k} as Y^(1)_{2k+1} = Y^(1)_{2k+2} + c_{2k+1} X Y^(1)_{2k} gives E^(1)_{2k+1} = E^(1)_{2k+2} + c_{2k+1} X E^(1)_{2k} = (∏_{j=1}^{2k+1} c_j) X^(2k+1) (C̃_k(X) + c_{2k+2} X C̃_{k+1}(X)), whose parenthesis has constant term C̃_k(0) = 1, establishing (i) for all m ≥ 0.

For CF2, write E^(2)_m = F_q Q^(2)_m − P^(2)_m. At m = 0, E^(2)_0 = F_q has constant term 1 = ∏_{j ∈ ∅} d_j. For odd m = 2k + 1, Proposition 4.2 gives E^(2)_{2k+1} = E^(1)_{2k+1}, and induction on k using d_0 = c_1 and d_{2r−1} d_{2r} = c_{2r} c_{2r+1} gives ∏_{j=0}^{2k} d_j = ∏_{j=1}^{2k+1} c_j. Finally, for even m = 2k + 2 (k ≥ 0), rearranging Y^(2)_{2k+3} = Y^(2)_{2k+2} − d_{2k+1} X Y^(2)_{2k+1} as Y^(2)_{2k+2} = Y^(2)_{2k+3} + d_{2k+1} X Y^(2)_{2k+1} gives E^(2)_{2k+2} = E^(2)_{2k+3} + d_{2k+1} X E^(2)_{2k+1} = (∏_{j=0}^{2k+1} d_j) X^(2k+2) (U_k(X) + d_{2k+2} X U_{k+1}(X)), where U_r(X) = C̃_r(X) + c_{2r+2} X C̃_{r+1}(X) satisfies U_r(0) = 1. Thus [X^d] E^(2)_m = 0 for d < m and [X^m] E^(2)_m = ∏_{j=0}^{m−1} d_j for every m ≥ 0. ∎

**Corollary 4.5** (*Proof of Theorem 1.3 and Corollary 1.5*). For every commutative ring R, q ∈ R, and d ≤ n, [X^d] `cf1TruncEval q n` = [X^d] `cf2TruncEval q n` = [X^d] F_q(X); hence both truncation sequences converge to F_q(X) in `PowerSeries.WithPiTopology` for any topology on R, and Corollary 1.5 follows on specializing R = ℤ at q ≥ 2 and q ∈ {2, 3, 4}.

*Proof.* By Proposition 4.1 and Theorem 1.2, for i ∈ {1, 2}, F_q(X) − `cfiTruncEval q n` = (F_q(X) Q^(i)_{n+1}(X) − P^(i)_{n+1}(X))(Q^(i)_{n+1}(X))⁻¹ is divisible by X^(n+1), so its degree-d coefficient vanishes whenever d ≤ n. Coordinatewise eventual constancy implies convergence in `PowerSeries.WithPiTopology`. ∎

---

## 5. Rogers–Stieltjes Array, Hankel Determinants, and Companion Remarks

Extracting coefficients from the catalytic column series C_k(X) yields an explicit unit lower-triangular Rogers–Stieltjes array and the closed Hankel determinants of F_q(X).

**Lemma 5.1** (*Rogers–Stieltjes matrix orthogonality*). Define R_{m,k}(q) = [X^m] C_k(X) ∈ R and Λ_k(q) = ∏_{r=1}^k λ_r(q) ∈ R (Λ_0(q) = 1). Then R_{0,k}(q) = δ_{k,0}, R_{m,k}(q) = 0 for k > m, R_{m,m}(q) = 1, R_{m,0}(q) = [X^m] F_q(X), and for all m, k ≥ 0:

> R_{m+1,k}(q) = R_{m,k−1}(q) + b_k(q) R_{m,k}(q) + λ_{k+1}(q) R_{m,k+1}(q).   (8)

Consequently, for all i, j ∈ ℕ,

> [X^(i+j)] F_q(X) = R_{i+j,0}(q) = ∑_{k=0}^{min(i,j)} R_{i,k}(q) Λ_k(q) R_{j,k}(q).   (9)

*Proof.* Proposition 3.4(i) gives the support, unit diagonal, k = 0 column, and recurrence (8) on extracting [X^(m+1)]. We prove R_{i+j,0} = ∑_{k ≥ 0} R_{i,k} Λ_k R_{j,k} (finitely supported since R_{i,k} = 0 for k > i and R_{j,k} = 0 for k > j) by induction on i for all j. At i = 0, R_{0,k} = δ_{k,0} collapses the sum to R_{0,0} Λ_0 R_{j,0} = R_{j,0}. Assuming the identity at i for all j, expanding R_{i+1,k} via (8) and using Λ_k λ_{k+1} = Λ_{k+1} gives ∑_{k ≥ 0} R_{i+1,k} Λ_k R_{j,k} = ∑_{k ≥ 0} R_{i,k} Λ_k (λ_{k+1} R_{j,k+1} + b_k R_{j,k} + R_{j,k−1}) = ∑_{k ≥ 0} R_{i,k} Λ_k R_{j+1,k} = R_{i+j+1,0}. ∎

**Theorem 5.2** (*Proof of Theorem 1.4*). Over any commutative ring R, for all q ∈ R and m ∈ ℕ, det H_m(q) = ∏_{k=0}^{m−1} ∏_{r=1}^k (c_{2r−1}(q) c_{2r}(q)) = q^(m(m − 1)(m − 2)/6) ∏_{r=1}^{m−1} (q^r − 1)^(3(m − r)).

*Proof.* Let L_m ∈ R^(m × m) have entries (L_m)_{i,k} = R_{i,k}(q) and let D_m = diag(Λ_0(q), …, Λ_{m−1}(q)). By Lemma 5.1, L_m is unit lower-triangular (det L_m = det L_m^T = 1), and (9) reads H_m(q) = L_m D_m L_m^T. Multiplicativity of the determinant gives det H_m(q) = det D_m = ∏_{k=0}^{m−1} Λ_k(q). Since λ_r(q) = c_{2r−1}(q) c_{2r}(q) = q^(r−1)(q^r − 1)^3, reordering the double product collects m − r copies of λ_r(q) for each 1 ≤ r ≤ m − 1, contributing (q^r − 1)^(3(m − r)) and total q-exponent ∑_{r=1}^{m−1} (r − 1)(m − r) = m(m − 1)(m − 2)/6. ∎

**Table 2.** Contracted J-fraction parameters and Hankel determinants det H_m(q) (0 ≤ m ≤ 5) across q ∈ {−1, 0, 1, 2, 3, 4}.

| q | b_0, b_1, b_2, b_3 | λ_1, λ_2, λ_3 | det H_0(q), det H_1(q), …, det H_5(q) |
|---:|:---|:---|:---|
| −1 | −2, 4, −2, 4 | −8, 0, −8 | 1, 1, −8, 0, 0, 0 |
| 0 | −1, 1, 1, 1 | −1, 0, 0 | 1, 1, −1, 0, 0, 0 |
| 1 | 0, 0, 0, 0 | 0, 0, 0 | 1, 1, 0, 0, 0, 0 |
| 2 | 1, 7, 37, 169 | 1, 54, 1372 | 1, 1, 1, 54, 4,000,752, 8,003,008,282,752,000 |
| 3 | 2, 28, 298, 2836 | 8, 1536, 158,184 | 1, 1, 8, 98,304, 191,079,873,773,568, 5.1344 × 10^30 (exact in text) |
| 4 | 3, 69, 1233, 20,289 | 27, 13,500, 4,000,752 | 1, 1, 27, 9,841,500, 1.4352 × 10^19, 2.2210 × 10^40 (exact in text) |

For completeness, the exact integer values abbreviated in the final two rows of Table 2 are det H_5(3) = 5,134,432,241,436,001,873,894,047,744,000, det H_4(4) = 14,351,604,594,516,000,000, and det H_5(4) = 22,209,569,447,475,793,771,165,946,112,000,000,000,000. At q ∈ {1, 0, −1}, det H_m(q) vanishes for m ≥ 2, 3, 3 respectively directly from λ_1(1) = 0, λ_1(0) = −1 with λ_2(0) = 0, and λ_1(−1) = −8 with λ_2(−1) = 0 in Theorem 1.4 — equivalently, the infinite unshifted Hankel matrices of F_1(X) = 1, F_0(X) = 1 − X, and F_{−1}(X) = (1 − 4X)/(1 − 2X) over ℚ have ranks 1, 2, 2 respectively (Proposition 2.3(ii)).

**Remark 5.3** (*Informal companion observations and route obstructions*). Three companion observations (derived in prose below, not exported as Lean theorems, and checked at finite parameter/degree evaluations in `verify/verify_oeis_a289315.py`) clarify why working directly in the rational basis of Section 3 applies uniformly across all q:
- (a) *Möbius substitution degeneracy at q = 2 (`OEIS A005321`).* Substituting x = z/(1 + z) turns (1) into G_q(z) = F_q(z/(1 + z)) = ∑_{n ≥ 0} z^n ∏_{i=1}^n (q^i − 1)/(1 + q^i z) = 1 + (q − 1)z + (q − 1)(q^2 − q − 1)z^2 + O(z^3). Expanding 1 − G_q(z)⁻¹ = (q − 1)z + q(q − 1)(q − 2)z^2 + O(z^3) shows that the quadratic Stieltjes numerator of G_q(z) is q(q − 2), which vanishes at q = 2 (G_2(z) = 1 + z + z^2 + 7z^3 + 97z^4 + ···). Thus G_2(z) itself admits no regular Stieltjes S-fraction in z.
- (b) *Non-polynomial S-fraction coefficients without the (q^i − 1)x denominator.* Removing the Möbius coupling altogether, the Rogers–Fine-type series H_q(w) = ∑_{n ≥ 0} ((q; q)_n / (qw; q)_n) w^n over ℚ(q) has initial S-fraction partial numerators s_1(q) = −(q − 1), s_2(q) = −q(q − 2), and s_3(q) = −(q − 1)^3(q + 1)/(q − 2) ∉ ℚ[q] (exhibiting a pole at q = 2; at q = 3, its initial five numerators are −2, −3, −32, −55, −14976/55 ∉ ℤ), showing that polynomiality of c_m(q), d_m(q) ∈ ℤ[q] relies on cancellation between the outer x^n and the denominators 1 + (q^i − 1)x.
- (c) *Shifted Hankel determinants and integer positivity.* Applying the classical Stieltjes contraction argument to CF2 (F_q(X) = 1 + d_0(q) X D_1(X)) gives the companion shifted Hankel formula det([X^(i+j+1)] F_q(X))_{0 ≤ i, j < m} = (q − 1)^m ∏_{r=1}^{m−1} (q^r(q^r − 1)^2(q^(r+1) − 1))^(m − r), evaluated numerically in `verify/verify_oeis_a289315.py` for 0 ≤ m ≤ 15 across q ∈ {−2, −1, 0, 1, 2, 3, 4, 5, 6}. In particular, for every integer q ≥ 2, c_m(q) > 0 holds for all m ≥ 1 (`cf1Coeff q 0` = 0), while d_m(q) > 0, det H_m(q) > 0, and det([X^(i+j+1)] F_q(X))_{0 ≤ i, j < m} > 0 hold for all m ≥ 0, so (a_q(n))_{n ≥ 0} is a Stieltjes moment sequence on [0, ∞) [16, Chapter IX].

---

## 6. Formalization

### 6.1. Comparator Boundary and Module Architecture

The formalization is verified in Lean 4 (`v4.36.0`) against Mathlib (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). To keep memory bounded during compilation and kernel replay without umbrella `public import Mathlib`, `Challenge.lean` and `OeisA289315/Defs.lean` import nine targeted `Mathlib.*` modules covering big operators (`Finset.Basic`), univariate polynomials, matrices and determinants, formal power series (`Basic`, `Inverse`, `Order`, `PiTopology`), and integer topology (`Topology.Instances.Int`). `Solution.lean` imports the four proof submodules under `OeisA289315/` without importing `Challenge.lean`; `leanprover/comparator` audits `Solution` against `Challenge` (which carries nine permitted `sorry` specification stubs) via `comparator.json`, selecting all nine declarations in namespace `OeisA289315` with permitted axioms restricted to `propext`, `Classical.choice`, and `Quot.sound`, and with zero `sorry` and zero `native_decide` across `Solution.lean`, `OeisA289315/*.lean`, and `Audit.lean`.

**Table 3.** Formal vs. informal coverage mapping across manuscript statements, Lean 4 declarations in namespace `OeisA289315`, and standalone verifier checks.

| Paper item | Lean 4 declaration(s) or check | Module / file | Tier |
|:---|:---|:---|:---|
| Thm. 1.1 / Prop. 2.2 | `fishburnGF_hasSum` | `Solution`, `Catalytic` | (a) Comparator |
| Prop. 4.1 | `bala_continuant_eval_bridge` | `Solution`, `Convergents` | (a) Comparator |
| Prop. 4.2 | `bala_cf1_cf2_contraction_eq` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.2(i) / Thm. 4.4 | `bala_cf1_parametric` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.2(ii) / Thm. 4.4 | `bala_cf2_parametric` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.3 / Cor. 4.5 | `bala_cf1_cf2_tendsto` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.4 / Thm. 5.2 | `fishburn_hankel_det` | `Solution`, `Hankel` | (a) Comparator |
| Cor. 1.5 / Cor. 4.5 | `bala_oeis_a005321_a289314_a289315` | `Solution`, `Convergents` | (a) Comparator |
| Prop. 2.3 | `fishburn_initial_values_and_boundary_locks` | `Solution`, `Convergents` | (a) Comparator |
| Lem. 3.2, Lem. 3.3 | `qBinom_absorption`, `catWeight_step` | `Catalytic` | (b) Lean helper |
| Prop. 3.4(i)–(ii) | `catColSeries_rec`, `catUnitSeries_rec` | `Catalytic` | (b) Lean helper |
| Lem. 3.1, Cor. 3.5, Lem. 5.1 | Basis shift, unit tails, and catalytic L D L^T helpers | `Defs`, `Catalytic`, `Hankel` | (b) Lean helper |
| Tables 1–2 extra entries | q = 2, 3, 4 CF locks (`Audit`); n = 6, degenerate, b_k, λ_k, det H_m | `Audit`, `verify/*.py` | (b)+(c) Audit/script |
| Sec. 1 combinatorial o.g.f. | Jelínek [10, Thm. 2.1, Cor. 2.4] + small-(q, n) matrix count | Prose + `verify/*.py` | (c) Cited + script |
| Rems. 3.6, 5.3 | q-Meixner §3.13, Möbius q = 2, s_3(q), shifted Hankel | Prose + `verify/*.py` | (c) Informal + script |

### 6.2. Formal vs. Informal Coverage Boundary

Table 3 separates three tiers of evidence:
- (a) *Comparator-selected theorems:* the nine declarations in `Challenge.lean` proved with zero `sorry` across `Solution.lean` and the modules `Defs`, `Catalytic`, `Convergents`, and `Hankel` under `OeisA289315/`, checked against `comparator.json` (in particular, `fishburn_initial_values_and_boundary_locks` covers Proposition 2.3).
- (b) *Unselected Lean helper and audit lemmas:* internal algebraic lemmas in `Catalytic.lean` and `Hankel.lean` under `OeisA289315/` (`qBinom_absorption`, `catWeight_step`, `catColSeries_rec`, `catUnitSeries_rec`) together with concrete q = 2, 3, 4 CF coefficient locks, q = 4 Hankel checks, and `fishburnSeq_eq_catTable` in `Audit.lean`, all proved with zero `sorry` and zero `native_decide`.
- (c) *Cited combinatorial background and companion script evaluations:* Jelínek's 2012 Theorem 2.1 and Corollary 2.4 [10] (cited in prose and checked for small (q, n) in `verify/verify_oeis_a289315.py`, not re-proved combinatorially in Lean), the n = 6 and b_k, λ_k, det H_m evaluations in Tables 1–2, and Remarks 3.6 and 5.3.

In addition, `Audit.lean` checks `#print axioms` across all nine target theorems, and both `Challenge` and `Solution` are replayed via `leanchecker` (including `leanchecker --fresh Solution`).

---

## 7. Computational Methods and Reproducibility

To provide an independent check outside Lean, the standalone script `verify/verify_oeis_a289315.py` (using only the Python 3 standard library, with zero external packages) verifies from scratch:
1. exact symbolic polynomial identities in ℤ[q] for the Stieltjes contraction relations (k ≤ 30), Gaussian q-binomial absorption (5) (m ≤ 31), the three-term catalytic weight recurrence (6) (m ≤ 30), even CF1-to-J-fraction continuant equality, and odd CF1 = CF2 continuant equality in ℤ[q][X];
2. truncated formal power-series identities in ℤ⟦X⟧ across q ∈ {−2, −1, 0, 1, 2, 3, 4, 5, 6} (degree N = 30), checking C_0(X) = F_q(X), unit-tail unfoldings G_m and D_m, exact X^m-adic convergent remainder coefficients +(∏_{j=1}^m c_j) and +(∏_{j=0}^{m−1} d_j) (including the subtractive sign witness at q = 4, m = 1), OEIS prefixes on `A005321`, `A289314`, and `A289315`, and exact Hankel determinants det H_m(q) (0 ≤ m ≤ 16) plus shifted Hankel determinants;
3. direct combinatorial enumeration of n × n upper-triangular matrices over {0, …, q − 1} with no zero row or column for small (q, n) confirming [X^n] F_q(X), injected negative controls (sign-flipped (−1)^m ∏ c_j remainders and perturbed partial numerators), and finite companion evaluations outside `comparator.json`: the q = 2 Möbius obstruction on G_2(z), rational s_1(q), s_2(q), s_3(q) on H_q(w) (q = 3..6), the formal q-Meixner specialization (q = 2, 3, 4, n ≤ 5), (q, y)-Fubini S-fractions, and the direct inverse binomial transform of F_q(X) matching `OEIS A005327` at q = 2.

On the reference workstation (Windows 11 x86_64, CPython 3.14, executed under a 1 GB Windows Job Object memory cap), the full symbolic and degree-30 power-series suite completes in under 10 seconds. Anyone can reproduce the Lean build, kernel replay, and standalone Python verifier from the companion repository root with:

```bash
lake exe cache get
lake build Challenge Solution Audit
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
lake env leanchecker --fresh Solution
python verify/verify_oeis_a289315.py --selfcheck
```

---

## 8. Related Work and Status of the Problem

**Originating OEIS entries and pinned data-repository status.** Peter Bala posted the conjectural continued fractions CF1 and CF2 on `OEIS A289315` (q = 4, July 3, 2017) [4], `OEIS A289314` (q = 3, July 3, 2017) [3], and `OEIS A005321` (q = 2, July 6, 2017; sequence originally entered by N. J. A. Sloane with o.g.f. by V. Jovović, March 10, 2008) [12]. As retrieved on `2026-12-13` from the live OEIS JSON API and pinned against `oeis/oeisdata` (repository HEAD `a127d46de33c653c365bc87c6eea87620fd4dba7`), all three entries carry the explicit open header *"Two conjectural continued fractions for the o.g.f."*: 
- `OEIS A289315` (live `revision = 28`, `2026-05-30`): `seq/A289/A289315.seq` blob SHA `a9edca13d2214ec6d749e221568965efd6c45af6` (commit `f2bf7df1b8db`, `2026-06-14`);
- `OEIS A289314` (live `revision = 30`, `2026-05-30`): `seq/A289/A289314.seq` blob SHA `1f79589aa82df311b0e2db6799c61191c14bf09b` (commit `f2bf7df1b8db`, `2026-06-14`);
- `OEIS A005321` (live `revision = 95`, `2026-10-23`): `seq/A005/A005321.seq` blob SHA `6a356df88434346f7e85bcdac9da3b984d48ac6d` (commit `22f61a38082e`, `2026-11-07`).

Global OEIS formula searches confirm that `A005321`, `A289314`, and `A289315` are the three entries in Bala's q-Fishburn continued-fraction family; the two-parameter array `OEIS A369415` and diagonal `OEIS A369336` (A. P. Heinz, Jan. 2024) record a_q(n) without continued fractions, while the q = 2 J-fraction sequence b_k(2) = 7, 37, 169, 721, … (k ≥ 1) coincides numerically with the hexagonal-grid sequence `OEIS A169726` without prior link to Fishburn matrices.

**Fishburn generating functions, q-orthogonal polynomials, and continued-fraction literature.** Jelínek [10, Theorem 2.1 and Corollary 2.4] (`doi:10.1016/j.jcta.2011.11.010`, `arXiv:1106.2261v2`) proved a four-parameter rational-product generating series for interval orders that specializes at v = w = x = y = q − 1 (after adding 1 for the empty 0 × 0 matrix) to (1) for q ≥ 2, with Corollary 2.4 giving q = 2 (extending Greenough's 1976 interval-order enumeration [7] and matching Jovović's 2008 rational-product formula on `A005321` [12]). Hwang, Jin, and Schlosser [9, Section 2.3, Section 5.1 Table 1, and Section 5.2] (`doi:10.1002/rsa.21100`, `arXiv:2012.13570v1`) tabulated F_q(z) across `A005321`, `A289314`, and `A289315` and established saddle-point asymptotics and generalized Andresen–Kjeldsen recurrences without mentioning continued fractions or Hankel determinants; Zixuan He [8] (`doi:10.5281/zenodo.25129664`, Dec. 12, 2026) gave a combinatorial interpretation of the q = 2 Andresen–Kjeldsen polynomials, likewise without continued fractions. Andrews and Jelínek [1] resolved an unrelated 2009 q-series conjecture of Bala on row-Fishburn matrices (`OEIS A158691`), while Zagier [17] and Bousquet-Mélou, Claesson, Dukes, and Kitaev [5] studied weight-counted Fishburn numbers (`OEIS A022493`) via strange q-hypergeometric sums without Stieltjes continued fractions. In the q-orthogonal-polynomial literature, the formal specialization Q = q⁻¹, b = 1, c = −1, Y = 1 − v of the q-Meixner polynomials in Koekoek and Swarttouw [18, Section 3.13, eqs. (3.13.1) and (3.13.4)] (outside the real orthogonality range c > 0) has monic recurrence coefficients b_k(q), λ_k(q) and annihilates the moment functional of F_q(x) over ℚ(q) (Remark 3.6), whereas we found no prior source connecting this specialization to Bala's 2017 OEIS conjectures or constructing a direct division-free proof over arbitrary commutative rings. In the combinatorial continued-fraction literature, Sokal and Zeng [14] and Sokal [13] developed multivariate S-, J-, and T-fractions for permutations, set partitions, perfect matchings, and Euler-type ₂φ₀ series; Sokal–Zeng's (p, q)-permutation S-fractions have even coefficients linear in [k]_{p,q} rather than quadratic (q^k − 1)^2 (though specializing y = −1 and t = −(q − 1)x in ∑_{n ≥ 0} (∑_{k=0}^n S_q(n, k)[k]_q! y^k) t^n matches Kruchinin's 2019 formula on `A005321`).

**Registries, formalization repositories, and audit scope boundary.** On `2026-12-13`, we audited public registries, proof-assistant repositories, and preprint/literature indexes:
- Palomar Formalization Registry (`data.palomar-registry.org`): zero matching entries across 24 queries covering `A289315`, `A289314`, `A005321`, `Fishburn`, `Bala`, and continued fractions;
- `google-deepmind/formal-conjectures` (commit `eef6dee9d889a551dba1d506a43599ff56dd5291`): zero files or issues on `A289315`, `A289314`, or `A005321`;
- the repository `lefttosolve2/open-math-agents` [11] (pinned at commit `4d0f6c3af2ad0b8104d4a34426cb8b849b543efd`): `proofs/oeis-a022493.lean` (Issue `#125282`) formalizes S. Gladkovskii's Euler identity rewriting partial sums ∑ ∏ u_i(x) on `A022493`, orthogonal to F_q(x);
- `the-omega-institute/trureturing` (commit `17f9291b38539eee5027e60fa1c88079a7a7191f`, Fishburn permutations) and `1337isnot1337/solved-conjectures` (commit `51fde7786e25f21600aa4da57a4ba87f8af4d190`, polygon distances): zero continued-fraction overlap;
- GitHub global search, Zenodo, DataCite, OSF, arXiv, Crossref, MathOverflow, and Math.StackExchange: zero prior proofs or Lean 4 formalizations of CF1, CF2, or Theorem 1.4 for any q ≥ 2.

Coverage across private, unindexed, paywalled (such as older printed q-Stirling papers not available in full text), rate-limited, or concurrent work is undetermined, and no priority claim is made.

---

## 9. Conclusion and Open Problems

Expanding the Rogers–Stieltjes column series C_k(X) directly in the rational basis B_n(X) with squared Gaussian q-binomial weights resolves all six of Peter Bala's 2017 continued-fraction conjectures on `OEIS A005321`, `OEIS A289314`, and `OEIS A289315` in a single division-free theorem over an arbitrary commutative ring R, while yielding exact convergent remainder rates and closed Hankel determinants. Two concrete open problems arise naturally:
1. *Bijective combinatorial model for R_{m,k}(q):* Construct an explicit height-weighted Motzkin-path bijection (in the sense of Flajolet [6]) directly on (q − 1)-colored primitive Fishburn matrices of dimension m explaining the J-fraction weights b_k(q) = (q^k − 1)^2 + q^k(q^(k+1) − 1) and λ_k(q) = q^(k−1)(q^k − 1)^3, as well as a Lean 4 formalization of Jelínek's combinatorial matrix generating function [10, Theorem 2.1].
2. *Multiparameter interval-order refinements:* Determine which slices of Jelínek's four-parameter interval-order generating series F(t; v, w, x, y) [10, Theorem 2.1] — tracking row-sum and column-sum boundary statistics or self-dual Fishburn matrices — admit Stieltjes, Jacobi, or Thron continued-fraction expansions with polynomial partial numerators.

---

## Acknowledgements

The author thanks the Mathlib community for its formal power series and matrix determinant libraries, as well as Peter Bala, N. J. A. Sloane, T. Lockman Greenough, Vladeta Jovović, Vít Jelínek, Hsien-Kuei Hwang, Emma Yu Jin, Michael J. Schlosser, Roelof Koekoek, René F. Swarttouw, Thomas J. Stieltjes, Leonard J. Rogers, Hubert S. Wall, Philippe Flajolet, Alan D. Sokal, and Jiang Zeng for the combinatorial, orthogonal-polynomial, and analytic foundations underlying this work.

---

## 10. Disclosure of AI Assistance

This research was directed by Lucas Flowers (human author and responsible maintainer), who personally set the research scope, inspected the target specifications in `Challenge.lean`, `comparator.json`, and the rendered manuscript, reviewed all automated gate outputs, and takes sole responsibility for the mathematical accuracy, formalization fidelity, citations, and public claims of this work. Under the author's direction, `gemini-4-carbon` (Google DeepMind, accessed via T3 Code's emulated Antigravity driver) carried out candidate screening, prior-art auditing, construction of the q-binomial rational-basis proof and Hankel determinant factorization, Lean 4 (`v4.36.0`) formalization, standalone Python verification, and manuscript drafting; automated scripts executed the Lean build, `leanchecker` kernel replays, `verify/verify_oeis_a289315.py --selfcheck`, and metadata/claim/privacy scans; `gemini-4-neon` (Google DeepMind) executed separate read-only Layer-4 prior-art and fallback editorial review audits; and `gpt-6.2-sol` (OpenAI Codex CLI, read-only) executed pre-submission editorial review. No AI system is listed as an author.

---

## Code and Data Availability

The complete Lean 4 formalization (`Challenge.lean`, `Solution.lean`, `OeisA289315.lean`, `OeisA289315/*.lean`, and `Audit.lean`), `comparator.json`, `formalization.yaml`, standalone pure-Python verifier (`verify/verify_oeis_a289315.py`), and LaTeX and Markdown sources of this manuscript (`paper/paper.tex` and `paper/paper.md`) are included in the companion repository snapshot under the Apache 2.0 license.

---

## References

1. G. E. Andrews and V. Jelínek, *On q-series identities related to interval orders*, European J. Combin. **39** (2014), 178–187 (author-posted preprint <https://arxiv.org/abs/1309.6669v2>). <https://doi.org/10.1016/j.ejc.2014.01.003>
2. P. Bala, *Some S-fractions related to the expansions of sin(ax)/cos(bx) and cos(ax)/cos(bx)*, OEIS electronic note (2015), Section 1 (retrieved Dec. 13, 2026). <https://oeis.org/A002439/a002439.pdf>
3. P. Bala and OEIS Foundation Inc., *Sequence A289314 (Number of n × n Fishburn matrices with entries in {0, 1, 2})*, The On-Line Encyclopedia of Integer Sequences (authored Jul. 3, 2017; live `revision = 30`, May 30, 2026; pinned [`oeis/oeisdata` blob `1f79589aa82df311b0e2db6799c61191c14bf09b`](https://github.com/oeis/oeisdata/blob/f2bf7df1b8db4aa91a1db6d8888f4c24ae095528/seq/A289/A289314.seq), retrieved Dec. 13, 2026). <https://oeis.org/A289314>
4. P. Bala and OEIS Foundation Inc., *Sequence A289315 (Number of n × n Fishburn matrices with entries in {0, 1, 2, 3})*, The On-Line Encyclopedia of Integer Sequences (authored Jul. 3, 2017; live `revision = 28`, May 30, 2026; pinned [`oeis/oeisdata` blob `a9edca13d2214ec6d749e221568965efd6c45af6`](https://github.com/oeis/oeisdata/blob/f2bf7df1b8db4aa91a1db6d8888f4c24ae095528/seq/A289/A289315.seq), retrieved Dec. 13, 2026). <https://oeis.org/A289315>
5. M. Bousquet-Mélou, A. Claesson, M. Dukes, and S. Kitaev, *(2+2)-free posets, ascent sequences and pattern avoiding permutations*, J. Combin. Theory Ser. A **117** (2010), no. 7, 884–909 (author-posted preprint <https://arxiv.org/abs/0806.0666v2>). <https://doi.org/10.1016/j.jcta.2009.12.007>
6. P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Math. **32** (1980), no. 2, 125–161. <https://doi.org/10.1016/0012-365X(80)90050-3>
7. T. L. Greenough, *Representation and enumeration of interval orders and semiorders*, Ph.D. thesis, Dartmouth College (1976); abstract *Enumeration of interval orders without duplicated holdings*, Notices Amer. Math. Soc. **23** (1976), p. A-314.
8. Z. He, *Isolated-diagonal cores of primitive Fishburn matrices*, Zenodo preprint (Dec. 12, 2026), 4 pp. <https://doi.org/10.5281/zenodo.25129664>
9. H.-K. Hwang, E. Y. Jin, and M. J. Schlosser, *Asymptotics and statistics on Fishburn matrices: Dimension distribution and a conjecture of Stoimenow*, Random Structures Algorithms **62** (2023), no. 2, 479–518 (author-posted preprint <https://arxiv.org/abs/2012.13570v1>, 2020, Section 2.3, Section 5.1 Table 1, and Section 5.2). <https://doi.org/10.1002/rsa.21100>
10. V. Jelínek, *Counting general and self-dual interval orders*, J. Combin. Theory Ser. A **119** (2012), no. 3, 599–614 (author-posted preprint <https://arxiv.org/abs/1106.2261v2>, 2011). <https://doi.org/10.1016/j.jcta.2011.11.010>
11. Open Math Agents Contributors, *Lean 4 formalization `proofs/oeis-a022493.lean` of Gladkovskii's Euler continued fraction on A022493*, in `lefttosolve2/open-math-agents`, commit `4d0f6c3af2ad0b8104d4a34426cb8b849b543efd` (Issue `#125282`, 2026). <https://github.com/lefttosolve2/open-math-agents/blob/4d0f6c3af2ad0b8104d4a34426cb8b849b543efd/proofs/oeis-a022493.lean>
12. N. J. A. Sloane (with formula by V. Jovović and conjectures by P. Bala), *Sequence A005321 (Upper triangular n × n (0, 1)-matrices with no zero rows or columns)*, The On-Line Encyclopedia of Integer Sequences (o.g.f. Mar. 10, 2008; continued-fraction conjectures Jul. 6, 2017; live `revision = 95`, Oct. 23, 2026; pinned [`oeis/oeisdata` blob `6a356df88434346f7e85bcdac9da3b984d48ac6d`](https://github.com/oeis/oeisdata/blob/22f61a38082e35fa4d80f1b8c92d0874238bd522/seq/A005/A005321.seq), retrieved Dec. 13, 2026). <https://oeis.org/A005321>
13. A. D. Sokal, *A simple algorithm for expanding a power series as a continued fraction*, Expo. Math. **41** (2023), no. 2, 245–287 (author-posted preprint <https://arxiv.org/abs/2206.15434v2>). <https://doi.org/10.1016/j.exmath.2022.12.001>
14. A. D. Sokal and J. Zeng, *Some multivariate master polynomials for permutations, set partitions, and perfect matchings, and their continued fractions*, Adv. in Appl. Math. **138** (2022), Art. 102341, 132 pp. (author-posted preprint <https://arxiv.org/abs/2003.08192v2>). <https://doi.org/10.1016/j.aam.2022.102341>
15. T. J. Stieltjes, *Recherches sur les fractions continues*, Ann. Fac. Sci. Toulouse Sci. Math. Sci. Phys. **8** (1894), J1–J122 (announced in C. R. Acad. Sci. Paris **108** (1889), 1297–1298). <https://doi.org/10.5802/afst.108>
16. H. S. Wall, *Analytic Theory of Continued Fractions*, D. Van Nostrand Co., Inc., New York (1948).
17. D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*, Topology **40** (2001), no. 5, 945–960. <https://doi.org/10.1016/S0040-9383(00)00005-7>
18. R. Koekoek and R. F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials and its q-analogue*, Delft University of Technology, Faculty of Information Technology and Systems, Report 98-17 (1998), Section 3.13 (q-Meixner), pp. 97–98. <https://tudelft.roelofkoekoek.nl/documents/as98.pdf#page=97>
19. L. J. Rogers, *On the representation of certain asymptotic series as convergent continued fractions*, Proc. London Math. Soc. (2) **4** (1907), 72–89. <https://doi.org/10.1112/plms/s2-4.1.72>
