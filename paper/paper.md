# Stieltjes Continued Fractions, Orthogonal Polynomials, and Hankel Determinants for Generalized q-Fishburn Series

**Author:** Lucas Flowers (Purdue University, West Lafayette, IN 47907, USA; `flower58@purdue.edu`)  
**Date:** December 15, 2026  
**2020 Mathematics Subject Classification:** Primary `05A15`; Secondary `05A30`, `30B70`, `33D45`, `68V20`  
**arXiv Categories:** `math.CO`, `cs.LO`  
**Keywords:** Fishburn matrices, interval orders, Stieltjes continued fractions, q-Stirling numbers, (q, y)-Fubini numbers, q-Meixner polynomials, octabasic Laguerre polynomials, Hankel determinants  
**Note:** Appendix A records the Lean 4 formalization mapping, verification instructions, and disclosure of automated assistance.

## Abstract

For a commutative ring R and q ∈ R, let F_q(X) = ∑_{n ≥ 0} X^n ∏_{i=1}^n (q^i − 1)/(1 + (q^i − 1)X) ∈ R⟦X⟧; at integers q ≥ 2, [X^n]F_q(X) counts n × n (q − 1)-colored primitive Fishburn matrices (OEIS A005321, A289314, and A289315 for q = 2, 3, 4). I prove a division-free four-parameter Stieltjes continued fraction in R⟦t⟧ with factorized partial numerators α_{2k−1} = q^(k−1)(a + b[k]_q) and α_{2k} = [k]_q(c + b q^k), together with exact t^m-adic convergent remainders, closed Hankel determinants, and a functional-equation bridge to Lemma 2.8 of Jelínek (2012). Specializing (a, b, c) = (0, y, 1) proves the two-parameter (q, y)-Fubini Stieltjes continued fraction, while (a, b, c) = (0, q − 1, −(q − 1)) and odd contraction settle all six July 2017 continued-fraction conjectures of Peter Bala for F_q(X) over any commutative ring R and give det([X^(i+j)]F_q(X))_{0 ≤ i, j < m} = q^(C(m, 3)) ∏_{r=1}^{m−1} (q^r − 1)^(3(m−r)). I also establish division-free Favard orthogonality and reciprocal continuant duality over R for the associated monic orthogonal polynomials, identify them over ℚ(q, y) with the q-Meixner polynomials M_n(1 + (q − 1)T; 1, y; q⁻¹) (y = −1 for F_q), and situate them relative to Simion and Stanton's octabasic Laguerre polynomials and Zeng's q-Stirling continued fractions. All main algebraic theorems are mechanically verified in Lean 4, as documented in Appendix A.

## 1. Introduction and main results

### 1.1 Combinatorial background and Bala's conjectures

An n × n upper-triangular matrix over {0, 1, …, q − 1} is a *(q − 1)-colored primitive Fishburn matrix* of dimension n if every row and every column contains at least one nonzero entry (with the empty 0 × 0 matrix included at n = 0). At q = 2, OEIS A005321 (1, 1, 2, 10, 122, 3346, …) counts primitive (0, 1) Fishburn matrices by dimension n, equivalently unlabeled interval orders without duplicated holdings [Gre76, Slo17], whereas the weight-counted Fishburn numbers OEIS A022493 (1, 1, 2, 5, 15, 53, …) enumerate nonnegative-integer Fishburn matrices by total entry sum [Zag01, BCDK10]. At q = 3 and q = 4, OEIS A289314 and A289315 record the corresponding counts over {0, 1, 2} and {0, 1, 2, 3} [Bal17b, Bal17a, HJS23].

Jovović recorded the rational-product ordinary generating function for q = 2 in 2008 [Slo17], and Jelínek [Jel12, Theorem 2.1 and Corollary 2.4] proved for every integer q ≥ 2 that the dimension generating function of (q − 1)-colored primitive Fishburn matrices is

> F_q(X) = ∑_{n ≥ 0} X^n ∏_{i=1}^n (q^i − 1) / (1 + (q^i − 1)X).

Because the n-th summand carries the factor X^n, this sum is locally finite in every degree and defines a formal power series F_q(X) ∈ R⟦X⟧ over any commutative ring R and any parameter q ∈ R.

In July 2017, Peter Bala conjectured on OEIS A289315, A289314, and A005321 [Bal17a, Bal17b, Slo17] that for q ∈ {2, 3, 4} the series F_q(X) admits both the pure Stieltjes continued fraction (CF1) and the headed Stieltjes continued fraction (CF2):

> CF1:  F_q(X) = 1 / (1 − c_1(q)X / (1 − c_2(q)X / (1 − c_3(q)X / (1 − ···)))),
>
> CF2:  F_q(X) = 1 + d_0(q)X / (1 − d_1(q)X / (1 − d_2(q)X / (1 − ···))),

with c_{2k−1}(q) = q^(k−1)(q^k − 1), c_{2k}(q) = (q^k − 1)², d_0(q) = q − 1, d_{2k−1}(q) = q^k(q^k − 1), and d_{2k}(q) = (q^(k+1) − 1)(q^k − 1) for k ≥ 1.

### 1.2 Main results

Let R be a commutative ring with 1. For q ∈ R and n ∈ ℕ, set [n]_q = ∑_{j=0}^{n−1} q^j, [n]_q! = ∏_{i=1}^n [i]_q, φ_n(q) = ∏_{i=1}^n (q^i − 1), and define the Gaussian q-binomial coefficient by [n choose 0]_q = 1, [0 choose k+1]_q = 0, and [n+1 choose k+1]_q = q^(k+1)[n choose k+1]_q + [n choose k]_q. For any sequence γ = (γ_1, γ_2, …) in R, define continuants (P_m(γ; t), Q_m(γ; t)) ∈ R[t]² by (P_0, Q_0) = (0, 1), (P_1, Q_1) = (1, 1), and (P_{m+2}, Q_{m+2}) = (P_{m+1}, Q_{m+1}) − γ_{m+1} t (P_m, Q_m), and define the depth-n nested tail S_n(γ; k, t) by S_0 = 1 and S_{n+1}(γ; k, t) = (1 − γ_k t S_n(γ; k + 1, t))⁻¹.

**Theorem 1.1** (*Four-parameter Stieltjes continued fraction and Jelínek shift*). Let R be a commutative ring and q, a, b, c ∈ R. Define F(t; q, a, b, c) = ∑_{n ≥ 0} (∏_{i=1}^n (a + b[i]_q)) t^n ∏_{i=1}^n (1 − c[i]_q t)⁻¹ ∈ R⟦t⟧, α_{2k−1}(q, a, b, c) = q^(k−1)(a + b[k]_q), and α_{2k}(q, a, b, c) = [k]_q(c + b q^k) (k ≥ 1).
1. *Unit-tail unfolding and convergent remainders:* Unit series G_m(t) ∈ R⟦t⟧ (m ≥ 1) satisfy G_1(t) = F(t; q, a, b, c), G_m(0) = 1, and G_m(t) = (1 − α_m t G_{m+1}(t))⁻¹; for all m ≥ 0, F Q_m(α; t) − P_m(α; t) = (∏_{j=1}^m α_j) t^m + O(t^(m+1)), and [t^d]S_n(α; 1, t) = [t^d]F(t; q, a, b, c) for 0 ≤ d ≤ n.
2. *Closed Hankel determinants:* det([t^(i+j)]F(t; q, a, b, c))_{0 ≤ i, j < m} = q^(C(m, 3)) ∏_{r=1}^{m−1} ([r]_q(a + b[r]_q)(c + b q^r))^(m−r).
3. *Jelínek Lemma 2.8 functional equation:* H(t; v, w) = F(t; 1 + w, 0, w(1 + v), −w) satisfies (1 + v t)H(t; v, w) = 1 + (v + w + v w)t H(t; v + w + v w, w).

**Corollary 1.2** (*The (q, y)-Fubini Stieltjes continued fraction*). With S_q(n, k) = [k]_q S_q(n − 1, k) + S_q(n − 1, k − 1) (S_q(0, 0) = 1), the series Φ_{q,y}(t) = ∑_{n ≥ 0} (∑_{k=0}^n S_q(n, k)[k]_q! y^k) t^n equals F(t; q, 0, y, 1), with S-fraction numerators α_{2k−1}(q, y) = y q^(k−1)[k]_q, α_{2k}(q, y) = [k]_q(1 + y q^k), and Hankel determinants q^(C(m, 3)) y^(C(m, 2)) ∏_{r=1}^{m−1} ([r]_q²(1 + y q^r))^(m−r).

**Theorem 1.3** (*Parametric resolution of Bala's CF1 and CF2*) & **Corollary 1.4** (*OEIS specializations*). Over any commutative ring R, F_q(X) = F(X; q, 0, q − 1, −(q − 1)) = 1 + (q − 1)X F(X; q, 0, q(q − 1), −(q − 1)); both CF1 and CF2 admit unit tail unfoldings, odd contraction equality, exact degree-m remainders +(∏_{j=1}^m c_j(q))X^m and +(∏_{j=0}^{m−1} d_j(q))X^m, and coefficientwise stabilization [X^d]F_q^(i,n)(X) = [X^d]F_q(X) for d ≤ n, settling Bala's conjectures on OEIS A005321, A289314, and A289315.

**Theorem 1.5** (*q-Meixner orthogonality, continuant reciprocity, and Hankel determinants*). With b_0(q) = q − 1, b_k(q) = (q^k − 1)² + q^k(q^(k+1) − 1), λ_k(q) = q^(k−1)(q^k − 1)³, monic polynomials p_{n+1}(Y) = (Y − b_n(q))p_n(Y) − λ_n(q)p_{n−1}(Y), Newton basis N_k(Y) = ∏_{i=0}^{k−1} (Y + q^i − 1), and L(Y^m) = [X^m]F_q(X):
1. Over any commutative ring R, L(N_k(Y)) = φ_k(q), L(p_m(Y)p_n(Y)) = δ_{m,n} ∏_{r=1}^n λ_r(q), L(Y^r p_n(Y)) = 0 (0 ≤ r < n), and [X^j]Q_{2n}^(1)(X) = [Y^(n−j)]p_n(Y) (0 ≤ j ≤ n).
2. Over ℚ(q, y) with Q = q⁻¹ and M_n(v; b, c; Q) = ₂φ₁(Q^(−n), v; bQ; Q, −Q^(n+1)/c), M_n(1 + (q − 1)T; 1, y; Q) = (Q^(n²)/(y^n (Q; Q)_n))(1 − q)^n p_n^Fub(T), specializing at y = −1 and Y = −(q − 1)T to M_n(1 − Y; 1, −1; Q) = κ_n p_n(Y) with κ_n = (−1)^n Q^(n²)/(Q; Q)_n.
3. Over any commutative ring R, det([X^(i+j)]F_q(X))_{0 ≤ i, j < m} = q^(C(m, 3)) ∏_{r=1}^{m−1} (q^r − 1)^(3(m−r)).

### 1.3 Relation to prior work and organization

Greenough [Gre76], Jovović [Slo17], and Jelínek [Jel12] established the generating-function foundation for primitive Fishburn matrices, while Hwang, Jin, and Schlosser [HJS23] derived fixed-dimension partial-fraction asymptotics and analyzed the binary Andresen-Kjeldsen recurrences [AK76] on OEIS A005321, A289314, and A289315 (distinct from row-Fishburn q-series [AJ14] and weight-counted Fishburn numbers [Zag01, BCDK10]). On the orthogonal-polynomial side, Zeng [Zen95], Kim and Zeng [KZ00], Kasraoui, Stanton, and Zeng [KSZ11], and Sokal and Zeng [SZ22] developed continued fractions for q-Stirling numbers, q-Charlier and q-Laguerre polynomials, and multivariate partition and permutation polynomials, building on the octabasic Laguerre polynomials of Simion and Stanton [SS94, SS96]. Inserting the ordered-block factor [k]_q! y^k lifts Zeng's unweighted q-Stirling moments from the q-Charlier level to the q-Meixner level [KS98, AND15], and working directly in the rational Newton basis with Gaussian q-binomial weights proves the resulting continued fractions over every commutative ring R without dividing by q or q − 1.

Section 2 establishes the division-free q-binomial absorption law, the four-parameter catalytic recurrence, Jelínek's Lemma 2.8 functional equation (Theorem 1.1), and the (q, y)-Fubini continued fraction (Corollary 1.2). Section 3 specializes the four-parameter engine to F_q(X), proves odd contraction and exact convergent remainders for CF1 and CF2 (Theorem 1.3 and Corollary 1.4), and records boundary evaluations. Section 4 proves Theorem 1.5 and situates (q, y)-Fubini and q-Fishburn polynomials relative to Simion-Stanton octabasic Laguerre polynomials, and Section 5 collects open problems. Every main algebraic theorem in this paper is mechanically verified in Lean 4; Appendix A records the exact correspondence between manuscript statements and formal declarations, axiom checks, and reproduction commands.

**Figure 1** (*Mathematical proof architecture, rendered via TikZ in `paper.pdf`*). Column 1 (foundations: rational Newton basis B_n(t; q, c) and q-binomial absorption; Newton moments L(N_k) = φ_k(q) and Favard recurrence; polynomial continuants) feeds Column 2 (four-parameter engine F(t; q, a, b, c) and Jelínek shift; catalytic array C_k(X), C~_k(X), and L_m D_m L_m^T over R; odd contraction and unit tails G_m, D_m), which specializes to Column 3 ((q, y)-Fubini S-fraction in Corollary 1.2; q-Meixner orthogonality and Hankel determinants in Theorem 1.5; Bala's CF1, CF2, and OEIS A005321/A289314/A289315 in Theorem 1.3 and Corollary 1.4).

## 2. Newton-basis derivation and the four-parameter S-fraction

### 2.1 Rational-product basis and division-free q-binomial absorption

For q, a, b, c ∈ R, define B_n(t; q, c) = t^n ∏_{i=1}^n (1 − c[i]_q t)⁻¹ ∈ R⟦t⟧. Because (1 − c[i]_q t)(0) = 1, the coefficients satisfy [t^d]B_n(t; q, c) = 0 for d < n, [t^n]B_n(t; q, c) = 1, and B_{n+1}(t; q, c) = t(B_n(t; q, c) + c[n + 1]_q B_{n+1}(t; q, c)).

**Lemma 2.1** (*Division-free q-integer split and q-binomial absorption*). For 0 ≤ k ≤ m in ℕ: (a) (q − 1)[m]_q = q^m − 1 and [m]_q = [k]_q + q^k[m − k]_q; (b) [k + 1]_q [m choose k + 1]_q = [m − k]_q [m choose k]_q.

*Proof.* Part (a) follows by induction from [n + 1]_q = [n]_q + q^n = 1 + q[n]_q. Part (b) follows by induction on m using q-Pascal's identity and q^(j+2)[m − j − 1]_q + [j + 2]_q = [m + 1]_q = q^(j+1)[m − j]_q + [j + 1]_q. ∎

### 2.2 Catalytic weights, Theorem 1.1(i), and Jelínek's Lemma 2.8

Set b_k(q, a, b, c) = [k]_q(c + b q^k) + q^k(a + b[k + 1]_q), λ_k(q, a, b, c) = q^k(a + b[k + 1]_q)[k + 1]_q(c + b q^(k+1)), and w_{m,k}(q, a, b) = [m choose k]_q ∏_{i=k+1}^m (a + b[i]_q) for 0 ≤ k ≤ m (0 for k > m).

**Lemma 2.2** (*Three-term catalytic weight recurrence*). For all m, k ∈ ℕ (with w_{m,−1} = 0), w_{m+1,k} + c[m]_q w_{m,k} = w_{m,k−1} + b_k(q, a, b, c)w_{m,k} + λ_k(q, a, b, c)w_{m,k+1}.

*Proof.* Applying Lemma 2.1(b) gives λ_k w_{m,k+1} = q^k(c + b q^(k+1))[m − k]_q w_{m,k} and w_{m+1,k} − w_{m,k−1} = (q^k(a + b[m + 1]_q) + b q^k[k]_q)w_{m,k} for 0 ≤ k ≤ m; Lemma 2.1(a) cancels the scalar difference identically. ∎

Summing w_{n,k} B_n(t; q, c) into C_k(t) = t^k C~_k(t) yields (1 − b_k t)C~_k(t) − λ_k t² C~_{k+1}(t) = 1 (k = 0) and C~_{k−1}(t) (k ≥ 1), from which J_0 = C~_0, J_{k+1} = C~_{k+1} C~_k⁻¹, G_{2k} = 1 + α_{2k} t J_k, and G_{2k+1} = J_k G_{2k}⁻¹ prove Theorem 1.1(i). Setting q = 1 + w and u = 1 + v telescopes [t^(d+1)]((1 + (u − 1)t)K(t; u) − (u q − 1)t K(t; u q)) = 0 via B_{n+1} = t(B_n − (q^(n+1) − 1)B_{n+1}), proving Jelínek's Lemma 2.8 functional equation in Theorem 1.1(iii). Because A_k(t) = ∑_{n ≥ 0} S_q(n, k)t^n = B_k(t; q, 1), summing [k]_q! y^k A_k(t) gives Φ_{q,y}(t) = F(t; q, 0, y, 1) and proves Corollary 1.2.

## 3. Division-free specialization to Bala's continued fractions

Setting (a, b, c) = (0, q − 1, −(q − 1)) gives F_q(X) = F(X; q, 0, q − 1, −(q − 1)) with α_m = c_m(q), and Jelínek's shift at (v, w) = (0, q − 1) gives F_q(X) = 1 + (q − 1)X F(X; q, 0, q(q − 1), −(q − 1)) with tail numerators d_m(q). Induction on k establishes the coupled continuant invariants (P_{2k+1}^(2), Q_{2k+1}^(2)) = (P_{2k+1}^(1), Q_{2k+1}^(1)) and (P_{2k+2}^(2), Q_{2k+2}^(2)) = (P_{2k+2}^(1), Q_{2k+2}^(1)) + (q^(k+1) − 1)X(P_{2k+1}^(1), Q_{2k+1}^(1)), proving Theorem 1.3 and Corollary 1.4.

**Table 1.** Initial terms a_q(n) = [X^n]F_q(X) and partial numerators c_m(q) (CF1) and d_m(q) (CF2).

| q | Series / OEIS | a_q(0), …, a_q(6) | c_1, …, c_6 (CF1) | d_0, …, d_5 (CF2) |
|---:|:---|:---|:---|:---|
| −1 | (1 − 4X)/(1 − 2X) | 1, −2, −4, −8, −16, −32, −64 | −2, 4, 0, 0, −2, 4 | −2, 2, 0, 0, 0, 2 |
| 0 | 1 − X | 1, −1, 0, 0, 0, 0, 0 | −1, 1, 0, 1, 0, 1 | −1, 0, 1, 0, 1, 0 |
| 1 | 1 | 1, 0, 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0, 0 |
| 2 | A005321 | 1, 1, 2, 10, 122, 3,346, 196,082 | 1, 1, 6, 9, 28, 49 | 1, 2, 3, 12, 21, 56 |
| 3 | A289314 | 1, 2, 12, 264, 19,632, 4,606,752, 3,311,447,232 | 2, 4, 24, 64, 234, 676 | 2, 6, 16, 72, 208, 702 |
| 4 | A289315 | 1, 3, 36, 2,052, 505,764, 511,718,148, 2,088,275,673,636 | 3, 9, 60, 225, 1008, 3969 | 3, 12, 45, 240, 945, 4032 |

Under the Möbius substitution X = z/(1 + z), G_q(z) = F_q(z/(1 + z)) satisfies [z²](1 − G_q(z)⁻¹) = q(q − 1)(q − 2), which vanishes at q = 2, while H_q(w) = G_q(−w) has s_3(q) = −(q − 1)³(q + 1)/(q − 2) ∉ ℚ[q] (with s_5(3) = −14976/55 and s_5(5) = −198400/63).

## 4. q-Meixner orthogonal polynomials, octabasic Laguerre context, and Hankel determinants

Peeling linear factors via L_{r+1}((Y + q^(r+1) − 1)f(Y)) = L_r(f(Y)) proves Kronecker duality L_r(N_k) = δ_{r,k} and L(N_k) = φ_k(q), while Rogers-Stieltjes column duality L^(k)(p_n) = δ_{n,k} and two-step Favard induction prove L(p_m p_n) = δ_{m,n} ∏_{r=1}^n λ_r(q), L(Y^r p_n) = 0 (r < n), and [X^j]Q_{2n}^(1)(X) = [Y^(n−j)]p_n(Y) over any commutative ring R. Over ℚ(q, y) with Q = q⁻¹ and v = 1 + (q − 1)T, L^Fub((v; Q)_k) = (−y)^k Q^(−k)(Q; Q)_k annihilates Koekoek and Swarttouw's q-Meixner polynomial M_n(v; 1, y; Q) for n ≥ 1 via the terminating q-binomial sum (1; Q)_n = 0. Relative to Simion and Stanton's octabasic Laguerre polynomials [SS94, SS96] and Zeng's q-Stirling fractions [Zen95, KZ00, KSZ11, SZ22], Φ_{q,y}(t) specializes to octabasic Laguerre at q = 1 and in the rescaled y → ∞ limit, and sits one level higher in the q-Askey scheme for general (q, y) with q ≠ 1.

Forming the unit lower-triangular Rogers-Stieltjes matrix L_m = (R_{i,k})_{0 ≤ i, k < m} gives H_m = L_m diag(Λ_0, …, Λ_{m−1}) L_m^T and proves Theorem 1.1(ii) and Theorem 1.5(iii), together with the shifted Hankel formula det([X^(i+j+1)]F_q(X))_{0 ≤ i, j < m} = (q − 1)^m ∏_{r=1}^{m−1} (q^r(q^r − 1)²(q^(r+1) − 1))^(m−r).

**Table 2.** Contracted Jacobi parameters and Hankel determinants det H_m(q) (0 ≤ m ≤ 5).

| q | b_0, b_1, b_2, b_3 | λ_1, λ_2, λ_3 | det H_0(q), …, det H_5(q) |
|---:|:---|:---|:---|
| −1 | −2, 4, −2, 4 | −8, 0, −8 | 1, 1, −8, 0, 0, 0 |
| 0 | −1, 1, 1, 1 | −1, 0, 0 | 1, 1, −1, 0, 0, 0 |
| 1 | 0, 0, 0, 0 | 0, 0, 0 | 1, 1, 0, 0, 0, 0 |
| 2 | 1, 7, 37, 169 | 1, 54, 1372 | 1, 1, 1, 54, 4,000,752, 8,003,008,282,752,000 |
| 3 | 2, 28, 298, 2836 | 8, 1536, 158,184 | 1, 1, 8, 98,304, 191,079,873,773,568, 5,134,432,241,436,001,873,894,047,744,000 |
| 4 | 3, 69, 1233, 20,289 | 27, 13,500, 4,000,752 | 1, 1, 27, 9,841,500, 14,351,604,594,516,000,000, 22,209,569,447,475,793,771,165,946,112,000,000,000,000 |

## 5. Conclusion and open problems

Open problems: (1) construct an explicit height-weighted Motzkin-path bijection on (q − 1)-colored primitive Fishburn matrices explaining b_k(q) and λ_k(q), and formalize Jelínek's matrix enumeration theorem in Lean 4; (2) classify off-diagonal and self-dual interval-order slices in [Jel12] admitting polynomial continued fractions; (3) find an explicit positive representing measure on [0, ∞) for the c = −1 q-Meixner functional at integers q ≥ 2.

## Acknowledgements

I thank Michael J. Schlosser for reading the earlier draft and suggesting Simion and Stanton's octabasic Laguerre polynomials alongside Jiang Zeng's continued-fraction papers, recommending a fuller treatment of the q-Meixner connection, pointing out the Newton-basis and Jelínek Lemma 2.8 route to the (q, y)-Fubini and four-parameter continued fractions, and giving candid feedback that prompted the manuscript restructure, as well as the Mathlib community and the authors of the foundational works cited below.

## Code and data availability

The Lean 4 formalization, standalone Python verification scripts, and manuscript sources are included in the companion Apache 2.0 repository; see Appendix A.

## Appendix A: Lean 4 formalization, verification mapping, and provenance

Verified in Lean 4 (`v4.36.0`) against Mathlib (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with targeted `Mathlib.*` imports, zero `sorry`, zero `native_decide`, and standard axioms (`propext`, `Classical.choice`, `Quot.sound`) across `Solution.lean`, `OeisA289315/{Defs,Catalytic,Convergents,Hankel,FourParam,QMeixner}.lean`, and `Audit.lean`. `comparator.json` audits the nine declarations `fishburnGF_hasSum`, `bala_continuant_eval_bridge`, `bala_cf1_cf2_contraction_eq`, `bala_cf1_parametric`, `bala_cf2_parametric`, `bala_cf1_cf2_tendsto`, `fishburn_hankel_det`, `bala_oeis_a005321_a289314_a289315`, and `fishburn_initial_values_and_boundary_locks`, while `FourParam.lean` (`fourParam_parametric`, `fourParam_tendsto`, `fourParam_hankel_det`, `jelinek_lemma_2_8_feq`, `fubiniGF_eq_fourParamGF`, `fubini_sfrac_parametric`, `fubini_sfrac_tendsto`, `fishburnGF_eq_fourParamGF`, `fishburnGF_eq_one_add_cf2_fourParamGF`) and `QMeixner.lean` (`orthPoly_favard_orth`, `basisMoment_newtonBasis`, `fishburnMoment_newtonBasis`, `qMeixnerPoly_orthogonality`, `cf1ConvQ_two_mul_coeff`) formalize the four-parameter, (q, y)-Fubini, and division-free q-Meixner theorems. Reproduction commands: `lake exe cache get`, `lake build Challenge OeisA289315 Solution Audit`, `lake env leanchecker -v Challenge`, `lake env leanchecker -v Solution`, `lake env leanchecker --fresh Solution`, and `python verify/verify_oeis_a289315.py --selfcheck`.

Pinned provenance (`2026-12-13`, `oeis/oeisdata` HEAD `a127d46de33c653c365bc87c6eea87620fd4dba7`): A289315 (rev. 28, blob `a9edca13d2214ec6d749e221568965efd6c45af6`), A289314 (rev. 30, blob `1f79589aa82df311b0e2db6799c61191c14bf09b`), A005321 (rev. 95, blob `6a356df88434346f7e85bcdac9da3b984d48ac6d`), A139382 (`941936e04eb58de8dd56c0d1309d0702b1b7b835`), A169726 (`e789adf45ec28287b70b394deef2d09231e0e375`), A005327 (`0ba44a8fde70406b4953f841f088e19b76fb3c84`), A022493 (`9a0adcc938bbc83415f9bfc5bce1a84f2dbf6c31`), A369415 (`37db4780940ecedc6d711f3b11a99331a0d299cf`), A369336 (`426e025813ad1802119b4871cdd348b4b0cc8ab6`), and `lefttosolve2/open-math-agents` (`4d0f6c3af2ad0b8104d4a34426cb8b849b543efd`). I directed this research and take sole responsibility as human author and maintainer; `gemini-4-carbon`, `gemini-4-neon`, and `gpt-6.2-sol` provided automated proof, verification, drafting, and read-only audit assistance under my direction.

## References

- [AND15] R. Álvarez-Nodarse and A. J. Durán, *J. Math. Anal. Appl.* 424(1) (2015), 304-320.
- [AJ14] G. E. Andrews and V. Jelínek, *European J. Combin.* 39 (2014), 178-187.
- [AK76] E. Andresen and K. Kjeldsen, *Discrete Math.* 14(2) (1976), 103-119.
- [Bal15] P. Bala, *Some S-fractions related to sin(ax)/cos(bx) and cos(ax)/cos(bx)*, OEIS note (2015).
- [Bal17a] P. Bala, *OEIS A289315* (2017).
- [Bal17b] P. Bala, *OEIS A289314* (2017).
- [BCDK10] M. Bousquet-Mélou, A. Claesson, M. Dukes, and S. Kitaev, *J. Combin. Theory Ser. A* 117(7) (2010), 884-909.
- [Fla80] P. Flajolet, *Discrete Math.* 32(2) (1980), 125-161.
- [Gre76] T. L. Greenough, Ph.D. thesis, Dartmouth College (1976).
- [He26] Z. He, Zenodo `doi:10.5281/zenodo.25129664` (2026).
- [HJS23] H.-K. Hwang, E. Y. Jin, and M. J. Schlosser, *Random Structures Algorithms* 62(2) (2023), 479-518.
- [Jel12] V. Jelínek, *J. Combin. Theory Ser. A* 119(3) (2012), 599-614 (`arXiv:1106.2261v1`).
- [KSZ11] A. Kasraoui, D. Stanton, and J. Zeng, *Adv. in Appl. Math.* 47(2) (2011), 216-239 (`arXiv:0810.3232v2`).
- [KZ00] D. Kim and J. Zeng, *Ramanujan J.* 4(4) (2000), 421-427.
- [KS98] R. Koekoek and R. F. Swarttouw, TU Delft Report 98-17 (1998), Sec. 3.13.
- [OMA26] Open Math Agents Contributors, `lefttosolve2/open-math-agents` (`oeis-a022493.lean`, 2026).
- [Rog07] L. J. Rogers, *Proc. London Math. Soc.* (2) 4 (1907), 72-89.
- [SS94] R. Simion and D. Stanton, *SIAM J. Math. Anal.* 25(2) (1994), 712-719 (`arXiv:math/9307219`).
- [SS96] R. Simion and D. Stanton, *J. Comput. Appl. Math.* 68(1-2) (1996), 297-329.
- [Slo17] N. J. A. Sloane et al., *OEIS A005321* (2008-2026).
- [Sok23] A. D. Sokal, *Expo. Math.* 41(2) (2023), 245-287.
- [SZ22] A. D. Sokal and J. Zeng, *Adv. in Appl. Math.* 138 (2022), Art. 102341.
- [Sti94] T. J. Stieltjes, *Ann. Fac. Sci. Toulouse* 8 (1894), J1-J122.
- [Wal48] H. S. Wall, *Analytic Theory of Continued Fractions*, Van Nostrand (1948).
- [Zag01] D. Zagier, *Topology* 40(5) (2001), 945-960.
- [Zen95] J. Zeng, *J. Comput. Appl. Math.* 57(3) (1995), 413-424.
