# Stieltjes Continued Fractions, Weighted Motzkin Paths, and q-Meixner Polynomials for Generalized q-Fishburn Series

**Author:** Lucas Flowers (Purdue University, West Lafayette, IN 47907, USA; flower58@purdue.edu)  
**Date:** December 15, 2026  
**2020 Mathematics Subject Classification:** Primary 05A15; Secondary 05A30, 30B70, 33D45, 68V20  
**arXiv Categories:** math.CO, cs.LO  
**Keywords:** Fishburn matrices, interval orders, weighted Motzkin paths, Stieltjes continued fractions, q-Stirling numbers, (q, y)-Fubini numbers, q-Meixner polynomials, octabasic Laguerre polynomials, Hankel determinants  
**Note:** Appendix A records the Lean 4 formalization mapping, verification instructions, and disclosure of automated assistance.

## Abstract

For a commutative ring R and q ∈ R, let F_q(X) = ∑_{n ≥ 0} X^n ∏_{i=1}^n (q^i − 1)/(1 + (q^i − 1)X) ∈ R⟦X⟧; at integers q ≥ 2, [X^n]F_q(X) counts n × n (q − 1)-colored primitive Fishburn matrices (OEIS A005321, A289314, and A289315 for q = 2, 3, 4). Working in the rational Newton basis B_n(t; q, c) = t^n ∏_{i=1}^n (1 − c[i]_q t)⁻¹ via Flajolet-Viennot weighted Motzkin paths, I prove a division-free four-parameter Stieltjes continued fraction in R⟦t⟧ with factorized partial numerators α_{2k−1} = q^(k−1)(a + b[k]_q) and α_{2k} = [k]_q(c + b q^k), exact t^m-adic convergent remainders, closed Hankel determinants, and a functional-equation bridge to Lemma 2.8 of Jelínek (2012).

Direct substitutions of (a, b, c) recover Zeng's q-Charlier q-Bell fraction at (y, 0, 1), Simion and Stanton's q-Laguerre factorial fraction at (0, 1, 0), and the two-parameter (q, y)-Fubini Stieltjes continued fraction at (0, y, 1). Specializing (a, b, c) = (0, q − 1, −(q − 1)) and applying odd contraction settle all six July 2017 continued-fraction conjectures of Peter Bala for F_q(X) over every commutative ring R, yielding both det([X^(i+j)]F_q(X))_{0 ≤ i, j < m} = q^(C(m, 3)) ∏_{r=1}^{m−1} (q^r − 1)^(3(m−r)) and the closed shifted Hankel determinant. I also prove division-free Favard orthogonality, an explicit Newton-basis expansion, and continuant reciprocity over R for the associated monic orthogonal polynomials, identify them over ℚ(q, y) with the q-Meixner polynomials M_n(1 + (q − 1)T; 1, y; q⁻¹), and compare them with Simion-Stanton octabasic Laguerre polynomials. All main algebraic theorems over R are mechanically verified in Lean 4, as documented in Appendix A.

## 1. Introduction and main results

### 1.1 Colored Fishburn matrices and Bala's conjectures

An n × n upper-triangular matrix A = (a_{i,j})_{1 ≤ i, j ≤ n} with entries in {0, 1, …, q − 1} (a_{i,j} = 0 for i > j) is a *(q − 1)-colored primitive Fishburn matrix* of dimension n if every row and every column contains at least one nonzero entry, with the empty 0 × 0 matrix included at n = 0. At n = 1, the single entry a_{1,1} ∈ {1, …, q − 1} gives q − 1 matrices. At n = 2, an upper-triangular matrix [[a_{1,1}, a_{1,2}], [0, a_{2,2}]] has a nonzero bottom row if and only if a_{2,2} ≠ 0 and a nonzero left column if and only if a_{1,1} ≠ 0, leaving a_{1,2} ∈ {0, 1, …, q − 1} unconstrained. There are therefore (q − 1)² + (q − 1)³ = q(q − 1)² such 2 × 2 matrices (2, 12, and 36 for q = 2, 3, and 4); at q = 2, the two (0, 1)-matrices [[1, 0], [0, 1]] and [[1, 1], [0, 1]] correspond to the two unlabeled interval orders on two elements without duplicated holdings [Gre76, Slo17].

More generally, OEIS A005321 (1, 1, 2, 10, 122, 3346, …) counts primitive (0, 1) Fishburn matrices by dimension n. By contrast, the weight-counted Fishburn numbers OEIS A022493 (1, 1, 2, 5, 15, 53, …) enumerate nonnegative-integer Fishburn matrices by total entry sum [Zag01, BCDK10]. At q = 3 and q = 4, OEIS A289314 (1, 2, 12, 264, 19632, …) and A289315 (1, 3, 36, 2052, 505764, …) record the dimension counts over {0, 1, 2} and {0, 1, 2, 3} [Bal17b, Bal17a, HJS23].

Jovović posted the rational-product ordinary generating function for q = 2 on the OEIS in 2008 [Slo17]. Jelínek [Jel12, Theorem 2.1] (at v = w = x = y = q − 1 plus the n = 0 empty matrix, generalizing [Jel12, Corollary 2.4] at q = 2) later proved that for every integer q ≥ 2, the dimension generating function of (q − 1)-colored primitive Fishburn matrices is

> F_q(X) := ∑_{n ≥ 0} X^n ∏_{i=1}^n (q^i − 1) / (1 + (q^i − 1)X).    (1.1)

Because the n-th summand carries the factor X^n, only n ≤ d contributes to [X^d]F_q(X); for instance, the n = 1 and n = 2 summands contribute −(q − 1)² + (q − 1)(q² − 1) = q(q − 1)² to [X²]F_q(X), recovering the 2 × 2 count above. Over any commutative ring R and any element q ∈ R, each denominator 1 + (q^i − 1)X has constant term 1 and is a multiplicative unit in R⟦X⟧, so F_q(X) defines a formal power series in R⟦X⟧.

In July 2017, Peter Bala conjectured on OEIS A289315, A289314, and A005321 [Bal17a, Bal17b, Slo17] that for q ∈ {2, 3, 4} the series F_q(X) admits both the pure Stieltjes continued fraction (CF1) and the headed Stieltjes continued fraction (CF2):

> CF1:  F_q(X) = 1 / (1 − c_1(q)X / (1 − c_2(q)X / (1 − c_3(q)X / (1 − ···)))),    (1.2)
>
> CF2:  F_q(X) = 1 + d_0(q)X / (1 − d_1(q)X / (1 − d_2(q)X / (1 − ···))),    (1.3)

with polynomial partial numerators defined for k ≥ 1 by

> c_{2k−1}(q) = q^(k−1)(q^k − 1),    c_{2k}(q) = (q^k − 1)²,    (1.4)
>
> d_0(q) = q − 1,    d_{2k−1}(q) = q^k(q^k − 1),    d_{2k}(q) = (q^(k+1) − 1)(q^k − 1).    (1.5)

### 1.2 Proof idea

A tempting starting move on (1.1) is the Möbius change of variables X = z/(1 + z), which turns the denominators 1 + (q^i − 1)X into geometric factors 1 + q^i z matching classical Rogers-Fine series. That substitution introduces a genuine singularity: setting F~_q(z) := F_q(z/(1 + z)), the Stieltjes partial numerators of F~_q(−w) over ℚ(q) begin s_1(q) = −(q − 1), s_2(q) = −q(q − 2), and s_3(q) = −(q − 1)³(q + 1)/(q − 2) ∉ ℚ[q]. At q = 2, s_2(2) = 0 kills the degree-2 term of 1 − F~_2(z)⁻¹ = z + O(z³), so F~_2(z) = 1 + z + z² + 7z³ + ··· has no regular Stieltjes continued fraction in z (Remark 3.3).

Keeping the rational Newton basis B_n(t; q, c) := t^n ∏_{i=1}^n (1 − c[i]_q t)⁻¹ intact and embedding F_q(X) into a four-parameter series F(t; q, a, b, c) ∈ R⟦t⟧ avoids that singularity. Forming Gaussian q-binomial column series C_k(t) = ∑_{m ≥ k} w_{m,k}(q, a, b) B_m(t; q, c) lets the polynomial absorption identity [k + 1]_q [m choose k + 1]_q = [m − k]_q [m choose k]_q clear the shift B_{n+1} = t(B_n + c[n + 1]_q B_{n+1}) with zero division by q, q − 1, or q − 2. Each column C_k(t) then becomes the Flajolet-Viennot generating series of weighted Motzkin paths ending at height k, yielding the Stieltjes unit tails, closed Hankel determinants, explicit Newton expansions, and four classical q-series families by direct substitutions of (a, b, c).

### 1.3 Main results

Throughout, let R be a commutative ring with 1. For q ∈ R and n ∈ ℕ, define the division-free q-integer, q-factorial, rising (q − 1)-product, and Gaussian q-binomial coefficient in R by

> [n]_q := ∑_{j=0}^{n−1} q^j,    [n]_q! := ∏_{i=1}^n [i]_q,    φ_n(q) := ∏_{i=1}^n (q^i − 1),

and [n choose 0]_q = 1, [0 choose k + 1]_q = 0, [n + 1 choose k + 1]_q = q^(k+1)[n choose k + 1]_q + [n choose k]_q.

Every formal series u(t) ∈ R⟦t⟧ with u(0) = 1 is invertible in R⟦t⟧. For a sequence γ = (γ_1, γ_2, …) in R, define the polynomial continuants (P_m(γ; t), Q_m(γ; t)) ∈ R[t]² by (P_0, Q_0) = (0, 1), (P_1, Q_1) = (1, 1), and

> P_{m+2}(γ; t) = P_{m+1}(γ; t) − γ_{m+1} t P_m(γ; t),    Q_{m+2}(γ; t) = Q_{m+1}(γ; t) − γ_{m+1} t Q_m(γ; t),

so Q_m(γ; 0) = 1 for all m ≥ 0. Define the depth-n nested Stieltjes convergent S_n(γ; k, t) ∈ R⟦t⟧ by S_0(γ; k, t) = 1 and S_{n+1}(γ; k, t) = (1 − γ_k t S_n(γ; k + 1, t))⁻¹. For m = 0, 1, 2, 3, the continuant pairs at k = 1 are

> (P_0, Q_0) = (0, 1),    (P_1, Q_1) = (1, 1),    (P_2, Q_2) = (1, 1 − γ_1 t),    (P_3, Q_3) = (1 − γ_2 t, 1 − (γ_1 + γ_2)t),

matching the index convention S_n(γ; 1, t) = P_{n+1}(γ; t) Q_{n+1}(γ; t)⁻¹ (so S_0 = 1 = P_1/Q_1, S_1 = (1 − γ_1 t)⁻¹ = P_2/Q_2, and S_2 = (1 − γ_2 t)(1 − (γ_1 + γ_2)t)⁻¹ = P_3/Q_3). Throughout this paper, paired Jacobi weights λ_k = α_{2k−1} α_{2k} are 1-indexed (k ≥ 1, with λ_0 := 0).

**Theorem 1.1** (*Four-parameter Stieltjes continued fraction and Jelínek shift*). Let R be a commutative ring and q, a, b, c ∈ R. Define the rational-basis series

> F(t; q, a, b, c) := ∑_{n ≥ 0} (∏_{i=1}^n (a + b[i]_q)) t^n ∏_{i=1}^n (1 − c[i]_q t)⁻¹ ∈ R⟦t⟧,    (1.6)

and define α = (α_m)_{m ≥ 1} and λ_k(q, a, b, c) := α_{2k−1} α_{2k} in R for k ≥ 1 by

> α_{2k−1}(q, a, b, c) = q^(k−1)(a + b[k]_q),    α_{2k}(q, a, b, c) = [k]_q(c + b q^k),    λ_k(q, a, b, c) = q^(k−1)[k]_q(a + b[k]_q)(c + b q^k).    (1.7)

1. *Unit-tail unfolding and convergent remainders:* There exist unit power series G_m(t) ∈ R⟦t⟧ (m ≥ 1) with G_1(t) = F(t; q, a, b, c), G_m(0) = 1, and G_m(t) = (1 − α_m t G_{m+1}(t))⁻¹. For every m ≥ 0, F(t; q, a, b, c) Q_m(α; t) − P_m(α; t) = (∏_{j=1}^m α_j) t^m + O(t^(m+1)), and for all 0 ≤ d ≤ n, [t^d]S_n(α; 1, t) = [t^d]F(t; q, a, b, c).
2. *Closed Hankel determinants:* For every m ≥ 0, the m × m Hankel matrix H_m(q, a, b, c) = ([t^(i+j)]F(t; q, a, b, c))_{0 ≤ i, j < m} satisfies
   > det H_m(q, a, b, c) = ∏_{k=0}^{m−1} ∏_{r=1}^k λ_r(q, a, b, c) = q^(C(m, 3)) ∏_{r=1}^{m−1} ([r]_q(a + b[r]_q)(c + b q^r))^(m−r).    (1.8)
3. *Jelínek Lemma 2.8 functional equation:* For any v, w ∈ R, the diagonal interval-order specialization H(t; v, w) := F(t; 1 + w, 0, w(1 + v), −w) satisfies
   > (1 + v t)H(t; v, w) = 1 + (v + w + v w)t H(t; v + w + v w, w).    (1.9)

Define the unweighted q-Stirling numbers of the second kind S_q(n, k) ∈ R by S_q(0, 0) = 1, S_q(n, 0) = S_q(0, k) = 0 for n, k ≥ 1, and S_q(n, k) = [k]_q S_q(n − 1, k) + S_q(n − 1, k − 1) for 1 ≤ k ≤ n. Specializing Theorem 1.1 at (a, b, c) = (0, y, 1) resolves the two-parameter (q, y)-Fubini Stieltjes continued fraction across all degrees.

**Corollary 1.2** (*The (q, y)-Fubini Stieltjes continued fraction*). Over any commutative ring R and any q, y ∈ R, the (q, y)-Fubini ordinary generating series

> Φ_{q,y}(t) := ∑_{n ≥ 0} (∑_{k=0}^n S_q(n, k)[k]_q! y^k) t^n ∈ R⟦t⟧    (1.10)

equals F(t; q, 0, y, 1) and admits the Stieltjes continued fraction with partial numerators α_{2k−1}(q, y) = y q^(k−1)[k]_q and α_{2k}(q, y) = [k]_q(1 + y q^k) (k ≥ 1), coefficient stabilization [t^d]S_n(α(q, y); 1, t) = [t^d]Φ_{q,y}(t) for 0 ≤ d ≤ n, and Hankel determinants

> det([t^(i+j)]Φ_{q,y}(t))_{0 ≤ i, j < m} = q^(C(m, 3)) y^(C(m, 2)) ∏_{r=1}^{m−1} ([r]_q²(1 + y q^r))^(m−r).

For Bala's headed expansion CF2, define the polynomial continuants (P_m^(2)(X), Q_m^(2)(X)) ∈ R[X]² by (P_0^(2), Q_0^(2)) = (0, 1), (P_1^(2), Q_1^(2)) = (1, 1), (P_2^(2), Q_2^(2)) = (1 + d_0(q)X, 1), and (P_{m+3}^(2), Q_{m+3}^(2)) = (P_{m+2}^(2), Q_{m+2}^(2)) − d_{m+1}(q)X(P_{m+1}^(2), Q_{m+1}^(2)). Write F_q^(1,n)(X) = S_n(c(q); 1, X), F_q^(2,0)(X) = 1, and F_q^(2,n+1)(X) = 1 + d_0(q)X S_n(d(q); 1, X).

**Theorem 1.3** (*Parametric resolution of Bala's CF1 and CF2*). Over any commutative ring R and any q ∈ R:
1. F_q(X) = F(X; q, 0, q − 1, −(q − 1)) = 1 + (q − 1)X F(X; q, 0, q(q − 1), −(q − 1)).
2. There exist unit tail families (G_m)_{m ≥ 1} and (D_m)_{m ≥ 1} in R⟦X⟧ with G_1 = F_q, F_q = 1 + d_0(q)X D_1, G_m(0) = D_m(0) = 1, G_m = (1 − c_m(q)X G_{m+1})⁻¹, and D_m = (1 − d_m(q)X D_{m+1})⁻¹.
3. Writing (P_m^(1), Q_m^(1)) = (P_m(c(q); X), Q_m(c(q); X)), one has F_q^(i,n) = P_{n+1}^(i)(Q_{n+1}^(i))⁻¹ for i ∈ {1, 2}, (P_{2k+1}^(1), Q_{2k+1}^(1)) = (P_{2k+1}^(2), Q_{2k+1}^(2)), F_q^(1,2k) = F_q^(2,2k), and for every m ≥ 0,
   > F_q Q_m^(1) − P_m^(1) = (∏_{j=1}^m c_j(q)) X^m + O(X^(m+1)),    F_q Q_m^(2) − P_m^(2) = (∏_{j=0}^{m−1} d_j(q)) X^m + O(X^(m+1)).
4. For all 0 ≤ d ≤ n, [X^d]F_q^(1,n)(X) = [X^d]F_q^(2,n)(X) = [X^d]F_q(X), so both truncation sequences converge coefficientwise to F_q(X).

**Corollary 1.4** (*Resolution of Bala's OEIS conjectures*). For every integer q ≥ 2, and in particular for q = 2 (OEIS A005321), q = 3 (OEIS A289314), and q = 4 (OEIS A289315), both continued fractions CF1 and CF2 in (1.2) and (1.3) converge coefficientwise in ℤ⟦X⟧ to F_q(X).

To state the orthogonal-polynomial and Hankel results, define the contracted Jacobi parameters

> b_0(q) = q − 1,    b_k(q) = (q^k − 1)² + q^k(q^(k+1) − 1)  (k ≥ 1),    λ_k(q) = c_{2k−1}(q)c_{2k}(q) = q^(k−1)(q^k − 1)³  (k ≥ 1),    (1.11)

the monic polynomials p_n(Y) ∈ R[Y] by p_0(Y) = 1, p_1(Y) = Y − b_0(q), and p_{n+1}(Y) = (Y − b_n(q))p_n(Y) − λ_n(q)p_{n−1}(Y) (n ≥ 1), the monic Newton basis N_k(Y) = ∏_{i=0}^{k−1} (Y + q^i − 1) ∈ R[Y], and the R-linear moment functional L : R[Y] → R determined by L(Y^m) = [X^m]F_q(X).

For the basic hypergeometric comparison, pass to the reciprocal base Q = q⁻¹ (which maps integers q ≥ 2 into the convergent regime 0 < Q < 1 of Gasper and Rahman [GR04, (1.2.22)] and Koekoek and Swarttouw [KS98, (0.4.2)]), and define the Q-shifted factorial and ₂φ₁ series by

> (a; Q)_k := ∏_{j=0}^{k−1} (1 − a Q^j)  (k ≥ 0),    ₂φ₁(α_1, α_2; β_1; Q, z) := ∑_{k ≥ 0} ((α_1; Q)_k (α_2; Q)_k / ((β_1; Q)_k (Q; Q)_k)) z^k,    (1.12)

where 1 + s − r = 0 carries no quadratic Q^(C(k, 2)) weight and the sum terminates at k = n when α_1 = Q^(−n). Thus the q-Meixner polynomial of [KS98, Sec. 3.13] is M_n(ξ; b_0, c_0; Q) := ₂φ₁(Q^(−n), ξ; b_0 Q; Q, −Q^(n+1)/c_0).

**Theorem 1.5** (*q-Meixner orthogonality, explicit Newton expansion, and Hankel determinants*). Let R be any commutative ring and q ∈ R.
1. *Newton moments, explicit Newton expansion, Favard orthogonality, and reciprocal continuants:* For all k, m, n ∈ ℕ and 0 ≤ j ≤ n,
   > p_n(Y) = ∑_{k=0}^n (−1)^(n−k) q^(C(n−k, 2)) [n choose k]_q² φ_{n−k}(q) N_k(Y) ∈ R[Y],    (1.13)
   together with L(N_k(Y)) = φ_k(q), L(p_m(Y)p_n(Y)) = δ_{m,n} ∏_{r=1}^n λ_r(q), [X^j]Q_{2n}^(1)(X) = [Y^(n−j)]p_n(Y), and L(Y^r p_n(Y)) = 0 for 0 ≤ r < n.
2. *Hypergeometric q-Meixner identification:* Over ℚ(q, y) with Q = q⁻¹, the monic orthogonal polynomials p_n^Fub(T) of Φ_{q,y}(t) satisfy
   > M_n(1 + (q − 1)T; 1, y; Q) = (Q^(n²) / (y^n (Q; Q)_n)) (1 − q)^n p_n^Fub(T),    (1.14)
   where M_n(ξ; b_0, c_0; Q) = ₂φ₁(Q^(−n), ξ; b_0 Q; Q, −Q^(n+1)/c_0) is the q-Meixner polynomial [KS98, Sec. 3.13]. Specializing y = −1 and Y = −(q − 1)T (so ξ = 1 − Y) gives M_n(1 − Y; 1, −1; Q) = κ_n p_n(Y) over ℚ(q) with κ_n = (−1)^n Q^(n²)/(Q; Q)_n.
3. *Closed Hankel determinants:* For every m ≥ 0, the m × m Hankel matrix H_m(q) = ([X^(i+j)]F_q(X))_{0 ≤ i, j < m} satisfies
   > det H_m(q) = ∏_{k=0}^{m−1} ∏_{r=1}^k λ_r(q) = q^(C(m, 3)) ∏_{r=1}^{m−1} (q^r − 1)^(3(m−r)).    (1.15)

**Corollary 1.6** (*Shifted Fishburn Hankel determinants and Stieltjes positivity*). Over any commutative ring R, any q ∈ R, and every m ≥ 0, the shifted m × m Hankel matrix H_m^(1)(q) := ([X^(i+j+1)]F_q(X))_{0 ≤ i, j < m} satisfies

> det H_m^(1)(q) = (q − 1)^m ∏_{r=1}^{m−1} (q^r(q^r − 1)²(q^(r+1) − 1))^(m−r) = (q − 1)^m q^(C(m+1, 3)) ∏_{r=1}^{m−1} ((q^r − 1)²(q^(r+1) − 1))^(m−r).    (1.16)

In particular, at every integer q ≥ 2, both det H_m(q) > 0 and det H_m^(1)(q) > 0 for all m ≥ 0, so ([X^n]F_q(X))_{n ≥ 0} is a Stieltjes moment sequence supported on [0, ∞).

**Table 1.** Summary of core symbols and (a, b, c) specializations of F(t; q, a, b, c).

| Object / specialization | Definition | Role in proof |
|:---|:---|:---|
| B_n(t; q, c), N_k(Y; q, c) | t^n ∏_{i=1}^n (1 − c[i]_q t)⁻¹, ∏_{i=0}^{k−1} (Y − c[i]_q) | Kronecker-dual rational and Newton bases |
| w_{m,k}(q, a, b) | [m choose k]_q ∏_{i=k+1}^m (a + b[i]_q) | Catalytic weights (eq. (2.5)) |
| C_k(t), R_{d,k} | ∑_{m ≥ k} w_{m,k} B_m(t; q, c), [t^d]C_k(t) | Weighted Motzkin paths ending at height k |
| b_k, λ_k (k ≥ 1) | α_{2k} + α_{2k+1} (b_0 = α_1), α_{2k−1} α_{2k} | Motzkin level (k ≥ 0) and down (k ≥ 1) weights |
| L_m, Δ_m | (R_{i,k})_{0 ≤ i, k < m}, diag(Λ_0, …, Λ_{m−1}) | H_m = L_m Δ_m L_mᵀ with Λ_k = ∏_{r=1}^k λ_r |
| G_m(X), D_m(X) | Unit S-fraction tails of CF1 and CF2 | Convergent remainders (Theorem 1.3) |
| (a, b, c) = (y, 0, 1) | ∑_{n ≥ 0} (∑_{k=0}^n S_q(n, k)y^k)t^n | Zeng's q-Bell / q-Charlier S-fraction |
| (a, b, c) = (0, 1, 0) | ∑_{n ≥ 0} [n]_q! t^n | Simion-Stanton q-Laguerre S-fraction |
| (a, b, c) = (0, y, 1) | Φ_{q,y}(t) (Corollary 1.2) | (q, y)-Fubini / q-Meixner (b_0 = 1, c_0 = y) |
| (0, q − 1, −(q − 1)) | F_q(X) (Theorem 1.3) | Bala's CF1; (0, q(q − 1), −(q − 1)) gives CF2 tail |

### 1.4 Worked examples for 0 ≤ n ≤ 3

Before entering the general proofs, Table 1 and the example below write out the initial coefficients, orthogonal polynomials, Newton expansions, q-Meixner scaling, and Motzkin-path Hankel factorization explicitly for 0 ≤ n ≤ 3.

**Example 1.7** (*Concrete algebraic evaluations for 0 ≤ n ≤ 3*). Let R = ℤ[q, y] (or ℤ[q] after specializing y = −1).

(a) *(q, y)-Fubini and q-Fishburn coefficients:* From S_q(n, k) = [k]_q S_q(n − 1, k) + S_q(n − 1, k − 1), the nonzero q-Stirling rows through n = 3 are S_q(0, 0) = 1, S_q(1, 1) = 1, (S_q(2, 1), S_q(2, 2)) = (1, 1), and (S_q(3, 1), S_q(3, 2), S_q(3, 3)) = (1, 2 + q, 1). Multiplying by [k]_q! y^k gives

> [t^0]Φ_{q,y}(t) = 1,    [t^1]Φ_{q,y}(t) = y,    [t^2]Φ_{q,y}(t) = y + (1 + q)y²,
>
> [t^3]Φ_{q,y}(t) = y + (1 + q)(2 + q)y² + (1 + q)(1 + q + q²)y³.

Substituting y = −1 and t = −(q − 1)X via F_q(X) = Φ_{q,−1}(−(q − 1)X) cancels the lower terms (−1 + (1 + q)(2 + q) − (1 + q)(1 + q + q²) = −q(q² + q − 1) at n = 3) and produces

> F_q(X) = 1 + (q − 1)X + q(q − 1)² X² + q(q − 1)³(q² + q − 1)X³ + O(X⁴),

giving ([X²]F_q, [X³]F_q) = (2, 10) at q = 2, (12, 264) at q = 3, and (36, 2052) at q = 4. Likewise, the depth-3 convergent S_3(c(q); 1, X) = P_4^(1)(X)/Q_4^(1)(X) = (1 − (c_2 + c_3)X)/(1 − (c_1 + c_2 + c_3)X + c_1 c_3 X²) expands with c_1 = q − 1, c_2 = (q − 1)², and c_3 = q(q² − 1) to match all four coefficients through X³.

(b) *Orthogonal polynomials p_n(Y), Newton expansions, and continuants Q_{2n}^(1)(X):* With N_0(Y) = 1, N_1(Y) = Y, N_2(Y) = Y(Y + q − 1), and N_3(Y) = Y(Y + q − 1)(Y + q² − 1), equation (1.13) and the even continuants through n = 3 read

> p_0(Y) = N_0(Y) = 1,    Q_0^(1)(X) = 1,
>
> p_1(Y) = N_1(Y) − (q − 1)N_0(Y) = Y − (q − 1),    Q_2^(1)(X) = 1 − (q − 1)X,
>
> p_2(Y) = N_2(Y) − (q + 1)²(q − 1)N_1(Y) + q(q − 1)(q² − 1)N_0(Y) = Y² − (q³ + q² − 2q)Y + q(q − 1)(q² − 1),
>
> Q_4^(1)(X) = 1 − (q³ + q² − 2q)X + q(q − 1)(q² − 1)X²,
>
> p_3(Y) = N_3(Y) − [3]_q² φ_1(q)N_2(Y) + q[3]_q² φ_2(q)N_1(Y) − q³ φ_3(q)N_0(Y).

At q = 2, where a_2(0..4) = (1, 1, 2, 10, 122), (b_0, b_1, b_2) = (1, 7, 37), and (λ_1, λ_2) = (1, 54), these specialize to p_0 = 1, p_1 = Y − 1, p_2 = Y² − 8Y + 6, and p_3 = N_3(Y) − 49N_2(Y) + 294N_1(Y) − 168N_0(Y) = Y³ − 45Y² + 248Y − 168, with Q_6^(1)(X) = 1 − 45X + 248X² − 168X³. Directly on a_2, L(p_2) = 2 − 8(1) + 6(1) = 0, L(Y p_2) = 10 − 8(2) + 6(1) = 0, L(p_2²) = L(Y² p_2) = 122 − 8(10) + 6(2) = 54 = λ_1(2)λ_2(2), and L(p_3) = 10 − 45(2) + 248(1) − 168(1) = 0.

(c) *q-Meixner scaling at n = 1:* With Q = q⁻¹, expanding (1.12) at n = 1 gives M_1(1 + (q − 1)T; 1, y; Q) = 1 − T/y = (Q(1 − q)/(y(1 − Q)))(T − y), and at y = −1, Y = −(q − 1)T,

> M_1(1 − Y; 1, −1; Q) = 1 + ((1 − Q⁻¹)Y / (1 − Q)²) Q² = 1 − (Q / (1 − Q))Y = −(Q / (1 − Q))(Y − (q − 1)) = κ_1 p_1(Y),

since Q/(1 − Q) = 1/(q − 1) and κ_1 = −Q/(1 − Q).

(d) *Explicit L_3 Δ_3 L_3ᵀ Motzkin-path factorization at q = 2:* Using (b_0(2), b_1(2)) = (1, 7) and (Λ_0, Λ_1, Λ_2) = (1, 1, 54), the Rogers-Stieltjes rows are R_{0,•}(2) = (1, 0, 0), R_{1,•}(2) = (1, 1, 0), and R_{2,•}(2) = (2, 8, 1), where R_{2,1}(2) = 1 + 7 = 8 sums the two Motzkin paths of length 2 from height 0 to height 1 (level-then-up of weight 1 · 1 plus up-then-level of weight 1 · 7). The 3 × 3 Hankel matrix factors as

> H_3(2) = [[1, 1, 2], [1, 2, 10], [2, 10, 122]] = [[1, 0, 0], [1, 1, 0], [2, 8, 1]] · diag(1, 1, 54) · [[1, 1, 2], [0, 1, 8], [0, 0, 1]] = L_3 Δ_3 L_3ᵀ,

giving det H_3(2) = 54 and decomposing a_2(4) = 122 = 2² · 1 + 8² · 1 + 1² · 54 by the midpoint height k ∈ {0, 1, 2} of length-4 Motzkin excursions.

### 1.5 Relation to prior work and organization

Greenough [Gre76], Jovović [Slo17], and Jelínek [Jel12] built the generating-function theory of primitive Fishburn matrices. Hwang, Jin, and Schlosser [HJS23] derived fixed-dimension partial-fraction asymptotics and studied the binary Andresen-Kjeldsen recurrences [AK76] on OEIS A005321, A289314, and A289315, keeping these dimension counts distinct from row-Fishburn q-series [AJ14] and weight-counted Fishburn numbers [Zag01, BCDK10].

On the continued-fraction and orthogonal-polynomial side, Simion and Stanton [SS94, SS96] introduced the octabasic Laguerre polynomials for eight-statistic permutation enumeration. Zeng [Zen95] proved Stieltjes continued fractions for the q-Bell polynomials ∑_{k=0}^n S_q(n, k)y^k via q-Charlier polynomials, while Kim and Zeng [KZ00], Kasraoui, Stanton, and Zeng [KSZ11], and Sokal and Zeng [SZ22] developed Wall, Al-Salam-Chihara q-Laguerre, and multivariate master continued fractions for permutations, set partitions, and matchings. Multiplying S_q(n, k) by [k]_q! y^k lifts Zeng's q-Bell moments from q-Charlier to q-Meixner [KS98, AND15], and Theorem 1.1 captures all four families inside a single division-free framework over R (Table 3).

Section 2 develops the rational Newton basis, motivates C_k(t) via Flajolet-Viennot weighted Motzkin paths, and proves Theorem 1.1(1),(3) and Corollary 1.2. Section 3 specializes to F_q(X), proves odd contraction and Theorem 1.3 for Bala's CF1 and CF2, and records boundary evaluations and Möbius obstructions. Section 4 proves Theorem 1.5, Theorem 1.1(2), and Corollary 1.6 and compares the four specializations of Theorem 1.1 across the q-Askey scheme; Section 5 states three open problems, and Appendix A documents the Lean 4 formalization.

**Figure 1** (*Causal dependency graph of the proofs*). Starting from the top-left rational Newton basis B_n(t; q, c) and q-binomial absorption (Lemma 2.1), vertical arrows track duality and specialization down each column (Newton duality L(N_k) = φ_k(q) and the explicit p_n(Y) sum in Proposition 4.1 and Theorem 1.5(1), down to reciprocal continuants (P_m^(1), Q_m^(1)) and (P_m^(2), Q_m^(2)) in Section 3), while horizontal arrows propagate the Motzkin catalytic recurrences C_k(t) and Jelínek shift (Lemma 2.2 and Theorem 1.1) to the (q, y)-Fubini and Askey slices (Corollary 1.2 and Section 4.2), the Rogers-Stieltjes factorization H_m = L_m Δ_m L_mᵀ and q-Meixner / Hankel determinants (Theorem 1.5 and Corollary 1.6), and odd contraction for Bala's CF1, CF2, and OEIS A005321, A289314, A289315 (Proposition 3.1, Theorem 1.3, and Corollary 1.4).

## 2. Weighted Motzkin paths and the four-parameter S-fraction

### 2.1 Rational Newton basis and division-free q-binomial absorption

Fix a commutative ring R and elements q, a, b, c ∈ R. Define the rational Newton basis series in R⟦t⟧ by

> B_n(t; q, c) := t^n ∏_{i=1}^n (1 − c[i]_q t)⁻¹    (n ≥ 0).    (2.1)

Because each factor 1 − c[i]_q t has constant term 1, the coefficients satisfy [t^d]B_n(t; q, c) = 0 for d < n, [t^n]B_n(t; q, c) = 1, and (1 − c[n + 1]_q t)B_{n+1}(t; q, c) = t B_n(t; q, c), which rearranges to the one-step shift

> B_{n+1}(t; q, c) = t(B_n(t; q, c) + c[n + 1]_q B_{n+1}(t; q, c)).    (2.2)

The name rational Newton basis comes from coefficient pairing: if L_S : R[Y] → R sends Y^d to [t^d]S(t), reading [t^(d+1)] in (1 − c[r + 1]_q t)B_{r+1} = t B_r gives L_{B_{r+1}}((Y − c[r + 1]_q)f(Y)) = L_{B_r}(f(Y)). Iterating down to B_0 = 1 makes (B_r(t; q, c))_{r ≥ 0} Kronecker-dual to the monic Newton falling-factorial basis N_k(Y; q, c) := ∏_{i=0}^{k−1} (Y − c[i]_q) (Proposition 4.1).

**Lemma 2.1** (*Division-free q-integer split and q-binomial absorption*). For all m, k ∈ ℕ, the following identities hold in R:
1. (q − 1)[m]_q = q^m − 1, and [m]_q = [k]_q + q^k[m − k]_q whenever k ≤ m.
2. [k + 1]_q [m choose k + 1]_q = [m − k]_q [m choose k]_q whenever k ≤ m.
3. [m + 1 − k]_q [m + 1 choose k]_q = [m + 1]_q [m choose k]_q whenever k ≤ m + 1.

*Proof.* Over ℚ(q), parts (2) and (3) are immediate from [m choose k]_q = [m]_q!/([k]_q![m − k]_q!), hence hold universally in ℤ[q] and every commutative ring R; inducting directly on m keeps the proof division-free inside R. Part (1) follows by induction on m and on m − k from [n + 1]_q = [n]_q + q^n = 1 + q[n]_q.

For part (2), m = 0 gives 0 = 0. Suppose (2) holds at m. At k = 0, Pascal's rule gives [m + 1 choose 1]_q = q[m choose 1]_q + 1 = q[m]_q + 1 = [m + 1]_q. For k = j + 1 ≤ m, both sides vanish if j = m; if j + 1 ≤ m, expanding [m + 1 choose j + 2]_q and applying the induction hypothesis at j + 1 and j yields

> [j + 2]_q [m + 1 choose j + 2]_q = q^(j+2)[j + 2]_q [m choose j + 2]_q + [j + 2]_q [m choose j + 1]_q = (q^(j+2)[m − j − 1]_q + [j + 2]_q) [m choose j + 1]_q.

By part (1), q^(j+2)[m − j − 1]_q + [j + 2]_q = [m + 1]_q = q^(j+1)[m − j]_q + [j + 1]_q, so the right-hand side equals q^(j+1)[m − j]_q [m choose j + 1]_q + [m − j]_q [m choose j]_q = [m − j]_q [m + 1 choose j + 1]_q.

For part (3), k = 0 gives [m + 1]_q = [m + 1]_q. For k = j + 1 ≤ m + 1, m + 1 − k = m − j; expanding [m + 1 choose j + 1]_q = q^(j+1)[m choose j + 1]_q + [m choose j]_q and rewriting [m − j]_q [m choose j]_q = [j + 1]_q [m choose j + 1]_q via part (2) gives [m − j]_q [m + 1 choose j + 1]_q = (q^(j+1)[m − j]_q + [j + 1]_q)[m choose j + 1]_q = [m + 1]_q [m choose j + 1]_q. ∎

### 2.2 Flajolet-Viennot weighted Motzkin paths, catalytic weights, and Jelínek's Lemma 2.8

In the combinatorial theory of continued fractions developed by Flajolet [Fla80] and Viennot, a *Motzkin path* of length d from height 0 to height k is a lattice path in ℕ² taking up-steps (1, +1) of weight 1, level-steps (1, 0) at height j ≥ 0 of weight b_j, and down-steps (1, −1) from height j ≥ 1 to j − 1 of weight λ_j. Partitioning paths of length d + 1 ending at height k by their final step gives the Rogers-Stieltjes recurrence

> R_{d+1,k} = R_{d,k−1} + b_k R_{d,k} + λ_{k+1} R_{d,k+1}    (d, k ≥ 0,  R_{0,k} = δ_{k,0},  R_{d,−1} = 0),    (2.3)

so the column generating series C_k(t) = ∑_{d ≥ k} R_{d,k} t^d of paths ending at height k satisfies (1 − b_k t)C_k(t) − λ_{k+1} t C_{k+1}(t) = δ_{k,0} + t C_{k−1}(t).

To realize this Motzkin column array for F(t; q, a, b, c), define the 0-indexed level weights b_k and 1-indexed down-step weights λ_k from (1.7) by

> b_k(q, a, b, c) := [k]_q(c + b q^k) + q^k(a + b[k + 1]_q)  (k ≥ 0),    λ_k(q, a, b, c) := α_{2k−1} α_{2k} = q^(k−1)[k]_q(a + b[k]_q)(c + b q^k)  (k ≥ 1),    (2.4)

with λ_0 := 0, so b_0 = α_1 = a + b and b_k = α_{2k} + α_{2k+1} for k ≥ 1. Define the catalytic weights

> w_{m,k}(q, a, b) := [m choose k]_q ∏_{i=k+1}^m (a + b[i]_q)  for 0 ≤ k ≤ m,    and    w_{m,k}(q, a, b) := 0  for k > m,    (2.5)

with w_{m,−1} = 0, w_{m,0} = ∏_{i=1}^m (a + b[i]_q), and w_{k,k} = 1. Expanding C_k(t) := ∑_{m ≥ k} w_{m,k}(q, a, b) B_m(t; q, c) in the rational Newton basis reduces (2.3) via the shift (2.2) to the scalar identity below.

**Lemma 2.2** (*Three-term catalytic weight recurrence*). For all m, k ∈ ℕ,

> w_{m+1,k} + c[m]_q w_{m,k} = w_{m,k−1} + b_k(q, a, b, c) w_{m,k} + λ_{k+1}(q, a, b, c) w_{m,k+1}.

*Proof.* If k > m + 1, every term is 0; if k = m + 1, both sides equal 1. Assume 0 ≤ k ≤ m. Applying [k + 1]_q [m choose k + 1]_q = [m − k]_q [m choose k]_q from Lemma 2.1(2) and absorbing (a + b[k + 1]_q) into ∏_{i=k+2}^m (a + b[i]_q) gives

> λ_{k+1}(q, a, b, c) w_{m,k+1} = q^k(c + b q^(k+1))[m − k]_q w_{m,k},    (2.6)

which also holds at k = m since w_{m,m+1} = 0 = [0]_q.

Next, at k = 0, w_{m+1,0} − w_{m,−1} = (a + b[m + 1]_q)w_{m,0}. For 1 ≤ k ≤ m, expand [m + 1 choose k]_q = q^k[m choose k]_q + [m choose k − 1]_q, split a + b[m + 1]_q = (a + b[k]_q) + b q^k[m + 1 − k]_q on the second summand, and apply [m + 1 − k]_q [m choose k − 1]_q = [k]_q [m choose k]_q to obtain

> w_{m+1,k} − w_{m,k−1} = (q^k(a + b[m + 1]_q) + b q^k[k]_q) w_{m,k}    (2.7)

for every 0 ≤ k ≤ m. Subtracting the right-hand side of Lemma 2.2 from the left-hand side via (2.6) and (2.7) leaves w_{m,k} multiplied by

> c([m]_q − [k]_q − q^k[m − k]_q) + b q^k([m + 1]_q − [k + 1]_q − q^(k+1)[m − k]_q) = 0

by two applications of Lemma 2.1(1). ∎

*Proof of Theorem 1.1(1) and (3).* Set C_k(t) = ∑_{m ≥ k} w_{m,k}(q, a, b) B_m(t; q, c), so C_0(t) = F(t; q, a, b, c) and C_k(t) = t^k C~_k(t) with C~_k(0) = w_{k,k} = 1. Since [t^(d+1)]B_0 = 0 and [t^(d+1)]B_{m+1} = [t^d]B_m + c[m + 1]_q [t^d]B_{m+1} by (2.2), reindexing n = m + 1 and applying Lemma 2.2 gives, for every d ≥ 0,

> [t^(d+1)]C_k(t) = ∑_{m=0}^d (w_{m+1,k} + c[m]_q w_{m,k})[t^d]B_m(t; q, c) = [t^d]C_{k−1}(t) + b_k [t^d]C_k(t) + λ_{k+1} [t^d]C_{k+1}(t).

Combined with [t^0]C_k(t) = δ_{k,0}, this yields

> (1 − b_k t)C_k(t) − λ_{k+1} t C_{k+1}(t) = δ_{k,0} + t C_{k−1}(t),    (2.8)

and canceling t^k gives the unit-series recurrence

> (1 − b_k t)C~_k(t) − λ_{k+1} t² C~_{k+1}(t) = 1  (k = 0),    and    C~_{k−1}(t)  (k ≥ 1).    (2.9)

To unfold (2.9) into Stieltjes unit tails (inverting Wall's even contraction [Wal48, Ch. I]), form the contracted Jacobi tails J_0 = C~_0 and J_{k+1} = C~_{k+1} C~_k⁻¹, which satisfy J_k(1 − b_k t − λ_{k+1} t² J_{k+1}) = 1 for all k ≥ 0. Define G_1 = J_0, G_{2k} = 1 + α_{2k} t J_k, and G_{2k+1} = J_k G_{2k}⁻¹ (k ≥ 1). Then G_m(0) = 1, G_1(1 − α_1 t G_2) = J_0(1 − b_0 t − α_1 α_2 t² J_1) = 1, and for k ≥ 1,

> G_{2k}(1 − α_{2k} t G_{2k+1}) = G_{2k} − α_{2k} t J_k = 1,
>
> G_{2k+1}(1 − α_{2k+1} t G_{2k+2}) = J_k G_{2k}⁻¹(1 − α_{2k+1} t − λ_{k+1} t² J_{k+1}) = G_{2k}⁻¹(1 + α_{2k} t J_k) = 1.

Write Π_m = ∏_{j=1}^m α_j. Induction on k ≥ 0 yields the exact remainder formulas

> F Q_{2k}(α; t) − P_{2k}(α; t) = Π_{2k} t^(2k) C~_k(t),    F Q_{2k+1}(α; t) − P_{2k+1}(α; t) = Π_{2k+1} t^(2k+1)(C~_k(t) + α_{2k+2} t C~_{k+1}(t)).    (2.10)

At k = 0, F Q_0 − P_0 = C~_0, and (2.9) at k = 0 gives F Q_1 − P_1 = C~_0 − 1 = α_1 t(C~_0 + α_2 t C~_1). Assuming (2.10) at k, subtracting α_{2k+1} t(F Q_{2k} − P_{2k}) from F Q_{2k+1} − P_{2k+1} cancels C~_k and leaves Π_{2k+2} t^(2k+2) C~_{k+1}; subtracting α_{2k+2} t(F Q_{2k+1} − P_{2k+1}) from F Q_{2k+2} − P_{2k+2} and substituting (1 − α_{2k+2} t)C~_{k+1} − C~_k = α_{2k+3} t(C~_{k+1} + α_{2k+4} t C~_{k+2}) from (2.9) gives Π_{2k+3} t^(2k+3)(C~_{k+1} + α_{2k+4} t C~_{k+2}). Because C~_k(0) = 1 and S_n(α; 1, t) = P_{n+1}(α; t)Q_{n+1}(α; t)⁻¹, multiplying by Q_{n+1}(α; t)⁻¹ yields F − S_n(α; 1, t) = O(t^(n+1)), proving part (1) (part (2) is proved in Section 4.3).

For part (3), Jelínek [Jel12, Lemma 2.8] proved that his four-parameter nonempty interval-order series G(t, v, w, x, y) = t x + O(t²) satisfies (1 + t v)G(t, v, w, x, y) = t x + t v G(t, v + w + v w, w, x + y + x y, y). On the diagonal x = v, y = w with v' = v + w + v w, dividing by t v gives

> (1 + v t) (G(t, v, w, v, w) / (t v)) = 1 + v' t (G(t, v', w, v', w) / (t v')),

so the normalized series G(t, v, w, v, w)/(t v) = 1 + O(t) obeys (1.9). Over an arbitrary commutative ring R, set q = 1 + w, u = 1 + v, and K(t; u) := H(t; u − 1, q − 1) = ∑_{n ≥ 0} u^n φ_n(q) B_n(t; q, −(q − 1)) using Lemma 2.1(1). Applying (2.2) to [t^(d+1)]((1 + (u − 1)t)K(t; u) − (u q − 1)t K(t; u q)) telescopes the coefficient of φ_m(q)[t^d]B_m to

> u^(m+1)(q^(m+1) − 1) − u^m(q^m − 1) + (u − 1)u^m − (u q − 1)(u q)^m = 0

for every m ≥ 0, leaving constant term 1 and proving (1.9). ∎

### 2.3 Proof of the (q, y)-Fubini continued fraction and homogenized scaling

*Proof of Corollary 1.2.* For each k ≥ 0, let A_k(t) = ∑_{n ≥ 0} S_q(n, k)t^n ∈ R⟦t⟧. From S_q(0, k) = δ_{k,0} and S_q(n + 1, k + 1) = [k + 1]_q S_q(n, k + 1) + S_q(n, k), one gets A_0(t) = 1 and (1 − [k + 1]_q t)A_{k+1}(t) = t A_k(t), whence A_k(t) = B_k(t; q, 1) by induction on k. Since w_{k,0}(q, 0, y) = ∏_{i=1}^k (y[i]_q) = [k]_q! y^k, summing [k]_q! y^k A_k(t) over k ≥ 0 gives Φ_{q,y}(t) = F(t; q, 0, y, 1), and Theorem 1.1(1)-(2) at (a, b, c) = (0, y, 1) proves Corollary 1.2. ∎

In addition, for any scalar s ∈ R, scaling (a, b, c) to (s a, s b, s c) multiplies b_k by s and λ_{k+1} by s² in (2.4), so induction on d along (2.3) gives R_{d,k}(q, s a, s b, s c) = s^(d−k) R_{d,k}(q, a, b, c) and the division-free homogenized scaling identity [t^d]F(t; q, s a, s b, s c) = s^d [t^d]F(t; q, a, b, c) for all d ≥ 0.

## 3. Division-free specialization to Bala's continued fractions

### 3.1 Specialization to F_q(X), symmetric weights, and odd contraction

Write B_n(X) := B_n(X; q, −(q − 1)) = X^n ∏_{i=1}^n (1 + (q^i − 1)X)⁻¹. By Lemma 2.1(1), (q − 1)[i]_q = q^i − 1, so setting (a, b, c) = (0, q − 1, −(q − 1)) in (1.6) and (1.7) sends ∏_{i=1}^n (a + b[i]_q) to φ_n(q), sends F(X; q, 0, q − 1, −(q − 1)) to F_q(X), and sends α_m(q, 0, q − 1, −(q − 1)) to c_m(q) in (1.4) for every m ≥ 1. Likewise, setting (v, w) = (0, q − 1) in Jelínek's shift (1.9) gives

> F_q(X) = H(X; 0, q − 1) = 1 + (q − 1)X H(X; q − 1, q − 1) = 1 + d_0(q)X F(X; q, 0, q(q − 1), −(q − 1)),    (3.1)

with α_m(q, 0, q(q − 1), −(q − 1)) = d_m(q) in (1.5) for every m ≥ 1. Over any commutative ring R, Corollary 1.2 and homogenized scaling at s = −(q − 1) also give F_q(X) = Φ_{q,−1}(−(q − 1)X).

At the CF1 specialization (a, b) = (0, q − 1), the catalytic weight w_{m,k}(q, 0, q − 1) coincides identically in every commutative ring R with the symmetric squared-q-binomial weight w_{m,k}^sym(q) := [m choose k]_q² φ_{m−k}(q) (0 ≤ k ≤ m). Indeed, multiplying Lemma 2.1(3) at (k + r, k) by q − 1 gives (q^(r+1) − 1)[k + r + 1 choose k]_q = (q^(k+r+1) − 1)[k + r choose k]_q for all k, r ≥ 0; induction on r = m − k yields ∏_{i=k+1}^m (q^i − 1) = [m choose k]_q φ_{m−k}(q), and multiplying by [m choose k]_q proves

> w_{m,k}^sym(q) = [m choose k]_q² φ_{m−k}(q) = [m choose k]_q ∏_{i=k+1}^m (q^i − 1) = w_{m,k}(q, 0, q − 1)    (0 ≤ k ≤ m),    (3.2)

which reappears as the unsigned weight in the Newton expansion (1.13) of p_n(Y).

**Proposition 3.1** (*Coupled continuant invariant and odd contraction*). Over any commutative ring R and any q ∈ R, the polynomial continuants (P_m^(1), Q_m^(1)) and (P_m^(2), Q_m^(2)) satisfy Q_m^(1)(0) = Q_m^(2)(0) = 1, F_q^(i,n) = P_{n+1}^(i)(Q_{n+1}^(i))⁻¹ for i ∈ {1, 2} and n ≥ 0, and for every k ≥ 0:

> (P_{2k+1}^(2), Q_{2k+1}^(2)) = (P_{2k+1}^(1), Q_{2k+1}^(1)),    (3.3)
>
> (P_{2k+2}^(2), Q_{2k+2}^(2)) = (P_{2k+2}^(1), Q_{2k+2}^(1)) + (q^(k+1) − 1)X (P_{2k+1}^(1), Q_{2k+1}^(1)).    (3.4)

In particular, F_q^(1,2k)(X) = F_q^(2,2k)(X) for every k ≥ 0.

*Proof.* Evaluating S_n(γ; r, X) = P_{n+1}(γ^(r); X)Q_{n+1}(γ^(r); X)⁻¹ by induction on n (where γ^(r)_j = γ_{r+j−1}) gives F_q^(1,n) = P_{n+1}^(1)(Q_{n+1}^(1))⁻¹, and combining F_q^(2,n+1) = 1 + d_0(q)X S_n(d(q); 1, X) with linearity of the continuant recurrence gives F_q^(2,n) = P_{n+1}^(2)(Q_{n+1}^(2))⁻¹ and Q_m^(1)(0) = Q_m^(2)(0) = 1.

For (3.3) and (3.4), induct on k simultaneously for U ∈ {P, Q}. At k = 0, (P_1^(2), Q_1^(2)) = (1, 1) = (P_1^(1), Q_1^(1)), while P_2^(1) + (q − 1)X P_1^(1) = 1 + d_0(q)X = P_2^(2) and Q_2^(1) + (q − 1)X Q_1^(1) = (1 − c_1(q)X) + (q − 1)X = 1 = Q_2^(2). Assuming (3.3) and (3.4) at k, the polynomial identity d_{2k+1}(q) − (q^(k+1) − 1) = (q^(k+1) − 1)² = c_{2k+2}(q) gives, for both U = P and U = Q,

> U_{2k+3}^(2) = U_{2k+2}^(2) − d_{2k+1} X U_{2k+1}^(2) = U_{2k+2}^(1) − (d_{2k+1} − (q^(k+1) − 1))X U_{2k+1}^(1) = U_{2k+3}^(1).

Next, c_{2k+3}(q) − d_{2k+2}(q) = q^(k+2) − 1 and d_{2k+2}(q)(q^(k+1) − 1) = (q^(k+2) − 1)c_{2k+2}(q) yield, for U ∈ {P, Q},

> U_{2k+4}^(2) = U_{2k+3}^(1) − d_{2k+2} X(U_{2k+2}^(1) + (q^(k+1) − 1)X U_{2k+1}^(1)) = (U_{2k+3}^(1) − c_{2k+3} X U_{2k+2}^(1)) + (q^(k+2) − 1)X(U_{2k+2}^(1) − c_{2k+2} X U_{2k+1}^(1)) = U_{2k+4}^(1) + (q^(k+2) − 1)X U_{2k+3}^(1).

Multiplying P_{2k+1}^(1) = P_{2k+1}^(2) by (Q_{2k+1}^(1))⁻¹ = (Q_{2k+1}^(2))⁻¹ gives F_q^(1,2k) = F_q^(2,2k). ∎

*Proof of Theorem 1.3 and Corollary 1.4.* Equation (3.1) proves (1). Applying Theorem 1.1(1) at (0, q − 1, −(q − 1)) gives the CF1 unit tails G_m and exact remainder F_q Q_m^(1) − P_m^(1) = (∏_{j=1}^m c_j(q))X^m + O(X^(m+1)). Applying Theorem 1.1(1) at (0, q(q − 1), −(q − 1)) together with (3.1) gives the CF2 unit tails D_m (m ≥ 1).

For the CF2 remainders, m = 0 gives F_q · 1 − 0 = 1 + O(X). Odd m = 2k + 1 follows from (3.3) because c_1(q) = d_0(q) and c_{2r}(q)c_{2r+1}(q) = d_{2r−1}(q)d_{2r}(q) imply ∏_{j=0}^{2k} d_j(q) = ∏_{j=1}^{2k+1} c_j(q). Even m = 2k + 2 follows from (3.4): adding F_q Q_{2k+2}^(1) − P_{2k+2}^(1) and (q^(k+1) − 1)X(F_q Q_{2k+1}^(1) − P_{2k+1}^(1)) gives leading X^(2k+2) coefficient (∏_{j=1}^{2k+1} c_j(q))(c_{2k+2}(q) + q^(k+1) − 1) = (∏_{j=0}^{2k} d_j(q))d_{2k+1}(q) = ∏_{j=0}^{2k+1} d_j(q). Multiplying F_q Q_{n+1}^(i) − P_{n+1}^(i) = O(X^(n+1)) by (Q_{n+1}^(i))⁻¹ gives [X^d]F_q^(i,n) = [X^d]F_q for all 0 ≤ d ≤ n, proving Theorem 1.3(4) and Corollary 1.4. ∎

### 3.2 Initial values, degenerate boundaries, and Möbius obstructions

**Proposition 3.2** (*Initial OEIS values and rational boundary evaluations*). Write a_q(n) = [X^n]F_q(X) for q ∈ ℤ.
1. At q = 2, 3, 4: (a_2(0), …, a_2(5)) = (1, 1, 2, 10, 122, 3346), (a_3(0), …, a_3(5)) = (1, 2, 12, 264, 19632, 4606752), and (a_4(0), …, a_4(5)) = (1, 3, 36, 2052, 505764, 511718148).
2. In ℤ⟦X⟧, F_1(X) = 1, F_0(X) = 1 − X, and (1 − 2X)F_{−1}(X) = 1 − 4X.

*Proof.* Part (1) follows by expanding the finite sum (1.1) through degree 5 (and through degree 3 from Example 1.7(a)). For part (2), at q = 1 every factor q^i − 1 vanishes, leaving F_1(X) = 1. At q = 0, d_0(0) = −1 and d_1(0) = 0 give D_1 = 1 and F_0(X) = 1 − X. At q = −1, c_1(−1) = −2, c_2(−1) = 4, and c_3(−1) = (−1)¹((−1)² − 1) = 0 give G_3 = 1, G_2 = (1 − 4X)⁻¹, and F_{−1}(X) = (1 + 2X(1 − 4X)⁻¹)⁻¹ = (1 − 4X)(1 − 2X)⁻¹, so (1 − 2X)F_{−1}(X) = 1 − 4X. ∎

**Table 2.** Initial terms a_q(n) = [X^n]F_q(X) and Stieltjes partial numerators c_m(q) (CF1) and d_m(q) (CF2) across degenerate and OEIS specializations.

| q | Series / OEIS | Initial coefficients a_q(0), …, a_q(6) | c_1, …, c_6 (CF1) | d_0, …, d_5 (CF2) |
|---:|:---|:---|:---|:---|
| −1 | (1 − 4X)/(1 − 2X) | 1, −2, −4, −8, −16, −32, −64 | −2, 4, 0, 0, −2, 4 | −2, 2, 0, 0, 0, 2 |
| 0 | 1 − X | 1, −1, 0, 0, 0, 0, 0 | −1, 1, 0, 1, 0, 1 | −1, 0, 1, 0, 1, 0 |
| 1 | 1 | 1, 0, 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0, 0 | 0, 0, 0, 0, 0, 0 |
| 2 | A005321 | 1, 1, 2, 10, 122, 3,346, 196,082 | 1, 1, 6, 9, 28, 49 | 1, 2, 3, 12, 21, 56 |
| 3 | A289314 | 1, 2, 12, 264, 19,632, 4,606,752, 3,311,447,232 | 2, 4, 24, 64, 234, 676 | 2, 6, 16, 72, 208, 702 |
| 4 | A289315 | 1, 3, 36, 2,052, 505,764, 511,718,148, 2,088,275,673,636 | 3, 9, 60, 225, 1008, 3969 | 3, 12, 45, 240, 945, 4032 |

**Remark 3.3** (*Remainder signs and Möbius substitution obstructions*). In Wall's additive Stieltjes fraction 1/(1 + a_1 X/(1 + a_2 X/···)), the degree-m remainder coefficient is (−1)^m ∏_{j=1}^m a_j [Wal48, Ch. I]. For subtractive CF1, setting a_j = −c_j gives (−1)^m ∏_{j=1}^m (−c_j) = +∏_{j=1}^m c_j (for instance, F_4 Q_1^(1) − P_1^(1) = +3X + O(X²)), and CF2 likewise carries +∏_{j=0}^{m−1} d_j. Over rings where a partial numerator vanishes (such as q ∈ {−1, 0, 1} in Table 2), the X-adic order of the remainder strictly exceeds m.

Substituting X = z/(1 + z) sends (1.1) to F~_q(z) := F_q(z/(1 + z)) = ∑_{n ≥ 0} z^n ∏_{i=1}^n (q^i − 1)/(1 + q^i z), where 1 − F~_q(z)⁻¹ = (q − 1)z + q(q − 1)(q − 2)z² + O(z³) loses its z² term at q = 2, preventing any regular Stieltjes continued fraction for F~_2(z) = 1 + z + z² + 7z³ + ···. Passing to the Rogers-Fine series R_q(w) := ∑_{n ≥ 0} ((q; q)_n/(q w; q)_n)w^n = F~_q(−w) over ℚ(q) gives Stieltjes partial numerators s_1(q) = −(q − 1), s_2(q) = −q(q − 2), and s_3(q) = −(q − 1)³(q + 1)/(q − 2) ∉ ℚ[q]. Since (q − 1)³(q + 1) ≡ 1³ · 3 = 3 (mod q − 2), among integers q ≥ 3 one has s_3(q) ∈ ℤ only for q ∈ {3, 5}, where s_5(3) = −14976/55 ∉ ℤ and s_5(5) = −198400/63 ∉ ℤ.

## 4. q-Meixner orthogonal polynomials, octabasic Laguerre context, and Hankel determinants

### 4.1 Newton duality, explicit Newton expansion, Favard orthogonality, and q-Meixner polynomials

For any formal series S(t) ∈ R⟦t⟧, define the R-linear functional L_S : R[Y] → R by L_S(f) = ∑_{d ≥ 0} ([Y^d]f)([t^d]S). In the four-parameter setting (q, a, b, c) ∈ R⁴, define the monic Newton basis N_k(Y; q, c) := ∏_{i=0}^{k−1} (Y − c[i]_q) ∈ R[Y] and the monic orthogonal polynomials p_n(Y; q, a, b, c) ∈ R[Y] by p_0 = 1, p_1 = Y − b_0(q, a, b, c), and p_{n+1} = (Y − b_n(q, a, b, c))p_n − λ_n(q, a, b, c)p_{n−1} (n ≥ 1), with b_n, λ_n as in (2.4).

**Proposition 4.1** (*Four-parameter Newton duality and explicit Newton expansion*). Over any commutative ring R and any q, a, b, c ∈ R:
1. Writing L_{r;q,c} = L_{B_r(t;q,c)} and L_{q,a,b,c} = L_{F(t;q,a,b,c)}, one has L_{r;q,c}(N_k(Y; q, c)) = δ_{r,k} and L_{q,a,b,c}(N_k(Y; q, c)) = w_{k,0}(q, a, b) = ∏_{i=1}^k (a + b[i]_q) for all r, k ≥ 0.
2. For every n ≥ 0,
   > p_n(Y; q, a, b, c) = ∑_{k=0}^n (−1)^(n−k) q^(C(n−k, 2)) w_{n,k}(q, a, b) N_k(Y; q, c) ∈ R[Y].    (4.1)

*Proof.* For part (1), reading [t^(d+1)] in (1 − c[r + 1]_q t)B_{r+1}(t; q, c) = t B_r(t; q, c) gives L_{r+1;q,c}((Y − c[r + 1]_q)f(Y)) = L_{r;q,c}(f(Y)) for every f ∈ R[Y]. Iterating down to L_{0;q,c}(g) = g(0) yields L_{r;q,c}(g(Y)∏_{i=1}^r (Y − c[i]_q)) = g(0). Because N_k(Y; q, c) carries the i = 0 factor Y when k ≥ 1, this gives L_{r;q,c}(N_k) = 0 for r < k, while [t^d]B_r = 0 (d < r) and [t^r]B_r = 1 give L_{r;q,c}(N_k) = 0 for r > k and L_{k;q,c}(N_k) = 1. Summing F(t; q, a, b, c) = ∑_{r ≥ 0} w_{r,0}(q, a, b) B_r(t; q, c) gives L_{q,a,b,c}(N_k) = w_{k,0}(q, a, b).

For part (2), set u_{n,k} = (−1)^(n−k) q^(C(n−k, 2)) w_{n,k}(q, a, b) for 0 ≤ k ≤ n, and u_{n,k} = 0 otherwise. At n = 0 and n = 1, u_{0,0}N_0 = 1 = p_0 and u_{1,1}N_1 + u_{1,0}N_0 = Y − (a + b) = p_1. For n ≥ 1, consider the scalar three-term recurrence

> u_{n+1,k} = u_{n,k−1} + (c[k]_q − b_n(q, a, b, c))u_{n,k} − λ_n(q, a, b, c) u_{n−1,k}    (k ≥ 0).    (4.2)

Both sides vanish when k > n + 1 and equal 1 when k = n + 1. Assume 0 ≤ k ≤ n and set r = n − k. When r = 0, u_{n−1,n} = 0 and [r]_q = 0; when r ≥ 1, applying [n]_q[n − 1 choose k]_q = [n − k]_q[n choose k]_q from Lemma 2.1(3) with n − 1 + C(r − 1, 2) = k + C(r, 2) gives −λ_n(q, a, b, c)u_{n−1,k} = q^k[n − k]_q(c + b q^n)u_{n,k}. Using [k]_q + q^k[n − k]_q = [n]_q cancels c:

> (c[k]_q − b_n(q, a, b, c))u_{n,k} − λ_n(q, a, b, c) u_{n−1,k} = −q^n(a + b[n + 1]_q + b[k]_q)u_{n,k}.

Meanwhile, multiplying (2.7) at m = n by (−1)^(r+1) q^(C(r+1, 2)) and using C(r + 1, 2) + k = C(r, 2) + n gives u_{n+1,k} − u_{n,k−1} = −q^n(a + b[n + 1]_q + b[k]_q)u_{n,k}, proving (4.2). Inducting on n via Y N_k(Y; q, c) = N_{k+1}(Y; q, c) + c[k]_q N_k(Y; q, c) proves (4.1). ∎

For F_q(X), write L = L_{F_q} and let R_{m,k}(q) = [X^m]C_k(X) be the Fishburn Rogers-Stieltjes array, satisfying R_{0,k}(q) = δ_{k,0} and

> R_{m+1,k}(q) = R_{m,k−1}(q) + b_k(q)R_{m,k}(q) + λ_{k+1}(q)R_{m,k+1}(q)    (m, k ≥ 0,  R_{m,−1} = 0),    (4.3)

with column functionals L^(k)(f) = ∑_{d ≥ 0} ([Y^d]f) R_{d,k}(q) (L^(0) = L).

*Proof of Theorem 1.5(1) and (2).* Specializing Proposition 4.1 at (a, b, c) = (0, q − 1, −(q − 1)) sends N_k(Y; q, −(q − 1)) to N_k(Y), gives L(N_k(Y)) = w_{k,0}(q, 0, q − 1) = φ_k(q), and via (3.2) proves the Newton expansion (1.13).

Next, linearity and (4.3) give L^(k)(Y f) = L^(k−1)(f) + b_k(q)L^(k)(f) + λ_{k+1}(q)L^(k+1)(f). Two-step induction on n along p_{n+1}(Y) = (Y − b_n(q))p_n(Y) − λ_n(q)p_{n−1}(Y) proves Kronecker column duality L^(k)(p_n) = δ_{n,k} for all n, k ≥ 0; at k = 0, L(p_0) = 1 and L(p_{n+1}) = 0. Rewriting Y p_n = p_{n+1} + b_n p_n + λ_n p_{n−1} (with λ_0 = 0) and inducting on m yields

> L(p_m p_n) = δ_{m,n} ∏_{r=1}^n λ_r(q)  (m, n ≥ 0),    L(Y^r p_n) = 0  (0 ≤ r < n).

Eliminating Q_{2n+1}^(1) and Q_{2n+3}^(1) from Q_{m+2}^(1) = Q_{m+1}^(1) − c_{m+1}(q)X Q_m^(1) produces

> Q_{2n+4}^(1)(X) = (1 − b_{n+1}(q)X)Q_{2n+2}^(1)(X) − λ_{n+1}(q)X² Q_{2n}^(1)(X)    (n ≥ 0),

matching the reversed-coefficient recurrence of p_n(Y) from Q_0^(1) = 1, Q_2^(1) = 1 − b_0(q)X and proving [X^j]Q_{2n}^(1)(X) = [Y^(n−j)]p_n(Y) for 0 ≤ j ≤ n.

For part (2), work over ℚ(q, y) with Q = q⁻¹ and ξ = 1 + (q − 1)T. By (1.12), the leading coefficient of ξ^n in M_n(ξ; 1, y; Q) = ₂φ₁(Q^(−n), ξ; Q; Q, −Q^(n+1)/y) is (−1)^n Q^(n²)/(y^n(Q; Q)_n). In [KS98, (3.13.3)-(3.13.4)] at (b_0, c_0) = (1, y), M_n(ξ) satisfies (1 − ξ)M_n(ξ) = A_n M_{n+1}(ξ) − (A_n + C_n)M_n(ξ) + C_n M_{n−1}(ξ), so the monic polynomials M^_n(ξ) := (−1)^n y^n Q^(−n²)(Q; Q)_n M_n(ξ; 1, y; Q) obey

> M^_{n+1}(ξ) = (ξ − 1 − (A_n + C_n))M^_n(ξ) − A_{n−1}C_n M^_{n−1}(ξ)    (n ≥ 0,  M^_{−1} := 0),    (4.4)

with A_n = y Q^(−2n−1)(1 − Q^(n+1)) = (q − 1)y q^n[n + 1]_q and C_n = Q^(−2n)(1 − Q^n)(Q^n + y) = (q − 1)[n]_q(1 + y q^n) (C_0 = 0). Setting ξ = 1 + (q − 1)T and dividing (4.4) by (q − 1)^(n+1) shows that P_n(T) := (q − 1)^(−n) M^_n(1 + (q − 1)T) satisfies

> P_{n+1}(T) = (T − b_n^Fub(q, y))P_n(T) − λ_n^Fub(q, y)P_{n−1}(T),

with b_n^Fub(q, y) = y q^n[n + 1]_q + [n]_q(1 + y q^n) and λ_n^Fub(q, y) = y q^(n−1)[n]_q²(1 + y q^n) matching Corollary 1.2. Since P_0(T) = 1 = p_0^Fub(T) and P_1(T) = T − y = p_1^Fub(T) (Example 1.7(c)), P_n(T) = p_n^Fub(T) for all n ≥ 0, proving (1.14). (Directly on moments, (1 + (q − 1)T; Q)_k = (−1)^k(q − 1)^k Q^(C(k, 2)) N_k(T; q, 1) gives L^Fub((1 + (q − 1)T; Q)_k) = (−y)^k Q^(−k)(Q; Q)_k and L^Fub(M_n(1 + (q − 1)T; 1, y; Q)) = (1; Q)_n = δ_{n,0}.) Setting y = −1 and Y = −(q − 1)T completes part (2). ∎

### 4.2 Four-family specialization table, octabasic Laguerre polynomials, and Zeng's q-Stirling fractions

Theorem 1.1 specializes directly, with no limiting transition required, to the classical q-series and orthogonal-polynomial families summarized in Table 3 (while (a, b, c) = (0, q(q − 1), −(q − 1)) gives the CF2 tail D_1(X), and general a ≠ 0 shifts the q-Meixner parameter b_0 away from 1).

**Table 3.** Direct specializations of F(t; q, a, b, c) in Theorem 1.1 across the q-Askey scheme (k ≥ 1).

| (a, b, c) | Series F(t; q, a, b, c) | α_{2k−1}, α_{2k} | λ_k | Orthogonal family |
|:---|:---|:---|:---|:---|
| (y, 0, 1) | ∑_{n ≥ 0} (∑_{k=0}^n S_q(n, k)y^k)t^n | y q^(k−1), [k]_q | y q^(k−1)[k]_q | Zeng q-Charlier [Zen95] |
| (0, 1, 0) | ∑_{n ≥ 0} [n]_q! t^n | q^(k−1)[k]_q, q^k[k]_q | q^(2k−1)[k]_q² | Simion-Stanton q-Laguerre [SS94] |
| (0, y, 1) (q = 1) | Φ_{1,y}(t) (q = 1 Fubini) | y k, k(1 + y) | y(1 + y)k² | Laguerre / Meixner [SS96] |
| (0, y, 1) | Φ_{q,y}(t) (∑_{k=0}^n S_q(n, k)[k]_q! y^k) | y q^(k−1)[k]_q, [k]_q(1 + y q^k) | y q^(k−1)[k]_q²(1 + y q^k) | Fubini q-Meixner (c_0 = y) [KS98] |
| (0, q − 1, −(q − 1)) | F_q(X) (at t = X; Bala CF1) | q^(k−1)(q^k − 1), (q^k − 1)² | q^(k−1)(q^k − 1)³ | Fishburn q-Meixner (c_0 = −1) |

Simion and Stanton [SS94, SS96] defined the monic octabasic Laguerre polynomials via P_{n+1}(x) = (x − β_n)P_n(x) − γ_n P_{n−1}(x) with scalar parameters a~, b~ and eight bases p_1, q_1, p_2, q_2, p_3, q_3, p_4, q_4 (renamed here to avoid colliding with q, a, b, c, t):

> β_n = a~[n + 1]_{p_1,q_1} + b~[n]_{p_2,q_2},    γ_n = a~ b~[n]_{p_3,q_3}[n]_{p_4,q_4},    [n]_{u,w} := (u^n − w^n)/(u − w).

Their moments enumerate permutations by eight statistics via Flajolet-Viennot Motzkin paths [Fla80]. Comparing (β_n, γ_n) against Table 3 separates three regimes:

1. At q = 1, [n]_1 = n gives b_n^Fub(1, y) = y(n + 1) + (1 + y)n and λ_n^Fub(1, y) = y(1 + y)n² (recovering OEIS A000670 at y = 1), matching Simion and Stanton's classical Laguerre/Meixner specialization with all eight bases equal to 1 and (a~, b~) = (y, 1 + y).
2. At (a, b, c) = (0, 1, 0) (also reachable via homogenized scaling of Φ_{q,y}(t/y) as y → ∞), Theorem 1.1 yields the q-factorial series ∑_{n ≥ 0} [n]_q! t^n with b_n = q^n[n + 1]_q + q^n[n]_q and λ_n = q^(2n−1)[n]_q², with Hankel determinant q^(m(m−1)(2m−1)/6) ∏_{r=1}^{m−1} [r]_q^(2(m−r)). Using [n]_{q²,q} = (q^(2n) − q^n)/(q² − q) = q^(n−1)[n]_q, this matches Simion and Stanton's q-Laguerre specialization [SS94, Sec. 3] identically at (a~, b~) = (1, q) and (p_i, q_i) = (q², q) for i = 1, 2, 3, 4.
3. For general (q, y) with q ≠ 1, the factor 1 + y q^n is affine in q^n (nonvanishing at n = 0 whenever y ≠ −1), making λ_n^Fub(q, y) degree 3 in q^n (above the degree-2 ceiling of γ_n) and genuinely cubic in [n]_q at the q-Fishburn specialization y = −1, where 1 − q^n = −(q − 1)[n]_q. That third q^n-factor lifts the orthogonal family one level above octabasic Laguerre polynomials to q-Meixner polynomials in the q-Askey scheme [KS98, Sec. 3.13].

At (a, b, c) = (y, 0, 1), summing y^k B_k(t; q, 1) over k ≥ 0 yields the ordinary generating function of the q-Bell polynomials ∑_{k=0}^n S_q(n, k)y^k (whereas for fixed k, ∑_{n ≥ k} S_q(n, k)t^n = B_k(t; q, 1) is rational), recovering Zeng's q-Charlier Stieltjes continued fraction [Zen95] with Hankel determinant q^(C(m, 3)) y^(C(m, 2)) ∏_{r=1}^{m−1} [r]_q^(m−r). Kim and Zeng [KZ00] extended this framework to Wall's continued fraction, Kasraoui, Stanton, and Zeng [KSZ11] established crossing and nesting models on unordered set partitions for Al-Salam-Chihara q-Laguerre polynomials, and Sokal and Zeng [SZ22] constructed multivariate master S-fractions and J-fractions for permutations, set partitions, and perfect matchings. Multiplying S_q(n, k) by [k]_q! y^k passes from unordered set partitions to ordered set partitions in Φ_{q,y}(t) and raises λ_k from y q^(k−1)[k]_q to y q^(k−1)[k]_q²(1 + y q^k).

For real y > 0 and integer q ≥ 2, the parameters Q = q⁻¹ ∈ (0, 1), b_0 = 1 < Q⁻¹, and c_0 = y > 0 lie inside the positive discrete q-Meixner measure regime supported on Q^(−ℕ) [AND15, Sec. 4]. At the q-Fishburn slice y = −1 (c_0 = −1 < 0), 1 + y q^k = −(q^k − 1) steps outside that discrete lattice weight and raises the exponent of q^k − 1 in λ_k(q) = q^(k−1)(q^k − 1)³ from 2 to 3; applying the sign-reversing scaling t = −(q − 1)X restores positivity of every partial numerator c_m(q) and d_m(q) for integers q ≥ 2.

### 4.3 Rogers-Stieltjes arrays and closed Hankel determinants

*Proof of Theorem 1.1(2), Theorem 1.5(3), and Corollary 1.6.* In the general four-parameter setting of Section 2, set R_{d,k} = [t^d]C_k(t) and Λ_k = ∏_{r=1}^k λ_r(q, a, b, c) (k ≥ 0, Λ_0 = 1). Because C_k(t) = t^k C~_k(t) with C~_k(0) = 1, the array satisfies R_{d,k} = 0 for d < k, R_{k,k} = 1, R_{d,0} = [t^d]F(t; q, a, b, c), and R_{d+1,k} = R_{d,k−1} + b_k R_{d,k} + λ_{k+1} R_{d,k+1} from (2.8). Using Λ_k λ_{k+1} = Λ_{k+1} and reindexing the two off-diagonal sums gives

> ∑_{k ≥ 0} R_{i+1,k} Λ_k R_{j,k} = ∑_{k ≥ 0} (R_{i,k−1} + b_k R_{i,k} + λ_{k+1} R_{i,k+1}) Λ_k R_{j,k} = ∑_{k ≥ 0} R_{i,k} Λ_k R_{j+1,k}.

Inducting on i from R_{0,k} = δ_{k,0} yields Stieltjes and Rogers's Hankel-entry decomposition [Sti94, Rog07]:

> [t^(i+j)]F(t; q, a, b, c) = R_{i+j,0} = ∑_{k=0}^{min(i, j)} R_{i,k} Λ_k R_{j,k},    H_m(q, a, b, c) = L_m Δ_m L_mᵀ,    (4.5)

where L_m = (R_{i,k})_{0 ≤ i, k < m} is unit lower-triangular and Δ_m = diag(Λ_0, …, Λ_{m−1}) (illustrated at m = 3, q = 2 in Example 1.7(d)). Taking determinants gives det H_m(q, a, b, c) = ∏_{k=0}^{m−1} Λ_k = ∏_{r=1}^{m−1} λ_r(q, a, b, c)^(m−r). Since λ_r(q, a, b, c) = q^(r−1)[r]_q(a + b[r]_q)(c + b q^r) and ∑_{r=1}^{m−1} (r − 1)(m − r) = C(m, 3), equation (1.8) follows. Specializing (a, b, c) = (0, q − 1, −(q − 1)) sends [r]_q(a + b[r]_q)(c + b q^r) to (q^r − 1)³ and proves (1.15).

For Corollary 1.6, equation (3.1) gives [X^(i+j+1)]F_q(X) = (q − 1)[X^(i+j)]F(X; q, 0, q(q − 1), −(q − 1)), so H_m^(1)(q) = (q − 1)H_m(q, 0, q(q − 1), −(q − 1)). Factoring (q − 1) out of all m rows gives det H_m^(1)(q) = (q − 1)^m det H_m(q, 0, q(q − 1), −(q − 1)). Evaluating (1.7) at (0, q(q − 1), −(q − 1)) gives λ_r(q, 0, q(q − 1), −(q − 1)) = d_{2r−1}(q)d_{2r}(q) = q^r(q^r − 1)²(q^(r+1) − 1), and substituting ∑_{r=1}^{m−1} r(m − r) = C(m + 1, 3) yields both expressions in (1.16) [Wal48, Bal15, Sok23]. When q ≥ 2 is an integer, every factor q − 1, q^r, q^r − 1, and q^(r+1) − 1 (r ≥ 1) is positive, so det H_m(q) > 0 and det H_m^(1)(q) > 0 for all m ≥ 0, making (a_q(n))_{n ≥ 0} a Stieltjes moment sequence on [0, ∞) [Sti94, Wal48]. ∎

**Table 4.** Contracted Jacobi parameters and Hankel determinants det H_m(q) (0 ≤ m ≤ 5) across q ∈ {−1, 0, 1, 2, 3, 4}.

| q | b_0, b_1, b_2, b_3 | λ_1, λ_2, λ_3 | det H_0(q), det H_1(q), …, det H_5(q) |
|---:|:---|:---|:---|
| −1 | −2, 4, −2, 4 | −8, 0, −8 | 1, 1, −8, 0, 0, 0 |
| 0 | −1, 1, 1, 1 | −1, 0, 0 | 1, 1, −1, 0, 0, 0 |
| 1 | 0, 0, 0, 0 | 0, 0, 0 | 1, 1, 0, 0, 0, 0 |
| 2 | 1, 7, 37, 169 | 1, 54, 1372 | 1, 1, 1, 54, 4,000,752, 8,003,008,282,752,000 |
| 3 | 2, 28, 298, 2836 | 8, 1536, 158,184 | 1, 1, 8, 98,304, 191,079,873,773,568, 5.1344 × 10³⁰ |
| 4 | 3, 69, 1233, 20,289 | 27, 13,500, 4,000,752 | 1, 1, 27, 9,841,500, 1.4352 × 10¹⁹, 2.2210 × 10⁴⁰ |

The exact integers abbreviated in scientific notation in the bottom two rows of Table 4 are

> det H_5(3) = 5,134,432,241,436,001,873,894,047,744,000,
>
> det H_4(4) = 14,351,604,594,516,000,000,
>
> det H_5(4) = 22,209,569,447,475,793,771,165,946,112,000,000,000.

At q ∈ {1, 0, −1}, det H_m(q) vanishes for m ≥ 2, 3, 3, matching the rational ranks 1, 2, 2 of F_1(X) = 1, F_0(X) = 1 − X, and F_{−1}(X) = (1 − 4X)/(1 − 2X) in Proposition 3.2(2). At q = 2, b_k(2) = 3 · 2^k(2^k − 1) + 1 matches the closed formula on OEIS A169726.

## 5. Conclusion and open problems

Expanding F(t; q, a, b, c) in the rational Newton basis B_n(t; q, c) and organizing its catalytic columns C_k(t) as Flajolet-Viennot generating series of weighted Motzkin paths proves the four-parameter Stieltjes continued fraction, its direct specializations to q-Bell, q-factorial, and (q, y)-Fubini series, Bala's 2017 CF1 and CF2 conjectures on OEIS A005321, A289314, and A289315, division-free q-Meixner orthogonality with explicit Newton expansions, and closed unshifted and shifted Hankel determinants over any commutative ring R. Three concrete open problems remain:

1. Construct an explicit height-weighted Motzkin-path bijection [Fla80] directly on (q − 1)-colored primitive Fishburn matrices of dimension m [HJS23, He26] explaining the contracted Jacobi weights b_k(q) and λ_k(q) in (1.11) and the Rogers-Stieltjes entries R_{m,k}(q) in Example 1.7(d), and formalize Jelínek's combinatorial matrix enumeration theorem [Jel12, Theorem 2.1] in Lean 4.
2. Classify all off-diagonal parameter slices of Jelínek's four-variable interval-order series G(t, v, w, x, y) and of the self-dual interval-order generating series in [Jel12, Sec. 3, Theorem 3.1] that admit Stieltjes, Jacobi, or Thron continued fractions with polynomial partial numerators.
3. Determine whether the Stieltjes moment problem for (a_q(n))_{n ≥ 0} at integers q ≥ 2 is determinate or indeterminate, and construct an explicit positive representing measure on [0, ∞) for the c_0 = −1 q-Meixner moment functional L(Y^m) = a_q(m) [KS98, AND15].

## Acknowledgements

I thank Michael J. Schlosser for reading an earlier draft of this paper, pointing out the connections to Simion and Stanton's octabasic Laguerre polynomials, Jiang Zeng's q-Stirling continued fractions, q-Meixner polynomials, and the rational Newton-basis and Jelínek Lemma 2.8 route, and giving candid editorial feedback on exposition and worked examples that guided this revision. I also thank the Mathlib community for maintaining the Lean 4 mathematical library.

## Code and data availability

The Lean 4 formalization, standalone Python verification script, and manuscript sources are available in the companion open-source repository under the Apache 2.0 license; see Appendix A for the module layout and reproduction commands.

## Appendix A: Lean 4 formalization, verification mapping, and provenance

### A.1 Toolchain, comparator boundary, and module architecture

The formalization is verified in Lean 4 (`v4.36.0`) against Mathlib (`v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). To keep memory bounded during compilation and kernel replay without an umbrella `import Mathlib`, `Challenge.lean` and `OeisA289315/Defs.lean` import nine targeted public `Mathlib.*` modules covering big operators, univariate polynomials, matrices and determinants, formal power series (`Basic`, `Inverse`, `Order`, `PiTopology`), and integer topology (supplemented by private `Mathlib.LinearAlgebra.Matrix.Block` and `Mathlib.Tactic.Ring` imports in `OeisA289315/FourParam.lean` and `OeisA289315/QMeixner.lean`).

The root module `OeisA289315.lean` re-exports six submodules under `OeisA289315/`: `Defs.lean`, `Catalytic.lean`, `Convergents.lean`, `Hankel.lean`, `FourParam.lean`, and `QMeixner.lean`. `Solution.lean` proves all nine declarations in `Challenge.lean` audited by `leanprover/comparator` via `comparator.json`, with zero `sorry`, zero `native_decide`, and transitive axioms restricted to `propext`, `Classical.choice`, and `Quot.sound` across `Solution.lean`, `OeisA289315/*.lean`, and `Audit.lean`.

**Table 5.** Verification mapping across manuscript statements, Lean 4 declarations in namespace `OeisA289315`, and standalone verifier checks.

| Manuscript item | Lean 4 declaration(s) or check | Module / file | Tier |
|:---|:---|:---|:---|
| Eq. (1.1) formal sum | `fishburnGF_hasSum` | `Solution`, `Catalytic` | (a) Comparator |
| Prop. 3.1 (bridge) | `bala_continuant_eval_bridge` | `Solution`, `Convergents` | (a) Comparator |
| Prop. 3.1 (CF1 = CF2) | `bala_cf1_cf2_contraction_eq` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.3(2)-(3) (CF1) | `bala_cf1_parametric` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.3(2)-(3) (CF2) | `bala_cf2_parametric` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.3(4) (`Tendsto`) | `bala_cf1_cf2_tendsto` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.5(3) | `fishburn_hankel_det` | `Solution`, `Hankel` | (a) Comparator |
| Cor. 1.4 (q ≥ 2, 2, 3, 4) | `bala_oeis_a005321_a289314_a289315` | `Solution`, `Convergents` | (a) Comparator |
| Prop. 3.2 | `fishburn_initial_values_and_boundary_locks` | `Solution`, `Convergents` | (a) Comparator |
| Thm. 1.1(1)-(3), Lem. 2.1, 2.2 | `qBinom_qInt_absorption`, `qBinom_qInt_row_absorption`, `fourParamWeight_step`, `fourParam_parametric`, `fourParam_tendsto`, `fourParamHankel_eq_LDL`, `fourParam_hankel_det`, `jelinek_lemma_2_8_feq` | `FourParam` | (b) Lean module |
| Cor. 1.2, Thm. 1.3(1), Cor. 1.6, Eq. (3.2) | `fubiniGF_eq_fourParamGF`, `fubini_sfrac_parametric`, `fubini_sfrac_tendsto`, `fubini_hankel_det`, `fishburnGF_eq_fourParamGF`, `fishburnGF_eq_one_add_cf2_fourParamGF`, `fishburn_shifted_hankel_det`, `catWeight_eq_fourParamWeight` | `FourParam` | (b) Lean module |
| Table 3 & scaling | `qBellGF_eq_fourParamGF`, `zeng_qCharlier_sfrac`, `simion_stanton_q1_laguerre_meixner`, `qFactorialGF_eq_fourParamGF`, `simion_stanton_qLaguerre_sfrac`, `fourParamTable_scale`, `coeff_fourParamGF_scale` | `FourParam` | (b) Lean module |
| Prop. 4.1, Thm. 1.5(1) | `fourParamNewtonCoeff_step`, `fourParamOrthPoly_eq_newton_sum`, `qMeixnerPoly_eq_newton_sum`, `fourParamBasisMoment_newtonBasis`, `fourParamMoment_newtonBasis`, `fourParamOrthPoly_orthogonality`, `fourParamConvQ_two_mul_coeff`, `fubiniMoment_newtonBasis`, `fubiniOrthPoly_orthogonality`, `fubiniConvQ_two_mul_coeff`, `genConv_two_mul_coeff_orthPoly`, `fishburnMoment_newtonBasis`, `qMeixnerPoly_orthogonality`, `cf1ConvQ_two_mul_coeff` | `QMeixner` | (b) Lean module |
| Helpers & `Audit` locks | `qBinom_absorption`, `catWeight_step`, `sTail_unfold`, `coeff_truncEval_eq_of_le`, `fishburnHankel_eq_LDL`, `fourParamRising_fishburn_eq_qBinom_mul_qFalling`, `orthPoly_favard_orth`, `orthPoly_annihilate_pow_lt`, `rsTable_orthPoly_duality`, `genConv_even_rec`, `fourParamOrthPoly_fishburn_eq_qMeixnerPoly`, `audit_qMeixnerPoly_q2_deg2_newton`, `audit_a289315_shifted_hankel_dets`, `audit_fubini_zeng_qLaguerre_hankel_q2_m3` | `Catalytic`, `Convergents`, `Hankel`, `FourParam`, `QMeixner`, `Audit` | (b) Lean helpers |
| Sec. 1.1 o.g.f., Thm. 1.5(2), Rem. 3.3 | Jelínek [Jel12, Thm. 2.1] (external); ℚ(q, y) `2phi1` q-Meixner, [n]_{q²,q} 8-base check, G/(t v) diagonal, Möbius F~_2/R_q, Tables 2 and 4 | Prose + `verify/verify_oeis_a289315.py` | (c) Prose + script |

### A.2 Formal coverage and proof-route notes

Table 5 separates three verification tiers. Tier (a) comprises the nine `comparator.json` theorems in `Challenge.lean` and `Solution.lean`, where formal convergence uses the coefficientwise product topology `PowerSeries.WithPiTopology` and `a005321`, `a289314`, `a289315` abbreviate `fishburnSeq` at q = 2, 3, 4.

Tier (b) covers the `sorry`-free Lean 4 modules `FourParam.lean` and `QMeixner.lean` (including the four-parameter and Fishburn Newton expansions, Zeng `q`-Charlier and Simion-Stanton `q = 1` and `(0, 1, 0)` `q`-Laguerre specializations, homogenized scaling, closed Fubini and shifted Fishburn Hankel determinants, and `Audit.lean` witnesses checked via `#print axioms`). In Lean 4, internal array indices for `jLambda` and `fourParamJLambda` start at 0 (`jLambda q k` equals λ_{k+1}(q)), matching the 1-indexed convention λ_k (k ≥ 1) used across Sections 1-4; `fishburn_initial_values_and_boundary_locks` evaluates the integer prefixes of Proposition 3.2(1) via the computable recurrence `catTable` and `decide`. Tier (c) covers Jelínek's combinatorial matrix enumeration theorem [Jel12] (external to Lean), the ℚ(q, y) basic hypergeometric ₂φ₁ identification in Theorem 1.5(2), and the rational-function-field Möbius calculations in Remark 3.3.

### A.3 Independent Python verification and reproduction commands

The `1,882`-line pure-stdlib script `verify/verify_oeis_a289315.py` (requiring `--deg >= 15`, default N = 30, with optimization-safe runtime checks and zero `assert` statements) independently checks symbolic identities over ℤ[q, a, b, c], ℤ[q, y], ℤ[v, w], and ℤ[q], hard-coded fixtures for Tables 2 and 4, and truncated power series and unshifted/shifted Hankel determinants across q ∈ {−2, …, 6} through degree 30. It also checks brute-force colored Fishburn matrix counts for (q = 2, n ≤ 4) and (q = 3, 4, n ≤ 3), Jelínek's G(t, v, w, v, w)/(t v) diagonal normalization, Zeng's q-Charlier and Simion-Stanton's q = 1 and octabasic [n]_{q²,q} = q^(n−1)[n]_q specializations, homogenized scaling, explicit Newton expansions, ℚ(q, y) q-Meixner evaluations, the inverse binomial transform B_2^inv(X) against OEIS A005327 (n ≤ 6), and falsification negative controls. From the repository root, run:

```bash
lake exe cache get
lake build Challenge OeisA289315 Solution Audit
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
lake env leanchecker --fresh Solution
python verify/verify_oeis_a289315.py --selfcheck
```

### A.4 Pinned provenance and disclosure of automated assistance

As retrieved on `2026-12-13` from the OEIS and pinned against `oeis/oeisdata` (HEAD `a127d46de33c653c365bc87c6eea87620fd4dba7`), Bala's July 2017 conjectures appeared under "Two conjectural continued fractions for the o.g.f." on OEIS A289315 (rev. 28, blob `a9edca13d2214ec6d749e221568965efd6c45af6`), A289314 (rev. 30, blob `1f79589aa82df311b0e2db6799c61191c14bf09b`), and A005321 (rev. 95, blob `6a356df88434346f7e85bcdac9da3b984d48ac6d`). Supporting pinned blobs include A139382 (`941936e04eb58de8dd56c0d1309d0702b1b7b835`), A169726 (`e789adf45ec28287b70b394deef2d09231e0e375`), A005327 (`0ba44a8fde70406b4953f841f088e19b76fb3c84`), A022493 (`9a0adcc938bbc83415f9bfc5bce1a84f2dbf6c31`), A369415 (`37db4780940ecedc6d711f3b11a99331a0d299cf`), and A369336 (`426e025813ad1802119b4871cdd348b4b0cc8ab6`). Neighboring formalization `oeis-a022493.lean` [OMA26] (commit `4d0f6c3af2ad0b8104d4a34426cb8b849b543efd`) treats Gladkovskii's Euler fraction for weight-counted A022493 (distinct from F_q(X)). No priority claim is made, and dated repository or API checks do not cover private, unindexed, or concurrent work.

I directed this research, approved the target problem, repository publication, and submission parameters, and take sole responsibility as human author and maintainer for all mathematical, formal, and bibliographic claims. Under my direction, `gemini-4-carbon` (Google DeepMind, via T3 Code's emulated Antigravity integration) carried out literature screening, algebraic proof construction, Lean 4 formalization, Python verification, and manuscript drafting; `gemini-4-neon` and `gemini-4-hydrogen` executed read-only prior-art, literature, and editorial audits; and `gpt-6.2-sol` (OpenAI Codex CLI) executed read-only pre-submission editorial review. No AI system is listed as an author.

## References

- [AND15] R. Álvarez-Nodarse and A. J. Durán, *Using D-operators to construct orthogonal polynomials satisfying higher order q-difference equations*, *J. Math. Anal. Appl.* 424(1) (2015), 304-320 (`arXiv:1309.3296v1`, `doi:10.1016/j.jmaa.2014.11.011`).
- [AJ14] G. E. Andrews and V. Jelínek, *On q-series identities related to interval orders*, *European J. Combin.* 39 (2014), 178-187 (`arXiv:1309.6669v2`, `doi:10.1016/j.ejc.2014.01.003`).
- [AK76] E. Andresen and K. Kjeldsen, *On certain subgraphs of a complete transitively directed graph*, *Discrete Math.* 14(2) (1976), 103-119 (`doi:10.1016/0012-365X(76)90054-6`).
- [Bal15] P. Bala, *Some S-fractions related to the expansions of sin(ax)/cos(bx) and cos(ax)/cos(bx)*, OEIS electronic note (2015), Sec. 1, `https://oeis.org/A002439/a002439.pdf`.
- [Bal17a] P. Bala and OEIS Foundation Inc., *Sequence A289315: Number of n × n Fishburn matrices with entries in {0, 1, 2, 3}*, The On-Line Encyclopedia of Integer Sequences (2017), `https://oeis.org/A289315`.
- [Bal17b] P. Bala and OEIS Foundation Inc., *Sequence A289314: Number of n × n Fishburn matrices with entries in {0, 1, 2}*, The On-Line Encyclopedia of Integer Sequences (2017), `https://oeis.org/A289314`.
- [BCDK10] M. Bousquet-Mélou, A. Claesson, M. Dukes, and S. Kitaev, *(2+2)-free posets, ascent sequences and pattern avoiding permutations*, *J. Combin. Theory Ser. A* 117(7) (2010), 884-909 (`arXiv:0806.0666v2`, `doi:10.1016/j.jcta.2009.12.007`).
- [Fla80] P. Flajolet, *Combinatorial aspects of continued fractions*, *Discrete Math.* 32(2) (1980), 125-161 (`doi:10.1016/0012-365X(80)90050-3`).
- [GR04] G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Encyclopedia of Mathematics and its Applications, vol. 96, Cambridge Univ. Press (2004) (`doi:10.1017/CBO9780511526251`).
- [Gre76] T. L. Greenough, *Representation and enumeration of interval orders and semiorders*, Ph.D. thesis, Dartmouth College (1976); *Notices Amer. Math. Soc.* 23 (1976), p. A-314.
- [He26] Z. He, *Isolated-diagonal cores of primitive Fishburn matrices*, Zenodo preprint (Dec. 12, 2026), 4 pp. (`doi:10.5281/zenodo.25129664`).
- [HJS23] H.-K. Hwang, E. Y. Jin, and M. J. Schlosser, *Asymptotics and statistics on Fishburn matrices: Dimension distribution and a conjecture of Stoimenow*, *Random Structures Algorithms* 62(2) (2023), 479-518 (`arXiv:2012.13570v1`, `doi:10.1002/rsa.21100`).
- [Jel12] V. Jelínek, *Counting general and self-dual interval orders*, *J. Combin. Theory Ser. A* 119(3) (2012), 599-614 (`arXiv:1106.2261v1`, `doi:10.1016/j.jcta.2011.11.010`).
- [KSZ11] A. Kasraoui, D. Stanton, and J. Zeng, *The combinatorics of Al-Salam-Chihara q-Laguerre polynomials*, *Adv. in Appl. Math.* 47(2) (2011), 216-239 (`arXiv:0810.3232v2`, `doi:10.1016/j.aam.2010.04.008`).
- [KZ00] D. Kim and J. Zeng, *On a continued fraction formula of Wall*, *Ramanujan J.* 4(4) (2000), 421-427 (`doi:10.1023/A:1009820100483`).
- [KS98] R. Koekoek and R. F. Swarttouw, *The Askey-scheme of hypergeometric orthogonal polynomials and its q-analogue*, Delft University of Technology, Report 98-17 (1998), Sec. 3.13, pp. 95-96 (`https://tudelft.roelofkoekoek.nl/documents/as98.pdf#page=97`).
- [OMA26] Open Math Agents Contributors, *Lean 4 formalization of Gladkovskii's Euler continued fraction on OEIS A022493*, GitHub repository `lefttosolve2/open-math-agents` (2026), `https://github.com/lefttosolve2/open-math-agents`.
- [Rog07] L. J. Rogers, *On the representation of certain asymptotic series as convergent continued fractions*, *Proc. London Math. Soc.* (2) 4 (1907), 72-89 (`doi:10.1112/plms/s2-4.1.72`).
- [SS94] R. Simion and D. Stanton, *Specializations of generalized Laguerre polynomials*, *SIAM J. Math. Anal.* 25(2) (1994), 712-719 (`arXiv:math/9307219`, `doi:10.1137/S003614109322854X`).
- [SS96] R. Simion and D. Stanton, *Octabasic Laguerre polynomials and permutation statistics*, *J. Comput. Appl. Math.* 68(1-2) (1996), 297-329 (`doi:10.1016/0377-0427(95)00250-2`).
- [Slo17] N. J. A. Sloane (with contributions by V. Jovović, P. Bala, V. Kruchinin, and V. Kotěšovec) and OEIS Foundation Inc., *Sequence A005321: Upper triangular n × n (0, 1)-matrices with no zero rows or columns*, The On-Line Encyclopedia of Integer Sequences (2008-2026), `https://oeis.org/A005321`.
- [Sok23] A. D. Sokal, *A simple algorithm for expanding a power series as a continued fraction*, *Expo. Math.* 41(2) (2023), 245-287 (`arXiv:2206.15434v2`, `doi:10.1016/j.exmath.2022.12.001`).
- [SZ22] A. D. Sokal and J. Zeng, *Some multivariate master polynomials for permutations, set partitions, and perfect matchings, and their continued fractions*, *Adv. in Appl. Math.* 138 (2022), Art. 102341, 132 pp. (`arXiv:2003.08192v2`, `doi:10.1016/j.aam.2022.102341`).
- [Sti94] T. J. Stieltjes, *Recherches sur les fractions continues*, *Ann. Fac. Sci. Toulouse Sci. Math. Sci. Phys.* 8 (1894), J1-J122 (`doi:10.5802/afst.108`).
- [Wal48] H. S. Wall, *Analytic Theory of Continued Fractions*, D. Van Nostrand Co., Inc., New York (1948).
- [Zag01] D. Zagier, *Vassiliev invariants and a strange identity related to the Dedekind eta-function*, *Topology* 40(5) (2001), 945-960 (`doi:10.1016/S0040-9383(00)00005-7`).
- [Zen95] J. Zeng, *The q-Stirling numbers, continued fractions and the q-Charlier and q-Laguerre polynomials*, *J. Comput. Appl. Math.* 57(3) (1995), 413-424 (`doi:10.1016/0377-0427(93)e0211-4`).
