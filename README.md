# Lean 4 Proofs of Generalized q-Fishburn, (q, y)-Fubini, and Four-Parameter Stieltjes Continued Fractions, q-Meixner Orthogonality, and Hankel Determinants

[![Palomar Mechanical Preflight](https://github.com/lflowers01/oeis-a289315/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/oeis-a289315/actions/workflows/palomar-preflight.yml)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** AI assistance (automated tooling under human direction, not an author or co-investigator) via Google Antigravity (`gemini-4-carbon`, proof/formalization/drafting; `gemini-4-neon`, read-only prior-art and editorial audits; via emulated T3 Code driver) and OpenAI Codex (`gpt-6.2-sol`, read-only editorial review)  
**Paper (PDF):** [`paper/paper.pdf`](paper/paper.pdf) ([LaTeX source](paper/paper.tex), [Markdown twin](paper/paper.md))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry`, zero `native_decide`, and zero custom axioms in `Solution.lean`, `OeisA289315/*.lean`, and `Audit.lean`  

## At a Glance (Plain-English Summary)

- **Background & status:** An `n × n` upper-triangular matrix over `{0, 1, ..., q − 1}` with at least one nonzero entry in every row and every column is a *(q − 1)-colored primitive Fishburn matrix* of dimension `n`. At `q = 2`, [`OEIS A005321`](https://oeis.org/A005321) (`1, 1, 2, 10, 122, 3346, ...`, entered by N. J. A. Sloane) counts `n × n` primitive `(0, 1)` Fishburn matrices by dimension `n` (distinct from the Fishburn numbers [`OEIS A022493`](https://oeis.org/A022493), `1, 1, 2, 5, 15, 53, ...`, which count nonnegative-integer Fishburn matrices by total entry sum). At `q = 3` and `q = 4`, [`OEIS A289314`](https://oeis.org/A289314) (`1, 2, 12, 264, 19632, ...`) and [`OEIS A289315`](https://oeis.org/A289315) (`1, 3, 36, 2052, 505764, ...`) count `n × n` Fishburn matrices over `{0, 1, 2}` and `{0, 1, 2, 3}`. T. L. Greenough (1976) enumerated unlabeled interval orders without duplicated holdings at `q = 2`, Vladeta Jovović ([`OEIS A005321`](https://oeis.org/A005321), Mar 10, 2008) recorded the `q = 2` rational-product generating function, and Vít Jelínek ([`doi:10.1016/j.jcta.2011.11.010`](https://doi.org/10.1016/j.jcta.2011.11.010), [`arXiv:1106.2261v1`](https://arxiv.org/abs/1106.2261v1), Theorem 2.1 at `v = w = x = y = q − 1` plus `1` for the empty `0 × 0` matrix) proved for all `q ≥ 2` that their ordinary generating function is `F_q(X) = ∑_{n ≥ 0} X^n ∏_{i=1}^n (q^i − 1) / (1 + (q^i − 1) X)`. In July 2017, Peter Bala conjectured two infinite Stieltjes continued fractions (`CF1` and `CF2`) for `F_q(X)` at `q = 4, 3, 2` on [`OEIS A289315`](https://oeis.org/A289315), [`OEIS A289314`](https://oeis.org/A289314), and [`OEIS A005321`](https://oeis.org/A005321).
- **Contribution of this repository:** Working directly over an arbitrary commutative ring `R` without dividing by `q` or `q − 1`, I prove and formalize in Lean 4 (`v4.36.0`, Mathlib `v4.36.0`): (a) all nine `comparator.json` theorems resolving Bala's `CF1` and `CF2` conjectures over `R` with unit-tail unfoldings, odd contraction equality, exact `X^m`-adic convergent remainder coefficients, `PowerSeries.WithPiTopology` convergence, closed Hankel determinants `det([X^(i+j)] F_q(X))_{0 ≤ i, j < m} = q^(m(m−1)(m−2)/6) ∏_{r=1}^{m−1} (q^r − 1)^(3(m − r))`, integer specializations (`A005321`, `A289314`, `A289315`), and degenerate boundary evaluations (`q = 1, 0, −1`); (b) a division-free four-parameter Stieltjes continued fraction `F(t; q, a, b, c)` with factorized numerators `α_{2k−1} = q^(k−1)(a + b[k]_q)` and `α_{2k} = [k]_q(c + b q^k)`, closed Hankel determinants, Jelínek's Lemma 2.8 functional equation on the diagonal interval-order series, and a full proof of the two-parameter `(q, y)`-Fubini Stieltjes continued fraction (`OeisA289315/FourParam.lean`); and (c) division-free Newton-basis moment duality `L(N_k) = φ_k(q)`, formal Favard orthogonality `L(p_m p_n) = δ_{m,n} Λ_n(q)`, and continuant reciprocity `[X^j] Q^(1)_{2n}(X) = [Y^(n−j)] p_n(Y)` for the associated `q`-Meixner orthogonal polynomials (`OeisA289315/QMeixner.lean`), alongside their `ℚ(q, y)` hypergeometric identification `M_n(1 + (q − 1)T; 1, y; q⁻¹)` and relationship to Simion and Stanton's octabasic Laguerre polynomials and Zeng's `q`-Stirling continued fractions in [`paper/paper.pdf`](paper/paper.pdf).
- **Formal vs. companion scope:** [`comparator.json`](comparator.json) audits the nine headline declarations in [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) via [`leanprover/comparator`](https://github.com/leanprover/comparator), while `OeisA289315/FourParam.lean` and `OeisA289315/QMeixner.lean` formalize the four-parameter, `(q, y)`-Fubini, Jelínek Lemma 2.8, and `CommRing` `q`-Meixner theorems with `0` `sorry`, `0` `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Jelínek's 2012 combinatorial matrix enumeration theorem remains external to Lean; [`verify/verify_oeis_a289315.py`](verify/verify_oeis_a289315.py) independently checks bounded polynomial, power-series, Hankel, four-parameter, `(q, y)`-Fubini, and `q`-Meixner identities.

## Mathematical Statement and Scope of Evidence

For any commutative ring `R` and `q ∈ R`, `fishburnGF q ∈ R⟦X⟧` sums `fishburnTerm q n = X^n ∏_{i=1}^n (q^i − 1)(1 + (q^i − 1)X)⁻¹`, with `c_{2k−1}(q) = q^(k−1)(q^k − 1)`, `c_{2k}(q) = (q^k − 1)²` (`CF1`) and `d_0(q) = q − 1`, `d_{2k−1}(q) = q^k(q^k − 1)`, `d_{2k}(q) = (q^(k+1) − 1)(q^k − 1)` (`CF2`) for `k ≥ 1`.

### 1. Theorems Audited by `leanprover/comparator` (`Challenge.lean` / `Solution.lean`)

1. `OeisA289315.fishburnGF_hasSum`: Over any `[CommRing R] [TopologicalSpace R]`, `HasSum (fishburnTerm q) (fishburnGF q)` in `PowerSeries.WithPiTopology`.
2. `OeisA289315.bala_continuant_eval_bridge`: Over any `CommRing R`, `(cf1ConvQ q m).coeff 0 = (cf2ConvQ q m).coeff 0 = 1`, `cf1TruncEval q n = P^(1)_{n+1} · (Q^(1)_{n+1})⁻¹`, and `cf2TruncEval q n = P^(2)_{n+1} · (Q^(2)_{n+1})⁻¹`.
3. `OeisA289315.bala_cf1_cf2_contraction_eq`: Over any `CommRing R`, `(cf1ConvP q (2k + 1), cf1ConvQ q (2k + 1)) = (cf2ConvP q (2k + 1), cf2ConvQ q (2k + 1))` and `cf1TruncEval q (2k) = cf2TruncEval q (2k)`.
4. `OeisA289315.bala_cf1_parametric`: Unit tails `G_m` (`G_1 = fishburnGF q`, `G_m(0) = 1`, `G_m = (1 − c_m(q) X G_{m+1})⁻¹`) and exact remainder `F_q Q^(1)_m − P^(1)_m = +(∏_{j=1}^m c_j(q)) X^m + O(X^(m+1))`.
5. `OeisA289315.bala_cf2_parametric`: Unit tails `D_m` (`fishburnGF q = 1 + d_0(q) X D_1`, `D_m(0) = 1`, `D_m = (1 − d_m(q) X D_{m+1})⁻¹`) and exact remainder `F_q Q^(2)_m − P^(2)_m = +(∏_{j=0}^{m−1} d_j(q)) X^m + O(X^(m+1))`.
6. `OeisA289315.bala_cf1_cf2_tendsto`: `Filter.Tendsto` convergence of `cf1TruncEval q` and `cf2TruncEval q` to `fishburnGF q` in `PowerSeries.WithPiTopology`.
7. `OeisA289315.fishburn_hankel_det`: `(fishburnHankel q m).det = ∏_{k=0}^{m−1} ∏_{r=1}^k (c_{2r−1}(q) c_{2r}(q)) = q^(m(m−1)(m−2)/6) ∏_{r=1}^{m−1} (q^r − 1)^(3(m − r))`.
8. `OeisA289315.bala_oeis_a005321_a289314_a289315`: Integer `q ≥ 2` `d ≤ n` stabilization and `Tendsto` specialized to `A289315` (`q = 4`), `A289314` (`q = 3`), and `A005321` (`q = 2`).
9. `OeisA289315.fishburn_initial_values_and_boundary_locks`: Initial terms `n = 0..5` at `q = 2, 3, 4` and rational evaluations `fishburnGF 1 = 1`, `fishburnGF 0 = 1 − X`, and `(1 − 2X) fishburnGF (−1) = 1 − 4X`.

### 2. Companion Results Outside `comparator.json`

- **Lean 4 extension modules (`0` `sorry`, `0` `native_decide`):** `OeisA289315/FourParam.lean` proves `[k+1]_q`-binomial absorption (`qBinom_qInt_absorption`), the four-parameter catalytic recurrence (`fourParamWeight_step`), unit-tail unfolding and remainders (`fourParam_parametric`, `fourParam_tendsto`), closed four-parameter Hankel determinants (`fourParam_hankel_det`), the `(q, y)`-Fubini Stieltjes continued fraction (`fubiniGF_eq_fourParamGF`, `fubini_sfrac_parametric`, `fubini_sfrac_tendsto`), Jelínek's Lemma 2.8 functional equation (`jelinek_lemma_2_8_feq`), and the specialization bridges `fishburnGF_eq_fourParamGF` and `fishburnGF_eq_one_add_cf2_fourParamGF`. `OeisA289315/QMeixner.lean` proves generic division-free Favard orthogonality (`orthPoly_favard_orth`), Rogers-Stieltjes column duality (`rsTable_orthPoly_duality`), Newton-basis Kronecker duality (`basisMoment_newtonBasis`, `fishburnMoment_newtonBasis`), `q`-Meixner orthogonality (`qMeixnerPoly_orthogonality`), and continuant reciprocity (`cf1ConvQ_two_mul_coeff`).
- **Computational & prose companions:** [`verify/verify_oeis_a289315.py`](verify/verify_oeis_a289315.py) (`--deg ≥ 15`, `python -O` safe) verifies bounded `ℤ[q]` identities, Tables 1-2 fixtures, small matrix counts, negative controls, four-parameter and `(q, y)`-Fubini series, Jelínek Lemma 2.8, and `ℚ(q, y)` `q`-Meixner specializations; [`paper/paper.pdf`](paper/paper.pdf) derives the `ℚ(q, y)` hypergeometric `q`-Meixner formula, the Simion-Stanton octabasic Laguerre comparison, Möbius obstructions, and shifted Hankel determinants.

## Prior Work and Provenance

- **Fishburn generating functions & OEIS conjectures:** Greenough (1976), Jovović (`OEIS A005321`, 2008), Jelínek ([`doi:10.1016/j.jcta.2011.11.010`](https://doi.org/10.1016/j.jcta.2011.11.010), [`arXiv:1106.2261v1`](https://arxiv.org/abs/1106.2261v1), 2012, Theorem 2.1 and Lemma 2.8), Peter Bala (`OEIS A289315`, `A289314`, `A005321`, July 2017; pinned `oeis/oeisdata` HEAD `a127d46de33c653c365bc87c6eea87620fd4dba7` on `2026-12-13`), and Hwang, Jin, and Schlosser ([`doi:10.1002/rsa.21100`](https://doi.org/10.1002/rsa.21100), 2023; Andresen and Kjeldsen, 1976; Zixuan He, [`doi:10.5281/zenodo.25129664`](https://doi.org/10.5281/zenodo.25129664), 2026).
- **Orthogonal polynomials & `q`-Stirling continued fractions:** Stieltjes (1894), Rogers (1907), Wall (1948), Flajolet (1980), Simion and Stanton ([`doi:10.1137/S003614109322854X`](https://doi.org/10.1137/S003614109322854X), 1994; [`doi:10.1016/0377-0427(95)00250-2`](https://doi.org/10.1016/0377-0427(95)00250-2), 1996), Zeng ([`doi:10.1016/0377-0427(93)e0211-4`](https://doi.org/10.1016/0377-0427(93)e0211-4), 1995), Kim and Zeng ([`doi:10.1023/A:1009820100483`](https://doi.org/10.1023/A:1009820100483), 2000), Kasraoui, Stanton, and Zeng ([`doi:10.1016/j.aam.2010.04.008`](https://doi.org/10.1016/j.aam.2010.04.008), 2011), Sokal and Zeng ([`doi:10.1016/j.aam.2022.102341`](https://doi.org/10.1016/j.aam.2022.102341), 2022), Koekoek and Swarttouw (Report 98-17, Section 3.13, 1998), and Álvarez-Nodarse and Durán (2015). No priority claim is made.

## Repository Layout

| File | Purpose |
|:---|:---|
| [`Challenge.lean`](Challenge.lean) | Specification of `fishburnGF`, `cf1Coeff`, `cf2Coeff`, continuants, `fishburnHankel`, and nine permitted `sorry` stubs |
| [`Solution.lean`](Solution.lean) | Root `sorry`-free module proving all nine `comparator.json` theorems |
| [`OeisA289315.lean`](OeisA289315.lean) | Library root re-exporting all six `OeisA289315/*.lean` proof submodules |
| [`OeisA289315/Defs.lean`](OeisA289315/Defs.lean) | Formal power series, rational basis, continuants, and Hankel matrix definitions |
| [`OeisA289315/Catalytic.lean`](OeisA289315/Catalytic.lean) | `HasSum` bridge, `q`-binomial absorption, catalytic recurrences, and `CF1`/`CF2` unit tails |
| [`OeisA289315/Convergents.lean`](OeisA289315/Convergents.lean) | Continuant bridge, `CF1 = CF2` contraction, exact remainders, `Tendsto`, and boundary locks |
| [`OeisA289315/Hankel.lean`](OeisA289315/Hankel.lean) | Rogers-Stieltjes `L D Lᵀ` factorization and closed Hankel determinants |
| [`OeisA289315/FourParam.lean`](OeisA289315/FourParam.lean) | Four-parameter S-fraction, `(q, y)`-Fubini S-fraction, Jelínek Lemma 2.8, and `F_q` bridges |
| [`OeisA289315/QMeixner.lean`](OeisA289315/QMeixner.lean) | Division-free Favard orthogonality, Newton basis moments, `q`-Meixner orthogonality, and continuant reciprocity |
| [`Audit.lean`](Audit.lean) | Concrete evaluation witnesses and `#print axioms` checks across headline and extension theorems |
| [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml) | Comparator configuration and Palomar schema `v0.4` metadata |
| [`verify/verify_oeis_a289315.py`](verify/verify_oeis_a289315.py) | Standalone pure-stdlib Python 3 verifier (`--deg ≥ 15`, `python -O` safe) |
| [`paper/paper.pdf`](paper/paper.pdf) | Companion `amsart` manuscript ([`paper/paper.tex`](paper/paper.tex), [`paper/paper.md`](paper/paper.md)) |

## Building and Verifying Locally

```bash
lake exe cache get
lake build Challenge OeisA289315 Solution Audit
lake env leanchecker -v Challenge
lake env leanchecker -v Solution
lake env leanchecker --fresh Solution
python verify/verify_oeis_a289315.py --selfcheck
```

## Attribution & AI Disclosure

**Human Author & Responsible Maintainer:** **Lucas Daniel Flowers** (Purdue University, `lflowers01`) directed the campaign, approved the target problem, repository publication, and submission parameters, and takes sole responsibility for the repository and manuscript. I thank Michael J. Schlosser for helpful mathematical and exposition feedback on the v1 draft.  
**AI Assistance & Automated Verification:** Under my direction, `gemini-4-carbon` (Google DeepMind, via T3 Code's emulated Antigravity integration) carried out literature screening, algebraic proof construction, Lean 4 formalization, Python verification, and manuscript drafting; `gemini-4-neon` executed read-only prior-art and editorial audits; and `gpt-6.2-sol` (OpenAI Codex CLI) executed read-only pre-submission editorial review. Only the human author is listed in `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
