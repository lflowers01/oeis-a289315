# Lean 4 Proofs of Generalized q-Fishburn, (q, y)-Fubini, and Four-Parameter Stieltjes Continued Fractions, q-Meixner Orthogonality, and Hankel Determinants

[![Palomar Mechanical Preflight](https://github.com/lflowers01/oeis-a289315/actions/workflows/palomar-preflight.yml/badge.svg)](https://github.com/lflowers01/oeis-a289315/actions/workflows/palomar-preflight.yml) [![Palomar registered](https://img.shields.io/badge/Palomar-registered%20%C2%B7%20PALOMAR--2026--12--22--000040-2ea44f)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000040) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25518660.svg)](https://doi.org/10.5281/zenodo.25518660)

**Author & Maintainer:** Lucas Daniel Flowers (Purdue University, `lflowers01`)  
**AI Co-Investigator & Formalization System:** Automated tooling under human direction (not an author or co-investigator) via Google Antigravity (`gemini-4-carbon`, `gemini-4-neon`, and `gemini-4-hydrogen` via emulated T3 Code driver) and OpenAI Codex (`gpt-6.2-sol`)  
**Paper (PDF):** [`paper/paper.pdf`](paper/paper.pdf) ([LaTeX source](paper/paper.tex), [Markdown twin](paper/paper.md))  
**Toolchain:** Lean `v4.36.0` · Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) · Zero `sorry`, zero `native_decide`, and zero custom axioms in `Solution.lean`, `OeisA289315/*.lean`, and `Audit.lean`  

## At a Glance (Plain-English Summary)

An `n × n` upper-triangular matrix over `{0, 1, ..., q − 1}` with at least one nonzero entry in every row and every column is a *(q − 1)-colored primitive Fishburn matrix* of dimension `n` (including the empty `0 × 0` matrix at `n = 0`). At `q = 2`, [`OEIS A005321`](https://oeis.org/A005321) (`1, 1, 2, 10, 122, 3346, ...`, entered by N. J. A. Sloane) counts `n × n` primitive `(0, 1)` Fishburn matrices by dimension `n`, whereas the weight-counted Fishburn numbers [`OEIS A022493`](https://oeis.org/A022493) (`1, 1, 2, 5, 15, 53, ...`) count nonnegative-integer Fishburn matrices by total entry sum. At `q = 3` and `q = 4`, [`OEIS A289314`](https://oeis.org/A289314) (`1, 2, 12, 264, 19632, ...`) and [`OEIS A289315`](https://oeis.org/A289315) (`1, 3, 36, 2052, 505764, ...`) record the dimension counts over `{0, 1, 2}` and `{0, 1, 2, 3}`.

T. L. Greenough (1976) enumerated unlabeled interval orders without duplicated holdings at `q = 2`, and Vladeta Jovović ([`OEIS A005321`](https://oeis.org/A005321), Mar 10, 2008) posted the rational-product ordinary generating function for `q = 2`. Vít Jelínek ([`doi:10.1016/j.jcta.2011.11.010`](https://doi.org/10.1016/j.jcta.2011.11.010), [`arXiv:1106.2261v1`](https://arxiv.org/abs/1106.2261v1), Theorem 2.1 at `v = w = x = y = q − 1` plus `1` at `n = 0`) proved for all integers `q ≥ 2` that the dimension generating function is `F_q(X) = ∑_{n ≥ 0} X^n ∏_{i=1}^n (q^i − 1) / (1 + (q^i − 1) X)`. In July 2017, Peter Bala conjectured two infinite Stieltjes continued fractions (`CF1` and `CF2`) for `F_q(X)` at `q = 4, 3, 2` on [`OEIS A289315`](https://oeis.org/A289315), [`OEIS A289314`](https://oeis.org/A289314), and [`OEIS A005321`](https://oeis.org/A005321).

Working over an arbitrary commutative ring `R` without dividing by `q` or `q − 1`, I prove and formalize in Lean 4 (`OeisA289315/FourParam.lean`) a four-parameter Stieltjes continued fraction `F(t; q, a, b, c)` in the rational Newton basis `B_n(t; q, c) = t^n ∏_{i=1}^n (1 − c[i]_q t)⁻¹` with factorized partial numerators `α_{2k−1} = q^(k−1)(a + b[k]_q)` and `α_{2k} = [k]_q(c + b q^k)`, closed Hankel determinants, homogenized parameter scaling, and Jelínek's Lemma 2.8 functional equation on the diagonal interval-order slice. Direct substitutions of `(a, b, c)` without limiting transitions recover Jiang Zeng's `q`-Charlier `q`-Bell fraction at `(y, 0, 1)`, Rodica Simion and Dennis Stanton's `q`-Laguerre `[n]_q!` fraction at `(0, 1, 0)` (together with their classical `q = 1` Laguerre/Meixner slice), and the two-parameter `(q, y)`-Fubini Stieltjes continued fraction and Hankel determinant at `(0, y, 1)`.

Specializing `(a, b, c) = (0, q − 1, −(q − 1))` alongside Jelínek's shift at `(v, w) = (0, q − 1)` and odd contraction proves all nine [`comparator.json`](comparator.json) theorems (`Solution.lean`) and settles Bala's six 2017 `OEIS` conjectures over every commutative ring `R`. The specialization gives both the unshifted Hankel determinant `det([X^(i+j)] F_q(X))_{0 ≤ i, j < m} = q^(m(m−1)(m−2)/6) ∏_{r=1}^{m−1} (q^r − 1)^(3(m − r))` and the shifted Hankel determinant `det([X^(i+j+1)] F_q(X))_{0 ≤ i, j < m} = (q − 1)^m q^((m+1)m(m−1)/6) ∏_{r=1}^{m−1} ((q^r − 1)²(q^(r+1) − 1))^(m−r)`, establishing Stieltjes moment positivity on `[0, ∞)` for every integer `q ≥ 2`.

In `OeisA289315/QMeixner.lean`, I formalize division-free Favard orthogonality `L(p_m p_n) = δ_{m,n} Λ_n`, Newton-basis Kronecker duality and moment evaluations, reciprocal continuant duality `[X^j] Q_{2n}(X) = [Y^(n−j)] p_n(Y)`, and the explicit Newton-basis expansion `p_n(Y; q, a, b, c) = ∑_{k=0}^n (−1)^(n−k) q^(C(n−k, 2)) w_{n,k}(q, a, b) N_k(Y; q, c)` (specializing to `p_n(Y) = ∑_{k=0}^n (−1)^(n−k) q^(C(n−k, 2)) [n choose k]_q² φ_{n−k}(q) N_k(Y)` for `F_q(X)`). Over `ℚ(q, y)` with `Q = q⁻¹`, [`paper/paper.pdf`](paper/paper.pdf) identifies these orthogonal polynomials with Koekoek and Swarttouw's `q`-Meixner polynomials `M_n(1 + (q − 1)T; 1, y; Q)` and compares them with Simion and Stanton's octabasic Laguerre family.

[`comparator.json`](comparator.json) audits the nine headline declarations in [`Challenge.lean`](Challenge.lean) against [`Solution.lean`](Solution.lean) via [`leanprover/comparator`](https://github.com/leanprover/comparator), while `OeisA289315/FourParam.lean`, `OeisA289315/QMeixner.lean`, and [`Audit.lean`](Audit.lean) verify the companion ring theorems and concrete witnesses using only `propext`, `Classical.choice`, and `Quot.sound`. Jelínek's 2012 combinatorial matrix enumeration theorem remains external to Lean, and the `1,882`-line pure-stdlib script [`verify/verify_oeis_a289315.py`](verify/verify_oeis_a289315.py) independently checks symbolic `ℤ[q, a, b, c]`, `ℤ[q, y]`, `ℤ[v, w]`, and `ℤ[q]` identities, bounded series and Hankel fixtures, small matrix counts, and negative controls.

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

- **Lean 4 extension modules (`0` `sorry`, `0` `native_decide`):** `OeisA289315/FourParam.lean` proves column and row `q`-binomial absorption (`qBinom_qInt_absorption`, `qBinom_qInt_row_absorption`), symmetric Fishburn weight equality (`fourParamRising_fishburn_eq_qBinom_mul_qFalling`, `catWeight_eq_fourParamWeight`), the four-parameter catalytic recurrence (`fourParamWeight_step`), unit-tail unfolding and remainders (`fourParam_parametric`, `fourParam_tendsto`), closed four-parameter, `(q, y)`-Fubini, and shifted Fishburn Hankel determinants (`fourParam_hankel_det`, `fubini_hankel_det`, `fishburn_shifted_hankel_det`), the `(q, y)`-Fubini S-fraction (`fubiniGF_eq_fourParamGF`, `fubini_sfrac_parametric`, `fubini_sfrac_tendsto`), Jelínek's Lemma 2.8 functional equation (`jelinek_lemma_2_8_feq`), Bala bridges (`fishburnGF_eq_fourParamGF`, `fishburnGF_eq_one_add_cf2_fourParamGF`), Zeng's `q`-Charlier `q`-Bell specialization (`zeng_qCharlier_sfrac`), Simion and Stanton's `q = 1` Laguerre/Meixner and `(0, 1, 0)` `q`-Laguerre `[n]_q!` specializations (`simion_stanton_q1_laguerre_meixner`, `simion_stanton_qLaguerre_sfrac`), and homogenized parameter scaling (`coeff_fourParamGF_scale`). `OeisA289315/QMeixner.lean` proves generic Favard orthogonality (`orthPoly_favard_orth`), Rogers-Stieltjes column duality (`rsTable_orthPoly_duality`), generic and specialized continuant reciprocity (`genConv_even_rec`, `genConv_two_mul_coeff_orthPoly`, `fourParamConvQ_two_mul_coeff`, `fubiniConvQ_two_mul_coeff`, `cf1ConvQ_two_mul_coeff`), four-parameter, `(q, y)`-Fubini, and Fishburn Newton moments and orthogonality (`fourParamBasisMoment_newtonBasis`, `fourParamMoment_newtonBasis`, `fourParamOrthPoly_orthogonality`, `fubiniMoment_newtonBasis`, `fubiniOrthPoly_orthogonality`, `basisMoment_newtonBasis`, `fishburnMoment_newtonBasis`, `qMeixnerPoly_orthogonality`), and explicit division-free Newton-basis expansions (`fourParamNewtonCoeff_step`, `fourParamOrthPoly_eq_newton_sum`, `qMeixnerPoly_eq_newton_sum`).
- **Computational & prose companions:** [`verify/verify_oeis_a289315.py`](verify/verify_oeis_a289315.py) (`1,882` lines, `--deg ≥ 15`, default `N = 30`, `python -O` safe, `0` `assert` statements) verifies symbolic `ℤ[q, a, b, c]`, `ℤ[q, y]`, `ℤ[v, w]`, and `ℤ[q]` identities, Tables 2 and 4 fixtures, small matrix counts, Jelínek's `G(t, v, w, v, w)/(t v)` diagonal normalization, Simion-Stanton octabasic `[n]_{q²,q} = q^(n−1)[n]_q` matching, `ℚ(q, y)` `q`-Meixner evaluations, and falsification controls; [`paper/paper.pdf`](paper/paper.pdf) provides the unpacked human-readable proofs, `n = 0..3` worked examples, `ℚ(q, y)` hypergeometric `q`-Meixner derivation, four-family specialization table, and Möbius obstruction analysis.

## Prior Work and Provenance

- **Fishburn generating functions & OEIS conjectures:** Greenough (1976), Jovović (`OEIS A005321`, 2008), Jelínek ([`doi:10.1016/j.jcta.2011.11.010`](https://doi.org/10.1016/j.jcta.2011.11.010), [`arXiv:1106.2261v1`](https://arxiv.org/abs/1106.2261v1), 2012, Theorem 2.1 and Lemma 2.8), Peter Bala (`OEIS A289315`, `A289314`, `A005321`, July 2017; `a002439.pdf`, 2015; pinned `oeis/oeisdata` HEAD `a127d46de33c653c365bc87c6eea87620fd4dba7` on `2026-12-13`), and Hwang, Jin, and Schlosser ([`doi:10.1002/rsa.21100`](https://doi.org/10.1002/rsa.21100), 2023; Andresen and Kjeldsen, 1976; Zixuan He, [`doi:10.5281/zenodo.25129664`](https://doi.org/10.5281/zenodo.25129664), 2026).
- **Orthogonal polynomials & `q`-Stirling continued fractions:** Stieltjes (1894), Rogers (1907), Wall (1948), Flajolet (1980), Simion and Stanton ([`doi:10.1137/S003614109322854X`](https://doi.org/10.1137/S003614109322854X), 1994; [`doi:10.1016/0377-0427(95)00250-2`](https://doi.org/10.1016/0377-0427(95)00250-2), 1996), Zeng ([`doi:10.1016/0377-0427(93)e0211-4`](https://doi.org/10.1016/0377-0427(93)e0211-4), 1995), Kim and Zeng ([`doi:10.1023/A:1009820100483`](https://doi.org/10.1023/A:1009820100483), 2000), Kasraoui, Stanton, and Zeng ([`doi:10.1016/j.aam.2010.04.008`](https://doi.org/10.1016/j.aam.2010.04.008), 2011), Sokal and Zeng ([`doi:10.1016/j.aam.2022.102341`](https://doi.org/10.1016/j.aam.2022.102341), 2022), Gasper and Rahman (2004), Koekoek and Swarttouw (Report 98-17, Section 3.13, 1998), and Álvarez-Nodarse and Durán (2015). No priority claim is made.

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
| [`OeisA289315/FourParam.lean`](OeisA289315/FourParam.lean) | Four-parameter S-fraction, `(q, y)`-Fubini, shifted Fishburn Hankel det, Jelínek Lemma 2.8, Zeng `q`-Charlier, Simion-Stanton `q`-Laguerre, and scaling |
| [`OeisA289315/QMeixner.lean`](OeisA289315/QMeixner.lean) | Division-free Favard orthogonality, Newton moments, explicit Newton-basis expansions, `q`-Meixner orthogonality, and continuant reciprocity |
| [`Audit.lean`](Audit.lean) | Concrete `CF1`/`CF2`, Newton-sum, Fubini/Zeng/`q`-Laguerre, and shifted Hankel witnesses plus `#print axioms` checks |
| [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml) | Comparator configuration and Palomar schema `v0.4` metadata |
| [`verify/verify_oeis_a289315.py`](verify/verify_oeis_a289315.py) | Standalone `1,882`-line pure-stdlib Python 3 verifier (`--deg ≥ 15`, `python -O` safe, `0` `assert`s) |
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

**Human Author & Responsible Maintainer:** **Lucas Daniel Flowers** (Purdue University, `lflowers01`) directed the campaign, approved the target problem, repository publication, and submission parameters, and takes sole responsibility for the repository and manuscript. I thank Michael J. Schlosser for reading an earlier draft and providing mathematical and editorial feedback on octabasic Laguerre polynomials, `q`-Stirling continued fractions, `q`-Meixner polynomials, and worked examples.

**AI Assistance & Automated Verification:** Under my direction, `gemini-4-carbon` (Google DeepMind, via T3 Code's emulated Antigravity driver) carried out literature screening, algebraic proof construction, Lean 4 formalization, Python verification, and manuscript drafting; `gemini-4-neon` and `gemini-4-hydrogen` executed read-only prior-art, literature, and editorial audits; and `gpt-6.2-sol` (OpenAI Codex CLI) executed read-only pre-submission editorial review. Only the human author is listed in `project.authors` and `project.responsible_maintainers` in [`formalization.yaml`](formalization.yaml).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
