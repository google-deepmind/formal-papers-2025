# `arXiv:2508.13324v2`: Generalized Algebra Grounded on Nonadditive Entropies

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **arXiv:2508.13324v2** (*Generalized Algebra Grounded on Nonadditive Entropies*, Leandro Lyra Braga Dognini & Constantino Tsallis) in Lean 4 (`v4.36.0`, `module` system).

- **Source file**: `main.tex` (658 lines)
- **Lean package**: `Papers_arxiv_2508_13324` (`Papers/arxiv_2508_13324/*.lean`, namespace `Papers.arxiv_2508_13324`)

## Source & Attribution

- **Title**: *Generalized Algebra Grounded on Nonadditive Entropies*
- **Author(s)**: Leandro Lyra Braga Dognini, Constantino Tsallis
- **Copyright**: Copyright © 2025 Leandro Lyra Braga Dognini, Constantino Tsallis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.13324v2 (`arXiv:2508.13324v2`); DOI: https://doi.org/10.1063/5.0297601; Journal of Mathematical Physics (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

### Upstream Canonical Foundations (`PaperLib` & `TauCeti`)

1. [`PaperLib/Data/EReal/SignedPow.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Data/EReal/SignedPow.lean):
   Signed real power `EReal.signedPow` ($|z|_\pm^p = \mathrm{sign}(z)|z|^p$), boundary/coercion/sign laws, unconditional multiplicativity, exponent composition and inverse cancellation, `EReal.signedPowOrderIso` for $p > 0$, unconditional complete-lattice distributivity, and sharpness witnesses.
2. [`PaperLib/Data/EReal/Scaling.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Data/EReal/Scaling.lean) and `TauCeti.Data.EReal.Operations`:
   Order-preserving affine scaling and extended-real arithmetic infrastructure.
3. [`PaperLib/InformationTheory/Entropy/QDeformed.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/QDeformed.lean):
   Extended-real $q$-calculus (`InformationTheory.qLog`, `InformationTheory.qExp`, `InformationTheory.qProd`), Tsallis nonadditivity, normalized $S_\delta$ and $S_{q,\delta}$ (`InformationTheory.tsallisDeltaEntropy`, `InformationTheory.tsallisQDeltaEntropy`), sharp uniform maximality/rigidity ($q \ge 0$, $0 < \delta \le 1$), and counterexamples for $\delta > 1$.
4. [`PaperLib/InformationTheory/Entropy/GroupEntropy.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Entropy/GroupEntropy.lean):
   Bipartite product distributions (`InformationTheory.prodDist`), strict and weak composability (`InformationTheory.IsStrictlyComposable`, `InformationTheory.IsWeaklyComposable`), and group-entropy characterization (`InformationTheory.tsallisEntropy_prodDist`).

### `Papers/arxiv_2508_13324/` Section Modules

All declarations in the modules below reside strictly inside `namespace Papers.arxiv_2508_13324`:

| Module | Source Scope | Highlights & Main Declarations |
| :--- | :--- | :--- |
| [`NonadditiveEntropies.lean`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean) | Abstract (`main.tex:79`), Section 1 (`main.tex:86–175`) | Scaled entropies `bgEntropy`, `tsallisKEntropy`, `deltaKEntropy`, `qDeltaKEntropy`; real asymptotic extensivity laws (`bgEntropy_uniform_tendsto_of_asymptotic`, `tsallisKEntropy_uniform_tendsto_of_asymptotic`, `deltaKEntropy_uniform_tendsto_of_asymptotic`) and integer witnesses (`bgEntropy_uniform_fin_two_pow`, `tsallisKEntropy_uniform_fin_pow`, `deltaKEntropy_uniform_fin_two_pow_pow`); limits (`tendsto_tsallisKEntropy_one`, `tendsto_deltaKEntropy_one`, `tendsto_qDeltaKEntropy_one_left`); nonadditivity (`tsallisKEntropy_nonadditive`); composability of $S_q$ vs. non-composability of $S_\delta$ (`tsallisKEntropy_strictlyComposable`, `not_strictlyComposable_deltaKEntropy`); repaired uniform maximality and rigidity; $q < 0$ and $\delta > 1$ counterexamples; classical `qProd_of_one_lt_of_mem_range`, `qProd_paper_spec`, `qProd_log_and_assoc_of_le_one`, `erratum_qProd_bracket_of_one_lt_witness`; joint `Fin 2 × Fin 2` witness. |
| [`QDeltaCalculus.lean`](Papers/arxiv_2508_13324/QDeltaCalculus.lean) | Section 2 (`main.tex:177–396`), Appendix (`main.tex:518–650`) | Core $(q, \delta)$-calculus `qdLog`, `qdExp`, `qdProd`, `qdSumAux`, `qdSum`, `qdLog_one_one`; range equivalence (`mem_range_qdLog_iff`, `mem_range_add_qdLog_iff`, `mem_range_qdSumAux_iff`); `qdExp`/`qdLog` inverse & multiplication laws (`qdExp_mul_qdExp`, `qdLog_mul`); explicit formulas (`qdProd_of_lt_one`, `qdProd_of_one_lt_of_mem_range`, `qdLog_qdProd_of_nonneg`, `qdSumAux_one_one`, `qdSumAux_one_right`, `qdSum_of_lt_one`, `qdSum_of_one_lt_of_mem_range`, `exp_qdLog_qdSum_of_nonneg`); `0`/`1` identities; conditional associativity & distributivity (`qProd_qdSum_one_right_distrib_of_mem_range`); counterexamples for unguarded formulas. |
| [`RelatedStructures.lean`](Papers/arxiv_2508_13324/RelatedStructures.lean) | Section 3 (`main.tex:398`, §3.1 `main.tex:401–418`, §3.2 `main.tex:458–471`, §3.3 `main.tex:472–475`, §3.4 `main.tex:476–491`), Section 4 (`main.tex:492–510`) | `QDGeqOne` ($[1, \infty]$, $q \le 1$, $\delta > 0$) with `CommMonoid` ($\mathcal{M}^{-}_{q,\delta}$), `AddCommSemigroup` ($\mathcal{S}_{q,\delta}$), `Distrib` ($\mathcal{Z}_{q,\delta}$), `IsOrderedMonoid`, `AddLeftMono`, `QDGeqOne.no_add_zero`, and `qdGeqOneToIciOrderIso`; `QDLeOne` ($[0, 1]$, $1 \le q$, $\delta > 0$) with `CommMonoid`, `IsOrderedMonoid`, `Zero`, `qdLeOneToIicOrderIso` ($\mathcal{M}^{+}_{q,\delta}$); $\oplus_{q,\delta}$ non-closure on $[0, 1]$ (`exists_one_lt_qdSum_of_one_le`, `one_lt_qdSum_one_one_iff_of_one_lt`); `qdSum_zero_identity_iff`, `exists_qdSum_identity_iff`, `qdAlgebra_summary`, `pythagorean_monoid_witness`. |
| [`PhaseSpace.lean`](Papers/arxiv_2508_13324/PhaseSpace.lean) | Section 3.1 phase space (Eqs. (34)–(35), `main.tex:419–457`) | `qDeltaKEntropy_eq_sum_qdLog`, `qDeltaKEntropy_add_eq_sum_qdLog_add`, `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_mem_range`, `qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_le_one`, `qDeltaKEntropy_prod_eq_sum_qdLog_mul`; counterexamples (`erratum_qDeltaKEntropy_add_ne_sum_qdLog_qdProd_two_one`, `erratum_qDeltaKEntropy_add_eq_prod_zero_half`); repaired universal non-extensivity (`not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one`, `not_qDeltaKEntropy_pi_eq_sum_of_ne_one_one`) & functional nonadditivity (`not_qDeltaKEntropy_additive_of_ne_one_one`); `bgEntropy_pi`, `bgEntropy_pi_const`; 2-fold and $N$-fold equiprobable equivalences (`qDeltaKEntropy_uniform_real_add_eq_iff_eq_qdProd`, `qDeltaKEntropy_uniform_add_eq_iff_card_eq_qdProd`, `qdProdFin`, `qDeltaKEntropy_uniform_pi_add_eq_iff_card_eq_qdProdFin`); `pythagorean_phase_space_witness`. |
| [`DifferentialEquation.lean`](Papers/arxiv_2508_13324/DifferentialEquation.lean) | Section 4 Footnote 6 ODE (`main.tex:497–503`) | `qdODEBaseSol`, `qdODESol`, closed forms & positivity, `qdODEBaseSol_zero_init_of_one_le`, `qdODESol_zero_init_of_one_le`, `hasDerivAt_qdODEBaseSol`, `hasDerivAt_qdODESol_of_pos`, `hasDerivWithinAt_qdODESol_zero_of_one_le`, `qdODESol_comp_rpow_inv`, `hasDerivWithinAt_qdODESol_comp_rpow_inv_zero`, `continuousOn_qdODESol`, positive uniqueness (`eq_qdODEBaseSol_of_hasDerivWithinAt`, `eq_qdODESol_of_hasDerivAt`), zero-initial uniqueness for $1 \le q$ (`eq_qdODEBaseSol_zero_of_one_le`, `eq_qdODESol_zero_of_one_le`), factored product & cutoff-free global regimes (`ofReal_qdODESol_eq_qProd`, `ofReal_qdODESol_eq_qProd_global`), Tsallis–Bemski–Mendes 1999 (`tsallisBemskiMendes_solution`, `tsallisBemskiMendes_unique`, `tsallisBemskiMendes_witness`), boundary and exponent mismatch counterexamples. |

## Formalization Notes

Several formulas and side conditions in `main.tex` (`arXiv:2508.13324v2`) require explicit domain, range, or signed-power refinements on the extended half-line; every source divergence is documented below with a compiling Lean counterexample under standard Lean axioms and sharp repaired theorems:

### 1. Outer signed power in the $(q, \delta)$-exponential product rule (`main.tex:210–217`)
- **Divergence & counterexample**: Section 2 (`main.tex:210–217`) writes $(\exp_{q,\delta} x)(\exp_{q,\delta} y) = \exp_{q,\delta}\bigl((|x|_\pm^{1/\delta} + |y|_\pm^{1/\delta} + (1 - q)|xy|_\pm^{1/\delta})^\delta\bigr)$, omitting the signed-power marker $|\cdot|_\pm^\delta$ on the outer exponent. When $\delta = 2$, $q = 2$, $x = -1$, and $y = 0$, all three arguments belong to $\mathbf{Img}\ln_{2,2} = [-\infty, 1]$, yet $\exp_{2,2}(-1)\exp_{2,2}(0) = \frac{1}{2}$ while $\exp_{2,2}((-1)^2) = \exp_{2,2}(1) = +\infty$.
- **Lean disproof**: [`Papers.arxiv_2508_13324.erratum_qdExp_mul_qdExp_unsigned_pow_witness`](Papers/arxiv_2508_13324/QDeltaCalculus.lean).
- **Repaired theorem**: [`Papers.arxiv_2508_13324.qdExp_mul_qdExp`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), restoring `.signedPow δ` on the outer exponent for all $\delta > 0$.

### 2. Range guard for the $\otimes_q$ bracket formula when $q > 1$ (`main.tex:164–166`)
- **Divergence & counterexample**: Section 1 (Eq. (11), `main.tex:165`) writes unconditionally $x \otimes_q y = [x^{1-q} + y^{1-q} - 1]_+^{1/(1-q)}$. For $q > 1$, $\frac{1}{1 - q} < 0$, so whenever $x^{1-q} + y^{1-q} - 1 \le 0$ ($\ln_q x + \ln_q y \notin \mathbf{Img}\ln_q$), the bracket formula evaluates to $0^{1/(1-q)} = +\infty$ under the extended-real convention $1/0 = +\infty$ (`main.tex:192`), whereas $x \otimes_q y = 0$ by cutoff (`qProd 2 3 3 = 0 ≠ ⊤`).
- **Lean disproof**: [`Papers.arxiv_2508_13324.erratum_qProd_bracket_of_one_lt_witness`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean).
- **Repaired theorems**: [`Papers.arxiv_2508_13324.qProd_of_one_lt_of_mem_range`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean) and [`Papers.arxiv_2508_13324.qProd_paper_spec`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean).

### 3. Range guard for the $\otimes_{q,\delta}$ bracket formula when $q > 1$ (`main.tex:252, 543`)
- **Divergence & counterexample**: Similarly in Section 2 (Eq. (19), `main.tex:247–255`, line 252) and the Appendix (`main.tex:541–548`, line 543), the bracket formula for $x \otimes_{q,\delta} y$ evaluates to $0^{1/(1-q)} = +\infty$ when $q > 1$ and $\ln_{q,\delta} x + \ln_{q,\delta} y \notin \mathbf{Img}\ln_{q,\delta}$. At $(q, \delta, x, y) = (2, 1, 3, 3)$, $\ln_{2,1}(3) + \ln_{2,1}(3) = \frac{4}{3} > 1$, so $3 \otimes_{2,1} 3 = 0 \ne +\infty$.
- **Lean disproof**: [`Papers.arxiv_2508_13324.erratum_qdProd_bracket_of_one_lt_witness`](Papers/arxiv_2508_13324/QDeltaCalculus.lean).
- **Repaired theorems**: [`Papers.arxiv_2508_13324.qdProd_of_one_lt_of_mem_range`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), [`Papers.arxiv_2508_13324.qdProd_of_lt_one`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), [`Papers.arxiv_2508_13324.qdProd_one_left_eq`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), and [`Papers.arxiv_2508_13324.qdProd_of_one_lt_of_le_one`](Papers/arxiv_2508_13324/RelatedStructures.lean).

### 4. Range guard for the $\oplus_{q,\delta}$ bracket formula when $q > 1$ (`main.tex:321, 607–614`)
- **Divergence & counterexample**: In Section 2 (Eq. (27), `main.tex:320–324`, line 321) and the Appendix (`main.tex:607–614`; line 609 also drops the outer exponent $1/(1-q)$), the bracket formula for $x \oplus_{q,\delta} y$ diverges to $0^{1/(1-q)} = +\infty$ when $q > 1$ and $h_{q,\delta}(x, y) \notin \mathbf{Img}\ln_{q,\delta}$. At $(q, \delta, x, y) = (2, 1, 2, 2)$, $h_{2,1}(2, 2) = \ln 2 + \frac{1}{2} > 1$, so $2 \oplus_{2,1} 2 = 0 \ne +\infty$.
- **Lean disproof**: [`Papers.arxiv_2508_13324.erratum_qdSum_bracket_of_one_lt_witness`](Papers/arxiv_2508_13324/QDeltaCalculus.lean).
- **Repaired theorems**: [`Papers.arxiv_2508_13324.qdSum_of_one_lt_of_mem_range`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), [`Papers.arxiv_2508_13324.qdSum_of_lt_one`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), and [`Papers.arxiv_2508_13324.qdSum_one_left_eq`](Papers/arxiv_2508_13324/QDeltaCalculus.lean).

### 5. Section 4 Footnote 6 nonlinear ODE $\frac{dy}{dx^\delta} = a y^q$ (`main.tex:497–503`)
- **5a — Factored exponential parameter (`main.tex:498–500`, line 499)**: Footnote 6 writes $y(x) = y(0) \otimes_{q,1} \exp_{q,\delta}(a^{1/\delta} x)$. Since $\exp_{q,\delta}(z) = \exp_q(|z|_\pm^{1/\delta})$, this yields exponent $x^{1/\delta}$ instead of $x^\delta$ for every $\delta \ne 1$ (and lacks $|\cdot|_\pm^{1/\delta}$ when $a < 0$). Witnessed at $(q, \delta, a, y_0, x) = (1, 2, 1, 1, 2)$ ($e^{\sqrt{2}} \ne e^4$) and for every $\delta > 0, \delta \ne 1$ in [`Papers.arxiv_2508_13324.erratum_ode_qdExp_exponent_mismatch_witness`](Papers/arxiv_2508_13324/DifferentialEquation.lean) and [`Papers.arxiv_2508_13324.erratum_ode_qdExp_exponent_mismatch_of_ne_one`](Papers/arxiv_2508_13324/DifferentialEquation.lean); repaired with $\exp_{q,\delta^{-1}}(|a|_\pm^{\delta^{-1}} x)$ in [`Papers.arxiv_2508_13324.ofReal_qdODESol_eq_qProd`](Papers/arxiv_2508_13324/DifferentialEquation.lean) and [`Papers.arxiv_2508_13324.ofReal_qdODESol_eq_qProd_global`](Papers/arxiv_2508_13324/DifferentialEquation.lean).
- **5b — Factored $q$-product cutoff outside $\mathrm{range}(\ln_q)$ (`main.tex:498–500`, line 499)**: Even with the corrected parameter, $y(x) = y(0) \otimes_q \exp_q(a x^\delta)$ fails on smooth positive solutions whenever $a x^\delta \notin \mathrm{range}(\ln_q)$: at $(0, 1, -1, 2, \frac{3}{2})$, $y(\frac{3}{2}) = \frac{1}{2} \ne 1 = 2 \otimes_0 0$, and at $(2, 1, 2, \frac{1}{4}, \frac{3}{4})$, $y(\frac{3}{4}) = \frac{2}{5} \ne \frac{1}{3} = \frac{1}{4} \otimes_2 (+\infty)$. Witnessed in [`Papers.arxiv_2508_13324.erratum_ode_qProd_cutoff_lt_one_witness`](Papers/arxiv_2508_13324/DifferentialEquation.lean) and [`Papers.arxiv_2508_13324.erratum_ode_qProd_cutoff_one_lt_witness`](Papers/arxiv_2508_13324/DifferentialEquation.lean); repaired under `((a * x ^ δ : ℝ) : EReal) ∈ Set.range (qLog q)` in [`Papers.arxiv_2508_13324.ofReal_qdODESol_eq_qProd`](Papers/arxiv_2508_13324/DifferentialEquation.lean) and unconditionally across the cutoff-free global regimes in [`Papers.arxiv_2508_13324.ofReal_qdODESol_eq_qProd_global`](Papers/arxiv_2508_13324/DifferentialEquation.lean).
- **5c — Non-uniqueness at $y(0) = 0$ for $0 < q < 1$ (`main.tex:497`)**: Allowing $y(0) \ge 0$ admits non-unique solutions: at $(q, \delta, a, y_0) = (\frac{1}{2}, 1, 1, 0)$, both $u_1(x) = 0$ and $u_2(x) = x^2 / 4$ satisfy $u' = u^{1/2}$ with $u(0) = 0$ yet $u_1(2) \ne u_2(2)$. Witnessed in [`Papers.arxiv_2508_13324.erratum_ode_zero_nonuniqueness_witness`](Papers/arxiv_2508_13324/DifferentialEquation.lean); uniqueness on $[0, X]$ holds for strictly positive solutions in [`Papers.arxiv_2508_13324.eq_qdODEBaseSol_of_hasDerivWithinAt`](Papers/arxiv_2508_13324/DifferentialEquation.lean) and [`Papers.arxiv_2508_13324.eq_qdODESol_of_hasDerivAt`](Papers/arxiv_2508_13324/DifferentialEquation.lean), and for continuous nonnegative solutions from $y(0) = 0$ when $1 \le q$ in [`Papers.arxiv_2508_13324.eq_qdODEBaseSol_zero_of_one_le`](Papers/arxiv_2508_13324/DifferentialEquation.lean) and [`Papers.arxiv_2508_13324.eq_qdODESol_zero_of_one_le`](Papers/arxiv_2508_13324/DifferentialEquation.lean).

### 6. Pointwise nonadditivity of $\ln_{q,\delta}(xy)$ admits coinciding pairs (`main.tex:219–226`)
- **Divergence & counterexample**: Section 2 (`main.tex:220–226`) states $\ln_{q,\delta}(xy) \ne \ln_{q,\delta} x + \ln_{q,\delta} y$ for all $x, y \in (0, +\infty)$ and $(q, \delta) \ne (1, 1)$. Equality holds at $x = 1$, on reciprocal pairs $y = 1/x$ when $q = 1$ (e.g., $\ln_{1,2}(2 \cdot \frac{1}{2}) = 0 = \ln_{1,2}(2) + \ln_{1,2}(\frac{1}{2})$), and even on $(1, \infty)^2$ at $(q, \delta, x, y) = (0, \frac{1}{2}, 3, 3)$ where $\ln_{0,1/2}(9) = \sqrt{8} = 2\sqrt{2} = \ln_{0,1/2}(3) + \ln_{0,1/2}(3)$.
- **Lean disproofs**: [`Papers.arxiv_2508_13324.qdLog_one_mul`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), [`Papers.arxiv_2508_13324.erratum_qdLog_mul_eq_add_one_two`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), and [`Papers.arxiv_2508_13324.erratum_qdLog_mul_eq_add_zero_half`](Papers/arxiv_2508_13324/QDeltaCalculus.lean).
- **Repaired theorems**: [`Papers.arxiv_2508_13324.exists_qdLog_mul_ne_add`](Papers/arxiv_2508_13324/QDeltaCalculus.lean) (functional nonadditivity for all $\delta > 0, (q, \delta) \ne (1, 1)$), [`Papers.arxiv_2508_13324.qdLog_add_lt_qdLog_mul_of_lt_one`](Papers/arxiv_2508_13324/QDeltaCalculus.lean), and [`Papers.arxiv_2508_13324.qdLog_mul_lt_qdLog_add_of_one_lt`](Papers/arxiv_2508_13324/QDeltaCalculus.lean).

### 7. Uniform extremum of $S_q$ is a strict minimum for $q < 0$ (`main.tex:133–136`)
- **Divergence & counterexample**: Section 1 (`main.tex:133–136`) claims $S_q$ attains its maximum at uniform probabilities without restricting $q > 0$. For $k > 0$ and $q < 0$, $p \mapsto -p^q / (q - 1)$ is strictly convex, so uniform probabilities give a strict *minimum*: on `Fin 2`, `![1 / 4, 3 / 4]` strictly exceeds uniform for $q = -1$ and every $q < 0$ (while at $q = 0$, $S_0$ is constant `k * (|X| - 1)` on positive distributions).
- **Lean disproofs**: [`Papers.arxiv_2508_13324.tsallisKEntropy_neg_one_nonuniform_fin_two_gt`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean) and [`Papers.arxiv_2508_13324.tsallisKEntropy_nonuniform_fin_two_gt_of_neg`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean).
- **Repaired theorems**: [`Papers.arxiv_2508_13324.tsallisKEntropy_le_uniform_of_pos`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean) and [`Papers.arxiv_2508_13324.tsallisKEntropy_eq_uniform_of_pos_iff`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean) for $k > 0, q > 0$.

### 8. Uniform maximum of $S_\delta$ fails for $\delta > 1$ (`main.tex:148–152`)
- **Divergence & counterexample**: Section 1 (Eq. (9), `main.tex:148–152`) asserts uniform maximality of $S_\delta$ for every $\delta > 0$. For every $\delta > 1$, $p \mapsto k p (\ln(1/p))^\delta$ is not concave on $[0, 1]$, and `![1 / 4, 3 / 4]` on `Fin 2` strictly exceeds uniform for $\delta = 2$ and every $\delta \ge 2$.
- **Lean disproofs**: [`Papers.arxiv_2508_13324.deltaKEntropy_two_nonuniform_fin_two_gt`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean), [`Papers.arxiv_2508_13324.deltaKEntropy_nonuniform_fin_two_gt_of_two_le`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean), and [`Papers.arxiv_2508_13324.not_concaveOn_deltaKTerm_of_one_lt`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean).
- **Repaired theorems**: [`Papers.arxiv_2508_13324.deltaKEntropy_le_uniform`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean), [`Papers.arxiv_2508_13324.deltaKEntropy_eq_uniform_iff`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean) ($0 < \delta \le 1$), [`Papers.arxiv_2508_13324.qDeltaKEntropy_le_uniform`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean), [`Papers.arxiv_2508_13324.qDeltaKEntropy_eq_uniform_iff`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean), and [`Papers.arxiv_2508_13324.qDeltaKEntropy_zero_one_eq_uniform_iff`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean).

### 9. Range guard for the $\otimes_{q,\delta}$ entropy-sum identity (`main.tex:429`)
- **Divergence & counterexample**: Section 3.1 (`main.tex:429`) writes $S_{q,\delta}(\{p_i^A\}) + S_{q,\delta}(\{p_j^B\}) = k \sum_{i,j} p_i^A p_j^B \ln_{q,\delta}(1/p_i^A \otimes_{q,\delta} 1/p_j^B)$ for general $q \in \mathbb{R}, \delta > 0$. When $q > 1$, $\otimes_{q,\delta}$ evaluates to $0$ outside $\mathbf{Img}\ln_{q,\delta}$, where $\ln_{q,\delta}(0) = -\infty$ (with `.toReal = 0`). At $(q, \delta) = (2, 1)$ on uniform $u_3$ over `Fin 3`, $S_{2,1}(u_3) + S_{2,1}(u_3) = \frac{4}{3}k \ne 0$, and directly in `EReal` the right-hand side evaluates to $k \cdot (-\infty) \in \{-\infty, +\infty\}$.
- **Lean disproof**: [`Papers.arxiv_2508_13324.erratum_qDeltaKEntropy_add_ne_sum_qdLog_qdProd_two_one`](Papers/arxiv_2508_13324/PhaseSpace.lean).
- **Repaired theorems**: [`Papers.arxiv_2508_13324.qDeltaKEntropy_add_eq_sum_qdLog_add`](Papers/arxiv_2508_13324/PhaseSpace.lean), [`Papers.arxiv_2508_13324.qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_mem_range`](Papers/arxiv_2508_13324/PhaseSpace.lean), and [`Papers.arxiv_2508_13324.qDeltaKEntropy_add_eq_sum_qdLog_qdProd_of_le_one`](Papers/arxiv_2508_13324/PhaseSpace.lean).

### 10. Pointwise $\ne$ and per-pair nonadditivity in Section 3.1 (`main.tex:427–432`)
- **Divergence & counterexample**: Extending Note 6, Section 3.1 (`main.tex:427–432`) asserts that the pointwise logarithms differ and $S_{q,\delta}$ fails additivity on arbitrary independent pairs whenever $(q, \delta) \ne (1, 1)$. At $(q, \delta) = (0, \frac{1}{2})$ on uniform $u_3$ over `Fin 3`, $\ln_{0,1/2}(3 \otimes_{0,1/2} 3) = \sqrt{8} = \ln_{0,1/2}(3 \cdot 3)$ termwise, and $S_{0,1/2}(u_3 \otimes u_3) = S_{0,1/2}(u_3) + S_{0,1/2}(u_3)$.
- **Lean disproof**: [`Papers.arxiv_2508_13324.erratum_qDeltaKEntropy_add_eq_prod_zero_half`](Papers/arxiv_2508_13324/PhaseSpace.lean).
- **Repaired theorems**: [`Papers.arxiv_2508_13324.not_qDeltaKEntropy_additive_of_ne_one_one`](Papers/arxiv_2508_13324/PhaseSpace.lean), [`Papers.arxiv_2508_13324.not_qDeltaKEntropy_pi_const_eq_mul_of_ne_one_one`](Papers/arxiv_2508_13324/PhaseSpace.lean), and [`Papers.arxiv_2508_13324.not_qDeltaKEntropy_pi_eq_sum_of_ne_one_one`](Papers/arxiv_2508_13324/PhaseSpace.lean).

### Structural & Scope Notes
- **Section 3.4 non-closure of $\oplus_{q,\delta}$ on $[0, 1]$ (`main.tex:476–491`)**: The paper proves closure of $\mathcal{M}^{+}_{q,\delta} = \{[0, 1], \otimes_{q,\delta}\}$ for $q \ge 1, \delta > 0$ (and never claims $[0, 1]$ is closed under $\oplus_{q,\delta}$). We additionally formalize non-closure unconditionally for all $q \ge 1, \delta > 0$ ([`Papers.arxiv_2508_13324.exists_one_lt_qdSum_of_one_le`](Papers/arxiv_2508_13324/RelatedStructures.lean)), exact characterization $1 < 1 \oplus_{q,\delta} 1 \iff \ln 2 \le (q - 1)^{-\delta}$ ([`Papers.arxiv_2508_13324.one_lt_qdSum_one_one_iff_of_one_lt`](Papers/arxiv_2508_13324/RelatedStructures.lean)), and threshold sharpness (`1 < qdSum 2 1 1 1` vs `qdSum 3 1 1 1 = 0`).
- **Fixed-$k$ Boltzmann–Gibbs limit (`main.tex:142`)**: Line 142 writes "$(1 - q)/k \to 0$", corresponding to $q \to 1$ at fixed $k > 0$ ([`Papers.arxiv_2508_13324.tendsto_tsallisKEntropy_one`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean) and [`Papers.arxiv_2508_13324.continuousAt_tsallisKEntropy_one`](Papers/arxiv_2508_13324/NonadditiveEntropies.lean)).
- **Duplicate LaTeX label (`main.tex:398`)**: Section 3 (`main.tex:398`) reuses the TeX label `sec2` (assigned to Section 2 at `main.tex:177`), while Section 4 uses `sec3` (`main.tex:492`). Exact line references are given throughout all documentation.
- **Section 4 prospective directions (`main.tex:497–510`)**: Items `(i)`–`(v)` outline prospective research directions (generalized Fourier transform, CLT, convolution, thermostatistics, and vector spaces) rather than theorems claimed in the paper; the concrete equation in that discussion (Footnote 6, `main.tex:497–503`) is formalized in [`DifferentialEquation.lean`](Papers/arxiv_2508_13324/DifferentialEquation.lean).

## Build & Verification

```bash
lake build

lake exe runLinter --no-build \
  Papers.arxiv_2508_13324.NonadditiveEntropies \
  Papers.arxiv_2508_13324.QDeltaCalculus \
  Papers.arxiv_2508_13324.RelatedStructures \
  Papers.arxiv_2508_13324.PhaseSpace \
  Papers.arxiv_2508_13324.DifferentialEquation

lake exe module-system \
  Papers.arxiv_2508_13324.NonadditiveEntropies \
  Papers.arxiv_2508_13324.QDeltaCalculus \
  Papers.arxiv_2508_13324.RelatedStructures \
  Papers.arxiv_2508_13324.PhaseSpace \
  Papers.arxiv_2508_13324.DifferentialEquation
```
