# Tensor Product Neural Networks for Functional ANOVA Model (`arXiv:2502.15215v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, propositions, lemmas, theorems, and corollaries in *"Tensor Product Neural Networks for Functional ANOVA Model"* (`arXiv:2502.15215v5`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom or external axioms.

## Formalization Notes

All citations refer to the compiled source `main.tex` of `arXiv:2502.15215v5` (*Tensor Product Neural Networks for Functional ANOVA Model*, Seokhun Park, Insung Kong, Yongchan Choi, Chanmoo Park, Yongdai Kim).

### 1. Odd-order signs in Appendix F post-processing equations (Equations (6) and (7))

- **Source location**: Appendix F (*Post-processing for sum-to-zero condition*), Equations (6)–(7) (Eq. (6) at `main.tex:2670-2672`, Eq. (7) at `main.tex:2677-2679`), `arXiv:2502.15215v5`.
- **Printed formulas**: For a component $\hat{f}_S$ with $|S| = d$ and proper subset $S' \subsetneq S$:
  - Eq. (6):
    $$\tilde{f}_S = \hat{f}_S + \sum_{k=1}^{d} \sum_{V \subseteq S,\, |V| = k} (-1)^{d - k} \int_{\mathcal{X}_V} \hat{f}_S \, d\prod_{j \in V} \mu_j.$$
  - Eq. (7):
    $$\hat{f}_{S'} \leftarrow \hat{f}_{S'} - (-1)^{|S'|} \int_{\mathcal{X}_{S \setminus S'}} \hat{f}_S \, d\prod_{j \in S \setminus S'} \mu_j.$$
- **Note**: In exact inclusion–exclusion purification, the sign on $\int_{\mathcal{X}_V} \hat{f}_S \, d\mu_V$ is $(-1)^{|V|} = (-1)^k$ (independent of $|S| = d$). Since the $V = S \setminus S'$ term added to $\tilde{f}_S$ carries the factor $(-1)^{|S \setminus S'|}$, the corresponding absorption update into $\hat{f}_{S'}$ adds $-(-1)^{|S \setminus S'|} \int_{\mathcal{X}_{S \setminus S'}} \hat{f}_S \, d\mu_{S \setminus S'}$ so that $\tilde{f}_S + \sum_{S' \subsetneq S} a_{S, S'} = \hat{f}_S$ holds identically. When $d = |S|$ is even (in particular $d = 2$, the model order tested numerically in Appendix F), $(-1)^{d - k} = (-1)^k$ and $-(-1)^{|S'|} = -(-1)^{d - |S'|} = -(-1)^{|S \setminus S'|}$, so Eqs. (6)–(7) coincide with the exact operators (`purifyStep_eq_printed_of_even`, `absorbTerm_eq_printed_of_even` in [`PostProcessing.lean`](Papers/arxiv_2502_15215/PostProcessing.lean)). When $|S|$ is odd ($d = 1, 3, \dots$), $(-1)^{d - k} = -(-1)^k$ and $-(-1)^{|S'|} = +(-1)^{|S \setminus S'|}$, reversing the sign of every nonempty marginal correction (`purifyStep_add_printed_of_odd`, `absorbTerm_eq_neg_printed_of_odd`). Consequently, for odd $|S|$, integrating Eq. (6) along any coordinate $j \in S$ produces $2 \int_{\mathcal{X}_j} \hat{f}_S \, d\mu_j$ instead of $0$ (`odd_printedPurifyStep_setIntegral_eq_two_mul`).
- **Lean counterexamples**: Formalized on `[0, 1]^p` with uniform product probability measure (`unitDomain`, `unitMeasure`) in [`PostProcessing.lean`](Papers/arxiv_2502_15215/PostProcessing.lean):
  - `not_sumToZero_printedPurifyStep_d1`: for $d = p = 1$ and $f(x_0) = x_0$ (`counterexampleFun1`), `printedPurifyStep` evaluates to $x_0 + \frac{1}{2}$ (`printedPurifyStep_counterexampleFun1`), whose integral over $[0, 1]$ equals $1 \neq 0$; `printedAbsorbTerm_vs_absorbTerm_d1` shows Eq. (7) shifts the intercept by $-\frac{1}{2}$ rather than $+\frac{1}{2}$.
  - `not_sumToZero_printedPurifyStep_d3`: for $d = p = 3$ and $f(x_0, x_1, x_2) = x_0 x_1 x_2$ (`counterexampleFun3`), integrating `printedPurifyStep` along $x_0$ at $(x_1, x_2) = (1, 1)$ gives $1 \neq 0$, violating `SumToZero`; `printedAbsorbTerm_vs_absorbTerm_d3` shows Eq. (7) shifts the intercept by $-\frac{1}{8}$ rather than $+\frac{1}{8}$.
- **Amended formalization**: `purifyStep` (using $(-1)^{|V|}$) and `absorbTerm` (using $-(-1)^{|S \setminus S'|}$) are defined and verified in [`PostProcessing.lean`](Papers/arxiv_2502_15215/PostProcessing.lean), with `sumToZero_purifyStep`, `purifyStep_add_absorb_sum`, `postProcess_sumToZero`, and `postProcess_preserves_total` proved for all orders $d$ and dimensions $p$, along with direct verification on both counterexamples (`sumToZero_purifyStep_counterexampleFun1`, `sumToZero_purifyStep_counterexampleFun3`).

## Source & Attribution

- **Title**: *Tensor Product Neural Networks for Functional ANOVA Model*
- **Author(s)**: Seokhun Park, Insung Kong, Yongchan Choi, Chanmoo Park, Yongdai Kim
- **Copyright**: Copyright © 2025 Seokhun Park, Insung Kong, Yongchan Choi, Chanmoo Park, Yongdai Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15215 (`arXiv:2502.15215v5`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All theoretical results from Sections 2–3, Section 4.7, Appendix A, and the post-processing equations of Appendix F of `arXiv:2502.15215v5` are proved under standard Lean axioms inside `namespace Papers.arxiv_2502_15215`.
- **Domain assumptions in universal approximation**: In `Theorem 3.3` (`theorem_approx`) and `Corollary 3.4` (`corollary_approx`), feature domains are closed bounded intervals $\mathcal{X}_j = [a_j, b_j]$ ($a_j < b_j$) whose marginal probability measures $\mu_j$ admit measurable densities $\rho_j$ bounded above and below by $0 < p_{L,j} \le \rho_j(x) \le p_{U,j}$ on $[a_j, b_j]$, matching Section 2.1, Section 3.3, and Appendix A of the preprint. Theorem 3.3 is stated for nonempty component subsets $S$ (`1 ≤ S.card`), while the constant intercept $S = \emptyset$ is incorporated directly in Corollary 3.4 (`corollary_approx`).
- **Appendix F sign discrepancy**: Equations (6)–(7) of Appendix F match the exact inclusion–exclusion purification and absorption operators for even component orders (such as $d = 2$ used in Appendix F's experiments), but have opposite signs on odd-cardinality subsets ($d = 1, 3, \dots$). Both the exact repaired operators (`purifyStep`, `absorbTerm`) and Lean counterexamples on `[0, 1]^p` (`d = 1`, `d = 3`) are formalized in `PostProcessing.lean` and documented in `## Formalization Notes`.
- Experimental and benchmark sections (Sections 4–5 outside Section 4.7, Appendices B–E, Appendix G, and empirical tables/plots in Appendix F) report numerical experiments rather than mathematical theorems and are not formalized.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2502_15215/Defs.lean) | Sec. 2.2, 3.1, 3.2, 3.4, 4.7; App. E | `gaModel`, `SumToZero`, `marginalIntegral`, `AllMarginalIntegrable`, `tpnnEta`, `tpnnC`, `tpnnBasis1D`, `tpnnBasis`, `tpnnComponent`, `anovaTPNN`, `nbmTPNN`, `gamTPNN`, `sumToZero_tpnnComponent`, `sumToZero_nbmTPNN`, `abs_tpnnBasis_le`, `monotone_tpnnComponent1D_of_nonpos`, `antitone_tpnnComponent1D_of_nonneg` |
| [`Identifiability.lean`](Papers/arxiv_2502_15215/Identifiability.lean) | Sec. 3.1 (Prop. 3.1, Prop. 3.2) | `proposition_id_unique`, `proposition_id_unique_component`, `proposition_id_unique_gaModel`, `shapleyValue`, `sum_shapley_weights`, `proposition_anova_shap`, `shapleyValue_anovaTPNN`, `nonvacuous_shapleyValue_anovaTPNN` |
| [`DensityPartition.lean`](Papers/arxiv_2502_15215/DensityPartition.lean) | App. A.1 (Lemma A.1) | `quantilePartition`, `partitionCell`, `bumpBasis`, `sum_bumpBasis_eq_one`, `ecLowerConst`, `lemma_ec_upp_out`, `lemma_ec_upp_in`, `lemma_ec_upp`, `integral_bumpBasis_pos` |
| [`OneDimApproximation.lean`](Papers/arxiv_2502_15215/OneDimApproximation.lean) | App. A.1 (Lemma A.2) | `bumpCoeff`, `bumpApprox1D`, `oneDimErrorConst`, `oneDim_bump_error_bound`, `lemma_decomp`, `exists_tpnn_of_zero_expectation_bumpApprox1D`, `bumpDecompMatrix`, `bumpApprox1D_eq_sum_tpnn_linear`, `oneDim_tpnn_approx`, `singleton_tpnn_approx` |
| [`MultiDimBumpApprox.lean`](Papers/arxiv_2502_15215/MultiDimBumpApprox.lean) | App. A.2 ($f_{\mathcal{E}, S}$ bump approximation) | `multiBumpBasis`, `sum_multiBumpBasis_eq_one`, `integral_multiBumpBasis_pos`, `multiBumpCoeff`, `multiBumpApprox`, `multiDimErrorConst`, `multiDim_bump_error_bound`, `sum_multiBumpCoeff_mul_integral_eq_zero`, `sumToZero_multiBumpApprox` |
| [`UniversalApproximation.lean`](Papers/arxiv_2502_15215/UniversalApproximation.lean) | App. A.2 (Lemma A.3); Sec. 3.3 (Thm. 3.3, Cor. 3.4) | `multiDecompWeights`, `multiBumpApprox_eq_sum_tpnn_explicit`, `lemma_multi_decompose`, `theorem_approx`, `corollary_approx`, `nonvacuous_corollary_approx` |
| [`PostProcessing.lean`](Papers/arxiv_2502_15215/PostProcessing.lean) | App. F (post-processing, Eqs. (6)–(7)) | `purifyStep`, `absorbTerm`, `printedPurifyStep`, `printedAbsorbTerm`, `sumToZero_purifyStep`, `purifyStep_add_absorb_sum`, `postProcessComponents`, `postProcessIntercept`, `postProcess_sumToZero`, `postProcess_preserves_total`, `not_sumToZero_printedPurifyStep_d1`, `not_sumToZero_printedPurifyStep_d3` |
