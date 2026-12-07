# Rao-Blackwellized E-Variables (`arXiv:2512.16759v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the paper *Rao-Blackwellized e-variables* by Dante de Roos, Ben Chugg, Peter Grünwald, and Aaditya Ramdas.

## Source & Attribution

- **Title**: *Rao-Blackwellized e-variables*
- **Author(s)**: Dante de Roos, Ben Chugg, Peter Grünwald, Aaditya Ramdas
- **Copyright**: Copyright © 2026 Dante de Roos, Ben Chugg, Peter Grünwald, Aaditya Ramdas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.16759 (`arXiv:2512.16759v2`); arXiv `math.ST` (updated `2026-10-19`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All seven core theorems, lemmas, and corollaries of `arXiv:2512.16759v2` (Theorems 1–2, Lemmas 1–2, and Corollaries 1–3), together with Examples 1–3, linear regression variance GRO(W) optimality (Section 3.2), permutation-based e-variables (Section 3.3), fixed-variance linear regression Schur-complement and uniform GRO optimality (Appendix B.2), and Pareto shape GROW optimality (Appendix B.3), are formalized inside `namespace Papers.arxiv_2512_16759` with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero conjecture axioms and zero external axiomatic pillars.

One source statement discrepancy in Appendix B.3 (`main.tex:373`, a missing $x_{(1)}^{-n(\alpha+1)}$ factor in the joint Pareto density factorization) is proved false by counterexample and given its sharp repair in [Formalization Notes](#formalization-notes); all downstream Pareto sufficiency, Malik distribution, and GROW optimality results hold on the corrected identity.

## Shared Upstream Foundations

This formalization builds directly on canonical types and theorems from `Mathlib`, `TauCeti`, and `PaperLib`, including:
- `PaperLib.Statistics.Sequential.EProcess` (`ProbabilityTheory.IsEVariable`, `IsEProcess`, `Filtration`, `IsStoppingTime`, `stoppedValue`)
- `PaperLib.Statistics.LinearModel.MultipleOLS` (`gramMatrix`, `multipleOlsEstimate`)
- `PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian` (`klDiv_multivariateGaussian_same_cov`)
- `PaperLib.Statistics.Resampling.PermutationTest` (`IsGroupInvariantLaw`, `isGroupInvariantLaw_domMulAct_pi`, `isGroupInvariantLaw_domMulAct_prefixLaw`)
- `TauCeti.Data.Fin.Tuple.OrderStatistic` (`TauCeti.orderStatistic`)
- `TauCeti.Probability.Exchangeability.Basic` (`ExchangeableAt`)
- `TauCeti.InformationTheory.KullbackLeibler.ChainRule` (`TauCeti.klDiv_prod_prod`)
- `TauCeti.Probability.Distributions.{Pareto,Gamma,Exponential,Gaussian,Cauchy}` and `Mathlib.Probability.Distributions.{Bernoulli,Cauchy,Gaussian.Real,Pareto,Gamma,Exponential}`

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2512_16759/Defs.lean) | Generalized `[0, ∞]` / `[-∞, ∞]` (conditional) expectations, concave utility extensions, `eRatio`, sufficiency (`IsSufficientSigmaField`, `IsSufficientStatistic`, `IsSufficientFiltration`), e-variables, e-processes, compound/asymptotic e-variables, GRO/GROW |
| [`CondExpCalculus.lean`](Papers/arxiv_2512_16759/CondExpCalculus.lean) | Monotone/dominated convergence, tower, linearity, pull-out, and `eRatio` conditional bounds for `nonnegCondExp` and `erealCondExp` |
| [`ConcaveUtility.lean`](Papers/arxiv_2512_16759/ConcaveUtility.lean) | Asymptotic trichotomy, continuity on `[0, ∞]`, local bounds, and log-utility comparison via `eRatio` |
| [`GeneralJensen.lean`](Papers/arxiv_2512_16759/GeneralJensen.lean) | General conditional and unconditional Jensen's inequality (Lemma 2, Appendix C) |
| [`RaoBlackwellEStats.lean`](Papers/arxiv_2512_16759/RaoBlackwellEStats.lean) | Rao-Blackwell theorems for e-variables (Theorem 1), log-utility well-definedness (Lemma 1), log-ratio theorem (Theorem 2), compound and asymptotic corollaries (Corollaries 1–2), and e-processes with locally dominated Neyman factorization (Corollary 3) |
| [`Examples.lean`](Papers/arxiv_2512_16759/Examples.lean) | Bernoulli naive e-variable & non-optimality (Example 1, Section 2.2), Gaussian vs. Cauchy counterexample (Examples 2–3, Section 2.3) |
| [`RegressionVarianceGRO.lean`](Papers/arxiv_2512_16759/RegressionVarianceGRO.lean) | GRO(W) e-variable for testing the variance in Gaussian linear regression, uniform GRO for `σ₀ ≤ σ₁`, GROW optimality for all `σ₀, σ₁ > 0`, and non-GRO when `σ₁ < σ₀` and `1 ≤ k` (Section 3.2) |
| [`RegressionGRO.lean`](Papers/arxiv_2512_16759/RegressionGRO.lean) | GRO, Schur-complement closed form (Eq. (9)), uniform GRO, and GROW e-variable for testing a constrained subset of coefficients in fixed-variance Gaussian linear regression (Appendix B.2) |
| [`ParetoSufficiency.lean`](Papers/arxiv_2512_16759/ParetoSufficiency.lean) | Pareto i.i.d. model, joint density factorization & Appendix B.3 (`main.tex:373`) counterexample/repair, sufficiency of `(X_{(1)}, ∑ᵢ log(Xᵢ / X_{(1)}))` |
| [`ParetoBayes.lean`](Papers/arxiv_2512_16759/ParetoBayes.lean) | Same-shape Gamma KL formula, general KL log-utility bound, and `Gamma(u, u)` Pareto Bayes marginals with `lim_{u ↓ 0} KL = 0` |
| [`ParetoGROW.lean`](Papers/arxiv_2512_16759/ParetoGROW.lean) | Malik's (1970) joint distribution `(X_{(1)}, ∑ᵢ log(Xᵢ / X_{(1)})) ~ Pareto(m, nα) ⊗ Gamma(n - 1, α)` |
| [`ParetoGROWOptimality.lean`](Papers/arxiv_2512_16759/ParetoGROWOptimality.lean) | Pareto candidate `E*`, finite KL / well-definedness, measurable sufficient-statistic lifting, and GROW optimality (Appendix B.3) |
| [`PermutationEVar.lean`](Papers/arxiv_2512_16759/PermutationEVar.lean) | Sufficiency of order statistics for permutation-invariant / i.i.d. / exchangeable laws, Rao-Blackwell improvement by permutation averaging, and essential permutation invariance of GRO e-variables (Section 3.3) |

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2512_16759`.

- **Markov level-$\alpha$ property (Section 1, `main.tex:69`)**: `IsExtendedEVariable.measure_one_div_le`.
- **Generalized expectation, conditional expectation, and extended ratio (Sections 2.1 & 2.3, `main.tex:80-87, 161`)**: `HasWellDefinedExpectation`, `erealExpectation`, `nonnegCondExp`, `erealCondExp`, `extendConcaveUtility`, `extendLogUtility`, `eRatio`.
- **General conditional and unconditional Jensen (Lemma 2, Appendix C)**: `condExp_extendConcaveUtility_le`, `erealExpectation_extendConcaveUtility_le`, `erealExpectation_extendLogUtility_le_zero`.
- **Rao-Blackwell theorem for e-variables (Theorem 1 & Remark 1, Section 2.2)**: `isNullEVariable_universalCondExp`, `isNullEVariable_universalCondExp_of_sigmaField`, `erealExpectation_extendConcaveUtility_le_universalCondExp`, `erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddAbove`, `erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddBelow` (and `_of_sigmaField` variants).
- **Bernoulli naive e-variable & non-optimality (Example 1, Section 2.2)**: `isSufficientStatistic_bernSum`, `isNullEVariable_bernNaiveEVar`, `nonnegCondExp_bernNaiveEVar_ae_eq`, `isNullEVariable_bernRBEVar`, `erealExpectation_extendConcaveUtility_bernNaiveEVar_lt_bernRBEVar`, `isGROEVariable_bernLikelihoodRatio`, `not_bernRBEVar_ae_eq_bernLikelihoodRatio`, `bernRBEVar_ne_bernLikelihoodRatio`.
- **Log-utility well-definedness via effective null (Lemma 1, Section 2.3 & Appendix D.1)**: `effectiveNull`, `hasWellDefinedExpectation_extendLogUtility_of_klDiv_lt_top`, `hasWellDefinedExpectation_extendLogUtility_of_inf_klDiv_lt_top`.
- **Gaussian vs. Cauchy counterexample (Examples 2–3, Section 2.3)**: `isSufficientStatistic_abs_cauchyEx`, `nonnegCondExp_abs_cauchyEx_ae_eq`, `isExtendedEVariable_cauchyNaiveEVar`, `cauchyRBEVar_ae_eq_nonnegCondExp`, `isExtendedEVariable_cauchyRBEVar`, `not_hasWellDefinedExpectation_extendLogUtility_cauchyNaiveEVar`, `hasWellDefinedExpectation_extendLogUtility_cauchyRBEVar`, `erealExpectation_extendLogUtility_cauchyRBEVar_eq_top`, `eRatio_cauchyNaiveEVar_cauchyRBEVar`, `extendLogUtility_eRatio_cauchy_le`, `erealExpectation_extendLogUtility_eRatio_cauchy_eq_bot`.
- **General log-utility Rao-Blackwell improvement (Theorem 2, Section 2.3 & Appendix D.2)**: `lintegral_eRatio_universalCondExp_le_one`, `erealExpectation_extendLogUtility_eRatio_le_zero` (and `_of_sigmaField` variants).
- **Linear regression variance GRO(W) (Section 3.2, `main.tex:185-225`)**: `varRegMeasure`, `varRegNull`, `varRegAlt`, `varRegBetaHat`, `varRegSigmaSqHat`, `varRegMLE`, `reducedVarRegBetaMeasure`, `reducedVarRegSigmaMeasure`, `reducedVarRegMeasure`, `chiSquaredMeasure_map_smul_eq_gammaMeasure`, `map_varRegMLE_varRegMeasure`, `isSufficientStatistic_varRegMLE`, `klDiv_varRegMeasure_lt_top`, `hasWellDefinedExpectation_extendLogUtility_varRegMeasure`, `exists_reduced_varReg_eVariable_of_nullEVariable`, `reducedVarRegGROWEVar`, `varRegGROWEVar`, `lintegral_reducedVarRegGROWEVar_eq_one`, `isNullEVariable_varRegGROWEVar`, `erealExpectation_extendLogUtility_varRegGROWEVar`, `isGROEVariable_varRegGROWEVar`, `isGROWEVariable_varRegGROWEVar`, `not_isGROEVariable_varRegGROWEVar_of_lt`.
- **Permutation-based e-variables (Section 3.3)**: `nonnegCondExp_orderStatistics_eq_permAverage`, `isSufficientStatistic_orderStatistics`, `isSufficientStatistic_orderStatistics_pi`, `isSufficientStatistic_orderStatistics_prefixLaw`, `isNullEVariable_permAverage`, `erealExpectation_extendConcaveUtility_le_permAverage`, `lintegral_eRatio_permAverage_le_one`, `erealExpectation_extendLogUtility_eRatio_permAverage_le_zero`, `permAverage_eq_self_of_permInvariant`, `ae_eq_of_isGROEVariable`, `permInvariant_of_isGROEVariable`, `permInvariant_of_isGROEVariable_of_klDiv_lt_top`, `permInvariant_of_isGROEVariable_pi`.
- **Compound and asymptotic e-variables (Corollaries 1–2, Appendices A.2–A.3)**: `isCompoundEVariable_universalCondExp`, `erealExpectation_extendConcaveUtility_le_compound`, `erealExpectation_sum_extendConcaveUtility_le_compound`, `erealExpectation_extendLogUtility_eRatio_le_zero_compound`, `isAsymptoticEVariable_universalCondExp`, `isUniformAsymptoticEVariable_universalCondExp`, `erealExpectation_extendConcaveUtility_le_asymptotic`, `erealExpectation_extendLogUtility_eRatio_le_zero_asymptotic`.
- **E-processes and locally dominated Neyman factorization (Corollary 3, Appendix A.4)**: `universalCondExpFiltration`, `stoppedExtendedValue_universalCondExp_ae_eq`, `isNullEProcess_universalCondExpFiltration`, `erealExpectation_extendConcaveUtility_stoppedExtendedValue_le`, `erealExpectation_extendLogUtility_eRatio_stoppedExtendedValue_le_zero`, `isSufficientSigmaField_of_factorization`, `statFiltration`, `isSufficientFiltration_of_locallyDominated`.
- **Fixed-variance linear regression GRO (Appendix B.2, `main.tex:340-368`)**: `map_regressionMLE_regressionMeasure`, `isSufficientStatistic_regressionMLE`, `exists_reduced_eVariable_of_nullEVariable`, `regressionProjNull_isMinOn_klDiv`, `isNullEVariable_reducedRegressionGROEVar`, `isNullEVariable_regressionGROEVar`, `isGROEVariable_reducedRegressionGROEVar`, `isGROEVariable_regressionGROEVar`, `gramBlock₀₀`, `gramBlock₀₁`, `gramBlock₁₁`, `gramSchur`, `regressionProjNull_eq_schur`, `reducedRegressionGROEVar_eq_schur`, `regressionGROEVar_eq_schur`, `reducedRegressionGROEVar_append_eq`, `regressionGROEVar_append_eq`, `isUniformGROEVariable_regressionGROEVar`, `isGROWEVariable_regressionGROEVar`.
- **Pareto GROW e-variable (Appendix B.3)**: `prod_paretoPDFReal_eq`, `pareto_density_unscaled_formula_ne` (counterexample to unscaled display), `isSufficientStatistic_pareto`, `map_paretoSufficientStat`, `klDiv_gammaMeasure`, `paretoBayesMarginal_eq_withDensity`, `tendsto_klDiv_paretoBayesMarginal`, `klDiv_paretoSampleMeasure_lt_top`, `hasWellDefinedExpectation_extendLogUtility_paretoSample`, `isNullEVariable_paretoGROWEVar`, `erealExpectation_extendLogUtility_paretoGROWEVar`, `paretoGROWEVar_isGROWEVariable`.

## Formalization Notes

- **Linear regression residual degrees of freedom (Section 3.2, `main.tex:194-224`)**: The reduced residual-variance law `Q_{σ²} = (σ² / n) χ²_{n - k} = Gamma((n - k)/2, n/(2 σ²))` requires `k < n` (`n - k > 0`) to be non-degenerate and admit a Lebesgue density `q_{σ²}`. Furthermore, the non-GRO theorem `not_isGROEVariable_varRegGROWEVar_of_lt` for `σ₁ < σ₀` states `1 ≤ k` explicitly (if `k = 0`, there are no nuisance coefficients `β ∈ ℝ⁰`, so `varRegGROWEVar` coincides with the exact likelihood ratio and remains GRO).
- **Bernoulli sample size (Example 1, Section 2.2, `main.tex:123, 129`)**: In Example 1, $P_\theta(S \notin \{0, n\}) = 1 - \theta^n - (1 - \theta)^n > 0$ and the remark that `bernRBEVar ≠ bernLikelihoodRatio` require $n \ge 2$ (for $n = 1$, $S = X_1$ so $G = E$, and choosing $\lambda = \log\frac{\theta_1(1-\theta_0)}{\theta_0(1-\theta_1)}$ recovers the likelihood ratio). The formalized theorems (`erealExpectation_extendConcaveUtility_bernNaiveEVar_lt_bernRBEVar`, `not_bernRBEVar_ae_eq_bernLikelihoodRatio`, `bernRBEVar_ne_bernLikelihoodRatio`) state `2 ≤ n` explicitly.
- **Pareto sample size (Appendix B.3, `main.tex:385-391`)**: Malik's `Gamma(n - 1, α)` factor has positive shape $(n : \mathbb{R}) - 1 > 0$ precisely when $n \ge 2$; `2 ≤ n` is stated explicitly alongside $n\alpha_1 > 1$.
- **Extended-real sums in Corollary 1 (Appendix A.2, `main.tex:274-277`)**: In `erealExpectation_sum_extendConcaveUtility_le_compound`, the summed concave utility inequality requires all active expectations to be well-defined and explicitly excludes mixed $+\infty$ and $-\infty$ summands on each side (`hno_mix_E`, `hno_mix_G`) so that the finite `EReal` sums are unambiguous.
- **Stopped-value convention in Corollary 3 (Appendix A.4, `main.tex:304-319`)**: For extended stopping times $\tau$ taking values in $\mathbb{N} \cup \{\infty\}$, `stoppedExtendedValue` is defined to equal `0` on the event $\{\tau = \infty\}$.
- **Codomain conventions**: Nonnegative random variables take values in `ℝ≥0∞ = [0, ∞]`, generalized expectations in `EReal = [-∞, ∞]`, and `eRatio` implements `0 / 0 = 0` and `∞ / ∞ = 1` cleanly (`eRatio_zero_zero`, `eRatio_top_top`).

Source checked: `main.tex` (*Rao-Blackwellized e-variables*, Dante de Roos, Ben Chugg, Peter Grünwald, Aaditya Ramdas, `arXiv:2512.16759v2`, arXiv `math.ST`, updated `2026-10-19`).

### 1. Missing `x_{(1)}^{-n(\alpha+1)}` factor in joint Pareto density (Appendix B.3, `main.tex:373`)

### Source statement

In Appendix B.3 (`main.tex:371-375`), the joint Lebesgue density $p_{m,\alpha}(x_1, \dots, x_n)$ of $n$ i.i.d. $\mathrm{Pareto}(m, \alpha)$ observations ($m \in (0, \infty)$, $\alpha > 0$) is written as

$$
\prod_{i=1}^n \frac{\alpha m^\alpha}{x_i^{\alpha+1}}\mathbf{1}\{x_i \ge m\}
= \alpha^n m^{n\alpha} \exp\Bigl(-(\alpha+1)\sum_{i=1}^n \log\frac{x_i}{x_{(1)}}\Bigr)\mathbf{1}\{x_{(1)} \ge m\},
$$

where $x_{(1)} := \min(x_1, \dots, x_n)$.

### Discrepancy and counterexample

Since $\log(x_i / x_{(1)}) = \log x_i - \log x_{(1)}$, expanding the exponential gives

$$
\exp\Bigl(-(\alpha+1)\sum_{i=1}^n \log\frac{x_i}{x_{(1)}}\Bigr)
= x_{(1)}^{n(\alpha+1)} \prod_{i=1}^n x_i^{-(\alpha+1)},
$$

so the right-hand side in `main.tex:373` omits the factor $x_{(1)}^{-n(\alpha+1)}$.

For instance, at $n = 2$, $m = 1$, $\alpha = 1$, and $x = (2, 2)$ (where $x_i \ge m$ for every $i$ and $x_{(1)} = 2$):
- left-hand side: $\prod_{i=1}^2 \frac{1 \cdot 1^1}{2^{1+1}} = \frac{1}{16}$,
- unscaled right-hand side in `main.tex:373`: $1^2 \cdot 1^2 \cdot \exp(0) = 1 \neq \frac{1}{16}$.

This counterexample is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in:
- `Papers.arxiv_2512_16759.pareto_density_unscaled_formula_ne` (`Papers/arxiv_2512_16759/ParetoSufficiency.lean`).

### Sharp repair and downstream impact

The exact factorization on $\{x \mid \forall i,\, m \le x_i\}$ is

$$
\prod_{i=1}^n \frac{\alpha m^\alpha}{x_i^{\alpha+1}}
= \alpha^n m^{n\alpha} \, x_{(1)}^{-n(\alpha+1)} \exp\Bigl(-(\alpha+1)\sum_{i=1}^n \log\frac{x_i}{x_{(1)}}\Bigr),
$$

proved in `Papers.arxiv_2512_16759.prod_paretoPDFReal_eq` (`Papers/arxiv_2512_16759/ParetoSufficiency.lean`). Because $x_{(1)}^{-n(\alpha+1)}$ depends only on the statistic $(x_{(1)}, \sum_{i=1}^n \log(x_i / x_{(1)}))$ and the parameters $(m, \alpha)$—with no unfactored dependence on individual $x_i$—the Neyman factorization argument for sufficiency of $(X_{(1)}, \sum_{i=1}^n \log(X_i / X_{(1)}))$ (`Papers.arxiv_2512_16759.isSufficientStatistic_pareto`) and all downstream results in `ParetoGROW.lean` and `ParetoGROWOptimality.lean` go through unchanged.
