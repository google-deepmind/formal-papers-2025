# Conditional Feature Importance revisited: Double Robustness, Efficiency and Inference

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Angel Reyero-Lobo, Pierre Neuvial, and Bertrand Thirion**, *Conditional Feature Importance revisited: Double Robustness, Efficiency and Inference*, compiled from `sobol-cfi_ICML26.tex` (`arXiv:2501.17520v5`).

## Source & Attribution

- **Title**: *Conditional Feature Importance revisited: Double Robustness, Efficiency and Inference*
- **Author(s)**: Angel Reyero-Lobo, Pierre Neuvial, Bertrand Thirion
- **Copyright**: Copyright © 2026 Angel Reyero-Lobo, Pierre Neuvial, Bertrand Thirion (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.17520 (`arXiv:2501.17520v5`, updated 2026-02-03); arXiv math.ST (2026); staged compiled source `sobol-cfi_ICML26.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

- **Mathematical scope**: Covers every compiled mathematical definition, structural assumption, algorithm, lemma, proposition, theorem, and explicit Total Sobol Index calculation across Sections 2–5 and Appendices B–K of `sobol-cfi_ICML26.tex` (`arXiv:2501.17520v5`), stated on canonical `EuclideanSpace ℝ ι`, `MeasureTheory` / `ProbabilityTheory` (`gaussianReal`, `multivariateGaussian`, `IndepFun`, `CondIndepFun`, `condDistrib`), `TauCeti` (`empiricalFiniteMeasure`, conditional Gaussian regression, Wishart / inverse-Wishart, 2-Wasserstein), and `PaperLib` (`sampleVariance`, multiple OLS, Pólya–Slutsky CLT, paired Sign and Wilcoxon randomization tests, `probTvDist`, and product total-variation bounds) carriers, alongside non-degenerate bivariate Gaussian and 5-dimensional AR(1) Toeplitz Gaussian witnesses.
- **Excluded empirical material**: The `scikit-learn` numerical benchmark simulations and timings in Section 6, Appendix D.2, and Appendix J are computational experiments rather than formal theorems and are out of scope; the theoretical calibration trade-off (`\label{subsec:exp-n-cal}` in Appendix J.2) and Scornet nonlinear AR(1) Toeplitz calculations (`\label{ex:LOCO-nonlin}` in Appendix K) are formalized in full.
- **Statement clarifications & sharp repairs**: Several statements in `sobol-cfi_ICML26.tex` require additional or corrected hypotheses/terms to hold as stated (such as joint convergence / sample-level relevance / boundedness in Theorem `\label{th:doubleRobust}`, `+ ψ_TSI` in Proposition `\label{prop:loco-bias}`, the `β^j` factor in Lemma `\label{lemma:LMX_without_j}`, OLS degrees-of-freedom/noise scaling in Appendix D.5.1, `√n / nCal(n) → 0` and uniform Lipschitzness of `mHat` or `L²` control along `cpiSample` in Theorem `\label{th:asymp_eff}`, Lipschitz/continuity regularity of `m` and `mHat` in Proposition `\label{prop:fix_n_cal}`, Chebyshev centering / Markov nonnegativity / exponent sign in Appendix G.1, the $n_\mathrm{test}$-fold product total-variation distance and independent conditional sampler in Theorem `\label{th:wcx_TV}`, and `α^2` factors in Example `\label{ex:LOCO-nonlin}`). Each case is proved in its sharp repaired form and accompanied by a concrete compiling counterexample documented in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper section / label (`sobol-cfi_ICML26.tex`) | Module | Key declarations |
| :--- | :--- | :--- |
| Sec. 2.1, Sec. 3.1, Sec. 3.2 | [`CoordOps.lean`](Papers/arxiv_2501_17520/CoordOps.lean) | `dropCoord`, `dropCoordCLM`, `updateCoord`, `reassembleCoord`, `cpiSample`, `coordSplitEquiv`, `coordSplitIsometry`, `coordSplitCLM` |
| Sec. 2.1, Sec. 2.2, App. B, Sec. 3.1, Sec. 3.2, Sec. 4 & 4.2 | [`Defs.lean`](Papers/arxiv_2501_17520/Defs.lean) | `totalSobolIndex`, `totalSobolIndex_sq_eq_integral_sq`, `locoEstimator`, `pfiEstimator`, `cpiEstimator`, `sobolCpiEstimator`, `sobolCpiCorrected`, `HasAdditiveInnovation`, `HasAdditiveNoise` |
| Sec. 3.1, Sec. 3.2, App. C.1, D.5 | [`GaussianCondReg.lean`](Papers/arxiv_2501_17520/GaussianCondReg.lean) | `gaussianCoordRegMean`, `gaussianCoordRegSlope`, `gaussianCoordCondVar`, `hasLaw_gaussianResidual`, `hasAdditiveInnovation_of_hasLaw_multivariateGaussian`, `bivariateGaussianCov`, `bivariateGaussianMeasure` |
| Sec. 3.1, Sec. 3.2 (lines 400–401), App. C.2, D.1, I | [`ConditionalSampling.lean`](Papers/arxiv_2501_17520/ConditionalSampling.lean) | `hasLaw_cpiSample_of_hasAdditiveInnovation`, `condIndepFun_cpiSample_of_indepFun`, `wassersteinEDist_two_cpiSample_le`, `tendsto_wassersteinEDist_two_cpiSample_zero`, `HasFunctionalCondEquivalence`, `condIndepFun_iff_exists_measurable_dropCoord`, `hasFunctionalCondEquivalence_of_hasAdditiveNoise` |
| Sec. 3.2, App. D.1, D.3, D.4 | [`DoubleRobustness.lean`](Papers/arxiv_2501_17520/DoubleRobustness.lean) | `IsAsymptoticallyRelevant`, `tendsto_integral_cpi_zero_of_tendstoInDistribution`, `tendsto_integral_cpiSample_zero_of_consistent_nu`, `ae_tendsto_generalCpiEstimator_zero_of_uniformContinuous`, `ae_tendsto_generalCpiEstimator_zero_of_continuous`, `integral_cpiEstimator_sq_eq_of_condIndepFun`, `integral_locoEstimator_sq_eq_totalSobolIndex_add`, counterexamples & witness |
| Sec. 3.2, App. D.5.2, I, K | [`LinearGaussianModel.lean`](Papers/arxiv_2501_17520/LinearGaussianModel.lean) | `covMatrixQuadForm_eq_integral_inner_sq`, `linearModel_dropCoord_of_mean`, `linearModel_dropCoord`, `totalSobolIndex_sq_gaussianLinearModel`, `totalSobolIndex_sq_gaussianLinearModel_zero`, `condIndepFun_gaussianLinearModel_iff_eq_zero`, witnesses & counterexample |
| Sec. 3.2, App. D.5.1, D.5.2 | [`LinearGaussianBias.lean`](Papers/arxiv_2501_17520/LinearGaussianBias.lean) | `integral_locoEstimator_gaussianLinearModel`, `integral_locoEstimator_of_indepFun`, `half_integral_cpiEstimator_gaussianLinearModel_of_null`, `integral_cpiEstimator_of_indepFun_of_null`, witnesses |
| Sec. 3.2, App. D.5.1, D.5.2 | [`GaussianOlsMoments.lean`](Papers/arxiv_2501_17520/GaussianOlsMoments.lean) | `sampleDesignMatrix`, `olsCoeffHat`, `ae_posDef_gramMatrix_of_gaussian`, `integral_gramMatrix_inv_of_gaussian`, `integral_olsError_mul_olsError`, `integral_covMatrixQuadForm_olsError` |
| Sec. 3.2, App. D.5.1, D.5.2 | [`LinearGaussianRates.lean`](Papers/arxiv_2501_17520/LinearGaussianRates.lean) | `integral_locoEstimator_ols_of_null`, `isBigO_integral_locoEstimator_ols_of_null`, `integral_cpiEstimator_ols_of_null`, `isBigO_integral_cpiEstimator_ols_of_null`, `loco_ols_bias_formula_discrepancy_witness`, `bivariateGaussian_ols_rates_witness` |
| Sec. 4, Sec. 4.2, App. F | [`SobolCpiCalibration.lean`](Papers/arxiv_2501_17520/SobolCpiCalibration.lean) | `integral_cpiSample_sub_mul_cpiSample_sub_eq_zero`, `integral_sobolCpi_population_sq_eq`, `integral_sobolCpi_corrected_population_eq`, `bivariateGaussian_witness_sobolCpi` |
| Sec. 4.2, App. F | [`SobolCpiConsistency.lean`](Papers/arxiv_2501_17520/SobolCpiConsistency.lean) | `tendsto_integral_sobolCpiEstimator_sq`, `tendsto_integral_sobolCpiCorrected`, `ae_tendsto_sobolCpiEstimator_and_corrected`, `ae_tendsto_sobolCpiEstimator_and_corrected_of_lipschitzWith`, `discontinuous_m_sobolCpi_counterexample`, `mHat_nonLipschitz_sobolCpi_counterexample` |
| Sec. 4.1, App. E | [`EfficiencyPlugInConditions.lean`](Papers/arxiv_2501_17520/EfficiencyPlugInConditions.lean) | `l2PredDist`, `SignedPerturbation`, `IsPerturbedMeasure`, `expectedLoss_eq_of_isPerturbedMeasure`, `lossDirGateauxDeriv`, `HasSecondOrderLossOptimality`, `HasUniformLossGateauxDiff`, `HasLipschitzRiskMinimizer`, `HasContinuousLossGateauxDeriv`, `HasQuarterRootRate`, `HasWeakInfluenceConsistency` |
| Sec. 4.1, App. E | [`EfficiencyPlugInRegularity.lean`](Papers/arxiv_2501_17520/EfficiencyPlugInRegularity.lean) | `hasWeakInfluenceConsistency_sq_of_tendsto_l4`, `integral_mul_sub_eq_zero_of_condExp`, `integral_sq_sub_eq_of_condExp`, `expectedLoss_sq_withDensity_sub_le`, `hasContinuousLossGateauxDeriv_sq_withDensity`, `hasLipschitzRiskMinimizer_sq_withDensity_of_condExp` |
| Sec. 4.1, App. E | [`EfficiencyPlugIn.lean`](Papers/arxiv_2501_17520/EfficiencyPlugIn.lean) | `meas_ge_avg_pi_le_div`, `tendsto_prob_zero_of_cond_tail`, `tendsto_prob_sqrt_empiricalLoss_sub_influence`, `hasDerivWithinAt_totalSobolIndex_submodel` |
| Sec. 4.1, App. E, App. J.2 | [`SobolCpiCalibrationRate.lean`](Papers/arxiv_2501_17520/SobolCpiCalibrationRate.lean) | `sobolCpiReducedPred`, `calTestSampleΩ`, `calTestSampleP`, `sobolCpiReducedPred_l2PredDist_le`, `sobolCpiReducedPred_term3_expectation_eq`, `hasQuarterRootRate_sobolCpiReducedPred`, `hasQuarterRootRate_sobolCpiReducedPred_of_lipschitzWith`, `hasWeakInfluenceConsistency_sq_affine_shift` |
| Sec. 4.1, App. E, App. J.2 | [`AsymptoticEfficiency.lean`](Papers/arxiv_2501_17520/AsymptoticEfficiency.lean) | `sobolCpi_asymptotic_linearity`, `sobolCpi_asymptotic_linearity_of_lipschitzWith`, `sobolCpi_tendstoInDistribution_gaussian`, `sobolCpi_nonparametric_efficiency`, `sobolCpi_nonparametric_efficiency_of_lipschitzWith`, `BoundedDensityClass`, `FactoringL2Class`, `quadraticLoss_regularity_of_condExp`, `fixed_nCal_not_asymptotically_unbiased_counterexample`, `quadraticLoss_gaussian_asymptoticEfficiency_witness` |
| Sec. 4.1, App. E | [`NonLipschitzCounterexample.lean`](Papers/arxiv_2501_17520/NonLipschitzCounterexample.lean) | `nlRad`, `nlJoint`, `nonLipschitz_mHat_not_asymptotically_linear_counterexample` |
| Sec. 5, App. H | [`InfluenceVariance.lean`](Papers/arxiv_2501_17520/InfluenceVariance.lean) | `expectedLoss`, `lossGateauxDeriv`, `tsiInfluenceFunction`, `TauCeti.Probability.empiricalFiniteMeasure`, `pluginInfluenceVar`, `ProbabilityTheory.sampleVariance`, `pluginInfluenceVar_eq_sampleVariance`, `pluginInfluenceVar_mse_eq_sampleVariance`, `pluginInfluenceVar_eq_variance_empiricalFiniteMeasure` |
| Sec. 5, App. G.1 | [`Inference.lean`](Papers/arxiv_2501_17520/Inference.lean) | `tendsto_typeI_error_chebyshev`, `tendsto_typeI_error_chebyshev_of_rpow`, `tendsto_typeI_error_markov_of_rpow`, `tendsto_typeI_error_markov_abs_of_rpow`, `tendsto_power_one_rpow_threshold`, `sobolCpi_test_power_consistency`, `sobolCpi_test_power_consistency_of_lipschitzWith`, `variance_scpi_empiricalMean_eq`, `gaussianReal_inference_witness`, counterexamples & witnesses |
| Sec. 5, App. G.2, App. G.3 | [`NonparametricTestTV.lean`](Papers/arxiv_2501_17520/NonparametricTestTV.lean) | `pairedLossDiff`, `algScpiWcxResidual`, `algScpiWcxSample`, `scpiSignOneSidedPValue`, `scpiSignTwoSidedPValue`, `scpiWilcoxonOneSidedPValue`, `scpiWilcoxonTwoSidedPValue`, `oracle_scpiSignOneSidedPValue_le`, `oracle_scpiWilcoxonOneSidedPValue_le`, `th_wcx_TV_of_hasLaw`, `th_wcx_TV_sum_of_hasLaw`, `th_wcx_TV_single`, `condDistrib_eq_of_condIndepFun`, `th_wcx_TV_condIndepFun` |
| Sec. 5 (`\label{th:wcx_TV}` line 654), App. G.3 | [`NonparametricTestTVCounterexample.lean`](Papers/arxiv_2501_17520/NonparametricTestTVCounterexample.lean) | `th_wcx_TV_single_observation_counterexample` |
| Sec. 5, App. G.3 | [`NonparametricTestTVWitness.lean`](Papers/arxiv_2501_17520/NonparametricTestTVWitness.lean) | `bivariateGaussian_wcx_TV_witness` |
| App. K, Sec. 6, App. J.2 | [`NonlinearToeplitzExample.lean`](Papers/arxiv_2501_17520/NonlinearToeplitzExample.lean) | `arOneToeplitzCov`, `arOneToeplitzCov_posDef`, `scornetNonlinearReg`, `totalSobolIndex_scornetNonlinearReg_zero`, `totalSobolIndex_scornetNonlinearReg_one`, `scornetNonlinearReg_errata_counterexamples` |

## Formalization Notes

This section records verified mathematical discrepancies and missing hypotheses observed while formalizing `sobol-cfi_ICML26.tex` (`arXiv:2501.17520v5`). Every entry cites the compiled `.tex` location, gives a compiling Lean counterexample on carriers satisfying the paper's stated assumptions, and identifies the repaired theorem in `Papers.arxiv_2501_17520`.

---

### 1. Double robustness hypotheses (`\label{th:doubleRobust}`, Section 3.2 lines 413–416 & Appendix D.1 lines 905–921)

- **Marginal vs. joint convergence in distribution (line 414 & line 913)**:
  The first clause of Theorem `\label{th:doubleRobust}` assumes only marginal convergence $\widetilde{X}'^{(j)} \overset{\mathcal{L}}{\to} \widetilde{X}^{(j)}$, whereas the Portmanteau step on line 913 requires joint convergence $(\widetilde{X}'^{(j)}, y) \overset{\mathcal{L}}{\to} (\widetilde{X}^{(j)}, y)$ of the pair entering $\ell(\widehat{m}(\widetilde{X}'^{(j)}), y)$.
  - **Counterexample**: [`marginal_sampler_convergence_cpi_counterexample`](Papers/arxiv_2501_17520/DoubleRobustness.lean) constructs a probability space on `bivariateGaussianMeasure` satisfying $X^0 \perp\!\!\!\perp y \mid X^{-0}$, additive innovation, exact marginal equality $\widetilde{X}'^{(0)}_r \overset{d}{=} X$ (hence $\widetilde{X}'^{(0)}_r \overset{\mathcal{L}}{\to} X$), continuous $\widehat{m}$, and bounded continuous $\ell(a, b) = \min((a-b)^2, 1)$, yet constant negative expected CPI $c < 0$.
  - **Repaired theorem**: `tendsto_integral_cpi_zero_of_tendstoInDistribution` (and `tendsto_integral_cpiSample_zero_of_consistent_nu`, which obtains the required joint convergence automatically from $\mathcal{W}_2(P'_j, P^\star_j) \to 0$ and conditional independence).

- **Continuity without uniform continuity or boundedness (line 415 & lines 915–920)**:
  The second clause assumes Assumption `\label{ass:asymp_relevance}` (pointwise differences $|\widehat{m}_n(x) - \widehat{m}_n(g_j(x, s))| \to 0$) and merely continuous $\ell$, while the proof at line 915 selects a single modulus $\delta$ across all $n$ for fixed test points $(x_i, y_i)$. When $\widehat{m}_n(x_i)$ diverges in $n$, mere continuity of $\ell$ (such as the quadratic loss $\ell(a, b) = (a-b)^2$) is insufficient.
  - **Counterexample**: [`unbounded_mHat_cpi_counterexample`](Papers/arxiv_2501_17520/DoubleRobustness.lean) takes $\widehat{m}_n(x) = n + \arctan(x_0)/(n + 1)$ on `bivariateGaussianMeasure` with $Y \sim \mathcal{N}(0,1)$ independent of $X$, satisfying Assumption `\label{ass:asymp_relevance}`, while the squared-loss CPI estimator converges to $\pi/2 \neq 0$ pointwise.
  - **Repaired theorems**: `ae_tendsto_generalCpiEstimator_zero_of_uniformContinuous` and `ae_tendsto_generalCpiEstimator_fixed_of_uniformContinuous` (assuming fiberwise uniform continuity in the prediction argument) and `ae_tendsto_generalCpiEstimator_zero_of_continuous` / `ae_tendsto_generalCpiEstimator_fixed_of_continuous` (assuming a.s. boundedness of $\widehat{m}_n(x_i)$ in $n$).

- **Fixed-`(x, s)` asymptotic relevance vs. varying conditional draws (line 415 & lines 915–920)**:
  Assumption `\label{ass:asymp_relevance}` (lines 404–406) requires $|\widehat{m}_n(x) - \widehat{m}_n(g_j(x, s))| \to 0$ at each fixed $(x, s)$, which suffices for fixed conditional draws (`ae_tendsto_generalCpiEstimator_fixed_of_uniformContinuous`, `ae_tendsto_generalCpiEstimator_fixed_of_continuous`), whereas when conditional draws $X'_n$ vary with $n$ sample-level convergence $\widehat{m}_n(X_i) - \widehat{m}_n(X'_{n,i}) \to 0$ is required.
  - **Counterexample**: [`asymp_relevance_varying_sampler_counterexample`](Papers/arxiv_2501_17520/DoubleRobustness.lean) constructs on `bivariateGaussianMeasure` with $X^0 \perp\!\!\!\perp y \mid X^{-0}$, bounded continuous $\ell(a, b) = \min((a-b)^2, 1)$, and uniformly bounded $|\widehat{m}_n(x)| \le 1$ satisfying `IsAsymptoticallyRelevant P 0 mHat` an $n$-varying conditional sampler `Xp n ω = updateCoord 0 (X ω) (1 / (n + 1))` with matching `dropCoord 0` coordinates for which the CPI estimator fails to converge to $0$ almost surely.
  - **Repaired theorems**: `ae_tendsto_generalCpiEstimator_zero_of_uniformContinuous` and `ae_tendsto_generalCpiEstimator_zero_of_continuous` (`DoubleRobustness.lean`).

---

### 2. Omitted TSI term in LOCO quadratic bias (`\label{prop:loco-bias}`, Section 3.2 lines 456–462 vs. Appendix D.4 line 1096)

- **Discrepancy**: Proposition `\label{prop:loco-bias}` (lines 456–462) omits the conditional null hypothesis $X^j \perp\!\!\!\perp y \mid X^{-j}$, yet writes
  $$\mathbb{E}[\widehat{\psi}_\mathrm{LOCO}^j \mid \mathcal{D}_\mathrm{train}] = \mathbb{E}[(m_{-j}(X^{-j}) - \widehat{m}_{-j}(X^{-j}))^2 - (m(X) - \widehat{m}(X))^2 \mid \mathcal{D}_\mathrm{train}],$$
  omitting $+\,\psi_\mathrm{TSI}(j, P_0)$ (which is correctly retained in the Appendix D.4 proof at line 1096).
- **Counterexample**: [`loco_bias_nonnull_counterexample`](Papers/arxiv_2501_17520/DoubleRobustness.lean) evaluates both sides on the correlated bivariate Gaussian linear model $y = 2X_0 + X_1 + \epsilon$ with exact oracle predictors $\widehat{m} = m$ and $\widehat{m}_{-0} = m_{-0}$, yielding $\mathbb{E}[\widehat{\psi}_\mathrm{LOCO}^0] = 3 \neq 0$.
- **Repaired theorems**: `integral_locoEstimator_sq_eq_totalSobolIndex_add` (`DoubleRobustness.lean`) and `integral_locoEstimator_gaussianLinearModel` (`LinearGaussianBias.lean`).

---

### 3. Conditional cross-term in LM CPI bias (`\label{prop:LM-CPI-bias}`, Appendix D.5.2 lines 1200–1243)

- **Clarification**: Proposition `\label{prop:LM-CPI-bias}` writes $\approx$ on line 1202, omitting the cross term $\widehat{\beta}_j \sum_i \Delta\beta_i \sum_l S_{i,l} \Delta\gamma_l$ derived in lines 1222–1231 (line 1229). Conditionally on fixed training realizations $(\widehat{\beta}, \widehat{\gamma})$, this term need not vanish; it vanishes in unconditional expectation when $\widehat{\beta}$ and $\widehat{\gamma}$ are independently estimated with unbiased $\widehat{\gamma}$.
- **Witness and exact identities**: `half_integral_cpiLossDiff_gaussianLinearModel_of_null` gives the exact conditional identity, [`bivariateGaussian_witness_cpiBias_nonzero_crossTerm`](Papers/arxiv_2501_17520/LinearGaussianBias.lean) exhibits a deterministic training realization with cross term $1/4 \neq 0$, and `integral_cpiEstimator_of_indepFun_of_null` proves exact vanishing of the cross term under independent training and unbiased $\widehat{\gamma}$.

---

### 4. Noise power and degrees of freedom in OLS LOCO proof (Appendix D.5.1 lines 1155–1189)

- **Discrepancy**: In the proof of the linear-decay OLS LOCO lemma (`\label{lemma:bias-LOCO-linear}`, lines 506–509 and 1155–1161), lines 1168–1186 normalize $A := \Sigma^{1/2}\Delta\beta / \sigma^2$ rather than $\Sigma^{1/2}\Delta\beta / \sigma$, introducing an extra $\sigma^2$ factor (yielding $\sigma^4$ instead of $\sigma^2$), and write the restricted inverse-Wishart degrees-of-freedom denominator as $n_\mathrm{train} - p - 2$ (line 1182) instead of $n_\mathrm{train} - (p - 1) - 1 = n_\mathrm{train} - p$. Consequently, line 1186 obtains $\sigma^4 \frac{-n_\mathrm{train} + 2p + 1}{(n_\mathrm{train} - p - 1)(n_\mathrm{train} - p - 2)}$ instead of the exact $-\sigma^2 \frac{n_\mathrm{train} - 1}{(n_\mathrm{train} - p)(n_\mathrm{train} - p - 1)}$ (the stated $O(1/n_\mathrm{train})$ rate at lines 506–509 and 1155–1161 still holds).
- **Witness**: [`loco_ols_bias_formula_discrepancy_witness`](Papers/arxiv_2501_17520/LinearGaussianRates.lean) checks $p = 2, \sigma^2 = 2, n_\mathrm{train} = 5$, where line 1186 evaluates to $0$ while the true expectation is $-4/3$.
- **Repaired theorems**: `integral_locoEstimator_ols_of_null` and `isBigO_integral_locoEstimator_ols_of_null` (`LinearGaussianRates.lean`).

---

### 5. Missing $\beta^j$ factor in Gaussian linear marginalization (`\label{lemma:LMX_without_j}`, Appendix I lines 1517–1529)

- **Discrepancy**: In the proof of Lemma `\label{lemma:LMX_without_j}`, expanding $X^{-j}\beta_{-j} + (X^j - \nu_{-j}(X^{-j}) + \nu_{-j}(X^{-j}))\beta^j + \epsilon$ drops the factor $\beta^j$ on $\nu_{-j}(X^{-j})$ at line 1526 and writes $\beta' = \beta_{-j} + \gamma_{-j}$ (assuming $\mu = 0$) on line 1528 instead of $\beta' = \beta_{-j} + \beta^j\gamma_{-j}$ (with intercept $\beta^j(\mu_j - \mu_{-j}^\top \gamma_{-j})$ when $\mu \neq 0$).
- **Counterexample**: [`bivariateGaussian_counterexample_linearModel_dropCoord_unscaled`](Papers/arxiv_2501_17520/LinearGaussianModel.lean) shows on `bivariateGaussianMeasure` with $\beta = (2, 1)$ that $\mathbb{E}[Y \mid X^{-0}] \neq X^{-0}(\beta_{-0} + \gamma_{-0})$.
- **Repaired theorems**: `linearModel_dropCoord_of_mean` and `linearModel_dropCoord` (`LinearGaussianModel.lean`).

---

### 6. Continuity regularity of $m$ and $\widehat{m}$ in fixed-$n_\mathrm{cal}$ Sobol-CPI consistency (`\label{prop:fix_n_cal}`, Section 4.2 lines 581–582 & Appendix F lines 1329–1372)

- **Discrepancy**: Proposition `\label{prop:fix_n_cal}` claims convergence of $\widehat{\psi}_\mathrm{SCPI}^j$ to $(1 + 1/n_\mathrm{cal})\psi_\mathrm{TSI}(j, P_0)$ assuming only consistency of $\widehat{m}$ and $\widehat{\nu}_{-j}$ (and cites `\ref{ass:generalAssumpCondSampl}` as "additive noise", whereas the population fixed-$n_\mathrm{cal}$ identity requires only additive innovation and $Y \in L^2(P)$). Without continuity or Lipschitz regularity of $m$ and uniform Lipschitz control (or $L^2$ stability along perturbed draws) of $\widehat{m}$, $L^2$-consistency of $\widehat{\nu}_{-j}$ alone does not imply $L^2$-convergence of $\widehat{m}_r(\widetilde{X}'^{(j)})$ to $m(\widetilde{X}^{(j)})$.
- **Counterexamples**:
  - [`discontinuous_m_sobolCpi_counterexample`](Papers/arxiv_2501_17520/SobolCpiConsistency.lean) takes a non-degenerate independent covariate law (`Cov = I₂` with $X_0 \sim \mathrm{Rad}(\{\pm 1\})$ independent of $X_1 \sim \mathcal{N}(0, 1)$, neither coordinate a function of the other), discontinuous $m(x) = \mathbf{1}_{|x_0| = 1}$, $Y = 1$, exact $\widehat{m}_r = m$, and $L^2$-consistent $\widehat{\nu}_r(u) = u_1 / (r + 2)$: for $n_\mathrm{cal} = 1$, the expected Sobol-CPI estimate equals $1$ for every $r$, while $(1 + 1/1)\psi_\mathrm{TSI} = 0$.
  - [`mHat_nonLipschitz_sobolCpi_counterexample`](Papers/arxiv_2501_17520/SobolCpiConsistency.lean) takes the same non-degenerate independent covariate law (`Cov = I₂` with Rademacher $X_0$ and Gaussian $X_1$), constant `0`-Lipschitz $m(x) = 1$, $Y = 1$, continuous $(r + 2)^2$-Lipschitz estimators $\widehat{m}_r$ satisfying $\widehat{m}_r(X) = m(X)$ everywhere, and $L^2$-consistent $\widehat{\nu}_r(u) = u_1 / (r + 2)$: for $n_\mathrm{cal} = 1$, the expected Sobol-CPI estimate converges to $1$ while $(1 + 1/1)\psi_\mathrm{TSI} = 0$.
- **Repaired theorems**: `tendsto_integral_sobolCpiEstimator_sq`, `tendsto_integral_sobolCpiCorrected`, `ae_tendsto_sobolCpiEstimator_and_corrected`, and `ae_tendsto_sobolCpiEstimator_and_corrected_of_lipschitzWith` (`SobolCpiConsistency.lean`).

---

### 7. Calibration growth hypothesis $\sqrt{n}/n_\mathrm{cal}(n) \to 0$, uniform $\widehat{m}$ regularity, and proof typos (`\label{th:asymp_eff}`, Section 4.1 lines 562–564, Appendix E lines 1306–1327 & Appendix J.2 line 1612)

- **Missing calibration-growth and $\widehat{m}$ regularity hypotheses**: Theorem `\label{th:asymp_eff}` (lines 562–564) and Appendix E (lines 1306–1308) state nonparametric efficiency under Lipschitz $m$ and A1–A4, B1–B3 without stating that $n_\mathrm{cal}(n) \to \infty$ with $\sqrt{n}/n_\mathrm{cal}(n) \to 0$ (used at line 1319 via the CLT rate $n_\mathrm{cal}^{-1/2} = o(n^{-1/4})$ and discussed in Appendix J.2 line 1612). In addition, Appendix E line 1320 writes $m$ in place of $\widehat{m}$ on the LHS, line 1322 writes $m(\widetilde{X}_l^{(j)'}) - m(\widetilde{X}_l^{(j)'})$ and $\|\widetilde{X}_l^{(j)'} - \widetilde{X}_l^{(j)'}\|$, line 1324 writes $-$ in place of $+$ between the $\widehat{\nu}_{-j} - \nu_{-j}$ norms, and uniform control of $\widehat{m}(\widetilde{X}'^{(j)}) - m(\widetilde{X}'^{(j)})$ at lines 1315–1327 uses uniform Lipschitz regularity of $\widehat{m}$ (or explicit $L^2$ control of $\widehat{m} - m$ along `cpiSample`), not merely Lipschitzness of $m$.
- **Counterexamples**:
  - [`fixed_nCal_not_asymptotically_unbiased_counterexample`](Papers/arxiv_2501_17520/AsymptoticEfficiency.lean) shows on the non-degenerate bivariate Gaussian linear model ($\beta = (2, 1)$, quadratic loss, $n_\mathrm{cal} = 1$, oracle $\widehat{m} = m, \widehat{\nu} = \nu$) that all assumptions A1–A4 and B1–B3 hold with $\psi_\mathrm{TSI} = 3 > 0$, yet $\mathbb{E}[\widehat{\psi}_\mathrm{SCPI}] = 6$ for every $n \ge 1$ and asymptotic linearity fails.
  - [`nonLipschitz_mHat_not_asymptotically_linear_counterexample`](Papers/arxiv_2501_17520/NonLipschitzCounterexample.lean) shows on an independent Rademacher–Gaussian product law ($X_0 \sim \mathrm{Rad}(\{\pm 1\})$, $X_1 \sim \mathcal{N}(0, 1)$, $Y \sim \mathcal{N}(0, 1)$, $m = m_{-0} = 0$, $n_\mathrm{cal}(n) = (n+1)^2$ so $\sqrt{n}/n_\mathrm{cal}(n) \to 0$) that `0`-Lipschitzness of $m$, all assumptions A1–A4, and B1–B3 hold, yet with non-uniformly Lipschitz $\widehat{m}_n$ vanishing a.s. on $X$, $\sqrt{n}\,\widehat{\psi}_\mathrm{SCPI}$ exceeds $1$ with probability $\ge 3/8$ for all large $n$ and asymptotic linearity fails.
- **Repaired theorems**: `hasQuarterRootRate_sobolCpiReducedPred` / `hasQuarterRootRate_sobolCpiReducedPred_of_lipschitzWith` (`SobolCpiCalibrationRate.lean`), `sobolCpi_asymptotic_linearity` / `sobolCpi_asymptotic_linearity_of_lipschitzWith`, `sobolCpi_tendstoInDistribution_gaussian`, and `sobolCpi_nonparametric_efficiency` / `sobolCpi_nonparametric_efficiency_of_lipschitzWith` (`AsymptoticEfficiency.lean`).

---

### 8. Chebyshev centering, Markov nonnegativity, and exponent sign in variance-corrected inference (Section 5 line 634 & Appendix G.1 `\label{app:inf_lin}`, lines 1376–1401)

- **Uncentered Chebyshev bound (line 1379)**: Line 1379 states $\mathbb{P}_{\mathcal{H}_0}(\widehat{\psi} \ge z_\alpha \mathrm{se}_n + c/\sqrt{n}) \le \mathbb{V}(\widehat{\psi}) / (z_\alpha \mathrm{se}_n + c/\sqrt{n})^2 \to 0$ using only $\mathbb{V}(\widehat{\psi}) = O(n^{-\gamma})$ ($\gamma > 1$), omitting centering by $\mathbb{E}[\widehat{\psi}]$ (requiring $\sqrt{n}\max(\mathbb{E}[\widehat{\psi}_n], 0) \to 0$).
  - **Counterexamples**: [`exists_typeI_error_chebyshev_counterexample_of_pos_mean`](Papers/arxiv_2501_17520/Inference.lean) (deterministic bias $2c/\sqrt{n}$) and [`not_tendsto_typeI_error_chebyshev_gaussianReal_of_pos_bias`](Papers/arxiv_2501_17520/Inference.lean) (on `gaussianReal 0 1` with $\mathbb{V}(\psi_n) \le 1/n^2$ and rejection probability failing to tend to $0$).
- **Signed statistic in Markov bound (line 1385)**: Line 1385 applies Markov's inequality directly to $\widehat{\psi}$ without assuming $\widehat{\psi} \ge 0$ a.s.
  - **Counterexample**: [`not_measureReal_ge_le_integral_div_of_neg_val`](Papers/arxiv_2501_17520/Inference.lean) on the symmetric two-point empirical measure on $\{-2, 2\}$.
- **Exponent typo (line 1388)**: Line 1388 writes the modified threshold as $c/n^{-\gamma}$ (diverging as $c n^\gamma$) instead of $c/n^{\gamma}$ (as in Section 5 line 634). Under $c/n^{-\gamma}$ with $\gamma > 0$, test power fails to tend to $1$ ([`not_tendsto_power_one_of_neg_rpow_threshold`](Papers/arxiv_2501_17520/Inference.lean)).
- **Repaired theorems**: `tendsto_typeI_error_chebyshev`, `tendsto_typeI_error_chebyshev_of_rpow`, `tendsto_typeI_error_markov_of_rpow`, `tendsto_typeI_error_markov_abs_of_rpow`, and `tendsto_power_one_rpow_threshold` (`Inference.lean`).

---

### 9. Product vs. single-observation total-variation distance in Theorem 5.1 (`\label{th:wcx_TV}`, Section 5 lines 652–656 vs. Appendix G.2–G.3 lines 1407–1462)

- **Single-observation vs. $n_\mathrm{test}$-fold product TV distance (line 654 vs. lines 1444–1446 & 1461)**:
  Theorem 5.1 (line 654) writes a single-observation $d_\mathrm{TV}(P'_j(\cdot \mid X^{-j}), P^\star_j(\cdot \mid X^{-j}))$ on the RHS of
  $$\mathbb{P}_{\mathcal{H}_0}(p' \le \alpha \mid \{X_i^{-j}, y_i\}_i^{n_\mathrm{test}}, \mathcal{D}_\mathrm{train}) \le \alpha + d_\mathrm{TV}(P'_j(\cdot \mid X^{-j}), P^\star_j(\cdot \mid X^{-j})),$$
  whereas Appendix G.3 (lines 1444–1446 and 1460–1461) derives the $n_\mathrm{test}$-fold product total-variation bound $\alpha + d_\mathrm{TV}(P'^{n_\mathrm{test}}_j, P^{\star n_\mathrm{test}}_j)$ (or $\alpha + \min(1, \sum_{i=1}^{n_\mathrm{test}} d_\mathrm{TV}(P'_j(\cdot \mid X_i^{-j}), P^\star_j(\cdot \mid X_i^{-j})))$ when the conditioning covariates $\{X_i^{-j}\}$ vary), and uses an estimated conditional sampler drawn independently of the test observations and $\widehat{m}$-training set (line 1448, whereas Algorithm `\label{alg:SCPI_wcx}` lines 1413–1420 fits $\widehat{\nu}_j$ and permutes residuals on the test data).
  - **Counterexample**: [`th_wcx_TV_single_observation_counterexample`](Papers/arxiv_2501_17520/NonparametricTestTVCounterexample.lean) exhibits a non-degenerate null model on `EuclideanSpace ℝ (Fin 2) × ℝ` ($X^0 \in \{\pm 1\}$ fair Rademacher, $X^1 \sim \mathcal{N}(0, 1)$, $Y \sim \mathcal{N}(0, 1)$ independent so $X^0 \perp\!\!\!\perp Y \mid X^1$), quadratic loss $\ell(a, b) = (a - b)^2$, $\widehat{m}(x) = x_0$, conditioned test responses $y_i = -2$, and independent conditional sampler $P'_0 = \frac{3}{8}\delta_{-1} + \frac{5}{8}\delta_1$ ($d_\mathrm{TV}(P'_0, P^\star_0) = 1/8$), where for all large $n_\mathrm{test}$ the rejection probability of both the paired Sign test and the paired Wilcoxon signed-rank test at level $\alpha = 1/2$ exceeds $3/4 > 5/8 = \alpha + d_\mathrm{TV}(P'_0, P^\star_0)$.
  - **Repaired theorems**: `th_wcx_TV_of_hasLaw`, `th_wcx_TV_sum_of_hasLaw`, `th_wcx_TV_single` ($n_\mathrm{test} = 1$), and `th_wcx_TV_condIndepFun` (`NonparametricTestTV.lean`; witness in `NonparametricTestTVWitness.lean`).

---

### 10. Missing $\alpha^2$ factors in the Scornet nonlinear AR(1) Toeplitz example (`\label{ex:LOCO-nonlin}`, Appendix K lines 1983–2010)

- **Discrepancy**: For $y = \alpha X^0 X^1 \mathbb{I}_{X^2 > 0} + \beta X^3 X^4 \mathbb{I}_{X^2 < 0}$ with $X \sim \mathcal{N}(0, \Sigma)$ and $\Sigma_{i,j} = \rho^{|i-j|}$:
  - Line 2008 writes $\psi_\mathrm{TSI}(0, P_0) = (1 - \rho^2)/2$, omitting the $\alpha^2$ factor present at line 2001 (the exact value is $\frac{\alpha^2}{2}(1 - \rho^2)$).
  - Line 2009 writes $\psi_\mathrm{TSI}(1, P_0) = \frac{\rho^2}{2}(1 - \Sigma_{1,-1}\Sigma_{-1,-1}^{-1}\Sigma_{-1,1})$, replacing $\alpha^2$ by $\rho^2$ (the exact value is $\frac{\alpha^2}{2} \cdot \frac{1 - \rho^2}{1 + \rho^2}$).
- **Counterexample**: [`scornetNonlinearReg_errata_counterexamples`](Papers/arxiv_2501_17520/NonlinearToeplitzExample.lean) verifies both discrepancies on $\mathbb{R}^5$ with $\rho = 1/2$ (`α = 2, β = 1` at coordinate $0$ gives $3/2 \neq 3/8$; `α = 1, β = 2` at coordinate $1$ gives $3/10 \neq 3/40$).
- **Repaired theorems**: `totalSobolIndex_scornetNonlinearReg_zero` and `totalSobolIndex_scornetNonlinearReg_one` (`NonlinearToeplitzExample.lean`).
