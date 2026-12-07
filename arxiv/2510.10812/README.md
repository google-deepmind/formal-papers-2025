# Small Area Estimation of General Indicators in Off-Census Years (`arXiv:2510.10812v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source formalized: William Acero, Isabel Molina, and J. Miguel Marín, *"Small Area Estimation of
General Indicators in Off-Census Years"*, `arXiv:2510.10812v2` (`Survey_Methodology.tex`).

All numbered propositions (Propositions 1, 2, and 3) and their proofs in Appendix A hold as stated.
Two display equations in Sections 4 and 5 contain minor algebraic omissions that are documented
below alongside compiling counterexamples and amended statements on the paper's probability and
sampling carriers.

### 1. Finite-Population Correction Denominator in Equation (4.5)

- **Source location (`arXiv:2510.10812v2`)**: Section 4, `Survey_Methodology.tex`, lines 358–361,
  Eq. (4.5) (and plug-in estimator on line 365).
- **Statement in source**: Under simple random sampling without replacement (SRS) of size $n_d'$
  from an area of size $N_d$ and assuming normality for $\hat\delta_d^{SEB}$, the minimum sample
  size achieving relative error at most $\epsilon_0$ with probability $1 - \alpha$ is written as
  $$n_d^* = \frac{k_d N_d}{1 + k_d}, \qquad k_d = z_{\alpha/2}^2 \frac{cv_d^2}{\epsilon_0^2}.$$
- **Note**: Under SRS without replacement (`ProbabilityTheory.uniformSubsetMeasure U n'`),
  the relative design variance of $\hat\delta_d^{SEB}$ around $\hat\delta_d^{CEB}$ is
  $$\frac{\mathrm{Var}_{\mathrm{SRS}}(\hat\delta_d^{SEB})}{(\hat\delta_d^{CEB})^2}
    = \left(\frac{1}{n_d'} - \frac{1}{N_d}\right) cv_d^2.$$
  Solving $z_{\alpha/2}^2 (\frac{1}{n_d'} - \frac{1}{N_d}) cv_d^2 \le \epsilon_0^2$ for $n_d'$
  with $k_d = z_{\alpha/2}^2 cv_d^2 / \epsilon_0^2$ yields
  $$n_d' \ge \frac{k_d N_d}{N_d + k_d} = \frac{(k_d / N_d) N_d}{1 + k_d / N_d},$$
  whereas $\frac{k_d N_d}{1 + k_d}$ omits dividing $k_d$ by $N_d$ in the standard Valliant–Dever–
  Kreuter parameterization $k_d' = k_d / N_d$. Notably, the numerical analysis in Section 7, Table 2
  (lines 650–660) with $1 - \alpha = 0.95$ ($z_{0.025} = 1.96$),
  $cv_0 = 0.1$, and $\epsilon_0 = 0.03$ uses the amended threshold
  $\frac{k_d N_d}{N_d + k_d} \approx 42.68$ (separating $n_d' \le 42$ from $n_d' \ge 43$), whereas
  $\frac{k_d N_d}{1 + k_d} \approx 0.9776\,N_d$.
- **Lean counterexample and amended statements** (`Papers/arxiv_2510_10812/SampleSize.lean`):
  - Counterexample: `Papers.arxiv_2510_10812.srs_rel_margin_counterexample_paperRequiredSampleSize`
    exhibits a nonconstant population on `uniformSubsetMeasure (Fin 100) 50` with nonzero
    `censusEB`, `zCrit = 196 / 100 > 0`, and `ε₀ = 3 / 100 > 0` for which both the exact SRS
    relative-margin inequality and the Gaussian $1 - \alpha$ relative-error probability guarantee
    hold at $n' = 50$, while `50 < paperRequiredSampleSize 100 zCrit (popUnitCV unitEB) ε₀`.
  - Amended statements: `Papers.arxiv_2510_10812.srsRequiredSampleSize`,
    `Papers.arxiv_2510_10812.srs_rel_margin_le_iff_srsRequiredSampleSize_le`,
    `Papers.arxiv_2510_10812.srs_sqrt_rel_margin_le_iff_srsRequiredSampleSize_le`,
    `Papers.arxiv_2510_10812.gaussian_rel_error_prob_ge_of_srsRequiredSampleSize_le`, and
    `Papers.arxiv_2510_10812.srsRequiredSampleSize_benchmark_cutoff`.

### 2. Off-Diagonal Second Moment under the NER Model in Section 5

- **Source location (`arXiv:2510.10812v2`)**: Section 5, `Survey_Methodology.tex`, lines 473–476.
- **Statement in source**: Evaluating $E_{\mathbf{y}}[\hat V_{s'}(\bar Y_d' \mid \mathbf{y})]$
  under the Nested Error Regression model (Eq. (2.2)), line 475 writes
  $$E_{\mathbf{y}}[y_{di} y_{dj}]
    = \sigma_u^2 + \sigma_e^2 + \boldsymbol{\beta}^t \mathbf{x}_{di} \mathbf{x}_{dj}^t \boldsymbol{\beta},
    \qquad i, j \in s_d'.$$
- **Note**: Under the NER model (Eq. (2.2), $y_{di} =
  \mathbf{x}_{di}^t \boldsymbol{\beta} + u_d + e_{di}$ with mutually independent
  $u_d \sim N(0, \sigma_u^2)$ and $e_{di} \sim N(0, \sigma_e^2)$, $\sigma_u^2 > 0$,
  $\sigma_e^2 > 0$), the unit error variance $\sigma_e^2$ enters only on the diagonal $i = j$. For
  distinct units $i \neq j$, $\mathrm{Cov}(e_{di}, e_{dj}) = 0$, so
  $$E_{\mathbf{y}}[y_{di} y_{dj}]
    = \sigma_u^2 + \sigma_e^2 \mathbf{1}_{\{i = j\}}
      + (\mathbf{x}_{di}^t \boldsymbol{\beta})(\mathbf{x}_{dj}^t \boldsymbol{\beta}).$$
- **Lean counterexample and amended statements** (`Papers/arxiv_2510_10812/DesignVariance.lean`):
  - Counterexamples: `Papers.arxiv_2510_10812.ner_second_moment_off_diag_ne_paper_formula` and
    `Papers.arxiv_2510_10812.exists_nerProductMeasure_off_diag_counterexample` instantiate
    `IsAreaNERModel` and `IsAreaSample` on `nerProductMeasure N σuSq σeSq` for any $N \ge 2$,
    $\sigma_u^2 > 0$, and $\sigma_e^2 > 0$, showing that for distinct $i \neq j \in s'$,
    $E_{\mathbf{y}}[y_{di} y_{dj}] \neq \sigma_u^2 + \sigma_e^2 +
    (\mathbf{x}_{di}^t \boldsymbol{\beta})(\mathbf{x}_{dj}^t \boldsymbol{\beta})$.
  - Amended statements: `Papers.arxiv_2510_10812.ner_second_moment_diag`,
    `Papers.arxiv_2510_10812.ner_second_moment_off_diag`, and
    `Papers.arxiv_2510_10812.ner_second_moment_eq`.

## Source & Attribution

- **Title**: *Small Area Estimation of General Indicators in Off-Census Years*
- **Author(s)**: William Acero, Isabel Molina, J. Miguel Marín
- **Copyright**: Copyright © 2025 William Acero, Isabel Molina, J. Miguel Marín (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10812 (`arXiv:2510.10812v2`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, predictor constructions, propositions,
uncertainty decompositions, sample-size adequacy criteria, parametric bootstrap estimators, and
evaluation metrics of `arXiv:2510.10812v2` in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`), with no external megatheorems or unproved conjecture
hypotheses.

- **Formalized mathematical content**: All definitions, equations, and theoretical results in
  Sections 2–5 and Appendix A — including general two-level mixed models, Nested Error Regression
  (NER) models, logistic linear mixed models, general additive and Foster–Greer–Thorbecke (FGT)
  poverty indicators, Best / Empirical Best / Census Best / Census EB / outdated-census / Survey
  Best / Survey EB predictors, Propositions 1, 2, and 3 with their full proofs, SRS sample-size
  determination and estimator-level Kish design-effect adjustment, Horvitz–Thompson conditional
  covariance and variance estimators, analytical NER second-moment formulas, and the two-sample
  parametric bootstrap and Monte Carlo total MSE estimators with Strong Law of Large Numbers
  almost-sure convergence as $B \to \infty$ — together with the mathematical formulas in
  Sections 6–7 (direct expansion estimator, multiplicative census outdating perturbation, Monte
  Carlo relative bias / RRMSE / ARB metrics, and the numerical adequacy threshold of Table 2).
- **Heuristic remark & empirical sections**: The prose remark at the end of Section 5 (line 552)
  noting that the bootstrap total MSE estimators should be consistent as $B \to \infty$,
  $D \to \infty$, and $n_d' \to \infty$ simultaneously is an unproved heuristic remark in the
  source (the Monte Carlo strong-law limit as $B \to \infty$ is proved in `ParametricBootstrap`).
  The numerical Monte Carlo simulation tables and figures (Section 6 and Appendices B–C) and the
  empirical poverty-mapping data analysis on Colombian GEIH and ECV household microdata (Section 7
  and Appendix D) are empirical studies rather than mathematical theorems.

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| General survey-sampling background | `PaperLib.Statistics.SurveySampling.DesignCovariance` | Second-order inclusion probabilities `secondOrderInclusionProb`, Hájek self-normalized mean `hajekMeanEst`, exact Horvitz–Thompson design covariance/variance formulas, and design-unbiased Särndal–Swensson–Wretman estimators `horvitzThompsonCovEst`, `horvitzThompsonVarEst` |
| Sections 2–4 & Section 5, Eq. (5.1) | `Papers.arxiv_2510_10812.Model` | Area/sample averages, `IsTwoLevelModel`, `IsLogisticGLMM`, `IsAreaNERModel`, `IsNERModel`, `nerProductMeasure`, `areaAdditiveIndicator`, FGT indicators (`fgtIndicator`, `fgtPovertyRate`, `fgtPovertyGap`, `fgtTransformedUnit`), `bestPredictor` (`bestPredictor_ae_eq_condExp`, `bestPredictor_mse_le`), `empiricalBestPredictor`, `censusBestPredictor`, `censusEB`, `surveyBestPredictor`, `surveyEB` (`integral_surveyEB_eq_censusEB`), and NER linear predictors (`nerShrinkage`, `cbMeanPredictor`, `cboMeanPredictor`, `sbMeanPredictor`, `hajekCovariateMean`) |
| Sections 3 & 5, Propositions 1–3 & Appendix A | `Papers.arxiv_2510_10812.TotalMSE` | `modelPredBias`, `modelPredMSE`, `totalPredBias`, `totalPredMSE`, Proposition 1 (`cboMeanPredictor_bias_and_mse`, `cbMeanPredictor_mse_eq`), Proposition 2 (`sbMeanPredictor_totalBias_and_totalMSE`, `sbMeanPredictor_totalBias_eq_zero_of_selfWeighted`), Proposition 3 (`surveyEB_totalMSE_eq`, `condExp_snd_prod_ae_eq`), and joint NER + SRS witness `exists_joint_ner_srs_mse_witness` |
| Section 4, Eq. (4.5) & Section 7, Table 2 | `Papers.arxiv_2510_10812.SampleSize` | `popUnitVariance`, `popUnitCV`, `sampleUnitVariance`, `sampleUnitCV`, `srsSampleMeanVarEst`, `precisionFactor`, `paperRequiredSampleSize`, `srsRequiredSampleSize`, `sebDesignEffect`, `adjustedRequiredSampleSize`, `effectiveAuxSample`, SRS unbiasedness and benchmark identities (`sebDesignVarEst_uniformSubsetMeasure_eq_srsSampleMeanVarEst`, `integral_srsSampleMeanVarEst_uniformSubsetMeasure`, `sebDesignEffect_uniformSubsetMeasure_eq_one`), Gaussian coverage bounds (`srs_rel_margin_le_iff_srsRequiredSampleSize_le`, `gaussian_rel_error_prob_ge_of_srsRequiredSampleSize_le`), Table 2 threshold check (`srsRequiredSampleSize_benchmark_cutoff`), and counterexample `srs_rel_margin_counterexample_paperRequiredSampleSize` |
| Section 5, Proposition 3 / Eq. (5.3) & Eq. (5.4) | `Papers.arxiv_2510_10812.DesignVariance` | Conditional-expectation form of Proposition 3 (`surveyEB_totalMSE_eq_integral_condExp`), `totalMSEEstimator`, `sebDesignCovEst`, `sebDesignVarEst`, design unbiasedness (`integral_sebDesignCovEst_eq`, `integral_sebDesignVarEst_eq`, `integral_oracle_totalMSEEstimator_eq`), and NER second moments (`ner_second_moment_diag`, `ner_second_moment_off_diag`, `ner_second_moment_eq`, `ner_second_moment_off_diag_ne_paper_formula`) |
| Section 5, Eqs. (5.5)–(5.6) & Eqs. (5.8)–(5.10) | `Papers.arxiv_2510_10812.ParametricBootstrap` | Parametric bootstrap and Monte Carlo estimators (`pbMSENaive`, `pbMSECorrected`, `pbMSECorrectedPos`, `mcMSENaive`, `mcMSECorrected`, `mcMSECorrectedPos`), coupled two-sample NER bootstrap carrier (`nerBootstrapAreaMeasure`, `integral_mcMSECorrected_nerBootstrap_mean_eq`), and Strong Law of Large Numbers almost-sure convergence as $B \to \infty$ (`ae_tendsto_mcMSENaive`, `ae_tendsto_mcMSECorrected`, `ae_tendsto_mcMSECorrectedPos_of_ne_zero`, `ae_tendsto_mcMSECorrected_nerBootstrap_mean`) |
| Section 2, Eq. (2.1) & Section 6 | `Papers.arxiv_2510_10812.SimulationMetrics` | `directEstimator` (`integral_directEstimator_eq_indicator`), outdated-census perturbation (`outdatedCovariateVal`, `outdatedCovariateVec`), simulation metrics (`mcRelativeBias`, `mcRelativeRMSE`, `areaMeanARB`, `areaMeanRRMSE`), and multi-area model witnesses (`isNERModel_multiAreaNERMeasure`, `isTwoLevelModel_multiAreaNERMeasure`, `isLogisticGLMM_multiAreaLogisticMeasure`) |
