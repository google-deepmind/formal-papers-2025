# Extending the Accelerated Failure Conditionals Model to Location-Scale Families (`arXiv:2511.17463v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, identities, inequalities, covariance theorems, Weibull location-scale models, joint densities, log-likelihoods, Metropolis-Hastings reversibility, and method of moment estimators in Jared N. Lakhani (`arXiv:2511.17463v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

## Source & Attribution

- **Title**: *Extending the Accelerated Failure Conditionals Model to Location-Scale Families*
- **Author(s)**: Jared N. Lakhani
- **Copyright**: Copyright © 2025 Jared N. Lakhani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17463 (`arXiv:2511.17463v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This note accompanies an AI-generated Lean 4 formalization adapted from `arXiv:2511.17463v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

### Note

1. **Marginal family name in Section 2.2 (Weibull-Gumbel)** (`main.tex`, line 279):
   - **Compiled statement**: Immediately after writing the marginal density $f_Y(y) = \frac{1}{\beta} e^{-(e^{-(y-\mu(0))/\beta} + (y-\mu(0))/\beta)}$ for $y \in \mathbb{R}$, the manuscript states *"and hence $Y \sim \mathrm{Logistic}(\mu(0), \beta)$"*.
   - **Discrepancy & counterexample**: Under the standing assumptions ($\beta > 0$, $\mu(0) \in \mathbb{R}$), the distribution with density $f_Y$ is $\mathrm{Gumbel}(\mu(0), \beta)$ (as used in `main.tex`, line 294), not $\mathrm{Logistic}(\mu(0), \beta)$. Theorem `erratum_gumbel_not_logistic` in [`LikelihoodAndEstimation.lean`](Papers/arxiv_2511_17463/LikelihoodAndEstimation.lean) proves `TauCeti.Probability.gumbelMeasure 0 1 ≠ TauCeti.Probability.logisticMeasure 0 1` by evaluating both survival functions at $y = 0$ ($1 - e^{-1} \ne 1/2$). Theorems `survivalFun_gumbelMeasure_eq` and `gumbelMeasure_mean_and_variance` in [`WeibullModels.lean`](Papers/arxiv_2511_17463/WeibullModels.lean) formalize the Gumbel marginal `TauCeti.Probability.gumbelMeasure γ β`.

2. **First-coordinate sample variance formula in Appendix D** (`main.tex`, line 1201):
   - **Compiled statement**: In the display defining the sample moments for $(x_{1i}, x_{2i})_{i=1}^n$, the manuscript writes $S_1 = \frac{1}{n}\sum_{i=1}^n (x_{2i} - M_2)^2$, duplicating the formula for $S_2$ in line 1202 rather than summing $(x_{1i} - M_1)^2$ as required to match $\mathrm{Var}(X)$ in line 1206.
   - **Discrepancy & counterexample**: Theorem `erratum_sampleVar1_counterexample` in [`LikelihoodAndEstimation.lean`](Papers/arxiv_2511_17463/LikelihoodAndEstimation.lean) evaluates the corrected first-coordinate sample variance `sampleVar1` ($S_1 = \frac{1}{n}\sum_{i=1}^n (x_{1i} - M_1)^2$) and second-coordinate sample variance `sampleVar2` ($S_2 = \frac{1}{n}\sum_{i=1}^n (x_{2i} - M_2)^2$) on the two-point sample $x_1 = (1, 1)$, $x_2 = (0, 2)$ (satisfying the standing assumption $M_1 = 1 > 0$, $M_2 = 1 > 0$ of line 1196), proving `sampleVar1 x₁ = 0` while `sampleVar2 x₂ = 1`, so `sampleVar1 x₁ ≠ sampleVar2 x₂`.

## Formalization Scope & Structure

All declarations live inside `namespace Papers.arxiv_2511_17463` and build directly on canonical `Mathlib`, `TauCeti` (`weibullMeasure`, `logisticMeasure`, `gumbelMeasure`, `laplaceMeasure`, `cauchyMeasure`, `gaussianReal`, `erf`, `erfc`), and `PaperLib` (`survivalFun`, `hazardRate`) carriers (with correlations proved via closed-form ratios `weibull*Corr_eq_ratio`). All mathematical definitions, propositions, and theorems in Sections 1–2 and Appendices A–D are formalized; the empirical Monte Carlo simulation tables in Section 3 (Tables 1–4) and the VIX/Nasdaq-100 dataset summary in Section 4 (Table 5) are numerical/empirical evaluations and are not claimed as formal theorems (except for the benchmark parameter admissibility witness `sim_params_valid`).

1. **[`GeneralModel.lean`](Papers/arxiv_2511_17463/GeneralModel.lean)** — Section 1 (`Introduction`):
   - Conditional and joint survival functions (`afcCondSurvival`, `afcJointSurvival`), right-hand limit at `x → 0⁺` recovering the marginal survival and density of `Y` (`tendsto_afcJointSurvival_nhdsGT_zero`, `hasDerivAt_afcMarginalSurvivalY`), and the mixed partial derivative identity (`hasDerivAt_afcJointSurvival_xy`).
   - Necessary and sufficient non-negativity conditions on `β'(x)` in the fixed-location case `μ'(x) = 0` (`afcScaleQuotient`, `afc_fixedLocation_mixedDeriv_nonneg_iff`) and on `μ'(x)` in the constant-scale case `β'(x) = 0` (`afcLocationQuotient`, `afc_constScale_mixedDeriv_nonneg_iff`, `afc_constScale_sSup_le_and_le_sInf`).
   - Extremal location functions `μ⁺(x)` and `μ⁻(x)` (`afcExtremalLocation`), their derivatives, monotonicity, and right-hand limits at `0⁺`, together with the dependence-scaling parameterization `μ(x) = γ - c β log F̄₀(τ x)` (`afcScaledLocation`) and equivalence of derivative admissibility with `0 ≤ r(x, τ) ≤ 1` (`afcHazardRatio`, `afcScaledLocation_bounds_iff_hazardRatio`, `afcScaledLocation_neg_bounds_iff_hazardRatio`, `afcScaledLocation_zero_tau`).

2. **[`GeneralTheorems.lean`](Papers/arxiv_2511_17463/GeneralTheorems.lean)** — Appendix A:
   - **Hoeffding's covariance identity** (`integrable_hoeffding_kernel`, `hoeffding_covariance_nonneg_real`, `hoeffding_covariance_nonneg_real_swap`) via Fubini/Tonelli on product spaces.
   - **Theorem 1** (`afc_covariance_eq_zero_of_symmetric`): zero covariance when location `μ` is constant and `F̄₁` is symmetric about `0`.
   - **Theorem 2** (`afc_covariance_nonpos_of_location_le`, `afc_covariance_nonneg_of_location_ge`, `afc_covariance_nonpos_of_deriv_location_nonpos`, `afc_covariance_nonneg_of_deriv_location_nonneg`, `afc_indep_and_covariance_eq_zero_of_const_location`): covariance sign under non-increasing/non-decreasing `μ(x)` and independence `X ⟂ᵢ[P] Y` under constant `μ(x)`.
   - **Theorem 3** (`integrable_survivalFun_shift_sub`, `integral_survivalFun_shift_sub`): `∫ y, (F̄₁((y - μ)/β) - F̄₁((y - γ)/β)) = μ - γ` for every probability measure on `ℝ` and `β > 0`.

3. **[`WeibullModels.lean`](Papers/arxiv_2511_17463/WeibullModels.lean)** — Section 2 (`Weibull Marginal`):
   - Weibull marginal survival, density, expectation, variance, hazard rate (`TauCeti.Probability.weibullMeasure lam α⁻¹`), hazard ratio characterization `0 ≤ r(x, τ) ≤ 1 ↔ τ ∈ [0, 1]` (`afcHazardRatio_weibull_bounds_iff`), extremal locations `μ⁺(x), μ⁻(x)` (`weibullLocationPlus`, `weibullLocationMinus`, `weibullLocation`), general Weibull covariance `weibull_afc_covariance`, and the universal Cauchy–Schwarz correlation factor bound `weibullCorrFactor_le_one`.
   - **Weibull-Logistic** (Section 2.1): `c* = -1, s* = 1`, mean/variance, and Pearson correlation range `±[0, √3 / π]`.
   - **Weibull-Gumbel** (Section 2.2): `c* = 0, s* = 1`, mean/variance, and Pearson correlation range `[0, √6 / π]`.
   - **Weibull-Laplace** (Section 2.3): `c* = -1, s* = 1`, mean/variance, and Pearson correlation range `±[0, 1 / √2]`.
   - **Weibull-Cauchy** (Section 2.4): `c* = -1, s* = 1` and non-integrability of `id` (`not_integrable_id_cauchyMeasure_pos`).
   - **Weibull-Normal** (Section 2.5): `c* = 0, s* = 0`, forcing `μ'(x) = 0`, constant `μ(x) = μ(0)`, and independence `X ⟂ᵢ[P] Y` (`weibullNormal_indep_and_covariance_eq_zero`).

4. **[`LikelihoodAndEstimation.lean`](Papers/arxiv_2511_17463/LikelihoodAndEstimation.lean)** — Appendices B, C, and D:
   - **Appendix B**: closed-form joint densities and log-likelihoods for Weibull-Logistic, Weibull-Gumbel, Weibull-Laplace, and Weibull-Cauchy, verified via mixed partial derivatives (`hasDerivAt_weibull*JointSurvival_xy`) and logarithmic expansion (`weibull*LogLik_eq_sum_log`).
   - **Appendix C**: independence proposal `mhIndepProposal`, linear and logarithmic acceptance ratios (`mhAcceptanceRatio`, `mhLogAcceptanceRatio`, `exp_mhLogAcceptanceRatio_eq`), transition step (`mhStep`), and detailed balance (`mhIndep_detailed_balance`).
   - **Appendix D**: sample moments (`sampleMean1`, `sampleMean2`, `sampleCov12`, `sampleVar1`, `sampleVar2`), method of moment estimators (`mmeTau`, `mmeLogistic*`, `mmeGumbel*`, `mmeLaplace*`), exact moment-matching identities (`mmeTau_matches_cov`, `mmeLogistic_matches_moments`, `mmeGumbel_matches_moments`, `mmeLaplace_matches_moments`), benchmark admissibility witness (`sim_params_valid`), and formalization notes counterexamples (`erratum_gumbel_not_logistic`, `erratum_sampleVar1_counterexample`).

5. **[`../arxiv_2511_17463.lean`](Papers/arxiv_2511_17463/)** — root re-export module `Papers.arxiv_2511_17463`.
