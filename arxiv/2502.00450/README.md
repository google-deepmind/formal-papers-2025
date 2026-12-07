# Confidence Intervals for Intentionally Biased Estimators (`arXiv:2502.00450v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations refer to `Kaplan_Liu_2024_CI_AM_arXiv.tex`
(`arXiv:2502.00450v1`).

### 1. Degenerate $\rho = -1$ boundary in Lemma 8 and Theorem 6

- **Locations**:
  - Appendix A, Lemma 8 (`\label{res:CP-w-rho}`, `Kaplan_Liu_2024_CI_AM_arXiv.tex:1348–1351`) and
    Eq. (13) (`\label{eqn:CP-w}`, `Kaplan_Liu_2024_CI_AM_arXiv.tex:997–1006`).
  - Section 6, Eqs. (14)–(15) (`\label{eqn:tilde-z-w}`,
    `Kaplan_Liu_2024_CI_AM_arXiv.tex:1008–1019`) and Theorem 6 (`\label{res:CI6}`,
    `Kaplan_Liu_2024_CI_AM_arXiv.tex:1023–1026`).
- **Issue**: Lemma 8 is stated for all $0 \le w \le 1$ and all $-1 \le \rho \le 1$, and Theorem 6
  defines $\tilde{z}_{w, 1 - \alpha / 2}$ via Eq. (14) and
  $w^* \in \mathrm{argmin}_{0 \le w \le 1} \tilde{z}_{w, 1 - \alpha / 2}$ via Eq. (15) without
  excluding the perfectly negatively correlated boundary $\rho = -1$. Whenever $0 < s_2 \le s_1$,
  $b_2 = \sqrt{s_1^2 - s_2^2}$ (equal MSE), and $\rho = -1$, the bivariate Gaussian covariance
  matrix is positive semidefinite, yet at the convex weight $w_0 = s_1 / (s_1 + s_2) \in [1/2, 1)$
  the variance of $\hat\theta_{3w_0} = (1 - w_0)\hat\theta_1 + w_0 \hat\theta_2$ is
  $s_{3w_0}^2 = ((1 - w_0) s_1 - w_0 s_2)^2 = 0$. Consequently:
  1. The denominator $\sqrt{(1 - w)^2 + w^2 \cos^2 t + 2\rho w(1 - w)\cos t}$ of
     $\mathrm{CP}_{w,\rho}(t, z)$ in Eq. (13) vanishes at $w = w_0$, and $\hat\theta_{3w_0}$
     collapses to a Dirac point mass at $\theta + w_0 b_2$ whose true coverage probability
     $P(\theta \in \hat\theta_{3w_0} \pm s_1 z)$ takes values only in $\{0, 1\}$, so Eq. (14) has
     no real solution $z$ for any $\alpha \in (0, 1)$.
  2. At $s_1 = s_2 = 1$ and $\rho = -1$, for every non-degenerate weight
     $w \in [0, 1] \setminus \{1/2\}$ and $\alpha \in (0, 1)$, the unique solution to Eq. (14) is
     $\tilde{z}_{w, 1 - \alpha / 2} = |1 - 2w|\,z_{1 - \alpha / 2} > 0$, whose infimum $0$ over
     regular weights $[0, 1] \setminus \{1/2\}$ is not attained.
- **Formalized counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2502_00450.counterexample_neg_one_corr_degenerate_convexEst`
    (`Papers/arxiv_2502_00450/ConvexCombination.lean`) proves that for every $0 < s_2 \le s_1$ and
    equal-MSE bias $b_2 = \sqrt{s_1^2 - s_2^2}$ at $\rho = -1$ and $w_0 = s_1 / (s_1 + s_2)$, the
    covariance is positive semidefinite, `convexSeRatio w₀ (-1) (Real.arccos (s₂ / s₁)) = 0`,
    $\hat\theta_{3w_0}$ has Dirac law $\mathcal{N}(\theta + w_0 b_2, 0)$, and
    $P(\theta \in \hat\theta_{3w_0} \pm s_1 z) \ne 1 - \alpha$ for every $\alpha \in (0, 1)$ and
    every $z \in \mathbb{R}$.
  - `Papers.arxiv_2502_00450.counterexample_neg_one_corr_no_min_on_regular_weights`
    (`Papers/arxiv_2502_00450/ConvexCombination.lean`) proves that at $s_1 = s_2 = 1$ and
    $\rho = -1$, for every $\alpha \in (0, 1)$,
    $\tilde{z}_{w, 1 - \alpha / 2} = |1 - 2w|\,z_{1 - \alpha / 2}$ on $[0, 1] \setminus \{1/2\}$
    and no regular weight attains its infimum.
- **Adjusted formulation formalized**:
  - Lemma 8 holds verbatim whenever the convex-combination standard error ratio is strictly
    positive (`0 < convexSeRatio w ρ t`), in particular for all $w \in [0, 1]$, $\rho \in (-1, 1]$,
    and $\cos t > 0$ (`Papers.arxiv_2502_00450.measureReal_mem_ciSymmetric_convexEst_equalMse`,
    `Papers.arxiv_2502_00450.measureReal_mem_ciSymmetric_convexEst_equalMse_of_cos_pos`).
  - Eqs. (14)–(15) and Theorem 6 hold on the sharp regular correlation domain $\rho \in (-1, 1]$
    with $0 < s_2 \le s_1$ and $\alpha \in (0, 1)$
    (`Papers.arxiv_2502_00450.exists_isLeast_tildeZWeighted`,
    `Papers.arxiv_2502_00450.measureReal_mem_ci6_of_equalMse`,
    `Papers.arxiv_2502_00450.measureReal_mem_ci6_ge_of_lowerMse`,
    `Papers.arxiv_2502_00450.volume_real_ci6_le_volume_real_ci5`).

## Source & Attribution

- **Title**: *Confidence intervals for intentionally biased estimators*
- **Author(s)**: David M. Kaplan, Xin Liu
- **Copyright**: Copyright © 2025 David M. Kaplan, Xin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00450 (`arXiv:2502.00450v1`); DOI: https://doi.org/10.1080/07474938.2024.2312288; Econometric Reviews 43 (2024) 197-214
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a formalization of `arXiv:2502.00450v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All theoretical definitions, lemmas, theorems, and corollaries of the paper are formalized on
measure-theoretic Gaussian distributions (`ProbabilityTheory.gaussianReal` for univariate laws and
`ProbabilityTheory.multivariateGaussian` on `EuclideanSpace ℝ (Fin 2)` for bivariate laws) and
real-valued random variables (`ProbabilityTheory.HasLaw`):

1. **Setup, Estimators, and Baseline Confidence Intervals (Sections 1–2 & Appendix Lemma 7)**:
   - Standard normal cumulative distribution function $\Phi$ (`stdNormalCdf`), density $\phi$
     (`stdNormalPdf`), quantile function $z_p = \Phi^{-1}(p)$ (`stdNormalQuantile`), and two-sided
     critical value $z_{1 - \alpha/2}$ (`critVal`).
   - Gaussian shift inequality (`stdNormalCdf_add_sub_gt_of_abs_lt`, Appendix Lemma 7):
     $\Phi(a + d) - \Phi(a - d) > \Phi(b + d) - \Phi(b - d)$ whenever $|a| < |b|$ and $d > 0$.
   - Mean, bias, variance, and mean squared error $\mathrm{MSE}(\hat\theta) = \mathrm{E}[(\hat\theta - \theta)^2] = b^2 + s^2$
     of Gaussian estimators $\hat\theta_1 \sim \mathcal{N}(\theta, s_1^2)$ and
     $\hat\theta_2 \sim \mathcal{N}(\theta + b_2, s_2^2)$ (`estimatorMse_of_hasLaw_gaussianLaw`).
   - Exact coverage $1 - \alpha$ of $\mathrm{CI}_1 = \hat\theta_1 \pm z_{1-\alpha/2} s_1$,
     closed-form coverage probability of $\mathrm{CI}_2 = \hat\theta_2 \pm z_{1-\alpha/2} s_1$
     (including the degenerate $s_2 = 0$ Dirac boundary), and strict undercoverage of
     $\mathrm{CI}_3 = \hat\theta_1 \pm z_{1-\alpha/2} s_2$ (when $0 < s_2 < s_1$) and
     $\mathrm{CI}_4 = \hat\theta_2 \pm z_{1-\alpha/2} s_2$ (when $b_2 \ne 0$).

2. **Equal-MSE and Lower-MSE Coverage Comparisons (Sections 3–4)**:
   - Equal-MSE trigonometric parameterization $b_2 = s_1 \sin t$, $s_2 = s_1 \cos t$ and normalized
     coverage probability function
     $\mathrm{CP}(t, z) = \Phi(z \sec t - \tan t) - \Phi(-z \sec t - \tan t)$, its evenness in $t$,
     boundary limits as $t \to (\pi / 2)^-$ for $z > 1$, $z = 1$, and $0 \le z < 1$, and exact
     derivative factorization in $t$.
   - Strict monotonicity of $t \mapsto \mathrm{CP}(t, z)$ on $[0, \pi / 2)$ for all $z \ge \sqrt{3}$,
     together with certified rational Gaussian Taylor enclosures proving $z_{1-\alpha/2} > \sqrt{3}$
     whenever $1 - \alpha \ge 0.917$, $z_{0.95} \in (1.6448535, 1.644854)$,
     $\mathrm{CP}(t, z_{0.95}) > 0.89995$ (rounding to $90.00\%$), and
     $\mathrm{CP}(t, 1.00014\,z_{0.95}) > 0.9$ for all $|t| < \pi / 2$.
   - Theorem 1 (`measureReal_mem_ci2_gt_of_equalMse`,
     `measureReal_mem_ci2_ge_of_equalMse_one_tenth`, `equalMse_coverage_comparison`), Lemma 3
     (`measureReal_mem_ciSymmetric_gt_of_abs_bias_lt`), and Corollary 2
     (`measureReal_mem_ci2_gt_of_lowerMse_of_ne_zero`,
     `measureReal_mem_ci2_gt_of_lowerMse_of_lt`,
     `measureReal_mem_ci2_ge_of_lowerMse_one_tenth`, `lowerMse_coverage_comparison`).

3. **Bias-Bound Calibrated Confidence Interval $\mathrm{CI}_5$ (Section 5)**:
   - Existence, uniqueness, and positivity of the calibrated critical value $\tilde{z}_{1-\alpha/2}$
     solving $1 - \alpha = \mathrm{CP}(\arccos(s_2 / s_1), \tilde{z}_{1-\alpha/2})$ (`tildeZ`).
   - Theorem 4 (`measureReal_mem_ci5_ge_of_lowerMse`, `measureReal_mem_ci5_eq_at_pm_sqrt`,
     `isLeast_coverageProb_ci5`, `sInf_coverageProb_ci5_eq`): coverage probability of $\mathrm{CI}_5$
     is at least $1 - \alpha$ over $b_2 \in [-\sqrt{s_1^2 - s_2^2}, \sqrt{s_1^2 - s_2^2}]$ and
     attains its minimum $1 - \alpha$ at both equal-MSE endpoints $b_2 = \pm \sqrt{s_1^2 - s_2^2}$.
   - Theorem 5 (`tildeZ_lt_critVal_of_ge_917`, `volume_real_ci5_lt_volume_real_ci2`,
     `tildeZ_one_tenth_lt_scaled`, `volume_real_ci5_le_scaled_volume_real_ci2_one_tenth`,
     `tildeZ_one_half_one_tenth_lt_critVal`, `volume_real_ci5_one_half_lt_volume_real_ci2_one_tenth`)
     and the worked $s_2 / s_1 = 1 / 2$ example ($s_1 = 1$, $s_2 = 1/2$, $b_2 = 1/2$ and
     $b_2 = \sqrt{3}/2$).

4. **Convex Combination Estimator $\hat\theta_{3w}$, $\mathrm{CI}_6$, and Simulation Model (Sections 6–7 & Appendix Lemma 8)**:
   - Bivariate Gaussian distribution (`jointGaussianLaw`) with positive-semidefinite covariance
     matrix (`posSemidef_jointCovMatrix`) for $\rho \in [-1, 1]$, and exact univariate Gaussian law
     $\hat\theta_{3w} \sim \mathcal{N}(\theta + w b_2, s_{3w}^2)$ of the convex combination
     $\hat\theta_{3w} = (1 - w)\hat\theta_1 + w\hat\theta_2$
     (`hasLaw_convexEst_of_hasLaw_jointGaussianLaw`).
   - Appendix Lemma 8 (`measureReal_mem_ciSymmetric_convexEst_equalMse`,
     `measureReal_mem_ciSymmetric_convexEst_equalMse_of_cos_pos`) establishing the weighted
     coverage probability formula $\mathrm{CP}_{w,\rho}(t, z)$ (`cpWeighted`) whenever the standard
     error ratio is strictly positive (in particular for $\rho \in (-1, 1]$ and $\cos t > 0$).
   - Continuity of $w \mapsto \tilde{z}_{w, 1-\alpha/2}$ on $[0, 1]$, existence of a length-minimizing
     weight $w^* \in [0, 1]$ (`exists_isLeast_tildeZWeighted`, `optimalWeight`), and Theorem 6 on
     the regular domain $\rho \in (-1, 1]$, $0 < s_2 \le s_1$ (`measureReal_mem_ci6_ge_of_lowerMse`,
     `volume_real_ci6_le_volume_real_ci5`, `volume_real_ci6_lt_volume_real_ci5_of_eq_se`), together
     with the $\rho = -1$ boundary counterexamples
     (`counterexample_neg_one_corr_degenerate_convexEst`,
     `counterexample_neg_one_corr_no_min_on_regular_weights`; see `## Formalization Notes`).
   - Section 7 simulation data-generating process $Y = \beta_0 + \theta X + U$ with conditional law
     $Y \mid (X = x) \sim \mathcal{N}(\beta_0 + \theta x, 1)$ (`hasLaw_dgpCond`), conditional
     $\tau$-quantile slope $\frac{\mathrm{d}}{\mathrm{d}x} Q_\tau(Y \mid X = x) = \theta$
     (`deriv_dgpCondQuantile`), and shrinkage correlation $\rho^s = (1 + \rho)/2$ (`safeCorr`).
   - Monte Carlo simulation tables and Census empirical regressions in Sections 7–8 are numerical
     illustrations; the mathematical properties of the simulation DGP and shrinkage correlation are
     formalized in `ConvexCombination.lean`.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2502_00450/Setup.lean` | Sections 1–2, Section 4 (Lemma 3), Section 5 (calibration), Appendix A (Lemma 7) | Standard normal CDF/PDF/quantile, shift inequality, Gaussian estimator MSE, $\mathrm{CI}_1$–$\mathrm{CI}_5$, bias monotonicity, $\mathrm{CP}(t, z)$, and calibrated critical value $\tilde{z}_{1-\alpha/2}$ |
| `Papers/arxiv_2502_00450/EqualAndLowerMSE.lean` | Sections 3–5 | Boundary limits and $t$-derivative of $\mathrm{CP}(t, z)$, strict monotonicity for $z \ge \sqrt{3}$, certified rational quantile and coverage enclosures, Theorem 1, Corollary 2, Theorem 4, Theorem 5, and worked $s_2 / s_1 = 1 / 2$ example |
| `Papers/arxiv_2502_00450/ConvexCombination.lean` | Sections 6–7, Appendix A (Lemma 8) | Bivariate Gaussian model, convex combination law $\hat\theta_{3w}$, $\mathrm{CP}_{w,\rho}(t, z)$ (Lemma 8), continuity and minimization of $\tilde{z}_{w, 1-\alpha/2}$, $\mathrm{CI}_6$ (Theorem 6), $\rho = -1$ boundary counterexamples, simulation DGP quantile slope, and intended-domain non-vacuity witness |
| `Papers/arxiv_2502_00450.lean` | All | Top-level umbrella re-exporting all modules |
