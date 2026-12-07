# Berms without Calibration — Lean 4 Formalization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of K. E. Feldman, *Berms without Calibration* (`arXiv:2510.15984v2`).

## Formalization Notes

All items below refer to K. E. Feldman, *Berms without Calibration* (`arXiv:2510.15984v2`, DOI
`10.21314/JOR.2025.015`). Each item is a local, repairable statement discrepancy: the formalization
proves the sharp corrected theorem and an explicit counterexample to the literal printed formula
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with all
downstream results.

---

### 1. ATM-at-Expiry and Zero-Residual-Volatility Payoff Sign (Section 2, Eq. (12) and Remark After Theorem 4)

- **Source location**: Section 2, Eq. (12) (ATM-at-expiry payoff) and the zero-residual-volatility
  remark (`\sigma_x = \sigma_z`) immediately following the proof of Theorem 4.
- **Printed formula**: In Section 2, Eq. (12), the ATM-at-expiry payoff
  `A(t, T_s, T_e) \mathbb{E}^{\mathcal{A}}[(\omega(R(T_{ex}, T_s, T_e) - \mathbb{E}^{\mathcal{A}}[R(T_s, T_s, T_e) \mid \mathcal{F}_{T_{ex}}] - K))^+ \mid \mathcal{F}_t]`
  is simplified to `A(t, T_s, T_e)(\omega K)^+`, and the same expression is stated in the
  `\sigma_x = \sigma_z` remark immediately following the proof of Theorem 4.
- **Discrepancy and repair**: Since `R(T_{ex}, T_s, T_e) = \mathbb{E}^{\mathcal{A}}[R(T_s, T_s, T_e) \mid \mathcal{F}_{T_{ex}}]`
  by the martingale property, the difference inside the payoff is `-K`, giving
  `A(t, T_s, T_e)(-\omega K)^+ = A(t, T_s, T_e)\max(-\omega K, 0)`. This also matches the
  `\sigma \to 0^+` limit of the Bachelier price `\Omega(0, K, \sigma, \omega)` in Theorem 4
  (Section 2, Eq. (18)).
- **Formalization**:
  - Amended identities: `Papers.arxiv_2510_15984.atmAtExpiry_price_ae`,
    `Papers.arxiv_2510_15984.equalVariance_relativeStrike_price_ae`, and
    `Papers.arxiv_2510_15984.tendsto_bachelierPrice_zero_nhdsWithin_zero`
    (`Papers/arxiv_2510_15984/RelativeStrike.lean`).
  - Counterexample: `Papers.arxiv_2510_15984.atmAtExpiry_literal_sign_counterexample` on
    `gaussianReal 0 1` with `A_t = 1`, `\omega = 1`, and `K = 1` (yielding `0 \ne 1`).

---

### 2. Corollary 1 Second Normal Branch Standard Deviation (Section 3, Corollary 1, Eq. (31))

- **Source location**: Section 3, Corollary 1, Eq. (31).
- **Printed formula**: The second approximating normal variable in the Canary perfect-correlation
  collapse is written `N(\omega(R(t, T_2, T_e) - K), \sigma_{12})`, where `\sigma_{12}` is the
  short swap rate volatility of `R(T_1, T_1, T_2)`.
- **Discrepancy and repair**: Under perfect correlation between `Z = R(T_1, T_2, T_e)` and
  `X_2 = R(T_2, T_2, T_e)`, the collapsed payoff is `\max\{\frac{A_{1e}}{A_{2e}}\omega(X_1 - K), \omega(Z - K), 0\}`
  (where `a_{1e}/a_{2e} = A(t, T_1, T_e)/A(t, T_2, T_e)`). Thus the second random variable is
  `\omega(Z - K)`, whose standard deviation is the midcurve forward swap rate volatility
  `\sigma_{2e} = \sigma_Z = \sqrt{\mathrm{Var}[Z]}` (as in Section 3, Theorem 6, Eq. (27) and
  Corollary 1, Eq. (30)), rather than `\sigma_{12}`.
- **Formalization**:
  - Repaired marginals and correlation: `Papers.arxiv_2510_15984.canaryPerfectCorr_payoff_collapse`
    and `Papers.arxiv_2510_15984.canaryPerfectCorr_marginals_repaired`
    (`Papers/arxiv_2510_15984/Canary.lean`).
  - Counterexample: `Papers.arxiv_2510_15984.canaryPerfectCorr_literal_sigma12_counterexample` on a
    product Gaussian space satisfying all standing assumptions (`\sigma_{12}^2 = 1` whereas
    `\mathrm{Var}[\omega(Z - K)] = 5`).

---

### 3. Theorem 7 Correlation Denominator (Section 4, Theorem 7, Eq. (39) and Proof Eq. (40))

- **Source location**: Section 4, Theorem 7, Eq. (39), and the final step of its proof, Eq. (40).
- **Printed formula**: For `1 \le i < j \le n`, both Eq. (39) and Eq. (40) print
  `\rho_{i<j} = \frac{A(t, T_i, T_e)^2 \sigma_{X_i}^2 + A(t, T_j, T_e)^2 \sigma_{X_j}^2 - A(t, T_i, T_j)^2 \sigma_{R(T_i, T_i, T_j)}^2}{2 A(t, T_i, T_e) A(t, T_i, T_j) \sigma_{X_j} \sigma_{R(T_i, T_i, T_j)}}`.
- **Discrepancy and repair**: Canceling the cross-term `A(t, T_i, T_j) \sigma_{R(T_i, T_i, T_j)}` in
  the preceding step of the proof (Eq. (40)) instead leaves `2 A(t, T_i, T_e) A(t, T_j, T_e) \sigma_{X_i} \sigma_{X_j}`
  in the denominator, matching the Canary formula in Section 3, Corollary 1, Eq. (30) when `i = 1, j = 2`.
- **Formalization**:
  - Amended theorem: `Papers.arxiv_2510_15984.bermudan_perfectCorr_corr_eq`
    (`Papers/arxiv_2510_15984/Bermudan.lean`).
  - Counterexample: `Papers.arxiv_2510_15984.bermudan_perfectCorr_literal_denom_counterexample` on
    independent standard Gaussians with `a_{i,j} = 1`, `a_{j,e} = 4`, `a_{i,e} = 5`,
    `\sigma_{X_i} = 48`, `\sigma_Y = 100`, and `\sigma_{X_j} = 65` (so the true correlation is
    `12/13`, whereas the printed expression evaluates to `1152/650 > 1`).

---

### 4. Theorem 8 Conditional Bayes Factor Under Stochastic Annuity Ratios (Section 4, Theorem 8, Eq. (42) and Proof Eq. (44))

- **Source location**: Section 4, Theorem 8, Eq. (42), and the measure-change step in its proof,
  Eq. (44).
- **Printed formula**: Eq. (44) equates
  `\mathbb{E}^{\mathcal{A}_{j-1}}[B(T_{j-1}) / A(T_{j-1}, T_{j-1}, T_e) \mid R(T_{j-1}, T_{j-1}, T_e), \mathcal{F}_{T_{j-1}}]`
  with
  `\frac{A(t, T_j, T_e)}{A(t, T_{j-1}, T_e)} \mathbb{E}^{\mathcal{A}_j}[B(T_{j-1}) / A(T_{j-1}, T_j, T_e) \mid R(T_{j-1}, T_{j-1}, T_e), \mathcal{F}_{T_{j-1}}]`.
- **Discrepancy and repair**: With Radon–Nikodym density
  `L = (A(T_{j-1}, T_{j-1}, T_e) / A(t, T_{j-1}, T_e)) / (A(T_{j-1}, T_j, T_e) / A(t, T_j, T_e))`
  from `\mathcal{A}_j` to `\mathcal{A}_{j-1}`, Bayes' conditional expectation formula gives the exact
  identity
  `\mathbb{E}^{\mathcal{A}_j}[L \mid m_x] \, \mathbb{E}^{\mathcal{A}_{j-1}}[B(T_{j-1}) / N_0 \mid m_x] = \frac{n_1}{n_0} \mathbb{E}^{\mathcal{A}_j}[B(T_{j-1}) / N_1 \mid m_x]`.
  Thus Eqs. (42) and (44) hold literally whenever `\mathbb{E}^{\mathcal{A}_j}[L \mid m_x] = 1`
  almost surely (in particular under deterministic annuity ratios or at valuation time `t` with
  `m_x = \bot`), whereas for general stochastic annuity ratios varying with `x_{j-1}` the
  conditional Radon–Nikodym denominator `\mathbb{E}^{\mathcal{A}_j}[L \mid m_x]` enters on the
  left-hand side.
- **Formalization**:
  - Repaired general Bayes theorem and normalized specializations:
    `Papers.arxiv_2510_15984.bermudan_hagan_rollback_bayes`,
    `Papers.arxiv_2510_15984.bermudan_hagan_rollback_of_condMean_one`, and
    `Papers.arxiv_2510_15984.bermudan_hagan_rollback_of_bot`
    (`Papers/arxiv_2510_15984/Bermudan.lean`).
  - Counterexample: `Papers.arxiv_2510_15984.bermudan_hagan_rollback_stochastic_ratio_counterexample`
    on `fairBoolMeasure` with stochastic numeraire ratio `N_0` taking values `3/2` and `1/2`
    according to `x_{j-1}`.

## Source & Attribution

- **Title**: *Berms without Calibration*
- **Author(s)**: K. E. Feldman
- **Copyright**: Copyright © 2025 K. E. Feldman
- **Source**: https://arxiv.org/abs/2510.15984 (`arXiv:2510.15984v2`); DOI: https://doi.org/10.21314/JOR.2025.015; *Journal of Risk*, Volume 28, Number 1 (October 2025), Pages 31–53
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries in Sections 1–5 of K. E. Feldman, *Berms without Calibration* (`arXiv:2510.15984v2`) are formalized inside `namespace Papers.arxiv_2510_15984` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra or external axioms.

Four local, repairable formula discrepancies in the source paper are documented with exact repairs and explicit counterexamples in `## Formalization Notes`. Figures 1 and 2 (`CanarySwpnMkt2Y1Y2YUSD20250630.PNG` and `PayerBermMkt5Y1Y10yUSD20250630.PNG`) and the accompanying market-data paragraphs are empirical USD swaption calibration/consensus plots containing no mathematical definitions or theorem statements.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2510_15984/Basic.lean) | Swaption payoffs, Bachelier formula, bivariate Gaussian density, swap/annuity identities, `numeraireMeasure`, Bayes rule, Theorem 1 |
| [`Midcurve.lean`](Papers/arxiv_2510_15984/Midcurve.lean) | Section 1 Jacobian simplification, Modelling Assumption 1 (Eq. (7)) and Theorem 2 (with joint non-vacuity witness), Gaussian Esscher shifts, implied variance, zero-residual-vol correlation |
| [`RelativeStrike.lean`](Papers/arxiv_2510_15984/RelativeStrike.lean) | Section 2 ATM-at-expiry payoff & sign counterexample, Theorem 3, univariate Bachelier expectation & `σ → 0⁺` limit, Theorem 4 |
| [`Canary.lean`](Papers/arxiv_2510_15984/Canary.lean) | Section 3 Canary payoff (Eq. (22)), conditional Bachelier reduction (Eq. (23)), Theorem 5, Theorem 6, Corollary 1 (Eqs. (30)–(31)) with `σ_{2e}` repair & counterexample, 3D Gaussian non-vacuity |
| [`Bermudan.lean`](Papers/arxiv_2510_15984/Bermudan.lean) | Sections 4–5 Bermudan recursion (Eq. (32)), multi-exercise correlation (Eq. (37)), Theorem 7 (Eqs. (38)–(40)) with repaired denominator & counterexample, Theorem 8 (Eqs. (42)–(45)) with Bayes rollback & counterexample, linearisation step, non-vacuity |

## Source-to-Lean Correspondence

- **Section 1 — Midcurve Swaptions**
  - Forward-starting swap & payoff decompositions (Eqs. (1), (6)): `annuity_ratio_sub_eq_one`, `forwardSwapRate_eq`, `forwardSwapRate_sub_strike_eq`, `midcurvePayoff_eq`.
  - Numeraire measure and Theorem 1 (Eqs. (2)–(3), Theorem 1, Eq. (9)): `numeraireMeasure`, `isProbabilityMeasure_numeraireMeasure`, `rnDeriv_numeraireMeasure`, `rnDeriv_eq_one_of_deterministic_ratio`, `condExp_numeraireMeasure`.
  - Copula change of variables and Jacobian simplification (Eqs. (4)–(6)): `midcurveCoordMap`, `annuityJacobianMatrix`, `linearisationWeight`, `det_annuityJacobianMatrix_of_annuityRatio`, `hasFDerivAt_midcurveCoordMap`, `det_midcurveCoordFDeriv_of_annuityRatio`.
  - Modelling Assumption 1 (Eq. (7)) & Theorem 2 (Eq. (10)): `IsLinearisationDeformation`, `midcurve_linearisation_measure_map`, `midcurve_linearisation_valuation`, `midcurve_linearisation_integral_numeraireMeasure`, `midcurve_linearisation_valuation_approx`, `midcurve_linearisation_nonvacuity`.
  - Gaussian Esscher Example (Eq. (8)): `exp_mul_gaussianPDFReal_eq`, `gaussianEsscherTilt_eq_gaussianPDFReal`, `integral_gaussianEsscherTilt_eq_one_iff`, `numeraireMeasure_gaussianReal_esscher`.
  - Midcurve implied variance (Eq. (11)): `variance_forwardSwapRate_eq`, `midcurve_implied_variance_clear_denom`.
- **Section 2 — Swaptions with Relative Strikes**
  - ATM-at-expiry payoff (Eq. (12)): `atmAtExpiry_price_ae` (amended sign `(-ω K)^+`) and `atmAtExpiry_literal_sign_counterexample` (see `## Formalization Notes`).
  - Martingale correlation Theorem 3 (Eqs. (14)–(16)): `covariance_self_condExp`, `variance_sub_condExp_eq`, `martingaleCorrelation_eq`, `martingaleCorrelation_vol_eq`.
  - Gaussian relative-strike Theorem 4 (Eqs. (17)–(20)): `integral_swaptionPayoff_mul_gaussianPDFReal`, `integral_swaptionPayoff_gaussianReal`, `bivariateGaussianPDF_martingaleCorr_eq_mul`, `integral_swaptionPayoff_sub_bivariateGaussianPDF`, `integral_swaptionPayoff_sub_bivariateGaussianPDF_of_mean`, `gaussianRelativeStrike_price_eq`.
  - Zero residual-variance collapse & implied correlation (remark after Theorem 4, Eq. (21)): `tendsto_bachelierPrice_zero_nhdsWithin_zero`, `equalVariance_relativeStrike_price_ae`, `midcurve_zero_residual_vol_corr_iff`, `pearsonCorr_forwardSwapRate_zero_residual_vol_iff`.
- **Section 3 — Canary Swaptions**
  - Canary payoff & linearisation coordinates (Eq. (22)): `canaryCondPayoff`, `canaryCondPayoff_linearisation_coord`, `canaryCondPayoff_eq_comp_midcurveCoordMap`, `canaryCondPayoff_ae_eq_of_det_ratio`.
  - Conditional Bachelier reduction (Eq. (23)): `condExp_swaptionPayoff_eq_bachelierPrice`, `condExp_swaptionPayoff_eq_bachelierPrice_of_vols`, `variance_residual_eq_of_ae_eq_condExp`.
  - Gaussian Canary pricing Theorem 5 (Eq. (24)): `canarySwaption_gaussian_price_eq`, `canarySwaption_gaussian_price_eq_of_indep`, `canarySwaption_gaussian_price_condExp_bot`, `canarySwaption_gaussian_explicit_eq`.
  - Midcurve correlation Theorem 6 (Eqs. (25)–(29)): `canaryMidcurve_variance_eq`, `canaryMidcurve_cov_eq`, `canaryMidcurve_corr_eq`.
  - Perfect-correlation Corollary 1 (Eqs. (30)–(31)): `canaryPerfectCorr_rho_eq`, `canaryPerfectCorr_payoff_collapse`, `canaryPerfectCorr_marginals_repaired` (`σ_{2e}` repair), `canaryPerfectCorr_literal_sigma12_counterexample` (see `## Formalization Notes`), and joint 3D Gaussian non-vacuity `canary_gaussian_nonvacuity`.
- **Sections 4–5 — Berms and Stochastic Ratios of Annuities**
  - Generic Bermudan recursive expectation (Eq. (32)): `bermudanBack`, `bermudanFairValue`, `bermudanBack_nonneg`, `stronglyMeasurable_bermudanBack`, `integrable_bermudanBack`.
  - Multi-exercise swap correlation (Eqs. (34)–(37)): `tower_covariance_condExp`, `pearsonCorr_eq_mul_of_ae_eq_condExp`, `bermudanPair_corr_cond_eq`, `bermudanPair_corr_eq`, `bermudan_brownian_corr_eq`.
  - Perfect forward-rate correlation Theorem 7 (Eqs. (38)–(40)): `bermudanBack_eq_sup_of_perfectCorr`, `bermudanFairValue_eq_sup_of_perfectCorr`, `bermudan_perfectCorr_corr_eq` (repaired denominator), and `bermudan_perfectCorr_literal_denom_counterexample` (see `## Formalization Notes`).
  - Hagan lattice rollback Theorem 8 (Eqs. (41)–(45)) & Section 5: `bermudan_hagan_rollback_bayes`, `bermudan_hagan_rollback_of_condMean_one`, `bermudan_hagan_rollback_of_bot`, `bermudan_hagan_lattice_step`, `bermudan_hagan_rollback_stochastic_ratio_counterexample`, `bermudan_stochastic_ratio_linearisation_step`, and `bermudan_nonvacuity`.
