# Credit Risk for Large Portfolios of Green and Brown Loans: Extending the ASRF Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, main propositions, proofs, remarks, analytical
comparative statics, and power-law granularity asymptotics of `arXiv:2506.12510v1`.

## Formalization Notes

The notes below record compiled mathematical statements in `arXiv:2506.12510v1`
(`green_skewVas_LHP_v1_GEN_2025.tex`, lines 1–804) whose printed
expressions require algebraic or boundary-domain adjustments under the paper's standing assumptions,
together with their formal counterexamples and repaired Lean 4 statements proved under standard Lean
axioms.

### 1. Joint Multivariate Skew-Normal Dispersion Matrix and Slant Vector

- **Compiled location**: `green_skewVas_LHP_v1_GEN_2025.tex`, Section 2, equation (6)
  (line 273) and Appendix 1, Proposition 5.1, equation (14) (lines 769–775),
  `arXiv:2506.12510v1`.
- **Printed formula vs. convolution derivation**: Appendix 1 derives the joint return law from the
  additive decomposition $\mathbf{Y}^{(N)} = \mathbf{b} X_2 + \mathbf{D}\mathbf{V}^{(N)}$
  (equation (15), line 798), where $X_2 \sim |W|$ ($W \sim \mathcal{N}(0, 1)$) is
  independent of $\mathbf{V}^{(N)} \sim \mathcal{N}(\mathbf{0}, \boldsymbol{\Sigma})$,
  $\mathbf{b} = (\beta_b \mathbf{1}^b, \beta_g \mathbf{1}^g)'$ with $\beta_a = \rho_a \delta_a$, and
  $\mathbf{D} = \mathrm{diag}(\sqrt{1 - \beta_b^2}\,\mathbf{1}^b,
  \sqrt{1 - \beta_g^2}\,\mathbf{1}^g)$. Equations (6) and (14) print the
  multivariate skew-normal dispersion matrix as $\mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}$
  (omitting the right factor $\mathbf{D}$) and print $\boldsymbol{\Sigma}^{-1}$ in place of
  $\boldsymbol{\Omega}^{-1}$ in the slant vector
  $\boldsymbol{\Sigma}^{-1}\mathbf{b} / \sqrt{1 - \mathbf{b}'\boldsymbol{\Sigma}^{-1}\mathbf{b}}$.
- **Counterexamples under standing assumptions `(bg3)`–`(bg4)`**:
  - Because $\mathrm{Cov}(\mathbf{D}\mathbf{V}^{(N)}) = \mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$,
    the printed expression $\mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}$ has $(1, 1)$
    entry $29/25 \ne 1$ at admissible parameters $(N_b, N_g, \rho_b, \delta_b) = (1, 0, 4/5, 3/4)$
    and is non-symmetric at $(N_b, N_g, \rho_b, \delta_b, \rho_g, \delta_g) =
    (1, 1, 1/2, 3/5, 1/2, 0)$
    (`Papers.arxiv_2506_12510.printedScaleMatrix_errata_counterexample` in
    `Papers/arxiv_2506_12510/JointLaw.lean`).
  - At admissible parameters $(N_b, N_g, \rho_b, \delta_b) = (3, 0, 4/5, 9/10)$ and also with
    strictly nonempty brown and green segments $(N_b, N_g, \rho_b, \rho_g, \delta_b, \delta_g) =
    (3, 1, 4/5, 4/5, 9/10, 9/10)$, the printed radicand satisfies
    $1 - \mathbf{b}'\boldsymbol{\Sigma}^{-1}\mathbf{b} < 0$
    (`Papers.arxiv_2506_12510.printedShapeRadicand_neg_counterexample` and
    `Papers.arxiv_2506_12510.printedShapeRadicand_neg_both_nonempty_counterexample` in
    `Papers/arxiv_2506_12510/JointLaw.lean`).
- **Amended formalization**: `Papers.arxiv_2506_12510.totalCorrMatrix` and
  `Papers.arxiv_2506_12510.jointSkewShape` (`Papers/arxiv_2506_12510/Defs.lean`) define
  $\boldsymbol{\Omega} = \mathbf{b}\mathbf{b}' + \mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$ and
  $\boldsymbol{\alpha} = \boldsymbol{\Omega}^{-1}\mathbf{b} /
  \sqrt{1 - \mathbf{b}'\boldsymbol{\Omega}^{-1}\mathbf{b}}$, for which $\Omega_{pp} = 1$,
  $\boldsymbol{\Omega}$ is symmetric positive definite,
  $1 - \mathbf{b}'\boldsymbol{\Omega}^{-1}\mathbf{b} > 0$, and
  $\mathbf{Y}^{(N_b, N_g)} \sim \mathcal{SN}(\mathbf{0}, \boldsymbol{\Omega}, \boldsymbol{\alpha})$
  (`Papers.arxiv_2506_12510.hasLaw_greenBrownReturnVec` in
  `Papers/arxiv_2506_12510/JointLaw.lean`).

### 2. Boundary Case $\omega_b \rho_b + \omega_g \rho_g = 0$ in Proposition 2.2(i)

- **Compiled location**: `green_skewVas_LHP_v1_GEN_2025.tex`, Section 2, Proposition 2.2(i)
  (lines 321–330), `arXiv:2506.12510v1`.
- **Printed statement vs. standing domain `(bg3)`**: Standing assumption `(bg3)` (line 267) allows
  $\rho_b = \rho_g = 0 \in [0, 1)$. Proposition 2.2(i) states that for uniform segment exposures
  $u_i^b = \omega_b / N_b$ and $u_j^g = \omega_g / N_g$,
  $\mathbb{P}(L^N(\mathbf{u}) \le \ell) \to \mathbb{P}(L^{\mathrm{mix}}_{\omega_b, \omega_g} \le
  \ell)$ for all $\ell \in (0, 1)$.
- **Counterexample at $\rho_b = \rho_g = 0$**: When $\omega_b \rho_b + \omega_g \rho_g = 0$, the
  limiting loss $L^{\mathrm{mix}}_{\omega_b, \omega_g}$ is a deterministic constant
  $\ell_0 \in (0, 1)$, so its cumulative distribution function has a jump discontinuity at
  $\ell = \ell_0$. Specifically, on `(canonicalSampleSpace, canonicalMeasure)` at
  $\omega_b = 3/4$, $\omega_g = 1/4$, $\rho_b = \rho_g = 0$, $\delta_b = \delta_g = 0$, and
  $K_b = K_g = 0$ ($p_b = p_g = 1/2$), $L^{\mathrm{mix}}_{3/4, 1/4} \equiv 1/2$ has
  $\mathbb{P}(L^{\mathrm{mix}}_{3/4, 1/4} \le 1/2) = 1$, whereas for every pair of odd segment
  sizes $(N_b, N_g) = (2k + 1, 2m + 1)$, $\mathbb{P}(L^N(\mathbf{u}) \le 1/2) \le 3/4$, so
  pointwise CDF convergence fails at $\ell = 1/2 \in (0, 1)$
  (`Papers.arxiv_2506_12510.greenBrownLoss_const_zero_rho_cdf_counterexample` in
  `Papers/arxiv_2506_12510/PowerLawConvergence.lean`).
- **Amended formalization**: Convergence in $L^2$, in probability, and at every continuity point
  $\ell$ of the limiting CDF holds without restriction on $\rho_a \in [0, 1)$
  (`Papers.arxiv_2506_12510.greenBrownLoss_const_tendsto_l2`,
  `Papers.arxiv_2506_12510.greenBrownLoss_const_tendstoInMeasure`, and
  `Papers.arxiv_2506_12510.greenBrownLoss_const_tendsto_cdf_of_continuousAt` in
  `Papers/arxiv_2506_12510/Convergence.lean`). Under the sharp non-degeneracy condition
  $\omega_b \rho_b + \omega_g \rho_g > 0$, the limiting CDF is continuous everywhere
  (`Papers.arxiv_2506_12510.continuous_cdf_mixedLimitLoss`) and pointwise CDF convergence holds
  for every $\ell \in \mathbb{R}$
  (`Papers.arxiv_2506_12510.greenBrownLoss_const_tendsto_measureReal_Iic`,
  `Papers.arxiv_2506_12510.greenBrownLoss_tendsto_measureReal_Iic_of_hhi_zero`, and
  `Papers.arxiv_2506_12510.greenBrownLoss_powerLaw_tendsto_measureReal_Iic`).

### 3. Boundary Case $\rho_a = 0$ in Proposition 2.2(ii)

- **Compiled location**: `green_skewVas_LHP_v1_GEN_2025.tex`, Section 2, Proposition 2.2(ii)
  (equation (10), lines 331–343 and proof lines 367–376),
  `arXiv:2506.12510v1`.
- **Printed statement vs. standing domain `(bg3)`**: Standing assumption `(bg3)` (line 267) allows
  $\rho_a \in [0, 1)$ for $a \in \{b, g\}$. Proposition 2.2(ii) states that for every
  $\ell \in (0, 1)$, the equation $v_{\omega_b, \omega_g}(x) = \ell$ admits a unique root
  $x^*(\ell) \in \mathbb{R}$ and the limiting loss density is given by equation (10).
- **Counterexample at $\rho_g = 0$ with $\omega_g > 0$**: If a segment with positive exposure weight
  $\omega_a > 0$ has $\rho_a = 0$, its conditional loss term is constant in $x$, so the image
  $v_{\omega_b, \omega_g}(\mathbb{R})$ is a proper subinterval of $(0, 1)$. Specifically, at
  $\omega_b = 3/4$, $\omega_g = 1/4$, $\rho_b = 1/2$, $\rho_g = 0$, $p_b = p_g = 1/2$, and
  $\delta = 0$, $v_{\omega_b, \omega_g}(x) > 1/8$ for all $x \in \mathbb{R}$, so $\ell = 1/16 \in
  (0, 1)$ has no root (`Papers.arxiv_2506_12510.commonLimitCurve_no_root_of_zero_rho_counterexample`
  in `Papers/arxiv_2506_12510/LimitDistribution.lean`).
- **Amended formalization**: Under the non-degeneracy condition
  $(\omega_b = 0 \lor 0 < \rho_b) \land (\omega_g = 0 \lor 0 < \rho_g)$ alongside
  $\omega_b, \omega_g \ge 0$, $\omega_b + \omega_g = 1$, and $\rho_b, \rho_g \in [0, 1)$,
  `Papers.arxiv_2506_12510.strictAnti_commonLimitCurve`,
  `Papers.arxiv_2506_12510.range_commonLimitCurve`,
  `Papers.arxiv_2506_12510.existsUnique_root_commonLimitCurve`,
  `Papers.arxiv_2506_12510.hasPDF_mixedLimitLoss`, and
  `Papers.arxiv_2506_12510.pdf_mixedLimitLoss_ae_eq`
  (`Papers/arxiv_2506_12510/LimitDistribution.lean`) establish strict antitonicity, range $(0, 1)$,
  unique root existence for all $\ell \in (0, 1)$, and the semi-analytical Lebesgue density (10).

### 4. Power-Law Herfindahl–Hirschman Index Limit for $a > 1$

- **Compiled location**: `green_skewVas_LHP_v1_GEN_2025.tex`, Section 2, display equation (13)
  (line 434), `arXiv:2506.12510v1`.
- **Printed limit vs. discrete $p$-series limit**: For normalized power-law exposures
  $u_i = i^{-a} / C_N$ with $C_N = \sum_{i=1}^N i^{-a}$ and
  $\mathrm{HHI}_N(a) = (\sum_{i=1}^N i^{-2a}) / C_N^2$ (lines 411–414), display equation (13)
  (line 434) writes $\lim_{N \to +\infty} \mathrm{HHI}_N(a) = (a - 1)^2 / (2a - 1)$ in the regime
  $a > 1$, obtained by replacing the convergent discrete series $\sum_{i=1}^\infty i^{-b} =
  \zeta(b)$ with the continuous integral $\int_1^\infty x^{-b}\,dx = 1 / (b - 1)$ for $b \in
  \{a, 2a\}$.
- **Counterexample at $a = 2 > 1$**: Since $\sum_{i=1}^\infty i^{-2} = \pi^2 / 6$ and
  $\sum_{i=1}^\infty i^{-4} = \pi^4 / 90$, `powerLawHHI N 2` converges as $N \to \infty$ to
  $(\pi^4 / 90) / (\pi^2 / 6)^2 = 2/5$, which differs from $(2 - 1)^2 / (2 \cdot 2 - 1) = 1/3$
  (`Papers.arxiv_2506_12510.powerLawHHI_two_limit_counterexample` in
  `Papers/arxiv_2506_12510/PowerLaw.lean`).
- **Amended formalization**: `Papers.arxiv_2506_12510.tendsto_powerLawHHI_of_one_lt` and
  `Papers.arxiv_2506_12510.powerLawHHI_limit_pos_of_one_lt`
  (`Papers/arxiv_2506_12510/PowerLaw.lean`) prove that for every $a > 1$,
  $\lim_{N \to \infty} \mathrm{HHI}_N(a) = (\sum_{n=0}^\infty (n + 1)^{-2a}) /
  (\sum_{n=0}^\infty (n + 1)^{-a})^2 > 0$ (preserving the $O(1)$ non-vanishing concentration
  property), while `Papers.arxiv_2506_12510.tendsto_powerLawHHI_zero_of_le_one` proves
  $\lim_{N \to \infty} \mathrm{HHI}_N(a) = 0$ for every $a \le 1$ (including $a = 1/2$ and
  $a = 1$).

## Source & Attribution

- **Title**: *Credit risk for large portfolios of green and brown loans: extending the ASRF model*
- **Author(s)**: Alessandro Ramponi, Sergio Scarlatti
- **Copyright**: Copyright © 2025 Alessandro Ramponi, Sergio Scarlatti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12510 (`arXiv:2506.12510v1`); arXiv q-fin.RM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Covers Section 2 (classical Vasicek single-factor model, partitioned
  green–brown two-factor skew-normal return model, joint and marginal return distributions,
  zero-skewness Gaussian and Vasicek reductions, default-threshold quantile calibration,
  Proposition 2.1 quadratic-mean and in-probability convergence, Proposition 2.2(i)–(ii) mixed
  limiting loss distribution and semi-analytical Lebesgue density, Remark 2.3 Value-at-Risk
  linearity and homogeneous skew-Vasicek / Gaussian Vasicek reductions, and power-law
  Herfindahl–Hirschman index scaling rates and limits), Section 3.2 analytical comparative statics
  of portfolio Value-at-Risk in green default probability $p_g$ and green portfolio weight
  $\omega_g$, and Appendix 1 (convolution derivation of the joint multivariate skew-normal return
  law).
- **Empirical and numerical illustrations**: Empirical green-loan market charts (Figure 1),
  nonlinear least-squares syndicated-loan exposure fits across six banks (Figure 2, Table 1), and
  finite-sample Monte Carlo quantile experiments and density plots (Section 3, Tables 2–3,
  Figures 3–7) are empirical/numerical illustrations rather than mathematical theorems.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2506_12510` and are re-exported
by `Papers/arxiv_2506_12510.lean`:

- `Papers/arxiv_2506_12510/Defs.lean`: single-factor Vasicek and two-factor green–brown skew-normal
  borrower returns, structural default events, portfolio losses with and without recovery, segment
  exposure shares, Herfindahl–Hirschman concentration index, partitioned correlation and dispersion
  matrices (`latentCorrMatrix`, `totalCorrMatrix`, `jointSkewShape`), asymptotic loss curves and
  semi-analytical/closed-form densities (`mixedLimitLoss`, `commonLimitCurve`, `commonLimitInv`,
  `mixedLimitDensity`, `homogLimitInv`, `homogLimitDensity`), and power-law exposure weights
  (`powerLawNorm`, `powerLawExposure`, `powerLawHHI`).
- `Papers/arxiv_2506_12510/JointLaw.lean`: positive definiteness and joint multivariate Gaussian law
  of classical Vasicek returns (`hasLaw_vasicekReturnVec`), convolution identity and positive
  definiteness of $\boldsymbol{\Sigma}$, $\mathbf{D}\boldsymbol{\Sigma}\mathbf{D}$, and
  $\boldsymbol{\Omega}$, joint multivariate skew-normal return law (`hasLaw_greenBrownReturnVec`,
  `hasLaw_greenBrownReturnVec_abs`), zero-skewness Gaussian and Vasicek reductions
  (`hasLaw_greenBrownReturnVec_zero_skew`, `hasLaw_greenBrownReturnVec_zero_skew_same_reindex`),
  univariate marginal skew-normal law and Gaussian-integral CDF (`hasLaw_borrowerReturn`,
  `cdf_borrowerReturn_eq_two_mul_gaussian_integral`), default-threshold calibration
  (`prob_borrowerReturn_le_defaultThreshold`, `prob_borrowerReturn_le_eq_iff_eq_defaultThreshold`),
  admissible counterexamples for the misprinted dispersion and slant formulas (including on
  strictly nonempty brown and green segments, `printedShapeRadicand_neg_both_nonempty_counterexample`),
  and simultaneous realization on `(canonicalSampleSpace, canonicalMeasure)`
  (`canonical_greenBrown_model_inhabited`).
- `Papers/arxiv_2506_12510/Convergence.lean`: conditional Bernoulli variance bound $\le 1/4$, exact
  $L^2$ conditional variance–covariance expansion (`integral_greenBrownLoss_sub_condExp_sq`),
  Proposition 2.1 convergence $L^N(\mathbf{u}) - \mathbb{E}[L^N(\mathbf{u}) \mid X_1, X_2] \to 0$
  in $L^2$ and in probability (`greenBrownLoss_sub_condExp_tendsto_l2`,
  `greenBrownLoss_sub_condExp_tendstoInMeasure`), conditional independence of obligor defaults
  given $(X_1, X_2)$, finite-portfolio conditional expectation (`condExpGiven_greenBrownLoss`), and
  Proposition 2.2(i) convergence to `mixedLimitLoss` in $L^2$, in probability, and pointwise in CDF
  (`greenBrownLoss_const_tendsto_measureReal_Iic`).
- `Papers/arxiv_2506_12510/LimitDistribution.lean`: skew-normal law of the composite systematic
  factor (`hasLaw_systematicFactor`), strict antitonicity, $(0, 1)$ range, unique root $x^*(\ell)$,
  inverse derivative, and semi-analytical Lebesgue density of `mixedLimitLoss` under common skewness
  (`existsUnique_root_commonLimitCurve`, `hasPDF_mixedLimitLoss`, `pdf_mixedLimitLoss_ae_eq`),
  boundary counterexample at $\rho_g = 0$, Remark 2.3 Value-at-Risk linearity, homogeneous
  skew-Vasicek and classical Gaussian Vasicek reductions (`rvValueAtRisk_mixedLimitLoss`,
  `commonLimitInv_homog`, `mixedLimitDensity_homog`, `pdf_mixedLimitLoss_homog_ae_eq`,
  `rvValueAtRisk_homog_gaussian`, `homogLimitDensity_zero`), and analytical Value-at-Risk
  comparative statics (`strictMonoOn_valueAtRisk_greenDefaultProb`,
  `antitoneOn_valueAtRisk_greenWeight`, `strictAntiOn_valueAtRisk_greenWeight_scenario3`,
  `strictAntiOn_valueAtRisk_greenWeight_scenario1_gaussian`).
- `Papers/arxiv_2506_12510/PowerLaw.lean`: closed-form evaluation of $\int_1^N x^{-b}\,dx$ for
  $b \ne 1$, two-sided monotone sum–integral bounds for $\sum_{i=1}^N i^{-b}$, exact $O(N^{-1})$,
  $O(N^{-2(1-a)})$, and $O(1)$ scaling rates of `powerLawHHI N a`, vanishing concentration
  $\lim_{N \to \infty} \mathrm{HHI}_N(a) = 0$ for all $a \le 1$
  (`tendsto_powerLawHHI_zero_of_le_one`), exact $\zeta(2a)/\zeta(a)^2$ limit for $a > 1$
  (`tendsto_powerLawHHI_of_one_lt`), and closed-form counterexample
  $\lim_{N \to \infty} \mathrm{HHI}_N(2) = 2/5 \ne 1/3$ (`powerLawHHI_two_limit_counterexample`).
- `Papers/arxiv_2506_12510/PowerLawConvergence.lean`: end-to-end $L^2$, in-probability, and
  pointwise CDF convergence of non-uniform and scaled power-law ($a_b, a_g \le 1$) green–brown
  portfolios to `mixedLimitLoss` (`greenBrownLoss_powerLaw_tendsto_l2`,
  `greenBrownLoss_powerLaw_tendstoInMeasure`, `greenBrownLoss_powerLaw_tendsto_measureReal_Iic`),
  sharp Proposition 2.2(i) zero-correlation CDF counterexample
  (`greenBrownLoss_const_zero_rho_cdf_counterexample`), and joint benchmark on
  `(canonicalSampleSpace, canonicalMeasure)` (`canonical_powerLaw_greenBrown_benchmark`).

Reusable multivariate skew-normal foundations (density normalization, Sherman–Morrison rank-one
positive-definite updates, and Azzalini's half-normal additive convolution theorem) are formalized
in `PaperLib/Probability/Distributions/MultivariateSkewNormal.lean`.
