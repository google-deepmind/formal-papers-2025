# Inequality and Mobility in a Minimal Model for Evolving Income Distributions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Scott A. McKinley & Gary A. Hoover**, *Inequality and Mobility in a
Minimal Model for Evolving Income Distributions* (`arXiv:2503.17375v1`), proved strictly under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) across shared `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Formalization Notes

All discrepancies below refer to the compiled LaTeX source `income_ineq.tex` of
Scott A. McKinley and Gary A. Hoover, *Inequality and Mobility in a Minimal Model for Evolving
Income Distributions* (`arXiv:2503.17375v1`). Each item is verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with both a concrete counterexample refuting the
printed display and the amended theorem.

### 1. Missing factor `q` in the no-mixing curved-`R(p)` density (`prop:curved-rp-nomix`)

- **Source location**: `income_ineq.tex:498` (`arXiv:2503.17375v1`).
- **Printed display**:
  $$f(x, t) = \frac{f_0(q) e^{-\alpha(F_0(q)) t}}{1 + \alpha'(F_0(q)) f_0(q) t}.$$
- **Amended formula**: Differentiating $x = e^{\alpha(F_0(q)) t} q$ with respect to $q$ yields
  $\partial_q x = e^{\alpha(F_0(q)) t}\bigl(1 + \alpha'(F_0(q))\, q\, f_0(q)\, t\bigr)$, so
  $$f(x, t) = \partial_x\bigl(F_0(q(x, t))\bigr)
    = \frac{f_0(q) e^{-\alpha(F_0(q)) t}}{1 + \alpha'(F_0(q))\, q\, f_0(q)\, t}.$$
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2503_17375.curvedNoMixPDF_missing_q_counterexample`
    (`Papers/arxiv-2503.17375/CurvedGrowth.lean`), using `R(p) = 100 (e^p - 1)`,
    `f₀ = logNormalPDFReal 0 1`, `t = 1`, and `q = e`.
  - Repaired density & derivative: `Papers.arxiv_2503_17375.curvedNoMixPDF`,
    `Papers.arxiv_2503_17375.curvedNoMixPDF_eq_deriv_curvedNoMixCDF`.

### 2. Sign flip in the quantile ODE (`prop:curved-rp-meas`, `eq:ode-quantile`)

- **Source location**: `income_ineq.tex:533, 554–555` (`arXiv:2503.17375v1`).
- **Printed display**:
  $$\frac{\mathrm{d}}{\mathrm{d}t}\ln Q_p(t) = (\alpha(p) - 2\beta) + \beta Q_p(t)\frac{f'(Q_p(t), t)}{f(Q_p(t), t)}.$$
- **Amended formula**: From $\partial_t F + (\alpha(F) - 2\beta) x \partial_x F = \beta x^2 \partial_{xx} F$
  and $0 = f(Q_p, t)\dot Q_p + \partial_t F(Q_p, t)$, we have
  $-\partial_t F = (\alpha(p) - 2\beta) Q_p f - \beta Q_p^2 f'$. The proof at `income_ineq.tex:554–555`
  omitted the negation on the second-derivative term, flipping `-` to `+`:
  $$\frac{\mathrm{d}}{\mathrm{d}t}\ln Q_p(t) = (\alpha(p) - 2\beta) - \beta Q_p(t)\frac{f'(Q_p(t), t)}{f(Q_p(t), t)}.$$
  (Note: the derivation of `eq:ode-income` at `income_ineq.tex:569, 574–575` has two self-canceling
  sign omissions; the displayed equation `eq:ode-income` at line 538 holds as printed and is proved
  in `Papers.arxiv_2503_17375.curved_lowerPercentileIncome_ode`.)
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2503_17375.curved_quantile_ode_wrong_sign_counterexample`
    (`Papers/arxiv-2503.17375/MomentDynamics.lean`), using the exact flat log-normal solution
    (`R_* = 0`, `V = 100`, `σ₀ = 1`, `p = 1/2`, `t = 1`), where `d/dt ln Q_{1/2}(1) = -β` while the
    printed formula evaluates to `-3β`.
  - Amended theorem: `Papers.arxiv_2503_17375.curved_quantile_ode`.

### 3. Unshifted initial time `t₀` in flat-`R(p)` mobility (`prop:lognormal-mobility`)

- **Source location**: `income_ineq.tex:411, 415` (`arXiv:2503.17375v1`).
- **Printed display**: Defines `ρ(τ) = 2β / (σ₀² + 2β T₁)` and evaluates `ρ(T₁)` for general
  `t₀ ≥ 0` (after setting `t₀ = 0` "without loss of generality" inside the proof at line 419).
- **Amended formula**: When the population starts at `t₀ ≥ 0`, the log-variance at time `T₁ ≥ t₀`
  is `σ₀² + 2β(T₁ - t₀)`, giving
  $$\rho(T_1 - t_0) = \frac{2\beta}{\sigma_0^2 + 2\beta(T_1 - t_0)}$$
  and matching the printed expression when `t₀ = 0`.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2503_17375.flatLogNormal_mobility_t0_counterexample`
    (`Papers/arxiv-2503.17375/FlatGrowth.lean`), evaluated at `t₀ = 1, T₁ = 1, T₂ = 2, P₁ = 20, P₂ = 50, σ₀ = 1, V = 100`.
  - Amended theorem: `Papers.arxiv_2503_17375.flatLogNormal_mobility_eq` (and `t₀ = 0` case
    `Papers.arxiv_2503_17375.flatLogNormal_mobility_eq_zero_t0`).

### 4. Missing factor `E(X)²` in log-normal variance–mean–median identity

- **Source location**: `income_ineq.tex:256` (`arXiv:2503.17375v1`).
- **Printed display**: $\mathrm{Var}(X) = (E(X) / \mathrm{Med}(X))^2 - 1$.
- **Amended formula**: Since $E(X) / \mathrm{Med}(X) = e^{\sigma^2 / 2}$ and
  $\mathrm{Var}(X) = (e^{\sigma^2} - 1) e^{2\mu + \sigma^2}$,
  $$\mathrm{Var}(X) = E(X)^2\left(\left(\frac{E(X)}{\mathrm{Med}(X)}\right)^2 - 1\right).$$
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2503_17375.lognormal_var_ratio_missing_mean_sq_counterexample`
    (`Papers/arxiv-2503.17375/Defs.lean`).
  - Amended identity: `Papers.arxiv_2503_17375.lognormal_var_eq_mean_sq_mul_ratio`.

### 5. Missing square in the Mean/Gini log-normal estimator (`tab:lognormal-init`)

- **Source location**: `income_ineq.tex:660` (`arXiv:2503.17375v1`).
- **Printed display**: $\hat\mu = \ln(E(X)) - \Phi^{-1}\!\left(\frac{\mathrm{Gini}(X) + 1}{2}\right)$.
- **Amended formula**: Since $\hat\sigma = \sqrt{2}\,\Phi^{-1}((\mathrm{Gini}(X) + 1)/2)$ and
  $\ln(E(X)) = \mu + \sigma^2 / 2$, the term subtracted from $\ln(E(X))$ is $\hat\sigma^2 / 2$:
  $$\hat\mu = \ln(E(X)) - \left(\Phi^{-1}\!\left(\frac{\mathrm{Gini}(X) + 1}{2}\right)\right)^{\!2}.$$
  (The numerical fits reported elsewhere in `tab:lognormal-init` and `tab:results` agree with the
  squared formula.)
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2503_17375.fitMeanGini_missing_sq_counterexample` and
    `Papers.arxiv_2503_17375.fitMeanGini_missing_sq_not_forall`
    (`Papers/arxiv-2503.17375/LogScaleTransform.lean`).
  - Repaired estimator: `Papers.arxiv_2503_17375.fitMeanGini`,
    `Papers.arxiv_2503_17375.fitMeanGini_spec`.

### 6. Lower integration limit `0` vs `-∞` in the log-scale CDF (`app:numerical:H`)

- **Source location**: `income_ineq.tex:885, 889` (`arXiv:2503.17375v1`).
- **Printed display**: Writes $H(y, t) = \int_0^y h(\upsilon, t)\,\mathrm{d}\upsilon$ and invokes
  $h(0, t) = \partial_y h(0, t) = 0$.
- **Amended formula**: Under $x = \psi_t(y) = e^{\sigma_0 y + \mu_0 + (a - \beta) t}$, $x \to 0^+$
  corresponds to $y \to -\infty$ rather than $y = 0$, so
  $$H(y, t) = \int_{-\infty}^y h(\upsilon, t)\,\mathrm{d}\upsilon,
  \qquad \lim_{y \to -\infty} h(y, t) = \lim_{y \to -\infty} \partial_y h(y, t) = 0.$$
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2503_17375.logCDF_zero_lower_limit_counterexample` and
    `Papers.arxiv_2503_17375.logCDF_zero_lower_limit_not_forall`
    (`Papers/arxiv-2503.17375/LogScaleTransform.lean`).
  - Amended identity & PDE derivation: `Papers.arxiv_2503_17375.logCDFTransform_eq_integral_Iic`,
    `Papers.arxiv_2503_17375.logCDFPDE_of_logPDFPDE`.

### 7. Initial time index in the PDF PDE initial condition (`defn:pde-model`)

- **Source location**: `income_ineq.tex:190` vs `189, 200, 262` (`arXiv:2503.17375v1`).
- **Printed display**: Line 190 writes $f(x, 0) = f_0(x)$ for $x \ge 0$, whereas the PDE at line
  189 is posed for $t > t_0$, the CDF initial condition at line 200 is $F(x, t_0) = \int_0^x f_0(\xi)\,\mathrm{d}\xi$,
  and `a:lognormal-init` at line 262 sets the initial condition at $t_0$.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2503_17375.incomePDFSolution_t0_ic_counterexample`
    (`Papers/arxiv-2503.17375/FlatGrowth.lean`).
  - Amended formulation: `Papers.arxiv_2503_17375.IsIncomePDFSolution`
    (`Papers/arxiv-2503.17375/Defs.lean`) places the initial condition uniformly at `f x t₀ = f₀ x`.

### 8. Unshifted initial time `t₀` in the log-normal PDE statement (`prop:lognormal-main`)

- **Source location**: `income_ineq.tex:290` (`arXiv:2503.17375v1`).
- **Printed statement**: Following line 283 ($X(t) \sim \mathrm{LogNorm}(\mu(t - t_0), \sigma^2(t - t_0))$),
  line 290 states that the functions $f(x, t)$ and $F(x, t)$ given by `defn:pde-model` are the pdf
  and cdf of the $\mathrm{LogNorm}(\mu(t), \sigma^2(t))$ distribution (omitting the `- t₀` shift).
- **Amended formula**: Under `defn:pde-model`, `eq:defn-pde-cdf`, and `a:lognormal-init`, $f(x, t)$
  and $F(x, t)$ are the pdf and cdf of $\mathrm{LogNorm}(\mu(t - t_0), \sigma^2(t - t_0))$ for
  $t \ge t_0$, matching line 283 and agreeing with $\mathrm{LogNorm}(\mu(t), \sigma^2(t))$ when
  $t_0 = 0$.
- **Formalized counterexample & repair**:
  - Counterexample: `Papers.arxiv_2503_17375.flatLogNormal_unshifted_pde_counterexample`
    (`Papers/arxiv-2503.17375/FlatGrowth.lean`), giving a counterexample to both `IsIncomePDFSolution` /
    `IsIncomeCDFSolution` of the unshifted functions at $t_0 = 1$ and equality with `flatPDF` /
    `flatCDF` at $t = 2 > t_0$.
  - Amended definitions & theorems: `Papers.arxiv_2503_17375.flatLogNormalMeasure`,
    `Papers.arxiv_2503_17375.flatPDF`, `Papers.arxiv_2503_17375.flatCDF`,
    `Papers.arxiv_2503_17375.flatLogNormal_isIncomePDFSolution`, and
    `Papers.arxiv_2503_17375.flatLogNormal_isIncomeCDFSolution`.

## Source & Attribution

- **Title**: *Inequality and Mobility in a Minimal Model for Evolving Income Distributions*
- **Author(s)**: Scott A. McKinley, Gary A. Hoover
- **Copyright**: Copyright © 2025 Scott A. McKinley, Gary A. Hoover (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17375 (`arXiv:2503.17375v1`); arXiv physics.soc-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes every compiled mathematical definition, assumption,
  proposition, theorem, corollary, PDE/SDE derivation, estimator identity, and Appendix A
  transformation in `arXiv:2503.17375v1`. Empirical US Census regressions, Strang-splitting
  numerical simulations, and fitted parameter/simulation tables (Tables 2, 4 empirical QRS values,
  5, and 6; Table 1 is terminology) are reported empirical/numeric data rather than theorems, while
  their analytical residual scores (`QRS`, `GICRS`), exact parameter inversion formulas, mean
  calibration equations (`eq:699-703`), and cohort PDE/SDE (`eq:767-773`) are formalized in full.
- **Source discrepancies repaired (`## Formalization Notes`)**: Eight minor formula/sign/index discrepancies in
  `arXiv:2503.17375v1` are shown not to hold as stated by standard-Lean-axioms counterexamples and proved in
  sharp amended form; see `## Formalization Notes`.

## Module Map

### Paper Formalization (`Papers/arxiv-2503.17375/`)
- [`Papers/arxiv-2503.17375.lean`](Papers/arxiv_2503_17375/) — Top-level umbrella export.
- [`Defs.lean`](Papers/arxiv_2503_17375/Defs.lean) — Section 1.2 (`growthIncidenceCurve`, `measureGIC`, `mobility`,
  `measureMobility`, `cohortMobility`), Section 2 (`infinitesimalMean`, `infinitesimalVar`,
  `IsAdmissibleGrowthVar`, `IsAdmissibleInitialPDF`, `isAdmissibleInitialPDF_logNormalPDFReal`,
  `IsIncomePDFSolution`, `IsIncomeCDFSolution`, `incomeCDFPDE_of_pdfPDE`,
  `mass_conservation_of_pdfPDE`, `mass_conservation_eq_one_of_pdfPDE`, `IsAgentIncomeProcess`),
  Section 3 log-normal variance identity (`lognormal_var_eq_mean_sq_mul_ratio` + counterexample),
  and Section 4 residual scores (`quantileResidualScore`, `gicResidualScore`).
- [`FlatGrowth.lean`](Papers/arxiv_2503_17375/FlatGrowth.lean) — Section 3.1 exact GBM/log-normal analysis
  (`isAgentIncomeProcess_gbm`, `gbm_eq_indist_of_isAgentIncomeProcess`, `hasLaw_gbm`,
  `hasLaw_of_isAgentIncomeProcess_flat`, `flatLogNormal_isIncomePDFSolution`,
  `flatLogNormal_isIncomeCDFSolution`, `flatLogNormal_unshifted_pde_counterexample`,
  `incomePDFSolution_t0_ic_counterexample`, `flatGrowth_wiener_witness`, `flatLogNormal_mean`,
  `flatLogNormal_median`, `flatLogNormal_gini`, `flatLogNormal_quantile`, `oneYearGrowth_mean`,
  `oneYearGrowth_var`, `oneYearGrowth_sd`, `flatLogNormal_gic`, repaired `flatLogNormal_mobility_eq`
  + `t₀ > 0` counterexample, and limits `flatLogNormal_mobility_tendsto_tau_atTop` / `_T_atTop`).
- [`CurvedGrowth.lean`](Papers/arxiv_2503_17375/CurvedGrowth.lean) — Section 3.2 no-mixing (`V = 0`) curved-`R(p)`
  characteristics (`curvedCharMap`, `curvedCharPreimage`, `curvedNoMixCDF`, `curvedNoMixPDF`,
  `curvedNoMix_quantile_eq`, `curvedNoMixPDF_eq_deriv_curvedNoMixCDF`, `curvedNoMixCDF_pde`,
  `curvedNoMixCDF_isIncomeCDFSolution`, and missing-`q` counterexample).
- [`MomentDynamics.lean`](Papers/arxiv_2503_17375/MomentDynamics.lean) — Section 3.3 lower-percentile income
  (`lowerPercentileIncome`, `lowerPercentileIncome_eq_sub_integral`), repaired quantile ODE
  (`curved_quantile_ode` + `+`-sign counterexample), lower-percentile income ODE
  (`curved_lowerPercentileIncome_ode`), mean-income ODE (`curved_mean_ode`, proved without extra
  `x^3 f' → 0` tail assumptions), and `curved_mean_ode_witness`.
- [`LogScaleTransform.lean`](Papers/arxiv_2503_17375/LogScaleTransform.lean) — Appendix A log-scale transformations,
  Itô SDE (`isItoProcess_logTransform`, `log_indist_of_const_growth`), log-scale PDF/CDF PDEs
  (`logPDFPDE_of_incomePDFPDE`, repaired `-∞` CDF PDE `logCDFPDE_of_logPDFPDE` + `∫_0^y`
  counterexample), porous-media form (`logCDFPDE_porous_media`), Section 4.1 parameter estimators
  (`fitMeanMedian_spec`, repaired `fitMeanGini_spec` + missing-square counterexample,
  `fitMedianGini_spec`, `exp_mean_fittedAlpha`), and Section 4.2 cohort SDE/PDE
  (`IsCohortIncomeProcess`, `IsCohortPDFSolution`, `isItoProcess_logTransform_cohort`,
  `cohortLogPDFPDE_of_cohortPDFSolution`).

### Reusable Library Addition (`PaperLib/`)
- [`PaperLib/Probability/Distributions/LogNormalGini.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/LogNormalGini.lean)
  — Closed-form Gini mean difference and Gini index for `TauCeti.Probability.logNormalMeasure`
  (`giniMeanDiff_logNormalMeasure`, `giniIndex_logNormalMeasure`, error-function representations,
  positivity/range bounds, strict monotonicity in log-variance, location invariance, and witness).
