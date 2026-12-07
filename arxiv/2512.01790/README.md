# An hybrid stochastic Newton algorithm for logistic regression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and proof discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2512.01790v1`) of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for logistic regression"*, together with machine-checked counterexamples and amended statements.

---

### 1. Lipschitz Constant of the Logistic Variance Function $a(x) = \pi(x)(1 - \pi(x))$ and Taylor Remainder Constants

- **Source location**: `main.tex`, Appendix A, Equation (48) (lines 547–550, and line 553); Appendix B (line 831); Appendix C, Equation (100) (lines 898–900); and Appendix D, Equation (121) (lines 1017–1023).
- **Note**: Equation (48) states
  $$|a_n - a_n(\theta)| \le \frac{1}{12\sqrt{3}} \|\Phi_n\| \|\widehat{\theta}_{n-1} - \theta\|$$
  (repeated in Appendix B at line 831, before line 842 writes $\frac{1}{6\sqrt{3}}$). However, the derivative $a'(x) = \pi(x)(1 - \pi(x))(1 - 2\pi(x))$ satisfies
  $$\sup_{x \in \mathbb{R}} |a'(x)| = \max_{p \in [0, 1]} |p(1 - p)(1 - 2p)| = \frac{1}{6\sqrt{3}},$$
  attained at $p = \frac{1}{2} \mp \frac{1}{2\sqrt{3}}$, i.e. $x = \pm\log(2 + \sqrt{3})$. Hence the sharp global Lipschitz constant of $a$ is $\frac{1}{6\sqrt{3}}$, twice the constant $\frac{1}{12\sqrt{3}}$ written in Equation (48). Propagating this factor through the Taylor remainder integrals yields $\frac{d_\Phi^3}{12\sqrt{3}}$ instead of $\frac{d_\Phi^3}{24\sqrt{3}}$ in Appendix C Equation (100), and $\frac{d_\Phi^3}{36\sqrt{3}}$ (integrating $\int_0^1 t(1 - t)\,dt = \frac{1}{6}$, accounting for the omitted $(1 - t)$ Taylor weight in Appendix D Equation (117)) instead of $\frac{d_\Phi^3}{48\sqrt{3}}$ in Appendix D Equation (121).
- **Counterexample (`Defs.lean`)**: `Papers.arxiv_2512_01790.counterexample_eq48_one_twelfth_sqrt_three` proves that at $u = \log(2 + \sqrt{3})$ and $v = 0$,
  $$\frac{1}{12\sqrt{3}} |u - v| < |a(u) - a(v)|.$$
- **Amended statements (`Defs.lean`, `RiskCalculus.lean`)**:
  - `Papers.arxiv_2512_01790.abs_logisticVar_sub_le` proves $|a(u) - a(v)| \le \frac{1}{6\sqrt{3}} |u - v|$ for all $u, v \in \mathbb{R}$.
  - `Papers.arxiv_2512_01790.LogisticRegressionModel.norm_gradG_sub_hessianG_theta_le` proves $\|\nabla G(h) - \nabla^2 G(\theta)(h - \theta)\| \le \frac{d_\Phi^3}{12\sqrt{3}} \|h - \theta\|^2$.
  - `Papers.arxiv_2512_01790.LogisticRegressionModel.abs_riskG_sub_quadratic_le` proves $\big|G(h) - G(\theta) - \frac{1}{2}\langle h - \theta, \nabla^2 G(\theta)(h - \theta)\rangle\big| \le \frac{d_\Phi^3}{36\sqrt{3}} \|h - \theta\|^3$.

---

### 2. Measurability in the Conditional Expectation Step of Appendix A

- **Source location**: `main.tex`, Appendix A, Equations (28)–(30) (lines 456–472).
- **Note**: In bounding $\mathbb{E}[(1 + g_{n+1})^{-1}\nabla G(\widehat{\theta}_n)^T S_n^{-1} Z_{n+1} \mid \mathcal{F}_n]$, the proof splits into the cases $\nabla G(\widehat{\theta}_n)^T S_n^{-1} Z_{n+1} \ge 0$ and $< 0$ before taking conditional expectation with respect to $\mathcal{F}_n$. Because $Z_{n+1}$ is $\mathcal{F}_{n+1}$-measurable rather than $\mathcal{F}_n$-measurable, the sign of $\nabla G(\widehat{\theta}_n)^T S_n^{-1} Z_{n+1}$ is not $\mathcal{F}_n$-measurable and cannot be conditioned on directly.
- **Amended proof (`AlmostSureRiskDrift.lean`)**: Using the pathwise algebraic identity $(1 + g_{n+1})^{-1} = 1 - \frac{g_{n+1}}{1 + g_{n+1}}$ together with $\mathbb{E}[Z_{n+1} \mid \mathcal{F}_n] = \nabla G(\widehat{\theta}_n)$ a.s. (`condExp_stochGradZ_ae_eq`) and the deterministic Cauchy–Schwarz bound
  $$\frac{g_{n+1}}{1 + g_{n+1}} \big|\langle \nabla G(\widehat{\theta}_n), S_n^{-1} Z_{n+1} \rangle\big| \le 4 d_\Phi^2 \frac{c_{n+1}}{1 + g_{n+1}} \|S_n^{-1} \Phi_{n+1}\|^2,$$
  `Papers.arxiv_2512_01790.LogisticRegressionModel.condExp_risk_drift_ae` establishes the required one-step conditional risk recursion unconditionally.

---

### 3. Second-Order Taylor Remainder Weight in Appendix D

- **Source location**: `main.tex`, Appendix D, Equation (117) (line 997).
- **Note**: Equation (117) writes the second-order Taylor remainder $I_n = G(\widehat{\theta}_n) - G(\theta) - \frac{1}{2}(\widehat{\theta}_n - \theta)^T \nabla^2 G(\theta)(\widehat{\theta}_n - \theta)$ as $\frac{1}{2}\int_0^1 (\widehat{\theta}_n - \theta)^T (\nabla^2 G(\theta + t(\widehat{\theta}_n - \theta)) - \nabla^2 G(\theta))(\widehat{\theta}_n - \theta)\,dt$, omitting the factor $(1 - t)$ (and dividing by $2$ instead of integrating $1 - t$ with $\int_0^1 (1 - t)\,dt = \frac{1}{2}$).
- **Amended statement (`RiskCalculus.lean`)**: `Papers.arxiv_2512_01790.LogisticRegressionModel.riskG_sub_eq_integral` proves the exact identity with weight $(1 - t)$, yielding the sharp cubic bound `abs_riskG_sub_quadratic_le` with constant $\frac{d_\Phi^3}{36\sqrt{3}}$.

---

### 4. Step-Scale Condition $\alpha + \beta < 2$ in Theorem 3.2

- **Source location**: `main.tex`, Section 3, Theorem 3.2 (lines 266–279, Equation (13)).
- **Note**: Theorem 3.2 states the almost-sure convergence rate $\|\widehat{\theta}_n - \theta\|^2 = \mathcal{O}(\frac{\log n}{n})$ for general parameters $\alpha \ge 0$ and $\beta > 0$ without restricting $\alpha + \beta$. In Appendix B (lines 609–645), the proof specializes to $\alpha + \beta = 1$ (writing $\overline{S}_n \to S = \nabla^2 G(\theta)$ so the linear contraction coefficient $e = \frac{1}{\alpha + \beta}$ exceeds $\frac{1}{2}$ in lines 755–770). When $\alpha + \beta > 2$, the linear contraction rate $\frac{1}{\alpha + \beta}$ is strictly smaller than $\frac{1}{2}$, so the error decays slower than $n^{-1/(2(\alpha+\beta))} \gg \sqrt{\frac{\log n}{n}}$.
- **Counterexamples (`LargeStepCounterexample.lean`)**:
  - `Papers.arxiv_2512_01790.counterexample_th_rates_large_step` constructs an explicit one-dimensional `LogisticRegressionModel 1 (ℕ → Bool)` satisfying Assumptions 2.1 and 2.2 ($\theta = 0$, $\Phi_{n+1} \equiv e_0$, i.i.d. $\mathrm{Bernoulli}(1/2)$ responses $Y_{n+1}$, $\nabla^2 G(\theta) = \frac{1}{4} I_1 > 0$) at $\alpha = 0$, $\beta = 20$ ($\alpha + \beta = 20 > 2$) and $\widehat{\theta}_0 = e_0$, for which $\mathbb{E}[\|\widehat{\theta}_n - \theta\|^2] \ge c_0 (n + 1)^{-9/10}$ for all $n \ge 6400$, giving a counterexample to $\mathbb{E}[\|\widehat{\theta}_n - \theta\|^2] \le C \frac{\log n}{n}$.
  - `Papers.arxiv_2512_01790.counterexample_th_rates_large_step_ae` uses the same model with $\widehat{\theta}_0 = 2000 e_0$ to refute the literal almost-sure statement of Equation (13), proving under standard Lean axioms that $\neg\big(\text{a.s. } \exists C > 0,\, \forall n \ge 2,\, \|\widehat{\theta}_n - \theta\|^2 \le C \frac{\log n}{n}\big)$.
- **Amended statement (`ConvergenceRates.lean`)**: `Papers.arxiv_2512_01790.LogisticRegressionModel.hsna_th_rates` assumes $\alpha \ge 0$, $\beta > 0$, and $\alpha + \beta < 2$ (yielding $e = \frac{1}{\alpha + \beta} > \frac{1}{2}$), with `Papers.arxiv_2512_01790.LogisticRegressionModel.hsna_th_rates_unit_sum` specializing to the canonical $\alpha + \beta = 1$ regime.

## Source & Attribution

- **Title**: *An hybrid stochastic Newton algorithm for logistic regression*
- **Author(s)**: Bernard Bercu, Luis Fredes, Eméric Gbaguidi
- **Copyright**: Copyright © 2025 Bernard Bercu, Luis Fredes, Eméric Gbaguidi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01790 (`arXiv:2512.01790v1`); arXiv stat.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This repository directory provides a formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Bernard Bercu, Luis Fredes, and Eméric Gbaguidi, *"An hybrid stochastic Newton algorithm for logistic regression"* (`arXiv:2512.01790v1`).

All mathematical definitions, intermediate propositions, and main theorems in **Sections 1–3** and **Appendices A–D** are formalized in full detail on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Matrix (Fin d) (Fin d) ℝ`, `MeasureTheory.Filtration`, `Real.sigmoid`, `ProbabilityTheory.multivariateGaussian`, and `TauCeti.Probability.chiSquaredMeasure`). Section 4 of the preprint presents empirical simulation experiments and contains no mathematical theorems.

## Main Formalized Results

All public declarations reside in `namespace Papers.arxiv_2512_01790` and are re-exported by [`Papers/arxiv-2512.01790.lean`](Papers/arxiv_2512_01790/):

- **Logistic Risk Calculus & Sherman–Morrison Recursion** ([`Defs.lean`](Papers/arxiv_2512_01790/Defs.lean), [`RiskCalculus.lean`](Papers/arxiv_2512_01790/RiskCalculus.lean)):
  - Logistic link $\pi(x) = \mathrm{Real.sigmoid}(x)$ (`logisticLink`), logistic variance $a(x) = \pi(x)(1 - \pi(x))$ (`logisticVar`), sharp $\frac{1}{6\sqrt{3}}$-Lipschitz bound (`abs_logisticVar_sub_le`), and explicit counterexample (`counterexample_eq48_one_twelfth_sqrt_three`) to the constant $\frac{1}{12\sqrt{3}}$ in Appendix A Equation (48).
  - Rank-one Sherman–Morrison matrix inverse recursion (`shermanMorrisonInv`) and exact algebraic identities (`mul_shermanMorrisonInv`, `shermanMorrisonInv_mul`, `shermanMorrisonInv_mulVec_eq`, `trace_shermanMorrisonInv`).
  - Risk functional $G(h)$, gradient $\nabla G(h)$, Hessian $\nabla^2 G(h)$, gradient covariance identity $\Sigma(\theta) = \nabla^2 G(\theta)$ (`sigmaMatrix_eq_hessianG_theta`, Equation (5)), sharp Taylor remainder bounds (`norm_gradG_sub_hessianG_theta_le`, `abs_riskG_sub_quadratic_le`), and global quadratic coercivity (`exists_gradG_coercive_const`).
- **Theorem 3.1 — Almost Sure Convergence** ([`AlmostSureConvergence.lean`](Papers/arxiv_2512_01790/AlmostSureConvergence.lean)):
  - `LogisticRegressionModel.hsna_th_convps` (and component theorems `ae_tendsto_thetaHat`, `ae_tendsto_avgH`, `ae_tendsto_avgSigma`, `ae_tendsto_avgS`, `ae_tendsto_avgSInv`): under Assumptions 2.1 and 2.2, for all $\alpha \ge 0$ and $\beta > 0$,
    $$\widehat{\theta}_n \to \theta, \quad \overline{H}_n \to \nabla^2 G(\theta), \quad \overline{\Sigma}_n \to \nabla^2 G(\theta), \quad \overline{S}_n \to (\alpha+\beta)\nabla^2 G(\theta), \quad \overline{S}_n^{-1} \to (\alpha+\beta)^{-1}(\nabla^2 G(\theta))^{-1} \quad \text{a.s.}$$
- **Theorem 3.2 — Almost Sure Convergence Rates (Repaired for $\alpha + \beta < 2$)** ([`ConvergenceRates.lean`](Papers/arxiv_2512_01790/ConvergenceRates.lean), [`LargeStepCounterexample.lean`](Papers/arxiv_2512_01790/LargeStepCounterexample.lean)):
  - `LogisticRegressionModel.hsna_th_rates` and `LogisticRegressionModel.hsna_th_rates_unit_sum`: under Assumptions 2.1 and 2.2, for $\alpha \ge 0$, $\beta > 0$ with $\alpha + \beta < 2$ (and in particular $\alpha + \beta = 1$),
    $$\|\widehat{\theta}_n - \theta\|^2 = \mathcal{O}\!\left(\frac{\log n}{n}\right), \quad \|\overline{S}_n - (\alpha+\beta)\nabla^2 G(\theta)\|^2 = \mathcal{O}\!\left(\frac{\log n}{n}\right), \quad \|\overline{S}_n^{-1} - (\alpha+\beta)^{-1}(\nabla^2 G(\theta))^{-1}\|^2 = \mathcal{O}\!\left(\frac{\log n}{n}\right) \quad \text{a.s.}$$
  - `counterexample_th_rates_large_step` and `counterexample_th_rates_large_step_ae` ([`LargeStepCounterexample.lean`](Papers/arxiv_2512_01790/LargeStepCounterexample.lean)) prove that both the $L^2$ expectation bound and the literal almost-sure $\mathcal{O}(\frac{\log n}{n})$ rate fail when $\alpha + \beta > 2$ (specifically at $d = 1$, $\alpha = 0$, $\beta = 20$).
- **Theorem 3.3 — Asymptotic Normality & Excess-Risk CLT** ([`AsymptoticNormality.lean`](Papers/arxiv_2512_01790/AsymptoticNormality.lean), Equation (17)):
  - `LogisticRegressionModel.hsna_th_clt`: under Assumptions 2.1 and 2.2, for $\alpha \ge 0$, $\beta > 0$ with $\alpha + \beta = 1$,
    $$\sqrt{n}(\widehat{\theta}_n - \theta) \xrightarrow{\mathcal{L}} \mathcal{N}_d\!\left(0, (\nabla^2 G(\theta))^{-1}\right).$$
  - `LogisticRegressionModel.hsna_excess_risk_clt`: under the same hypotheses,
    $$n\big(G(\widehat{\theta}_n) - G(\theta)\big) \xrightarrow{\mathcal{L}} \frac{1}{2}\chi^2(d).$$
- **Theorem 3.4 — Quadratic Strong Law** ([`QuadraticStrongLaw.lean`](Papers/arxiv_2512_01790/QuadraticStrongLaw.lean)):
  - `LogisticRegressionModel.hsna_th_qsl_param`, `LogisticRegressionModel.hsna_th_qsl_risk`, and `LogisticRegressionModel.hsna_th_qsl`: under Assumptions 2.1 and 2.2, for $\alpha \ge 0$, $\beta > 0$ with $\alpha + \beta = 1$,
    $$\lim_{n\to\infty}\frac{1}{\log n}\sum_{k=1}^n (\widehat{\theta}_k - \theta)(\widehat{\theta}_k - \theta)^T = (\nabla^2 G(\theta))^{-1} \quad \text{a.s.}, \qquad \lim_{n\to\infty}\frac{1}{\log n}\sum_{k=1}^n \big(G(\widehat{\theta}_k) - G(\theta)\big) = \frac{d}{2} \quad \text{a.s.}$$
- **Non-Vacuity Witness & Sharpness Counterexamples** ([`Examples.lean`](Papers/arxiv_2512_01790/Examples.lean), [`LargeStepModel.lean`](Papers/arxiv_2512_01790/LargeStepModel.lean), [`LargeStepCounterexample.lean`](Papers/arxiv_2512_01790/LargeStepCounterexample.lean)):
  - `exists_logisticRegressionModel_witness` constructs a concrete two-dimensional probability space (`ℕ → Bool` equipped with the fair coin product measure) inhabiting `LogisticRegressionModel 2 (ℕ → Bool)` with $\nabla^2 G(\theta) = \frac{1}{8} I_2 > 0$.

## Module Structure

| Module | Paper Section / Appendix | Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2512_01790/Defs.lean) | Sections 1–2, App. A Eq. (48) | Logistic link/variance, sharp $\frac{1}{6\sqrt{3}}$ Lipschitz bound, Sherman–Morrison identities, `LogisticRegressionModel`, HSNA recursion |
| [`RiskCalculus.lean`](Papers/arxiv_2512_01790/RiskCalculus.lean) | Section 2, Apps. A–D | Taylor-integral identities for $G$, $\nabla G$, $\nabla^2 G$; $\Sigma(\theta) = \nabla^2 G(\theta)$; Lipschitz Hessian; coercivity |
| [`MartingalePrep.lean`](Papers/arxiv_2512_01790/MartingalePrep.lean) | Appendices A–D | Conditional expectation identities for $Z_{n+1}$ and rank-one weights |
| [`AlmostSureRiskDrift.lean`](Papers/arxiv_2512_01790/AlmostSureRiskDrift.lean) | Appendix A | One-step conditional risk drift inequality and summability of $\mathrm{Tr}(S_{n-1}^{-1}\Phi_n\Phi_n^T S_{n-1}^{-1})$ |
| [`AlmostSureConvergence.lean`](Papers/arxiv_2512_01790/AlmostSureConvergence.lean) | Section 3 Theorem 3.1, App. A | Almost-sure convergence of $\widehat{\theta}_n$, $\overline{H}_n$, $\overline{\Sigma}_n$, $\overline{S}_n$, and $\overline{S}_n^{-1}$ (`hsna_th_convps`) |
| [`MartingaleRates.lean`](Papers/arxiv_2512_01790/MartingaleRates.lean) | Appendix B | Freedman-type concentration rates for $M_n$ and $T_n$, plus Cesàro recurrence (`cesaro_rate_sqrt_log_div`) |
| [`ConvergenceRates.lean`](Papers/arxiv_2512_01790/ConvergenceRates.lean) | Section 3 Theorem 3.2, App. B | Almost-sure $\mathcal{O}(\frac{\log n}{n})$ rates for $\widehat{\theta}_n - \theta$, $\overline{S}_n$, and $\overline{S}_n^{-1}$ (`hsna_th_rates`) under $\alpha + \beta < 2$ |
| [`RemainderRates.lean`](Papers/arxiv_2512_01790/RemainderRates.lean) | Appendix C | Sharp $o(n^{-1/2})$ remainder bound (`ae_tendsto_sqrt_mul_remainderDelta_zero`) for $\Delta_n$ |
| [`AsymptoticNormality.lean`](Papers/arxiv_2512_01790/AsymptoticNormality.lean) | Section 3 Theorem 3.3, App. C | Martingale Lindeberg CLT for $n^{-1/2}M_n$, Theorem 3.3 (`hsna_th_clt`), and excess-risk CLT (`hsna_excess_risk_clt`) |
| [`QuadraticStrongLawPrep.lean`](Papers/arxiv_2512_01790/QuadraticStrongLawPrep.lean) | Appendix D | Kronecker's lemma, logarithmic Cesàro law, $L^2$ and law-of-the-iterated-logarithm martingale bounds |
| [`MartingaleQSLPrep.lean`](Papers/arxiv_2512_01790/MartingaleQSLPrep.lean) | Appendix D | Truncated inverse matrices $\widetilde{S}_{k-1}^{-1}$ and conditional covariance of $M_n$ increments |
| [`MartingaleQSL.lean`](Papers/arxiv_2512_01790/MartingaleQSL.lean) | Appendix D | Matrix quadratic strong law $\frac{1}{\log n}\sum_{k=1}^n M_k M_k^T \to (\nabla^2 G(\theta))^{-1}$ a.s. |
| [`QuadraticStrongLaw.lean`](Papers/arxiv_2512_01790/QuadraticStrongLaw.lean) | Section 3 Theorem 3.4, App. D | Parameter and excess-risk quadratic strong laws (`hsna_th_qsl_param`, `hsna_th_qsl_risk`, `hsna_th_qsl`) |
| [`Examples.lean`](Papers/arxiv_2512_01790/Examples.lean) | Section 2 | Fair-coin product space on `ℕ → Bool` and two-dimensional non-vacuity witness (`exists_logisticRegressionModel_witness`) |
| [`LargeStepModel.lean`](Papers/arxiv_2512_01790/LargeStepModel.lean) | Section 3 Theorem 3.2 | One-dimensional Bernoulli counterexample model, Markov step formula, and exponential lower tail bound |
| [`LargeStepCounterexample.lean`](Papers/arxiv_2512_01790/LargeStepCounterexample.lean) | Section 3 Theorem 3.2 | $L^2$ and literal almost-sure large-step counterexamples (`counterexample_th_rates_large_step`, `counterexample_th_rates_large_step_ae`) for $\alpha + \beta > 2$ |
