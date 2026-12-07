# Lean 4 Formalization of `arXiv:2503.14447v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of A. Felipe, M. Jaenada, P. Miranda, and L. Pardo, *"Robust tests for log-logistic
models based on minimum density power divergence estimators"* (`arXiv:2503.14447v1`, source file
`TestWaldLL.tex`), in Lean 4 (`v4.36.0`, `module` system).

## Formalization Notes

This document records verified statement discrepancies between the literal formulas or claims in
`TestWaldLL.tex` (`arXiv:2503.14447v1`, A. Felipe, M. Jaenada,
P. Miranda, L. Pardo, *Robust tests for log-logistic models based on minimum density power
divergence estimators*, CC BY 4.0) and the mathematically valid formulas formalized in Lean 4
inside `namespace Papers.arxiv_2503_14447`.

All 13 items below are minor typographical or algebraic discrepancies in intermediate or displayed
equations for which the exact mathematical intention is unambiguous and all downstream results hold
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). For each item, the
formalization commits a zero-`sorry`, standard-Lean-axioms refutation theorem for the literal
printed expression alongside the verified repair.

Note on source numbering: in `TestWaldLL.tex`, the Definition, Theorem, and Proposition
environments share a single compiled counter (yielding Definition 1, Theorem 2, Definition 3,
Theorem 4, Proposition 5, Proposition 6, Theorem 7, and Definitions 8–10); Eq. (12) in Definition 1
(line 365, Section 3.1) and Eq. (20) in Definition 3 (line 503, Section 3.2) share a duplicate
internal LaTeX label in the source, and several displayed equations are unnumbered. Line numbers
below refer directly to `TestWaldLL.tex` in `arXiv:2503.14447v1`.

---

### 1. Section 1: MLE Score System (`TestWaldLL.tex:73–80`, unnumbered display)

- **Printed statement**: Lines 76–77 write the two maximum likelihood score equations as
  $$\frac{2\beta}{\alpha}\sum_{i=1}^n \log x_i - 2\sum_{i=1}^n \log\!\left(1 + \left(\frac{x_i}{\alpha}\right)^\beta\right) = 0, \qquad -\frac{n}{\beta} - n\log\alpha + \sum_{i=1}^n \log x_i - 2\sum_{i=1}^n \frac{(x_i/\alpha)^\beta \log(x_i/\alpha)}{1 + (x_i/\alpha)^\beta} = 0.$$
- **Note**: In the first equation, the term $\frac{2\beta}{\alpha}\sum_{i=1}^n \log x_i - 2\sum_{i=1}^n \log(1 + (x_i/\alpha)^\beta)$ appears in place of $\frac{2\beta}{\alpha}\sum_{i=1}^n \frac{(x_i/\alpha)^\beta}{1 + (x_i/\alpha)^\beta}$. In the second equation, the leading term has sign $-n/\beta$ in place of $+n/\beta$.
- **Refutation (`Papers/arxiv_2503_14447/LogLogisticModel.lean`)**: `Papers.arxiv_2503_14447.mleScoreAlphaPaper` and `Papers.arxiv_2503_14447.mleScoreBetaPaper` are refuted on the positive sample $n = 1$, $(\alpha, \beta) = (1, 1)$, $X = (1)$ by `Papers.arxiv_2503_14447.mleScoreDisplay_ne_score_witness`.
- **Repair (`Papers/arxiv_2503_14447/LogLogisticModel.lean`)**: `Papers.arxiv_2503_14447.sum_logPdfDerivAlpha_eq` and `Papers.arxiv_2503_14447.sum_logPdfDerivBeta_eq`.

### 2. Section 2: Kullback–Leibler Divergence Limit at $\tau = 0$ (`TestWaldLL.tex:124`, unnumbered display)

- **Printed statement**: Line 124 writes $d_0(g, f) = \int g(x)\log f(x)\,dx$.
- **Note**: The $\tau \to 0^+$ limit of the density power divergence $d_\tau(g, f)$ is the Kullback–Leibler divergence $\int g(x)\log(g(x)/f(x))\,dx$; line 124 omits the $g(x)\log g(x)$ term and the minus sign on $\log f(x)$.
- **Refutations (`Papers/arxiv_2503_14447/DensityPowerDivergence.lean`)**: `Papers.arxiv_2503_14447.densityPowerDivergence_zero_ne_int_g_log_f` (on `Bool` with counting measure and $g = f = (1/3, 2/3)$) and `Papers.arxiv_2503_14447.densityPowerDivergence_zero_pos_and_int_g_log_f_neg` (on $(0, 1)$ with Lebesgue measure and distinct densities $g \neq f$).
- **Repair (`Papers/arxiv_2503_14447/DensityPowerDivergence.lean`)**: `Papers.arxiv_2503_14447.densityPowerDivergence` at $\tau = 0$ and `Papers.arxiv_2503_14447.densityPowerDivergence_zero_eq_kl`.

### 3. Section 2: Missing $1/n$ Normalization in Empirical DPD Criterion (`TestWaldLL.tex:160`, Eq. (5))

- **Printed statement**: Line 160 (Eq. (5)) writes $\int f_\theta^{1+\tau}(x)\,dx - \left(1 + \frac{1}{\tau}\right)\sum_{i=1}^n f_\theta^\tau(X_i)$.
- **Note**: The averaging factor $1/n$ before $\sum_{i=1}^n f_\theta^\tau(X_i)$ is omitted in Eq. (5) (and restored in Eq. (6), which multiplies through by $-n^{-1}$ to define $H_{n,\tau}(\theta)$). Without $1/n$, minimizing Eq. (5) is not equivalent to maximizing $H_{n,\tau}(\theta)$ for $n \ge 2$.
- **Refutation (`Papers/arxiv_2503_14447/MinimumDPDCriterion.lean`)**: `Papers.arxiv_2503_14447.unnormalizedEmpiricalDPDCriterion` is refuted for $n = 2$, $\tau = 1$ by `Papers.arxiv_2503_14447.unnormalizedEmpiricalDPDCriterion_not_equiv`.
- **Repair (`Papers/arxiv_2503_14447/MinimumDPDCriterion.lean`)**: `Papers.arxiv_2503_14447.empiricalDPDCriterion` and `Papers.arxiv_2503_14447.isMaxOn_empiricalDPDObjective_iff_isMinOn_empiricalDPDCriterion`.

### 4. Section 2: Closed-Form Formula for $\xi_\tau(\beta)$ (`TestWaldLL.tex:307–312`, Eq. (10), item (ii))

- **Printed statement**: Lines 307–312 display $\xi_\tau(\beta)$ with $+$ signs and uncancelled digamma weights.
- **Note**: The true integral $\xi_\tau(\beta) = \int_0^\infty (\partial_\beta \log f_{\alpha,\beta}(x)) f_{\alpha,\beta}(x)^{1+\tau}\,dx$ simplifies to
  $$\frac{\beta^{\tau - 1}}{\alpha^\tau}\operatorname{B}(p, q)\,\frac{\tau}{\tau + 1}\left(1 + \frac{\psi(q) - \psi(p)}{\beta}\right), \qquad p = \frac{\beta\tau + \tau + \beta}{\beta},\; q = \frac{\beta\tau - \tau + \beta}{\beta},$$
  which vanishes at $\tau = 0$, whereas the printed formula fails to vanish at $\tau = 0$ and differs even for $\tau = 1$.
- **Refutations (`Papers/arxiv_2503_14447/LogLogisticIntegrals.lean`)**: `Papers.arxiv_2503_14447.xiBetaPaper` is refuted at $(\tau, \alpha, \beta) = (1, 1, 2)$ by `Papers.arxiv_2503_14447.xiBetaPaper_ne_xiBeta_witness` and at $(1, 1, 1)$ by `Papers.arxiv_2503_14447.xiBetaPaper_ne_xiBeta_at_one`.
- **Repair (`Papers/arxiv_2503_14447/LogLogisticIntegrals.lean`)**: `Papers.arxiv_2503_14447.xiBeta` and `Papers.arxiv_2503_14447.integral_logPdfDerivBeta_mul_rpow`.

### 5. Section 3.1: Classical Simple-Null Wald Statistic (`TestWaldLL.tex:353`, unnumbered display)

- **Printed statement**: Line 353 writes the classical MLE Wald statistic as
  $$W_n(\alpha_0, \beta_0) = n(\widehat{\boldsymbol{\theta}}_0 - \boldsymbol{\theta}_0)^T \boldsymbol{I}^{-1}(\boldsymbol{\theta}_0)(\widehat{\boldsymbol{\theta}}_0 - \boldsymbol{\theta}_0).$$
- **Note**: Because the asymptotic covariance of the MLE is $\boldsymbol{\Sigma}_0(\boldsymbol{\theta}_0) = \boldsymbol{I}^{-1}(\boldsymbol{\theta}_0)$, the precision matrix in the Wald quadratic form is $\boldsymbol{I}(\boldsymbol{\theta}_0)$, not $\boldsymbol{I}^{-1}(\boldsymbol{\theta}_0)$.
- **Refutations (`Papers/arxiv_2503_14447/WaldSimpleTests.lean`)**: `Papers.arxiv_2503_14447.waldSimpleJointPaperZero` is refuted at $(\alpha_0, \beta_0) = (1, 5)$ by `Papers.arxiv_2503_14447.not_tendstoInDistribution_waldSimpleJointPaperZero_of_isEmpiricalMaximizerOn` and `Papers.arxiv_2503_14447.not_tendstoInDistribution_waldSimpleJointPaperZero_mdpdeJointOn`.
- **Repair (`Papers/arxiv_2503_14447/WaldSimpleTests.lean`)**: `Papers.arxiv_2503_14447.waldSimpleJointStat_zero_eq_classical` and `Papers.arxiv_2503_14447.tendstoInDistribution_waldSimpleJointStat_chiSquared_two`.

### 6. Section 3.1 & 3.2: Fraser Power Consistency Display (`TestWaldLL.tex:452`, echoed `:530`, unnumbered displays)

- **Printed statement**: Line 452 (and analogously line 530 in Section 3.2) prints $\lim_{n \to \infty} W_n(\alpha_0, \beta_0) = 1$.
- **Note**: Under a fixed alternative $(\alpha^\ast, \beta^\ast) \neq (\alpha_0, \beta_0)$ (or $\boldsymbol{m}(\alpha^\ast, \beta^\ast) \neq \boldsymbol{0}$), it is the power function $\beta_{W_n}(\alpha^\ast, \beta^\ast) = P(W_n > \chi^2_{r, 1-\alpha})$ that converges to $1$, while the statistic $W_n$ itself diverges to $+\infty$ almost surely.
- **Refutation (`Papers/arxiv_2503_14447/WaldSimpleTests.lean`)**: `Papers.arxiv_2503_14447.not_ae_tendsto_nhds_one_waldSimpleJointStat_mdpdeJointOn`.
- **Repairs (`Papers/arxiv_2503_14447/WaldSimpleTests.lean`, `WaldCompositeTests.lean`)**: `Papers.arxiv_2503_14447.ae_tendsto_atTop_waldSimpleJointStat_mdpdeJointOn`, `Papers.arxiv_2503_14447.tendsto_measureReal_waldSimpleJointStat_gt_quantile_of_ne`, `Papers.arxiv_2503_14447.tendsto_measureReal_waldCompositeStatOn_gt_quantile_of_ne_zero`, and `Papers.arxiv_2503_14447.tendsto_measureReal_waldCompositeNullCovStat_gt_of_ne_zero`.

### 7. Section 3.2: Classical Composite-Null Wald Statistic (`TestWaldLL.tex:497`, unnumbered display)

- **Printed statement**: Line 497 writes
  $$W_n(\widehat{\boldsymbol{\theta}}_{\tau=0}) = n\,\boldsymbol{m}(\widehat{\boldsymbol{\theta}}_{\tau=0})^T \boldsymbol{I}^{-1}(\widehat{\boldsymbol{\theta}}_{\tau=0})\boldsymbol{m}(\widehat{\boldsymbol{\theta}}_{\tau=0}).$$
- **Note**: This omits the Jacobian matrix $\boldsymbol{M}(\widehat{\boldsymbol{\theta}}_{\tau=0})$ and uses $\boldsymbol{I}^{-1}$ in place of $[\boldsymbol{M}^T \boldsymbol{I}^{-1} \boldsymbol{M}]^{-1}$; whenever $r \neq 2$ it is also dimensionally incompatible ($\boldsymbol{m} \in \mathbb{R}^r$ while $\boldsymbol{I} \in \mathbb{R}^{2\times 2}$).
- **Refutation (`Papers/arxiv_2503_14447/WaldCompositeTests.lean`)**: For $r = 2$, `Papers.arxiv_2503_14447.waldCompositePaper` with $\boldsymbol{m}(\alpha, \beta) = (2(\alpha - 1), 2(\beta - 5))^T$ at $(\alpha_0, \beta_0, \tau) = (1, 5, 0)$ is shown not to hold as stated by `Papers.arxiv_2503_14447.not_tendstoInDistribution_waldCompositePaper_chiSquared_two`.
- **Repairs (`Papers/arxiv_2503_14447/WaldCompositeCov.lean`, `WaldCompositeTests.lean`)**: `Papers.arxiv_2503_14447.waldCompositeCovMat`, `Papers.arxiv_2503_14447.waldCompositeStat`, `Papers.arxiv_2503_14447.waldCompositeStat_zero`, and `Papers.arxiv_2503_14447.tendstoInDistribution_waldCompositeStatOn_chiSquared`.

### 8. Section 4.1: Shape DPD Score Formula (`TestWaldLL.tex:651–653, 688–690`, Proposition 6)

- **Printed statement**: Lines 651–653 and proof lines 688–690 write the digamma difference in $u_\tau(x, \beta)$ with the same argument $\frac{\beta\tau - \tau + \beta}{\beta}$ in both digamma terms, cancelling to zero.
- **Note**: Differentiating $\operatorname{B}(p, q)$ where $p = \frac{\beta\tau - \tau + 2\beta}{\beta}$ and $q = \frac{\beta\tau + \tau + \beta}{\beta}$ yields $\psi(q) - \psi(p) = \psi\!\left(\frac{\beta\tau - \tau + \beta}{\beta}\right) - \psi\!\left(\frac{\beta\tau + \tau + \beta}{\beta}\right)$ (after accounting for the digamma shift $\psi(p) = \psi(p-1) + 1/(p-1)$ in the full derivative).
- **Refutations (`Papers/arxiv_2503_14447/ScoreEquations.lean`)**: `Papers.arxiv_2503_14447.dpdScoreBetaPaper` is refuted universally for $\alpha, \beta, x, \tau > 0$ under `dpdMomentCondition` by `Papers.arxiv_2503_14447.dpdScoreBetaPaper_ne_dpdScoreBeta_of_pos`, and concretely at $(\tau, \alpha, \beta, x) = (1, 1, 1, 1)$ by `Papers.arxiv_2503_14447.dpdScoreBetaPaper_ne_dpdScoreBeta_witness`.
- **Repair (`Papers/arxiv_2503_14447/ScoreEquations.lean`)**: `Papers.arxiv_2503_14447.dpdScoreBeta_eq_repaired`.

### 9. Section 4.1: Univariate Simple-Null Rao Statistics (`TestWaldLL.tex:748–749, 761, 765`, Definition 8, Eq. (21), and Eqs. (22)–(23))

- **Printed statement**: Lines 748–749 (Eq. (21) in Definition 8), 761 (Eq. (22)), and 765 (Eq. (23)) print $R_\tau(\alpha_0) = n\, U_\tau(\alpha_0) K_{\tau,\alpha}^{-1}(\alpha_0)$ and $R_\tau(\beta_0) = n\, U_\tau(\beta_0) K_{\tau,\beta}^{-1}(\beta_0)$ without squaring $U_\tau$ (whereas the rejection-rule displays on lines 808 and 812 square $U_\tau$).
- **Note**: Without the square on $U_\tau$, the statistic is asymptotically normal rather than $\chi^2_1$.
- **Refutations (`Papers/arxiv_2503_14447/RaoSimpleTests.lean`)**: `Papers.arxiv_2503_14447.raoSimpleAlphaPaper` and `Papers.arxiv_2503_14447.raoSimpleBetaPaper` are refuted for all valid $(\alpha_0, \beta_0, \tau)$ by `Papers.arxiv_2503_14447.not_tendstoInDistribution_raoSimpleAlphaPaper_chiSquared_one` and `Papers.arxiv_2503_14447.not_tendstoInDistribution_raoSimpleBetaPaper_chiSquared_one`.
- **Repairs (`Papers/arxiv_2503_14447/RaoSimpleTests.lean`)**: `Papers.arxiv_2503_14447.raoSimpleAlphaStat`, `Papers.arxiv_2503_14447.raoSimpleBetaStat`, `Papers.arxiv_2503_14447.tendstoInDistribution_raoSimpleAlphaStat_chiSquared_one`, and `Papers.arxiv_2503_14447.tendstoInDistribution_raoSimpleBetaStat_chiSquared_one`.

### 10. Section 4.1: Bivariate Simple-Null Rao Statistic (`TestWaldLL.tex:793, 802, 817`, Definition 9 / Eq. (24) and subsequent displays)

- **Printed statement**: Lines 793 (Eq. (24) in Definition 9), 802, and 817 print $R_\tau(\alpha_0, \beta_0) = n\,\boldsymbol{U}_\tau(\alpha_0, \beta_0)\boldsymbol{K}_\tau(\alpha_0, \beta_0)\boldsymbol{U}_\tau(\alpha_0, \beta_0)^T$.
- **Note**: Missing the inverse on $\boldsymbol{K}_\tau(\alpha_0, \beta_0)$; the true $\chi^2_2$ quadratic form is $n\,\boldsymbol{U}_\tau^T \boldsymbol{K}_\tau^{-1} \boldsymbol{U}_\tau$.
- **Refutation (`Papers/arxiv_2503_14447/RaoSimpleTests.lean`)**: `Papers.arxiv_2503_14447.raoSimpleJointPaper` is refuted at $(\alpha_0, \beta_0, \tau) = (1, 5, 0)$ by `Papers.arxiv_2503_14447.not_tendstoInDistribution_raoSimpleJointPaper_chiSquared_two`.
- **Repairs (`Papers/arxiv_2503_14447/RaoSimpleTests.lean`)**: `Papers.arxiv_2503_14447.raoSimpleJointStat` and `Papers.arxiv_2503_14447.tendstoInDistribution_raoSimpleJointStat_chiSquared_two`.

### 11. Section 4.2: Restricted-Score Asymptotic Covariance (`TestWaldLL.tex:933`, Property 2)

- **Printed statement**: Line 933 claims $\sqrt{n}\,\boldsymbol{U}_\tau(\tilde{\boldsymbol{\theta}}_\tau) \to_d \mathcal{N}(0, \boldsymbol{K}_\tau(\boldsymbol{\theta}_0))$ at the restricted MDPDE $\tilde{\boldsymbol{\theta}}_\tau$.
- **Note**: Because the first-order optimality condition forces $\boldsymbol{P}_\tau(\tilde{\boldsymbol{\theta}}_\tau)\boldsymbol{U}_\tau(\tilde{\boldsymbol{\theta}}_\tau) = \boldsymbol{0}$, the 2D restricted score $\sqrt{n}\,\boldsymbol{U}_\tau(\tilde{\boldsymbol{\theta}}_\tau)$ has singular asymptotic covariance $\boldsymbol{M}\boldsymbol{Q}_\tau^T \boldsymbol{K}_\tau \boldsymbol{Q}_\tau \boldsymbol{M}^T$ of rank at most $r$, which has determinant $0$ when $r = 1$ (whereas $\det \boldsymbol{K}_\tau(\boldsymbol{\theta}_0) > 0$). It is the $r$-dimensional projected restricted score $\boldsymbol{Q}_\tau(\tilde{\boldsymbol{\theta}}_\tau)^T \sqrt{n}\boldsymbol{U}_\tau(\tilde{\boldsymbol{\theta}}_\tau)$ that converges in distribution to $\mathcal{N}(0, \boldsymbol{Q}_\tau^T \boldsymbol{K}_\tau \boldsymbol{Q}_\tau)$.
- **Refutation (`Papers/arxiv_2503_14447/RaoCompositeMatrix.lean`)**: `Papers.arxiv_2503_14447.det_restricted_score_cov_zero_of_fin_one`.
- **Repair (`Papers/arxiv_2503_14447/RaoCompositeTests.lean`)**: `Papers.arxiv_2503_14447.tendstoInDistribution_projected_restricted_score_of_isEmpiricalMaximizerOn`.

### 12. Section 4.2: Composite-Null Rao Statistic (`TestWaldLL.tex:941`, Definition 10)

- **Printed statement**: Line 941 writes
  $$R_n(\tilde{\boldsymbol{\theta}}_\tau) = n\,\boldsymbol{U}_\tau(\tilde{\boldsymbol{\theta}}_\tau)^T \boldsymbol{Q}_\tau(\tilde{\boldsymbol{\theta}}_\tau)\left[\boldsymbol{Q}_\tau(\tilde{\boldsymbol{\theta}}_\tau)^T \boldsymbol{K}_\tau^{-1}(\tilde{\boldsymbol{\theta}}_\tau)\boldsymbol{Q}_\tau(\tilde{\boldsymbol{\theta}}_\tau)\right]^{-1}\boldsymbol{Q}_\tau(\tilde{\boldsymbol{\theta}}_\tau)^T \boldsymbol{U}_\tau(\tilde{\boldsymbol{\theta}}_\tau).$$
- **Note**: Places $\boldsymbol{K}_\tau^{-1}$ instead of $\boldsymbol{K}_\tau$ inside the outer matrix inverse; since $\operatorname{Cov}(\boldsymbol{Q}_\tau^T \sqrt{n}\boldsymbol{U}_\tau(\tilde{\boldsymbol{\theta}}_\tau)) = \boldsymbol{Q}_\tau^T \boldsymbol{K}_\tau \boldsymbol{Q}_\tau$, the correct inner matrix is $\boldsymbol{Q}_\tau^T \boldsymbol{K}_\tau \boldsymbol{Q}_\tau$.
- **Refutation (`Papers/arxiv_2503_14447/RaoCompositeMatrix.lean`)**: `Papers.arxiv_2503_14447.raoCompositePaper` is refuted at $(\alpha_0, \beta_0, \tau) = (1, 5, 0)$ with $r = 2$, $\boldsymbol{M} = \boldsymbol{I}_2$ by `Papers.arxiv_2503_14447.not_tendstoInDistribution_raoCompositePaper_chiSquared_two`.
- **Repairs (`Papers/arxiv_2503_14447/RaoCompositeMatrix.lean`, `RaoCompositeTests.lean`)**: `Papers.arxiv_2503_14447.sigmaRaoMat`, `Papers.arxiv_2503_14447.raoCompositeStat`, and `Papers.arxiv_2503_14447.tendstoInDistribution_raoCompositeStatOn_chiSquared`.

### 13. Section 5: Simulation-Study Scale Rao Display (`TestWaldLL.tex:1127`, unnumbered display)

- **Printed statement**: Line 1127 displays $R_{n,\tau}(\hat{\alpha}_\tau)$ (at $\beta = 5$) without the square and $1/n$ factor on the centered score sum (so the constant $\frac{\tau}{\tau + 1}\frac{\beta^5}{\alpha_0^6}\operatorname{B}(\dots)$ is added directly to the un-normalized sum rather than squared inside $(n^{-1}\sum_{i=1}^n u_\tau)^2$) and prints $\beta^5 / \alpha_0^6$ in place of $5^\tau / \alpha_0^{\tau+1}$ (general $\beta^\tau / \alpha_0^{\tau+1}$).
- **Refutations (`Papers/arxiv_2503_14447/RaoCompositeTests.lean`)**: `Papers.arxiv_2503_14447.raoSimpleAlphaSimPaper` is refuted at $(\alpha_0, \beta_0, \tau) = (1, 5, 0)$ by `Papers.arxiv_2503_14447.not_tendstoInDistribution_raoSimpleAlphaSimPaper_zero_chiSquared_one`, and at $(\tau, \alpha_0, \beta, n, X) = (1, 1, 5, 1, (1))$ by `Papers.arxiv_2503_14447.raoSimpleAlphaSimPaper_one_ne_raoSimpleAlphaStat_witness`.
- **Repairs (`Papers/arxiv_2503_14447/RaoCompositeTests.lean`)**: `Papers.arxiv_2503_14447.tendstoInDistribution_raoSimpleAlphaStat_sim_benchmark` via `Papers.arxiv_2503_14447.raoSimpleAlphaStat`.

## Source & Attribution

- **Title**: *Robust tests for log-logistic models based on minimum density power divergence estimators*
- **Author(s)**: A. Felipe, M. Jaenada, P. Miranda, L. Pardo
- **Copyright**: Copyright © 2025 A. Felipe, M. Jaenada, P. Miranda, L. Pardo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.14447 (`arXiv:2503.14447v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & entrypoint**: All declarations in `Papers/arxiv_2503_14447/*.lean` reside in
  `namespace Papers.arxiv_2503_14447` and are re-exported by `Papers/arxiv_2503_14447.lean`.
- **Canonical carriers**: Built directly on `TauCeti.Probability.logLogisticMeasure` and
  `logLogisticPDFReal`, `TauCeti.Probability.chiSquaredMeasure`, `ProbabilityTheory.beta`,
  `Real.digamma`, `Real.polygamma`, `PaperLib.Statistics.Asymptotic.MEstimator`,
  `PaperLib.Statistics.Asymptotic.UniformSLLN`, and `PaperLib.Statistics.Asymptotic.WaldWilks.*`.
- **Source discrepancies**: All 13 minor statement discrepancies identified in `TestWaldLL.tex`
  (`arXiv:2503.14447v1`) are proved false via explicit counterexamples and formalized in repaired
  form with all downstream results verified; see `## Formalization Notes`.
- **Section 5 empirical simulation figures**: Section 5 (`TestWaldLL.tex`, lines 1117–1347)
  presents the simple-null benchmark design ($H_0 : \alpha = 1$, $\beta = 5$, line 1121) and 11
  figure environments (25 `.jpeg` plots) reporting empirical Monte Carlo size and power curves
  under uncontaminated and contaminated scenarios. The theoretical asymptotic benchmarks at
  $(\alpha_0, \beta_0) = (1, 5)$ and linear composite nulls are formalized alongside the refutation
  and repair of the line-1127 displayed formula; the 25 empirical Monte Carlo plot images illustrate
  simulated numerical runs rather than mathematical definitions or theorems.

---

## Paper-to-Lean Coverage Map

Note: In `TestWaldLL.tex`, Definition, Theorem, and Proposition share a single compiled counter
(Definition 1, Theorem 2, Definition 3, Theorem 4, Proposition 5, Proposition 6, Theorem 7,
Definitions 8–10), and Eq. (12) in Definition 1 (line 365) is distinct from Eq. (20) in Definition 3
(line 503); line numbers below give exact locations in `TestWaldLL.tex` (`arXiv:2503.14447v1`).

| Source Reference (`TestWaldLL.tex`) | Mathematical Content | Formalized Declarations (`Papers.arxiv_2503_14447`) | Module |
|:--- |:--- |:--- |:--- |
| Sec. 1, Eq. (1) (L47–55) | Log-logistic PDF & parameter space $\Theta = (0, \infty)^2$ | `logLogisticPDFReal_eq_paper`, `logLogisticParamSpace`, `logLogisticParamSpaceE` | `LogLogisticModel.lean` |
| Sec. 1 (L57) | Median $F_{\alpha,\beta}(\alpha) = 1/2$ & unimodality ($\beta > 1$) | `cdf_logLogisticMeasure_self`, `logLogisticMode`, `strictMonoOn_logLogisticPDFReal_Ioc`, `strictAntiOn_logLogisticPDFReal_Ici`, `isMaxOn_logLogisticPDFReal_mode` | `LogLogisticModel.lean`, `WaldSimpleTests.lean` |
| Sec. 1 (L73–80) | MLE log-likelihood score sums & display discrepancy | `logPdfDerivAlpha`, `logPdfDerivBeta`, `sum_logPdfDerivAlpha_eq`, `sum_logPdfDerivBeta_eq`, `mleScoreDisplay_ne_score_witness` | `LogLogisticModel.lean` |
| Sec. 2, Eq. (2) (L112–128) | DPD functional $d_\tau(g, f)$, nonnegativity, zero-iff-a.e., KL ($\tau = 0$) & $L^2$ ($\tau = 1$) limits + line-124 discrepancy | `dpdKernel`, `densityPowerDivergence`, `densityPowerDivergence_nonneg`, `densityPowerDivergence_eq_zero_iff`, `tendsto_dpdKernel_zero`, `densityPowerDivergence_zero_eq_kl`, `densityPowerDivergence_one_eq_l2_sq`, `densityPowerDivergence_zero_ne_int_g_log_f`, `densityPowerDivergence_zero_pos_and_int_g_log_f_neg` | `DensityPowerDivergence.lean` |
| Sec. 2, Eqs. (3)–(7) (L135–188) | Population/empirical DPD criteria, $H_{n,\tau}$ maximization equivalence, $\tau \to 0^+$ MLE limit, Eq. (5) $1/n$ discrepancy | `populationDPDObjective`, `populationDPDCriterion`, `populationDPDObjective_lt_self`, `empiricalDPDCriterion`, `empiricalDPDObjective`, `isMaxOn_empiricalDPDObjective_iff_isMinOn_empiricalDPDCriterion`, `tendsto_empiricalDPDObjective_zero`, `unnormalizedEmpiricalDPDCriterion_not_equiv` | `MinimumDPDCriterion.lean` |
| Sec. 2 (L189–206) | Closed-form log-logistic objective $H_{n,\tau}(\alpha, \beta)$ & moment condition $1 + \tau - \tau/\beta > 0$ | `dpdMomentCondition`, `llBetaP`, `llBetaQ`, `llEmpiricalDPDObjective`, `llEmpiricalDPDObjective_eq_empiricalDPDObjective` | `LogLogisticModel.lean`, `LogLogisticIntegrals.lean` |
| Sec. 2 (L153–215) | Identifiability, strict population DPD maximization & $\nabla H_{n,\tau}$ | `logLogisticPDFReal_ae_eq_iff`, `llPopulationDPDObjective_lt_self`, `hasDerivAt_llEmpiricalDPDObjective_alpha`, `hasDerivAt_llEmpiricalDPDObjective_beta` | `Identifiability.lean` |
| Sec. 2, Eqs. (8)–(10) (L214–315) | Matrices $J_\tau, K_\tau, \Sigma_\tau$, vector $\xi_\tau$, positive definiteness, $\tau = 0$ Fisher reduction & Eq. (10) (ii) discrepancy | `J11`, `J12`, `J22`, `JMat`, `KMat`, `sigmaMat`, `xiAlpha`, `xiBeta`, `xiVec`, `J11_eq_integral`, `J12_eq_integral`, `J22_eq_integral`, `posDef_JMat`, `posDef_KMat`, `posDef_sigmaMat`, `sigmaMat_zero`, `xiBetaPaper_ne_xiBeta_witness` | `LogBetaIntegrals.lean`, `LogLogisticIntegrals.lean`, `InformationMatrices.lean` |
| Sec. 2 (L207–241) | Measurable 2D MDPDE, consistency, Bahadur representation & $\mathcal{N}(0, \Sigma_\tau)$ asymptotic normality | `mdpdeJointOn`, `ae_tendsto_mdpdeJointOn`, `tendsto_bahadur_mdpdeJoint_of_isEmpiricalMaximizerOn`, `tendstoInDistribution_mdpdeJointOn`, `tendstoInDistribution_mdpdeJoint_coord0`, `tendstoInDistribution_mdpdeJoint_coord1` | `ScoreJacobian.lean`, `BoxLipschitz.lean`, `RegularityEnvelopes.lean`, `MDPDEEstimators.lean`, `MDPDEConsistency.lean`, `ScoreEquicontinuity.lean`, `MDPDEAsymptotics.lean` |
| Sec. 2, univariate MDPDE displays (L316–328) | Univariate MDPDEs $\hat{\alpha}_{n,\tau}, \hat{\beta}_{n,\tau}$ consistency & asymptotic normality | `mdpdeAlphaOn`, `mdpdeBetaOn`, `ae_tendsto_mdpdeAlphaOn`, `ae_tendsto_mdpdeBetaOn`, `tendstoInDistribution_mdpdeAlphaOn`, `tendstoInDistribution_mdpdeBetaOn` | `MDPDEEstimators.lean`, `MDPDEConsistency.lean`, `MDPDEUnivariateAsymptotics.lean` |
| Sec. 3.1, Eq. (11), Definition 1 (Eq. (12)), Eqs. (13)–(15) (L343–408) | Simple-null Wald statistics $W_n(\alpha_0, \beta_0), W_n(\alpha_0), W_n(\beta_0)$, $\tau = 0$ classical reductions & line-353 discrepancy | `waldSimpleJointStat`, `waldSimpleAlphaStat`, `waldSimpleBetaStat`, `waldSimpleJointStat_zero_eq_classical`, `waldSimpleAlphaStat_zero_eq_classical`, `waldSimpleBetaStat_zero_eq_classical`, `not_tendstoInDistribution_waldSimpleJointPaperZero_mdpdeJointOn` | `WaldSimpleTests.lean` |
| Sec. 3.1, Theorem 2 & Fraser consistency (L409–455) | $\chi^2_2$ and $\chi^2_1$ null limits, level-$\alpha$ calibration, power $\to 1$ & line-452 discrepancy | `tendstoInDistribution_waldSimpleJointStat_chiSquared_two`, `tendstoInDistribution_waldSimpleAlphaStat_chiSquared_one`, `tendstoInDistribution_waldSimpleBetaStat_chiSquared_one`, `tendsto_measureReal_waldSimpleJointStat_gt_quantile`, `tendsto_measureReal_waldSimpleJointStat_gt_quantile_of_ne`, `not_ae_tendsto_nhds_one_waldSimpleJointStat_mdpdeJointOn` | `WaldSimpleTests.lean` |
| Sec. 3.2, Eqs. (16)–(19), Definition 3 (Eq. (20)), remark (L456–517) | Composite-null covariance & Wald statistic $W_n(\hat{\theta}_\tau)$, plug-in equivalence & line-497 discrepancy | `waldCompositeCovMat`, `posDef_waldCompositeCovMat`, `waldCompositeStat`, `waldCompositeNullCovStat`, `waldCompositeStat_zero`, `tendsto_measureReal_abs_waldCompositeStat_sub_nullCovStat_ge`, `not_tendstoInDistribution_waldCompositePaper_chiSquared_two` | `WaldCompositeCov.lean`, `WaldCompositeTests.lean` |
| Sec. 3.2, Theorem 4 & power (L518–536) | Composite-null $\chi^2_r$ limit, level-$\alpha$ calibration, power $\to 1$ & linear-constraint benchmark | `tendstoInDistribution_waldCompositeStatOn_chiSquared`, `tendsto_measureReal_waldCompositeStatOn_gt_quantile`, `tendsto_measureReal_waldCompositeStatOn_gt_quantile_of_ne_zero`, `tendstoInDistribution_waldCompositeStatOn_linear_constraint_benchmark`, `tendsto_measureReal_waldCompositeStatOn_linear_constraint_power_benchmark` | `WaldCompositeTests.lean` |
| Sec. 4.1, Propositions 5 & 6 (L564–690) | DPD score functions $u_\tau(x, \alpha)$, $u_\tau(x, \beta)$ & Proposition 6 digamma discrepancy | `dpdScoreAlpha`, `dpdScoreBeta`, `dpdScoreAlpha_eq_paper`, `dpdScoreBeta_eq_repaired`, `dpdScoreBetaPaper_ne_dpdScoreBeta_of_pos`, `dpdScoreBetaPaper_ne_dpdScoreBeta_witness` | `ScoreEquations.lean` |
| Sec. 4.1, Theorem 7 & lines 778–788 (L698–788) | Score mean zero, covariance $K_\tau$, univariate and bivariate score CLTs | `integral_dpdScoreAlpha_eq_zero`, `integral_dpdScoreBeta_eq_zero`, `covMatrix_map_dpdScoreVec_eq_KMat`, `tendstoInDistribution_sqrt_mul_dpdScoreAvgAlpha`, `tendstoInDistribution_sqrt_mul_dpdScoreAvgBeta`, `tendstoInDistribution_sqrt_smul_dpdScoreAvgVec` | `ScoreAsymptotics.lean` |
| Sec. 4.1, Definitions 8–9, Eqs. (21)–(24) (L742–819) | Simple-null Rao statistics $R_\tau(\alpha_0), R_\tau(\beta_0), R_\tau(\alpha_0, \beta_0)$, $\chi^2$ limits & missing-square / inverse-$K_\tau$ discrepancies | `raoSimpleAlphaStat`, `raoSimpleBetaStat`, `raoSimpleJointStat`, `raoSimpleJointStat_zero_eq_classical`, `tendstoInDistribution_raoSimpleAlphaStat_chiSquared_one`, `tendstoInDistribution_raoSimpleBetaStat_chiSquared_one`, `tendstoInDistribution_raoSimpleJointStat_chiSquared_two`, `not_tendstoInDistribution_raoSimpleAlphaPaper_chiSquared_one`, `not_tendstoInDistribution_raoSimpleBetaPaper_chiSquared_one`, `not_tendstoInDistribution_raoSimpleJointPaper_chiSquared_two` | `RaoSimpleTests.lean` |
| Sec. 4.2, Properties 1 & 2 (L895–937) | Restricted MDPDE consistency, Bahadur expansion, $\mathcal{N}(0, \Sigma_\tau^{\mathrm{RMDPDE}})$ limit & line-933 restricted-score discrepancy | `rmdpdeOn`, `tendsto_measureReal_rmdpdeOn_cons`, `tendsto_bahadur_rmdpde_of_isEmpiricalMaximizerOn`, `tendstoInDistribution_rmdpdeOn`, `tendstoInDistribution_projected_restricted_score_of_isEmpiricalMaximizerOn`, `det_restricted_score_cov_zero_of_fin_one` | `RMDPDEConsistency.lean`, `RMDPDEAsymptotics.lean`, `RaoCompositeMatrix.lean`, `RaoCompositeTests.lean` |
| Sec. 4.2, Definition 10 (L938–960) | Matrices $Q_\tau, P_\tau, \Sigma_\tau^{\mathrm{RMDPDE}}, \Sigma_\tau^{\mathrm{Rao}}$, $R_n(\tilde{\theta}_\tau)$ $\chi^2_r$ limit, level calibration & line-941 discrepancy | `QMat`, `PMat`, `sigmaRMDPDEMat`, `sigmaRaoMat`, `raoCompositeStat`, `raoCompositeStat_eq_classical_at_zero`, `tendstoInDistribution_raoCompositeStatOn_chiSquared`, `tendsto_measureReal_raoCompositeStatOn_gt_quantile`, `not_tendstoInDistribution_raoCompositePaper_chiSquared_two` | `RaoCompositeMatrix.lean`, `RaoCompositeTests.lean` |
| Sec. 5, simple-null benchmark display (L1117–1145) | $(1, 5)$ simple-null scale & $r = 1$ composite Rao benchmarks + line-1127 simulation-formula discrepancy | `tendstoInDistribution_raoSimpleAlphaStat_sim_benchmark`, `tendstoInDistribution_raoCompositeStatOn_linear_constraint_benchmark`, `not_tendstoInDistribution_raoSimpleAlphaSimPaper_zero_chiSquared_one`, `raoSimpleAlphaSimPaper_one_ne_raoSimpleAlphaStat_witness` | `RaoCompositeTests.lean` |

---

## Module Architecture (`Papers/arxiv_2503_14447/`)

1. `LogBetaIntegrals.lean` — Beta parameter derivatives and log-ratio beta integrals on `(0, 1)`.
2. `LogLogisticModel.lean` — Parameter space, moment condition, median, score derivatives, change of variables, and Section 1 MLE counterexample.
3. `DensityPowerDivergence.lean` — Pointwise DPD kernel, divergence functional, KL/L2 reductions, and Section 2 line-124 counterexamples.
4. `MinimumDPDCriterion.lean` — Empirical/population DPD objectives and criteria, $\tau \to 0^+$ limit, and Eq. (5) counterexample.
5. `LogLogisticIntegrals.lean` — Explicit log-logistic objective, $\xi_\tau$, $J_\tau$, $K_\tau$, $\Sigma_\tau$, integral identifications, and Eq. (10) (ii) counterexamples.
6. `InformationMatrices.lean` — Symmetry, positive definiteness, $\tau = 0$ Fisher reductions, and continuity of `JMat`, `KMat`, `sigmaMat`.
7. `ScoreEquations.lean` — DPD score equations (Propositions 5–6) and Proposition 6 counterexamples.
8. `ScoreAsymptotics.lean` — Mean-zero property, $L^2$ covariance $K_\tau$, and score CLTs (Theorem 7).
9. `Identifiability.lean` — Log-logistic density identifiability, strict population DPD maximization, and empirical objective gradient.
10. `ScoreJacobian.lean` — Population score equations, pointwise score Jacobian, and $C^2$ regularity of $\xi_\tau$.
11. `BoxLipschitz.lean` — Polynomial-logarithmic compact-box Lipschitz algebra for the raw score Jacobian.
12. `RegularityEnvelopes.lean` — Log-power integrability, population score Jacobian $-J_\tau$, and dominated-convergence ball envelopes.
13. `MDPDEEstimators.lean` — Borel-measurable compact-domain selectors (`mdpdeJointOn`, `mdpdeAlphaOn`, `mdpdeBetaOn`, `rmdpdeOn`).
14. `MDPDEConsistency.lean` — Uniform SLLN and almost-sure consistency of joint, univariate, and restricted MDPDEs.
15. `ScoreEquicontinuity.lean` — Empirical score stochastic equicontinuity.
16. `MDPDEAsymptotics.lean` — Bahadur representation and Huber sandwich asymptotic normality of `mdpdeJointOn`.
17. `MDPDEUnivariateAsymptotics.lean` — Asymptotic normality of `mdpdeAlphaOn` and `mdpdeBetaOn`.
18. `WaldSimpleTests.lean` — Log-logistic unimodality ($\beta > 1$), simple-null Wald tests (Definition 1), $\chi^2$ limits (Theorem 2), Fraser consistency, and Section 3.1 counterexamples.
19. `WaldCompositeCov.lean` — Composite-null sandwich covariance `waldCompositeCovMat`, measurability, and simple-null/$\tau = 0$ reductions.
20. `WaldCompositeTests.lean` — Composite-null Wald $\chi^2_r$ limit (Theorem 4), plug-in equivalence, power consistency, linear benchmark, and line-497 counterexample.
21. `RaoSimpleTests.lean` — Simple-null Rao statistics (Definitions 8–9), $\chi^2$ limits, level calibration, and Section 4.1 counterexamples.
22. `RaoCompositeMatrix.lean` — Projection and covariance matrices (`QMat`, `PMat`, `sigmaRMDPDEMat`, `sigmaRaoMat`), composite Rao statistic (Definition 10), and Section 4.2 counterexamples.
23. `RMDPDEConsistency.lean` — Restricted MDPDE consistency and constrained first-order optimality (Property 1).
24. `RMDPDEAsymptotics.lean` — Restricted MDPDE Bahadur representation and asymptotic normality (Property 2).
25. `RaoCompositeTests.lean` — Projected restricted-score CLT, composite Rao $\chi^2_r$ limit, $(1, 5)$ simulation benchmarks, and Section 5 line-1127 counterexamples.
