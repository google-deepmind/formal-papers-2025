# Learning Survival Distributions with the Asymmetric Laplace Distribution

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of **Deming Sheng and Ricardo Henao**,
*Learning Survival Distributions with the Asymmetric Laplace Distribution* (`arXiv:2505.03712v2`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
additional axioms or conditional hypotheses.

## Formalization Notes

The following minor algebraic and notational discrepancies in the compiled source
`example_paper.tex` (`arXiv:2505.03712v2`) were identified during
formalization and resolved with exact amended identities alongside concrete witnesses on canonical
probability carriers.

1. **Additive constant $-\log \sqrt{2}$ in the observed negative log-likelihood (Appendix A.1,
   Theorem 1, Equations (7)–(8), `example_paper.tex:668-686`)**:
   Equation (7) writes the dataset negative log-likelihood as
   $\mathcal{L}_{\mathrm{ALD}} = \mathcal{L}_{\mathrm{o}} + \mathcal{L}_{\mathrm{c}} =
   -\sum_{n \in \mathcal{D}_{\mathrm{o}}} \log f_{\mathrm{ALD}}(y_n \mid \mathbf{x}_n) -
   \sum_{n \in \mathcal{D}_{\mathrm{c}}} \log(1 - F_{\mathrm{ALD}}(y_n \mid \mathbf{x}_n))$,
   with per-sample observed loss $\mathcal{L}_{\mathrm{o}}(y; \theta, \sigma, \kappa)$ defined in
   Equation (8) by $\log \sigma - \log \frac{\kappa}{\kappa^2 + 1} + \frac{\sqrt{2}}{\sigma}
   \begin{cases} \kappa (y - \theta), & y \ge \theta \\ \frac{1}{\kappa}(\theta - y), & y < \theta
   \end{cases}$. Because $f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$ in Definition 3.1
   (Equation (1)) carries the normalizing prefactor $\frac{\sqrt{2}}{\sigma}
   \frac{\kappa}{1 + \kappa^2}$, taking $-\log f_{\mathrm{ALD}}(y; \theta, \sigma, \kappa)$
   includes an additional constant term $-\log \sqrt{2} = -\frac{1}{2}\log 2$ per uncensored
   observation (`Papers.arxiv_2505_03712.neg_log_aldPdf_ne_aldObsLoss` and
   `Papers.arxiv_2505_03712.aldDatasetNLL_ne_aldDatasetLoss_example` at
   $\theta = 0, \sigma = 1, \kappa = 1, y = 0$). In [`Loss.lean`](Papers/arxiv_2505_03712/Loss.lean),
   `Papers.arxiv_2505_03712.neg_log_aldPdf_eq` and
   `Papers.arxiv_2505_03712.aldDatasetNLL_eq_aldDatasetLoss_sub` prove the exact identity with
   $-|\mathcal{D}_{\mathrm{o}}| \log \sqrt{2}$, and
   `Papers.arxiv_2505_03712.isMinOn_aldDatasetNLL_iff_isMinOn_aldDatasetLoss` confirms that
   omitting this parameter-independent constant preserves maximum-likelihood minimizers identically.

2. **Scale rescaling in the quantile-regression ALD reparameterization (Section 3.1, Corollary 3.2
   and Appendix A.2, Equations (16)–(18), `example_paper.tex:247-249, 771-795`)**:
   Corollary 3.2 and Appendix A.2 reparameterize $\mathcal{AL}(\theta, \sigma, \kappa)$ (Equations
   (1)–(2)) into the Yu–Moyeed quantile-regression form $\mathcal{AL}(\theta, \sigma, q)$
   (Equations (17)–(18)) using the same symbol $\sigma$ for the scale parameter while stating only
   $q = \frac{\kappa^2}{\kappa^2 + 1}$. Keeping the numerical value of $\sigma$ unchanged does not
   preserve the density or CDF (`Papers.arxiv_2505_03712.aldPdf_ne_aldQrPdf_same_scale` at
   $\theta = 0, \sigma = 1, \kappa = 1, q = 1/2, y = 0$, where $1 / \sqrt{2} \neq 1 / 4$). In
   [`Baselines.lean`](Papers/arxiv_2505_03712/Baselines.lean), `Papers.arxiv_2505_03712.aldMeasure_eq_aldQrMeasure`,
   `Papers.arxiv_2505_03712.aldPdf_eq_aldQrPdf`, and
   `Papers.arxiv_2505_03712.cdf_aldMeasure_eq_cdf_aldQrMeasure` establish exact equality of the
   probability measures, densities, and CDFs under the joint reparameterization
   $q = \frac{\kappa^2}{\kappa^2 + 1}$ and
   $\sigma_{\mathrm{QR}} = \frac{\sigma \kappa}{\sqrt{2}(\kappa^2 + 1)}$.

3. **Weighted censored log-likelihood display for CQRNN (Appendix A.2, Equation (15),
   `example_paper.tex:765-769`)**:
   In the intermediate expansion of $\mathcal{L}_{\mathrm{CQR}}$ in Equation (15), the censored
   summand is written as $\log f_{\mathrm{ALD}}(y_n \mid \mathbf{x}_n) +
   (1 - w) f_{\mathrm{ALD}}(y^* \mid \mathbf{x}_n)$, omitting the weight $w$ before the first
   logarithm and $\log$ before the second density evaluation
   (`Papers.arxiv_2505_03712.cqr_eq15_censored_term_ne_weighted_nll` at
   $\theta_q = 0, \sigma = 1, q = 1/2, w = 1/2, y = 0, y^* = 1$). In
   [`Baselines.lean`](Papers/arxiv_2505_03712/Baselines.lean), `Papers.arxiv_2505_03712.weighted_neg_log_aldQrPdf_eq`
   proves that the weighted negative log-likelihood
   $-\big(w \log f_{\mathrm{ALD,QR}}(y; \theta_q, \sigma, q) +
   (1 - w) \log f_{\mathrm{ALD,QR}}(y^*; \theta_q, \sigma, q)\big)$ equals
   $\log \sigma - \log[q(1 - q)] + \frac{1}{\sigma} \mathcal{L}_{\mathrm{CQR}}(y, y^*; \theta_q, q, w)$,
   recovering Equation (6) and Equation (21).

## Source & Attribution

- **Title**: *Learning Survival Distributions with the Asymmetric Laplace Distribution*
- **Author(s)**: Deming Sheng, Ricardo Henao
- **Copyright**: Copyright © 2025 Deming Sheng, Ricardo Henao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03712 (`arXiv:2505.03712v2`); arXiv cs.LG, math.ST, stat.TH (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, propositions, corollaries, theorems, and analytical baseline
derivations in Sections 2, 3, and Appendix A (`Analytical Results`, Appendices A.1 and A.2) of
`arXiv:2505.03712v2` are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib`
measure-theoretic probability and survival-analysis carriers (`MeasureTheory.Measure ℝ`,
`TauCeti.Probability.asymmetricLaplaceMeasure`, `TauCeti.Probability.logNormalMeasure`,
`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.cdf`, `ProbabilityTheory.survivalFun`,
`ProbabilityTheory.cumHazardFun`, `ProbabilityTheory.hazardRate`,
`ProbabilityTheory.HasProportionalHazards`, `MeasureTheory.Measure.quantile`, and
`Statistics.quantileLoss`) under standard Lean axioms.

Empirical benchmark tables, dataset summary statistics, calibration plots, and PyTorch training
hyperparameters in Section 5 and Appendices B–C contain no mathematical theorems and are outside
formalization scope. Minor closed-form normalization and typographical discrepancies in Equations
(7)–(8), Corollary 3.2 / Equations (16)–(18), and Equation (15) are documented with concrete
counterexamples and exact amended identities in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2505_03712.lean`](Papers/arxiv_2505_03712/): top-level umbrella module exporting
  all formalized declarations.
- [`Defs.lean`](Papers/arxiv_2505_03712/Defs.lean): Section 2 right-censored survival observations and hazard-survival-PDF
  differential/integral calculus (`tendsto_cond_Ico_div_eq_hazardRate`,
  `hasDerivAt_neg_log_survivalFun`, `survivalFun_eq_exp_neg_integral_hazardRate`,
  `density_eq_hazardRate_mul_survivalFun`), together with Section 3.1 Definition 3.1 (`aldMeasure`,
  `aldPdf`, `aldPdf_eq`), Equation (2) (`cdf_aldMeasure_eq`), survival and hazard closed forms, and
  pre-zero cumulative probability decay (`cdf_aldMeasure_zero_of_pos`,
  `tendsto_cdf_aldMeasure_zero_atTop`).
- [`Summaries.lean`](Papers/arxiv_2505_03712/Summaries.lean): Appendix A.1 Proposition 2 closed-form expectation
  (`integral_id_aldMeasure`, `integral_ald_of_hasLaw`), strict unique global mode
  (`isMaxOn_aldPdf_self`, `aldPdf_lt_self_of_ne`, `setOf_isMaxOn_aldPdf`), and variance
  (`variance_id_aldMeasure`, `variance_ald_of_hasLaw`), plus Proposition 3 exact quantile function
  (`quantile_aldMeasure_eq`, `cdf_aldMeasure_quantile`, `quantile_aldMeasure_eq_iff`) and median
  (`quantile_aldMeasure_half`).
- [`Loss.lean`](Papers/arxiv_2505_03712/Loss.lean): Section 3.2 residual ReLU + exponential-head parameter predictor on
  `EuclideanSpace ℝ (Fin d)` (`AldResidualNet`), Section 3.3 right- and left-censored maximum
  likelihood objectives, and Appendix A.1 Theorem 1 closed-form observed and censored negative
  log-likelihood identities (`neg_log_survivalFun_aldMeasure_eq`, `neg_log_aldPdf_eq`,
  `aldDatasetNLL_eq_aldDatasetLoss_sub`) and maximum-likelihood optimizer equivalence
  (`isMinOn_aldDatasetNLL_iff_isMinOn_aldDatasetLoss`).
- [`Baselines.lean`](Papers/arxiv_2505_03712/Baselines.lean): Section 3.1 Corollary 3.2 and Section 3.4 / Appendix A.2
  analytical derivations for quantile-regression ALD reparameterization (`aldQuantileParam`,
  `aldQrScale`, `aldMeasure_eq_aldQrMeasure`), quantile-regression NLL and pinball loss
  (`qrNLL`, `pinballLoss_eq_indicator`, `pinballLoss_eq_quantileLoss`,
  `integral_pinballLoss_aldMeasure_quantile_le`), Portnoy / CQRNN censored quantile regression
  (`portnoyWeight`, `cqrLoss`, `weighted_neg_log_aldQrPdf_eq`), LogNormal MLE (`logNormalLaw`,
  `cdf_logNormalLaw_eq_stdNormal`, `quantile_logNormalLaw_eq`), DeepSurv proportional hazards
  (`deepSurv_cumHazardFun_eq`, `deepSurv_survivalFun_eq`, `deepSurv_cdf_eq`,
  `deepSurv_hazardRate_eq`), and DeepHit discrete nonparametric survival distributions
  (`deepHitMeasure`, `cdf_deepHitMeasure_eq`, `survivalFun_deepHitMeasure_eq`,
  `quantile_deepHitMeasure_le_iff`, `quantile_deepHitMeasure_eq_of_strictMono`).
