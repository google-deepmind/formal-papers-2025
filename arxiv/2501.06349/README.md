# Simple Proof of Robustness for Bayesian Heavy-Tailed Linear Regression Models

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philippe Gagnon, *"Simple proof of robustness for Bayesian heavy-tailed linear regression models"* (`arXiv:2501.06349`, dated `2025-12-09`).

## Formalization Notes

- **Posterior convergence in distribution**: Parts (c) of Theorems 1 and 2 deduce convergence of posterior distributions from pointwise convergence of posterior densities via Scheffé's lemma. We formalize both total-variation ($L^1$) density convergence and weak convergence of probability measures (`MeasureTheory.ProbabilityMeasure` topology, plus bounded-continuous expectation convergence).
- **Posterior expectation in Proposition 5**: The multivariate Student's $t$ marginal of $\beta$ under the normal conjugate model has $2a + n$ degrees of freedom, so $\mathbb{E}[\beta \mid y] = \hat{\beta}$ holds whenever $1 < 2a + n$ (`integral_fst_normalRegPosteriorMeasureTau`, `integral_fst_linRegPosteriorMeasure_normalInvGammaPrior_gaussian`), and in particular automatically for every nonempty sample $n \ge 1$ and $a > 0$ (`integral_fst_normalRegPosteriorMeasureTau_of_pos`, `integral_fst_normalRegPosteriorMeasureSigma_of_pos`, `integral_fst_linRegPosteriorMeasure_normalInvGammaPrior_gaussian_of_pos`).
- **Right- vs. left-tail dominance in Theorem 2**: In the proof of Theorem 2 (Appendix C.2), an intermediate dominating bound cites $\lambda_{\mathrm{r}} \le \lambda_{\mathrm{l}}$ to bound $4^{\lambda_{\mathrm{r}}} \le 4^{\lambda_{\mathrm{l}}}$. In `GammaGLMRobustness.lean`, both right- and left-tail ratios on $S(\omega)$ are bounded directly by $4^{\max(\lambda_{\mathrm{r}}, \lambda_{\mathrm{l}})}$, establishing the exact statement of Theorem 2 directly from the definition of $f_{\nu,c}$ without needing to compare $\lambda_{\mathrm{r}}$ and $\lambda_{\mathrm{l}}$.

## Source & Attribution

- **Title**: *Simple proof of robustness for Bayesian heavy-tailed linear regression models*
- **Author**: Philippe Gagnon (Department of Mathematics and Statistics, Université de Montréal)
- **Copyright**: Copyright © 2025 Philippe Gagnon (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2501.06349 (`arXiv:2501.06349v3`, revision dated `2025-12-09`, `math.ST`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided "as-is" and without warranties of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2501.06349.lean` and `Papers/arxiv-2501.06349/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint, translating its definitions, assumptions, propositions, lemmas, and theorems into machine-checked Lean 4 proofs. No endorsement by, or affiliation with, the original author is implied.

## Scope & Verification Summary

Every definition, assumption, proposition, lemma, and theorem in the compiled LaTeX source (`Simple_proof_robustness_linear_regression.tex`, Sections 1–5 and Appendices A–D) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms or axiomatized external theorems, and no open-conjecture hypotheses. Figures 1–2 (`Fig_mean.pdf`, `Fig_mean2.pdf`, `Fig_mean3.pdf`) illustrate the numerical experiments whose analytical formulas—the exact normal conjugate posterior expectation and the Student's $t$ Hamiltonian Monte Carlo (HMC) log-posterior gradients in Appendix A—are formalized in `NormalConjugacy.lean` and `StudentTHMC.lean`.

## Module Overview

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv-2501.06349/TailBounds.lean` | Appendix B (Lemma 3), Appendix C.3 (Lemma 5) | Centered Gaussian upper and two-sided tail bounds, weighted Bernstein inequality for centered $\psi_1$ random variables, and asymptotic exponential tail decay for linear combinations and finite unions of independent sub-exponential coordinates |
| `Papers/arxiv-2501.06349/ErrorDensities.lean` | Sections 2–3 (Assumption 1, Propositions 1–3, Assumption 3), Appendix B (Lemmas 1–2) | Regularly varying and log-regularly varying error densities, Student's $t$ and log-Pareto-tailed normal (LPTN) PDFs and unit normalization, scaled-density outlier limits, breakdown sample-size conditions, and uniform dominating bounds |
| `Papers/arxiv-2501.06349/LinearRegressionSetup.lean` | Sections 3–4 (Proposition 4 general form; `I(ω) = I₁(ω) + I₂(ω)` reduction for Theorem 1) | Outlier trajectories $\lvert y_i(\omega) \rvert = a_i + b_i \omega$, finite-sample and limiting marginal likelihoods and posterior measures, properness under general finite-inverse-moment priors, and reduction of Theorem 1 to $I_2(\omega) \to 0$ via dominated convergence and Scheffé's lemma |
| `Papers/arxiv-2501.06349/LinearRegressionRobustness.lean` | Sections 2–4 (Assumption 2, Proposition 4, Theorem 1, Section 4) | Normal–Inverse-Gamma joint prior on $(\beta, \sigma)$, posterior properness, exact gamma-integral tail control showing $I_2(\omega) \to 0$, full asymptotic robustness theorem (marginal equivalence, pointwise density limit, $L^1$ convergence, and weak convergence of probability laws), and concrete Student's $t$ and LPTN witnesses |
| `Papers/arxiv-2501.06349/NormalConjugacy.lean` | Appendix A (Proposition 5) | Exact Normal–Inverse-Gamma conjugate posterior factorization, $\mathrm{InvGamma}$ scale marginal, Markov-kernel disintegration $\beta \mid \tau \sim \mathcal{N}(\hat{\beta}, \tau (X^\top X + I_p)^{-1})$, multivariate Student's $t$ $\beta$-marginal, posterior expectation $\mathbb{E}[\beta \mid y] = \hat{\beta}$, $(\beta, \sigma)$ bridge, and direct specialization of Section 3's `linRegMarginal`, `linRegPosteriorDensity`, and `linRegPosteriorMeasure` under standard normal errors |
| `Papers/arxiv-2501.06349/StudentTHMC.lean` | Appendix A | Log-variance Jacobian bridge ($\sigma = \mathrm{e}^{\gamma / 2}$) relating Section 3's `linRegUnnormIntegrand` and `linRegPosteriorDensity` under Student's $t$ errors to `studentTLogPosterior`, and exact Euclidean gradient and coordinate/$\gamma$ derivatives |
| `Papers/arxiv-2501.06349/GammaGLMModel.lean` | Appendix C.1–C.3 (Equation (6), Proposition 6, Lemma 4) | Heavy-tailed spliced gamma GLM density $f_{\nu,c}$, positivity, continuity, unit integral $\int_0^\infty f_{\nu,c}(z)\,\mathrm{d}z = 1$, right- and left-tail ratio limits as $y \to \infty$ and $y \to 0^+$, and strict unimodality of $\mu \mapsto \mu^{-1} f_{\nu,c}(y/\mu)$ on $(0, y)$ and $(y, \infty)$ with global upper bound $(\mathrm{e}^{-1}\nu)^\nu / (y \Gamma(\nu))$ |
| `Papers/arxiv-2501.06349/GammaGLMSetup.lean` | Appendix C.2 (Assumption 4, Proposition 7) | Non-outlier, large-outlier ($b_i \omega$), and small-outlier ($(b_i \omega)^{-1}$) trajectories, independent sub-exponential regression priors, Gaussian product prior instantiation, and finite-sample and limiting posterior properness |
| `Papers/arxiv-2501.06349/GammaGLMRobustness.lean` | Appendix C.2 (Theorem 2) | Full asymptotic robustness theorem for the heavy-tailed gamma GLM (marginal factorization, pointwise and $L^1$ posterior density convergence, weak convergence in `ProbabilityMeasure`, and bounded-continuous expectation convergence) and a concrete $p = 2, n = 3$ witness |
| `Papers/arxiv-2501.06349/AlternativePrior.lean` | Appendix D (Assumption 5) | Independent sub-exponential $\beta$ priors paired with positive scale priors having finite inverse moments, inverse-gamma and log-normal scale prior instantiations, posterior properness, $I_2(\omega) \to 0$, full linear-regression robustness theorem, and concrete witnesses |
| `Papers/arxiv-2501.06349.lean` | Umbrella module | Re-exports all ten modules above |

## Source-to-Lean Correspondence

| Source Item | Lean Declarations |
|:--- |:--- |
| Assumption 1 | `Papers.arxiv_2501_06349.IsRegularlyVaryingTail`, `Papers.arxiv_2501_06349.IsLogRegularlyVaryingTail`, `Papers.arxiv_2501_06349.ErrorTailType`, `Papers.arxiv_2501_06349.IsHeavyTailedErrorPDF` |
| Proposition 1 | `Papers.arxiv_2501_06349.isHeavyTailedErrorPDF_studentTPDFReal` |
| Proposition 2 | `Papers.arxiv_2501_06349.lptnThreshold`, `Papers.arxiv_2501_06349.lptnLambda`, `Papers.arxiv_2501_06349.lptnPDFReal`, `Papers.arxiv_2501_06349.integral_lptnPDFReal_eq_one`, `Papers.arxiv_2501_06349.isHeavyTailedErrorPDF_lptnPDFReal` |
| Assumption 2 | `Papers.arxiv_2501_06349.sigmaInvGammaPDFReal`, `Papers.arxiv_2501_06349.condIsoNormalPDFReal`, `Papers.arxiv_2501_06349.normalInvGammaPriorPDF`, `Papers.arxiv_2501_06349.hasLinRegPrior_normalInvGammaPriorPDF` |
| Proposition 3 | `Papers.arxiv_2501_06349.tendsto_scaled_errorPDF_div_atTop`, `Papers.arxiv_2501_06349.tendsto_scaled_errorPDF_div_atBot`, `Papers.arxiv_2501_06349.tendsto_scaled_errorPDF_div_of_tendsto_abs` |
| Assumption 3 | `Papers.arxiv_2501_06349.ErrorTailType.SampleSizeCondition`, `Papers.arxiv_2501_06349.ErrorTailType.sampleSizeCondition_regularlyVarying_iff_div_lt`, `Papers.arxiv_2501_06349.ErrorTailType.sampleSizeCondition_logRegularlyVarying_iff_div_le` |
| Proposition 4 | `Papers.arxiv_2501_06349.linReg_proper_of_normalInvGammaPrior`, `Papers.arxiv_2501_06349.linReg_proper_of_hasLinRegPrior` |
| Theorem 1 | `Papers.arxiv_2501_06349.linReg_robustness_of_normalInvGammaPrior` |
| Appendix A HMC gradients | `Papers.arxiv_2501_06349.studentTLogPosterior`, `Papers.arxiv_2501_06349.log_jacobian_linRegPosteriorDensity_studentT_eq`, `Papers.arxiv_2501_06349.hasGradientAt_studentTLogPosterior_beta`, `Papers.arxiv_2501_06349.hasDerivAt_studentTLogPosterior_coord`, `Papers.arxiv_2501_06349.hasDerivAt_studentTLogPosterior_gamma`, `Papers.arxiv_2501_06349.hasGradientAt_log_jacobian_linRegPosteriorDensity_studentT_beta`, `Papers.arxiv_2501_06349.hasDerivAt_log_jacobian_linRegPosteriorDensity_studentT_gamma` |
| Proposition 5 | `Papers.arxiv_2501_06349.normalRegPosteriorDensityTau_eq`, `Papers.arxiv_2501_06349.normalRegPosteriorDensitySigma_eq_of_pos`, `Papers.arxiv_2501_06349.linRegPosteriorDensity_normalInvGammaPrior_gaussian_eq_of_pos`, `Papers.arxiv_2501_06349.map_snd_normalRegPosteriorMeasureTau`, `Papers.arxiv_2501_06349.condKernel_map_swap_normalRegPosteriorMeasureTau`, `Papers.arxiv_2501_06349.map_toLp_linRegPosteriorMeasure_normalInvGammaPrior_gaussian`, `Papers.arxiv_2501_06349.integral_fst_normalRegPosteriorMeasureTau_of_pos`, `Papers.arxiv_2501_06349.integral_fst_normalRegPosteriorMeasureSigma_of_pos`, `Papers.arxiv_2501_06349.integral_fst_linRegPosteriorMeasure_normalInvGammaPrior_gaussian_of_pos` |
| Lemma 1 | `Papers.arxiv_2501_06349.exists_dom_bound_lemma1` |
| Lemma 2 | `Papers.arxiv_2501_06349.tendsto_inv_pow_mul_prod_inv_errorPDF` |
| Lemma 3 | `Papers.arxiv_2501_06349.gaussianReal_zero_one_measureReal_Ici_le`, `Papers.arxiv_2501_06349.gaussianReal_zero_measureReal_Ici_le`, `Papers.arxiv_2501_06349.HasLaw.measureReal_ge_le_of_gaussianReal` |
| Equation (6) | `Papers.arxiv_2501_06349.gammaGLMPDF`, `Papers.arxiv_2501_06349.integral_gammaGLMPDF_eq_one` |
| Proposition 6 | `Papers.arxiv_2501_06349.tendsto_gammaGLMPDF_ratio_atTop`, `Papers.arxiv_2501_06349.tendsto_gammaGLMPDF_ratio_nhdsGT` |
| Assumption 4 | `Papers.arxiv_2501_06349.IsSubExponentialPriorGLM` |
| Proposition 7 | `Papers.arxiv_2501_06349.integrable_gammaGLMUnnormPosterior`, `Papers.arxiv_2501_06349.integrable_gammaGLMLimitUnnormPosterior`, `Papers.arxiv_2501_06349.isProbabilityMeasure_gammaGLMPosteriorMeasure`, `Papers.arxiv_2501_06349.isProbabilityMeasure_gammaGLMLimitPosteriorMeasure` |
| Theorem 2 | `Papers.arxiv_2501_06349.tendsto_gammaGLMMarginal_div_prod_outliers`, `Papers.arxiv_2501_06349.tendsto_gammaGLMPosteriorDensity`, `Papers.arxiv_2501_06349.tendsto_integral_abs_sub_gammaGLMPosteriorDensity`, `Papers.arxiv_2501_06349.tendsto_gammaGLMPosteriorProbMeasure`, `Papers.arxiv_2501_06349.tendsto_integral_bcf_gammaGLMPosteriorMeasure` |
| Lemma 4 | `Papers.arxiv_2501_06349.strictMonoOn_gammaGLMPDF_scale`, `Papers.arxiv_2501_06349.strictAntiOn_gammaGLMPDF_scale`, `Papers.arxiv_2501_06349.gammaGLMPDF_scale_le` |
| Lemma 5 | `Papers.arxiv_2501_06349.maxCenteredPsiOneNorm`, `Papers.arxiv_2501_06349.measureReal_abs_sum_mul_gt_half_eventually_le`, `Papers.arxiv_2501_06349.exists_measureReal_abs_sum_mul_gt_half_eventually_le` |
| Assumption 5 & Appendix D | `Papers.arxiv_2501_06349.HasFiniteInverseMomentsPrior`, `Papers.arxiv_2501_06349.IsAlternativeLinRegPrior`, `Papers.arxiv_2501_06349.hasFiniteInverseMomentsPrior_sigmaInvGammaPDFReal`, `Papers.arxiv_2501_06349.hasFiniteInverseMomentsPrior_logNormalPDFReal`, `Papers.arxiv_2501_06349.linReg_proper_of_alternativePrior`, `Papers.arxiv_2501_06349.linReg_robustness_of_alternativePrior` |

## Non-Vacuity Witnesses

To confirm that all model, prior, error-density, and sample-size hypotheses are jointly satisfiable on concrete statistical models from the paper's domain:

- `Papers.arxiv_2501_06349.studentT_linReg_robustness_witness` (`LinearRegressionRobustness.lean`): $n = 4$, $p = 2$, Student's $t$ ($\nu = 2$) regularly varying error density, Normal–Inverse-Gamma prior ($a = 2, b = 1$), and $1$ outlier ($|O^{\mathsf{c}}| = 3 > 2 = \alpha |O|$).
- `Papers.arxiv_2501_06349.lptn_linReg_robustness_witness` (`LinearRegressionRobustness.lean`): $n = 2$, $p = 2$, log-Pareto-tailed normal ($\rho = \Phi(1) \in (2\Phi(1) - 1, 1)$) log-regularly varying error density, Normal–Inverse-Gamma prior ($a = 2, b = 1$), and $1$ outlier ($|O^{\mathsf{c}}| = 1 \ge 1 = |O|$, exercising the $50\%$ breakdown boundary).
- `Papers.arxiv_2501_06349.alternativePrior_linReg_robustness_witness` and `Papers.arxiv_2501_06349.logNormal_alternativePrior_linReg_robustness_witness` (`AlternativePrior.lean`): $n = 4$, $p = 2$, Student's $t$ ($\nu = 2$) errors, independent standard normal regression coefficients, and respectively inverse-gamma squared-scale and log-normal scale priors.
- `Papers.arxiv_2501_06349.exists_gammaGLM_robustness_witness` (`GammaGLMRobustness.lean`): $n = 3$, $p = 2$, $\nu = 2 > 1$, $c = 1 < \sqrt{2}$, independent standard normal prior on $\beta$, simultaneously inhabiting a fixed non-outlier, a large outlier ($2\omega \to \infty$), and a small outlier ($(3\omega)^{-1} \to 0^+$).
