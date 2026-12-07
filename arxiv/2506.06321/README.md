# On the Interplay of Privacy, Persuasion and Quantization (`arXiv:2506.06321v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"On the Interplay of Privacy, Persuasion and Quantization"* by
Anju Anand and Emrah Akyol (`arXiv:2506.06321v1`).

## Formalization Notes

The notes below record verified statement discrepancies in `CDC2025_arxiv.tex` (`arXiv:2506.06321v1`) alongside their formal counterexamples and repairs in `Papers/arxiv_2506_06321/LinearNoQuantization.lean`, as well as two minor editorial notation notes.

### 1. Appendix A (`CDC2025_arxiv.tex:595`): Quotient-rule terms omitted in the second derivative of $P(\alpha)/v(\alpha)$

In Appendix A (Proof of Theorem 2, line 595), after identifying the numerator quadratic `alphaQuadratic r ρ lam α` whose zeros coincide with critical points of $J(\alpha) = \text{const} + P(\alpha)/v(\alpha)$, the text writes:
$$\frac{\partial^2}{\partial \alpha^2}\left[\frac{P(\alpha)}{v(\alpha)}\right] = 2r(\rho + r)\alpha + (1 + \lambda r^2).$$
This differentiates only the quadratic factor inside the numerator of $(P/v)'(\alpha)$ and omits the quotient-rule derivative of the denominator $v(\alpha)^2$ as well as the scaling factor $2\sigma_X^6 r^2(1 - \rho^2)$ (and $P(\alpha)/v(\alpha)$ itself only equals $J(\alpha)$ up to the additive constant $\sigma_X^2 + (1 - \lambda)\sigma_\theta^2 + 2\rho\sigma_X\sigma_\theta$).

* **Counterexample (`Papers.arxiv_2506_06321.erratum_appendixA_secondDeriv_counterexample`)**: At $\sigma_X = 1$, $r = 1$, $\rho = 0$, $\lambda = 1$, $\alpha = 0$ (satisfying all standing assumptions of Section II-A and Appendix A, including $\lambda > 0$), the true second derivative of $P(\alpha)/v(\alpha)$ is $4$, whereas the formula in line 595 evaluates to $2$ ($4 \neq 2$).
* **Repair (`Papers.arxiv_2506_06321.hasDerivAt_deriv_objectiveJ_of_alphaQuadratic_eq_zero`, `objectiveJ_sub_objectiveJ_optimalAlpha`)**: At any stationary point $\alpha_0$ satisfying `alphaQuadratic r ρ lam α₀ = 0`, the quotient-rule term differentiating the denominator vanishes, so
  $$J''(\alpha_0) = \frac{2\sigma_X^6 r^2 (1 - \rho^2)\bigl(2r(\rho + r)\alpha_0 + (1 + \lambda r^2)\bigr)}{v(\alpha_0)^2}$$
  has the same sign as $2r(\rho + r)\alpha_0 + (1 + \lambda r^2)$. Moreover, `objectiveJ_sub_objectiveJ_optimalAlpha` establishes the exact global algebraic gap $J(\alpha) - J(\alpha^*) \ge 0$ directly.

### 2. Theorem 2 and Appendix A (`CDC2025_arxiv.tex:183, 588, 598–613`): Sign reversal for $\rho + r < 0$ and denominator vanishing at $\rho = -r$

Appendix A (`CDC2025_arxiv.tex:598–600`) considers the extended parameter range $r > 0$, $\rho \in [-1, 1]$, $\lambda > 0$, stating that $2r(\rho + r)\alpha + (1 + \lambda r^2) < 0$ whenever $\alpha < -(1 + \lambda r^2)/(2r(\rho + r))$ in order to rule out the $-\sqrt{\Delta}$ root of Theorem 2. Note that Section II-A (`CDC2025_arxiv.tex:151`) assumes $0 \le \rho < 1$, where $\rho + r > 0$ holds automatically, whereas the extended parameter range of Appendix A admits $\rho < 0$:

* **Sign reversal when $\rho + r < 0$ (`Papers.arxiv_2506_06321.erratum_appendixA_line600_sign_reversal`)**: When $\rho + r < 0$, the leading coefficient $2r(\rho + r)$ is negative, so the inequality in line 600 reverses: at $r = 1/4$, $\rho = -1/2$, $\lambda = 1$, $\alpha = 0$, we have $\alpha < -(1 + \lambda r^2)/(2r(\rho + r))$, yet $2r(\rho + r)\alpha + (1 + \lambda r^2) > 0$. Nevertheless, the $+\sqrt{\Delta}$ branch `optimalAlpha` satisfies $2r(\rho + r)\alpha^* + (1 + \lambda r^2) = +\sqrt{\Delta} > 0$ (`second_order_factor_optimalAlpha`) and remains the unique global minimizer of $J$ whenever $\rho \in (-1, 1)$ and $\rho + r \neq 0$ (`objectiveJ_optimalAlpha_le`).
* **Denominator vanishing when $\rho = -r$ (`Papers.arxiv_2506_06321.erratum_thmAlpha_denom_zero_at_neg_r`)**: For $0 < r < 1$ and $\rho = -r \in (-1, 0)$, the denominator $2r(\rho + r)$ in Theorem 2 (`CDC2025_arxiv.tex:183, 588, 613`) vanishes (witnessed at $r = 1/2$, $\rho = -1/2$, $\lambda = 1$). In this degenerate case, `alphaQuadratic` reduces to the linear equation $(1 + \lambda r^2)(\alpha - 1) = 0$ (`alphaQuadratic_of_rho_eq_neg`), and $\alpha = 1$ (where $X + \theta = X + 1\cdot\theta = Y$ achieves `linearEncoderMSE_of_rho_eq_neg_one = 0`) is the unique global minimizer of $J$ (`objectiveJ_of_rho_eq_neg_one_le`, `objectiveJ_eq_of_rho_eq_neg_one_iff`).
* **Repair (`Papers.arxiv_2506_06321.optimalAlphaRational`, `objectiveJ_optimalAlphaRational_le`)**: Rationalizing the $+\sqrt{\Delta}$ root to
  $$\alpha^*(r, \rho, \lambda) = \frac{2(1 - \lambda\rho r)}{(1 + \lambda r^2) + \sqrt{\Delta}}$$
  coincides with `optimalAlpha` whenever $r \neq 0$, $\rho + r \neq 0$, $\rho \in [-1, 1]$, and $1 + \lambda r^2 > 0$ (`optimalAlphaRational_eq_optimalAlpha`), removes the removable singularity at $\rho = -r$ by evaluating to $1$ (`optimalAlphaRational_of_rho_eq_neg`), and achieves global minimum of $J$ uniformly across all $0 < \sigma_X$, $0 < r$, $\rho \in (-1, 1)$, and $\lambda \ge 0$ (`objectiveJ_optimalAlphaRational_le`).

### 3. Editorial notation notes (`CDC2025_arxiv.tex:159, 230`)

* **Section II-B (`CDC2025_arxiv.tex:159`)**: The text states *"An eavesdropper observes the message $Y$ and estimates $\theta$ as $\hat{\theta} = \gamma(\theta)$"*, whereas the remainder of Section II-B (line 161), Figure 1 (`comm_diag_privacy2.pdf`), and Section III (lines 176, 224–227, 472–474) specify that the eavesdropper observes the encoder's transmitted message $Z$ ($\hat{\theta} = \gamma(Z)$). The formalization follows Figure 1 and Section III (`eavesdropperEstimate`).
* **Section III-B (`CDC2025_arxiv.tex:230`)**: The text refers to `q_{θ₁}` in Figure 2 (`stqpic1.png`) as including *"m=1,2,4 regions"*, whereas Figure 2 depicts `q_{θ₁}` having three active regions $m = 1, 3, 4$ (indices `0, 2, 3` in 0-based `Fin 5`) and omitting $m = 2, 5$ (indices `1, 4` in `Fin 5`). Both the formal model and `fig2ThresholdSchedule` follow Figure 2 (`stqpic1.png`).

## Source & Attribution

- **Title**: *On the Interplay of Privacy, Persuasion and Quantization*
- **Author(s)**: Anju Anand, Emrah Akyol
- **Copyright**: Copyright © 2025 Anju Anand, Emrah Akyol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06321 (`arXiv:2506.06321v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

The paper studies a three-player Stackelberg strategic communication and quantization game over a
noiseless channel in the presence of an eavesdropper. An encoder observes a correlated pair of
real-valued random variables $(X, \theta)$ — representing a true system state $X$ and a private
bias $\theta$ — and transmits a message $Z = Q(X, \theta)$. A legitimate decoder applies an
estimator $\phi$ to produce an action $Y = \phi(Z)$ minimizing its estimation mean-squared error
$D_D = \mathbb{E}[(X - Y)^2]$, while an eavesdropper applies an estimator $\gamma$ to produce a
bias estimate $\hat{\theta} = \gamma(Z)$ minimizing its estimation error
$D_\theta = \mathbb{E}[(\theta - \hat{\theta})^2]$. The encoder acts as the Stackelberg leader,
choosing $Q$ ex-ante to minimize its persuasion distortion $\mathbb{E}[(X + \theta - Y)^2]$
subject to the privacy constraint $\mathbb{E}[(\theta - \hat{\theta})^2] \ge C$, formulated via
the Lagrangian objective

$$D_E(\lambda) = \mathbb{E}\bigl[(X + \theta - Y)^2\bigr] - \lambda\,\mathbb{E}\bigl[(\theta - \hat{\theta})^2\bigr].$$

All formalized definitions, theorems, remarks, equations, and appendix derivations of
`arXiv:2506.06321v1` (`CDC2025_arxiv.tex`) are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no imported megatheorems or conjecture axioms.
Three minor statement discrepancies in the extended Appendix A discussion (`CDC2025_arxiv.tex:588,
595, 598–613`) — together with their verified counterexamples and exact repairs (`optimalAlphaRational`,
`hasDerivAt_deriv_objectiveJ_of_alphaQuadratic_eq_zero`) — as well as two minor editorial typos
(`CDC2025_arxiv.tex:159, 230`) are documented in `## Formalization Notes`. For Algorithm 1, the
stepwise descent theorem (`exists_pos_step_strategicQuantizerObjective_lt`) and finite-step
termination bound (`algorithm_finite_steps_bound`) prove first-order descent for any Fréchet
differentiable slice objective $F$ and telescoping iteration bounds for `AlgorithmState` (with
boundary-derivative Leibniz stationarity established for continuous densities in
`hasDerivAt_intervalIntegral_binMSE`). The numerical simulation plots in Section IV (Figures 3–7)
are represented by their underlying analytical decompositions, strong-privacy limit theorems as
$\lambda \to \infty$, general-$\rho$ strict monotonicity properties, KL divergence and generalized
Gibbs' inequality theorems, and exact closed-form evaluations on the benchmark Gaussian source
$(X, \theta) \sim \mathcal{N}(0, I_2)$.

## Section-to-Module Mapping

| Paper Section / Result (`CDC2025_arxiv.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I (lines 105–124): Non-revealing, fully revealing, and partially revealing encoding classes | `Papers/arxiv_2506_06321/Formulation.lean` | `IsNonRevealing`, `IsFullyRevealing`, `IsPartiallyRevealing`, `isNonRevealing_or_isFullyRevealing_or_isPartiallyRevealing`, `not_isNonRevealing_and_isFullyRevealing`, `linearEncoder`, `not_isNonRevealing_linearEncoder`, `isFullyRevealing_linearEncoder_id_iff`, `isPartiallyRevealing_linearEncoder_id_iff` |
| Section II-A & Section III (lines 148–154, 165–169, 457–465): Bivariate jointly Gaussian source $(X, \theta) \sim \mathcal{N}(t, \Sigma)$, marginals, and $\rho = 0$ independence | `Papers/arxiv_2506_06321/Formulation.lean` | `bivariateGaussianMean`, `bivariateGaussianCov`, `posSemidef_bivariateGaussianCov`, `posDef_bivariateGaussianCov`, `bivariateGaussianMeasure`, `centeredBivariateGaussianMeasure`, `sourceX`, `sourceTheta`, `variance_sourceX`, `variance_sourceTheta`, `covariance_sourceX_sourceTheta`, `measurePreserving_sourceX_bivariateGaussianMeasure`, `map_sourceX_bivariateGaussianMeasure`, `indepFun_sourceX_sourceTheta_of_rho_zero` |
| Section II-B, Figure 1 (`comm_diag_privacy2.pdf`), & Section IV (lines 158–162, 357–364): Three-player Stackelberg game, bilevel program equivalence, and MSE decomposition | `Papers/arxiv_2506_06321/Formulation.lean` | `transmittedMessage`, `decoderAction`, `eavesdropperEstimate`, `encoderMSE`, `decoderDistortion`, `eavesdropperDistortion`, `satisfiesPrivacyConstraint`, `encoderLagrangian`, `encoderMSE_eq_decoderDistortion_add`, `IsDecoderBestResponse`, `IsEavesdropperBestResponse`, `IsStackelbergEquilibrium`, `strategicCommBilevelProgram`, `isOptimisticOptimum_strategicCommBilevelProgram_iff`, `isStackelbergEquilibrium_of_min_encoderLagrangian` |
| Section III-A (Assumption 1, Theorem 2) & Appendix A (Proof of Theorem 2, lines 174–185, 455–615): Optimal linear encoder $\alpha^*$, unrestricted $L^2$/`mmseGiven` MMSE optimality, Stackelberg equilibrium bridge, and Appendix A repairs & counterexamples | `Papers/arxiv_2506_06321/LinearNoQuantization.lean` | `linearDecoder`, `linearEavesdropper`, `optimalKappa`, `optimalNu`, `indepFun_sub_optimalKappa_transmittedMessage`, `condExp_sourceX_linearEncoder_ae`, `decoderDistortion_centeredBivariateGaussian_optimalKappa_le_measurable`, `mmseGiven_centeredBivariateGaussian_sourceX_linearEncoder`, `objectiveJ`, `alphaQuadratic`, `optimalAlpha`, `objectiveJ_optimalAlpha_le`, `objectiveJ_eq_objectiveJ_optimalAlpha_iff`, `optimalAlpha_pos_of_nonneg_rho`, `isStackelbergEquilibrium_linear_optimalAlpha`, `isOptimisticOptimum_linear_optimalAlpha`, `optimalAlphaRational`, `objectiveJ_optimalAlphaRational_le`, `erratum_thmAlpha_denom_zero_at_neg_r`, `erratum_appendixA_secondDeriv_counterexample`, `erratum_appendixA_line600_sign_reversal` |
| Section III-A (Theorem 3, Remark 2, lines 193–210), Section IV (lines 347–366), & Appendix B (Proof of Theorem 3, lines 631–717): Strong-privacy limits as $\lambda \to \infty$, monotonicity, and $\mathcal{N}(0, I_2)$ benchmarks | `Papers/arxiv_2506_06321/LinearAnalysis.lean` | `optimalAlpha_eq_div_add_sqrt`, `indepFun_sourceTheta_transmittedMessage_neg_rho_div_r`, `tendsto_optimalAlpha_atTop`, `tendsto_optimalNu_atTop`, `tendsto_optimalKappa_atTop`, `tendsto_linearEavesdropperDistortion_atTop`, `tendsto_linearDecoderDistortion_atTop`, `tendsto_linearEncoderMSE_atTop`, `optimalAlpha_rho_zero_strictAnti`, `optimalKappa_comp_optimalAlpha_rho_zero_strictMono`, `appendixB_termT_eq_zero`, `linearDecoderDistortion_comp_optimalAlpha_rho_zero_strictAnti`, `decoderDistortion_centeredBivariateGaussian_optimalAlpha_strictAnti`, `linearDecoderDistortion_optimalAlpha_lt_at_zero`, `linearEavesdropperDistortion_comp_optimalAlpha_strictMono`, `linearEncoderMSE_comp_optimalAlpha_strictMonoOn`, `optimalAlpha_benchmark_lam_zero`, `linearEncoderMSE_benchmark_lam_one` |
| Section III-B (lines 211–228, Equations (1)–(3)) & Section IV (lines 347–366): Quantizers, extended-real full-line partitions, `condExp`/`mmseGiven` optimality, quantized $\rho = 0$ MSE identity, and $M = 2$ Gaussian benchmark (`1 - 2/\pi`) | `Papers/arxiv_2506_06321/Quantization.lean` | `thresholdSliceInterval`, `thresholdQuantizerRegion`, `isOmittedQuantizerBin`, `quantizedEncoderMSE`, `quantizedDecoderDistortion`, `quantizedEavesdropperDistortion`, `quantizedEncoderLagrangian`, `conditionalCentroid`, `optimalDecoderLevel`, `optimalEavesdropperEstimate`, `quantizedDecoderDistortion_optimalDecoderLevel_le`, `extendedSliceInterval`, `clampThresholds`, `extendedQuantizerIndex`, `measurable_extendedQuantizerIndex`, `condExp_eq_conditionalCentroid_ae`, `decoderDistortion_optimalDecoderLevel_le_measurable`, `mmseGiven_eq_quantizedDecoderDistortion`, `encoderMSE_centeredBivariateGaussian_quantized_rho_zero`, `symmetricBinaryRegion`, `symmetricBinary_quantizedDecoderDistortion`, `symmetricBinary_quantizedDecoderDistortion_bounds`, `symmetricBinary_quantizedEncoderMSE` |
| Section III-B (Algorithm 1, lines 229–237, 296–317, Figure 2 `stqpic1.png`) & Section IV (lines 337–346, Figure 7): Gradient-descent optimization, Mathlib `klDiv` similarity, generalized Gibbs' inequality, and Figure 2 witness | `Papers/arxiv_2506_06321/QuantizationOptimization.lean` | `quantizerGradStep`, `strategicQuantizerObjective`, `strategicQuantizerDeltaD`, `strategicQuantizerPartialDeriv`, `hasGradientAt_comp_ofLp`, `exists_pos_step_strategicQuantizerObjective_lt`, `AlgorithmState`, `iterateQuantizerState`, `algorithm_finite_steps_bound`, `hasDerivAt_intervalIntegral_binMSE`, `stationarity_intervalIntegral_binMSE`, `quantizerBinProb`, `quantizerKLDivergence`, `quantizerKLDivergence_nonneg`, `quantizerKLDivergence_eq_zero_iff`, `quantizerSimilarity`, `quantizerBinMeasure`, `klDiv_quantizerBinMeasure_eq_top_of_not_support`, `klDiv_quantizerBinMeasure_eq_ofReal`, `quantizerSimilarityENNReal`, `fig2ThresholdSchedule`, `fig2_omitted_bins`, `fig2_klDiv_zero_one_pos`, `fig2_klDiv_one_zero_eq_top`, `fig2_quantizerSimilarityENNReal_eq_top` |
