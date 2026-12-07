# Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits (`arXiv:2511.02123v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits*
- **Author(s)**: Xuheng Li, Quanquan Gu
- **Copyright**: Copyright © 2025 Xuheng Li, Quanquan Gu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02123 (`arXiv:2511.02123v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, assumptions, lemmas, propositions, theorems, and theoretical remarks in `camera_ready.tex` (`arXiv:2511.02123v1`, Sections 3–6 and Appendices A–D). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms. Empirical simulation experiments and plots in Section 7 are out of scope.

Two compiled-source discrepancies in Appendix B (Lemma B.2 and Lemma B.3) were identified during formalization, documented with compiling counterexamples on genuine contextual bandit instances, and repaired in the corresponding formalized theorems; see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section / Result (`camera_ready.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 3.1, Assumption 3.1 | `AuxiliaryBounds.lean`, `SubgaussianMGF.lean` | `IsCondSubgaussianNoise`, `isCondSubgaussianNoise_of_hasCondSubgaussianMGF`, `condExp_eq_zero_of_isCondSubgaussianNoise`, `condExp_sq_le_of_isCondSubgaussianNoise`, `integral_sq_le_of_isCondSubgaussianNoise`, `integral_abs_le_of_isCondSubgaussianNoise` |
| Section 3.1, Definition 3.2 (Generalized Eluder dimension) | `DecouplingCoefficient.lean` | `eluderSqDist`, `generalizedEluderDimSeq`, `generalizedEluderDim` |
| Section 3.1, Linear reward class $\mathcal{F}_d^{\mathrm{lin}}$ | `LinearBandits.lean` | `linRewardFn`, `linRewardClass` |
| Section 4, Algorithm 1 & Eqs. (4.1)–(4.2) | `AuxiliaryBounds.lean`, `Defs.lean`, `PosteriorSampling.lean` | `regStd`, `cumRegVar`, `invVarWeight`, `feelGoodCoeff`, `fgtsVaRawPotential`, `fgtsVaPosterior`, `HasCondDistrib`, `hasCondDistrib_condDistrib`, `measurable_fgtsVaPosterior_apply` |
| Section 5, Definition 5.1 & Eq. (5.1) | `DecouplingCoefficient.lean` | `IsDecouplingBound`, `genDecouplingCoeffSeq`, `genDecouplingCoeff` |
| Section 5, Proposition 5.2 & Appendix A.1, Lemma A.1 | `LinearBandits.lean` | `weightedCovMatrix`, `elliptical_potential_le_logdet`, `elliptical_potential_le`, `genDecouplingCoeff_linRewardClass_le`, `genDecouplingCoeff_linRewardClass_le_centered` |
| Section 5, Proposition 5.3 & Appendix A.2 | `DecouplingCoefficient.lean` | `genDecouplingCoeffSeq_le_generalizedEluderDimSeq`, `genDecouplingCoeff_le_generalizedEluderDim` |
| Section 5, Theorem 5.4 | `RegretBound.lean` | `expected_regret_finite_le_three_le`, `expected_regret_finite_le`, `expected_regret_finite_le_uniformOfFinset` |
| Section 5, Remark 5.5 (Linear bandit $\varepsilon$-net regret) | `LinearBanditCovering.lean`, `RegretBound.lean` | `linear_eps_net_exists`, `linear_reward_eps_net_exists`, `banditRegret_le_add_of_sup_close`, `expected_regret_linear_eps_net_le` |
| Section 5, Remark 5.6 (Deterministic reward specialization) | `RegretBound.lean` | `expected_regret_deterministic_le`, `expected_regret_deterministic_small_alpha_le` |
| Section 5, Remark 5.7 (Homoscedastic horizon-free specialization) | `RegretBound.lean` | `invVarWeight_homoscedastic`, `feelGoodCoeff_homoscedastic`, `expected_regret_homoscedastic_le`, `expected_regret_homoscedastic_two_mul_le` |
| Section 6, Eq. (6.1) & regret decomposition | `Defs.lean`, `PosteriorSampling.lean` | `sqLossDiff`, `leastSqErr`, `feelGoodTerm`, `fgtsVaCenteredPotential`, `fgtsVaPosterior_eq_centered`, `banditRegret_eq_sum_bellman_sub_feelGood` |
| Section 6.2, Lemma 6.1 (Donsker–Varadhan duality) | `AuxiliaryBounds.lean` | `donsker_varadhan_lower_bound`, `donsker_varadhan_attained` |
| Appendix B, Theorem B.1 (Eqs. (B.1)–(B.3)) | `Defs.lean`, `PosteriorSampling.lean`, `RegretBound.lean` | `logPartitionStep`, `logPartitionMax`, `integral_banditRegret_le_of_hasCondDistrib`, `expected_regret_general_le_of_bound`, `expected_regret_general_le` |
| Appendix B, Lemma B.2 & Appendix C.1 | `SubgaussianMGF.lean`, `PosteriorConcentration.lean`, `PosteriorAnalysis.lean` | `log_condExp_exp_neg_scaledLossDiff_le`, `expected_posterior_unscaled_le_logPartitionStep`, `expected_posterior_step_le`, `exists_counterexample_lemma_main_unregularized_lambda` |
| Appendix B, Lemma B.3 & Appendix C.2 | `LogPartitionBound.lean`, `LinearBanditCovering.lean`, `RegretBound.lean` | `supNormBall`, `logPartitionRadius`, `logPartitionStep_le_of_supNormBall`, `logPartitionMax_le_of_supNormBall`, `linRewardFn_mem_supNormBall_of_norm_sub_le`, `linearUnitBallPrior_supNormBall_ge`, `logPartitionMax_le_linearUnitBallPrior`, `expected_regret_linear_continuous_le`, `expected_regret_linear_continuous_le_of_ball_lower`, `exists_counterexample_lemma_Z_lt_one` |
| Appendix D, Lemma D.1 & Lemma D.2 | `AuxiliaryBounds.lean` | `centeredLogMGF`, `integral_exp_sum_centeredLogMGF_eq_one`, `sum_regVar_div_sqrt_cumRegVar_le` |
| Concrete two-round `d = 2` `FGTS-VA` probability model & joint instantiation | `TwoArmBanditModel.lean`, `TwoArmRegret.lean` | `twoArmMeasure`, `hasCondDistrib_twoArmSample`, `isCondSubgaussianNoise_twoArmEps`, `twoArm_expected_regret_general_le`, `twoArm_expected_regret_finite_le`, `twoArm_expected_regret_linear_eps_net_le` |

## Entrypoint

Import `Papers.arxiv_2511_02123` to bring all modules into scope. All declarations live inside `namespace Papers.arxiv_2511_02123`.

## Formalization Notes

This note records mathematical discrepancies found in the compiled LaTeX source `camera_ready.tex` of Xuheng Li and Quanquan Gu, *Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`), together with compiling Lean 4 counterexamples and repaired statements.

### 1. Unregularized vs. Regularized Cumulative Variance in Lemma B.2

- **Location (`arXiv:2511.02123v1`)**: `camera_ready.tex`, Appendix B, Lemma B.2 (line 625) and Appendix C.1 (lines 710 and 714).
- **Discrepancy**: Lemma B.2 states
  $$\mathbb{E}_{S_{t-1}, x_t}\mathbb{E}_{\tilde f \sim p_t}\!\left[\frac{\bar\sigma_t^2}{2c\sqrt{\Lambda}}\sum_{s=1}^{t-1}\bar\sigma_s^{-2}\mathrm{LS}_s(\tilde f) - \mathrm{FG}_t(\tilde f)\right] \le \frac{\bar\sigma_t^2}{c\sqrt{\Lambda_t}} Z_t,$$
  using the unregularized total variance $\Lambda = \sum_{s=1}^T \sigma_s^2$ in the left-hand denominator, and line 714 justifies the step from $\Lambda_t$ to $\Lambda$ by writing $\Lambda_t \le \Lambda$. However, Eq. (4.2) defines $\bar\sigma_s = \max\{\sigma_s, \alpha\}$ and $\Lambda_t = \sum_{s=1}^t \bar\sigma_s^2$ with regularization floor $\alpha > 0$. Whenever $\sigma_s < \alpha$, one can have $\Lambda < \Lambda_t$, in which case the literal inequality with $\Lambda$ fails. Notably, Section 6.2 (line 479) and the proof of Theorem B.1 (`\gamma = 1/(2c\sqrt{\Lambda_T})`, line 642) already use the regularized horizon cumulative variance $\Lambda_T = \sum_{s=1}^T \bar\sigma_s^2$, for which $\Lambda_t \le \Lambda_T$ holds unconditionally.
- **Counterexample**: `Papers.arxiv_2511_02123.exists_counterexample_lemma_main_unregularized_lambda` in `Papers/arxiv_2511_02123/PosteriorAnalysis.lean` constructs a two-round contextual bandit on $\Omega = \mathrm{Bool} \times \mathrm{Bool}$ with uniform probability measure, two-function class $\mathcal{F} = \{0, 1\}$, uniform prior $p_0$, $\alpha = 1$, non-constant Rademacher noise $\epsilon_s \in \{\pm 1/200\}$ ($\sigma_s = 1/100 > 0$, $\Lambda = 1/5000 < \Lambda_2 = 2$), and $c = 2\sqrt{Z / \mathrm{dc}_{1, 1, 2}(\mathcal{F})}$, for which the left-hand side with $\Lambda$ is strictly positive while the right-hand side is strictly negative.
- **Repaired Statement**: `Papers.arxiv_2511_02123.expected_posterior_step_le` in `Papers/arxiv_2511_02123/PosteriorAnalysis.lean` replaces $\Lambda$ by the regularized horizon sum $\Lambda_T$ (`cumRegVar alpha sigma T`), matching Section 6.2 (line 479) and the proof of Theorem B.1 (line 642).

### 2. Lower Floor $Z \ge 1$ in Lemma B.3 (and Line 657)

- **Location (`arXiv:2511.02123v1`)**: `camera_ready.tex`, Appendix B, Eq. (B.2) (line 610), line 657, and Lemma B.3 (lines 660–668; proof in Appendix C.2, lines 723–736).
- **Discrepancy**: Eq. (B.2) defines $Z = 1 \vee \sup_{\{\bar\sigma_t\}_{t \in [T]}} \max_{t \in [T]} Z_t \ge 1$ (and the proof of Theorem B.1 uses $Z \ge 1$ at line 654), whereas Lemma B.3 states
  $$Z \le \log\frac{1}{p_0(\mathcal{F}_\delta(f_*))} + \frac{\alpha}{2} + \frac{c}{\sqrt{T}}$$
  without an outer $\max\{1, \cdot\}$ (and similarly line 657 states $Z \le \log|\mathcal{F}|$ without $\max\{1, \cdot\}$, which is strictly less than $1$ when $|\mathcal{F}| \in \{1, 2\}$). When the right-hand side is strictly smaller than $1$, the unfloored upper bound for $Z$ cannot hold. (In Appendix C.2, passing from line 723 to Eq. `(C.5)` at line 724 also omits a factor of $2$ on $|\epsilon_s|\delta$; restoring $2|\epsilon_s|\delta$ preserves the stated $\alpha/2 + c/\sqrt{T}$ upper bound for every step potential $Z_t$ because the sum over $s < t$ contains at most $T - 1$ terms.)
- **Counterexample**: `Papers.arxiv_2511_02123.exists_counterexample_lemma_Z_lt_one` in `Papers/arxiv_2511_02123/LogPartitionBound.lean` constructs a contextual bandit with $|\mathcal{F}| = 2$, uniform prior $p_0$, horizon $T = 400$, $\alpha = 1/\sqrt{T} = 1/20$, non-constant Rademacher noise $\pm 1/4$ ($\sigma_s = 1/2 > 0$, $\sigma = 1$), $\mathrm{dc}_{1, 400, 400}(\mathcal{F}) \ge 3/8$, and $c = 2\sqrt{Z / \mathrm{dc}_{1, 400, 400}(\mathcal{F})} < 4$, where $\log(1 / p_0(\mathcal{F}_\delta(f_*))) + \alpha/2 + c/\sqrt{T} < 37/40 < 1 = Z$.
- **Repaired Statements**: In `Papers/arxiv_2511_02123/LogPartitionBound.lean`, `logPartitionStep_le_of_supNormBall` proves the unfloored bound for each step potential $Z_t$, and `logPartitionMax_le_of_supNormBall` (along with `logPartitionMax_le_of_uniformOn` for finite uniform priors) proves the $\max\{1, \cdot\}$-floored bound for $Z$.
