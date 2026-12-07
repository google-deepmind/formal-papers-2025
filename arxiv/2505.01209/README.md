# Enabling Training-Free Semantic Communication Systems with Generative Diffusion Models (`arXiv:2505.01209v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization (under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) of the mathematical models, algorithms, and distribution
analysis in:

> Shunpu Tang, Yuanyuan Jia, Qianqian Yang, Ruichen Zhang, Jihong Park, and Dusit Niyato,
> *"Enabling Training-Free Semantic Communication Systems with Generative Diffusion Models"*,
> `arXiv:2505.01209v3` (2026).

## Source & Attribution

- **Title**: Enabling Training-Free Semantic Communication Systems with Generative Diffusion Models
- **Authors**: Shunpu Tang, Yuanyuan Jia, Qianqian Yang, Ruichen Zhang, Jihong Park, and Dusit Niyato
- **Copyright**: Copyright © 2026 Shunpu Tang, Yuanyuan Jia, Qianqian Yang, Ruichen Zhang, Jihong Park, and Dusit Niyato (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2505.01209 (`arXiv:2505.01209v3`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 on an "AS IS" basis, without warranties or conditions of any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2505_01209.lean` and `Papers/arxiv_2505_01209/*.lean`) and companion documentation (`Papers/arxiv_2505_01209/README.md`) constitute an AI-generated mathematical formalization in Lean 4 adapted from the source preprint `arXiv:2505.01209v3`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, update equations, algorithmic stages, and analytical results of
`arXiv:2505.01209v3` are formalized inside `namespace Papers.arxiv_2505_01209` under standard
Lean axioms over Mathlib's multivariate Gaussian measure theory
(`ProbabilityTheory.multivariateGaussian` on `EuclideanSpace ℝ ι`):

1. **SemCom System Model and Diffusion Noise Schedules (`SystemModel.lean`)**:
   - RGB image representation `RGBImage H W`, source bandwidth `sourceBandwidth H W = 3 * H * W`,
     bandwidth compression ratio `bandwidthCompressionRatio k H W = k / (3 * H * W)`, real-to-complex
     channel symbol packing `realToComplexSignal` / `complexToRealSignal` with exact norm-squared
     identity `sum_norm_sq_realToComplexSignal`, and semantic encoding, AWGN channel, and decoding
     maps (Section II-A, Eqs. (1)–(3)).
   - Diffusion noise schedules `IsNoiseSchedule` and `IsMonotoneNoiseSchedule`, cumulative product
     `alphaBar` ($\bar{\alpha}_{T_F} = \prod_{i=1}^{T_F} \alpha_i$), strict antitonicity
     `strictAnti_alphaBar`, strict monotonicity `strictMono_one_sub_alphaBar`, and two-stage
     product ratio `alphaBar_add_div_alphaBar` (Section II-B).
2. **Generative Diffusion Models (`DiffusionPreliminaries.lean`)**:
   - Isotropic multivariate Gaussian distribution `isotropicGaussian μ v` on `EuclideanSpace ℝ ι`,
     scaling pushforward `isotropicGaussian_map_smul`, convolution closure `isotropicGaussian_conv`,
     AWGN channel law `awgnChannelLaw`, single-step forward diffusion kernel and Markov transition
     operator (Eq. (4), `forwardDiffusionKernel`, `forwardDiffusionStep`), multi-step forward
     diffusion `forwardDiffusionSteps`, and closed-form $T_F$-step marginal distribution
     `ddpm_forward_law` (Eq. (5)).
   - Reverse denoising Gaussian transition `reverseDenoisingKernel` (Eq. (6)) with predicted mean `reverseDenoisingMean` (Eq. (7)),
     noise-prediction training objective `denoisingLossPointwise` and `denoisingLoss` (Eq. (8)),
     and deterministic DDIM sampling (`ddimSamplingStep`, Eq. (9) `\label{eq:ddim}`) and DDIM
     inversion (`ddimInversionStep`, Eq. (10) `\label{eq:ddim_inversion}`) with their mutual
     algebraic inversion theorems (`ddimSamplingStep_ddimInversionStep` and
     `ddimInversionStep_ddimSamplingStep`).
3. **Proposed Two-Stage Split GenSemCom Pipeline (`ProposedSystem.lean`)**:
   - Multi-step DDIM inversion `ddimInversionSteps`, two-stage splitting identity
     `ddimInversionSteps_add`, multi-step DDIM reverse sampling `ddimSamplingSteps`, transmitter
     power normalization factor `powerNormalizationFactor` ($\gamma = 1 / \sqrt{\frac{1}{2k}\|\bm{z}_{T_{F,1}}\|_2^2}$),
     normalized latent `normalizeLatent`, unit average power theorems
     (`average_real_power_normalizeLatent_eq_one` and `average_complex_power_normalizeLatent_eq_one`),
     and Algorithm 1 (`\label{alg:proposed}`, `PretrainedDiffusionSemCom`, `transmitterStage`,
     `receiverForwardStage`, `receiverDenoiseStage`, `receiverStage`, `proposedGenSemCom`,
     `proposedGenSemComWithPrompt`, `receiverForwardStage_transmitterStage_noiseless`).
4. **Latent Distribution Analysis and Simulation Verification (`DistributionAnalysis.lean`)**:
   - **Proposition 1 (`\label{prop:1}`, `proposition_one`)**: exact Gaussian distribution
     $\mathcal{N}(\gamma \sqrt{\bar{\alpha}_{T_F}}\,\bm{z}_0, (\sigma_\epsilon^2 + \sigma_n^2)\bm{I})$
     of the receiver latent $\hat{\bm{z}}_{T_F}$ after $T_{F,1}$ transmitter forward diffusion
     steps, scaling by $\gamma$, AWGN corruption with variance $\sigma_{\mathrm{ch}}^2$, and
     $T_{F,2}$ receiver forward diffusion steps ($T_F = T_{F,1} + T_{F,2}$), together with all
     intermediate steps in the paper's proof (Eqs. (13)–(16)) and explicit
     mean and covariance theorems (`integral_id_splitForwardDiffusionLaw` and
     `covarianceBilin_splitForwardDiffusionLaw`).
   - **Remarks 1–3 and Section IV Ablation Analysis**: schedule-ratio and ideal-variance gap
     monotonicity in Remark 1 (`sigmaEpsSq_unit_gamma`, `sigmaEpsSq_sub_ideal_var`,
     `remark_one_alphaBar_ratio_lt_one`, `remark_one_alphaBar_ratio_strictAnti`,
     `remark_one_sigmaEpsSq_ideal_gap_strictAnti`, `remark_one_sigmaEpsSq_gap_strictAnti`),
     channel noise attenuation in Remark 2 and the Table II $(5, 5)$ vs. $(10, 0)$ ablation
     comparison (`remark_two_sigmaNSq_lt_channel_var`, `remark_two_sigmaNSq_strictAnti`,
     `ablation_split_five_five_lt_ten_zero`), total variance excess and the necessity of
     $T_B > T_F$ denoising steps in Remark 3 (`sigmaTotSq_sub_ideal_var`,
     `remark_three_sigmaTotSq_ge_ideal_var_iff`,
     `remark_three_sigmaTotSq_ge_ideal_var_of_one_le_gamma_sq`,
     `remark_three_sigmaTotSq_gt_ideal_var`, `remark_three_denoising_steps_gt_forward_steps`,
     Eq. (17)), and concrete intended-domain verification on the Section IV simulation parameters
     (`benchmarkSemComSystem`, `benchmark_system_verification`).

Empirical Kodak dataset simulation numbers and visual plots in Section IV are experimental
benchmarks of pretrained neural weights rather than mathematical theorems; the mathematical
parameter relations, architecture execution, and ablation comparisons from Section IV are
formalized in `DistributionAnalysis.lean`.

## Module Structure

| Module | Paper Section(s) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_01209/SystemModel.lean` | Section II-A, Section II-B (schedules) | SemCom system model (Eqs. (1)–(3)), BCR, complex symbol packing, noise schedules (`IsNoiseSchedule`, `alphaBar`, `alphaProdRange`) |
| `Papers/arxiv_2505_01209/DiffusionPreliminaries.lean` | Section II-B (dynamics) | Isotropic multivariate Gaussians, forward diffusion (Eqs. (4)–(5)), reverse denoising and training loss (Eqs. (6)–(8)), DDIM sampling and inversion steps (Eqs. (9)–(10)) |
| `Papers/arxiv_2505_01209/ProposedSystem.lean` | Section III-A, Section III-B | Iterated DDIM inversion and sampling, unit average power normalization, `PretrainedDiffusionSemCom` (Fig. 1), and Algorithm 1 |
| `Papers/arxiv_2505_01209/DistributionAnalysis.lean` | Section III-C, Section IV | Proposition 1 (`\label{prop:1}`, Eqs. (11)–(16)), Remarks 1–3 (Eq. (17)), Table II ablation comparison, and Section IV benchmark verification |
| `Papers/arxiv_2505_01209.lean` | All | Top-level umbrella re-exporting all modules |
