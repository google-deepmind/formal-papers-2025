# Unified Steganography via Implicit Neural Representation (`arXiv:2505.01749`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unified Steganography via Implicit Neural Representation*
- **Author(s)**: Qi Song, Ziyuan Luo, Xiufeng Huang, Sheng Li, Renjie Wan
- **Copyright**: Copyright © 2025 Qi Song, Ziyuan Luo, Xiufeng Huang, Sheng Li, Renjie Wan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01749 (`arXiv:2505.01749v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

The source preprint `arXiv:2505.01749` is an empirical steganography paper proposing **U-INR**
without numbered theorem/proof environments. This Lean 4 formalization models its complete
mathematical specification—binary stega masks, Algorithm 1 (implicit consensus), two-stage
masked parameter embedding and secret extraction (Eqs. 6–11), Eq. (9) MSE optimization via
upstream `Cslib.MachineLearning.empiricalRisk`, concrete multi-layer SIREN networks
(Appendix 7.1), evaluation metrics (Section 5.1), magnitude-based pruning invariance
(Section 5.3 and Appendix 7.3), and mask search-space combinatorics (Section 4.4)—and proves
the governing algebraic, order-statistic, analytic, optimization, and robustness properties
unconditionally under standard Lean axioms. Empirical dataset tables (PSNR, SSIM, APD, RMSE,
LPIPS, and MSE measurements on DIV2K, COCO, ImageNet, video, SDF, NeRF, and audio benchmarks in
Sections 5 and 7) lie outside formal proof scope.

All declarations live under `namespace Papers.arxiv_2505_01749` and reuse upstream
`Mathlib`, `TauCeti` (`TauCeti.Algebra.BigOperators.Finset.SquaredDeviation`), and
`CslibFrontier` (`CslibFrontier.MachineLearning.LossMinimization.Basic`).

## Module Overview

- [`Papers/arxiv_2505_01749.lean`](Papers/arxiv_2505_01749/) — Root re-export module for
  `Papers.arxiv_2505_01749`.
- [`Papers/arxiv_2505_01749/Defs.lean`](Papers/arxiv_2505_01749/Defs.lean) — `StegaMask`, `applyMask`,
  `composeWeights`, `ImplicitNeuralRep`, concrete multi-layer SIREN (`sirenParamCount`,
  `sirenForward`), Algorithm 1 order statistics and masks (`stegaCount`, `sortedAbsWeights`,
  `magnitudeThreshold`, `signedThreshold`, `consensusMask`, `consensusMaskStrict`,
  `consensusMaskSignedStrict`, `keyConsensusMask`), Eq. (9) MSE loss (`mseLoss`, `vecMseLoss`),
  `rmse`, `psnr`, and `magnitudePrune`.
- [`Papers/arxiv_2505_01749/ImplicitConsensus.lean`](Papers/arxiv_2505_01749/ImplicitConsensus.lean) — Order-statistic
  monotonicity, exact mask cardinality theorems, compiling counterexamples for the strict-
  inequality and signed-threshold subtleties of Algorithm 1, top-`k` magnitude optimality for
  general nonnegative monotone functionals (including `ℓ₁` and `ℓ₂²`), stega-ratio nesting,
  key determinism, and permutation/sign/positive-scaling invariances.
- [`Papers/arxiv_2505_01749/StegaEmbedding.lean`](Papers/arxiv_2505_01749/StegaEmbedding.lean) — Mask algebra,
  end-to-end exact secret recovery and cover-update invariance, Pythagorean parameter-energy
  decomposition, unauthorized-mask symmetric-difference error characterization, Eq. (9) MSE
  nonnegativity/interpolation/coordinate-derivative isolation, constant-predictor optimality
  via `TauCeti`, and strict monotonicity of `rmse` and `psnr`.
- [`Papers/arxiv_2505_01749/SirenAndRobustness.lean`](Papers/arxiv_2505_01749/SirenAndRobustness.lean) — Joint
  `ContDiff ℝ k` regularity of multi-layer SIREN networks in `(weights, coordinates)`, exact
  parameter counts for the 2D-image/audio/SDF SIREN configurations, exact secret invariance
  under bottom-`q` magnitude pruning with sharpness counterexample, combinatorial mask
  search-space lower bounds, and a concrete non-degenerate 9-parameter 2D-to-1D SIREN
  end-to-end witness.

## Source Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2505_01749.*`) |
| :--- | :--- |
| Section 3 & 4.1, Eq. (6) (`main.tex:220-266`): Unified INR `y = F_Θ(u)` | `ImplicitNeuralRep`, `sirenParamCount`, `affineLayer`, `sirenLayer`, `sirenForward`, `sirenForward_contDiff_joint`, `sirenForward_contDiff_coord`, `sirenForward_contDiff_weights` |
| Section 4.2, Algorithm 1 (`main.tex:270-333`): Implicit consensus mask `M_e` | `StegaMask`, `stegaCount`, `sortedAbsWeights`, `magnitudeThreshold`, `consensusMask`, `consensusMaskStrict`, `keyConsensusMask`, `keyConsensusMask_deterministic`, `consensusMask_support_card_eq_of_injective`, `consensusMaskOfCount_sum_optimal`, `consensusMask_sum_abs_optimal`, `consensusMask_sum_sq_optimal`, `consensusMask_support_mono`, `consensusMask_perm_bit`, `consensusMask_eq_of_abs_eq`, `consensusMask_pos_scale_invariant` |
| Section 4.3, Eqs. (7)–(8) (`main.tex:336-360`): Masked secret & stega weights | `applyMask`, `composeWeights`, `secretEval`, `stegaEval`, `composeWeights_applyMask`, `composeWeights_applyMask_complement`, `composeWeights_sq_norm_eq` |
| Section 4.3, Eq. (9) (`main.tex:363-366`): MSE objective `L` | `mseLoss`, `vecMseLoss`, `mseLoss_eq_sum_div`, `mseLoss_nonneg`, `mseLoss_eq_zero_iff`, `secretMseLoss_indep_off_mask`, `deriv_secretMseLoss_off_mask_eq_zero`, `coverMseLoss_indep_on_mask`, `deriv_coverMseLoss_on_mask_eq_zero`, `const_mseLoss_ge_sampleMean` |
| Section 4.4, Eqs. (10)–(11) (`main.tex:370-383`): Decryption & search space | `uInr_secret_exact_recovery`, `uInr_secret_mse_invariant_under_cover_update`, `wrongMask_sq_error_decomp`, `wrongMask_exact_recovery_iff`, `card_stegaMasks_with_card`, `card_stegaMasks_ge_ratio_pow`, `card_stegaMasks_half_exponential` |
| Section 5.1 (`main.tex:464`): RMSE & PSNR evaluation metrics | `rmse`, `psnr`, `rmse_strictMono`, `psnr_strictAnti` |
| Section 5.3 & Appendix 7.3 (`main.tex:554-579, 627-638`): Magnitude pruning | `magnitudePruneOfCount`, `magnitudePrune`, `pruningThreshold_lt_of_separation`, `magnitudePruneOfCount_preserves_secret_weights`, `magnitudePrune_preserves_secret_eval`, `magnitudePrune_preserves_secret_mse`, `magnitudePrune_erases_secret_counterexample` |
| Appendix 7.1 (`main.tex:611-614, 637`): Concrete SIREN architectures | `siren_image_paramCount`, `siren_audio_paramCount`, `siren_sdf_paramCount`, `uInr_siren_end_to_end_witness` |

## Formalization Notes

1. **Algorithm 1 strict vs. non-strict threshold inequality (`main.tex:297, 322`, `arXiv:2505.01749`):**
   Section 4.2 (`main.tex:297`) describes setting `p = ⌊S · N⌋` and selecting the top `S · 100%`
   weights, while Algorithm 1 line 322 writes the strict comparison `|w_i| > t_S` where `t_S` is
   the `p`-th largest weight magnitude. Whenever weight magnitudes are pairwise distinct and
   `1 ≤ p ≤ N`, the strict threshold excludes the `p`-th weight itself and selects `p - 1`
   weights (`Papers.arxiv_2505_01749.consensusMaskStrict_support_card_eq_pred_of_injective`),
   witnessed concretely at `N = 4, S = 1/2` by
   `Papers.arxiv_2505_01749.consensusMaskStrict_card_ne_floor_counterexample`. Using the
   non-strict comparison `|w_i| ≥ t_S` (with the empty mask at `p = 0`) selects exactly `p`
   weights whenever there is no boundary tie
   (`Papers.arxiv_2505_01749.consensusMask_support_card_eq_of_injective`).

2. **Algorithm 1 threshold sign convention (`main.tex:314, 318, 322`, `arXiv:2505.01749`):**
   Algorithm 1 sorts weights by absolute value (`main.tex:314`), states that `t_S` is "the value
   of the `p`-th largest weight in `W_e`" (`main.tex:318`), and tests `|w_i| > t_S`
   (`main.tex:322`). Taking the signed weight entry `w_{π(p-1)}` literally rather than its
   magnitude `|w_{π(p-1)}|` makes `|w_i| > t_S` hold for every weight whenever `w_{π(p-1)} < 0`,
   yielding the full mask (`Papers.arxiv_2505_01749.consensusMaskSignedStrict_selects_all_counterexample`).
   The formalization defines `magnitudeThreshold` using `|w_{π(p-1)}|`.

3. **Disjoint masked parameter composition in Eq. (8) (`main.tex:357`, `arXiv:2505.01749`):**
   Equation (8) uses the notation `W_fix ⊙ M_e ∪ W ⊙ M̄_e` to denote combining the frozen secret
   weights on `M_e` with the cover weights on `M̄_e`. Since `M_e` and `M̄_e` have disjoint
   supports, this operation is formalized algebraically as
   `composeWeights wFix wCover m = applyMask wFix m + applyMask wCover m.complement`.
