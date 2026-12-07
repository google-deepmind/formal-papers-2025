# Formalization of `arXiv:2510.06505v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**All mathematical results are formally verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.**

## Formalization Notes

- **Theorem 4.4 and Appendix C.2 (Assumption C.1)**: Theorem 4.4 states the assumption `‖EWM(G_I) - g_bar‖_2 < ε * √d` (printed in display math with single bars `| ... |_2` in Section 4 and `‖ ... ‖_2` in Assumption C.1), which is faithfully formalized as the `referenceEWMAccurateEvent` condition with the Euclidean norm `‖·‖_2`. Notice that the paper's Remark/Theorem 4.4 analysis takes `0 < π ≤ 1 / 2` and `0 < ε < Δ`, while Corollary 4.5 supplies a `1 - 2d exp(-2 M_in (1/2 - μ_4 / ε^4)^2)` high-probability bound for `referenceEWMAccurateEvent` without sub-Gaussian inliers (`two_sided_misclassification_bound_fourth_moments`), and Theorem 4.2 discharges `referenceEWMAccurateEvent` unconditionally when `σ √(2 log(4dm/δ)) < ε < Δ` (`two_sided_misclassification_bound_subgaussian`).
- **Algorithm 1 (Medix) update order**: Algorithm 1 initializes `O ← ∅`, `I_k ← ∅`, places `O ← O ∪ I_k` at the top of the `while` loop, computes `I_k`, sets `S ← S \ I_k`, and updates `δ_max` on `S`, returning `O` on exit; following the accompanying prose in Section 3.1 (which maintains `O ⊔ S = S_wild` by collecting each removed batch `I_k` into `O`), `medixLoop` / `medixRun` commits `(O ∪ I_k, S \ I_k)` atomically at each step (`disjoint_medixRun`, `medixRun_union_eq_univ`) and checks `|maxLeaveOneOutDrop G g_bar S| ≤ ε` on the updated active set `S`, while supporting early termination (`medixRun_eq_single_step_of_le_eps`) and Remark 4.6 single-step greedy optimality (`greedyStep_one_optimal`, `isIdealEWMFilter_medixRun_zero_one`).

## Source & Attribution

- **Title**: *Medix: Out-of-Distribution Detection from Unlabeled Wild Data via Robust Gradient Statistics*
- **Author(s)**: Momin Abbas, Ali Falahati, Hossein Goli, Mohammad Mohammadi Amiri
- **Copyright**: Copyright © 2026 Momin Abbas, Ali Falahati, Hossein Goli, Mohammad Mohammadi Amiri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06505 (`arXiv:2510.06505v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This formalization covers all theoretical definitions, assumptions, algorithmic specifications, theorems, corollaries, and remarks compiled in `main.tex` (`arXiv:2510.06505v2`), proved entirely inside `namespace Papers.arxiv_2510_06505` on canonical `EuclideanSpace ℝ (Fin d)`, `ProbabilityTheory.centralSampleMedian`, `ProbabilityTheory.sampleMean`, `ProbabilityTheory.coordinateSampleMedian`, and Mathlib probability/sub-Gaussian carriers. Method overview diagrams, empirical plots, and benchmark/ablation tables (Section 5, Figures 1–7, Tables 1–9, Appendix A.1–A.11 empirical plots) contain no mathematical theorems and are outside the scope of the Lean formalization; mathematical claims and Section 4 assumptions are additionally witnessed on a nontrivial non-degenerate product Bernoulli space (`m = 6000, d = 2, π = 2 / 5, δ = δ₁ = 1 / 4, σ = σ_out = 1, ε = 5, Δ = 9, μ₄ = 1`) in `exists_joint_medix_huber_realization` and `exists_joint_medix_huber_idealEWMFilter_guarantees` (with probability at least `1 / 2` and error bounds strictly below `1`).

No custom axioms or external `megatheorem` axioms are used: every declaration depends only on standard Lean axioms.

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | `Papers.arxiv_2510_06505` | Re-exports all seven modules |
| Reusable EWM carrier | `PaperLib.Statistics.Nonparametric.CoordinateMedian` | `ProbabilityTheory.finsetSampleMedian`, `coordinateSampleMedian`, `finsetEuclideanMean` |
| Sec. 2–4 & App. A.11 setup | `Papers/arxiv-2510.06505/Defs.lean` | `huberMixture`, `falsePositiveRate`, `truePositiveRate`, `IsInDERM`, `meanInDGradient`, `detectorLoss`, `ewmDeviation`, `IsIdealEWMFilter`, `idealEWMFilter`, `inlierMisclassificationRate`, `outlierRetentionRate`, `card_sdiff_eq_card_inter_compl` |
| Sec. 4 Huber mixture & Assumptions 4.1, 4.3, C.1 | `Papers/arxiv-2510.06505/HuberMixture.lean` | `inlierSet`, `outlierSet`, `inlierCount`, `outlierCount`, `wildGradient`, `IsHuberIndicatorFamily`, `map_wildGradient_eq_huberMixture`, `IsSubgaussianInlierFamily`, `IsSeparatedSubgaussianOutlierFamily`, `referenceEWMAccurateEvent` |
| Algorithm 1 & Remark 4.6 | `Papers/arxiv-2510.06505/GreedyAlgorithm.lean` | `leaveOneOutDrop`, `topKDropIndices`, `maxLeaveOneOutDrop`, `medixLoop`, `medixRun`, `medixDetectedOutliers`, `greedyStep_one_optimal`, `isIdealEWMFilter_medixRun_zero_one`, `exists_greedy_outlier_separation_witness` |
| Theorem 4.2 & Corollary 4.5 | `Papers/arxiv-2510.06505/InlierAndMomentBounds.lean` | `inlierCount_hoeffding_lower_tail`, `contamination_ratio_le`, `subgaussian_inlier_coord_union_bound`, `inlier_ewm_accuracy_bound`, `inlier_misclassification_bound`, `reference_ewm_accuracy_of_fourth_moments`, `reference_ewm_strict_accuracy_of_fourth_moments` |
| Theorem 4.4 | `Papers/arxiv-2510.06505/OutlierBound.lean` | `irregularOutlierSet`, `outlierGoodEvent`, `sqrt_two_div_le_inv_sq`, `card_retained_outliers_le`, `outlierRetentionRate_le_of_mem_outlierGoodEvent`, `outlier_misclassification_bound` |
| Sec. 4 two-sided synthesis | `Papers/arxiv-2510.06505/TwoSidedGuarantees.lean` | `referenceEWMAccurate_of_fourth_moments_huber`, `two_sided_misclassification_bound_conditional`, `two_sided_misclassification_bound_subgaussian`, `two_sided_misclassification_bound_fourth_moments` |
| Joint hypothesis witness | `Papers/arxiv-2510.06505/JointRealization.lean` | `exists_joint_medix_huber_realization`, `exists_joint_medix_huber_idealEWMFilter_guarantees` |
