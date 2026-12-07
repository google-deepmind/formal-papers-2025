# CRouting: Reducing Expensive Distance Calls in Graph-Based Approximate Nearest Neighbor Search (`arXiv:2509.00365`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, distance estimators, high-dimensional angle distribution, distance-metric transformations, and graph-search algorithms from *CRouting: Reducing Expensive Distance Calls in Graph-Based Approximate Nearest Neighbor Search* (`arXiv:2509.00365`). All definitions, theorems, and concrete witnesses are formalized in `namespace Papers.arxiv_2509_00365` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *CRouting: Reducing Expensive Distance Calls in Graph-Based Approximate Nearest Neighbor Search*
- **Author(s)**: Zhenxin Li, Shuibing He, Jiahao Guo, Xuechen Zhang, Xian-He Sun, Gang Chen
- **Copyright**: Copyright © 2025 Zhenxin Li, Shuibing He, Jiahao Guo, Xuechen Zhang, Xian-He Sun, Gang Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00365 (`arXiv:2509.00365v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, geometric identities, probabilistic distribution laws, distance-metric reductions, evaluation metrics, and graph-search algorithms presented in the compiled source (`main.tex`):

- **Euclidean geometry, distance estimators, and metric transformations** (`Papers/arxiv_2509_00365/Geometry.lean`): FINGER's orthogonal projection decomposition (Eq. 1), the naive reverse triangle-inequality lower bound and pruning soundness (Eq. 2), CRouting's Law-of-Cosines estimator `cosineEst` with exactness at the true angle, boundary specializations (`θ = 0, π/2, π`), monotonicity of the pruning region in `θ ∈ [0, π]`, exact lower-bound characterization (`cosineEst θ ≤ dist ↔ θ ≤ ∠ n c q`), characterization of false-negative pruning errors (`∠ n c q < θ`), inner-product and cosine distance transformations (Eq. 4) including order equivalence on unit-normalized vectors, and the `Recall@K` and relative estimation error metrics.
- **High-dimensional angle distribution and concentration** (`Papers/arxiv_2509_00365/AngleDistribution.lean`): Equation (3) defining `P_d(η) = (Γ(d / 2) / (Γ((d - 1) / 2) √π)) sin^(d - 2)(η)` for `d ≥ 2`, its exact Wallis–Gamma normalization `∫₀^π P_d(η) dη = 1`, symmetry around `π / 2`, strict unimodality peaking at orthogonality `η = π / 2` for `d ≥ 3`, sharp asymptotic bounds `√((d - 2) / (2π)) ≤ P_d(π / 2) ≤ √((d - 1) / (2π))`, exponential tail concentration around `π / 2` as `d → ∞`, and exact realization as the law of `InnerProductGeometry.angle X Y` for two independent standard Gaussian random vectors `X, Y ~ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))`.
- **Graph-based greedy search and CRouting algorithms** (`Papers/arxiv_2509_00365/GraphSearch.lean`): Algorithm 1 (`alg:search`, Greedy Search), the pruning-only ablation `CRouting_O`, and Algorithm 2 (`alg:search_ours`, CRouting with pruning and error correction) on finite proximity graphs; termination within `|V|` outer iterations with exact distance-call accounting `distCalls + 1 = |visited|`, the error-correction revisit guarantee, exact lockstep simulation proving that any valid lower-bound estimator (in particular triangle-inequality pruning `θ = 0`) returns the identical top-results set `T` as Greedy Search while saving `|pruned \ visited|` exact distance calls, and two concrete non-degenerate witnesses in `EuclideanSpace ℝ (Fin 2)`.

Empirical systems benchmarks (QPS, recall–QPS curves, recall–speedup curves, hardware timing breakdowns, construction times, and index sizes on SIFT, DEEP, MSONG, MNIST, GIST, and SIFT-100M in Sections 2.2, 4.1, and 5) are experimental measurements and outside formal proof scope; as noted by the authors in Section 5.4 (`main.tex:1137`), general worst-case approximation error bounds on arbitrary empirical datasets are not proved in the paper.

## Module Structure

- [Papers/arxiv_2509_00365.lean](Papers/arxiv_2509_00365/): Re-export entry point importing all three submodules.
- [Papers/arxiv_2509_00365/Geometry.lean](Papers/arxiv_2509_00365/Geometry.lean): Orthogonal projection decomposition, triangle inequality, Law-of-Cosines distance estimator, inner-product/cosine transformations, and evaluation metrics.
- [Papers/arxiv_2509_00365/AngleDistribution.lean](Papers/arxiv_2509_00365/AngleDistribution.lean): High-dimensional angle density `anglePDF`, Wallis–Gamma normalization, unimodality, exact Gaussian realization, and concentration around `π / 2`.
- [Papers/arxiv_2509_00365/GraphSearch.lean](Papers/arxiv_2509_00365/GraphSearch.lean): Algorithms 1 and 2, `CRouting_O`, termination, error-correction revisit theorem, lockstep simulation/savings theorem, and concrete witnesses in `EuclideanSpace ℝ (Fin 2)`.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2509_00365` |
| :--- | :--- |
| Algorithm 1 (`alg:search`, lines 487–518) | `ProximityGraph`, `SearchState`, `greedyNeighborStep`, `outerStep`, `greedySearch`, `greedySearch_terminates` |
| Eq. (1), FINGER decomposition (Sec. 2.3, lines 600–605) | `projOnto`, `resFrom`, `projCoeff`, `projOnto_eq_smul`, `norm_projOnto_div_norm`, `finger_dist_sq_decomp` |
| Eq. (2), triangle-inequality lower bound (Sec. 3.2, lines 697–702) | `reverse_triangle_lower_bound`, `triangle_pruning_sound`, `triangle_pruning_sound_strict`, `cosineEst_zero` |
| Eq. (3), high-dim angle PDF & concentration (Sec. 3.3, lines 714–728) | `anglePDFConst`, `anglePDF`, `integral_sin_pow_eq_inv_anglePDFConst`, `integral_anglePDF_eq_one`, `anglePDF_symm`, `anglePDF_strictMonoOn`, `anglePDF_strictAntiOn`, `anglePDFConst_le_sqrt`, `sqrt_le_anglePDFConst`, `anglePDF_tail_le`, `tendsto_anglePDF_tail_zero`, `stdGaussian_angle_fixed_measureReal_eq`, `stdGaussian_prod_angle_measureReal_eq`, `tendsto_stdGaussian_angle_orthogonal` |
| Cosine estimator, monotonicity, & false-negative pruning (Secs. 3.3 & 4.2, lines 710–713, 801–834) | `cosineEstSq`, `cosineEst`, `dist_eq_cosineEst_true_angle`, `cosineEst_pi_div_two`, `cosineEst_pi`, `abs_sub_le_cosineEst`, `cosineEst_le_add`, `cosineEst_mono_angle`, `cosineEst_strictMono_angle`, `pruning_region_mono`, `cosineEst_le_dist_iff`, `cosine_pruning_sound_of_angle_ge`, `false_negative_implies_angle_lt`, `cosineEst_sq_error_eq`, `overestimation_error_mono` |
| Algorithm 2 (`alg:search_ours`, lines 861–900), error correction (lines 826–855), & `CRouting_O` (line 1023) | `croutingNeighborStep`, `pruneOnlyNeighborStep`, `croutingSearch`, `croutingCosineSearch`, `croutingPruneOnlySearch`, `croutingSearch_terminates`, `crouting_error_correction_revisit`, `crouting_eq_greedy_of_lowerBound`, `crouting_triangle_eq_greedy`, `witness_triangle_strict_savings`, `witness_error_correction_recovers_nearest` |
| Eq. (4), inner-product & cosine distance transforms (Sec. 4.3, lines 902–921) | `ipDist`, `cosineDist`, `ipDist_eq_one_sub_mul_cos`, `dist_sq_eq_of_ipDist`, `dist_sq_eq_norm_sq_sub_two_mul_cos`, `cosineDist_eq_ipDist_of_norm_eq_one`, `dist_sq_eq_two_mul_cosineDist_of_norm_eq_one`, `dist_le_iff_cosineDist_le_of_norm_eq_one`, `dist_le_iff_ipDist_le_of_norm_eq_one`, `cosineEst_via_ipDist` |
| `Recall@K` & relative error metrics (Secs. 5.1 & 5.4, lines 996–998, 1141) | `recallAtK`, `recallAtK_nonneg`, `recallAtK_eq_zero_of_disjoint`, `recallAtK_le_one`, `recallAtK_eq_one_iff`, `relativeError`, `relativeError_nonneg`, `relativeError_cosineEst_eq` |

## Formalization Notes

- **Priority-queue tie-breaking and extraction (`alg:search`, `alg:search_ours`):** In both Algorithm 1 and Algorithm 2, extracting the nearest element `c` from candidate queue `C` removes `c` from `C` (as stated in Section 2.1, `main.tex:480`), and resizing `T` to capacity `efs` removes its farthest element. Ties between equidistant vertices are broken deterministically via the lexicographic order on `ℝ ×ₗ V` (`distKey`), ensuring both algorithms are well-defined deterministic functions on any `[LinearOrder V]`.
- **Signed vs. unsigned projection coefficient (`main.tex:605`):** In the background summary of FINGER (Section 2.3), Equation (1) holds identically for the orthogonal projection `projOnto c x = (⟪c, x⟫ / ‖c‖ ^ 2) • c` (`Submodule.starProjection (ℝ ∙ c)`). The norm ratio `‖projOnto c n‖ / ‖c‖` equals `|⟪c, n⟫ / ‖c‖ ^ 2|` for `c ≠ 0` (`norm_projOnto_div_norm`), which agrees with the signed coefficient `projCoeff c n` whenever `0 ≤ ⟪c, n⟫`.
- **Random vector model for Equation (3) (`main.tex:718-724`):** Equation (3) is proved for two independent standard Gaussian random vectors `X, Y ~ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))` (`d ≥ 2`), whose normalized directions are independent and uniformly distributed on the unit sphere `S^(d - 1)`.
