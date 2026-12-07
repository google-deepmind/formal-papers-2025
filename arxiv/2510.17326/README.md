# Approximate Nearest Neighbor Search of Large Scale Vectors on Distributed Storage

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, complexity analyses, index construction
invariants, and search / early-stopping criteria from `arXiv:2510.17326v1`.

## Source & Attribution

- **Title**: *Approximate Nearest Neighbor Search of Large Scale Vectors on Distributed Storage*
- **Author(s)**: Kun Yu, Jiabao Jin, Xiaoyao Zhong, Peng Cheng, Lei Chen, Zhitao Shen, Jingkuan Song, Hengtao Shen, Xuemin Lin
- **Copyright**: Copyright © 2025 Kun Yu, Jiabao Jin, Xiaoyao Zhong, Peng Cheng, Lei Chen, Zhitao Shen, Jingkuan Song, Hengtao Shen, Xuemin Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17326v1 (`arXiv:2510.17326v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

All declarations live in `namespace Papers.arxiv_2510_17326` on canonical `Mathlib` carriers
(`EuclideanSpace ℝ (Fin d)`, `SimpleGraph`, `Finset`, `Metric.closedBall`, `Asymptotics`) and
compile with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

- Every compiled mathematical definition (Definitions 1–5), complexity identity (Equations (1)–(4)),
  index construction invariant (Algorithms 2–4), and search/early-stopping property (Algorithms 1
  and 5, Section 5.1) in the source preprint (`main.tex`) is formalized.
- The strict asymptotic complexity claim in **Lemma 4.1** (`main.tex:559-561`) does not hold
  under the paper's standing hypothesis `0 < p < 1` (see `## Formalization Notes` below); no
  downstream mathematical claims depend on that strict asymptotic claim.
- Experimental benchmarks and empirical plots in Section 6 (`main.tex:1040-1356`) are outside
  theorem-proving scope.

## Formalization Notes

1. **Asymptotic versus pointwise comparison in Lemma 4.1 (`main.tex:542-561`, `arXiv:2510.17326v1`)**:
   For a fixed sample rate `0 < p < 1`, the algebraic simplification in Equation (2)
   (`pagBuildWork_eq_pagComplexity`), the two-stage Big-`O` derivation (`pagBuild_isBigO`), and
   the pointwise inequality `n log(p n) < n log n` for `n > 0` (`pagComplexity_lt_diskAnnComplexity`,
   with exact linear gap `n log(1 / p)` in `diskAnnComplexity_sub_pagComplexity`) all hold.
   However, because `log(p n) = log p + log n`, we have `n log(p n) ~ n log n` as `n → ∞`
   (`pagComplexity_isEquivalent_diskAnnComplexity`), so `n log(p n) = Θ(n log n)`
   (`pagComplexity_isTheta_diskAnnComplexity`), the Big-`O` complexity classes coincide
   (`O(n log(p n)) = O(n log n)`, `Papers.arxiv_2510_17326.pagComplexity_bigO_class_eq`), and
   `n log(p n)` is not `o(n log n)` (`Papers.arxiv_2510_17326.pagComplexity_not_isLittleO`,
   `Papers.arxiv_2510_17326.pagComplexity_not_isLittleO_nat`,
   `Papers.arxiv_2510_17326.lemma_4_1_pointwise_vs_asymptotic`,
   `Papers.arxiv_2510_17326.lemma_4_1_disproof`; standing-hypothesis non-vacuity verified at
   `p = 1/5` in `Papers.arxiv_2510_17326.lemma_4_1_standing_hypotheses_nonvacuous`). Thus the
   pointwise savings from `p < 1` does not yield a strictly lower asymptotic complexity class than
   DiskANN's `O(n log n)`, and the literal claim in Lemma 4.1 (`main.tex:559-561`) that
   $O(n \log(p n))$ is strictly lower than DiskANN's $O(n \log n)$ does not hold for any fixed
   `0 < p < 1`. No downstream results were omitted as a result: all other definitions,
   complexity equations, index construction invariants, and search properties in the paper are
   logically independent of Lemma 4.1's asymptotic strictness claim and are formalized in full.
2. **Squared Euclidean distance versus Euclidean metric in Section 5.1 (`main.tex:284, 952-963`,
   `arXiv:2510.17326v1`)**:
   Table 1 (`main.tex:284`) defines `δ(·, ·)` as squared Euclidean distance `‖x - y‖²`, while
   Section 5.1 (`main.tex:952-963`) derives the early-stopping sphere-overlap criterion
   `d + r_i + r_j` from the triangle inequality. Under Euclidean metric distance `dist`, the
   partition containment (`app_partition_subset_query_ball`), exact sphere-overlap equivalence
   (`app_closedBall_inter_nonempty_iff`), and `1`-NN / `k`-NN pruning soundness theorems
   (`app_pruning_excludes_nearest_neighbor`, `app_pruning_excludes_k_nearest_neighbors`) hold
   verbatim. Under literal squared Euclidean distance `δ`, however, the additive threshold
   `δ(q, c₁) + R₁ + R₂ < δ(q, c₂)` does not prevent overlap and can prune a partition containing
   the unique exact nearest neighbor of `q` (`app_sqDist_additive_pruning_counterexample`). The
   sharp squared-distance threshold `(√δ(q, c₁) + √R₁ + √R₂)² < δ(q, c₃)`
   (`app_sqDist_exact_pruning_sound`) and the square-root-free Cauchy–Schwarz sufficient threshold
   `3 (δ(q, c₁) + R₁ + R₂) < δ(q, c₃)` (`app_sqDist_cauchy_schwarz_pruning_sound`) restore exact
   pruning soundness.
3. **Break-condition argument in Algorithm 5 (`main.tex:1023` vs `main.tex:952`,
   `arXiv:2510.17326v1`)**:
   Algorithm 5 line 1023 prints `δ(q, p*) ≥ ρ (δ(v*, p*) + D[v*] + D[p*])`, where `δ(v*, p*)`
   appears in place of the query-to-nearest-centroid distance `d = δ(q, v*)` described in
   Section 5.1 (`main.tex:952`). When `p* = v*` with `D[v*] = 0` and `q ≠ v*`, the literal printed
   test holds for every `ρ > 0` (`algo_5_break_condition_typo_counterexample`).

## Module Overview

- `Papers/arxiv_2510_17326.lean`: top-level re-export umbrella.
- `Papers/arxiv_2510_17326/Defs.lean`: Table 1 (`sqEuclideanDist`), Definitions 1–2
  (`IsNearestNeighbor`, `IsApproxNearestNeighbor`), `k`-NN and Equation (1) (`IsKNearestNeighbors`,
  `recallAtK`), Definitions 3–4 (`IsProximityGraph`, `IsPointAggregationGraph` with canonical
  partition decomposition, cardinality conservation, connectivity transfer, and assignment
  construction), and Definition 5 (`RngOccludes`).
- `Papers/arxiv_2510_17326/Complexity.lean`: Equations (2)–(4) (`pagBuildWork_eq_pagComplexity`,
  `pagBuild_isBigO`, `diskAnnPartitionedWork_eq`, `cicBuildWork_eq_cicComplexity`,
  `cicBuild_isBigO`, `cicParallelSpan_lt_native`) and the Lemma 4.1 asymptotic refutation.
- `Papers/arxiv_2510_17326/Construction.lean`: Algorithm 2 naive PAG partitioning and exact-NN
  Voronoi property (`naivePag_voronoi_of_exact_nn`), Algorithm 3 DRS capacity/radius/disjointness
  invariants, cardinality conservation, necessary promotion, and PAG construction (`drsRun_sound`,
  `drsRun_promotion_necessary`, `DrsValid.exists_isPointAggregationGraph`), Section 4.3 RNG
  acyclicity, `60°` angular separation (`rngNonOccluded_inner_le`), and greedy redundancy
  selection (`rngSelect_sound`), and Algorithm 4 CIC partition filtering and pruned proximity
  graph validity (`cicPrunedGraph_isProximityGraph`).
- `Papers/arxiv_2510_17326/Search.lean`: Algorithm 1 greedy graph search termination, heap-size
  invariant, monotone best-candidate distance, local optimality, and exactness on `⊤`
  (`greedySearch_terminates`, `greedySearch_local_optimum`, `greedySearch_exact_on_complete`);
  Section 5.1 APP sphere-overlap equivalence, `1`-NN / `k`-NN pruning soundness, squared-distance
  counterexample, and repairs; Algorithm 5 asynchronous search invariants and termination
  (`asyncSearch_invariants`, `asyncSearch_terminates`); and a non-degenerate `2D` joint witness
  (`dsann_joint_nonvacuity_witness`).

## Source Correspondence

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2510_17326` |
| :--- | :--- |
| Table 1 (`main.tex:281-284`) | `sqEuclideanDist`, `sqEuclideanDist_eq_sum`, `sqEuclideanDist_le_iff_dist_le` |
| Definition 1 (`def:nns`, `main.tex:304-308`) | `IsNearestNeighbor`, `exists_isNearestNeighbor`, `isNearestNeighbor_iff_dist` |
| Definition 2 (`def:anns`, `main.tex:315-322`) | `IsApproxNearestNeighbor`, `isApproxNearestNeighbor_iff_exists`, `isApproxNearestNeighbor_zero_iff` |
| Equation (1) (`eq:recall`, `main.tex:324-334`) | `IsKNearestNeighbors`, `exists_isKNearestNeighbors`, `recallAtK`, `recallAtK_eq_div_k`, `recallAtK_eq_one_iff` |
| Algorithm 1 (`algo:greedy_search`, `main.tex:434-452`) | `greedySearch`, `greedySearch_terminates`, `greedySearch_local_optimum`, `greedySearch_exact_on_complete` |
| Definition 3 (`def:pg`, `main.tex:482-490`) | `IsProximityGraph`, `isProximityGraph_mono`, `isProximityGraph_iff_dist` |
| Definition 4 (`def:pag`, `main.tex:492-502`) | `IsPointAggregationGraph`, `partitionList_disjoint`, `biUnion_partitionList_eq_sdiff`, `sum_card_partitionList`, `connected_of_isPointAggregationGraph`, `isPointAggregationGraph_ofAssignment` |
| Equation (2) (`main.tex:545-555`) | `pagBuildWork_eq_pagComplexity`, `pagBuild_isBigO`, `pagComplexity_lt_diskAnnComplexity` |
| Lemma 4.1 (`main.tex:559-561`) | `lemma_4_1_disproof`, `pagComplexity_not_isLittleO`, `pagComplexity_bigO_class_eq`, `lemma_4_1_standing_hypotheses_nonvacuous` (negated; see `## Formalization Notes`) |
| Algorithm 2 (`algo:naive_pag_build`, `main.tex:576-594, 617-618`) | `naivePagPartitionList`, `naivePagPartitionList_eq_pag`, `naivePag_voronoi_of_exact_nn` |
| Section 4.2 & Algorithm 3 (`algo:drs`, `main.tex:596-758`) | `drsCapacity`, `drsCappedRadius`, `drsRun`, `drsRun_sound`, `DrsValid.card_conservation`, `drsRun_promotion_necessary`, `DrsValid.exists_isPointAggregationGraph` |
| Section 4.3 & Definition 5 (`def:rng`, `main.tex:778-848`) | `RngOccludes`, `rngOccludes_wellFounded`, `not_rngOccludes_of_isNearestNeighbor`, `rngNonOccluded_inner_le`, `rngSelect_sound` |
| Section 4.4, Eq. (3)–(4), Algorithm 4 (`algo:cic`, `main.tex:850-931`) | `diskAnnPartitionedWork_eq`, `cicBuildWork_eq_cicComplexity`, `cicBuild_isBigO`, `cicParallelSpan_lt_native`, `CicPartitionFilter`, `cicPrunedGraph_isProximityGraph` |
| Section 5.1 APP (`main.tex:936-975`) | `app_partition_subset_query_ball`, `app_closedBall_inter_nonempty_iff`, `app_pruning_strict_dominance`, `app_pruning_excludes_nearest_neighbor`, `app_pruning_excludes_k_nearest_neighbors`, `app_scaled_pruning_sound`, `app_sqDist_additive_pruning_counterexample`, `app_sqDist_exact_pruning_sound`, `app_sqDist_cauchy_schwarz_pruning_sound` |
| Section 5.2 & Algorithm 5 (`algo:search`, `main.tex:977-1038`) | `asyncSearch`, `asyncSearch_invariants`, `asyncSearch_terminates`, `algo_5_break_condition_typo_counterexample` |
| Non-vacuity witness | `dsann_joint_nonvacuity_witness` |
