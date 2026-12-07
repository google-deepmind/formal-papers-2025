# EnhanceGraph (`arXiv:2506.13144`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, theorem, Voronoi geometry, and graph-search
algorithms from *EnhanceGraph: A Continuously Enhanced Graph-based Index for High-dimensional
Approximate Nearest Neighbor Search* (`arXiv:2506.13144`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *EnhanceGraph: A Continuously Enhanced Graph-based Index for High-dimensional Approximate Nearest Neighbor Search*
- **Author(s)**: Xiaoyao Zhong, Jiabao Jin, Peng Cheng, Mingyu Yang, Haoyang Li, Zhitao Shen, Heng Tao Shen, Jingkuan Song
- **Copyright**: Copyright © 2025 Xiaoyao Zhong, Jiabao Jin, Peng Cheng, Mingyu Yang, Haoyang Li, Zhitao Shen, Heng Tao Shen, Jingkuan Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13144 (`arXiv:2506.13144`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all formal mathematical definitions, Theorem 4.1, the Voronoi-diagram
self-generated query geometry, Algorithms 1–4, their structural invariants and recall/space
guarantees, and the Example 1 heap-eviction and conjugate-recovery phenomenon from Sections 2–5
of `arXiv:2506.13144`. Empirical experiments, QPS/recall plots, and C++ benchmark measurements in
Section 6 are not formalized.

All declarations live in `namespace Papers.arxiv_2506_13144` and are re-exported through
`Papers/arxiv_2506_13144.lean`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2506_13144/Defs.lean` | Definitions 1–3 (`IsKNNSet`, `IsStrictKNNSet`, `recallAtK`, `IsGlobalOptimum`, `IsLocalOptimum`, `ProximityGraph` with Mathlib `Digraph` bridge), `GreedySearchState`, and deterministic distance-ordered selection (`distLe`, `topKByDist`, `nearestByDist`). |
| `Papers/arxiv_2506_13144/LocalOptimum.lean` | Theorem 4.1 (`localOptimum_mem_of_isStrictKNNSet`, `localOptimum_mem_of_unique_isKNNSet`, `localOptimum_mem_of_dist_injOn`), unconditional tie-tolerant counterparts (`dist_localOptimum_le_outside_isKNNSet`, `exists_isKNNSet_mem_of_recall_pos`), and `EuclideanSpace ℝ (Fin 2)` non-vacuity and tie-sharpness witnesses. |
| `Papers/arxiv_2506_13144/Voronoi.lean` | Definition 4 (`voronoiCell`, `voronoiDiagram`), nearest-neighbor characterization, covering, closedness, convexity in real inner product spaces (`convex_voronoiCell`), Equation (1) (`generatedQuery`), exclusion from `V_D(x_k)` for `ω > 1/2`, inclusion in `V_D(x_b)` for adjacent/nearest-neighbor sites, and `EuclideanSpace ℝ (Fin 2)` witnesses. |
| `Papers/arxiv_2506_13144/Search.lean` | Algorithm 1 (`greedySearch`, well-founded termination, visited/neighbor minimality, navigability/MSNET global optimality), Algorithm 2 (`greedySearchWithConjugate`, visited-set overhead, global-optimum and `Recall@k` guarantees), Example 1 trap/recovery witness, and connected-graph Algorithm 1 tie counterexample. |
| `Papers/arxiv_2506_13144/Construction.lean` | Algorithm 3 (`conjugateGraphUpdate`, historical/similar-query recovery, `|E_self| ≤ k_g |D|`, and `|E| ≤ M |D|` rank bound), Algorithm 4 (`constructProximityAndConjugate`, Phase 2 disjointness, union preservation, conjugate degree/edge-count bounds, back-edge pruning), and an end-to-end `EuclideanSpace ℝ (Fin 2)` pipeline witness. |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2506_13144` |
| :--- | :--- |
| Definition 1: $k$-NNs Search (`main.tex:159-162`) | `IsKNNSet`, `IsStrictKNNSet`, `exists_isKNNSet`, `isStrictKNNSet_iff_unique` |
| Recall@$k$ and $x_g$ (`main.tex:163`) | `recallAtK`, `IsGlobalOptimum`, `IsUniqueGlobalOptimum`, `exists_isGlobalOptimum` |
| Definition 2: Proximity Graph (`main.tex:166-168`) | `ProximityGraph`, `ProximityGraph.toDigraph`, `ProximityGraph.toDigraph_injective` |
| Algorithm 1: Greedy Search (`main.tex:176-196`) | `GreedySearchState`, `greedySearchLoop`, `greedySearch`, `greedySearch_localOptimum_le_visited`, `greedySearch_localOptimum_le_neighbors`, `greedySearch_globalOptimum_of_navigable` |
| Definition 3: Local Optimum (`main.tex:201-204`) | `IsLocalOptimum`, `isLocalOptimum_nearestByDist` |
| Example 1: Local optimum trap (`main.tex:207`) | `example_1_localOptimum_and_conjugate_recovery` |
| Algorithm 2: Greedy Search with Conjugate Graph (`main.tex:246-263`) | `greedySearchWithConjugate`, `greedySearchWithConjugate_visited_overhead`, `greedySearchWithConjugate_localOptimum_le`, `greedySearchWithConjugate_recovers_globalOptimum`, `greedySearchWithConjugate_recall1_eq_one`, `greedySearchWithConjugate_recallAtK_ge` |
| Theorem 4.1 (`main.tex:297-303`) | `localOptimum_mem_of_isStrictKNNSet`, `localOptimum_mem_of_unique_isKNNSet`, `localOptimum_mem_of_dist_injOn`, `exists_isKNNSet_mem_of_recall_pos`, `exists_counterexample_theorem_4_1_with_ties`, `theorem_4_1_greedySearch_tie_counterexample` |
| Definition 4: Voronoi Diagram (`main.tex:347-349, 357`) | `voronoiCell`, `voronoiDiagram`, `mem_voronoiCell_iff_isGlobalOptimum`, `iUnion_voronoiCell_eq_univ`, `isClosed_voronoiCell`, `convex_voronoiCell` |
| Equation (1) & Voronoi placement (`main.tex:369-376`) | `generatedQuery`, `dist_generatedQuery_lt_iff`, `generatedQuery_notMem_voronoiCell_right`, `generatedQuery_mem_voronoiCell_of_midpoint`, `generatedQuery_mem_voronoiCell_of_nearestNeighbor`, `voronoi_generatedQuery_euclidean_witness`, `exists_generatedQuery_notMem_voronoiCell_left` |
| Algorithm 3: Conjugate Graph Update & $O(Mn)$ edge bound (`main.tex:388-436`) | `approxKgNNs`, `selfGeneratedSearchLog`, `conjugateGraphUpdate`, `conjugateGraphUpdate_fixes_historical_query`, `conjugateGraphUpdate_fixes_historical_query_recall1`, `card_selfGeneratedSearchLog_le`, `card_rank_bounded_edges_le`, `edgeCount_conjugateGraphUpdate_le_of_rank_bound` |
| Algorithm 4: Proximity and Conjugate Graph Construction (`main.tex:443-486`) | `addUndirectedEdgePruned`, `constructPhase1`, `constructProximityAndConjugate`, `constructProximityAndConjugate_disjoint`, `constructProximityAndConjugate_union_eq`, `constructProximityAndConjugate_conjugate_edgeCount_le`, `enhanceGraph_end_to_end_edgeCount_le`, `enhanceGraph_pipeline_euclidean_witness` |

## Formalization Notes

1. **Boundary-tie hypothesis in Theorem 4.1 (`\label{theo:local_opt_locate}`, `main.tex:297-303`, `arXiv:2506.13144`)**:
   Definition 1 (`main.tex:159-162`) defines an accurate $k$-NNs set $NN_k(x_q)$ using the non-strict inequality $\mathrm{dis}(x_r, x_q) \le \mathrm{dis}(x_b, x_q)$ for $x_r \in NN_k(x_q)$ and $x_b \in D \setminus NN_k(x_q)$. In the proof of Theorem 4.1 (`main.tex:303`), the argument invokes the strict separation $\mathrm{dis}(x_l', x_q) < \mathrm{dis}(x, x_q)$ for all $x \notin NN_k(x_q)$. Under the non-strict inequality alone, when distinct base points tie at the $k$-th distance threshold, a local optimum $x_l$ of $ANN_k(x_q)$ can satisfy $\mathrm{Recall@}k > 0$ while $x_l \notin NN_k(x_q)$. This boundary sensitivity is witnessed in `EuclideanSpace ℝ (Fin 2)` by `Papers.arxiv_2506_13144.exists_counterexample_theorem_4_1_with_ties` and, for an actual execution of Algorithm 1 on a connected 4-vertex proximity graph, by `Papers.arxiv_2506_13144.theorem_4_1_greedySearch_tie_counterexample`. We formalize both the exact strict-boundary / unique-$k$-NN theorem (`localOptimum_mem_of_isStrictKNNSet`, `localOptimum_mem_of_unique_isKNNSet`, `localOptimum_mem_of_dist_injOn`, with `isStrictKNNSet_iff_unique` showing that strict boundary separation is equivalent to uniqueness of $NN_k(x_q)$) and unconditional tie-tolerant versions under Definition 1 as written (`dist_localOptimum_le_outside_isKNNSet`, `exists_isKNNSet_mem_of_recall_pos`, proving that $x_l$ always belongs to *some* accurate $k$-NNs set).

2. **Nearest-neighbor recovery statement referenced at `main.tex:433`**:
   Line 433 of `main.tex` contains the introductory sentence *"We have the following theorem to guarantee the accuracy of the nearest neighbor search with our EnhanceGraph framework:"* with no theorem block following it in the staged source. The nearest-neighbor and top-$k$ recovery guarantees described in the surrounding text (`main.tex:143, 241, 268, 426, 486`) are formalized directly in `Search.lean` (`greedySearchWithConjugate_recovers_globalOptimum`, `greedySearchWithConjugate_recall1_eq_one`, `greedySearchWithConjugate_recallAtK_ge`) and `Construction.lean` (`conjugateGraphUpdate_fixes_historical_query`, `conjugateGraphUpdate_fixes_historical_query_recall1`).

3. **Expanded vs. visited sets and deterministic tie-breaking in Algorithm 1 (`main.tex:176-200`)**:
   Following the prose specification in `main.tex:199`, `GreedySearchState` tracks already-expanded vertices (`expanded`) separately from visited vertices (`visited`), ensuring neighbors inserted into `C` and `V` remain eligible for expansion while guaranteeing well-founded termination in at most $|D \cup I|$ steps. Deterministic `argmin` and top-$k$/top-$L$ selection are parameterized by an explicit tie-breaking order `tie : LinearOrder X`, and all uniqueness/strict-boundary theorems and Euclidean witnesses hold uniformly for every `tie`.
