# Linear-Time Multilevel Graph Partitioning via Edge Sparsification (`arXiv:2504.17615`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *Linear-Time Multilevel Graph Partitioning via Edge Sparsification* by Lars Gottesbüren, Nikolai Maas, Dominik Rosch, Peter Sanders, and Daniel Seemaier (`arXiv:2504.17615`). All theorems and lemmas are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2504_17615` (`Papers/arxiv_2504_17615/`).

## Source & Attribution

- **Title**: *Linear-Time Multilevel Graph Partitioning via Edge Sparsification*
- **Author(s)**: Lars Gottesbüren, Nikolai Maas, Dominik Rosch, Peter Sanders, Daniel Seemaier
- **Copyright**: Copyright © 2025 Lars Gottesbüren, Nikolai Maas, Dominik Rosch, Peter Sanders, and Daniel Seemaier
- **Source**: https://arxiv.org/abs/2504.17615 (`arXiv:2504.17615v1`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers 100% of the formal mathematical definitions, theorems, lemmas, and theoretical analyses in the source paper (`main.tex`, Sections 2, 4, and 5):

1. **Preliminaries & Cluster Contraction (`Defs.lean`)**: Weighted simple undirected graphs (`WeightedGraph`), balanced `k`-way graph partitioning, cut weight, cluster contraction (`contractSimpleGraph`, `contractWeightedGraph`), canonical graph isomorphism to `SimpleGraph.quotientGraph` (`PaperLib.Combinatorics.GraphMinor.Contraction`), exact node/edge weight preservation, edge-count decomposition into intra-cluster, coarse, and merged parallel edges, and preservation of balance and exact cut weight under partition projection.
2. **Node-Count Reduction via Label Propagation & 2-Hop Clustering (`TwoHopClustering.lean`)**: **Theorem 1** (Section 4.1, `main.tex:343-350`), intermediate average multi-node cluster size bound (`main.tex:370`), generalized `0 < U` version, Section 4.3 KaMinPar node-reduction corollary (`U = c(V) / (160 k)`), constructive existence of label-propagation + 2-hop clusterings on every finite graph without isolated nodes, plus concrete non-vacuity (Figure 1) and hypothesis-sharpness witnesses (isolated nodes, star graph `K_{1,4}` without 2-hop clustering, and `U = 0`).
3. **Edge Sparsification, Erdős–Rényi Density Growth & Linear-Time Work (`SparsificationAndRuntime.lean`)**: Geometric series `O(n + m)` work bounds, logarithmic depth and `O(n + m log n)` unsparsified bound (`main.tex:315-316`), Algorithm 1 single-step and hierarchy expected work bounds (`main.tex:388-406, 483-484`), exact `PMF (Finset α)` formalizations and expected edge-count theorems (`𝔼[|S|] = m̂`) for uniform sampling (`main.tex:444-447`) and weighted threshold sampling (`main.tex:449-456`), exact Erdős–Rényi coarsening recurrence and asymptotic convergence `𝔼[m_{i+1}] / 𝔼[m_i] → 1` across `Θ(log n₀)` levels (`main.tex:416-428`), and a 5-vertex density-increase contraction witness (Figure 2, `main.tex:408-415`).
4. **Modularity & Worst-Case Edge Reduction (`Modularity.lean`)**: Direct bridge to `PaperLib.Combinatorics.Graph.Modularity` (`Graph.modularityScore`, `Graph.modularity`, `Graph.IsVertexPartition`), general multigraph modularity bounds including the universal `-1 / 2` lower bound (`main.tex:515`), **Lemma 1** (Section 5, `main.tex:519-526`), inter-cluster and coarse-graph edge fraction lower bounds accounting for merged parallel edges (`main.tex:534-542`), and concrete `C_4` and `K_2` witnesses.

The empirical benchmark study in Section 6 (runtime/cut plots on 39 graphs), the heuristic Weighted Forest Fire pseudocode in Appendix A, and the informal discussion of deep multilevel partitioning in Appendix B contain no formal theorems to prove.

## Module & Theorem Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2504_17615.*`) | Module |
| :--- | :--- | :--- |
| Section 2 (`main.tex:239-254`) | `WeightedGraph`, `IsKWayPartition`, `IsBalanced`, `cutWeight`, `contractWeightedGraph`, `contractSimpleGraphIsoQuotient`, `projectPartition_isBalanced`, `cutWeight_projectPartition` | `Defs.lean` |
| Section 4.1 (`main.tex:324-334`) | `NoIsolatedNodes`, `ClustersAdj`, `IsLabelPropagationClustering`, `IsTwoHopClustering` | `Defs.lean` |
| **Theorem 1** (Section 4.1, `main.tex:343-350`) | `twohop_analysis`, `twohop_analysis_of_pos`, `twohop_avg_cluster_size_bound`, `card_lightSingletons_le_heavy`, `card_heavy_add_lightSingletons_le` | `TwoHopClustering.lean` |
| Section 4.3 (`main.tex:481-482`) | `twohop_analysis_kaminpar_shrink`, `twohop_analysis_kaminpar_lt` | `TwoHopClustering.lean` |
| Section 4.1 Existence & Sharpness (`main.tex:327, 336-341, 377`) | `exists_labelPropagation_twoHop_clustering`, `twohop_analysis_nonvacuity`, `twohop_sharpness_isolated_nodes`, `twohop_sharpness_without_twohop`, `twohop_sharpness_zero_bound` | `TwoHopClustering.lean` |
| Section 4 (`main.tex:311-317, 483-484`) | `multilevel_linear_work_bound`, `multilevel_log_depth_bound`, `multilevel_n_add_m_log_n_bound`, `complete_algorithm_linear_work` | `SparsificationAndRuntime.lean` |
| Algorithm 1 (Section 4.2, `main.tex:388-406`) | `sparsificationTarget`, `algorithm1_expected_edge_bound`, `algorithm1_expected_linear_work` | `SparsificationAndRuntime.lean` |
| Section 4.2 Uniform & Weighted Threshold Sampling (`main.tex:444-456`) | `uniformSamplePMF`, `uniformSample_expected_card`, `exists_weight_threshold`, `weightedThresholdSamplePMF`, `weightedThresholdSample_expected_card`, `weightedThresholdSample_support_subset` | `SparsificationAndRuntime.lean` |
| Section 4.2 Erdős–Rényi Density Analysis (`main.tex:416-428`) | `erNodes`, `erProb`, `erExpectedEdges`, `er_expectedEdges_ratio_eq`, `erProb_tendsto_zero`, `erNodes_tendsto_atTop`, `er_expectedEdges_ratio_tendsto_one` | `SparsificationAndRuntime.lean` |
| Figure 2 (`main.tex:408-415`) | `contraction_density_increase_witness` | `SparsificationAndRuntime.lean` |
| Section 5 Modularity (`main.tex:513-516`) | `clusterEdgeFrac`, `clusterEndpointFrac`, `clusteringModularity`, `graphModularity`, `clusteringModularity_eq_graph_modularityScore`, `neg_half_le_clusteringModularity`, `clusteringModularity_lt_one`, `graphModularity_nonneg`, `graphModularity_lt_one` | `Modularity.lean` |
| **Lemma 1** (Section 5, `main.tex:519-526`) | `modularity_intra_edge_bounds`, `graph_modularityScore_intra_bounds` | `Modularity.lean` |
| Section 5 Edge Lower Bounds (`main.tex:534-542`) | `interCluster_edge_fraction_bounds`, `coarse_edge_fraction_bounds`, `coarse_edge_fraction_ge_one_sub_graphModularity`, `coarse_edge_count_ge_unnormalized` | `Modularity.lean` |
| Section 5 Witnesses | `modularity_lemma_nonvacuity`, `modularity_lower_bound_sharpness` | `Modularity.lean` |

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.map`, `Graph.ofSimpleGraph`, `Finpartition`, `PMF`, `Real.log`, `Real.logb`, `Real.rpow`, `Filter.Tendsto`, `geom_sum_eq`.
- **TauCeti**: `TauCeti.Combinatorics.Graph.Simple`.
- **PaperLib**: `PaperLib.Combinatorics.Graph.Modularity` (`Graph.modularityScore`, `Graph.modularity`, `Graph.innerEdges`, `Graph.volume`, `Graph.graphVolume`, `Graph.edgeCount`, `Graph.modularity_nonneg`, `Graph.modularity_lt_one`, `Graph.modularityScore_lt_one`, `Graph.modularityScore_le_modularity`), `PaperLib.Combinatorics.Graph.TreePacking` (`Graph.IsVertexPartition`, `Graph.isVertexPartition_coe_finset`), `PaperLib.Combinatorics.Graph.Degree` (`Graph.degree_ofSimpleGraph`), and `PaperLib.Combinatorics.GraphMinor.Contraction` (`SimpleGraph.quotientGraph`).

## Conventions & Modeling Notes

- **Newman–Girvan half-edge convention (`main.tex:513-515`)**: `clusterEdgeFrac G A B` counts ordered adjacent pairs `(u, v) ∈ A × B` divided by `2 |E(G)|`. For disjoint clusters `A ≠ B`, this equals `|E(A, B)| / (2 |E(G)|)` (counted once in direction `A → B`), while on the diagonal `A = B` each undirected internal edge contributes both orientations so `e_{C, C} = |E(G[C])| / |E(G)|`, matching `sum_clusterEndpointFrac_eq_one` (`∑_i a_i = 1`), `Q_𝒞 ∈ [-1/2, 1)`, and `Graph.modularityScore` in `PaperLib.Combinatorics.Graph.Modularity`.
- **Parallel-edge fraction normalization (`main.tex:536`)**: Both the normalized fraction inequality `1 - Q_𝒞 - α_𝒞 - (parallelEdgeCount G 𝒞 / |E(G)|) ≤ |E(G')| / |E(G)|` (`coarse_edge_fraction_bounds`) and the literal unnormalized inequality `1 - Q_𝒞 - α_𝒞 - parallelEdgeCount G 𝒞 ≤ |E(G')|` (`coarse_edge_count_ge_unnormalized`) are proved.
- **Theorem 1 positivity (`main.tex:345`)**: In `twohop_analysis`, the exact hypothesis `U ≥ 2 c(V) / |V|` on a nonempty graph with positive node weights `c : V → ℕ_{>0}` guarantees `U > 0` and enables the paper's average-cluster-size `r`-bound; `twohop_analysis_of_pos` establishes the same cluster bound for arbitrary `U > 0` and nonnegative `c : V → ℕ`.
