# Exact Learning of Weighted Graphs Using Composite Queries (`arXiv:2511.14882`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael T. Goodrich, Songyu Liu, and Ioannis Panageas,
*"Exact Learning of Weighted Graphs Using Composite Queries"* (`arXiv:2511.14882`,
DOI `10.1007/978-3-031-98740-3_8`).

All definitions, algorithms, correctness proofs, expected query-complexity bounds, subcritical
percolation arguments, and Pareto random-weight theorems from the compiled source (`main.tex`) are
proved unconditionally in `namespace Papers.arxiv_2511_14882` under standard Lean axioms.

## Source & Attribution

- **Title**: *Exact Learning of Weighted Graphs Using Composite Queries*
- **Author(s)**: Michael T. Goodrich, Songyu Liu, Ioannis Panageas
- **Copyright**: Copyright © 2025 Michael T. Goodrich, Songyu Liu, Ioannis Panageas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.14882 (`arXiv:2511.14882v1`); DOI: https://doi.org/10.1007/978-3-031-98740-3_8
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2511_14882.Defs` | Weighted simple graphs, threshold layers `G[w ≥ W_thr]`, shortest weighted path distances, transitive edges (Definition 1), Voronoi clusters/cells, and adaptive randomized oracle monads (`CompositeQuery`, `NoThresholdQuery`, `RandFreeM`, `retryDist`) |
| `Papers.arxiv_2511_14882.DetAlgorithms` | Exhaustive querying, Algorithm 2 (`FIND-CONNECTED-COMPONENTS` via `Cslib.Query.lowerBoundBy`), Algorithm 3 (`FIND-NEIGHBORS`), and batch distance-query helpers |
| `Papers.arxiv_2511_14882.RandAlgorithms` | Algorithm 4 (`ESTIMATED-CENTERS`), Algorithms 5–6 (`RECONSTRUCT-SUB`, `RECONSTRUCT`), Algorithm 1 (`LBL-R`), and Appendix A algorithms (`NT-R-SUB`, `NT-R`) |
| `Papers.arxiv_2511_14882.Correctness` | Layer coverage lemma, `RECONSTRUCT` correctness, Theorem `thm:all` (`LBL-R` correctness), Lemma `lem:2.4` (`NT-R-SUB` coverage), and `NT-R` correctness |
| `Papers.arxiv_2511_14882.SampleBounds` | Sampling expectation and Chernoff/Markov concentration bounds for `ESTIMATED-CENTERS` |
| `Papers.arxiv_2511_14882.EstimatedCenters` | Rephrasing of KMZ Lemma 2.3 (`estimatedCenters_kmz_lemma`) and positive-probability small-component fallback |
| `Papers.arxiv_2511_14882.QueryComplexity` | Expected query complexity of `RECONSTRUCT`, power-sum `Fact`, Lemma `lem:inner` (`LBL-R` inner loop & iteration), and Theorem `thm:complexity:without` (`NT-R` correctness and complexity) |
| `Papers.arxiv_2511_14882.Percolation` | Finite-PMF BFS stochastic domination, Lemma `lem:largest` (subcritical edge percolation), and Janson et al. Theorem 5.4 on `SimpleGraph.binomialRandom` |
| `Papers.arxiv_2511_14882.RandomWeights` | Pareto`(1, α)` edge-weight measure, Lemma `lem:wmax`, Pareto-layer Lemma `lem:largest`, Lemma `lem:break`, Theorem `thm:complexity`, and unconditional joint-hypothesis witnesses |

## Correspondence with `main.tex`

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2511_14882` |
| :--- | :--- |
| Definition 1 (`def:transitive`, L295–302) | `WeightedSimpleGraph.IsTransitiveEdge`, `WeightedSimpleGraph.isTransitiveEdge_iff_exists_walk_length_ge_two`, `WeightedSimpleGraph.layerDist_deleteEdge_eq_of_isTransitiveEdge`, `WeightedSimpleGraph.exists_distinct_graphs_same_layerDist` |
| Algorithm 1 (`alg:layers`, `LBL-R`, L512–539) | `isSmallComponent`, `lblrInnerLoop`, `lblrIteration`, `lblrLoop`, `lblr` |
| Algorithm 2 (`alg:components`, L566–584) | `findConnectedComponents`, `findConnectedComponents_correct`, `findConnectedComponents_countQueries_le` |
| Algorithm 3 (`alg:neighbors`, L587–601) | `findNeighbors`, `findNeighbors_eq_twoHopNeighborhood`, `findNeighbors_countQueries_le` |
| Algorithm 4 (`alg:centers`, L603–625) | `estimatedCentersLoop`, `estimatedCenters`, `estimatedCenters_support_spec` |
| Algorithm 5 (`alg:reconstruct-sub`, L628–648) | `reconstructSubCells`, `reconstructSub` |
| Algorithm 6 (`alg:reconstruct`, L650–665) | `reconstructAttempt`, `reconstruct` |
| Lemma (KMZ §2.2.2 extension, L677–679) | `reconstruct_expected_queries` |
| Lemma (Layer coverage of `RECONSTRUCT-SUB`, L688–710) | `reconstructSub_covers_layer`, `reconstructSub_support_correct`, `reconstruct_support_correct` |
| Theorem `thm:all` (Main correctness of `LBL-R`, L720–734) | `lblr_correct` |
| Fact (Superadditivity of `x ↦ x^p`, L743–745) | `sum_rpow_le_rpow_sum` |
| Lemma `lem:inner` (Inner loop query complexity, L746–763) | `lblrInnerLoop_expected_queries`, `lblrIteration_expected_queries` |
| Lemma `lem:wmax` (Maximum Pareto weight, L769–789) | `pareto_maxWeight_prob_ge`, `pareto_maxWeight_aas` |
| Lemma (Janson et al. Thm 5.4 on `G(n, p)`, L795–798) | `toMeasure_edgePercolationPMF_top_eq_binomialRandom`, `binomialRandom_largest_component_O_log_aas` |
| Lemma `lem:largest` (Largest component, L800–822) | `percolation_largest_component_prob_ge`, `largest_component_O_log_aas`, `pareto_layer_largest_component_O_log_aas` |
| Lemma `lem:break` (Early termination of `LBL-R`, L828–855) | `lblr_early_termination_aas` |
| Theorem `thm:complexity` (Query complexity of `LBL-R`, L857–864) | `lblrLoop_expected_queries_of_break`, `lblr_query_complexity` |
| Appendix A algorithms (`NT-R-SUB`, `NT-R`, L964–982) | `ntBallBound`, `ntrsCells`, `ntrs`, `ntrAttempt`, `ntr` |
| Lemma `lem:2.4` (Correctness of `NT-R-SUB` & `NT-R`, L987–990, L1002–1023) | `ntrs_covers_graph`, `ntr_correct` |
| Lemma (Rephrasing of KMZ Lemma 2.3, L1026–1029) | `estimatedCenters_kmz_lemma` |
| Theorem `thm:complexity:without` (`NT-R` complexity, L995–997, L1030–1050) | `ntr_query_complexity` |
| Joint non-vacuity witness | `witnessGraph`, `witness_joint_nonvacuous` |

## Upstream Libraries Reused

- **Mathlib**: `SimpleGraph` connectivity/distances (`Mathlib.Combinatorics.SimpleGraph.*`),
  `SimpleGraph.binomialRandom` (`Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs`),
  `ProbabilityTheory.paretoMeasure` (`Mathlib.Probability.Distributions.Pareto`), `PMF`,
  `Measure.pi`, and real/asymptotic analysis (`isLittleO_log_rpow_atTop`, `integral_Ioi_rpow_of_lt`).
- **Cslib**: `Cslib.FreeM` adaptive query trees and `Cslib.Query.lowerBoundBy` for binary search
  inside `FIND-CONNECTED-COMPONENTS`.
- **CslibFrontier**: `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric` (weighted shortest
  path distances `vertexDist`), `CslibFrontier.Probability.Product` (`Cslib.Probability.PMF.pi`),
  `CslibFrontier.Probability.Chernoff` (multiplicative Chernoff bounds), and
  `CslibFrontier.Probability.PMF.{Event,Expect,ToReal}`.

## Standing Hypotheses and Parameterization Details

- **Standing degree regime (`D ≫ 1`, `main.tex:440, 762`)**: In `ESTIMATED-CENTERS`
  (`alg:centers`), the center set `A` is guaranteed nonempty whenever `5 ≤ s ∨ |c| ≤ s`
  (`estimatedCenters_support_spec`). For `LBL-R` (`s = D √|c|`), this holds for every nonempty
  component `c` as soon as `3 ≤ D` (`reconstruct_s_cond`); for `NT-R` (`s = √(b N)` with
  `b = ∑_{i ≤ ⌊2 W_max⌋} D^i`), it holds whenever `2 ≤ D` and `1 ≤ W_max` (`ntrs_s_cond`).
- **Explicit constants and asymptotic thresholds**: Every asymptotic `Õ(...)` bound is proved with
  an explicit closed-form constant (e.g. `K = 36` in `estimatedCenters_kmz_lemma`, `lblrIterConst`
  in `lblrIteration_expected_queries`, and `12684` in `ntr_query_complexity`) for `16 ≤ |V|`
  (where `2 < log |V|` and `1 < log (log |V|)`).
- **Uniform subcriticality in `lem:break` (`main.tex:844-855`)**: Evaluating `LBL-R` at the
  critical iteration `lblrCriticalIter D α = ⌊log₂ (D ^ (1 / α))⌋₊ + 2` gives `2^j₀ > 2 D^(1/α)`,
  ensuring `D * (2^j₀)^(-α) ≤ 2^(-α) < 1` uniformly over all `D > 1` (both bounded and growing)
  while preserving `j₀ + i ≤ ⌊log₂ W_max⌋₊` a.a.s. for every `i : ℕ`.
