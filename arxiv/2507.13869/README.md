# Formalization of *Improved girth approximation in weighted undirected graphs* (`arXiv:2507.13869`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Improved girth approximation in weighted undirected graphs*
- **Author(s)**: Avi Kadria, Liam Roditty, Aaron Sidford, Virginia Vassilevska Williams, Uri Zwick
- **Copyright**: Copyright © 2025 Avi Kadria, Liam Roditty, Aaron Sidford, Virginia Vassilevska Williams, Uri Zwick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13869 (`arXiv:2507.13869v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package provides a complete, `sorry`-free Lean 4 formalization of all 15 compiled results (2 theorems, 11 lemmas, and 2 corollaries) in `main.tex`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Upper bound (Sections 2–4, Theorem 1)**: For every finite connected positively weighted undirected graph `W` containing a cycle (`n = |V|`, `m = |E|`) and every integer `k ≥ 1`, Algorithm 4 (`cycleAlgo`) always returns a genuine simple cycle of length at most `(4k / 3) * weightedGirth W` (proved via Lemmas 1–10 and Corollaries 1–2, combining a Thorup–Zwick vertex hierarchy, range-minimum segment trees, and Spira-style lazy shortest-path cluster exploration) in expected `TimeM ℕ` cost `O((m + k n^{1 + 1/k}) log n + k m)` (`O((m + k n^{1 + 1/k}) log n)` when `k ≤ logBound n`).
- **Query lower bound (Section 5, Theorem 2)**: Under the explicit Erdős Girth Conjecture hypothesis `ErdosGirthConjectureFor k` (proved unconditionally for `k = 1` via balanced complete bipartite graphs in `erdosGirthConjectureFor_one`), for every `τ > 0`, any deterministic algorithm in the sequential sorted-adjacency edge oracle model (`SeqEdgeAlg`, built on `Cslib.FreeM`) computing a `(2k + 2 - τ)`-approximate girth cycle requires `Ω(n^{1 + 1/k})` queries on some connected `n`-vertex weighted graphs for all sufficiently large `n` (proved via Lemma 11, *Weighted Short-cycle Planting*).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2507_13869.ErdosGirthConjectureFor` (explicit `Prop` hypothesis in Theorem 2 `query_lower_bound`; proved unconditionally for `k = 1` as `Papers.arxiv_2507_13869.erdosGirthConjectureFor_one`, yielding the unconditional corollary `Papers.arxiv_2507_13869.query_lower_bound_one`).

## Modules

Root umbrella: `Papers/arxiv_2507_13869.lean` (`Papers.arxiv_2507_13869`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_13869/Defs.lean` | Weighted girth, balls, vertex hierarchy, clusters, Lemma 1 (`cycle_subset_ballGraph`), Lemma 2 (`shortestPath_subset_cluster`) |
| `Papers/arxiv_2507_13869/ClusterSize.lean` | Hierarchy sampling PMF and Lemma 3 (`expected_sum_clusterVertices_le`) |
| `Papers/arxiv_2507_13869/RangeTree.lean` | `logBound`, iterative range-minimum segment tree (`MinSegTree`), timed merge sort (`mergeSortTimed`) |
| `Papers/arxiv_2507_13869/Initialize.lean` | Algorithm 1 (`initializeAlgo`), `nextClusterEdge`, and Lemma 4 (`initializeAlgo_time_le`, `initializeAlgo_time_le_of_k_le_log`) |
| `Papers/arxiv_2507_13869/CyclePaths.lean` | Shortest-path cycle reconstruction (`CycleTriplet`) and minimum cluster-cycle radius (`IsMinClusterCycleRadius`) |
| `Papers/arxiv_2507_13869/SpiraSearch.lean` | Algorithm 2 (`clusterOrCycle`), Algorithm 3 (`relaxNext`), and Spira-search loop invariants (`SpiraInv`) |
| `Papers/arxiv_2507_13869/ClusterOrCycle.lean` | Correctness, `O(\|CL_V(u)\| \log n)` time bound, and Lemma 5 (`clusterOrCycle_lemma`) |
| `Papers/arxiv_2507_13869/CycleAlgo.lean` | Algorithm 4 (`cycleAlgo`), Lemmas 6–10, Corollaries 1–2, Theorem 1 (`improved_girth_approximation`, `improved_girth_approximation_of_k_le_log`), and non-vacuity witness (`improved_girth_approximation_nonvacuous`) |
| `Papers/arxiv_2507_13869/ShortCyclePlanting.lean` | Lemma 11 (`weighted_short_cycle_planting`) and connected girth-preserving graph extension (`exists_connected_extension_same_egirth`) |
| `Papers/arxiv_2507_13869/OracleModel.lean` | `ErdosGirthConjectureFor`, `erdosGirthConjectureFor_one`, sequential sorted-adjacency edge oracle model (`SeqEdgeQuery`, `SeqEdgeAlg`, `SortedAdjOracle`, `runSeqAlg`, `IsValidCycle`, `ComputesApproxGirthCycle`) |
| `Papers/arxiv_2507_13869/LowerBound.lean` | Theorem 2 (`query_lower_bound`), unconditional `k = 1` specialization (`query_lower_bound_one`), and non-vacuity witness (`query_lower_bound_nonvacuous`) |

## Formalized Results Coverage

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2507_13869.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`thm:approx`, L215–219) | `improved_girth_approximation`, `improved_girth_approximation_of_k_le_log` | `CycleAlgo` |
| Theorem 2 (`thm:lower_bound`, L239–244, 824–842) | `query_lower_bound`, `query_lower_bound_one` | `LowerBound` |
| Lemma 1 (`lem:main`, L278–292) | `cycle_subset_ballGraph` | `Defs` |
| Lemma 2 (`L-shortest-path-cluster`, L305–311) | `shortestPath_subset_cluster` | `Defs` |
| Lemma 3 (`L-cluster-size`, L315–317) | `expected_sum_clusterVertices_le` | `ClusterSize` |
| Lemma 4 (`L-Init`, L367–373) | `initializeAlgo_time_le`, `initializeAlgo_time_le_of_k_le_log` | `Initialize` |
| Lemma 5 (`L-ClusterOrCycle`, L385–386) | `clusterOrCycle_lemma` | `ClusterOrCycle` |
| Lemma 6 (`L-Cycle-Correct-Small`, L548–570) | `cycleAlgo_correct_small_step` | `CycleAlgo` |
| Lemma 7 (`L-Cycle-Correct-Small-2`, L574–584) | `cycleAlgo_correct_small_ind` | `CycleAlgo` |
| Corollary 1 (`cor:cycle_correct_small`, L588–595) | `cycleAlgo_correct_small` | `CycleAlgo` |
| Lemma 8 (`L-Cycle-Correct-Big`, L601–671) | `cycleAlgo_correct_big_step` | `CycleAlgo` |
| Lemma 9 (`L-Cycle-Correct-Big-2`, L677–693) | `cycleAlgo_correct_big_ind` | `CycleAlgo` |
| Corollary 2 (`cor:cycle_correct_big`, L697–706) | `cycleAlgo_correct_big` | `CycleAlgo` |
| Lemma 10 (`L-Cycle-Running-Time`, L723–732) | `cycleAlgo_expected_time_le` | `CycleAlgo` |
| Lemma 11 (`lem:short_cycle`, L756–820) | `weighted_short_cycle_planting` | `ShortCyclePlanting` |

## Upstream Dependencies

- **`CslibFrontier`**: `SimpleGraph.WeightedGraph`, `walkLength`, `vertexDist`, `IsShortestCycle`, `exists_isShortestCycle` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.{Basic,Cycle}`).
- **`Cslib`**: `TimeM` (`Cslib.Algorithms.Lean.TimeM`) and `FreeM` (`Cslib.Foundations.Control.Monad.Free`).
- **`Mathlib`**: `SimpleGraph.egirth`, `SimpleGraph.girth`, `SimpleGraph.IsTree`, `Walk.IsCycle`, `Walk.IsPath`, `PMF`, `Real.rpow`, `Finset`.
