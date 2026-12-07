# Exploring Temporal Graphs with Frequent and Regular Edges (`arXiv:2505.14046`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Duncan Adamson, *"Exploring Temporal Graphs with Frequent and Regular Edges"* (`arXiv:2505.14046`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

All 21 compiled items (2 problems, 2 algorithms, 6 lemmas, 6 corollaries, and 5 theorems) of `arXiv:2505.14046` are addressed: 19 items are formalized and proved faithfully, while 2 items—Theorem 4 (Section 4.2, the `4 |E|` exploration bound for sequential connection graphs) and Lemma 6 (Section 4.3, the `δ + 1` frequency bound for always-connected broadcast networks)—are refuted by explicit counterexamples satisfying all standing and local hypotheses. Theorem 5 (Section 4.3), whose original proof relied on Lemma 6, is proved directly and unconditionally via a monotone activation potential.

## Source & Attribution

- **Title**: *Exploring Temporal Graphs with Frequent and Regular Edges*
- **Author(s)**: Duncan Adamson
- **Copyright**: Copyright © 2025 Duncan Adamson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14046 (`arXiv:2505.14046v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Sequential connection graphs (Theorem 4, Section 4.2, `arXiv:2505.14046`)**: Each incoming arc `(u, v)` in a sequential connection graph indeed has frequency at most `Δ(v)` (`sequential_connection_arcFrequency_le`). However, along a spanning tree `T`, the lifted-walk bound sums `f_{(u, v)} ≤ Δ(v)` over the darts of `T`, yielding `∑_{v ∈ V} deg_T(v) · Δ(v)` (`sequential_connection_exploration_spanning_tree`) rather than `2 · ∑_{v ∈ V} Δ(v) = 4 |E|`. Theorem 4 is disproved by `Papers.arxiv_2505_14046.sequential_connection_four_edges_refuted` (and `Papers.arxiv_2505_14046.spiderSeqGraph27_exploration_gt_four_edges`): on the 406-vertex, 405-edge 27-arm sequential-connection spider tree `spiderSeqGraph27` (`SequentialSpider.lean`, `SequentialRefutation.lean`) of lifetime `4050` (which is symmetric, loopless, connected, has nonempty snapshots, and is explorable from every starting vertex in at most `2268 ≤ 4050` timesteps), the high-degree center forces every exploring directed temporal walk from every starting vertex to have length strictly greater than `4 * |E| = 1620`. Downstream results not formalized (depend on Theorem 4): None. Alongside the refutation, `RestrictedClasses.lean` records the valid positive bounds: `∑_v deg_T(v) · Δ(v)` for any spanning tree `T`, `4 |E|` whenever `U(G)` admits a Hamiltonian path (`sequential_connection_exploration_of_hamiltonian_path`), and `Δ_max · (2 * n - 3)` (`sequential_connection_exploration_max_degree`).
2. **Always-connected broadcast networks (Lemma 6 & Theorem 5, Section 4.3, `arXiv:2505.14046`)**: In an always-connected broadcast network, each vertex `v` is active at least once every `Δ(v) + 1` timesteps (`always_connected_broadcast_arcFrequency_le_degree_add_one`), matching the first paragraph of the proof of Lemma 6. However, the synchronization condition constrains cumulative activation counts by `|Φ(v, t) - Φ(u, t)| ≤ 1` for adjacent vertices rather than implying `f_v ≤ f_u`. Lemma 6 is disproved by `Papers.arxiv_2505_14046.degree_and_frequency_broadcast_refuted`: a phase shift of `1` on a 4-vertex always-connected paw broadcast network of lifetime `11` (connected, nonempty snapshots, minimum degree `δ = 1`, lifetime `11 ≥ 10 = (δ + 1) * (2 * n - 3)`) leaves arc `(3, 1)` inactive at 0-based timesteps `8` and `9` strictly between consecutive activations at `7` and `10`, giving an interior gap of length `2` and frequency `f_{(3, 1)} ≥ 3 > 2 = δ + 1`. Downstream results not formalized (depend on Lemma 6): None. Although the original proof invoked Lemma 6 to deduce Theorem 5, Theorem 5 itself holds and is proved directly and unconditionally in `Papers.arxiv_2505_14046.always_connected_broadcast_exploration` (yielding the exact `(δ + 1) * (2 * n - 3)` exploration bound via the monotone potential `Φ(v, t)` and a bridge-or-spanning-tree dichotomy `exists_spanningTree_dist_ge_two_or_bridge`).
3. **Global vs. three-point regularity (Section 1 vs. Section 2, `arXiv:2505.14046`)**: Section 1 defines `r`-regularity globally across all pairs at distance `r` (`IsEdgeRegular`), whereas Section 2 writes a three-point condition restricted to `t ∈ [r + 1, T - r]` (`IsLocalThreePointRegular`). The two definitions coincide whenever `3 * r ≤ T` (`isLocalThreePointRegular_iff_isEdgeRegular`, `regular_exploration_of_localThreePointRegular`), whereas for `T < 3 * r` the three-point condition is strictly weaker and does not imply `f_e ≤ r` or `r * (2 * n - 3)` explorability (`localThreePointRegular_frequency_counterexample`).
4. **Lower-bound parameter range (Theorem 2 & Corollary 5, Section 3, `arXiv:2505.14046`)**: In the `r * (2 * n - 5) + 1` lower bound for regular and frequent graphs, the star construction uses center `0`, starting leaf `1`, and `n - 2 ≥ 1` remaining leaves with `r ≥ 1`, so `regular_lower_bound` and `frequent_lower_bound` state the natural range `3 ≤ n` and `1 ≤ r` (alongside a tightness witness `starRegularGraph_has_exploration`).

## Modules

- [`Papers/arxiv_2505_14046.lean`](Papers/arxiv_2505_14046/): Thin root umbrella re-exporting all submodules.
- [`Papers/arxiv_2505_14046/Defs.lean`](Papers/arxiv_2505_14046/Defs.lean): Undirected and directed temporal graphs, frequency and regularity schedules, frequency MSTs, strict-time temporal walks, and Problems 1–2.
- [`Papers/arxiv_2505_14046/TreeWalk.lean`](Papers/arxiv_2505_14046/TreeWalk.lean): Folklore tree exploration (Lemma 3), dart-nodup weight bounds, leaf-target distance invariant, and bridge-or-spanning-tree dichotomy.
- [`Papers/arxiv_2505_14046/Algorithms.lean`](Papers/arxiv_2505_14046/Algorithms.lean): Algorithm 1 (`TimeM` complexity), Kruskal MST & Word-RAM Kruskal (`CslibFrontier`), `O(n)` constructive tree DFS, and Algorithm 2 greedy walk lifting.
- [`Papers/arxiv_2505_14046/FrequentRegular.lean`](Papers/arxiv_2505_14046/FrequentRegular.lean): Section 3 exploration theorems, algorithmic witnesses, regularity corollaries, star lower bounds, and Section 3 non-vacuity witness.
- [`Papers/arxiv_2505_14046/RestrictedClasses.lean`](Papers/arxiv_2505_14046/RestrictedClasses.lean): Section 4.1 public transport graphs and Section 4.2 positive sequential-connection theory.
- [`Papers/arxiv_2505_14046/SequentialSpider.lean`](Papers/arxiv_2505_14046/SequentialSpider.lean) & [`Papers/arxiv_2505_14046/SequentialRefutation.lean`](Papers/arxiv_2505_14046/SequentialRefutation.lean): 27-arm sequential-connection spider construction and symbolic refutation of Theorem 4 (Section 4.2).
- [`Papers/arxiv_2505_14046/BroadcastNetworks.lean`](Papers/arxiv_2505_14046/BroadcastNetworks.lean): Section 4.3 broadcast networks, diameter bound, local degree bound, refutation of Lemma 6, direct proof of Theorem 5, and joint non-vacuity witness.

## 1:1 Source-to-Lean Inventory

All declarations reside in `namespace Papers.arxiv_2505_14046`.

| Source Item (`arXiv:2505.14046`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| Problem 1 (Temporal Graph Exploration) | `HasExplorationWithin`, `DirHasExplorationWithin`, `TemporalExplorationDecide` | Formalized |
| Problem 2 (Fastest Temporal Graph Exploration) | `IsFastestExploration`, `DirIsFastestExploration`, `exists_isFastestExploration`, `exists_dirIsFastestExploration` | Formalized |
| Lemma 1 & Algorithm 1 | `computeScheduleFrequencyM`, `computeEdgeFrequencyM`, `computeEdgeFrequencyM_ret`, `computeEdgeFrequencyM_time`, `computeArcFrequencyM`, `computeArcFrequencyM_ret`, `computeArcFrequencyM_time` | Proved (`T` ticks in `TimeM`) |
| Corollary 1 | `computeAllFrequenciesM`, `finding_the_total_frequency` | Proved (`\|E\| * T` ticks in `TimeM`) |
| Lemma 2 | `computing_spanning_tree_isMST`, `computing_spanning_tree_wordram` | Proved via `CslibFrontier` Kruskal & Word-RAM Kruskal |
| Lemma 3 | `exists_tree_exploring_walk`, `treeExploreWalkM_spec` | Proved (existential + `O(n)` DFS) |
| Theorem 1 & Algorithm 2 | `frequent_exploration`, `frequent_exploration_alg`, `liftWalkFromM` | Proved (bound `2 * ∑_{e ∈ T} f_e` + `O(T \|E\|)` algorithm) |
| Lemma 4 | `weakly_f_frequent_exploration`, `weakly_f_frequent_exploration_alg` | Proved (`f * (2 * n - 3)` + `O(\|E\| (log n + T))` algorithm) |
| Corollary 2 | `weakly_f_symmetric_directed_exploration`, `weakly_f_symmetric_directed_exploration_alg` | Proved |
| Corollary 3 | `regular_exploration`, `regular_exploration_of_localThreePointRegular` | Proved |
| Corollary 4 (Directed Regular) | `regular_symmetric_directed_exploration` | Proved |
| Theorem 2 (Regular Lower Bound) | `starRegularGraph_exploration_lower_bound`, `regular_lower_bound` | Proved (`r * (2 * n - 5) + 1`, plus tightness) |
| Corollary 5 (Frequent Lower Bound) | `frequent_lower_bound` | Proved |
| Theorem 3 (Public Transport Graphs) | `publicTransportGraph_edgeFrequency_le`, `public_transport_exploration` | Proved (`(2 * n - 3) * max_i L_i`) |
| Theorem 4 (Sequential Connection Graphs) | `sequential_connection_four_edges_refuted` (plus valid companions `sequential_connection_arcFrequency_le`, `sequential_connection_exploration_spanning_tree`, `sequential_connection_exploration_of_hamiltonian_path`, `sequential_connection_exploration_max_degree`) | Refuted |
| Lemma 5 (Broadcast Frequency) | `broadcast_arcFrequency_le_diam_mul_card` | Proved (`d * n`) |
| Corollary 6 | `broadcast_exploration` | Proved (`d * n * (2 * n - 3)`) |
| Lemma 6 | `degree_and_frequency_broadcast_refuted` (plus valid local bound `always_connected_broadcast_arcFrequency_le_degree_add_one`) | Refuted |
| Theorem 5 | `always_connected_broadcast_exploration` | Proved unconditionally (`(δ + 1) * (2 * n - 3)`) |

## Upstream Reuse

- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (explicit tick-counted time complexity for Algorithms 1–2 and DFS), `Cslib.Computability.Machines.WordRAM` (`WordRAM.ExecutesList`).
- **`CslibFrontier`**: `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree` (`SimpleGraph.IsMST`, `SimpleGraph.IsSpanningTree`, `SimpleGraph.edgeWeightSum`, `SimpleGraph.exists_isMST`), `Cslib.Algorithms.Lean.Kruskal` (`kruskalGraph_isMST`), `Cslib.Algorithms.WordRAM.Kruskal` (`kruskalProgram`, `kruskalProgram_correct`).
- **`Mathlib`**: `SimpleGraph`, `Digraph`, `SimpleGraph.Walk`, `SimpleGraph.IsTree`, `SimpleGraph.diam`, `SimpleGraph.minDegree`, `SimpleGraph.IsBridge`, `SimpleGraph.dist`.
