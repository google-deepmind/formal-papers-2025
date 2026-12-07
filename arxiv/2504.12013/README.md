# Deterministic Parallel High-Quality Hypergraph Partitioning (`arXiv:2504.12013v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical foundations, deterministic algorithmic
invariants, complexity bounds, and bugfix analyses in Robert Krause, Lars Gottesbüren, and
Nikolai Maas, *Deterministic Parallel High-Quality Hypergraph Partitioning* (`arXiv:2504.12013v2`, April 2025).

## Source & Attribution

- **Title**: *Deterministic Parallel High-Quality Hypergraph Partitioning*
- **Author(s)**: Robert Krause, Lars Gottesbüren, Nikolai Maas
- **Copyright**: Copyright © 2025 Robert Krause, Lars Gottesbüren, Nikolai Maas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.12013v2 (`arXiv:2504.12013v2`, submitted April 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all mathematical definitions, algorithmic correctness and determinism
properties, work/round bounds, and bugfix analyses across Sections 2–5 of
[arXiv:2504.12013v2](https://arxiv.org/abs/2504.12013v2) (Algorithms 1–4). All theorems are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s. Section 6 and Appendices A–C of the paper consist of empirical runtime and solution
quality benchmarks on hypergraph datasets and are outside the scope of formal proof.

## Modules

| Module | Paper Section(s) | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2504_12013.Defs` | Section 2 (`main.tex:261-286`) | `WeightedHypergraph` on `MultiHypergraph`, `k`-way partitions, `ε`-balance, pin counts, connectivity metric `(λ - 1)(π)`, pin-restricted subhypergraphs `H[U]`, and exact single-vertex move-gain formulas |
| `Papers.arxiv_2504_12013.JetAfterburner` | Sections 3.1–3.2, Algorithms 1–2 (`main.tex:337-475`) | Vertex affinity & temperature filter, exact equivalence of `Hypergraph-Afterburner` to sequential FM-order simulation, empty-intersection skipping, atomic fetch-add permutation invariance, telescoping total gain, and `O(∑ |e| log |e|)` work bound |
| `Papers.arxiv_2504_12013.Rebalancing` | Section 3.3 (`main.tex:479-503`) | Weight-aware rebalancing priority, `3/2`-excess weight-filter anti-overshoot theorem, executable binary search on prefix sums, minimal balance restoration, deadzone landing guarantee, and permutation-invariant sorting |
| `Papers.arxiv_2504_12013.FlowRefinement` | Section 4.1, Algorithm 3 (`main.tex:515-633`) | Picard–Queyranne min-cut lattice, unique extremal min-cuts, invariance of residual cuts `S_r`/`T_r` across arbitrary maximum flows and preflows, Lawler hypergraph flow reduction, boundary sorting determinism, piercing excess jump, concrete witness of buggy post-piercing termination non-determinism, cut monotonicity, and determinism of Algorithm 3 |
| `Papers.arxiv_2504_12013.MatchingAndCoarsening` | Section 4.2 & Section 5, Algorithm 4 (`main.tex:634-728`) | Quotient graph `Q(H, π)` & `SimpleGraph.Subgraph.IsMatching` bridge, conflict-free and order-independent parallel matching refinement, exact additivity of `(λ - 1)` improvement, balance preservation, heavy-edge rating bugfix analysis, Algorithm 4 greedy cardinality optimality, swap prevention, and `201 + ⌈log₂(n + 1)⌉` prefix-doubling round bound |
| `Papers.arxiv_2504_12013.Witnesses` | Sections 2–5 | Unconditional concrete non-degenerate intended-domain witnesses and sharpness examples across all main theorems |
| `Papers.arxiv_2504_12013` | Umbrella | Re-exports all six submodules |

## Paper-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2504_12013`.

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| §2 Weighted hypergraph, balance, connectivity metric (`261-286`) | `WeightedHypergraph`, `WeightedHypergraph.avgBlockWeight_eq_natCeil`, `WeightedHypergraph.connectivityMetric_two_eq_hypergraphCut`, `WeightedHypergraph.moveGain_eq_sum_incEdges`, `WeightedHypergraph.moveGain_eq_sum_edgePinMoveGain` |
| §3.1 Algorithm 1 temperature filter & affinity bound (`337-395`) | `WeightedHypergraph.vertexAffinity`, `WeightedHypergraph.passesTemperature`, `WeightedHypergraph.moveCandidates`, `WeightedHypergraph.neg_vertexAffinity_le_moveGain`, `WeightedHypergraph.moveCandidates_mono`, `WeightedHypergraph.mem_moveCandidates_zero_iff`, `WeightedHypergraph.moveCandidates_one_eq_verts` |
| §3.2 Algorithm 2 `Hypergraph-Afterburner` exactness (`417-462`) | `WeightedHypergraph.hypergraphAfterburnerGain_eq_seqRecomputedGain`, `WeightedHypergraph.hypergraphAfterburner_eq_seqAfterburner`, `WeightedHypergraph.hypergraphAfterburnerGain_eq_sum_nonempty_inter`, `WeightedHypergraph.hypergraphAfterburnerGain_foldl_perm`, `WeightedHypergraph.sum_hypergraphAfterburnerGain_eq_totalImprovement` |
| §3.2 Algorithm 2 sorting determinism & `O(∑ |e| log |e|)` work (`433, 463-475`) | `pinOrderSort`, `pinOrderSort_time_le`, `pinOrderSort_eq_filter_global`, `afterburnerTotalWork_le`, `afterburnerTotalWork_lt_naive` |
| §3.3 Rebalancing priority, `3/2` weight filter, binary search & deadzone (`479-503`) | `rebalPriority_lt_of_neg_of_nonneg`, `rebalPriority_mono_gain`, `rebalPriority_neg_mono_weight`, `rebalPriority_pos_mono_weight`, `WeightedHypergraph.weightFilter_anti_overshoot`, `binarySearchLowerBound_spec`, `selectMinimalPrefix_spec`, `WeightedHypergraph.selectMinimalPrefix_restores_balance`, `WeightedHypergraph.selectMinimalPrefix_minimal`, `WeightedHypergraph.selectMinimalPrefix_lands_in_deadzone`, `rebalSort_perm_invariant` |
| §4.1 Min-cut lattice & flow/preflow residual cut determinism (`585-591`) | `isSubmodular_cutCapacity`, `isMinCut_inter`, `isMinCut_union`, `isMinCut_minimalMinCut`, `isMinCut_maximalMinCut`, `flow_reachableCut_eq_minimalMinCut`, `flow_compl_revReachableCut_eq_maximalMinCut`, `flow_cuts_deterministic`, `preflowSourceReachableCut_eq_minimalMinCut`, `preflow_compl_revReachableCut_eq_maximalMinCut`, `preflow_cuts_deterministic` |
| §4.1 Lawler hypergraph reduction & cut monotonicity (`536, 573-591, 616-620`) | `LawlerNode`, `lawlerNetwork`, `lawler_cutCapacity_liftCut`, `lawler_hypergraphCut_proj_le`, `lawler_proj_minimalMinCut_is_minimal`, `lawler_proj_maximalMinCut_is_maximal`, `hypergraph_minCut_mono_terminals` |
| §4.1 Algorithm 3 boundary sorting, piercing bug & determinism (`592-633`) | `boundarySort_perm_invariant`, `piercing_sink_flow_jump`, `postPiercing_termination_nondeterministic`, `flowCutterLoop`, `flowCutterLoop_deterministic` |
| §4.2 Quotient-graph matching scheduling & additive `(λ - 1)` gain (`634-644`) | `WeightedHypergraph.quotientGraph`, `isMatching_matchingSubgraph`, `matching_blocks_pairwise_disjoint`, `applyMatchingSeq_eq_applyMatchingPar`, `applyMatchingSeq_perm_invariant`, `WeightedHypergraph.connectivityMetric_applyTwoWayPair`, `WeightedHypergraph.connectivityMetric_applyMatchingSeq`, `WeightedHypergraph.isBalanced_applyMatchingSeq` |
| §5 Heavy-edge rating bugfix (`662, 669-670`) | `WeightedHypergraph.heavyEdgeRating_le_buggy`, `WeightedHypergraph.heavyEdgeRating_eq_buggy_of_card_le_one`, `WeightedHypergraph.heavyEdgeRating_lt_buggy_of_multi_pin`, `witness_heavyEdgeRating_argmax_inversion` |
| §5 Algorithm 4 approval step, swap prevention & prefix doubling (`683-726`) | `coarsenSort_perm_invariant`, `approveMaxPrefix_weight_le`, `approveMaxPrefix_card_optimal`, `resolveSwaps_swapFree`, `resolveSwaps_merges_swap`, `resolveSwaps_idempotent`, `prefixDoubling_covers_log_rounds` |
| §§2–5 Intended-domain non-vacuity & sharpness witnesses | `witness_jet_afterburner_nontrivial`, `witness_rebalancing_deadzone_and_sharpness`, `witness_lawler_distinct_extremal_minCuts`, `witness_kway_matching_improvement`, `witness_heavyEdgeRating_argmax_inversion`, `witness_swap_resolution` |

## Upstream Declarations Reused

- **`PaperLib`**: `PaperLib.Combinatorics.Hypergraph.MultiHypergraph` (canonical finite
  edge-indexed multi-hypergraph carrier underlying `WeightedHypergraph`).
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM.mergeSort`, `mergeSort_perm`, `mergeSort_sorted`, and
  `mergeSort_time_le` (verified `O(n log n)` comparison merge sort used in `pinOrderSort`,
  `rebalSort`, `boundarySort`, `coarsenSort`, and the `O(∑ |e| log |e|)` work bound).
- **`CslibFrontier`**: `Cslib.Algorithms.Lean.MaxFlow.{Network,Flow,Preflow}` (`IsCut`, `IsMinCut`,
  `IsMaxFlow`, `cutCapacity`, `resCap`, `ResReachable`, `excess`, `ValidLabeling`,
  `no_augmenting_path_of_validLabeling`), `Cslib.WeightedCut.isSubmodular_cutWeight`, and
  `Cslib.Algorithms.Lean.GomoryHu.IsMinCutBetween.{inter,union}` (used directly for submodularity,
  Picard–Queyranne lattice closure, flow/preflow cut determinism, and Lawler network cuts).
- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Subgraph`, `SimpleGraph.Subgraph.IsMatching`,
  `Finset`, `Nat.clog`, `Nat.ceil`, and lexicographic orders (`Prod.Lex`).

## Formalization Choices

1. **Pin-restricted subhypergraphs for `(λ - 1)` refinement (`main.tex:536, 641`)**: To preserve
   exact additivity of the global `(λ - 1)` connectivity metric under two-way refinement of a
   block pair `(V_i, V_j)` when `k ≥ 3`, each hyperedge `e` retains its pin intersection
   `e ∩ (V_i ∪ V_j)` (`WeightedHypergraph.pinRestrict`) rather than discarding hyperedges that also
   have pins in other blocks.
2. **Deterministic tie-breaking in Algorithm 2 (`main.tex:433`)**: Sorting `e ∩ M` by descending
   gain alone leaves equal-gain pins under-specified; `PinOrderKey` breaks ties by ascending vertex
   ID so per-hyperedge sorting matches the global sequential move order identically
   (`pinOrderSort_eq_filter_global`).
3. **Residual reachability for maximum preflows vs. maximum flows (`main.tex:585`)**: For exact
   maximum flows (`flow_cuts_deterministic`), vertices reachable from `s` in the residual network
   recover `minimalMinCut`. For general maximum preflows that may retain positive interior excess
   prior to phase-2 flow conversion (`preflow_cuts_deterministic`), starting reachability from
   `{s} ∪ {u ≠ t | excess u > 0}` recovers `minimalMinCut` identically across all maximum preflows.
4. **Deadzone landing condition (`main.tex:499`)**: Reflecting the paper's statement that minimal
   prefix removal places an overloaded block *"usually within the deadzone"*,
   `selectMinimalPrefix_lands_in_deadzone` proves landing inside the deadzone whenever the final
   moved vertex has weight at most `deadzoneSize`, and
   `witness_rebalancing_deadzone_and_sharpness` demonstrates both deadzone landing and overshoot
   when the final moved vertex exceeds `deadzoneSize`.
