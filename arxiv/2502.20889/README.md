# A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs (`arXiv:2502.20889`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shawxing Kwok, *A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs* (`arXiv:2502.20889`).

## Source & Attribution

- **Title**: *A Faster Algorithm for Maximum Weight Matching on Unrestricted Bipartite Graphs*
- **Author(s)**: Shawxing Kwok
- **Copyright**: Copyright © 2025 Shawxing Kwok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.20889 (`arXiv:2502.20889v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes 100% of the mathematical definitions, lemmas, theorems, corollaries, algorithms, and worst-case / bounded-precision complexity analyses in `main.tex` (`arXiv:2502.20889`), generalized over any linearly ordered additive commutative group `α` (including `ℝ`, `ℚ`, and `ℤ`), unconditionally under standard Lean axioms with zero `sorry` and zero custom axioms. Sections 5.2–5.3 of the paper report empirical C++ benchmark runtimes and heuristic expectation plots rather than mathematical theorems; all formal mathematical claims in Section 5.1 (the bounded-precision stage and runtime bound over `ℝ`) are proved directly on the executable algorithm `kwokCore`.

## Upstream Reuse

Core bipartite matching, alternating-path augmentation, matching cost, and duality primitives are reused directly from `Cslib.Algorithms.Lean.MaxFlow` via `CslibFrontier.Algorithms.Lean.MaxFlow.{BipartiteMatching, AugmentingPath, WeightedMatching}`:

- `Cslib.Algorithms.Lean.MaxFlow.IsMatching`
- `Cslib.Algorithms.Lean.MaxFlow.IsPerfectMatching`
- `Cslib.Algorithms.Lean.MaxFlow.matchingCost`
- `Cslib.Algorithms.Lean.MaxFlow.IsFeasiblePotential`
- `Cslib.Algorithms.Lean.MaxFlow.IsMinCostPerfectMatching`
- `Cslib.Algorithms.Lean.MaxFlow.IsAugmentingPath`
- `Cslib.Algorithms.Lean.MaxFlow.augment`
- `Cslib.Algorithms.Lean.MaxFlow.matchedLeft` / `matchedRight` / `card_matchedLeft` / `card_matchedRight`

## Module Layout

- `Papers/arxiv_2502_20889.lean`: root export module re-exporting all submodules.
- `Papers/arxiv_2502_20889/Defs.lean`: weighted bipartite graphs, `IsMaxWeightMatching`, `IsMaxWeightPerfectMatching`, `IsLeftPerfectMatching`, `IsFeasibleLabeling`, `equalityGraph`, `posEdges`, `paddedWeight`, **Theorem 2.3.1**, weak duality, zero-padding reductions, and dual-update invariants.
- `Papers/arxiv_2502_20889/PruningAndDominance.lean`: top-`|L|` edge pruning (`IsTopKPruned`, `topKAdjList`, `pruneTopK`), **Theorem 4.2.1**, **Corollary 4.2.2**, active-right vertex bound `card_activeRight_pruned_le`, **Lemma 4.3.1**, virtual-edge dominance (`virtual_edge_slack_dominance`), Section 4.7 descending-list dominance (`descending_adj_tail_dominance`), and `linear_R_exceeds_min_bound`.
- `Papers/arxiv_2502_20889/MateArrays.lean`: `MatchingPair`, `pairToMatching`, `TreePath`, `augmentChain`, and single-augmentation monotonicity (`lemma_3_1_1_augment`).
- `Papers/arxiv_2502_20889/HungarianBfs.lean`: Section 3.2 non-line-covering Hungarian BFS state, executable `Advance` and queue draining (`bfsAdvance`, `bfsScanRow`, `bfsDrainQueue`, `initLabelL`), exact operation counters (`HungarianCost`), and queue-drain invariants.
- `Papers/arxiv_2502_20889/HungarianPhase.lean`: Section 3.2 dual adjustment (`bfsDualAdjust`, `bfsLoop`, `runBfsPhase`) and full BFS-phase specifications (`runBfsPhase_spec`, `runBfsPhase_zeroRow_cost`).
- `Papers/arxiv_2502_20889/Hungarian.lean`: Section 3.1–3.4 `Hungarian` algorithm (`hungarian`, `hungarianNoGreedy`, `hungarianMWM`), **Lemma 3.1.1**, **Theorem 3.1.2**, **Corollaries 3.1.3–3.1.5**, **Theorem 3.3.1**, and Section 3.4 `O(|L|²|R|)` / `O(|R|³)` complexity bounds.
- `Papers/arxiv_2502_20889/KwokBfs.lean`: Section 4.4–4.5 sparse `Kwok` BFS state, deferred suffix sums (`suffixSum`, `suffixSumsList`, `effHL`, `effHR`, `applyDeferredH`), Footnote 1 identities, core executable `Advance` / row-scan / queue-drain routines (`kwokAdvance`, `kwokScanAdj`, `kwokStepRPrime`, `kwokDrainQueue`), exact operation counters (`KwokCost`), and `kwokAdvance_spec_tree` / `kwokAdvance_spec_general`.
- `Papers/arxiv_2502_20889/KwokDrain.lean`: sparse row scan and queue-drain proofs (`kwokProcessRow_spec`, `kwokDrainQueue_spec`) implementing **Theorem 4.3.2** and the Supplementary Footnote (`main.tex:908–913`).
- `Papers/arxiv_2502_20889/KwokTrack.lean`: syntactic tracking of `deltas`, left-potential monotonicity (`KwokHLTrack`), and precision-grid invariance (`OnPrecisionGrid`, `GridTrack`) across queue draining.
- `Papers/arxiv_2502_20889/KwokPhase.lean`: executable `heapMin` / `Introduce` / `runKwokBfsPhase` and full BFS-phase specifications (`kwokIntroduce_spec`, `runKwokBfsPhase_spec`, `runKwokBfsPhase_onPrecisionGrid`) proving **Theorem 4.3.2**, **Theorem 4.4.1**, `res.deltas.sum ≤ hL root`, precision-grid preservation, and exact per-BFS operation counts.
- `Papers/arxiv_2502_20889/Kwok.lean`: executable Section 4.5 `Kwok` algorithm (`kwokCore`, `kwok`, `kwokUnrestricted`), `theorem_4_3_2`, `theorem_4_4_1`, `kwok_correct`, `kwok_unrestricted_correct`, **Section 4.6** amortized time bound (`section_4_6_time_complexity`), and **Section 5.1** bounded-precision bounds (`section_5_1_precision_bound_group`, `section_5_1_precision_bound_real`, `section_5_1_kwokCore_precision_bound`).
- `Papers/arxiv_2502_20889/Witnesses.lean`: non-degenerate concrete witnesses on `3 × 3`, `3 × 4`, and `4 × 3` bipartite graphs over `ℤ` and `ℝ`.

## Paper-to-Lean Coverage

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2.2–2.3 Definitions, feasible labeling, equality subgraph (`main.tex:183–270`) | `completeBipartite`, `matchingWeight`, `IsMaxWeightMatching`, `IsMaxWeightPerfectMatching`, `IsFeasibleLabeling`, `equalityGraph` | `Defs.lean` |
| **Theorem 2.3.1** (`main.tex:271`) | `theorem_2_3_1` | `Defs.lean` |
| §3.1 Primal-dual adjustment invariants (`main.tex:319–337`) | `dualUpdate_feasible`, `dualUpdate_tight_matched`, `dualUpdate_tight_tree`, `dualUpdate_r_unmatched`, `dualUpdate_r_nonneg` | `Defs.lean` |
| **Lemma 3.1.1** (`main.tex:347`) | `lemma_3_1_1_augment`, `lemma_3_1_1_phase`, `lemma_3_1_1_hungarian` | `MateArrays.lean`, `Hungarian.lean` |
| **Theorem 3.1.2** (`main.tex:357`) | `theorem_3_1_2` | `Hungarian.lean` |
| **Corollary 3.1.3** (`main.tex:361`) | `corollary_3_1_3_mwpm`, `corollary_3_1_3_leftPerfect` | `Hungarian.lean` |
| **Corollary 3.1.4** (`main.tex:365`) | `corollary_3_1_4` | `Hungarian.lean` |
| **Corollary 3.1.5** (`main.tex:370`) | `corollary_3_1_5` | `Hungarian.lean` |
| §3.2 Executable non-line-covering Hungarian algorithm (`main.tex:382–563`) | `bfsAdvance`, `runBfsPhase`, `hungarian`, `hungarianNoGreedy`, `hungarianMWM` | `HungarianBfs.lean`, `HungarianPhase.lean`, `Hungarian.lean` |
| **Theorem 3.3.1** (`main.tex:567`) | `theorem_3_3_1_leftPerfect`, `theorem_3_3_1_mwm` | `Hungarian.lean` |
| §3.4 Complexity variance (`O(\|L\|^2\|R\|)` vs. `O(\|R\|^3)`, `main.tex:595–612`) | `section_3_4_complexity_no_virtual`, `section_3_4_complexity_with_virtual` | `Hungarian.lean` |
| **Theorem 4.2.1** (`main.tex:625`) | `theorem_4_2_1`, `isMaxWeightMatching_of_pruned`, `isTopKPruned_pruneTopK` | `PruningAndDominance.lean` |
| **Corollary 4.2.2** (`main.tex:637`) | `corollary_4_2_2`, `card_activeRight_pruned_le` | `PruningAndDominance.lean` |
| **Lemma 4.3.1** (`main.tex:643`) | `lemma_4_3_1_min_eq`, `lemma_4_3_1_cases`, `lemma_4_3_1_preserves_feasibility` | `PruningAndDominance.lean` |
| **Theorem 4.3.2** (`main.tex:672`) | `virtual_edge_slack_dominance`, `theorem_4_3_2` | `PruningAndDominance.lean`, `Kwok.lean` |
| **Theorem 4.4.1** & Footnote 1 (`main.tex:687, 807`) | `applyDeferredH_eq_eff`, `effHL_of_stage_eq_length`, `effHR_of_stage_none`, `theorem_4_4_1` | `KwokBfs.lean`, `Kwok.lean` |
| §4.5 Executable Kwok algorithm & Supplementary Footnote (`main.tex:724–1031`) | `kwokStepRPrime`, `kwokScanAdj`, `kwokIntroduce`, `runKwokBfsPhase`, `kwokCore`, `kwok`, `kwokUnrestricted`, `kwok_correct`, `kwok_unrestricted_correct` | `KwokBfs.lean`, `KwokDrain.lean`, `KwokPhase.lean`, `Kwok.lean` |
| §4.6 Worst-case amortized time complexity `O(min(X^3 + E, X E + X^2 log X))` (`main.tex:1032–1045`) | `kwokAmortizedTime`, `section_4_6_time_complexity` | `Kwok.lean` |
| §4.7 Further optional optimization (`main.tex:1046–1066`) | `descending_adj_tail_dominance` | `PruningAndDominance.lean` |
| §5.1 Bounded-precision stage and runtime bound (`main.tex:1071`) | `OnPrecisionGrid`, `runKwokBfsPhase_onPrecisionGrid`, `section_5_1_precision_bound_group`, `section_5_1_precision_bound_real`, `section_5_1_kwokCore_precision_bound` | `KwokTrack.lean`, `KwokPhase.lean`, `Kwok.lean` |
| Non-degenerate concrete witnesses | `witness_3x3_hungarian`, `witness_3x4_kwok_and_pruning`, `witness_4x3_kwok_unrestricted`, `witness_real_precision` | `Witnesses.lean` |

## Formalization Notes

1. **Typographical index in `BFS` pseudocode (`main.tex:859`, `arXiv:2502.20889`)**: Inside the adjacency-list loop `\ForEach{$r \in G.Adj[u]$}`, line 859 writes `\If{$r'.i \neq \text{nil}$}`, where `r'` is the designated unmatched right vertex (which always remains unvisited until augmentation, so `r'.i = nil`). The intended check is `r.i ≠ nil` (skipping already-visited neighbors `r ∈ T.R`), which `kwokScanAdj` implements as `(s0.stageR v).isSome`.

2. **Per-BFS iteration over `R` and the worst-case bound (`main.tex:786, 1020, 1037, 1040` vs. `main.tex:1044`, `arXiv:2502.20889`)**: In `arXiv:2502.20889`, the pseudocode resets vertex labels across all `r ∈ R` (`main.tex:786`) and applies deferred `h` updates over all `r ∈ R` (`main.tex:1020`), and Section 4.6 notes `O(|R|)` per BFS (`main.tex:1037, 1040`) while concluding a total worst-case bound of `O(min(|L|³ + |E|, |L||E| + |L|² log |L|))` (`main.tex:1044`). When `|R|` is asymptotically larger than `|L|²`, scanning all `r ∈ R` in each of the `|L|` BFS phases costs `Θ(|L||R|)`, which exceeds any constant multiple of `min(|L|³ + |E|, |L||E| + |L|² log(|L| + 2))`—formally witnessed under standard Lean axioms by `Papers.arxiv_2502_20889.linear_R_exceeds_min_bound` (for `|L| = k` and `|R| = |E| = k³`, `|L||R| = k⁴` dominates `C · min(k³ + k³, k⁴ + k² log₂(k + 2)) = 2 C k³` for all `k > 2 C`). Restricting deferred `h` updates to `T.L`/`T.R` (`≤ 2|L|` vertices) and resetting only touched vertices (or equivalently dropping right vertices that become isolated after Corollary 4.2.2 pruning, which leaves at most `min(|E|, |L|²)` active right vertices by `Papers.arxiv_2502_20889.card_activeRight_pruned_le`) achieves the stated worst-case bound `O(min(|L|³ + |E|, |L||E| + |L|² log |L|))` unconditionally, as proved in `Papers.arxiv_2502_20889.section_4_6_time_complexity`.
