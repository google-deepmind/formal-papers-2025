# Forbidden Subgraph Problems with Predictions (`arXiv:2501.14537`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Forbidden Subgraph Problems with Predictions*
- **Author(s)**: Hans-Joachim Böckenhauer, Melvin Jahn, Dennis Komm, Moritz Stocker
- **Copyright**: Copyright © 2025 Hans-Joachim Böckenhauer, Melvin Jahn, Dennis Komm, Moritz Stocker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14537 (`arXiv:2501.14537v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes **all** definitions, lemmas, theorems, remarks, and main prose claims of *Forbidden Subgraph Problems with Predictions* (`arXiv:2501.14537`) in Lean 4, unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

All declarations live in `namespace Papers.arxiv_2501_14537` and are exported through the umbrella module `Papers.arxiv_2501_14537` (`Papers/arxiv_2501_14537.lean`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2501_14537/Defs.lean` | Online Delayed Connected $H$-Node-Deletion model, hitting sets, offline optimum `optCost`, predictions `adviceSet` / `IsCorrectAdvice`, `OnlineAlg`, `OnlinePredictionAlg`, `IsCompetitive`, `competitiveRatio`, `IsConsistent`, `IsRobust`, `IsRWCompetitive`, `consistency`, `robustness`, `Dominates`, `IsParetoOptimal` (Section 2). |
| `Papers/arxiv_2501_14537/Algorithm.lean` | Naive $|H|$-competitive algorithm (`naiveAlg`), parameterized algorithm family `Alg_p` (Definition 1), Lemmas 1–2, Theorem 1, and `Alg_1` (1-consistent with unbounded robustness) (Section 3). |
| `Papers/arxiv_2501_14537/Gadgets.lean` | Twin-free blow-up gadgets (`TwinFreeFor`, `IsGadgetBlowup`), combination modes (`CombineMode`), chain geometry (`ChainGeom`, `HasNoCrossGadgetCopy`), and single-vertex online extensions (`extendGraph`, `extendAdvice`). |
| `Papers/arxiv_2501_14537/GadgetChain.lean` | Unified adaptive gadget-chain adversary (`exists_completed_chain_of_isRobust`) and Remark 1 (`exists_gadget_remark_properties`). |
| `Papers/arxiv_2501_14537/CrossGadget.lean` | Cross-gadget induced-copy exclusion for disjoint gadgets, $P_2$ and $2$-vertex-connected graphs in `shareNoEdges` mode, and paths $P_k$ ($k \ge 5$) in `shareComplete` mode; Lemma 5 (`exists_expansion_unique_correct_advice`, `alg_cost_ge_of_expansion`). |
| `Papers/arxiv_2501_14537/LowerBounds.lean` | Lemmas 3, 4, and 6, Remark 1, Theorems 2 and 3, graph-family corollaries ($K_k, C_k, P_k, S_k$, triangle-free graphs, Figure 1 5-vertex `windmillGraph`), $P_2$ tight lower bound, exact ratios and Pareto optimality of $\{\mathrm{Alg}_p \mid p \in [0, 1)\} \cup \{\mathrm{Alg}_1\}$, and concrete non-vacuity witnesses (Sections 4–5). |
| `Papers/arxiv_2501_14537.lean` | Top-level umbrella publicly re-exporting all submodules. |

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `namespace Papers.arxiv_2501_14537` |
| :--- | :--- |
| Section 2 (`\label{chap:prelim}`, lines 124–275): Online model, competitiveness, consistency, robustness, Pareto optimality | `IsInducedFree`, `IsHittingSet`, `optCost`, `IsOptimalSolution`, `IsCorrectAdvice`, `OnlineAlg`, `OnlinePredictionAlg`, `IsCompetitive`, `competitiveRatio`, `IsConsistent`, `IsRobust`, `IsRWCompetitive`, `consistency`, `robustness`, `Dominates`, `IsParetoOptimal` |
| Section 3 prose (lines 294–297): Naive $k$-competitive algorithm | `naiveAlg`, `naiveAlg_isCompetitive` |
| Definition 1 (`\label{alg:Ap}`, lines 306–329): Algorithm family $\textsc{Alg}_p$ | `AlgPState`, `algPState`, `algP` |
| Lemma 1 (`\label{lem:mathT}`, lines 369–395): Ratio bound on advice-1 vertices | `algP_e_div_add_le` |
| Lemma 2 (`\label{lem:mathU}`, lines 397–424): Ratio bound on advice-0 vertices | `algP_d_div_add_le` |
| Theorem 1 (`\label{thm:compAlg}`, lines 427–486): $(k - p(k - 1), k + p/(1 - p))$-competitiveness of $\textsc{Alg}_p$ | `algP_isRWCompetitive`, `algP_cost_le_of_isCorrectAdvice`, `algP_cost_le_robust`, `algP_consistency_le`, `algP_robustness_le` |
| Section 3 prose (lines 490–500): $\textsc{Alg}_1$ is $1$-consistent with unbounded robustness | `algOne`, `algOne_isConsistent_one`, `algOne_consistency_eq_one`, `algOne_not_isRobust` |
| Lemma 3 (`\label{lem:unadv_cl}`, lines 513–626): Advice-free lower bound $k$ without false twins | `no_competitive_lt_card_of_no_false_twins`, `card_le_competitiveRatio_of_no_false_twins`, `not_isCompetitive_lt_card_of_no_false_twins` |
| Lemma 4 (`\label{lem:unadv_tr}`, lines 628–674): Advice-free lower bound $k$ without true twins | `no_competitive_lt_card_of_no_true_twins`, `card_le_competitiveRatio_of_no_true_twins`, `not_isCompetitive_lt_card_of_no_true_twins` |
| Remark 1 (`\label{rem:properties}`, lines 681–695): Structural properties of blow-up gadgets | `remark_gadget_properties`, `exists_gadget_remark_properties` |
| Section 4 prose (lines 699–766): Cliques, cycles, paths, stars, triangle-free graphs, and Figure 1 | `not_isTrueTwin_of_connected_cliqueFree_three`, `isVertexConnected_two_top`, `isVertexConnected_two_cycleGraph`, `not_isTrueTwin_cycleGraph`, `not_isFalseTwin_cycleGraph_three`, `not_isTrueTwin_pathGraph`, `not_isFalseTwin_pathGraph_two`, `not_isTrueTwin_starGraph`, `windmillGraph`, `windmillGraph_connected`, `windmillGraph_isTrueTwin`, `windmillGraph_isFalseTwin`, `windmillGraph_reinsert_breaks_single_opt` |
| Lemma 5 (`\label{lem:tr-untr}`, lines 779–839): Untrusted-to-trusted advice expansion | `exists_expansion_unique_correct_advice`, `alg_cost_ge_of_expansion` |
| Theorem 2 (`\label{thm:boundLower}`, lines 841–931): General lower bound with predictions | `lower_bound_predictions` |
| Theorem 3 (`\label{thm:boundLowerTight}`, lines 942–1056): Tight lower bound for $2$-vertex-connected twin-free $H$ | `lower_bound_predictions_two_connected` |
| Section 5 prose (lines 1076–1080): Tight lower bound for $H = P_2$ | `lower_bound_predictions_path_two` |
| Lemma 6 (`\label{lemma:paths}`, lines 1110–1171): Tight lower bound for $H = P_k$ ($k \ge 5$) | `lower_bound_predictions_paths` |
| Abstract, Sections 1, 3, and 5: Exact ratios and Pareto optimality of $\textsc{Alg}_p$ | `algP_consistency_eq_two_connected`, `algP_robustness_eq_two_connected`, `algP_dominates_finite_robustness_two_connected`, `algP_isParetoOptimal_two_connected`, `algP_isParetoOptimal_path_two`, `algP_isParetoOptimal_paths` |
| Non-vacuity witnesses | `witness_cycleGraph_five_hypotheses`, `witness_algP_cycleGraph_five`, `witness_pathGraph_five_pareto` |

## Upstream Dependencies Reused

- **`Mathlib`**: `SimpleGraph`, induced embeddings (`↪g`), connectivity (`SimpleGraph.Connected`, `Walk`), cliques (`SimpleGraph.CliqueFree`, `is3Clique_triple_iff`), and standard graph families (`SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `⊤`), plus `ENNReal` (`ℝ≥0∞`) for competitive ratios, consistency, and robustness.
- **`TauCeti`**: `SimpleGraph.IsVertexConnected`, `SimpleGraph.IsVertexReachable`, `isVertexConnected_two_iff`, `isVertexReachable_iff_exists_walk`, `Iso.isVertexConnected_iff`, and `Walk.IsCycle.isVertexConnected_two_toSubgraph` from `TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`.
- **`PaperLib`**: `SimpleGraph.IsFalseTwin`, `SimpleGraph.IsTrueTwin`, `isFalseTwin_iff`, `isTrueTwin_iff`, `Iso.isFalseTwin_iff`, `Iso.isTrueTwin_iff`, `not_isFalseTwin_top`, and `not_hasTwinPair_cycleGraph_five` from `PaperLib.Combinatorics.StructuralDecomposition.Twin`.

## Modeling Notes

- Competitive ratio (`competitiveRatio`), consistency (`consistency`), and robustness (`robustness`) are defined as infima over `c ≥ 1` in `ENNReal` (`ℝ≥0∞`), so non-competitive or non-robust algorithms (such as `Alg_1`) take the value `⊤` rather than the `ℝ` `sInf ∅ = 0` default.
- In Theorems 2–3, `P_2`, and Lemma 6, the lower-bound proofs require only `p < 1` (covering `p ∈ [0, 1)` as a special case and holding vacuously for `p < 0` since robustness is always at least `|H|`).
- For Pareto optimality over all deterministic prediction algorithms (including algorithms with unbounded robustness `⊤`), the family `{Alg_p | p ∈ [0, 1)} ∪ {Alg_1}` is Pareto-optimal (`algP_isParetoOptimal_*`); restricting to algorithms of finite robustness, `{Alg_p | p ∈ [0, 1)}` alone dominates every algorithm (`algP_dominates_finite_robustness_two_connected`).
