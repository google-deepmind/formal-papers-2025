# An Exact Solver for Submodular Knapsack Problems (`arXiv:2507.16149v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Exact Solver for Submodular Knapsack Problems* (compiled TeX title: *An Exact Solver for Maximizing a Submodular Function Subject to a Knapsack Constraint*)
- **Author(s)**: Sabine Münch, Stephen Raach
- **Copyright**: Copyright © 2025 Sabine Münch, Stephen Raach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16149 (`arXiv:2507.16149v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, theorems, exactness proofs for all six branch-and-bound solvers, benchmark problem constructions, and the Appendix analysis of Sakaue–Ishihata's `U_dom` heuristic from `main.tex` (`arXiv:2507.16149v1`). Computational timing tables and runtime plots from Section 4 (empirical C++ / Gurobi benchmarks) are outside the scope of proof formalization; all mathematical problem formulations (`COV`, `LOC`, `INF`) and structural/correctness claims in Sections 1–4 and the Appendix are proved unconditionally under standard Lean axioms.

All declarations live inside `namespace Papers.arxiv_2507_16149` and reuse upstream submodular set-function carriers directly from `CslibFrontier.Algorithms.Lean.Submodular.Basic` (`IsSubmodular`, `marginalGain`, `modularSum`, `weightedCoverage`) and `TauCeti.Order.Lattice.Submodular` (`TauCeti.IsSubmodular`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_16149/Defs.lean` | SKM instances `(I, f, w, B)`, optimal value & solutions, marginal gains, basic search trees `T = (V, A)`, iterative and lexicographic tree constructions. |
| `Papers/arxiv_2507_16149/FractionalKnapsack.lean` | Fractional knapsack LP `l(S, J)`, greedy fractional optimality, prefix-threshold invariance, parent-child contraction, `FKV(S, J)`, `KV(S, J)`, and pruning soundness. |
| `Papers/arxiv_2507_16149/Accelerations.lean` | Lazy Evaluations (`u^T_S`, `LV`, average decision rule, `u_S`-greedy orders), Early Pruning (Theorem 1 / `th15`, Early No-Pruning), Candidate Reduction (Theorem 2 / `th13`, inheritance, reduced pruning). |
| `Papers/arxiv_2507_16149/Algorithms.lean` | Unified depth-first branch-and-bound engine (`BnBSpec`, `BnBSpec.IsSound`, `bnbSearchNode`, `bnbMain`) and exactness proofs for Algorithm 1, Algorithm 1⁺, `LE`, `EP`, `CR`, and `LE+CR`. |
| `Papers/arxiv_2507_16149/BenchmarksAndAppendix.lean` | `COV`, `LOC`, `INF` benchmark instances; Appendix `u_mod`, `u_dom`, Algorithm 5 discrepancy witness, Algorithm 6 loop invariant; non-vacuity and sharpness witnesses. |

## Correspondence to Compiled Source (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2507_16149` |
| :--- | :--- |
| Def. 1 (`main.tex:79-82`): submodular, monotone, normalized `f`, positive weights `w` | `SKMInstance`, `SKMInstance.setWeight`, `diminishing_returns_iff`, `isSubmodular_iff_tauCeti` |
| Eq. (1) & Def. 2 (`prob1`, `main.tex:86-95`): instance, optimal value, optimal solution | `SKMInstance.IsFeasible`, `SKMInstance.optValue`, `SKMInstance.IsOptimalSolution`, `SKMInstance.exists_optimalSolution` |
| Def. 3 & construction (`main.tex:144-161`): basic search tree `T = (V, A)`, `C(S)`, `S^P` | `BasicSearchTree`, `BasicSearchTree.candidateSet`, `BasicSearchTree.parent`, `BasicSearchTree.isDescendant_spec`, `buildSearchTree`, `lexSearchTree` |
| Def. 4 & Ineq. (3) (`in3`, `main.tex:176-184`): marginal gain, relative marginal gain, submodular union bound | `SKMInstance.setMarginalGain`, `SKMInstance.elemMarginalGain`, `SKMInstance.relMarginalGain`, `SKMInstance.val_union_le_add_sum_marginalGain` |
| Def. 5 (`def4`, `main.tex:199-207`): linear relaxation `l(S, J)` and greedy LP optimality | `fracKnapsackVal`, `greedyFracSol`, `greedyFracSol_isGreatest`, `fracKnapsackVal_eq_greedy`, `SKMInstance.linRelaxVal` |
| Def. 6 (`main.tex:210-219`): fractional knapsack value `FKV(S, J)` and pruning soundness | `SKMInstance.fkv`, `SKMInstance.val_union_le_fkv`, `SKMInstance.pruning_sound_of_fkv_le` |
| Def. 7 (`main.tex:225-232`): greedy order w.r.t. `S` | `IsGreedyList`, `IsGreedyOrderRel`, `SKMInstance.IsGreedyListAt`, `SKMInstance.IsGreedyOrderAt`, `SKMInstance.greedyListAt` |
| Algorithm 1 (`alg1`, `main.tex:240-262`): basic branch-and-bound solver | `alg1Spec`, `alg1`, `alg1_exact` |
| Def. 8 & Algorithm 1⁺ (Eq. (6) / `prob2`, `main.tex:279-324`): 0-1 knapsack value `KV(S, J)`, `KV ≤ FKV` | `SKMInstance.kv`, `SKMInstance.kv_eq_binary_sSup`, `SKMInstance.val_union_le_kv`, `SKMInstance.kv_le_fkv`, `alg1Plus`, `alg1Plus_exact`, `exists_kv_lt_fkv` |
| Defs. 9–13 & `LE` (`main.tex:352-418`): decision fn, `u^T_S`, `LV`, avg. decision rule, `u_S`-greedy order | `DecisionFn`, `lazyEvalScheme`, `elemMarginalGain_le_lazyEvalScheme`, `SKMInstance.lv`, `fkv_le_lv`, `SKMInstance.averageDecisionRule`, `SKMInstance.lv_le_of_averageDecisionRule_false`, `SKMInstance.IsLazyGreedyList`, `algLE`, `algLE_exact`, `exists_greedyOrder_ne_lazyGreedyOrder` |
| Theorem 1 (`th15`, `main.tex:460-483`): Early Pruning theorem | `fkv_eq_of_earlyPruningThreshold`, `theorem_earlyPruning`, `theorem_earlyPruning_general`, `theorem_earlyPruning_descendant`, `nonvacuity_theorem_earlyPruning` |
| Def. 14 & `EP` (`main.tex:488-516`): Early Pruning / Early No-Pruning conditions & Algorithm EP | `EarlyPruningCond`, `EarlyNoPruningCond`, `earlyNoPruningCond_fkv_eq_and_gt`, `not_earlyPruningCond_of_earlyNoPruningCond`, `relMarginalGain_le_head_drop_of_greedy`, `earlyPruningLoop`, `algEP`, `algEP_exact` |
| Def. 15, Theorem 2 (`th13`), & `CR`/`LE+CR` (`main.tex:527-580`): reduction set, Theorem 2, inheritance | `reductionSet`, `theorem_candidateReduction`, `theorem_candidateReduction_general`, `theorem_candidateReduction_descendant`, `reductionSet_inherited`, `candidateReduction_pruning_sound`, `algCR`, `algCR_exact`, `algLECR`, `algLECR_exact`, `nonvacuity_theorem_candidateReduction` |
| Section 4.1 (`main.tex:592-610`): `COV`, `LOC`, `INF` benchmark instances | `weightedCoverageInstance`, `facilityLocationObj`, `facilityLocationInstance`, `bipartiteInfluenceObj`, `bipartiteInfluenceInstance` |
| Appendix (`main.tex:1207-1280`): `u_mod`, `u_dom`, Algorithm 5 discrepancy, Algorithm 6 invariant | `uMod`, `setMarginalGain_le_uMod`, `alg5Trace`, `alg6Trace`, `sakaueBeta`, `sakaueBetaProd`, `uDom`, `alg5Loop_misses_discarded_element`, `alg6Trace_remaining_eq_sdiff` |

## Formalization Notes

- **Candidate sets and feasibility (`main.tex:144-154`, `254`):** Definition 3 (`main.tex:144-149`) defines `C(S) := {x | (S, S ∪ {x}) ∈ A}` where every arc `(S, S ∪ {x}) ∈ A` connects feasible nodes `S, S ∪ {x} ∈ V` (`w(S ∪ {x}) ≤ B`), matching the feasibility check `w(S ∪ {c_i}) ≤ B` in Algorithm 1 (`main.tex:254`). Accordingly, `BasicSearchTree.candidateSet` and `bnbSearchNode` keep only feasible single-step extensions in `C(S)` (whereas the informal prose description at `main.tex:152-153` writes `C(S ∪ {c_i}) = C(S) \ {c_1, ..., c_i}` without filtering infeasible items). This preserves every feasible descendant (`BasicSearchTree.isDescendant_spec`) and ensures `B - w(S) > 0` whenever `C(S)` is nonempty.
- **Role of `k ≥ 0` and `k ≥ f` in Theorems 1 and 2 (`main.tex:461`, `541`):** `theorem_earlyPruning` and `theorem_candidateReduction` include the paper's stated hypotheses `k : V → ℝ_{≥ 0}` and `k ≥ f` (on all feasible sets `V`) 1:1 with Theorems 1 (`th15`) and 2 (`th13`). We also expose `theorem_earlyPruning_general` and `theorem_candidateReduction_general` without those global assumptions, since `f(S) ≤ FKV(S, U) ≤ k(S)` (Theorem 1) and `f(S) ≤ f(r | S) + FKV(S, C(S) \ {r}) ≤ k(S)` (Theorem 2) already yield the needed local bound `f(S) ≤ k(S)`—as used when instantiating `k(S) = s*` locally at node `S` in `candidateReduction_pruning_sound` and `algCR_exact`.
- **Proof justification in Theorem 1 (`main.tex:471`):** The prose proof of Theorem 1 writes "Since `f` is a monotone increasing function, we have ... `f(c | S^P) / w_c ≥ f(c | S) / w_c`." That diminishing-returns step uses submodularity of `f` (since `S^P ⊆ S` and `c ∉ S`), which holds for every instance `(I, f, w, B) ∈ ℐ`; our proof applies `inst.relMarginalGain_le_of_subset`.
- **Boundary convention for `Facility Location` (`main.tex:602`):** On the empty set `X = ∅`, each customer's benefit `max_{i ∈ ∅} v_{i,j}` is taken to be `0` (`facilityLocationCustomer`), ensuring normalization `f(∅) = 0` as required by Definition 1.
- **Boundary convention and codomain in Definition 12 (`main.tex:387-393`):** Definition 12 (`main.tex:387`) writes the codomain of the average decision rule `π^S` as `ℝ_{≥ 0}` instead of `{0, 1}` (as in Definition 9, `main.tex:353`, and the piecewise formula on `main.tex:389-393`), so `averageDecisionRule` uses `Bool` (corresponding to `{0, 1}`). Its formula divides by `B - w(S)`, which is strictly positive whenever `C(S)` is nonempty because every `c ∈ C(S)` satisfies `0 < w_c ≤ B - w(S)` (`BasicSearchTree.budget_sub_pos_of_candidateSet_nonempty`).
