# Efficient Construction of Large Search Spaces for Auto-Tuning (`arXiv:2509.26253`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, CSP reduction, Algorithm 1 all-solutions
backtracking solver, constraint-optimization soundness and pruning properties, search-space
representation operations, and analytical brute-force evaluation-cost analysis from
Floris-Jan Willemsen, Rob V. van Nieuwpoort, and Ben van Werkhoven, *Efficient Construction of
Large Search Spaces for Auto-Tuning* (`arXiv:2509.26253`, ICPP '25).

## Source & Attribution

- **Title**: *Efficient Construction of Large Search Spaces for Auto-Tuning*
- **Author(s)**: Floris-Jan Willemsen, Rob V. van Nieuwpoort, Ben van Werkhoven
- **Copyright**: Copyright © 2025 Floris-Jan Willemsen, Rob V. van Nieuwpoort, Ben van Werkhoven (`\copyrightyear{2025}`, rights retained)
- **Source**: https://arxiv.org/abs/2509.26253 (`arXiv:2509.26253v1`); DOI: https://doi.org/10.1145/3754598.3754601
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algorithmic specifications, optimization
soundness/speedup properties, search-space representation operations, and the analytical
brute-force constraint evaluation formula in `main.tex` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
Empirical wall-clock benchmarks, hardware measurements, Cython compilation, and experimental
plots in Sections 5.1–5.4 (other than the analytical formula at `main.tex:819` and Table 2
parameter values) are empirical experiments outside deductive formalization.

### Upstream Reuse

- **`CslibFrontier.Logics.Propositional.CSP`**: `AutoTuningCSP` builds directly on
  `Cslib.Logic.PL.Constraint` and `Cslib.Logic.PL.CSP` (`Constraint.eval`, `CSP.eval`,
  `CSP.Satisfiable`, `CSP.modelCountOn`, `CSP.modelCount`), with an exact domain-encoding
  reduction `toUniformCSP` preserving solution cardinality and satisfiability.
- **`Mathlib`**: `Fintype.piFinset` (unconstrained Cartesian search space),
  `Mathlib.InformationTheory.Hamming.hammingDist` (valid Hamming-distance neighborhoods),
  `Finset.exists_max_image` (auto-tuning `argmax` objective), `List.mergeSort`
  (constraint-degree variable sorting), and `Equiv.Perm` (uniform constraint-ordering
  expectation).

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2509_26253` and are re-exported from
`Papers/arxiv_2509_26253.lean`.

| Source reference (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| §3 (`464–465`), §4.1 (`514–521`) CSP `P = (X, D, C)`, Cartesian & valid search spaces | `Defs.lean` | `AutoTuningCSP`, `AutoTuningCSP.cartesianSpace`, `AutoTuningCSP.validSpace`, `AutoTuningCSP.card_cartesianSpace`, `AutoTuningCSP.validSpace_of_nil_constraints` |
| §4.1 (`514–538`) Reduction to `Cslib.Logic.PL.CSP` | `Defs.lean` | `AutoTuningCSP.toUniformCSP`, `AutoTuningCSP.eval_toUniformCSP_eq_true_iff`, `AutoTuningCSP.validSpace_card_eq_modelCountOn`, `AutoTuningCSP.validSpace_card_eq_modelCount_toUniformCSP`, `AutoTuningCSP.validSpace_nonempty_iff_satisfiable_toUniformCSP` |
| §4.1 (`523–529`) Auto-tuning objective `v⋆ = arg max_{v ∈ V} f(v)` | `Defs.lean` | `AutoTuningCSP.exists_optimal_config` |
| §4.2 (`565`), §4.3.1 (`584`, `594`) Partial checkers & `SortVariables(X)` | `Defs.lean` | `evalPartialConstraint`, `checkCompleteScopes`, `IsSoundPartialChecker`, `checkCompleteScopes_isSound`, `constraintCount`, `sortVariables`, `sortVariables_perm`, `sortVariables_pairwise` |
| §4.3.1 Algorithm 1 (`\label{alg:solver}`, `587–617`) Stack-based iterative backtracking | `Backtracking.lean` | `backtrackLoop`, `backtrackSolve`, `backtrackSolveTotal`, `backtrackSolveSorted`, `backtrackSteps`, `backtrackSolve_sound`, `backtrackSolve_complete`, `backtrackSolveTotal_toFinset_eq_validSpace`, `backtrackSolveTotal_nodup`, `backtrackSolveTotal_length_eq_card_validSpace`, `backtrackSolveSorted_toFinset_eq_validSpace`, `backtrackSolveTotal_order_invariant` |
| §4.3.1–§4.3.2 Iteration bounds & pruning speedup | `Backtracking.lean` | `subtreeBound`, `backtrackSteps_le_subtreeBound`, `backtrackSteps_unconstrained_eq_subtreeBound`, `backtrackSteps_mono_check`, `backtrackSteps_lt_of_pruned` |
| §4.2 (`562–570`) Scope-refining constraint decomposition | `Optimizations.lean` | `IsConstraintDecomposition`, `eval_flatMap_decomposition`, `validSpace_flatMap_decomposition`, `checkCompleteScopes_flatMap_decomposition_imp`, `backtrackSteps_decomposition_le` |
| §4.3.2 (`628`) Product-positivity pruning `(p ≤ 0) ⊻ (q ≤ 0)` | `Optimizations.lean` | `not_mul_pos_of_xor_le_zero`, `mul_pos_iff_same_sign`, `not_xor_le_zero_and_not_mul_pos_zero` |
| §4.3.2 (`501–502`, `629–630`) `MinSum`/`MaxSum`/`MinProd`/`MaxProd` pruning & preprocessing | `Optimizations.lean` | `preprocessDomains`, `validSpace_preprocessDomains`, `checkMaxSum_sound`, `checkMinSum_sound`, `checkMaxProd_sound`, `checkMinProd_sound`, `validSpace_preprocess_maxSum`, `validSpace_preprocess_minSum`, `validSpace_preprocess_maxProd`, `validSpace_preprocess_minProd` |
| §4.4 (`647–666`) `SearchSpace` true bounds & valid Hamming neighbors | `Optimizations.lean` | `trueDomain`, `trueMin`, `trueMax`, `trueMin_le_and_le_trueMax`, `exists_eq_trueMin_and_trueMax`, `validSpace_withDomains_trueDomain`, `validNeighbors`, `exactValidNeighbors`, `self_mem_validNeighbors`, `validNeighbors_symm`, `validNeighbors_mono`, `validNeighbors_zero`, `validNeighbors_card_vars` |
| §5.3 (`819`, Table 2 `789–811`) Brute-force constraint evaluation count analysis | `EvaluationCost.lean` | `evalsUnderOrder`, `sum_evalsUnderOrder_mul_eq`, `avg_evalsUnderOrder_eq_of_nonempty`, `bestCase_le_totalBruteForceEvals`, `totalBruteForceEvals_le_worstCase`, `avg_totalBruteForceEvals_eq`, `midpoint_best_worst_eq_corrected`, `avg_totalBruteForceEvals_eq_corrected_of_single_failure`, `avg_totalBruteForceEvals_le_corrected` |
| §2 (`387`, `411–414`), Listing 3 (`498–503`), §4.2 (`563`), §4.3.1–§4.3.2 Concrete instances | `Examples.lean` | `hotspotCSP`, `hotspot_joint_nonvacuity_and_pruning_speedup`, `parserCompoundCSP`, `parser_pipeline_decomposition_speedup`, `sortVariables_strict_speedup_witness`, `maxSum_preprocessing_witness` |

## Formalization Notes

1. **Brute-force average constraint evaluation formula (`main.tex:819` & Table 2, `arXiv:2509.26253`)**:
   In Section 5.3 (`main.tex:819`), the paper states that for a search space with invalid set $S_i$,
   valid set $S_v$, and constraint set $S_c$, the average number of constraint evaluations required
   by brute-force search is $(|S_i| + |S_i| \cdot |S_c|)/2 + |S_v|$.
   Because each valid combination in $S_v$ must pass every constraint in $S_c$ before being
   accepted, valid combinations contribute $|S_v| \cdot |S_c|$ evaluations rather than $|S_v|$
   (`Papers.arxiv_2509_26253.totalBruteForceEvals_eq_invalid_add_valid`).
   - The true best-case minimum is $|S_i| + |S_v| \cdot |S_c|$
     (`Papers.arxiv_2509_26253.bestCase_le_totalBruteForceEvals`), the worst-case maximum is
     $(|S_i| + |S_v|) \cdot |S_c|$ (`Papers.arxiv_2509_26253.totalBruteForceEvals_le_worstCase`),
     and their midpoint is $(|S_i| + |S_i| \cdot |S_c|)/2 + |S_v| \cdot |S_c|$
     (`Papers.arxiv_2509_26253.midpoint_best_worst_eq_corrected`), exceeding the stated formula
     by $|S_v| \cdot (|S_c| - 1)$ (`Papers.arxiv_2509_26253.corrected_sub_paperAvgEvalFormula`).
   - Counterexamples under standard Lean axioms: on Table 2's Dedispersion row
     (`main.tex:800`, $|S_i| = 11142$, $|S_v| = 11130$, $|S_c| = 3$), the stated formula yields
     `33414`, strictly below even the best-case lower bound `44532` (corrected midpoint: `55674`;
     `Papers.arxiv_2509_26253.dedispersion_paperFormula_lt_bestCase`). Likewise,
     `Papers.arxiv_2509_26253.paperAvgEvalFormula_lt_every_ordering_witness` exhibits a concrete
     2-variable, 3-constraint `AutoTuningCSP` where the stated formula yields `5` while every
     constraint ordering executes at least `10` evaluations.
   - Under a uniformly random constraint ordering $\pi \in S_{|S_c|}$, the exact expected count is
     $\sum_{\sigma \in S_i} (|S_c| + 1) / (k(\sigma) + 1) + |S_v| \cdot |S_c|$
     (`Papers.arxiv_2509_26253.avg_totalBruteForceEvals_eq`), where $k(\sigma) \ge 1$ is the
     number of constraints violated by $\sigma$. This matches the corrected midpoint formula when
     every invalid configuration violates exactly one constraint
     (`Papers.arxiv_2509_26253.avg_totalBruteForceEvals_eq_corrected_of_single_failure`), and
     is strictly smaller when invalid configurations violate multiple constraints
     (`Papers.arxiv_2509_26253.multi_failure_expected_lt_midpoint_witness`).

2. **Empty parameter set with a false nullary constraint in Algorithm 1 (`main.tex:595–602`, `arXiv:2509.26253`)**:
   Algorithm 1 initializes the backtrack stack with `B ← ⟨(π, ∅)⟩` and adds any popped assignment
   covering all variables in `π` directly to `S` before checking constraints on extensions. When
   the parameter set `V` is empty and `C` contains a false nullary constraint, the literal
   initialization emits `emptyAssign` even though `validSpace = ∅`
   (`Papers.arxiv_2509_26253.backtrackSolve_empty_vars_false_nullary_counterexample`).
   Accordingly, our soundness and equivalence theorems include the sharp condition
   `Nonempty V ∨ check emptyAssign = true`, which holds automatically for every auto-tuning
   problem with at least one parameter.

3. **Product-positivity pruning condition (`main.tex:628`, `arXiv:2509.26253`)**:
   Ignoring pairs with $(p \le 0) \xor (q \le 0)$ when enforcing $p \cdot q > 0$ is proved sound
   in any strictly ordered ring (`Papers.arxiv_2509_26253.not_mul_pos_of_xor_le_zero`). As
   witnessed by $(0, 0)$ (`Papers.arxiv_2509_26253.not_xor_le_zero_and_not_mul_pos_zero`), this
   rule is a sound necessary filter rather than a biconditional characterization.
