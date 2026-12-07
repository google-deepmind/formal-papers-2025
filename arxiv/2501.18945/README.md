# Solving Inverse Problem for Multi-armed Bandits via Convex Optimization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hao Zhu and Joschka Boedecker, *"Solving Inverse Problem for Multi-armed Bandits via Convex Optimization"* (`arXiv:2501.18945v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source inspected: Hao Zhu, Joschka Boedecker, *"Solving Inverse Problem for Multi-armed Bandits via Convex Optimization"*, `arXiv:2501.18945v3` (`main.tex`).

None.

## Source & Attribution

- **Title**: *Solving Inverse Problem for Multi-armed Bandits via Convex Optimization*
- **Author(s)**: Hao Zhu, Joschka Boedecker
- **Copyright**: Copyright © 2025 Hao Zhu, Joschka Boedecker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18945 (`arXiv:2501.18945v3`); arXiv cs.CE, cs.LG, math.OC, q-bio.NC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2501_18945` and are re-exported by `Papers/arxiv_2501_18945.lean`:

- **`Papers/arxiv_2501_18945/Model.lean`** (Sections 1 & 2.1):
  - One-hot action indicators `oneHotAction`, `IsOneHotAction`, softmax selection probabilities `actionProb`, single-step log-likelihood `stepLogLik`, and negative log-likelihood objective `imabObjective` with log-sum-exp identity `imabObjective_eq_sum_logSumExp_sub` and non-negativity `imabObjective_nonneg`.
  - General diagonal IMAB dynamics `generalTrajectory`, forgetting Q-learning state dynamics `valueRec` / `valueTrajectory` over `IsParamFeasible`, unrolled exponential-decay kernel matrix `kernelMatrix`, zero-padded reversed reward matrices `paddedRewardMatrix`, closed-form unrolling `valueTrajectory_apply`, recursion elimination `valueTrajectory_eq_matrixTrajectory`, and the multi-subreward extension `multiSubrewardTrajectory` / `multiSubrewardTrajectory_eq_matrix`.
- **`Papers/arxiv_2501_18945/ConvexityAndRelaxation.lean`** (Sections 2.1 & 2.2):
  - Convexity of the single-step negative log-likelihood (`convexOn_logSumExp_sub_dotProduct`), trajectory objective (`convexOn_imabObjective`), and matrix-parameterized objective (`convexOn_matrixObjective`, `convexOn_matrixObjective_on`).
  - Non-affinity of `(α, β) ↦ F` on `IsParamFeasible` (`kernelMatrix_not_affineOn_feasible`) and an explicit two-arm, two-step bandit counterexample proving non-convexity of the original IMAB objective (`imabObjective_not_convexOn_feasible`).
  - Exponential-decay feasible set `ExpDecaySet` (`C`) and convex monotone-decay relaxation `MonotoneDecaySet` (`D`), convexity of `D` (`convex_monotoneDecaySet`), inclusion `C ⊆ D` (`expDecaySet_subset_monotoneDecaySet`), strict inclusion for `n ≥ 3` (`exists_monotoneDecaySet_not_mem_expDecaySet`), interior characterization and boundary non-surjectivity of `Image(kernelMatrix)` in `C` together with equality of infima (`sInf_matrixObjective_image_kernelMatrix_eq_expDecaySet`), relaxation lower bound (`relaxation_le_imabObjective`), and multi-subreward relaxation lower bound (`multiSubreward_relaxation_le_objective`).
- **`Papers/arxiv_2501_18945/HeuristicAndExactness.lean`** (Sections 3, 4.2 & Appendix A):
  - Step II nonlinear least-squares objective `stepTwoObj` (`L = ∑ᵢ ‖f̃(αᵢ, βᵢ) - gᵢ⋆‖₂²`), lower bound `L^{lb} = 0` (`stepTwoObj_nonneg`), zero-loss characterization (`stepTwoObj_eq_zero_iff`), and multi-start best-of-`N` selection with early-exit certificate (`bestRunObj`, `bestRunObj_le_of_exists_le`).
  - Universal suboptimality sandwich `J^{lb} ≤ J^* ≤ J^{ub}` (`suboptimality_sandwich`), exact-solution neighboring-column relation (`exact_solution_neighboring_columns`), global optimality certificate when `L = 0` (`exact_solution_global_optimality`), and entrywise residual bound `|F_{i,j} - G⋆_{i,j}| ≤ √ε` (`stepTwoObj_le_entry_abs_le`).
  - Truncated polynomial approximation `truncKernelMatrix` / `truncTrajectory`, closed-form `p`-step window formula (`truncTrajectory_apply`), boundary cases `p = n` (`truncTrajectory_eq_valueTrajectory`) and `p = 1` (`truncTrajectory_one`), and an explicit `m = 2, n = 2, p = 1` counterexample showing strict relaxation gap when `p < n` (`exists_truncRelax_gt_imab`).
  - Appendix A convex log-space reformulation of Step II (`stepTwoLogRowObj_eq_sq_norm`, `logParamVec_bijOn`, `convexOn_stepTwoLogCvxObj`, `convex_stepTwoLogCvxDomain`), two-subreward testbed specialization (`twoSubrewardTrajectory_eq_add`), and concrete two-armed joint non-vacuity witnesses.

## Scope

Every mathematical definition, optimization formulation, algebraic identity, convexity/non-convexity result, relaxation bound, exactness certificate, truncation property, and log-space reformulation in Sections 1–3, Section 4.2, and Appendix A of `arXiv:2501.18945v3` is formalized and proved under standard Lean axioms. Empirical solver runtimes and simulation plots in Section 4 (Sections 4.1–4.2) report numerical experiments rather than mathematical theorems and are not formalized.
