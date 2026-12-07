# ORACLE: A Rigorous Metric and Method to Explore All Near-Optimal Designs for Energy Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor sign discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2509.26452v2`, submitted 2025-11-19).

---

### Note 1: Missing minus sign on the lower bound in Eq. (14)

- **Source location**: `main.tex` (`arXiv:2509.26452v2`, 2025-11-19), Appendix B.2 (Max-min reformulations, lines 502–509, Eq. (14)).
- **Note**: In the $\ell_\infty$ reformulation of the Step 2 bilevel problem (Eq. (8)), the $\ell_\infty$ norm constraint $\|z_{\mathcal{O}}^* - z_{\mathcal{I}}^*\|_\infty \le t$ is written in Eq. (14) as
  $$t \le z_{\mathcal{O}}^* - z_{\mathcal{I}}^* \le t$$
  rather than $-t \le z_{\mathcal{O}}^* - z_{\mathcal{I}}^* \le t$. When $t > 0$, the literal inequalities $t \le z_{\mathcal{O}, j}^* - z_{\mathcal{I}, j}^* \le t$ force every coordinate difference $z_{\mathcal{O}, j}^* - z_{\mathcal{I}, j}^*$ to equal $+t$, excluding points with $z_{\mathcal{O}, j}^* - z_{\mathcal{I}, j}^* < t$ (including negative differences $z_{\mathcal{O}, j}^* - z_{\mathcal{I}, j}^* = -t$).
- **Lean formalization**:
  - Literal source predicate: `Papers.arxiv_2509_26452.lowerLevelFeasibleWrong` in [`FormulationDefs.lean`](Papers/arxiv_2509_26452/FormulationDefs.lean).
  - Counterexamples: `Papers.arxiv_2509_26452.lowerLevelFeasibleWrong_coord_eq`, `Papers.arxiv_2509_26452.erratum_bilevel_pinfty_missing_minus` (on $\mathcal{O} = [0, 2]^2$ with interior point $z_{\mathcal{I}}^* = (1, 1)$ and trial point $z_{\mathcal{O}}^* = (2, 0)$, where $d_{\max\min} = 1$ yet `lowerLevelFeasibleWrong` is infeasible), and `Papers.arxiv_2509_26452.erratum_bilevel_pinfty_missing_minus_one_dim` (on $\mathcal{O} = [0, 2]$ with interior point $z_{\mathcal{I}}^* = (1)$ and trial point $z_{\mathcal{O}}^* = (0)$, where `lowerLevelFeasibleWrong` forces $t = -1 < 0$ instead of $\|z_{\mathcal{O}}^* - z_{\mathcal{I}}^*\|_\infty = 1$) in [`BilevelKKT.lean`](Papers/arxiv_2509_26452/BilevelKKT.lean).
  - Amended formulation and theorems: `Papers.arxiv_2509_26452.lowerLevelFeasible` (`-t ≤ zO j - zI j ∧ zO j - zI j ≤ t`), `Papers.arxiv_2509_26452.lowerLevelFeasible_iff_norm`, and `Papers.arxiv_2509_26452.exists_bilevel_opt_eq_neg_maxMinDist` in [`BilevelKKT.lean`](Papers/arxiv_2509_26452/BilevelKKT.lean).

---

### Note 2: Reversed sign on the Big-$M$ primal inequality in Appendix B.2

- **Source location**: `main.tex` (`arXiv:2509.26452v2`, 2025-11-19), Appendix B.2 (Max-min reformulations, lines 536–540, Eq. (17)).
- **Note**: In the single-level KKT reformulation of a standard bilevel linear program (Eq. (15)), the lower-level primal inequality constraints are $B_L y_L + C_L x_U - d_L \le 0$ (`negSlack ≤ 0`), so complementary slackness $\lambda_L^\top (B_L y_L + C_L x_U - d_L) = 0$ with $\lambda_L \ge 0$ requires bounding $d_L - (B_L y_L + C_L x_U)$ from *above* by $M_P (1 - u)$ (equivalently bounding $B_L y_L + C_L x_U - d_L$ from *below* by $-M_P (1 - u)$) when $u = 1$ (forcing $B_L y_L + C_L x_U - d_L \ge 0$, hence $= 0$). In Eq. (17), the second Big-$M$ inequality is written as
  $$B_i y_L + C_i x_U - d_i \le M_P (1 - u_i)$$
  with $u \in \{0, 1\}^{n_{I, L}}$ and $M_P \ge 0$. Because $B_i y_L + C_i x_U - d_i \le 0$ already holds for every lower-level feasible point and $M_P (1 - u_i) \ge 0$, the inequality $B_i y_L + C_i x_U - d_i \le M_P (1 - u_i)$ is automatically satisfied for all $u \in \{0, 1\}^{n_{I, L}}$ and fails to enforce $B_i y_L + C_i x_U - d_i = 0$ when $\lambda_{L, i} > 0$ ($u_i = 1$).
- **Lean formalization**:
  - Literal source predicate: `Papers.arxiv_2509_26452.IsSourceBrokenComplementarityBigM` in [`FormulationDefs.lean`](Papers/arxiv_2509_26452/FormulationDefs.lean).
  - Counterexamples: `Papers.arxiv_2509_26452.isSourceBrokenComplementarityBigM_ineq_vacuous`, `Papers.arxiv_2509_26452.exists_strict_neg_comp_isSourceBrokenComplementarityBigM`, and `Papers.arxiv_2509_26452.erratum_bigM_broken_complementarity` (showing on `step2SquareBilevelLP` for the square $[0, 2]^2$ with interior point $(1, 1)$ that the literal Big-$M$ relaxation admits suboptimal objective value $2 > 1 = d_{\max\min}$) in [`BigMTightening.lean`](Papers/arxiv_2509_26452/BigMTightening.lean).
  - Amended formulation and equivalence theorems: `Papers.arxiv_2509_26452.IsRepairedComplementarityBigM` (`slack i ≤ M_P * (1 - u i)`), `Papers.arxiv_2509_26452.IsRepairedComplementarityBigM.mul_eq_zero`, and `Papers.arxiv_2509_26452.exists_isRepairedComplementarityBigM_iff` in [`BigMTightening.lean`](Papers/arxiv_2509_26452/BigMTightening.lean).

## Source & Attribution

- **Title**: *ORACLE: A rigorous metric and method to explore all near-optimal designs for energy systems*
- **Author(s)**: E. M. Turan, S. Moret, A. Bardow
- **Copyright**: Copyright © 2025 E. M. Turan, S. Moret, A. Bardow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26452 (`arXiv:2509.26452v2`); arXiv math.OC (2025), submitted 2025-11-19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, formulations, and theoretical results of `arXiv:2509.26452v2` (submitted 2025-11-19) under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

- **Formalized mathematical content (Sections 1–3 and Appendices A–B.4)**:
  - Near-optimal design spaces $\mathcal{X}_\varepsilon$ and projected near-optimal spaces $\mathcal{Z}_\varepsilon = S\mathcal{X}_\varepsilon$ (polyhedrality, convexity, compactness, budget monotonicity, $\varepsilon = 0$ optimality equivalence).
  - The ORACLE convergence metric $d_{\max\min}(\mathcal{I}, \mathcal{O}) = \max_{z_{\mathcal{O}} \in \mathcal{O}} \min_{z_{\mathcal{I}} \in \mathcal{I}} \|z_{\mathcal{O}} - z_{\mathcal{I}}\|$ (`maxMinDist`), two-sided Hausdorff distance sandwich bounds $d_{\max\min}(\mathcal{I}, \mathcal{Z}_\varepsilon) \le d_H(\mathcal{I}, \mathcal{Z}_\varepsilon) \le d_{\max\min}(\mathcal{I}, \mathcal{O})$, Step 5 sampling bounds, zero-gap characterization, and equivalence with the furthest missed design problem.
  - Outer-approximation halfspace families $\mathcal{O}$, Modelling to Generate Alternatives (MGA) supporting hyperplanes, initial Variable Min/Max (VMM) bounding box, under-approximation cost cuts, and Hop–Skip–Jump (HSJ / HSJ-rel) weights.
  - Step 2 bilevel optimization problem (Eqs. (8) and (14)), single-level KKT reformulation (Eqs. (15)–(16)), Big-$M$ complementarity linearization (Eq. (17)), and active-constraint cardinality bounds ($\le n_z + 1$ via Carathéodory and $\le n_z$ in $\ell_\infty$).
  - Step 3 closest-feasible-point LP (Eq. (9)), Lagrange dual (Eq. (18)), unconditional LP strong duality at $p = \infty$, general $\ell_p$ separating hyperplanes ($1 \le p \le \infty$), and the second parametric-cost outer-approximation cut (Eqs. (20)–(22), including the budget-only infeasibility cost-optimality transfer).
  - Step 4 outer/inner refinement invariants, open-ball exclusion, strict $n_z$-dimensional Lebesgue volume reduction, and finite-step $\delta$-tolerance termination of ORACLE (Algorithm 1).
- **Computational case study (Section 4)**: Section 4 evaluates ORACLE numerically on the **EnergyScope TD** model of Switzerland (with PyPSA-Eur referenced for runtime scaling); the furthest-missed-design optimization problem (Eq. (10), Section 4.3) is formalized in [`ConvergenceMetric.lean`](Papers/arxiv_2509_26452/ConvergenceMetric.lean) (`MostDistantFeasible`, `mostDistantValue`, `mostDistantValue_manhattan_eq_infDist`, `exists_max_mostDistantFeasible_manhattan_eq_maxMinDist`), and a self-contained 2D energy-system LP benchmark (`benchmarkEnergyLP`) is included across the formalization to verify end-to-end instantiations.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2509.26452.lean`](Papers/arxiv_2509_26452/) | All | Public umbrella module importing all ten leaf modules |
| [`Defs.lean`](Papers/arxiv_2509_26452/Defs.lean) | Sec. 2.1, 3.1, App. B.2 | `LinearProgram`, `HalfspaceFamily`, `StandardBilevelLP`, `OracleIterate`, `@[simp]`/`@[ext]` APIs |
| [`FormulationDefs.lean`](Papers/arxiv_2509_26452/FormulationDefs.lean) | Sec. 2.2, 3.2, App. A–B | `lowerLevelFeasible`, `IsRepairedComplementarityBigM`, `closestFeasibleLPFeasible`, `closestFeasibleDualObjEReal`, `paramCostEReal`, `IsOracleStep`, `hsjWeights`, `MostDistantFeasible` |
| [`ConvergenceMetric.lean`](Papers/arxiv_2509_26452/ConvergenceMetric.lean) | Sec. 2.2, 4.3, App. A | `maxMinDist_nonneg`, `exists_mem_infDist_eq_maxMinDist`, `hausdorffDist_eq_maxMinDist_of_subset`, `hausdorffDist_inner_target_le_maxMinDist`, `hausdorffDist_target_outer_le_maxMinDist`, `eq_of_subset_of_maxMinDist_eq_zero`, `mostDistantValue_manhattan_eq_infDist`, `exists_max_mostDistantFeasible_manhattan_eq_maxMinDist` |
| [`NearOptimalSpace.lean`](Papers/arxiv_2509_26452/NearOptimalSpace.lean) | Sec. 2.1, 3.1 | `isConvexPolyhedron_nearOptimalSet`, `convex_projectedNearOptimalSet`, `isCompact_projectedNearOptimalSet_of_isCompact`, `mem_nearOptimalSet_zero_iff`, `isCompact_innerApprox` |
| [`OuterApproxMGA.lean`](Papers/arxiv_2509_26452/OuterApproxMGA.lean) | Sec. 3.2.1, App. B.1 | `isConvexPolyhedron_outerApprox`, `projectedNearOptimalSet_subset_outerApprox_appendCut`, `projectedNearOptimalSet_subset_outerApprox_boxHalfspaceFamily`, `exists_vmm_bounds_of_isCompact` |
| [`BilevelKKT.lean`](Papers/arxiv_2509_26452/BilevelKKT.lean) | Sec. 3.2.2, App. B.2 | `lowerLevelFeasible_iff_norm`, `exists_bilevel_opt_eq_neg_maxMinDist`, `isBilevelOptimal_iff_exists_isSingleLevelKKTOptimal`, `erratum_bilevel_pinfty_missing_minus`, `erratum_bilevel_pinfty_missing_minus_one_dim` |
| [`BigMTightening.lean`](Papers/arxiv_2509_26452/BigMTightening.lean) | App. B.2 | `IsRepairedComplementarityBigM.mul_eq_zero`, `exists_isRepairedComplementarityBigM_iff`, `exists_caratheodory_weights_innerApprox`, `norm_ineq_active_card_bounds`, `exists_norm_active_indicators`, `erratum_bigM_broken_complementarity` |
| [`ClosestFeasibleDual.lean`](Papers/arxiv_2509_26452/ClosestFeasibleDual.lean) | Sec. 3.2.3, App. B.4.1 | `abs_sum_mul_le_piLp_norm_mul`, `exists_closestFeasibleLP_optimal`, `strict_separation_of_closestFeasibleDualObjEReal_pos`, `exists_closestFeasibleDual_optimal_linfty`, `exists_separating_cut_piLp` |
| [`ParametricCostCut.lean`](Papers/arxiv_2509_26452/ParametricCostCut.lean) | App. B.4.2 | `convex_epigraph_paramCostEReal`, `exists_paramCostDual_optimal`, `affineUnderEstimator_le_paramCostEReal`, `projectedNearOptimalSet_subset_outerApprox_appendCut_paramCost`, `budget_only_infeasible_closest_is_paramCost_optimal` |
| [`OracleConvergence.lean`](Papers/arxiv_2509_26452/OracleConvergence.lean) | Sec. 3.1, 3.2.4, App. B.3 | `oracleStep4_invariant`, `exists_isOracleStep_piLp`, `exists_isOracleStep_linfty_lp`, `IsOracleStep.volume_outerSet_add_const_le`, `exists_oracle_iterate_gap_le_tol`, `exists_lp_oracle_iterate_gap_le_tol` |
