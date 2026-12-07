# A Convex Optimization Approach to the Discrete Hanging Chain Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Russell Gabrys and Stefan Sremac, *A Convex Optimization Approach to the Discrete Hanging Chain Problem* (`arXiv:2510.20917v1`).

## Source & Attribution

- **Title**: *A Convex Optimization Approach to the Discrete Hanging Chain Problem*
- **Author(s)**: Russell Gabrys, Stefan Sremac
- **Copyright**: Copyright © 2025 Russell Gabrys, Stefan Sremac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20917 (`arXiv:2510.20917v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

All compiled definitions, assumptions, lemmas, and theorems of `arXiv:2510.20917v1` (`24HangingChain.tex`) are formalized in Lean 4 without `sorry`. In Section 3 (`24HangingChain.tex:153`), the informal text notes the natural domain constraint $|y_i| \le \ell_i$ keeping every radicand $\ell_i^2 - y_i^2$ nonnegative; in Lean, this domain constraint is formalized explicitly as `ChainParams.InBox` (`ChainParams.boxSet`) inside `ChainParams.IsFeasibleMain` and `ChainParams.IsFeasibleConv`, and as the strict interior condition `∀ i, |y i| < p.len i` inside `ChainParams.IsChainKKT`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_20917/Problem.lean` | Chain parameters (`ChainParams`), validity assumptions (`ChainParams.IsValid`, `ChainParams.two_le_of_span_bounds`), potential energy weight reduction (`ChainParams.coeff`, `ChainParams.potentialEnergy_eq`), link horizontal displacements (`ChainParams.linkHorizontalSpan`), and canonical `Optimization.NonlinearProgram` models (`ChainParams.mainProgram`, `ChainParams.convProgram`). |
| `Papers/arxiv_2510_20917/ConvexFormulation.lean` | Strict convexity of `x ↦ -√(a² - x²)` (`strictConvexOn_neg_sqrt_sub_sq`), strict convexity of the horizontal-span constraint (`ChainParams.ineqConstraint_strictConvexOn`), convexity and compactness of the feasible region, equality of optimal solution sets of the convex and non-convex problems (`ChainParams.isOptimalConv_iff_isOptimalMain`, `ChainParams.optimalConvSet_eq_optimalMainSet`), and uniqueness of the optimal configuration (`ChainParams.existsUnique_isOptimalConv`, `ChainParams.existsUnique_isOptimalMain`). |
| `Papers/arxiv_2510_20917/KKTAndResidual.lean` | KKT sufficiency for differentiable convex programs via `Optimization.NonlinearProgram.isMinOn_of_isKKTPoint_of_affine` (`isKKTPoint_isMinOn_of_convex`), positivity of the inequality multiplier (`ChainParams.mu_pos_of_isChainKKT`), closed-form stationarity inversion (`ChainParams.isChainKKT_stationarity_iff`), and strict decrease, strict convexity, asymptotic limits at `0⁺` and `∞`, and unique positive root of `ϕ(μ)` (`ChainParams.existsUnique_radialResidual_eq_zero`). |
| `Papers/arxiv_2510_20917/SymmetricChain.lean` | Symmetric chain assumption (`ChainParams.IsSymmetric`), symmetric solution predicate (`ChainParams.IsSymmetricSolution`), odd-`n` multiplier and midpoint-weight identification (`ChainParams.odd_multiplier_eq`, `ChainParams.odd_multiplier_eq_of_isChainKKT`, `ChainParams.odd_mid_coeff_eq_halfTotalMass`), weight antisymmetry (`ChainParams.coeff_sub_halfTotalMass_rev`), main symmetric reduction theorem (`ChainParams.symmetric_optimal_solution`, `ChainParams.symmetric_optimal_solution_main`), and concrete 2-link and 3-link chain witnesses. |

## Paper-to-Lean Index

| Paper Item (`24HangingChain.tex`) | Lean Declaration (`Papers.arxiv_2510_20917`) |
| :--- | :--- |
| Problem (`\label{prob1}`, Figure 1(b)) | `ChainParams`, `ChainParams.linkHorizontalSpan`, `ChainParams.potentialEnergy`, `ChainParams.IsOptimalMain` |
| Cumulative mass weights | `ChainParams.coeff`, `ChainParams.coeff_eq_ite`, `ChainParams.potentialEnergy_eq` |
| Non-convex formulation | `ChainParams.mainProgram`, `ChainParams.IsFeasibleMain`, `ChainParams.IsOptimalMain`, `ChainParams.isOptimalMain_iff_program` |
| Convex formulation | `ChainParams.convProgram`, `ChainParams.ineqConstraint`, `ChainParams.IsFeasibleConv`, `ChainParams.IsOptimalConv`, `ChainParams.isOptimalConv_iff_program` |
| Assumption | `ChainParams.IsValid`, `ChainParams.two_le_of_span_bounds` |
| Theorem (`\label{thm:conv}`, item 1) | `ChainParams.objective_convexOn`, `ChainParams.ineqConstraint_strictConvexOn`, `ChainParams.feasibleConvSet_convex` |
| Theorem (`\label{thm:conv}`, item 2) | `ChainParams.ineqConstraint_eq_zero_of_isOptimalConv`, `ChainParams.isOptimalConv_iff_isOptimalMain`, `ChainParams.optimalConvSet_eq_optimalMainSet`, `ChainParams.existsUnique_isOptimalConv`, `ChainParams.existsUnique_isOptimalMain` |
| Assumption | `ChainParams.IsSymmetric`, `ChainParams.isSymmetric_iff_half` |
| KKT conditions (`\label{eq:kkt1}`–`\label{eq:yi}`) | `isKKTPoint_isMinOn_of_convex`, `ChainParams.IsChainKKT`, `ChainParams.isChainKKT_isOptimalConv`, `ChainParams.mu_pos_of_isChainKKT`, `ChainParams.isChainKKT_stationarity_iff` |
| Definition | `ChainParams.IsSymmetricSolution`, `ChainParams.isSymmetricSolution_iff_half` |
| Odd-link multiplier | `ChainParams.odd_multiplier_eq`, `ChainParams.odd_multiplier_eq_of_isChainKKT`, `ChainParams.odd_mid_coeff_eq_halfTotalMass` |
| Candidate profile | `ChainParams.halfTotalMass`, `ChainParams.symmetricProfile` |
| Lemma | `ChainParams.coeff_sub_halfTotalMass_rev` |
| Theorem | `ChainParams.symmetric_optimal_solution`, `ChainParams.symmetric_optimal_solution_main` |
| Monotonicity & convexity of `ϕ` | `ChainParams.radialResidual`, `ChainParams.radialResidual_strictAntiOn`, `ChainParams.radialResidual_strictConvexOn` |
