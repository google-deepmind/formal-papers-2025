# Convergence analysis for pseudo-monotone variational inequality problem involving projections onto a moving ball

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of
Watanjeet Singh and Sumit Chandok, *"Convergence analysis for pseudo-monotone variational
inequality problem involving projections onto a moving ball"*, `arXiv:2509.05589v1`
(`watarxv1.tex`).

## Formalization Notes

The following three statement discrepancies occur in the compiled source text of
Watanjeet Singh and Sumit Chandok, *"Convergence analysis for pseudo-monotone variational inequality
problem involving projections onto a moving ball"*, `arXiv:2509.05589v1` (`watarxv1.tex`). Each
item is witnessed by a compiled Lean counterexample satisfying the standing assumptions of its
section and accompanied by the repaired formal statement proved in this formalization.

1. **Lemma 2.5 (`\label{2.5lem}`, `watarxv1.tex`, lines 138–144): omitted feasibility `x* ∈ C` in branch `(1)` and Slater's condition in the boundary KKT equivalence.**
   - *Source statement*: Lemma 2.5 states that if `VI(C, A)` is nonempty and `C = {x ∈ ℝⁿ : f(x) ≤ 0}` with `f` continuously differentiable and convex, then `x* ∈ VI(C, A)` if and only if either `(1)` `A(x*) = 0` or `(2)` `x* ∈ ∂C` and `A(x*) = -η ∇f(x*)` for some `η > 0`.
   - *Discrepancy*:
     1. In sufficiency (`←`), branch `(1)` omits `x* ∈ C` (unlike branch `(2)`, which specifies `x* ∈ ∂C`). An infeasible zero `x* ∉ C` with `A(x*) = 0` satisfies `(1)` while `VI(C, A) ⊆ C` by Equation `(1.1)`.
     2. In necessity (`→`), unlike Lemma 2.4 immediately above and Assumption `(A4)` in Section 3, Lemma 2.5 omits Slater's condition (`∃ x̂, f(x̂) < 0`). Without Slater's condition, `∇f(x*)` can vanish at a boundary solution where `A(x*) ≠ 0`.
   - *Lean counterexamples & repair*:
     - `exists_counterexample_viSolSet_missing_mem` in `Papers/arxiv_2509_05589/Preliminaries.lean` (`n = 1`, `f(x) = x_0`, `L_f = 1`, `A(x) = x - e_0`, `L = 1`, `x* = e_0`, satisfying `(A1)`–`(A4)` with `VI(C, A) = {0}` and Slater point `-e_0`) satisfies `A(x*) = 0` while `x* ∉ VI(C, A)`.
     - `exists_counterexample_viSolSet_missing_slater` in `Papers/arxiv_2509_05589/Preliminaries.lean` (`n = 1`, `f(x) = ‖x‖^2 / 2`, `L_f = 1`, `A(x) = x + e_0`, `L = 1`, `x* = 0 ∈ VI(C, A)`, satisfying all hypotheses stated in Lemma 2.5 and `(A1)`–`(A3)`) has `A(0) = e_0 ≠ 0` and `∇f(0) = 0`.
     - `mem_viSolSet_of_eq_zero_or_frontier` proves sufficiency with `x* ∈ feasibleSet f` in branch `(1)`, and `mem_viSolSet_iff_eq_zero_or_frontier` proves the full equivalence under Slater's condition (noting that Section 3's proof of Theorem 3.2 already assumes `(A4)` and proves `x̂ ∈ C` before invoking Lemma 2.5).

2. **Lemma 3.2 (`\label{lem3.2}`, `watarxv1.tex`, lines 251–307): unscaled dissipation coefficient `1` when `x* ∉ B(x_n)` and the unprojected step leaves `B(x_n)`.**
   - *Source statement & proof step*: Lemma 3.2 states that under `(A1)`–`(A4)`, for all `x* ∈ VI(C, A)`,
     `‖x_{n+1} - x*‖^2 ≤ ‖x_n - x*‖^2 - ‖x_n - x_{n+1} - γ ρ_n d_n‖^2 - (2 - γ) γ ρ_n^2 ‖d_n‖^2`,
     applying Lemma 2.1(ii) (`‖P_{B(x_n)}(z) - x*‖^2 ≤ ‖z - x*‖^2 - ‖z - P_{B(x_n)}(z)‖^2`) at Equation `(3.5)` (line 261).
   - *Discrepancy*: Lemma 2.1(ii) requires the anchor `x*` to belong to the projection set `B(x_n)`. Because `x* ∈ VI(C, A) ⊆ C` need not belong to the local moving ball `B(x_n) ⊆ C`, when `x* ∉ B(x_n)` and `z_n = x_n - γ λ_n ρ_n A(y_n) ∉ B(x_n)` the unscaled inequality with coefficient `1` on the two dissipation terms can fail (even though Fejér monotonicity `‖x_{n+1} - x*‖ ≤ ‖x_n - x*‖` still holds for every iterate).
   - *Lean counterexample & repair*:
     - `exists_counterexample_algoX_succ_sub_sq_unscaled` in `Papers/arxiv_2509_05589/Convergence.lean` gives an exact rational 2D ellipsoid instance satisfying all standing assumptions `(A1)`–`(A4)` and Algorithm 3.1 parameter bounds (`f(u) = 4 u_0^2 + u_1^2 - 13`, `L_f = 8`, `A(u) = (68/5, 12/5)`, `L = 1`, Slater point `0`, `μ = 1/2`, `δ = 1/2`, `σ = 195/688`, `γ = 7955/4563`, `x_1 = (-3/4, -1) ∈ C`, and `x* = (-17/10, -6/5) ∈ VI(C, A)`) for which the step `k = 0` strictly violates the unscaled Lemma 3.2 inequality.
     - `norm_algoX_succ_sub_sq_le_unscaled_of_mem_movingBall` proves the unscaled inequality whenever `x* ∈ B(x_k)` or `z_k ∈ B(x_k)`. In general, `L_f`-strong convexity of the moving-ball quadratic yields the amended inequality `norm_algoX_succ_sub_sq_le` with positive factor `1 / (1 + algoScale ... k) ∈ (0, 1]`. This immediately implies unconditional Fejér monotonicity (`norm_algoX_succ_sub_le`, `isFejerMonotone_algoX`), boundedness of `algoScale` (`exists_algoScale_le`), `∑ ‖x_k - y_k‖^2 < ∞` (`summable_norm_algoX_sub_algoY_sq`), and the verbatim convergence conclusion of Theorem 3.2 (`exists_mem_viSolSet_and_tendsto_algoX`).

3. **Example 4.1 (`\label{example1}`, `watarxv1.tex`, lines 407–421): domain of Lipschitz continuity and failure of pseudo-monotonicity for the 4D polynomial operator.**
   - *Source statement*: Example 4.1 defines the quadratic mapping `A : ℝ⁴ → ℝ⁴` by `A(x_1, x_2, x_3, x_4) = [3x_1^2 + 2x_1x_2 + 2x_2^2 + x_3 + 3x_4 - 6, 2x_1^2 + x_1 + x_2^2 + 10x_3 + 2x_4 - 2, 3x_1^2 + x_1x_2 + 2x_2^2 + 2x_3 + 9x_4 - 9, x_1^2 + 3x_2^2 + 2x_3 + 3x_4 - 3]'` on `C = {x ∈ ℝ⁴ : (x - t)' T (x - t) ≤ u^2}` (`T` positive semidefinite, `t ∈ ℝ⁴`, `u > 0`) and states *"It is known that A is pseudo-monotone and Lipschitz continuous [12]."*
   - *Discrepancy*:
     1. Because `A` has quadratic terms such as `3 x_1^2`, `A` is Lipschitz continuous on any bounded subset `C ⊆ ℝ⁴` (in particular on any compact ellipsoid when `T` is positive definite), rather than globally on `ℝ⁴` (or on unbounded degenerate PSD ellipsoids such as `T = 0`, where `C = ℝ⁴`).
     2. In `A`'s third and fourth components, the linear block in `(x_3, x_4)` has matrix `[[2, 9], [2, 3]]` whose symmetric part has negative determinant `-97/4 < 0`; consequently `A` is not pseudo-monotone on `ℝ⁴`, on `ℝ⁴_+`, or on centered Euclidean balls `C = {x ∈ ℝ⁴ : ‖x‖^2 ≤ u^2}` (`T = I_4` positive definite, `t = 0`, `u > 0`).
   - *Lean counterexamples & repair*:
     - `not_isLipschitzContinuousWith_example1Op`, `not_isPseudoMonotoneOperator_example1Op`, and `not_isPseudoMonotoneOperatorOn_ellipsoid_example1Op` in `Papers/arxiv_2509_05589/Examples.lean` establish the global Lipschitz and pseudo-monotonicity counterexamples, while `exists_isLipschitzContinuousOnWith_example1Op_of_isBounded` proves the sharp bounded-domain Lipschitz property for `example1Op`.

## Source & Attribution

- **Title**: *Convergence analysis for pseudo-monotone variational inequality problem involving projections onto a moving ball*
- **Author(s)**: Watanjeet Singh, Sumit Chandok
- **Copyright**: Copyright © 2025 Watanjeet Singh, Sumit Chandok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05589 (`arXiv:2509.05589v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Covered**: All mathematical definitions, preliminary lemmas, algorithm rules, convergence
  theorems, and analytical example statements across Sections 1–4 of `arXiv:2509.05589v1` are
  formalized without `sorry`, `admit`, or external pillar axioms, using Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Out of formal scope**: The empirical runtime and residual-curve experiments (MATLAB plots in
  Figures 1–2, lines 429–438 and 460–468) are numerical benchmarks rather than theorem statements;
  all analytical operator and convergence properties claimed in Examples 4.1–4.2 are formalized
  in `Papers/arxiv_2509_05589/Examples.lean`.
- **Formalization notes**: Three statement discrepancies in `arXiv:2509.05589v1` are documented with Lean
  counterexamples and repaired sharp statements in `## Formalization Notes`.

## Section-to-Module Map

| Source section | Lean module | Main formalized results |
|---|---|---|
| Section 1 (VIP & `C = {x : f(x) ≤ 0}`) | `Papers/arxiv_2509_05589/Preliminaries.lean` | `feasibleSet`, `isClosed_feasibleSet`, `convex_feasibleSet`, `GameTheory.viSolSet` |
| Section 2 (Norm identities, Def. 2.1, Lemmas 2.1–2.5) | `Papers/arxiv_2509_05589/Preliminaries.lean` | `norm_add_sq_le_add_two_inner`, `IsLipschitzContinuousOnWith`, `IsPseudoMonotoneOperator`, `nearestPointProj_eq_hilbertProjection`, `nearestPointProj_add_closedBall`, `apply_le_add_inner_gradient_add_div_norm_sq`, `movingBall`, `movingBall_subset_feasibleSet`, `slater_movingBall`, `mem_viSolSet_iff_eq_zero_or_frontier`, `exists_counterexample_viSolSet_missing_mem`, `exists_counterexample_viSolSet_missing_slater` |
| Section 3 (Assumptions `(A1)`–`(A4)`, Algorithm 3.1, Remark 3.1, Lemmas 3.1–3.2, Theorem 3.2) | `Papers/arxiv_2509_05589/Convergence.lean` | `algoX`, `algoY`, `algoLambda`, `algoD`, `algoRho`, `exists_lineSearchCond`, `min_le_algoLambda_and_le_sigma`, `algoY_mem_viSolSet_of_eq`, `algoRho_ge`, `norm_algoX_succ_sub_sq_le`, `exists_counterexample_algoX_succ_sub_sq_unscaled`, `isFejerMonotone_algoX`, `tendsto_norm_algoX_sub_algoY_zero`, `exists_mem_viSolSet_and_tendsto_algoX` |
| Section 4 (Ellipsoid constraints, Examples 4.1 & 4.2) | `Papers/arxiv_2509_05589/Examples.lean` | `ellipsoidFun`, `ellipsoidSet`, `gradient_ellipsoidFun`, `convexOn_ellipsoidFun`, `isLipschitzContinuousWith_opNorm_gradient_ellipsoidFun`, `example1Op`, `exists_isLipschitzContinuousOnWith_example1Op_of_isBounded`, `not_isLipschitzContinuousWith_example1Op`, `not_isPseudoMonotoneOperatorOn_ellipsoid_example1Op`, `example2Matrix`, `example2Op`, `isStronglyMonotoneOperatorOn_example2Op`, `isLipschitzContinuousOnWith_example2Op`, `existsUnique_viSolSet_example2Op`, `exists_mem_viSolSet_and_tendsto_algoX_example2Op_matrix`, `exists_mem_viSolSet_and_tendsto_algoX_example2Op_concrete` |
| Package umbrella | `Papers/arxiv_2509_05589.lean` | Re-exports `Preliminaries`, `Convergence`, `Examples` |
