# Formalization of `arXiv:2505.03506`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xiaojun Chen, C. T. Kelley, and Lei Wang, *A New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-Hölder Continuous Gradients* (`arXiv:2505.03506`).

## Formalization Notes

Formalization notes for Xiaojun Chen, C. T. Kelley, and Lei Wang, *A New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-Hölder Continuous Gradients* (`arXiv:2505.03506`, compiled source `Complexity.tex`).

### 1. Euclidean Local $\alpha$-Hölder Modulus in Section 6 (`Complexity.tex`, line 813)

- **Source location**: `Complexity.tex`, Section 6 (Numerical Experiments), problem `\eqref{opt:test}` (lines 805–815), specifically line 813.
- **Note**: For the test objective
  $$f(\mathbf{u}) = \frac{1}{2} \mathbf{u}^\top \mathbf{A} \mathbf{u} + \frac{1}{1 + \alpha} \mathbf{e}^\top \mathbf{u}_+^{1 + \alpha} - \mathbf{c}^\top \mathbf{u}$$
  on $\mathbb{R}^n$ equipped with the Euclidean ($\ell_2$) norm, where $\mathbf{A} \in \mathbb{R}^{n \times n}$ is symmetric positive definite and $\alpha \in (0, 1)$, line 813 states that $\nabla f$ is locally $\alpha$-Hölder continuous with $\beta = 1 + \lambda_{\max}(\mathbf{A})$ and $\delta = 1$. While $\beta = 1 + \lambda_{\max}(\mathbf{A})$ holds for $n = 1$, for $n \ge 2$ and $\alpha \in (0, 1)$ the coordinatewise map $\mathbf{u} \mapsto \mathbf{u}_+^\alpha$ has Euclidean $\alpha$-Hölder modulus $n^{(1 - \alpha)/2} > 1$ (attained along $\mathbf{u} = n^{-1/2}(1, \dots, 1)^\top$ and $\mathbf{v} = \mathbf{0}$, where $\|\mathbf{u} - \mathbf{v}\|_2 = 1$ and $\|\mathbf{u}_+^\alpha - \mathbf{v}_+^\alpha\|_2 = n^{(1 - \alpha)/2}$).
- **Formalized counterexample**: In [`Examples.lean`](Papers/arxiv_2505_03506/Examples.lean), `not_isLocallyHolderUniform_one_add_maxEigenvalue_testProblemObj` disproves `IsLocallyHolderUniform (1 / 2) (1 + 4) 1 (gradient (testProblemObj testMatrix2 (1 / 2) testMinimizer2))` on $\mathbb{R}^2$ with $\mathbf{A}_2 = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$ ($\lambda_{\max}(\mathbf{A}_2) = 4$), $\alpha = 1/2$, $\mathbf{u} = (1/\sqrt{2}, 1/\sqrt{2})^\top$, and $\mathbf{v} = (0, 0)^\top$.
- **Formalization**: In [`Examples.lean`](Papers/arxiv_2505_03506/Examples.lean), `isLocallyHolderUniform_gradient_testProblemObj` proves the dimension-dependent local $\alpha$-Hölder modulus $\beta = n^{(1 - \alpha)/2} + \lambda_{\max}(\mathbf{A})$ with $\delta = 1$ for all $n$ and $\alpha \in (0, 1]$, specialized to $\beta = 1 + \lambda_{\max}(\mathbf{A})$ when $n = 1$ (`isLocallyHolderUniform_gradient_testProblemObj_fin_one`).

## Source & Attribution

- **Title**: *A New Complexity Result for Strongly Convex Optimization with Locally $\alpha$-Hölder Continuous Gradients*
- **Author(s)**: Xiaojun Chen, C. T. Kelley, Lei Wang
- **Copyright**: Copyright © 2025 Xiaojun Chen, C. T. Kelley, Lei Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.03506 (`arXiv:2505.03506v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and analytical examples in `Complexity.tex` (Sections 1–6) are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical scope**:
  - Empirical MATLAB simulation plots (`Figures/test_stepsize.pdf` and `Figures/test_alpha.pdf` in Section 6) are not included, whereas all analytical statements in Section 6 (`\eqref{opt:test}` strong convexity, local $\alpha$-Hölder continuity of the gradient, and global optimality of $\mathbf{u}^*$) are formally proved.
  - Theorem 1 (`forwardEuler_discretization_error`) establishes the global discretization bound $E_l \le C_E \tau^\alpha$ under the paper's `stepCountCondition` by combining the integrated $1/(1+\alpha)$ factor in Lemma 2 (`forwardEuler_local_truncation_error_sharp`) with `scalar_recurrence_le_one` (closing the crossing-step induction gap in the paper's proof; `scalar_recurrence_exceeds_one_counterexample` shows why the unscaled recurrence exceeds $1$). This yields the exact Theorem 2 (`forwardEuler_reaching_error`: error $\le \eta$ under `eulerStepBudget`), Corollary 1 (`gradientDescent_basic_complexity`: error $\le \varepsilon$ in $O(\log(\varepsilon^{-1})\varepsilon^{-1/\alpha})$ steps), and Theorem 3 (`gradientDescent_refined_complexity`, plus `gradientDescent_refined_eq_case` for the one-step boundary case $\alpha = 1 \land \mu = \beta$).
  - See `## Formalization Notes` for a dimension-dependent constant refinement in the Section 6 test problem (`\eqref{opt:test}`).

## Module Map

All declarations live in `namespace Papers.arxiv_2505_03506` and are re-exported by [`Papers/arxiv_2505_03506.lean`](Papers/arxiv_2505_03506/):

- [`Defs.lean`](Papers/arxiv_2505_03506/Defs.lean):
  - `IsLocallyHolderUniform` and `IsLocallyHolder` (Definition 1, class $\mathcal{H}(\alpha, \beta, \delta)$), plus `holderWith_of_forall_norm_rpow_le` bridging global $\alpha$-Hölder continuity to Mathlib's `HolderWith`.
  - `gradientDescentIterate` (fixed-stepsize gradient descent `\label{eq:gd}`), `IsGradientFlowSolution` (continuous-time negative gradient flow `\label{eq:gflow}`), and `StrongConvexGradientAssumptions` (Assumption 1).
  - `discretizationConst`, `holderExponentDenom`, `stepCountCondition`, and `eulerStepBudget` ($K_{\mathbf{u}}(\eta)$).
- [`GradientFlow.lean`](Papers/arxiv_2505_03506/GradientFlow.lean):
  - `existsUnique_minimizer_of_strongConvex`, `strongConvexMinimizer`, and `gradient_strongConvexMinimizer_eq_zero`.
  - `norm_gradientFlowSolution_sub_le`, `existsUnique_gradientFlowSolution`, and `gradientFlowTraj` (Lemma 1, `\label{le:solution}`: global existence on $[0, \infty)$, uniqueness, exponential convergence $\|\mathbf{u}(t) - \mathbf{u}^*\| \le e^{-\mu t}\|\mathbf{u}_0 - \mathbf{u}^*\|$, and trajectory boundedness).
  - `exists_grad_bound_along_flow`, `norm_gradientFlow_sub_le`, `lipschitzOnWith_gradientFlow`, `forwardEuler_local_truncation_error_sharp`, and `forwardEuler_local_truncation_error` (Lemma 2).
- [`ScalarBounds.lean`](Papers/arxiv_2505_03506/ScalarBounds.lean):
  - Auxiliary exponential bounds (`small_alpha_b_bound`), rational grid verifier (`checkGridNat_dispatch`, `grid00`–`grid14`), finite-box checker (`checkAllFinite_true`), and fixed-point upper bound (`zfp_upper_bounds`).
- [`ScalarRecurrence.lean`](Papers/arxiv_2505_03506/ScalarRecurrence.lean):
  - `scalar_recurrence_le_one` (scalar stability lemma for Theorem 1) and `scalar_recurrence_exceeds_one_counterexample`.
- [`Discretization.lean`](Papers/arxiv_2505_03506/Discretization.lean):
  - `forwardEuler_discretization_error` (Theorem 1).
- [`BasicComplexity.lean`](Papers/arxiv_2505_03506/BasicComplexity.lean):
  - `reachingTime`, `norm_sub_minimizer_le_of_ge_reachingTime`, and `reachingTime_le_log_bound` (Definition 2, $T^*(\eta)$).
  - `forwardEuler_reaching_error` (Theorem 2).
  - `gradientDescent_basic_complexity` (Corollary 1).
- [`RefinedComplexity.lean`](Papers/arxiv_2505_03506/RefinedComplexity.lean):
  - `gradientDescent_refined_one_step`, `gradientDescent_refined_eq_case`, and `gradientDescent_refined_complexity` (Theorem 3).
- [`Examples.lean`](Papers/arxiv_2505_03506/Examples.lean):
  - Section 1 univariate example (`univariateExampleObj`, `hasDerivAt_univariateExampleObj`, `strongConvexOn_univariateExampleObj`, `isLocallyHolderUniform_deriv_univariateExampleObj`, `strongConvexGradientAssumptions_univariateExampleObj`, and `not_globallyHolder_deriv_univariateExampleObj`).
  - Section 6 multivariate test objective `\label{opt:test}` (`testProblemObj`, `hasGradientAt_testProblemObj`, `strongConvexOn_testProblemObj_of_posDef`, `isLocallyHolderUniform_gradient_testProblemObj`, `isMinOn_testProblemObj`, `strongConvexGradientAssumptions_testProblemObj_of_posDef`), concrete 2D non-diagonal witness (`strongConvexGradientAssumptions_testProblemObj_two`), and counterexample (`not_isLocallyHolderUniform_one_add_maxEigenvalue_testProblemObj`).
