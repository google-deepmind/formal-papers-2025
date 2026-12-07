# When Tangent Plane = Limit of Secant Plane (`arXiv:2502.10484v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Zhibin Yan, *"When Tangent Plane = Limit of Secant Plane"* (`arXiv:2502.10484v1`).

## Formalization Notes

Reference: Zhibin Yan, *"When Tangent Plane = Limit of Secant Plane"*, `arXiv:2502.10484v1` (`TangentPlane.tex`).

### Note

None. All definitions, explicit counterexample calculations, and theorem statements in `arXiv:2502.10484v1` hold verbatim and have been formalized without modification.

### Formalization Notes

- **Ambient space and neighborhood formulation**: Functions $z = f(x, y)$ defined on a neighborhood of $P = (x_0, y_0)$ are represented on the standard Euclidean plane `EuclideanSpace ℝ (Fin 2)` (`f : EuclideanSpace ℝ (Fin 2) → ℝ`), where Mathlib's `DifferentiableAt ℝ f P` and `HasFDerivAt f (jacobianCLM J) P` depend only on the germ of $f$ in a neighborhood of $P$ and `InnerProductGeometry.angle (A - P) (B - P)` matches $\theta_k = \arccos \frac{(A_k - P)\cdot(B_k - P)}{|A_k - P|\,|B_k - P|}$.
- **Sequence indexing**: In the introductory example (`TangentPlane.tex`, lines 76–88), the sequences $A_k, B_k, C_k$ are indexed by $k = 1, 2, \dots$; in Lean, `counterexampleA`, `counterexampleB`, and `counterexampleC` are defined on `ℕ` with the hypothesis `1 ≤ k` on non-degeneracy and interpolation lemmas, while asymptotic limits as $k \to \infty$ hold along `Filter.atTop` on `ℕ`.

## Source & Attribution

- **Title**: *When Tangent Plane = Limit of Secant Plane*
- **Author(s)**: Zhibin Yan
- **Copyright**: Copyright © 2025 Zhibin Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10484 (`arXiv:2502.10484v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

For a real-valued function $f(x, y)$ of two variables, total differentiability at a point $P = (x_0, y_0)$ does not imply that arbitrary secant planes through $(P, f(P))$, $(A_k, f(A_k))$, and $(B_k, f(B_k))$ converge to the tangent plane as $A_k, B_k \to P$, because the vectors $A_k - P$ and $B_k - P$ can become asymptotically collinear ($\theta_k = \angle(A_k - P, B_k - P) \to 0$).

This formalization covers all definitions, the introductory paraboloid counterexample, the secant plane equations and interpolation properties, and the full equivalence theorem of `arXiv:2502.10484v1` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Counterexample (`TangentPlane.tex`, lines 69–108)**: For $f(x, y) = x^2 + y^2$ at $P = (0, 0)$ and $A_k = (\sin \frac{1}{k}, 0)$, $B_k = (2\sin \frac{1}{k} \cos \frac{1}{k}, 2\sin^2 \frac{1}{k})$, $C_k = (3\sin \frac{1}{k} \cos \frac{1}{k}, 3\sin^2 \frac{1}{k})$ ($k \ge 1$), the secant planes through $(P, A_k, B_k)$ and $(P, A_k, C_k)$ have equations $z = (\sin \frac{1}{k}) x + (2 - \cos \frac{1}{k}) y$ and $z = (\sin \frac{1}{k}) x + (3 - \cos \frac{1}{k}) y$, converging to $z = y$ and $z = 2y$ respectively while $f$ is totally differentiable at $(0, 0)$ with tangent plane $z = 0$ and $\sin \angle(A_k - P, B_k - P) = \sin(1/k) \to 0$.
- **Main Theorem (`TangentPlane.tex`, Theorem)**: A function $f : \mathbb{R}^2 \to \mathbb{R}$ is totally differentiable at $P$ (`DifferentiableAt ℝ f P`) if and only if for every $0 < p < 1$ and every pair of sequences $\{A_k\}, \{B_k\} \to P$ in $\mathbb{R}^2 \setminus \{P\}$ with $\sin \angle(A_k - P, B_k - P) \ge p$, the $1 \times 2$ secant slope matrix
  $$[f(A_k) - f(P) \quad f(B_k) - f(P)] \begin{bmatrix} x_k - x_0 & u_k - x_0 \\ y_k - y_0 & v_k - y_0 \end{bmatrix}^{-1}$$
  converges; moreover, whenever this holds, the unique limit matrix is the $1 \times 2$ total derivative (Jacobian matrix) $J$ of $f$ at $P$.

## Module & Declaration Map

| Source reference (`TangentPlane.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Increment & secant slope matrices, secant plane equation (lines 110–176, 328–345) | `Papers.arxiv_2502_10484.Defs` | `secantIncrementMatrix`, `secantValueRow`, `secantSlopeMatrix`, `secantPlaneEval`, `jacobianCLM`, `fderivRowMatrix`, `hasFDerivAt_jacobianCLM_iff`, `differentiableAt_iff_exists_jacobian` |
| Determinant-angle identities, secant plane interpolation & uniqueness, inverse factorization (lines 184–262, 328–345) | `Papers.arxiv_2502_10484.SecantPlane` | `det_secantIncrementMatrix`, `sin_angle_mul_norm_mul_norm_eq_abs_det`, `abs_det_normalized_eq_sin_angle`, `secantPlaneEval_self`, `secantPlaneEval_left`, `secantPlaneEval_right`, `secantPlaneEval_unique`, `secantIncrementMatrix_inv_eq_diagonal_mul_normalized_inv`, `abs_secantSlopeMatrix_sub_entry_le` |
| Paraboloid counterexample $f(x, y) = x^2 + y^2$ (lines 69–108) | `Papers.arxiv_2502_10484.Counterexample` | `paraboloid`, `counterexampleA`, `counterexampleB`, `counterexampleC`, `secantPlaneEval_paraboloid_AB`, `secantPlaneEval_paraboloid_AC`, `tendsto_secantSlopeMatrix_paraboloid_AB`, `tendsto_secantSlopeMatrix_paraboloid_AC`, `hasFDerivAt_paraboloid_zero`, `tendsto_sin_angle_counterexampleAB` |
| Main Theorem (`\label{Theorem}`, lines 158–325) | `Papers.arxiv_2502_10484.MainTheorem` | `SecantLimitCondition`, `tendsto_secantSlopeMatrix_of_hasFDerivAt`, `secantLimitCondition_limit_unique`, `hasFDerivAt_of_secantLimitCondition`, `differentiableAt_iff_secantLimitCondition`, `hasFDerivAt_iff_forall_tendsto_secantSlopeMatrix` |
| Umbrella barrel export | `Papers.arxiv_2502_10484` | Re-exports all four modules above |
