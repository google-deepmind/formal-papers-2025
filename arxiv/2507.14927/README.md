# A New Generalization of the Liouville–Jacobi Identity (`arXiv:2507.14927`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lubomir Markov, *A New Generalization of the Liouville–Jacobi Identity* (`arXiv:2507.14927`, `NEW_GENERALIZED_LIOUVILLE-JACOBI_Lubomir_Markov.TEX`).

## Formalization Notes

Source: Lubomir Markov, *A New Generalization of the Liouville–Jacobi Identity* (`arXiv:2507.14927`, `NEW_GENERALIZED_LIOUVILLE-JACOBI_Lubomir_Markov.TEX`).

None.

## Source & Attribution

- **Title**: *A New Generalization of the Liouville-Jacobi Identity*
- **Author(s)**: Lubomir Markov
- **Copyright**: Copyright © 2025 Lubomir Markov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14927 (`arXiv:2507.14927v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Every formalizable definition, identity, proposition, specialization, and theorem in `arXiv:2507.14927` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on Mathlib's matrix determinant/adjugate/diagonal and interval-integral libraries together with TauCeti's matrix determinant Fréchet derivative (`TauCeti.Analysis.Calculus.FDeriv.Det.Basic`), adjugate row/column-replacement identities (`TauCeti.LinearAlgebra.Matrix.Adjugate.Basic`), and scalar linear integrating-factor solver (`TauCeti.Analysis.ODE.ScalarLinear`):

1. **Two-sided nonhomogeneous linear matrix ODE (Equation (1))**: For continuous `n × n` real matrix functions `A(t), B(t), F(t)` on an order-connected interval `J ⊆ ℝ` (covering finite intervals `[t₀, T]` and `[t₀, T)` as well as half-lines `[t₀, ∞)`) and a differentiable matrix solution `X : ℝ → Matrix n n ℝ` solving `X'(t) + A(t) X(t) + X(t) B(t) = F(t)` within `J` (`IsTwoSidedLinearMatrixSolution`, characterized via `twoSidedMatrixDiffOpWithin` on intervals with unique derivatives in `isTwoSidedLinearMatrixSolution_iff_derivWithin`), Jacobi's adjugate formula yields the pointwise scalar differential equation
   $$(\det X)'(t) = \mathrm{tr}\big(X^\#(t) F(t)\big) - \mathrm{tr}\big(A(t) + B(t)\big) \det X(t)$$
   without requiring `X(t)` to be invertible (`hasDerivWithinAt_det_twoSided`, `hasDerivAt_det_twoSided`, `derivWithin_det_add_trace_mul`, `deriv_det_add_trace_mul`).
2. **General Liouville–Jacobi Identity (Theorem 2, Equation (5))**: Integrating via an integrating factor yields, for all `t₀, t ∈ J`,
   $$\det X(t) = e^{-\int_{t_0}^t \mathrm{tr}(A(\xi) + B(\xi))\,d\xi} \left( \int_{t_0}^t \mathrm{tr}\big(X^\#(s) F(s)\big) e^{\int_{t_0}^s \mathrm{tr}(A(\xi) + B(\xi))\,d\xi}\,ds + \det X(t_0) \right)$$
   (`general_liouville_jacobi_identity`).
3. **Specializations (Theorem 1 / Equation (4), Equation (2), and Classical Liouville–Jacobi)**:
   - Setting `B = 0` and rewriting `tr(X#(s) F(s))` as the row-replacement determinant sum `D_{X,F}(s) = ∑_j det(X[x_j ← f_j](s))` (`rowReplacementDetSum_eq_trace_adjugate_mul`, `colReplacementDetSum_eq_rowReplacementDetSum`) recovers Theorem 1 (`left_nonhomogeneous_liouville_jacobi`).
   - Setting `F = 0` recovers the two-sided homogeneous generalized Liouville formula (`twoSided_homogeneous_liouville_jacobi`).
   - Setting `B = 0` and `F = 0` recovers the classical Liouville–Jacobi formula (`classical_liouville_jacobi`).
4. **Invertible Case (Theorem 3, Equations (6)–(7))**: When `IsUnit (X s)` holds for all `s ∈ J`, the logarithmic-derivative identity
   $$\frac{(\det X)'(t)}{\det X(t)} = \mathrm{tr}\big(X(t)^{-1} F(t)\big) - \mathrm{tr}\big(A(t) + B(t)\big)$$
   (`hasDerivWithinAt_det_twoSided_of_isUnit`, `derivWithin_det_div_det_of_isUnit`, `deriv_det_div_det_of_isUnit`) integrates to
   $$\det X(t) = \det X(t_0) \cdot e^{\int_{t_0}^t \mathrm{tr}(X(s)^{-1} F(s) - (A(s) + B(s)))\,ds}$$
   (`general_liouville_jacobi_invertible`).

## Module Map

- [`Papers/arxiv_2507_14927.lean`](Papers/arxiv_2507_14927/): Top-level root module importing and exporting all formalization files.
- [`Papers/arxiv_2507_14927/GeneralIdentity.lean`](Papers/arxiv_2507_14927/GeneralIdentity.lean): Differential operators `twoSidedMatrixDiffOp` and `twoSidedMatrixDiffOpWithin`, solution predicate `IsTwoSidedLinearMatrixSolution`, row-replacement determinant sum `rowReplacementDetSum`, pointwise Jacobi and logarithmic-derivative identities, Theorem 1 (`left_nonhomogeneous_liouville_jacobi`), Theorem 2 (`general_liouville_jacobi_identity`), homogeneous specializations (`twoSided_homogeneous_liouville_jacobi`, `classical_liouville_jacobi`), and Theorem 3 (`general_liouville_jacobi_invertible`).
- [`Papers/arxiv_2507_14927/Examples.lean`](Papers/arxiv_2507_14927/Examples.lean): Concrete `2 × 2` matrix ODE witnesses on `[0, ∞)` with nonzero `A`, `B`, and `F` verifying joint satisfiability of the hypotheses in invertible diagonal (`exists_joint_nonsingular_witness`), invertible non-commuting upper-triangular (`exists_joint_noncommuting_witness`), left-nonhomogeneous (`exists_left_nonhomogeneous_witness`), two-sided homogeneous non-commuting (`exists_twoSided_homogeneous_witness`), and singular (`singularWitness_satisfies_general_identity`) regimes.
- `## Formalization Notes`: Formalization formalization notes (`None.`).
