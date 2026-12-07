# An Augmented Lagrangian Preconditioner for Navier--Stokes Equations with Runge--Kutta in Time

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Santolo Leveque, Yunhui He, and Maxim Olshanskii,
*An Augmented Lagrangian Preconditioner for Navier--Stokes Equations with Runge--Kutta in Time*
(`arXiv:2506.04451v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Santolo Leveque, Yunhui He, and Maxim Olshanskii, *An Augmented Lagrangian Preconditioner for Navier--Stokes Equations with Runge--Kutta in Time* (`arXiv:2506.04451v1`), together with compiling Lean counterexamples and amended statements.

1. **Missing $A$-stability hypothesis in the $L$-stability criteria (Section 2, `arXiv:2506.04451v1`, line 84)**
   - **Source text**: Section 2 states that for an implicit Runge--Kutta method with invertible coefficient matrix $A_{\mathrm{RK}}$, if $a_{s,j} = b_j$ for $j = 1, \ldots, s$, or $a_{i,1} = b_1$ for $i = 1, \ldots, s$, then the method is $L$-stable, citing Hairer--Wanner Proposition IV.3.8.
   - **Note**: Hairer--Wanner Proposition IV.3.8 assumes $A$-stability (`ButcherTableau.IsAStable`) in addition to invertibility of $A_{\mathrm{RK}}$ and the row or column condition. Without $A$-stability, neither row nor column agreement with the weights implies $A$-stability or $L$-stability.
   - **Lean counterexamples**: [`Papers/arxiv_2506_04451/RungeKuttaDAE.lean`](Papers/arxiv_2506_04451/RungeKuttaDAE.lean) provides two consistent implicit $2$-stage tableaus with positive weights $b_i > 0$, nodes $c_i \in [0, 1]$, node consistency ($c_i = \sum_j a_{ij}$), and invertible coefficient matrix $A_{\mathrm{RK}}$:
     - *Row / stiffly accurate condition*: `Papers.arxiv_2506_04451.rowUnstableOrderTwoTableau` has $A = \bigl(\begin{smallmatrix} -3/4 & 3/4 \\ 1/2 & 1/2 \end{smallmatrix}\bigr)$, $b = (1/2, 1/2)$, and $c = (0, 1)$. It satisfies order $2$ (`IsOrderTwo`), $a_{2,j} = b_j$ (`IsStifflyAccurate`), and $\det(A) = -3/4 \ne 0$, yet $\det(I_2 - z A) = (1 + z)(1 - 3z/4)$ vanishes at $z = -1$ (`Papers.arxiv_2506_04451.exists_orderTwo_stifflyAccurate_not_isLStable`).
     - *First-column condition*: `Papers.arxiv_2506_04451.colUnstableOrderOneTableau` has $A = \bigl(\begin{smallmatrix} 1/4 & 3/4 \\ 1/4 & -1/4 \end{smallmatrix}\bigr)$, $b = (1/4, 3/4)$, and $c = (1, 0)$. It satisfies order $1$ (`IsOrderOne`), $a_{i,1} = b_1$, and $\det(A) = -1/4 \ne 0$, yet $\det(I_2 - z A) = (1 + z/2)(1 - z/2)$ vanishes at $z = -2$ (`Papers.arxiv_2506_04451.exists_orderOne_col_eq_weights_not_isLStable`).
   - **Amended statements**: `Papers.arxiv_2506_04451.isLStable_of_isAStable_of_row_eq_weights` and `Papers.arxiv_2506_04451.isLStable_of_isAStable_of_col_eq_weights` add `T.IsAStable` and prove $L$-stability.

2. **Omitted quadratic convection residual term in the Newton stage right-hand side (Section 3, `arXiv:2506.04451v1`, lines 228--233, eq. (3.7))**
   - **Source text**: Setting $L_u(\mathbf{w}) := \nu K_u + N_u(\mathbf{w}) + H_u(\mathbf{w})$, equation (3.7) writes the linearized stage momentum right-hand side as $\hat{\mathbf{f}}_{i,n} := \mathbf{f}_{i,n} - L_u(\mathbf{w}_{i,n}^{u,(k)}) \mathbf{u}_n - B^\top \mathbf{p}_n$.
   - **Note**: Expanding the left-hand side at a fixed point $\mathbf{w}_{i,n}^{u,(k)} = \mathbf{w}_{i,n}^u = \mathbf{u}_n + \Delta t \sum_{j=1}^s a_{i,j} \mathbf{Y}_{j,n}^u$ gives $L_u(\mathbf{w}_{i,n}^u)(\mathbf{w}_{i,n}^u - \mathbf{u}_n) = \nu K_u \mathbf{w}_{i,n}^u + N_u(\mathbf{w}_{i,n}^u)\mathbf{w}_{i,n}^u + H_u(\mathbf{w}_{i,n}^u)\mathbf{w}_{i,n}^u - L_u(\mathbf{w}_{i,n}^u)\mathbf{u}_n$. Because $H_u(\mathbf{w})\mathbf{w} = N_u(\mathbf{w})\mathbf{w}$, Newton linearization of the quadratic convection term contributes $+ N_u(\mathbf{w}_{i,n}^{u,(k)})\mathbf{w}_{i,n}^{u,(k)}$ to the right-hand side; omitting it doubles the convective term at fixed points.
   - **Lean counterexample**: `Papers.arxiv_2506_04451.exists_paperLinearizedRhsU_ne_discreteFixedPoint` (in [`Papers/arxiv_2506_04451/NavierStokesBenchmarks.lean`](Papers/arxiv_2506_04451/NavierStokesBenchmarks.lean)) constructs a non-degenerate inf--sup stable pair $(\Phi, \Psi)$ on the uniform $2 \times 2$ triangulation of the connected domain $(0, 1)^2$—with linearly independent homogeneous-Dirichlet velocity basis $\Phi \subset \mathbf{P}_5^2 \cap \mathcal{H}_0^1$ (`zeroOnFacetsVecSubmodule`), linearly independent zero-mean pressure basis $\Psi \subset P_1 \cap L_0^2$ (`zeroMeanScalarSubmodule`), full row rank `negDivMatrix`, and continuous $(H_0^1, L^2)$ discrete inf--sup stability—together with a Backward Euler solution $(\mathbf{Y}_u, 0)$ to `IsLinearizedNSStage` with `paperLinearizedRhsU` such that $(\mathbf{Y}_u, \mathbf{Y}_p')$ fails `IsDiscreteNSStage` for all pressure stage vectors $\mathbf{Y}_p'$.
   - **Amended statements**: `Papers.arxiv_2506_04451.newtonLinearizedRhsU` includes $+ N_u(\mathbf{w}_{i,n}^{u,(k)})\mathbf{w}_{i,n}^{u,(k)}$, and `Papers.arxiv_2506_04451.isDiscreteNSStage_iff_isLinearizedNSStage_self` proves exact fixed-point equivalence with `IsDiscreteNSStage`.

3. **Unsatisfiable invertibility assumption on $\Psi_1 \mathcal{W}^{-1} \Psi_2$ in the Sherman--Morrison--Woodbury Schur formula (Section 4, `arXiv:2506.04451v1`, lines 385--388)**
   - **Source text**: To derive $S_\gamma^{-1} = \gamma \mathcal{W}^{-1} + (\Psi_2 \Phi^{-1} \Psi_1)^{-1}$ for $S_\gamma = \Psi_2 (\Phi + \gamma \Psi_1 \mathcal{W}^{-1} \Psi_2)^{-1} \Psi_1$, Section 4 writes "Assuming that $\Psi_1 \mathcal{W}^{-1} \Psi_2$ is invertible, we can write: $S_\gamma^{-1} = \gamma \mathcal{W}^{-1} + (\Psi_2 \Phi^{-1} \Psi_1)^{-1}$."
   - **Note**: For any inf--sup stable Navier--Stokes discretization with $s \ge 1$ stages and $n_p < n_u$ (including the Taylor--Hood $\mathbf{Q}_2$--$\mathbf{Q}_1$ and Scott--Vogelius $[\mathbf{P}_4]$--$P_3^{\mathrm{disc}}$ pairs used in the paper), the matrix $\Psi_1 \mathcal{W}^{-1} \Psi_2$ is an $(s n_u) \times (s n_u)$ product factoring through an $(s n_p)$-dimensional space and is therefore always singular. Moreover, invertibility of $\Psi_1 \mathcal{W}^{-1} \Psi_2$ (and even invertibility of $\mathcal{W}$, beyond its use in forming $\mathcal{W}^{-1}$) is unnecessary for the stated inverse identity.
   - **Lean counterexample**: `Papers.arxiv_2506_04451.not_isUnit_psi1_mul_inv_mul_psi2_of_card_lt` proves $\Psi_1 \mathcal{W}^{-1} \Psi_2$ is never a unit when $s > 0$ and `Fintype.card P < Fintype.card U`, and `Papers.arxiv_2506_04451.exists_singular_psi1_mul_inv_mul_psi2_smw_witness` (in [`Papers/arxiv_2506_04451/AugmentedLagrangian.lean`](Papers/arxiv_2506_04451/AugmentedLagrangian.lean)) exhibits a $1$-stage system with $n_u = 2, n_p = 1$ where $\Psi_1 \mathcal{W}^{-1} \Psi_2$ is singular yet $\Phi$, $\Phi + \gamma \Psi_1 \mathcal{W}^{-1} \Psi_2$, $\mathcal{W}$, and $\Psi_2 \Phi^{-1} \Psi_1$ are all invertible and $S_\gamma^{-1} = \gamma \mathcal{W}^{-1} + (\Psi_2 \Phi^{-1} \Psi_1)^{-1}$ holds.
   - **Amended statements**: `Papers.arxiv_2506_04451.isUnit_alSchurComplement_of_isUnit` and `Papers.arxiv_2506_04451.alSchurComplement_inv_eq` prove invertibility of $S_\gamma$ and the exact formula $S_\gamma^{-1} = \gamma \mathcal{W}^{-1} + (\Psi_2 \Phi^{-1} \Psi_1)^{-1}$ assuming only `IsUnit Φ`, `IsUnit (alAugBlock Φ Ψ₁ Ψ₂ W γ)`, and `IsUnit (Ψ₂ * Φ⁻¹ * Ψ₁)`.

## Source & Attribution

- **Title**: *An Augmented Lagrangian Preconditioner for Navier--Stokes Equations with Runge--Kutta in Time*
- **Author(s)**: Santolo Leveque, Yunhui He, Maxim Olshanskii
- **Copyright**: Copyright © 2025 Santolo Leveque, Yunhui He, Maxim Olshanskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04451 (`arXiv:2506.04451v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, witnesses, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized content**: All mathematical definitions, equations, equivalences, spectral and GMRES termination theorems, Sherman--Morrison--Woodbury identities, weak and discrete finite element formulations, Newton linearization derivatives, consistent initial pressure Poisson solvability, Local Projection Stabilization (LPS) positive semidefiniteness, and analytical benchmark data across Sections 2--5 of `arXiv:2506.04451v1` are formalized, with three source discrepancies documented and repaired in `## Formalization Notes`.
- **Numerical benchmarks**: Empirical MATLAB, Firedrake, and Irksome solver timings, iteration counts, and error tables reported in Section 5 (Tables 1--10) are computational experiments outside formal proof; the underlying mathematical problem setups, time-step and mesh-width definitions, LPS stabilization operator, exact divergence-free test velocity and Poiseuille inflow profiles, domains, boundary conditions, and discrete error norms are formalized.

## Module Structure

| File | Paper Coverage | Main Content |
| --- | --- | --- |
| [`Papers/arxiv_2506_04451.lean`](Papers/arxiv_2506_04451/) | Umbrella | Exports all formalization modules for `arXiv:2506.04451v1` |
| [`Papers/arxiv_2506_04451/RungeKuttaDAE.lean`](Papers/arxiv_2506_04451/RungeKuttaDAE.lean) | Section 2 | Index-2 DAEs, ODE/DAE RK stages, `(Y^u, Y^p) ↔ (w^u, w^p)` equivalence, consistent initial conditions, repaired $L$-stability criteria, linear index-2 DAE witness |
| [`Papers/arxiv_2506_04451/NavierStokesFEM.lean`](Papers/arxiv_2506_04451/NavierStokesFEM.lean) | Section 3 | Navier--Stokes PDE/DAE equivalence, weak forms, Galerkin matrices, Newton derivative and coupled saddle system, weak PPE solvability |
| [`Papers/arxiv_2506_04451/NavierStokesBenchmarks.lean`](Papers/arxiv_2506_04451/NavierStokesBenchmarks.lean) | Section 5 & Witnesses | Taylor--Hood mesh/time-step bounds, LPS stabilization (`PosSemidef`), Section 5 analytical benchmarks, `(0, 1)²` non-vacuity and Newton-RHS counterexample witnesses |
| [`Papers/arxiv_2506_04451/AugmentedLagrangian.lean`](Papers/arxiv_2506_04451/AugmentedLagrangian.lean) | Section 4 | Generalized saddle-point systems, ideal block preconditioners and 2-step GMRES termination, RK-weighted AL system, sharp SMW identity and counterexample, Schur approximations, grad-div link, block Gauss--Seidel & FGMRES bridges, 2-stage DIRK witness |
