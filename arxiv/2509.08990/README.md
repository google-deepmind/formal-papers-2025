# Numerical Approximation and Bifurcation Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the Boundary

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the finite-difference analysis and one-dimensional linearized eigenvalue
theory from Shalmali Bandyopadhyay, Thomas Lewis, and Dustin Nichols, *Numerical Approximation and
Bifurcation Results for an Elliptic Problem with Superlinear Subcritical Nonlinearity on the
Boundary* (`arXiv:2509.08990v1`).

## Source & Attribution

- **Title**: *Numerical Approximation and Bifurcation Results for an Elliptic Problem with
  Superlinear Subcritical Nonlinearity on the Boundary*
- **Author(s)**: Shalmali Bandyopadhyay, Thomas Lewis, Dustin Nichols
- **Copyright**: Copyright © 2025 the authors (retained under the Creative Commons Attribution 4.0
  International license)
- **Source**: [https://arxiv.org/abs/2509.08990](https://arxiv.org/abs/2509.08990)
  (`arXiv:2509.08990v1`, staged source `3-main-arXiv.tex`, 2025-09-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without
  warranties of any kind; see Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2509_08990/`, the
  umbrella `Papers/arxiv_2509_08990.lean`, and `Papers/arxiv_2509_08990/README.md` are an
  AI-generated formalization adapted from the source preprint, translating its definitions,
  theorems, and proofs into Lean 4 and documenting two Section 2.2 statement/proof discrepancies.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal results are proved with zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Formalized**: All analytical definitions, discrete operators, admissibility theorems, positivity
  and discrete maximum principles, a priori stability bounds, coupled-system discrete formulations
  and extensions, 1D algebraic residual systems, benchmark nonlinearities, and 1D linearized
  principal eigenvalue analyses for both the single equation and the coupled system (Sections 1,
  2.1, 2.2, 3.1, 3.2, 4.1, and 4.2, plus formal verification of the benchmark nonlinearities from
  Sections 3.3 and 4.3).
- **Outside formal scope**: The MATLAB `fsolve` continuation plots and numerical bifurcation
  diagrams reported in Sections 3.3 and 4.3, together with cited external PDE bifurcation theorems
  from companion papers discussed in Sections 1, 3.4, and 4.4.

## Section-to-Module Map

| Paper section / item | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 2.1: $N$-rectangle grid, difference operators, $\nabla_h^*$, $\Delta_h$ | `Papers.arxiv_2509_08990.Grid` | `RectGrid`, `RectGrid.IsInterior`, `RectGrid.IsSmoothBoundary`, `RectGrid.IsActive`, `RectGrid.fwdDiff`, `RectGrid.bwdDiff`, `RectGrid.centDiff`, `RectGrid.secondDiff`, `RectGrid.laplacian`, `RectGrid.normalDeriv`, `unitIntervalGrid` |
| Section 1 (`\mathrm{(H)}_\infty`), Section 2.2 (`\eqref{d_sol_single}`, `\eqref{f_tilde}`, `\eqref{d_sol_single_tilde}`, `\eqref{a_priori_bound}`), Section 4 (`\eqref{d_sol}`) | `Papers.arxiv_2509_08990.Problem` | `IsSingleFDSolution`, `cutoffFun`, `IsModifiedSingleFDSolution`, `superBoundM`, `superSol`, `subSol`, `orderBox`, `SatisfiesGrowthInfty`, `exists_apriori_const_of_satisfiesGrowthInfty`, `IsCoupledFDSolution`, `IsModifiedCoupledFDSolution` |
| Section 2.2 Lemma 2.1 and Section 4 coupled admissibility | `Papers.arxiv_2509_08990.Admissibility` | `fdMatrix`, `fdMatrix_isZMatrix`, `fdMatrix_isMonotone`, `fdMatrix_isNonsingularMMatrix`, `fixedPointMap`, `exists_nonneg_isModifiedSingleFDSolution`, `exists_nonneg_isModifiedCoupledFDSolution` |
| Section 2.2 Lemma 2.2, Lemma 2.3, Remark 2.1, Theorem 2.1, Corollary 2.1, Section 4 coupled extensions | `Papers.arxiv_2509_08990.Qualitative` | `pos_of_isModifiedSingleFDSolution`, `exists_isSmoothBoundary_isMax_of_isModifiedSingleFDSolution`, `pos_of_isSingleFDSolution_of_exists_pos`, `le_apriori_const_of_isSingleFDSolution`, `cor_stability`, `pos_of_isModifiedCoupledFDSolution` |
| Section 3.1: 1D linearized single-equation Steklov eigenvalue analysis (`\eqref{solve_for_lambda1}`, `\eqref{lambda1_single}`, `\eqref{single_eigenfunction}`) | `Papers.arxiv_2509_08990.SingleEigenvalue` | `IsSingleEigenpair`, `steklovEig1D`, `singlePrincipalEig`, `exists_isNontrivialSingleEigenpair_iff_quad`, `isLeast_singlePrincipalEig`, `singleEigenfun`, `singleEigenfun_pos_on_Icc` |
| Section 4.1: 1D linearized coupled-system eigenvalue analysis (`\eqref{system_lambda1}`, `\eqref{system_mu1}`, `\eqref{system_phi}`, `\eqref{system_psi}`) | `Papers.arxiv_2509_08990.SystemEigenvalue` | `IsSystemEigenpair`, `systemCharPoly`, `systemPrincipalEig`, `systemCritPoint`, `exists_pos_root_systemCharPoly_lt_critPoint`, `isLeast_systemPrincipalEig`, `systemPhi_pos_on_Icc`, `systemPsi_pos_on_Icc` |
| Sections 3.2, 3.3, 4.2, 4.3: 1D algebraic residual systems $F : \mathbb{R}^M \to \mathbb{R}^M$ and $F : \mathbb{R}^{2M} \to \mathbb{R}^{2M}$ and benchmark nonlinearities | `Papers.arxiv_2509_08990.Discretization1D` | `singleResidual1D`, `singleResidual1D_eq_zero_iff_isSingleFDSolution`, `singleResidual1D_discrete_convex`, `coupledResidual1D`, `coupledResidual1D_eq_zero_iff_isCoupledFDSolution`, `satisfiesGrowthInfty_cubic_benchmark` |
| Intended-domain instantiations, diagonal symmetrization, and Section 2.2 counterexamples | `Papers.arxiv_2509_08990.Witnesses` | `nonuniformRectGrid2D`, `exists_positive_modified_solution_cubic_1D`, `exists_positive_modified_solution_2D`, `exists_positive_modified_coupled_solution_2D`, `exists_apriori_and_cor_stability_cubic_1D`, `exists_pos_isSingleFDSolution_and_singleResidual1D`, `exists_pos_isCoupledFDSolution_and_coupledResidual1D`, `counterexample_cutoff_hMin_vs_hMax`, `fdMatrix_not_isSymm_unitIntervalGrid`, `diagonal_symmRowScale_mul_fdMatrix_isSymm` |
| Paper umbrella | `Papers.arxiv_2509_08990` | Re-exports all eight modules above |

## Formalization Notes

Two minor discrepancies in Section 2.2 of `arXiv:2509.08990v1` (`3-main-arXiv.tex`) are documented
with compiling Lean counterexamples and repaired conditions, and all stated theorems hold under the
repaired parameter condition:

1. **Cutoff parameter inequality on non-uniform rectangular grids**
   (`3-main-arXiv.tex:227-235, 306-309, 369-372, 400`, `arXiv:2509.08990v1`):
   On line 227, the cutoff parameters are chosen as $\rho, K > 0$ with $\rho < K / h_*$ (where
   $h_* = \min_i h_i$), while `\eqref{f_tilde}` defines
   $\widetilde{f} : [0, \infty) \to [\rho / \lambda, K / (\lambda h^*)]$ (where
   $h^* = \max_i h_i$). On a non-uniform rectangular grid with $h_* < h^*$, choosing
   $K / h^* < \rho < K / h_*$ makes the stated codomain $[\rho / \lambda, K / (\lambda h^*)]$ empty
   and violates the bounds $\lambda \widetilde{f}(v_h) \le K / h^*$ and
   $\lambda \widetilde{f}(0) \ge \rho$ used in the proofs of Lemma 2.1
   and Lemma 2.2.
   - **Lean counterexample**: `Papers.arxiv_2509_08990.counterexample_cutoff_hMin_vs_hMax`
     (`Papers/arxiv_2509_08990/Witnesses.lean`) on `nonuniformRectGrid2D` ($(0, 1) \times (0, 2)$
     with $m_1 = m_2 = 4$, $h_* = 1/3$, $h^* = 2/3$, $\lambda = 1$, $K = 2$, $\rho = 4$, and
     $f_1(s) = s^2$, $f_2(s) = 4 + s^2$ satisfying $\mathrm{(H)}_\infty$ for $N = 2$).
   - **Repaired condition**: Requiring $0 \le \rho \le K / h^*$ (or $0 < \rho \le K / h^*$ when strict
     positivity is desired; on uniform grids $h_* = h^*$, this coincides with $\rho \le K / h_*$)
     makes $[\rho / \lambda, K / (\lambda h^*)]$ nonempty and restores all bounds and proofs in
     `Papers.arxiv_2509_08990.exists_nonneg_isModifiedSingleFDSolution` (`Admissibility.lean`) and
     `Papers.arxiv_2509_08990.pos_of_isModifiedSingleFDSolution` (`Qualitative.lean`).

2. **Symmetry of the unscaled linear system matrix $A$**
   (`3-main-arXiv.tex:342`, proof of Lemma 2.1 `\label{thm:admissibile}`, `arXiv:2509.08990v1`):
   The proof describes the active-node matrix $A$ as a "symmetric Z-matrix", whereas for an
   interior node $p$ adjacent to a smooth boundary node $q$ along coordinate $i$, the interior row
   carries off-diagonal entry $A_{p,q} = -1 / h_i^2$ while the unscaled boundary row carries
   $A_{q,p} = -1 / h_i$, so $A$ is asymmetric whenever $h_i \ne 1$.
   - **Lean counterexample**: `Papers.arxiv_2509_08990.fdMatrix_not_isSymm_unitIntervalGrid`
     (`Papers/arxiv_2509_08990/Witnesses.lean`) proves that `fdMatrix (unitIntervalGrid m hm)` is
     not symmetric for every $m \ge 4$.
   - **Repaired formulation**: The statement of Lemma 2.1 remains fully valid: $A$ is proved to be
     a nonsingular monotone M-matrix directly without symmetry via a discrete minimum argument
     (`fdMatrix_isNonsingularMMatrix`, `fdMatrix_isMonotone` in `Admissibility.lean`), and
     multiplying each smooth boundary row on face $i$ by $1 / h_i$ produces a symmetric matrix
     `Matrix.diagonal (symmRowScale G) * fdMatrix G` (`diagonal_symmRowScale_mul_fdMatrix_isSymm`
     in `Witnesses.lean`).

3. **Minor intermediate expression slips (statements unaffected)**:
   - In the proof of Lemma 2.2 (`3-main-arXiv.tex:402`), the lower-face normal derivative inequality
     is written with $\delta^+_{x_i, h_i} u_h(x_\alpha) > 0$ rather than
     $-\delta^+_{x_i, h_i} u_h(x_\alpha) > 0$; the deduced inequality
     $u_h(x_{\alpha + e_i}) < u_h(x_\alpha) = 0$ and the lemma statement hold verbatim
     (`Qualitative.lean`).
   - In Section 4.1 (`3-main-arXiv.tex:888, 940-944`), the evaluation of $h(\lambda_*)$ includes an
     extraneous leading factor of `2` before simplification to $4 - 4/\tanh^2(1)$, and the upper
     bound on $(\tanh(1)/(2 - \tanh(1)))^2 + 1$ is stated as `1` instead of `2` (while the strict
     chain $\mathrm{LHS} < 2 < \mathrm{RHS}$ remains true); both steps are proved cleanly in
     `systemCharPoly_at_testPoint_eq` and `systemCharPoly_at_auxRoot_neg` (`SystemEigenvalue.lean`).
