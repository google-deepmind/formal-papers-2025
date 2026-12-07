# The Preservation of Nonnegativity of Solutions of a Parabolic System with the Cubed Laplacian

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2509.19520v1` by Messoud Efendiev and Vitali Vougalter.

## Source & Attribution

- **Title**: *The preservation of nonnegativity of solutions of a parabolic system with the cubed Laplacian*
- **Authors**: Messoud Efendiev, Vitali Vougalter
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the authors under the CC0 1.0 Universal Public Domain Dedication (no separate copyright notice is supplied in the source `.tex`; preprint date 2025-09-23).
- **Source**: https://arxiv.org/abs/2509.19520 (`arXiv:2509.19520v1`, `math.AP`, 2025-09-23)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — canonical URL https://creativecommons.org/publicdomain/zero/1.0/, legal code https://creativecommons.org/publicdomain/zero/1.0/legalcode
- **Disclaimer of Warranties**: The source work is provided on an "as-is" basis, without warranties or conditions of any kind, as set forth in Section 4(b) of the CC0 1.0 Universal legal code (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2509_19520.lean` and `Papers/arxiv_2509_19520/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from `arXiv:2509.19520v1`. No endorsement by or affiliation with the original authors is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, theorems, remarks, and proof steps of `arXiv:2509.19520v1` under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no custom axioms or conditional hypotheses.

For spatial dimension $d \ge 1$ (`[NeZero d]`) on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) and state space $\mathbb{R}^N$ (`EuclideanSpace ℝ (Fin N)`), the paper studies the constant-coefficient parabolic reaction-convection-diffusion system
$$
  \frac{\partial u}{\partial t}
    = A \Delta^3 u + \sum_{i=1}^d \Gamma^i \frac{\partial u}{\partial x_i} - F(u),
  \qquad x \in \mathbb{R}^d,\; t \in [0, \infty),
$$
where $A, \Gamma^1, \dots, \Gamma^d \in M_N(\mathbb{R})$ (`Matrix (Fin N) (Fin N) ℝ`), $\Delta^3$ is the three-fold iterated Euclidean Laplacian (`InnerProductSpace.iteratedLaplacian 3`), $\partial_{x_i}$ is the $i$-th coordinate partial derivative (`TauCeti.coordinateDeriv [i]`), and $F \in C^1(\mathbb{R}^N, \mathbb{R}^N)$ (`ContDiff ℝ 1 F`).

Assuming that the off-diagonal entries of $A$ are nonnegative (`A.IsMetzler`, $a_{k,j} \ge 0$ for $k \ne j$), Theorem 1 establishes that a necessary condition for the system to preserve componentwise nonnegativity of evolutionary solutions originating from nonnegative $L^2(\mathbb{R}^d, \mathbb{R}^N)$ initial data is:
1. $A$ is diagonal (`A.IsDiag`),
2. every convection matrix $\Gamma^i$ ($1 \le i \le d$) is diagonal (`(Γ i).IsDiag`), and
3. $F$ is quasi-nonpositive (`Papers.arxiv_2509_19520.IsQuasiNonpos F`), i.e., $F_k(s_1, \dots, s_{k-1}, 0, s_{k+1}, \dots, s_N) \le 0$ whenever $s_l \ge 0$ for all $l \ne k$.

Both $L^2(\mathbb{R}^d, \mathbb{R}^N)$-differentiable trajectories (`Papers.arxiv_2509_19520.IsL2CubedLaplacianSolution` on Mathlib's `MeasureTheory.Lp`) and pointwise classical trajectories (`Papers.arxiv_2509_19520.IsClassicalCubedLaplacianSolution`) are formalized across $C_c^\infty(\mathbb{R}^d, \mathbb{R}^N)$, sixth-order Sobolev $C^6 \cap H^6$, and $C^6 \cap L^2$ initial-data formulations, accompanied by concrete multi-dimensional coupled witnesses and sixth-order counterexamples to the scalar maximum principle.

## Section-to-Module Mapping

| Source section / item (`bioc.tex`) | Module | Principal Lean declarations |
|:--- |:--- |:--- |
| §1 Equations (1.1)–(1.4), (1.6) | `Papers/arxiv_2509_19520/Defs.lean` | `Papers.arxiv_2509_19520.inner_lp_scalar_eq_integral`, `Papers.arxiv_2509_19520.inner_lp_euclidean_eq_sum`, `Papers.arxiv_2509_19520.norm_sq_lp_euclidean_eq_sum`, `Papers.arxiv_2509_19520.cubedLaplacianRHS`, `Papers.arxiv_2509_19520.cubedLaplacianRHS_coord_apply`, `Papers.arxiv_2509_19520.IsQuasiNonpos`, `Papers.arxiv_2509_19520.IsL2CubedLaplacianSolution`, `Papers.arxiv_2509_19520.IsClassicalCubedLaplacianSolution` |
| §2 Equations (2.9)–(2.11) (localization & bump test functions) and §1 (failure of the scalar maximum principle for $\Delta^3$) | `Papers/arxiv_2509_19520/TestFunctions.lean` | `Papers.arxiv_2509_19520.nonneg_of_ae_nonneg_of_continuous`, `Papers.arxiv_2509_19520.ae_nonneg_of_forall_integral_mul_compactSupport_nonneg`, `Papers.arxiv_2509_19520.ae_nonneg_of_forall_memLp_integral_mul_nonneg`, `Papers.arxiv_2509_19520.nonneg_of_forall_memLp_integral_mul_nonneg`, `Papers.arxiv_2509_19520.exists_cubedLaplacian_exp_bump`, `Papers.arxiv_2509_19520.exists_convection_exp_bump`, `Papers.arxiv_2509_19520.exists_plateau_bump`, `Papers.arxiv_2509_19520.exists_sixthOrder_neg_laplacian_bump` |
| §1 Theorem 1, Eqs. (1.5)–(1.6), & §2 Proof of Theorem 1, Eqs. (2.7)–(2.11) | `Papers/arxiv_2509_19520/MainTheorem.lean` | `Papers.arxiv_2509_19520.tendsto_inner_div_of_hasDerivWithinAt_zero`, `Papers.arxiv_2509_19520.inner_rhs_nonneg_of_isL2CubedLaplacianSolution_orthogonal`, `Papers.arxiv_2509_19520.boundaryFaceProfile`, `Papers.arxiv_2509_19520.offDiagBoundaryExpr`, `Papers.arxiv_2509_19520.ae_nonneg_scaled_offDiagBoundaryExpr`, `Papers.arxiv_2509_19520.nonnegativity_preservation_necessary_l2`, `Papers.arxiv_2509_19520.nonnegativity_preservation_necessary_of_contDiff_memLp_l2`, `Papers.arxiv_2509_19520.nonnegativity_preservation_necessary_classical`, `Papers.arxiv_2509_19520.nonnegativity_preservation_necessary_of_contDiff_memLp_classical` |
| §1 Remark 1 (linear interaction $F(u) = L u$) & Remark 2 (spatially homogeneous ODE $u'(t) = -F(u(t))$) | `Papers/arxiv_2509_19520/ODEComparison.lean` | `Papers.arxiv_2509_19520.isQuasiNonpos_toEuclideanLin_iff_offDiag_nonpos`, `Papers.arxiv_2509_19520.isQuasiNonpos_toEuclideanLin_iff`, `Papers.arxiv_2509_19520.IsHomogeneousODESolution`, `Papers.arxiv_2509_19520.isClassicalCubedLaplacianSolution_const_of_isHomogeneousODESolution`, `Papers.arxiv_2509_19520.isQuasiNonpos_of_homogeneousODE_nonneg`, `Papers.arxiv_2509_19520.mem_nonnegOrthant_of_isHomogeneousODESolution` |
| §1 System (1.1)–(1.2) & Theorem 1, Eqs. (1.5)–(1.6) (coupled multi-dimensional convection-reaction model & joint non-vacuity witnesses) | `Papers/arxiv_2509_19520/CoupledWitness.lean` | `Papers.arxiv_2509_19520.coupledReactionMatrix`, `Papers.arxiv_2509_19520.unitConvectionMatrices`, `Papers.arxiv_2509_19520.coupledConvectionReactionSol`, `Papers.arxiv_2509_19520.isClassicalCubedLaplacianSolution_coupledConvectionReactionSol`, `Papers.arxiv_2509_19520.isL2CubedLaplacianSolution_coupledConvectionReactionSol_of_sobolev`, `Papers.arxiv_2509_19520.isL2CubedLaplacianSolution_coupledConvectionReactionSol`, `Papers.arxiv_2509_19520.exists_nontrivial_coupled_nonneg_system` |
| §1–§2 Boundary-face converse ($A + A^T > 0$) and sixth-order failure of the scalar maximum principle | `Papers/arxiv_2509_19520/Examples.lean` | `Papers.arxiv_2509_19520.cubedLaplacianRHS_boundary_nonneg_of_isDiag`, `Papers.arxiv_2509_19520.integral_cubedLaplacianRHS_boundary_nonneg_of_isDiag`, `Papers.arxiv_2509_19520.exists_strictParabolic_boundary_converse_system`, `Papers.arxiv_2509_19520.exists_nonneg_bump_cubedLaplacianRHS_neg_of_diag_pos`, `Papers.arxiv_2509_19520.not_forall_classical_nonneg_of_diag_pos` |
| Paper umbrella | `Papers/arxiv_2509_19520.lean` | Re-exports all modules above |

## Formalization Notes

No mathematical errors were found in the source paper (`arXiv:2509.19520v1`). The following implicit conventions and minor presentation details in `bioc.tex` are made explicit in the Lean formalization:

1. **Positive spatial dimension ($d \ge 1$)**: In `bioc.tex`, $d \in \mathbb{N}$ follows the $1$-indexed convention $1 \le i \le d$. Since Lean's `ℕ` includes `0`, positive spatial dimension is explicitly recorded via `[NeZero d]` in Theorem 1 and its corollaries.
2. **Real-valued $L^2$ inner product**: Equation (1.3) in `bioc.tex` is written with complex conjugation $\int_{\mathbb{R}^d} f(x)\,\bar{g}(x)\,dx$, whereas $A, \Gamma^i, F$, and $u$ are real-valued; accordingly, the formalization uses the standard real inner product on $L^2(\mathbb{R}^d, \mathbb{R}^N)$.
3. **Explicit solution regularity**: `bioc.tex` leaves spatial regularity and time differentiability on $[0, \infty)$ implicit in the statement of Theorem 1 ($u_0 \in L^2(\mathbb{R}^d, \mathbb{R}^N)$). The predicates `Papers.arxiv_2509_19520.IsL2CubedLaplacianSolution` and `Papers.arxiv_2509_19520.IsClassicalCubedLaplacianSolution` make spatial $C^6$ regularity and $L^2$ / pointwise time differentiability explicit, and Theorem 1 is proved across $C_c^\infty$, $C^6 \cap H^6$, and $C^6 \cap L^2$ initial-data classes.
4. **Omission of the auxiliary well-posedness remark $A + A^* > 0$ in Theorem 1**: Section 1 of `bioc.tex` mentions $A + A^* > 0$ for global well-posedness, which is not used in the necessity proof of Theorem 1. The Lean statement omits this unnecessary assumption in Theorem 1 while separately formalizing the boundary-face positivity converse for $A = I_2$ ($A + A^T = 2I_2 > 0$) in `Papers/arxiv_2509_19520/Examples.lean`.
