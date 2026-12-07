# An Inexact General Descent Method with Applications in Differential Equation-Constrained Optimization (`arXiv:2510.17581v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:2510.17581v1` (`sn-article.tex` and included files in `sections/`).

---

### 1. Penalty Term and Reduced/Full-Space Objectives in Case Study 1

- **Source location**: Section 3.1 (`sections/study_cases.tex`, lines 58–67 of `arXiv:2510.17581v1`), reduced-objective display.
- **Source text**: The reduced-objective equation in Section 3.1 prints
  $$\widetilde{F}(\mathbf{z}) = \sum_{k \in S} [u_k(\mathbf{z}) - u_k^*]^2 + \alpha [u_0(\mathbf{z}) - 1]^2,$$
  and line 66 defines the full-space objective without the penalty term as
  $$F(\mathbf{z}, \mathbf{y}) = \sum_{k \in S} [y_k - u_k^*]^2,$$
  while the accompanying prose (line 67) states that *"the last term [in the reduced-objective equation], weighted by the parameter $\alpha > 0$, penalizes deviations of $u_0(\mathbf{z})$, the leading coefficient, from unity"*.
- **Note**: In the ODE boundary-value problem of Section 3.1, $u_0(\mathbf{z}) = u(0) = z_6$ is the left Dirichlet boundary value of the discretized state vector $\mathbf{u}(\mathbf{z})$, whereas the leading coefficient of $u''$ is $z_0$. Evaluating the literal expression in the reduced-objective equation therefore penalizes $z_6 - 1$ rather than $z_0 - 1$, and differs from both $F(\mathbf{z}, \mathbf{u}(\mathbf{z}))$ (without penalty) and the intended reduced objective $\sum_{k \in S} [u_k(\mathbf{z}) - u_k^*]^2 + \alpha [z_0 - 1]^2$.
- **Lean counterexample**: `Papers.arxiv_2510_17581.exists_odeReducedObjRaw_ne_odeFullObjRaw` (`CaseStudies.lean`) constructs an instance satisfying all standing and local hypotheses of Case Study 1 ($M = 1$, $S = \{1\}$, $u^* = 0$, $\alpha = 1$, and $\mathbf{z} = (3, 1, -1, 0, 0, 0, 0, 0)$ with $z_0, z_1 \neq 0$, $z_0 \geq |z_1|/(2(M+1))$, $z_2 < 0$, $\alpha > 0$) for which `odeReducedObjRaw ≠ odeFullObjRaw M S uRef z (odeExactState M z)` and `odeReducedObjRaw ≠ odeReducedObj`.
- **Amended formalization**: `odeFullObj` and `odeReducedObj` (`CaseStudies.lean`) penalize `(z 0 - 1) ^ 2` consistently in both formulations (`odeReducedObj_eq_odeFullObj`).

---

### 2. Omitted Direction Constant `c₂'` and Zero-Smoothness Guard in the Proof of Lemma 4.4

- **Source location**: Section 4.3.2 (`sections/conv_theory.tex`, proof of Lemma 4.4, lines 328–358 of `arXiv:2510.17581v1`).
- **Source text**: Line 333 selects a tail threshold $\epsilon^2 / (18 L)$, dividing by $L$ without requiring $L > 0$, and line 351 bounds
  $$L \sum_{k=m}^{n_j - 1} \|\mathbf{z}_{k+1} - \mathbf{z}_k\|_2 = L \sum_{k=m}^{n_j - 1} t_k \|\overline{\nabla}\widetilde{F}(\mathbf{z}_k)\|_2$$
  followed by the subsequent gradient-difference bound omitting the general-direction constant $c_2'$ from the second general-descent-direction condition $\|\mathbf{s}_k\|_2 \leq c_2' \|\overline{\nabla}\widetilde{F}(\mathbf{z}_k)\|_2$ (Section 4.2).
- **Note**: Because the second general-descent-direction condition only bounds $\|\mathbf{s}_k\|_2 \leq c_2' \|\overline{\nabla}\widetilde{F}(\mathbf{z}_k)\|_2$, one has $\|\mathbf{z}_{k+1} - \mathbf{z}_k\|_2 \leq c_2' t_k \|\overline{\nabla}\widetilde{F}(\mathbf{z}_k)\|_2$; omitting $c_2'$ fails whenever $c_2' > 1$. In addition, $L$-smoothness holds with $L = 0$ for affine objectives, making $1/(18L)$ undefined at $L = 0$.
- **Lean counterexample**: `Papers.arxiv_2510_17581.igdm_isl_step_omission_witness` (`ConvergenceWitnesses.lean`) exhibits $f(x) = x^2 / 2$ ($L = 1$), $z_k = (1/2)^k$, $g_k = z_k$, $s_k = -2 g_k$ ($c_1' = c_2' = 2$), $t_k = 1/4$, and $\delta_k = 0$: every hypothesis of Lemma 4.4 holds, yet $L \|z_1 - z_0\|_2 = 1/2 > 1/4 = L t_0 \|g_0\|_2$, whereas the step inequality retaining $c_2'$ ($L \|z_1 - z_0\|_2 \leq L c_2' t_0 \|g_0\|_2$) holds.
- **Amended formalization**: The statement of Lemma 4.4 holds verbatim for all $L \geq 0$ and $c_2' > 0$. `igdm_oscillatory_tendsto_zero` and `igdm_oscillatory_tendsto_zero_of_liminf` (`DiminishingSteps.lean`) carry $c_2'$ explicitly through the telescoping bound and replace $L$ in the tail threshold with $\max(L, 1)$, proving `Tendsto g atTop (𝓝 0)` using $\epsilon^2 / (18 c_2' \max(L, 1))$.

---

### 3. Initial State-Residual Threshold for Finite Termination of Algorithm 2 (AISARA)

- **Source location**: Section 5 (`sections/adjoint.tex`, prose preceding Algorithm 2, line 37 of `arXiv:2510.17581v1`).
- **Source text**: Line 37 asserts that the test-and-tighten procedure *"terminates whenever the exact gradient is not null, ensuring that both [state and adjoint residual] bounds are satisfied simultaneously for [the adaptive tolerance definitions]"*.
- **Note**: When the initial outer state tolerance $\tau_{\mathcal{R},k}$ is coarse enough that $\|\nabla \widetilde{F}(\mathbf{z}_k)\|_2 \leq C' \tau_{\mathcal{R},k}$, the inexact gradient $\overline{\nabla}\widetilde{F}(\mathbf{z}_k)$ evaluated at an approximate state satisfying $\|R(\mathbf{z}_k, \overline{\mathbf{u}})\|_2 \leq \tau_{\mathcal{R},k}$ can remain small (or vanish) regardless of how tightly the inner adjoint loop solves for $\overline{\boldsymbol{\psi}}_k$. Under that condition, the inner exit criterion $\|R_\psi\| \leq \gamma_2 \|\overline{\nabla}\widetilde{F}(\mathbf{z}_k)\|_2$ need never hold at any finite iteration $j$.
- **Lean counterexample**: `Papers.arxiv_2510_17581.aisara_inner_loop_nontermination_witness` (`DECOAdjoint.lean`) gives an explicit affine DECO problem ($m = n = 1$, $R(z, y) = y - z$, $F(z, y) = y^2 / 2$, $L = 1$, $z = 1$, $\nabla \widetilde{F}(1) = 1 \neq 0$, $\beta = 1/2 < 1/\sqrt{2}$, coarse approximate state $\overline{u} = 0$ with $\|R(1, 0)\| = 1 \leq \tau_R = 2$, $C' = C'' = 1$, $\gamma_2 = 1/4 \leq \beta/(2 C'')$, $\tau_{\psi,j} = (1/40)^j$, $\overline{\psi}_j = \tau_{\psi,j}$) satisfying every smoothness, tolerance-scaling, residual, and geometric-update invariant of the inner loop while $\|R_\psi(\overline{\psi}_j; z, \overline{u})\| = \tau_{\psi,j} > \gamma_2 \|\overline{\nabla}\widetilde{F}(\mathbf{z}_k)\|_2 = \tau_{\psi,j}/4$ for all $j \in \mathbb{N}_0$.
- **Amended formalization**: `aisara_inner_loop_terminates` and `aisara_outer_loop_terminates` (`DECOAdjoint.lean`) prove finite termination of both the inner adjoint loop and the nested outer loop under the sharp initial state-accuracy condition $C' \tau_{\mathcal{R},k}^{(0)} < \|\nabla \widetilde{F}(\mathbf{z}_k)\|_2$.

## Source & Attribution

- **Title**: *An Inexact General Descent Method with Applications in Differential Equation-Constrained Optimization*
- **Author(s)**: Humberto Gimenes Macedo, Luís Felipe Bueno
- **Copyright**: Copyright © 2025 Humberto Gimenes Macedo, Luís Felipe Bueno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17581 (`arXiv:2510.17581v1`, `math.OC`, 2025-10-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical theory, discrete-adjoint error bounds, finite-difference case studies, and descent algorithms of Macedo and Bueno (`arXiv:2510.17581v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproven hypotheses.

- **Exact formalized version**: `arXiv:2510.17581v1` (`sn-article.tex` and included `sections/*.tex` strictly before `\end{document}`).
- **Included**: Sections 2–5 (`problem_formulation.tex`, `study_cases.tex`, `conv_theory.tex`, `adjoint.tex`) and the mathematical/algorithmic components of Section 6 (`numerical_results.tex`), together with concrete intended-domain non-vacuity and sharpness witnesses, all proved inside `namespace Papers.arxiv_2510_17581`.
- **Omitted non-mathematical material**: Empirical C++ wall-clock timings, SOR/ADI/GMRES iteration counts, and runtime-reduction plots from Section 6 (`figures/*.pdf`) are excluded as non-mathematical empirical telemetry; the exact algorithmic recursions (IGD, undamped/Powell-damped IBFGS), end-to-end convergence theorems, and parameter admissibility checks (`cs1_experiment_admissible`, `cs2_experiment_admissible`) are formalized.
- **Statement and proof repairs**: Three localized source discrepancies identified during formalization (the ODE penalty in Section 3.1, the step-difference factor `c₂'` in the proof of Lemma 4.4, and the initial state-residual condition for Algorithm 2 (AISARA) inner-loop termination) are recorded with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 2 (`sections/problem_formulation.tex`): SAND/NAND formulations, discrete adjoint, optimality | [`CalculusBridge.lean`](Papers/arxiv_2510_17581/CalculusBridge.lean) | `decoGrad`, `decoJacobian`, `decoReducedObj`, `decoAdjResidual`, `decoExactAdjoint`, `decoInexactGrad`, `decoGrad_reducedObj_eq`, `decoInexactGrad_eq_zero_of_isLocalMin`, `deco_nand_iff_sand_of_unique` |
| Section 3 (`sections/study_cases.tex`): Affine state systems | [`DECOAdjoint.lean`](Papers/arxiv_2510_17581/DECOAdjoint.lean) | `decoAffineResidual`, `decoExactState`, `existsUnique_decoAffineResidual_eq_zero`, `norm_sub_decoExactState_le`, `differentiableAt_decoExactState`, `hasFDerivAt_decoReducedObj_affine` |
| Section 3.1: Second-order ODE BVP, Levy–Desplanques invertibility, penalty objective | [`CaseStudies.lean`](Papers/arxiv_2510_17581/CaseStudies.lean) | `odeStateMatrix`, `odeRhs`, `odeExactState`, `odeStateMatrix_isStrictlyRowDiagDominant`, `odeStateMatrix_isUnit`, `existsUnique_odeStateResidual_eq_zero`, `differentiableAt_odeExactState`, `odeFullObj`, `odeReducedObj`, `exists_odeReducedObjRaw_ne_odeFullObjRaw` |
| Section 3.2: 2D Laplace BVP, negative-definite interior block, nonsingularity | [`LaplaceStudy.lean`](Papers/arxiv_2510_17581/LaplaceStudy.lean) | `laplaceBoundaryPoly`, `laplaceStateMatrix`, `laplaceStateMatrixFlat`, `laplaceSplitEquiv`, `submatrix_laplaceSplitEquiv_laplaceStateMatrix`, `posDef_kroneckerSum_poissonTridiag`, `negDef_neg_kroneckerSum_poissonTridiag`, `laplaceStateMatrix_isUnit`, `existsUnique_laplaceExactState_eq_zero`, `differentiableAt_laplaceReducedObj` |
| Sections 4.1–4.3.1 (`sections/conv_theory.tex`): Inexact quadratic bound, IGDM, bounded step convergence | [`Convergence.lean`](Papers/arxiv_2510_17581/Convergence.lean) | `inexact_apply_le_add_inner_add_div_norm_sq`, `IsGeneralDescentDir`, `inexact_descent_lemma`, `igdmDiscr`, `igdmStepLower`, `igdmStepUpper`, `inexact_descent_monotone_step`, `igdm_bounded_step_convergence` |
| Sections 4.3.2 & 4.4 (`sections/conv_theory.tex`): Oscillatory lemma, diminishing steps, SPD directions | [`DiminishingSteps.lean`](Papers/arxiv_2510_17581/DiminishingSteps.lean) | `igdm_oscillatory_tendsto_zero`, `igdm_diminishing_step_convergence`, `isGeneralDescentDir_of_isSymm_eigenvalues_mem_Icc`, `isGeneralDescentDir_of_inv_isSymm_eigenvalues_mem_Icc` |
| Section 4–5 non-vacuity & sharpness witnesses | [`ConvergenceWitnesses.lean`](Papers/arxiv_2510_17581/ConvergenceWitnesses.lean) | `igdm_bounded_real_witness`, `igdm_not_monotone_of_step_gt_upper`, `igdm_not_monotone_of_large_beta`, `igdm_diminishing_not_tendsto_of_summable_steps`, `igdm_isl_step_omission_witness`, `deco_igdm_bounded_witness_fin_two`, `igdm_diminishing_witness_fin_two`, `sk_dir_primal_witness_fin_two`, `aisara_termination_witness_fin_two` |
| Section 5 (`sections/adjoint.tex`): Adjoint error bounds, AISARA soundness & loop termination | [`DECOAdjoint.lean`](Papers/arxiv_2510_17581/DECOAdjoint.lean) | `decoInexactGrad_sub_grad_norm_le`, `decoInexactGrad_sub_grad_norm_le_on`, `decoInexactGrad_rel_err_le_of_tol`, `aisara_sound`, `aisara_affine_sound`, `aisara_inner_loop_terminates`, `aisara_outer_loop_terminates`, `aisara_inner_loop_nontermination_witness`, `deco_quadratic_witness_fin_two` |
| Section 6 (`sections/numerical_results.tex`): IGD, Powell-damped IBFGS, end-to-end DECO convergence, case-study parameters | [`Methods.lean`](Papers/arxiv_2510_17581/Methods.lean), [`CaseStudies.lean`](Papers/arxiv_2510_17581/CaseStudies.lean), [`LaplaceStudy.lean`](Papers/arxiv_2510_17581/LaplaceStudy.lean) | `igdDir`, `igd_bounded_step_convergence`, `igd_diminishing_step_convergence`, `deco_aisara_igd_convergence`, `ibfgsInvMatrix`, `ibfgsDampedHessian`, `ibfgsDampedInvMatrix`, `ibfgsDampedInvMatrix_eq_inv`, `posDef_ibfgsDampedInvMatrix`, `ibfgsDir`, `ibfgs_bounded_step_convergence`, `ibfgs_diminishing_step_convergence`, `deco_aisara_ibfgs_convergence`, `ibfgs_powell_bounded_witness_fin_two`, `cs1_experiment_admissible`, `cs2_experiment_admissible` |

## Upstream Mathematical Carriers

All definitions and theorems are stated on canonical types shared across the repository:

- `TauCeti.HasLipschitzGrad` and `TauCeti.hasLipschitzGrad_half_norm_sq` (`PaperLib.Optimization.FirstOrder.Smoothness`)
- `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`), `Matrix.IsHermitian` eigenvalues/spectrum (`PaperLib.Analysis.Matrix.HermitianInverse`), and `Matrix.IsStrictlyRowDiagDominant` (`PaperLib.LinearAlgebra.Matrix.DiagDominant`)
- `AdjointSensitivity` discrete first-order adjoint operators (`PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder`)
- `Optimization.bfgsInvUpdate` and `Optimization.dampedBfgsUpdate` Powell-damped BFGS updates (`PaperLib.Optimization.FirstOrder.QuasiNewton`)
- `Matrix.poissonTridiag` and `Matrix.kroneckerSum` discrete Dirichlet Laplacian tools (`PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson`, `PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester`)

## Verification

Every module under [`Papers/arxiv_2510_17581/`](Papers/arxiv_2510_17581/) builds cleanly in Lean 4 (`v4.36.0`) with zero `sorry`s and depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
