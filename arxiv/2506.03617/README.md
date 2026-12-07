# MatExPre: A Matrix Exponential Preconditioner for the High-Frequency Helmholtz Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in *MatExPre: A matrix exponential preconditioner
for the high-frequency Helmholtz equation* (`arXiv:2506.03617v1`), proved in Lean with standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: MatExPre: A matrix exponential preconditioner for the high-frequency Helmholtz
  equation
- **Author(s)**: Shubin Fu, Qing Huo Liu, Qiwei Zhan, Eric T. Chung, Changqing Ye
- **Copyright**: Copyright © 2025 Shubin Fu, Qing Huo Liu, Qiwei Zhan, Eric T. Chung, Changqing Ye
  (retained under the source license below).
- **Source**: [https://arxiv.org/abs/2506.03617](https://arxiv.org/abs/2506.03617)
  (`arXiv:2506.03617`, staged from `preprint-main.tex` / `main-text.tex`, 2025-06-04).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of
  any kind; see Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2506_03617.lean`,
  `Papers/arxiv_2506_03617/*.lean`, and `Papers/arxiv_2506_03617/README.md`) is an AI-generated
  adaptation that translates and formalizes the mathematical definitions, statements, and proofs of
  the source preprint into Lean 4, including a repaired version of Theorem `thm:fixed-point-ver-2`
  (see `## Formalization Notes` below). No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Scope

- **Analytical scope**: Formalizes all mathematical definitions, propositions, theorems, and
  analytical derivations in Sections 2 and 3 of the preprint:
  - Section 2.1: complex absorbing potential Helmholtz eigenvalue bounds on
    $H^1_0(\Omega^\#) \cap H^2(\Omega^\#)$, Schrödinger variation-of-constants propagation (modal
    spectral and Banach-space operator forms), limiting amplitude convergence, and convergence of
    the fixed-point iteration $\mathcal{S}_{T,g}$ (`thm:fixed-point-ver-1`).
  - Section 2.2: the time-averaged solver $\mathcal{G}_{T,g}$, counterexamples and repaired
    convergence theorem for `thm:fixed-point-ver-2` (see `## Formalization Notes` below), and the
    resolvent eigenvalue lower bound.
  - Sections 3.1–3.2: entire $\psi_l$ functions (`def:psi`), matrix exponential integral and
    inverse representations (`eq:magic-inverse`, `eq:inverse-1`, and the $\psi_2$ double-integral
    formula), the truncated preconditioner $P_N$, and the spectral disk theorem (`thm:radius`)
    proved for arbitrary (possibly non-normal) complex matrices via Schur unitary triangularization.
  - Sections 3.3–3.4: 1D PML stretching (`eq:pml-1d-s`), the diagonalizable GMRES residual bound
    (`eq:gmres-residual`), complex shifted operators $A_s = A + i \omega^2 s D$ (including
    positive-definite and Hermitian shift matrices $D$ and high-frequency scaling), Algorithm 1
    (`alg:preconditioner`) algebraic exactness and stopping-step inner-tolerance error propagation,
    and 1D finite-difference / PML Helmholtz sparsity and column $1$-norm bounds.
- **Unformalized computational experiments**: The PETSc/SLEPc MPI benchmarks, figures, and
  iteration-count tables in Sections 3.3 and 4 (2D/3D homogeneous tests, converging lens,
  SEG/EAGE salt and overthrust models, and Marmousi-II) are numerical experiments and are not
  formalized.

## Module Structure

All paper-specific declarations are placed in `namespace Papers.arxiv_2506_03617` and
re-exported by `Papers/arxiv_2506_03617.lean`.

| Section / Topic | Module | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2.1 — Absorbing potential eigenvalue bounds | `Papers/arxiv_2506_03617/AbsorbingEigenvalue.lean` | `ComplexZeroTraceH2`, `setIntegral_value_mul_trace_iteratedGradient_eq_neg`, `absorbing_eigenvalue_weighted_energy_eq`, `absorbing_eigenvalue_im_eq`, `absorbing_eigenvalue_im_lower_bound`, `absorbing_eigenvalue_im_nonneg_of_contDiffOn`, `absorbing_eigenvalue_im_pos_of_lower_bound`, `absorbing_min_im_eigenvalue_pos_of_lower_bound`, `sinComplexZeroTraceH2_satisfies_absorbing_bounds` |
| Sec. 2.1 — Time-domain solver $\mathcal{S}_{T,g}$ & limiting amplitude | `Papers/arxiv_2506_03617/TimeDomainSolvers.lean` | `schrodingerModeSol`, `hasDerivAt_schrodingerSpectralSol`, `schrodingerOpSol`, `hasDerivAt_schrodingerOpSol`, `unscaledSchrodingerOpSol_eq`, `tendsto_exp_smul_schrodingerSpectralSol_atTop`, `tendsto_exp_smul_schrodingerOpSol_atTop`, `schrodingerStep_fixedPoint_convergence`, `schrodingerOpStep_fixedPoint_convergence` |
| Sec. 2.2 — Time-averaged solver $\mathcal{G}_{T,g}$ & resolvent bound | `Papers/arxiv_2506_03617/TimeAveragedSolver.lean` | `avgSchrodingerStepMode`, `avgSchrodingerStep`, `avgSchrodingerOpStep`, `avgSchrodingerStep_max_bound_counterexample`, `avgSchrodingerOpStep_max_bound_counterexample`, `avgSchrodingerStep_max_step_ineq_counterexample`, `avgSchrodingerStep_fixedPoint_convergence`, `avgSchrodingerStep_fixedPoint_convergence_of_inf_gt`, `avgSchrodingerOpStep_fixedPoint_convergence`, `avgSchrodingerOpStep_fixedPoint_convergence_of_resolvent_bound`, `inv_resolvent_norm_le_norm_shift`, `joint_solvers_euclidean_witness` |
| Sec. 3.1–3.2 — $\psi_l$ functions, matrix inverses, $P_N$ spectrum | `Papers/arxiv_2506_03617/MatrixExponentialInverse.lean` | `psi_zero`, `psi_succ_eq_div`, `analyticOnNhd_psi`, `psi_unique`, `inv_eq_neg_I_smul_inv_one_sub_exp_mul_phiSeries_one`, `inv_eq_neg_I_smul_tsum_phiSeries_zero_pow_mul_phiSeries_one`, `inv_eq_neg_I_smul_inv_one_sub_phiSeries_one_mul_phiSeries_two`, `matExPre`, `matExPre_mul`, `roots_charpoly_matExPre_mul`, `hasEigenvalue_matExPre_mul_mem_closedBall`, `spectrum_matExPre_mul_subset_closedBall`, `nonNormalHelmholtzWitness_joint_verification` |
| Sec. 3.3–3.4 — GMRES bound, complex shift, Algorithm 1 | `Papers/arxiv_2506_03617/PreconditionerAnalysis.lean` | `fixedPointMatrix`, `norm_sub_gmresIterate_fixedPointMatrix_le`, `div_norm_sub_gmresIterate_fixedPointMatrix_le_sInf`, `norm_sub_gmresIterate_fixedPointMatrix_le_exp`, `shiftedOperator`, `im_eigenvalue_shiftedOperator_ge`, `im_eigenvalue_shiftedOperator_pos_of_posDef`, `norm_exp_shifted_eigenvalue_le`, `one_sub_norm_exp_shiftedOperator_eigenvalue_ge_of_posDef`, `algPrecondExact`, `algPrecondGMRES`, `smul_algPrecondExact_eq_inv`, `mulVec_algPrecondExact`, `norm_algPrecondGMRES_sub_algPrecondExact_le`, `algPrecond`, `algPrecondStopIter_le_card`, `norm_algPrecond_sub_algPrecondExact_le` |
| Sec. 3.3–3.4 — 1D PML stretching, FD/PML discretization & witness | `Papers/arxiv_2506_03617/PMLDiscretization.lean` | `pmlStretch1D`, `continuous_pmlStretch1D`, `helmholtz1D`, `helmholtzPML1D`, `helmholtz1D_pow_mulVec_eq_zero_of_natAbs_gt`, `helmholtzPML1D_pow_mulVec_eq_zero_of_natAbs_gt`, `sum_norm_col_helmholtz1D_le`, `sum_norm_col_helmholtzPML1D_le`, `helmholtz1D_eq_dstOneComplex_mul_diagonal`, `gmres_residual_witnessShiftedHelmholtz1D`, `algPrecond_witnessShiftedHelmholtz1D` |

## Formalization Notes

1. **Case-1 repair of `\max_k` vs. `\min_k` in Theorem `thm:fixed-point-ver-2` (`main-text.tex:219-231`, `arXiv:2506.03617`)**:
   - In Section 2.2 (`main-text.tex:219-231`, and follow-up prose on lines 232–233 and 300),
     Theorem `thm:fixed-point-ver-2` states the hypothesis $\lambda^* \ge 0$ and
     $\max_k |\lambda_k + \omega^2| T > 2$, and the second line of its proof bounds each eigenmode
     contraction factor by $(|\exp(\mathrm{i} T (\lambda_k + \omega^2))| + 1) / (\max_k |\lambda_k + \omega^2| T)$.
     Because $|\lambda_k + \omega^2|$ sits in the denominator, passing from a single mode $k$ to a
     mode-uniform upper bound requires $\min_k |\lambda_k + \omega^2|$ rather than
     $\max_k |\lambda_k + \omega^2|$. Under the printed $\max_k$ condition:
     1. A resonant mode with $\lambda_0 + \omega^2 = 0$ is permitted whenever another mode satisfies
        $|\lambda_1 + \omega^2| T > 2$, in which case the fixed-point iteration starting from zero
        diverges linearly instead of converging to a Helmholtz solution.
     2. Even when every mode is non-resonant ($\lambda_k + \omega^2 \ne 0$ for all $k$), the
        intermediate mode bound with $\max_k |\lambda_k + \omega^2|$ in the denominator does not
        hold in general on smaller-modulus modes.
   - **Lean counterexamples** (`Papers/arxiv_2506_03617/TimeAveragedSolver.lean`):
     - `Papers.arxiv_2506_03617.avgSchrodingerStep_max_bound_counterexample` and
       `Papers.arxiv_2506_03617.avgSchrodingerOpStep_max_bound_counterexample`: on $\mathbb{C}^2$
       (`EuclideanSpace ℂ (Fin 2)`) with $\omega = 1$, $T = 1$, diagonal operator
       $H = \mathrm{diag}(-1, 3)$ (so $\lambda^* = 0 \ge 0$ and
       $\max_k |\lambda_k + \omega^2| T = 4 > 2$), and $g = (1, 0)^T$, the $n$-th iterate of
       $\mathcal{G}_{T,g}$ starting from $0$ satisfies $v_n = (n \mathrm{i} / 2, 0)^T$ with
       $\|v_n\| = n / 2$, so the iteration does not converge.
     - `Papers.arxiv_2506_03617.avgSchrodingerStep_max_step_ineq_counterexample`: on
       $\mathbb{C}^2$ with $\omega = 0$, $T = 1$, non-resonant eigenvalues $\lambda = (1/10, 10)$
       (so $\lambda_k + \omega^2 \ne 0$ for all $k$, $\lambda^* = 0$, and
       $\max_k |\lambda_k + \omega^2| T = 10 > 2$), mode $k = 0$ strictly violates the printed
       denominator bound ($1/5 < 9/10 \le \|(\mathcal{G}_{T,0} v')_0 - (\mathcal{G}_{T,0} v'')_0\|$).
   - **Sharp repair** (`Papers/arxiv_2506_03617/TimeAveragedSolver.lean`):
     Replacing $\max_k$ with $\min_k$ (equivalently $|\lambda_k + \omega^2| T > 2$ for every mode
     $k$) restores both the uniform contraction bound $2 / (\min_k |\lambda_k + \omega^2| T) < 1$
     and convergence of the fixed-point iteration from $0$ to the Helmholtz solution, formalized in
     `Papers.arxiv_2506_03617.avgSchrodingerStep_fixedPoint_convergence`,
     `Papers.arxiv_2506_03617.avgSchrodingerStep_fixedPoint_convergence_of_inf_gt`,
     `Papers.arxiv_2506_03617.avgSchrodingerOpStep_fixedPoint_convergence`,
     `Papers.arxiv_2506_03617.avgSchrodingerOpStep_fixedPoint_convergence_of_inf_gt`, and
     `Papers.arxiv_2506_03617.avgSchrodingerOpStep_fixedPoint_convergence_of_resolvent_bound`.
