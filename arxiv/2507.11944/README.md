# Automatic Reproducing Kernel and Regularization for Learning Convolution Kernels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Haibo Li and Fei Lu, *"Automatic reproducing kernel and regularization for learning convolution kernels"* (`arXiv:2507.11944v1`).

## Source & Attribution

- **Title**: *Automatic reproducing kernel and regularization for learning convolution kernels*
- **Author(s)**: Haibo Li, Fei Lu
- **Copyright**: Copyright © 2025 Haibo Li, Fei Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11944 (`arXiv:2507.11944v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live strictly in `namespace Papers.arxiv_2507_11944` and are exported via `Papers/arxiv_2507_11944.lean`. The formalization uses canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers: `MeasureTheory.Lp ℝ 2 (explorationMeasure g)`, `EuclideanSpace ℝ (Fin n₀ × Fin J)`, `RKHS` (`Mathlib.Analysis.InnerProductSpace.Reproducing`), `Matrix.PosSemidef.KolmogorovSpace` (`TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov`), `IsCompactOperator`, `Matrix.hermitianPseudoInverse` / `Matrix.hermitianRangeProj` (`PaperLib.Analysis.Matrix.SpectralPseudoinverse`), `Matrix.pinv` (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`), `Module.End.krylovSubspace` (`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic`), and `Matrix.IsLowerBidiagonal` / `Matrix.upperBidiag` (`PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_11944/Defs.lean` | Assumption 2.1, forward operator, empirical loss, Definition 2.2 (exploration measure $\rho$), Definition 2.3 (automatic kernel $\overline{G}$), normalized features, synthesis operator $E$, and integral operator $\mathcal{L}_{\overline{G}}$. |
| `Papers/arxiv_2507_11944/IntegralOperatorRKHS.lean` | Lemma 2.4 (`thm:FSOI` (a)–(c)): compactness, self-adjointness, positivity, spectral Hilbert basis, quadratic loss & noiseless identifiability, `AutoRKHS`, `RKHS` instance, and Kolmogorov space isometry. |
| `Papers/arxiv_2507_11944/RepresenterTikhonov.lean` | Theorem 2.5 (`thm:Finite-rep`), automatic basis $\{\xi_{kj}\}$, Gram matrix $\mathbf{\Sigma}$, minimal-norm LSE and Tikhonov estimators, nonsingular vs. singular formulas, $\lambda \to 0^+$ convergence, and Remarks 2.6–2.7. |
| `Papers/arxiv_2507_11944/ConjugateGradientGKB.lean` | Theorem 2.8 (`prop:representorIR`): operator $T$, commutative diagrams, RKHS- and coefficient-Krylov subspaces, CG iterates, weighted Hilbert space `SigmaInnerSpace`, reduced operator $\widetilde{T}$, and monotonicity properties. |
| `Papers/arxiv_2507_11944/GolubKahanHybrid.lean` | Theorem 2.9 (`thm:gkb`): Golub–Kahan bidiagonalization (GKB) recurrences, orthonormality, Krylov bases, finite termination $l_t \le \operatorname{rank}(\mathbf{\Sigma})$ recovering $\widetilde{\phi}$, matrix bidiagonalization, CG equivalence, and hybrid regularization. |
| `Papers/arxiv_2507_11944/DiscreteAndAlgorithms.lean` | Examples 1.1–1.3, Section 3 piecewise-constant discretization (Table 1 & rank bound), Section 4.1 spectral Tikhonov & GCV (repaired formula + counterexample), Section 4.2 Algorithm 2 Givens QR / LSQR correctness, and nontrivial continuous witness. |

## Statement Inventory

Every mathematical assumption, definition, lemma, theorem, remark, example, discretization table, and algorithmic identity in `auto_kernel_Operator.tex` (`arXiv:2507.11944v1`) is formalized:

- **Examples 1.1–1.3** (`example:IntOpt`, `example:nonlocal`, `example:aggregation`): `example_integralOperator`, `example_nonlocalOperator`, `example_aggregationOperator` (`DiscreteAndAlgorithms.lean`).
- **Assumption 2.1** (`assumption`): `IsUniformlyBounded` (`Defs.lean`).
- **Definition 2.2** (`def:rho`): `normalizationConst`, `explorationDensity`, `explorationMeasure`, `isProbabilityMeasure_explorationMeasure` (`Defs.lean`).
- **Definition 2.3** (`def:Gbar`): `rawKernel`, `autoKernel`, `autoKernel_symm`, `autoKernel_posSemidef` (`Defs.lean`).
- **Lemma 2.4** (`thm:FSOI`):
  - (a): `autoKernel_memLp_prod`, `integralOp_hasFiniteRange`, `integralOp_isCompactOperator`, `integralOp_isSelfAdjoint`, `integralOp_inner_nonneg`, `exists_hilbertBasis_eigenfunctions`.
  - (b): `rieszDataElement`, `empiricalLoss_eq_quadratic`, `rieszDataElement_noiseless`, `existsUnique_minimizer_identifiableSpace_noiseless`.
  - (c): `integralOpSqrt`, `integralOpSqrt_comp_self`, `AutoRKHS`, `range_toLp_eq_range_integralOpSqrt`, `closure_range_toLp_eq_identifiableSpace`, `inner_autoRKHS_eq_sqrtInv`, `inner_autoRKHS_ofIntegralOp`, `autoRKHS_instRKHS`, `autoRKHS_kernel_eq`, `autoRKHS_equiv_kolmogorov` (`IntegralOperatorRKHS.lean`).
- **Theorem 2.5** (`thm:Finite-rep`): `autoBasis`, `autoGramMatrix`, `obsVec`, `finite_representer_lse`, `finite_representer_tikhonov`, `tikhonovCoeff_eq_inv_proj`, `tikhonovCoeff_of_isUnit`, `tendsto_tikhonovCoeff_zero`, `tendsto_tikhonovEstimator_zero` (`RepresenterTikhonov.lean`).
- **Remark 2.6** (`unq_phi`): `remark_unique_function_minimizer_lse`, `remark_unique_function_minimizer_tikhonov` (`RepresenterTikhonov.lean`).
- **Remark 2.7** (`rmk:basis-G`): `rkhsBasisFun`, `sampleKernelGramMatrix`, `sampleForwardGramMatrix`, `sampleDataVec`, `norm_sq_sum_rkhsBasisFun`, `tikhonovLoss_sum_rkhsBasisFun`, `isMin_tikhonovLoss_sum_rkhsBasisFun` (`RepresenterTikhonov.lean`).
- **Theorem 2.8** (`prop:representorIR`): `evalForwardCLM`, `rkhsKrylovSubspace`, `coeffKrylovSubspace`, `evalForwardCLM_add_orthogonal`, `evalForwardCLM_comp_basisSynthesisMap`, `evalForwardCLM_adjoint_eq`, `rkhsKrylovSubspace_eq_map_coeffKrylovSubspace`, `conjugate_gradient_solutions`, `projected_ls_pythagoras` (`ConjugateGradientGKB.lean`).
- **Theorem 2.9** (`thm:gkb`), Matrix Bidiagonalization, & Hybrid Regularization (`eq:GKB_matForm`, `CG_sol`, `hyb_sol`): `SigmaInnerSpace`, `tildePi`, `tildeT`, `tildeT_adjoint_eq_id`, `tildeT_krylov_eq` (`ConjugateGradientGKB.lean`); `gkb_init_eq`, `gkb_rec_q_zero`, `gkb_rec_q_succ`, `gkb_rec_p_succ`, `gkb_rkhs_rec_psi_zero`, `gkb_rkhs_rec_psi_succ`, `gkb_rkhs_rec_p_succ`, `gkb_orthonormal_and_krylov`, `gkb_termination`, `gkb_residual_and_norm_monotonicity`, `gkbMatrixB_isLowerBidiagonal`, `gkbMatrixB_full_column_rank`, `gkb_matrix_init`, `gkb_matrix_sigma_mul_Q`, `gkb_matrix_P_eq`, `gkb_matrixQ_gram`, `gkb_ls_norm_eq`, `gkb_cg_solution_eq`, `hybrid_objective_eq`, `hybrid_regularization_unique_minimizer` (`GolubKahanHybrid.lean`).
- **Section 3 Discretization** (Table 1): `piecewiseConstData`, `discreteZ`, `discreteRho`, `discreteRawKernelMatrix`, `discreteAutoKernelMatrix`, `discreteAutoBasisMatrix`, `discreteGramMatrix`, `normalizationConst_piecewiseConstData`, `explorationDensity_piecewiseConstData`, `autoKernel_piecewiseConstData`, `discreteGramMatrix_isSymm`, `discreteGramMatrix_posSemidef`, `rank_discreteGramMatrix_le`, `det_discreteGramMatrix_eq_zero_of_lt` (`DiscreteAndAlgorithms.lean`).
- **Section 4.1 Tikhonov Algorithm & GCV** (`alg:tikh`, Eq. (4.1) `tikh2`, Eq. (4.4)): `spectralTikhonovMatrix_toEuclideanLin_eq_sum`, `reducedTikhonov_equiv`, `gcvValue_eq_spectral_repaired`, `gcv_literal_formula_counterexample` (`DiscreteAndAlgorithms.lean`).
- **Section 4.2 Iterative GKB / Givens QR Algorithm** (`alg:iter_regu`): `givensQR_orthogonal_reduction`, `givensQR_solves_leastSquares` (`DiscreteAndAlgorithms.lean`).
- **Non-vacuity Witness**: `exists_nontrivial_continuous_kernel_witness` (`DiscreteAndAlgorithms.lean`).
- **Section 5**: Empirical numerical simulations in MATLAB R2023b (not formal theorem statements).

## Formalization Notes

- **Spectral GCV formula (Section 4.1, Eq. (4.4), `auto_kernel_Operator.tex:850-853`, `arXiv:2507.11944v1`)**: The displayed spectral expansion of $\mathrm{GCV}(\lambda)$ writes $\lambda_i^2 + n_0 J \lambda$ in both denominators on line 852, whereas from $\mathbf{\Sigma}_{D,\lambda} = (\mathbf{\Sigma}_D^2 + n_0 J \lambda \mathbf{\Sigma}_D)^\dagger \mathbf{\Sigma}_D$ and the immediately preceding spectral expansion $\widehat{\mathbf{c}}_\lambda = \sum_{\lambda_i > 0} \mathbf{u}_i \frac{\mathbf{u}_i^\top \mathbf{f}}{\lambda_i + n_0 J \lambda}$ (line 822), the nonzero eigenvalues of $\mathbf{I} - \mathbf{\Sigma}_D \mathbf{\Sigma}_{D,\lambda}$ are $1 - \frac{\lambda_i}{\lambda_i + n_0 J \lambda} = \frac{n_0 J \lambda}{\lambda_i + n_0 J \lambda}$ (linear $\lambda_i$, not $\lambda_i^2$).
  - `Papers.arxiv_2507_11944.gcv_literal_formula_counterexample` (`DiscreteAndAlgorithms.lean`) proves under standard Lean axioms that for $S = \operatorname{diag}(2, 0)$, $b = e_1$, and $\mu = n_0 J \lambda = 2$, the true $\mathrm{GCV}$ value is `1 / 9`, while the printed $\lambda_i^2 + \mu$ expression evaluates to `1 / 16`.
  - `Papers.arxiv_2507_11944.gcvValue_eq_spectral_repaired` (`DiscreteAndAlgorithms.lean`) proves the exact repaired spectral identity with linear denominators $\lambda_i + \mu$ for all positive semidefinite matrices $S$ and $\mu > 0$.
