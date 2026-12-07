# Preconditioning and Reduced-Order Modeling of Navier-Stokes Equations in Complex Porous Microstructures (`arXiv:2510.22077`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors**: Kangan Li, Yashar Mehmani  
**Source**: `arXiv:2510.22077v1` (2025-10-24, `math.NA`), <https://arxiv.org/abs/2510.22077>

## Scope

This formalization covers the mathematical definitions, algebraic identities, preconditioning
operators, multiscale column-sum closure reduction, coarse-scale Newton solver analysis, and
spectral properties developed in Sections 1–5 of `arXiv:2510.22077v1` inside
`namespace Papers.arxiv_2510_22077` with no `sorry`s.

Empirical components of the paper—including staggered MAC finite-volume mesh generation, watershed
segmentation of porous-media geometries, GMRES iteration/runtime benchmarks in Sections 5–6, and
the drag-coefficient validation plots in Appendix A—are numerical experiments rather than
mathematical theorems and are outside the scope of this formalization.

## Formalization Notes

Three mathematical refinements identified in the prose of `arXiv:2510.22077v1` are verified with
compiling Lean 4 witnesses and sharp repaired statements under standard Lean axioms:

1. **Block-triangular preconditioning with exact Schur complement (`1_Introduction.tex:58–60`, `arXiv:2510.22077v1`, following the $\mathrm{M_B}$ definition):**
   For the right-preconditioned saddle-point system $\hat{\mathrm{A}} \mathrm{M_B}^{-1} \hat{x} = \hat{b}$
   with $\hat{\mathrm{A}} = \begin{bmatrix} \mathrm{F} & \mathrm{G}^\top \\ \mathrm{G} & \mathrm{O} \end{bmatrix}$
   and $\mathrm{M_B} = \begin{bmatrix} \mathrm{F} & \mathrm{G}^\top \\ \mathrm{O} & \mathrm{X} \end{bmatrix}$,
   the text states that if $\mathrm{X} = -\mathrm{G F^{-1} G^\top}$, *"convergence is in one step."*
   Direct block multiplication gives
   $\hat{\mathrm{A}} \mathrm{M_B}^{-1} = \begin{bmatrix} \mathrm{I} & \mathrm{O} \\ \mathrm{G F^{-1}} & \mathrm{I} \end{bmatrix}$,
   which equals $\mathrm{I}$ if and only if $\mathrm{G} = \mathrm{O}$
   (`Papers.arxiv_2510_22077.saddlePointMatrix_mul_blockTriPrecondInv_eq_one_iff`) and satisfies
   $(\hat{\mathrm{A}} \mathrm{M_B}^{-1} - \mathrm{I})^2 = \mathrm{O}$
   (`Papers.arxiv_2510_22077.sq_saddlePointMatrix_mul_blockTriPrecondInv_sub_one`). Thus
   right-preconditioned GMRES converges in at most **two** iterations rather than one
   (`Papers.arxiv_2510_22077.norm_linearResidual_blockTriPrecond_gmresIterate_two_eq_zero`), as
   witnessed on a symmetric invertible $3 \times 3$ Stokes saddle-point system with SPD
   $\mathrm{F} = 2\mathrm{I}_2$ and full-row-rank $\mathrm{G} = [1, 0]$
   (`Papers.arxiv_2510_22077.exists_blockTriPrecond_gmresIterate_one_ne_zero`).

2. **Necessary and sufficient projection criterion for $\mathrm{M_G}^{-1}\hat{\mathrm{A}}$ (`3_MultiPrecon.tex:375–380`, `arXiv:2510.22077v1`, Proposition 3.1):**
   The proof of Proposition 3.1 states that $(\mathrm{M_G}^{-1}\hat{\mathrm{A}})^2 \neq \mathrm{M_G}^{-1}\hat{\mathrm{A}}$
   *"unless $\mathcal{C}(\cdot)$ is the identity matrix."* Expanding the idempotence defect gives
   $$(\mathrm{M_G}^{-1}\hat{\mathrm{A}})^2 - \mathrm{M_G}^{-1}\hat{\mathrm{A}} =
     \hat{\mathrm{P}} (\hat{\mathrm{R}}\check{\mathrm{A}}\hat{\mathrm{P}})^{-1}
     \bigl(\hat{\mathrm{R}}(\hat{\mathrm{A}} - \check{\mathrm{A}})\hat{\mathrm{P}}\bigr)
     (\hat{\mathrm{R}}\check{\mathrm{A}}\hat{\mathrm{P}})^{-1} \hat{\mathrm{R}}\hat{\mathrm{A}}$$
   (`Papers.arxiv_2510_22077.globalPrecondInv_mul_sq_sub`). Under invertibility of
   $\hat{\mathrm{R}}\check{\mathrm{A}}\hat{\mathrm{P}}$, injectivity of $\hat{\mathrm{P}}$, and
   surjectivity of $\hat{\mathrm{R}}\hat{\mathrm{A}}$, $\mathrm{M_G}^{-1}\hat{\mathrm{A}}$ (and
   equivalently $\mathrm{E_G} = \mathrm{I} - \mathrm{M_G}^{-1}\hat{\mathrm{A}}$) is a projection if
   and only if $\hat{\mathrm{R}}\check{\mathrm{A}}\hat{\mathrm{P}} = \hat{\mathrm{R}}\hat{\mathrm{A}}\hat{\mathrm{P}}$
   (`Papers.arxiv_2510_22077.isIdempotent_globalPrecondInv_mul_iff`,
   `Papers.arxiv_2510_22077.isIdempotent_errorPropMatrix_globalPrecondInv_iff`). While this
   fails in general on Stokes saddle-point systems
   (`Papers.arxiv_2510_22077.exists_saddlePoint_plmm_globalPrecond_not_idempotent`), it is
   strictly weaker than $\mathcal{C}(\cdot) = \mathrm{I}$ because column-sum modifications can
   cancel under $\hat{\mathrm{R}}(\cdot)\hat{\mathrm{P}}$, as shown on a symmetric invertible
   $4 \times 4$ MAC Stokes witness where $\mathcal{C}(\mathrm{W}^\top \hat{\mathrm{A}} \mathrm{W}) \neq \mathrm{W}^\top \hat{\mathrm{A}} \mathrm{W}$
   and $\check{\mathrm{A}} \neq \hat{\mathrm{A}}$, yet
   $\hat{\mathrm{R}}\check{\mathrm{A}}\hat{\mathrm{P}} = \hat{\mathrm{R}}\hat{\mathrm{A}}\hat{\mathrm{P}}$
   and $\mathrm{M_G}^{-1}\hat{\mathrm{A}}$ is an exact projection
   (`Papers.arxiv_2510_22077.exists_saddlePoint_plmm_check_ne_yet_idempotent`).

3. **Coarse-scale Jacobian dimensions in Remark 2 (`3_MultiPrecon.tex:509`, `arXiv:2510.22077v1`):**
   The alternative coarse Jacobian written as $\mathrm{W}\mathcal{C}(\mathrm{W}^\top \tilde{J}^k \mathrm{W})\mathrm{W}^\top$
   omits the surrounding restriction and prolongation factors; the dimensionally conformable coarse
   Jacobian is $\hat{\mathrm{R}} (\mathrm{W}\mathcal{C}(\mathrm{W}^\top \tilde{J}^k \mathrm{W})\mathrm{W}^\top) \hat{\mathrm{P}}$,
   matching the $\mathrm{M_G}^{-1} = \hat{\mathrm{P}}(\hat{\mathrm{R}}\check{\mathrm{A}}\hat{\mathrm{P}})^{-1}\hat{\mathrm{R}}$ definition and the one-step convergence criterion
   $(\hat{\mathrm{R}}\tilde{J}^k\hat{\mathrm{P}})^{-1} J_c^k = \mathrm{I}$
   (`Papers.arxiv_2510_22077.coarseNewton_oneStep_iff_inv_mul_eq_one`, with non-one-step Stokes
   witness `Papers.arxiv_2510_22077.exists_saddlePoint_plmm_coarseNewton_not_oneStep`).

## Module & Source Mapping

| Module | Paper Section / Labels | Main Formalized Results |
| :--- | :--- | :--- |
| `MonolithicPrecond.lean` | Sec. 1 (`eq:Ax=b`, `eq:MB`, `eq:BFBt_scaled`), Sec. 3 (`eq:mono_struct`, `eq:Mdp`–`eq:Mp_Md`) | `saddlePointMatrix`, `blockTriPrecond`, `blockTriPrecondInv`, exact Schur-complement nilpotency (`sq_saddlePointMatrix_mul_blockTriPrecondInv_sub_one`) and 2-step GMRES convergence (`norm_linearResidual_blockTriPrecond_gmresIterate_two_eq_zero`), 1-step counterexample (`exists_blockTriPrecond_gmresIterate_one_ne_zero`), `scaledBFBtInv_eq_schur_inv_of_eq_diagPart`, `errorPropMatrix_multiplicativePrecondInv`, `errorPropMatrix_multiStageSmootherInv`, `galerkinAdditiveSchwarzInv_eq_sum_amgCoarseCorrection`, `errorPropMatrix_monolithic_dualPrimary`, `errorPropMatrix_monolithic_dualPrimary_stages` |
| `ColumnSumReduction.lean` | Sec. 3 (`eq:permute`, `eq:permute_act`, `eq:reduce_1`, `eq:reduce_2`, `eq:reduced_defs`, `eq:reduced_blk`) | `permMatrixOfEquiv` (`W Wᵀ = I`, `Wᵀ W = I`), `csum`, `reduceStep1PC`, `reduceStep1Full`, `primaryBlockLump`, `reduceStep2PC`, bundled linear idempotent closure operator `colSumClosureOp`, interface aggregation `interfaceAggMap` / `interfaceReductionQ0` / `reductionQ` / `reductionQFull`, `reducedMatrix`, and `reductionQFull_transpose_mul_colSumClosureOp_mul` (`Q_fullᵀ C(A) Q_full = A_M`) |
| `GlobalPrecond.lean` | Sec. 3 (`eq:prolong_1`–`eq:prolong_3`, `eq:restrict_FVM`, `eq:coarse_prob`, `eq:iMG`, `eq:iMG_PR`, Proposition `prp:project`, Remark 1) | `contractionMatrix`, `shapeVector`, `shapeMatrix` (column sparsity `shapeMatrix_eq_zero_of_not_adj`, `card_active_primaryGrids_shapeMatrix_le`), `correctionVector`, `correctionMatrix`, `prolongationP`, `sparsityPattern`, `restrictionR` (`restrictionR_mulVec_inl`, `restrictionR_mulVec_inr`), block-upper-triangular coarse structure (`restrictionR_mul_reducedMatrix_mul_prolongationP`, `primaryBlockLump_mul_correctionMatrix`, `restrictionR_mul_reducedMatrix_mul_prolongationP_blocks₂₂`), effective operators `effectiveProlongation`, `effectiveRestriction`, `transformedMatrix`, compact identity (`effective_coarse_eq_reduced_coarse`), `globalPrecondInv` (`globalPrecondInv_effective_mulVec`), Remark-1 projection (`isIdempotent_petrovGalerkin_mul`, `isIdempotent_errorPropMatrix_petrovGalerkin`), exact idempotence defect (`globalPrecondInv_mul_sq_sub`), and sharp projection criteria (`isIdempotent_globalPrecondInv_mul_iff`, `isIdempotent_errorPropMatrix_globalPrecondInv_iff`) |
| `CoarseSolverAndSpectrum.lean` | Sec. 4 (`eq:mod_res`), Sec. 5 (`alg:coarse_scale`, `eq:coarse_scale_sys`–`eq:coarse_scale_up`, Remark 2), Sec. 5.1 (`eq:err_prop`) | `IsNearInterfaceDecoupled`, `colSumClosureOp_add_of_isNearInterfaceDecoupled`, `coarseResidual`, `coarseJacobian`, `coarseNewtonStep`, `coarseNewtonIter`, `coarseNewtonIterSeq` (`coarseNewtonIterSeq_const`, `coarseNewtonIterSeq_linear_exact_eq_one`), exact linear residual recursion (`coarseResidual_coarseNewtonIter_linear`), Remark-2 one-step Stokes solution & characterization (`coarseNewtonStep_linear_exact_zero`, `coarseNewton_oneStep_iff_inv_mul_eq_one`), idempotent spectrum (`spectrum_subset_zero_one_of_isIdempotent`, `spectrum_errorPropMatrix_petrovGalerkin_subset`), non-normal spectral-radius amplification and reduction witnesses (`exists_nonNormal_errorProp_spectrum_outside_unitDisk`, `exists_monolithic_errorProp_spectrum_outside_unitDisk`, `exists_errorProp_spectrum_inside_unitDisk_of_outer_EG`), and Euclidean-contractive contrast (`norm_eigenvalue_le_one_of_contractive_mul`) |
| `StokesProjectionWitness.lean` | Sec. 3 (Proposition `prp:project`, Remark 1), Sec. 5 (Remark 2) | Concrete `4 × 4` symmetric invertible MAC Stokes saddle-point witnesses (`exists_saddlePoint_plmm_globalPrecond_not_idempotent`, `exists_saddlePoint_plmm_coarseNewton_not_oneStep`) on SPD `F` and full-row-rank `G` |
| `StokesSharpnessWitness.lean` | Sec. 3 (Proposition `prp:project` proof, `3_MultiPrecon.tex:379`) | Concrete `4 × 4` symmetric invertible MAC Stokes saddle-point sharpness counterexample (`exists_saddlePoint_plmm_check_ne_yet_idempotent`) with `\mathcal{C} ≠ I` yet `\hat{R}\check{A}\hat{P} = \hat{R}\hat{A}\hat{P}` and exact projection |

## Source & Attribution

- **Title**: *Preconditioning and Reduced-Order Modeling of Navier-Stokes Equations in Complex Porous Microstructures*
- **Author(s)**: Kangan Li, Yashar Mehmani
- **Copyright**: Copyright © 2025 Kangan Li, Yashar Mehmani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22077 (`arXiv:2510.22077v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
