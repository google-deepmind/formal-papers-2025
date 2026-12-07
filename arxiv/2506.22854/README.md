# Reconstruction of Full-Space Quantum Hamiltonian from its Effective, Energy-Dependent Model-Space Projection (`arXiv:2506.22854v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Miloslav Znojil, *Reconstruction of full-space quantum Hamiltonian from its effective, energy-dependent model-space projection*, `arXiv:2506.22854v1` (`plafeshrev.tex`).

None.

## Source & Attribution

- **Title**: *Reconstruction of full-space quantum Hamiltonian from its effective, energy-dependent model-space projection*
- **Author(s)**: Miloslav Znojil
- **Copyright**: Copyright © 2025 Miloslav Znojil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22854 (`arXiv:2506.22854v1`); DOI: https://doi.org/10.1016/j.physleta.2025.130816; Physics Letters A 556 (2025) 130816
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical constructions, derivations, reconstruction formulas, quasi-Hermiticity/Hermitizability results, and concrete boundary witnesses in `plafeshrev.tex` (`arXiv:2506.22854v1`) completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module Map

- [`Papers/arxiv_2506_22854.lean`](Papers/arxiv_2506_22854/): Umbrella import exposing all modules in the formalization.
- [`FeshbachReduction.lean`](Papers/arxiv_2506_22854/FeshbachReduction.lean) *(Sections 1, 2.1, 3.2)*:
  - Abstract projector Feshbach–Löwdin equivalence (`feshbachEffProj`, `eigenspaceEquivFeshbachEffProj`, `eigenvector_iff_feshbachEffProj`) on `Matrix.degProjCompl` and `Matrix.IsReducedResolvent`.
  - Block-matrix `Matrix.fromBlocks` specialization (`blockFeshbachEff`, `feshbachEffProj_fromBlocks`, `det_smul_one_sub_fromBlocks`).
  - Doorway-state decoupling (`IsDoorwayCoupled`, `doorwaySelfEnergy`, `doorwayCornerG`, `blockFeshbachEff_sub_smul_apply_of_doorway`, `doorwaySelfEnergy_of_single_channel`).
- [`TridiagonalResolvent.lean`](Papers/arxiv_2506_22854/TridiagonalResolvent.lean) *(Sections 2.2, 4)*:
  - Out-of-model-space tridiagonal block `outTridiag`, `UFL` factorization (`uflUpper`, `uflDiagInv`, `uflLower`, `ufl_mul_eq_iff`), continued-fraction sequence `cfResolvent`, and explicit closed-form inverse (`uflUpperInv`, `uflLowerInv`, `inv_outTridiag_sub_smul`).
  - Full doorway-tridiagonal Hamiltonian `doorwayTridiagHam`, canonical rescaled avatar `canonicalDoorwayHam`, diagonal similarity (`gaugeDiag_conj_doorwayTridiagHam`), and unconditional `blockFeshbachEff` invariance (`doorwayCornerG_eq_tridiagCornerG`, `blockFeshbachEff_doorwayTridiagHam_eq_canonical`).
  - Trailing determinants `trailingDet` and characteristic polynomials `trailingCharPoly`, three-term recurrence (`trailingDet_rec`), rational representation `tridiagCornerG_eq_div_trailingDet`, degree bounds (`natDegree_trailingCharPoly`), and polynomial sample system (`tridiagCornerG_eq_iff_trailingDet`).
- [`InverseReconstruction.lean`](Papers/arxiv_2506_22854/InverseReconstruction.lean) *(Sections 5.1, 5.2, 6.1)*:
  - Two-level `N = 2, M = 1` reconstruction (`ham2`, `ham2_isospectral_avatar`, `ham2_conj_avatar`, `ham2_reconstruct_of_opposite_eigenvalues`, `ham2_symmetric_reconstruct_iff`, `ham2_symmetric_reconstruct_offDiag_ne_iff`, `tridiagCornerG_k1_eq_zero_iff_charpoly_ham2`).
  - Exact closed-form `K = 1` inverse at arbitrary `M` (`k1PolyEq`, `k1ParamEquiv`, `k1LinearMatrix`, `det_k1LinearMatrix`, `k1PolyEq_iff_linear`, `k1_reconstruct_unique`, `k1_reconstruct_realizes_cornerG`).
  - `M = 2, K = 1` model (`effHamM2`, `blockFeshbachEff_ham3_eq_effHamM2`, `det_effHamM2_sub_smul_eq_zero_iff`, `det_smul_one_sub_ham3_eq`).
- [`QuasiHermitianWitnesses.lean`](Papers/arxiv_2506_22854/QuasiHermitianWitnesses.lean) *(Sections 4.1–4.2, 6.1, 6.2, 7)*:
  - Hermitization via positive-definite metric square root (`isQuasiHermitianWith_cfcSqrt_isHermitian`), equivalence of quasi-Hermiticity and similarity to a Hermitian matrix (`isQuasiHermitian_iff_exists_isUnit_conj_isHermitian`), real diagonalizability (`isQuasiHermitian_of_isDiagonalizable_real`, `isQuasiHermitian_fin_two_of_pos_discriminant`).
  - Refactorization recovery (`gaugeDiag_conj_factorization`), determinant identifications (`trailingDet_zero_eq_det_canonSubmatrix_sub`, `trailingDet_one_eq_det_outTridiag_sub`), and Hermitian obstruction (`not_isHermitian_extTridiag_of_neg_prod`, `not_isHermitian_doorwayTridiagHam_of_neg_prod`).
  - Concrete witnesses: `znojilSample_reconstructs`, `znojilNegRhoMat_properties`, `znojilNegRhoMat_isDiagonalizable`, `ham2_neg_rho_isQuasiHermitian`, `m2k1Sample_reconstructs`, plus boundary witnesses `not_isQuasiHermitian_znojilExceptionalMat` and `not_isQuasiHermitian_znojilComplexMat`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2506_22854'
lake exe axioms --module 'Papers.arxiv_2506_22854'
```
