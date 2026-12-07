# Representation of Energy-Preserving Quadratic Operators with Application to Operator Inference

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, representation theorems, constructive algorithm, sequential Operator Inference formulation, 2D Burgers' energy analysis, and vectorized Kronecker-product proof from Leonidas Gkimisis, Igor Pontes Duff, Pawan Goyal, and Peter Benner, *On the representation of energy-preserving quadratic operators with application to Operator Inference* (`arXiv:2503.10824`).

All formalizations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_10824`.

## Source & Attribution

- **Title**: *On the representation of energy-preserving quadratic operators with application to Operator Inference*
- **Author(s)**: Leonidas Gkimisis, Igor Pontes Duff, Pawan Goyal, Peter Benner
- **Copyright**: Copyright © 2025 Leonidas Gkimisis, Igor Pontes Duff, Pawan Goyal, Peter Benner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.10824 (`arXiv:2503.10824v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Compiled source**: `example.tex` (`arXiv:2503.10824`).
- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.
- **Numerical simulation figures**: Empirical time-integration trajectories and error curves in Figures 3(a)–3(c) are numerical simulation plots rather than mathematical statements; the analytical energy-preservation identity (`\eqref{integral}`) and semi-discrete energy balance (`\eqref{burg2}`) underlying Section 3.3 are formalized in `OperatorInference.lean`.

## Module Map

| Module | Source correspondence | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2503_10824.lean` | Umbrella export | Re-exports `Defs`, `SkewRepresentation`, `OperatorInference`, `AppendixMatrices`, `AppendixProof` |
| `Papers/arxiv_2503_10824/Defs.lean` | Section 2: `\eqref{quad}`–`\eqref{fact2}` | `subMatrix`, `quadApply`, `quadApply_eq_kronecker`, `IsEnergyPreserving`, `IsCyclicSumZero`, `isEnergyPreserving_iff_isCyclicSumZero`, `IsQuadEquiv`, `isQuadEquiv_iff_dualPerm`, `IsQuadEquiv.quadSystem_rhs_eq`, `HasSkewSymmetricBlocks`, `HasRowSkewSymmetricBlocks`, `FreeTriple`, `card_freeTriple`, `six_mul_choose_three` |
| `Papers/arxiv_2503_10824/SkewRepresentation.lean` | Section 2 (`\label{theor1}`, `\eqref{fact2}`) & Section 3 (`\label{alg:cap}`, Figure 1) | `skewReprOfFree`, `skewReprOfFree_hasSkewSymmetricBlocks`, `skewReprOfFree_isQuadEquiv`, `skewReprOfFree_leftInverse`, `skewReprOfFree_bijective`, `exists_skewSymmetricBlocks_representation`, `unique_skewSymmetricBlocks_representation_of_le_two`, `rowSkewReprOfFree`, `rowSkewReprOfFree_bijective`, `exists_rowSkewSymmetricBlocks_representation`, `fig1SampleH` |
| `Papers/arxiv_2503_10824/OperatorInference.lean` | Section 3: `\eqref{OpInf}`–`\eqref{seqls5}`, `\eqref{burg}`–`\eqref{burg2}` | `opInfResidual`, `frobenius_sq_opInfResidual`, `frobenius_sq_opInfResidual_ridge`, `SymPair`, `card_symPair`, `exists_symQuad_row_equiv`, `rowRidgeObj`, `isMinOn_rowRidgeObj_iff_eq_ridgeLeastSquares`, `rowRidgeObj_seqOpInfRowFeat_eq`, `fixedQuadSet`, `freeQuadSet`, `card_fixedQuadSet`, `card_freeQuadSet`, `sum_card_freeQuadSet`, `assembleSeqOpInfEP`, `assembleSeqOpInfEP_hasSkewSymmetricBlocks`, `assembleSeqOpInfEP_isEnergyPreserving`, `assembleSeqOpInfEP_row_residual_eq`, `rowRidgeObj_seqOpInfEPRowFeat_eq`, `burgers2D_advection_integral_eq_zero`, `burgers2D_semidiscrete_energy_deriv`, `burgers2D_semidiscrete_energy_deriv_nonpos` |
| `Papers/arxiv_2503_10824/AppendixMatrices.lean` | Appendix A: `\eqref{eq:skew_symmetric_H}`–`\eqref{eq:SystemEP}` | `vectMat`, `unvectMat`, `kronecker_basis_mulVec_vectMat`, `kronecker_skew_mulVec_vectMat`, `DiagTriple`, `OffDiagSymTriple`, `EnergyTriple`, `ReducedSymTriple`, `SkewIndex`, `matA`, `matB`, `embedReduced`, `matC`, `isQuadEquiv_iff_matA_mulVec`, `hasSkewSymmetricBlocks_iff_matC_mulVec` |
| `Papers/arxiv_2503_10824/AppendixProof.lean` | Appendix A: `\eqref{eq:constraint_1}`–`\eqref{eq:solve_H_tH}` | `matA1`, `matP`, `matPInv`, `matP_mul_matA`, `isQuadEquiv_iff_matA1_mulVec`, `card_stacked_rows`, `card_stacked_rows_le_cube`, `card_stacked_rows_eq_cube_of_one_or_two`, `card_stacked_rows_lt_cube`, `linearIndependent_stacked_rows`, `rank_stacked_rows`, `appendix_exists_skewSymmetricBlocks_representation` |
