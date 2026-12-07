# Formalization of `arXiv:2505.08506v2` — On the Hull-Variation Problem of Equivalent Vector Rank-Metric Codes

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every mathematical definition, lemma, theorem, corollary, worked finite-field example, and matroid contrast in Duy Ho and Trygve Johnsen, *On the hull-variation problem of equivalent vector rank-metric codes* (`arXiv:2505.08506v2`). All declarations live strictly in `namespace Papers.arxiv_2505_08506`, use canonical upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the hull-variation problem of equivalent vector rank metric codes*
- **Author(s)**: Duy Ho, Trygve Johnsen
- **Copyright**: Copyright © 2025 Duy Ho, Trygve Johnsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.08506 (`arXiv:2505.08506v2`); DOI: https://doi.org/10.3934/amc.2026005; Advances in Mathematics of Communications, 2026, 22: 163-174
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2505.08506v2` (`Hull201025__3_.tex`).
- **Coverage & Generality**: Every mathematical definition, equation, lemma, theorem, corollary, and worked example in the compiled source is formalized, and Remark 4.1 notes an open problem on non-associated $\mathbb{F}_q$-linear matrix codes. Several results (`exists_gl_isUnit_mul_transpose_sub_one_of_two_le`, `exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim`, `exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one`, `exists_isVectorRankEquivalent_isLCD`, and the self-dual basis associated-code corollaries) hold cleanly over general fields `F` without finite-cardinality hypotheses, while the finite-field statements of Theorems 3.1, 3.2, 3.4, 3.5, Corollary 3.6, Corollary 4.1, and Corollary 4.3 are directly proved and instantiated on explicit finite field extensions $\mathbb{F}_4/\mathbb{F}_2$, $\mathbb{F}_{27}/\mathbb{F}_3$, and $\mathbb{F}_{16}/\mathbb{F}_4$.

## Module Map

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_2505_08506/Basic.lean` | Sections 2.1, 2.2, 2.4, Lemma 2.4, Eq. (1), Lemma 4.2 | `vectorRankWeight`, `vectorRankDist`, `matrixRankWeight`, `matrixRankDist`, `matrixTraceInner`, `matrixDual`, `matrixHull`, `matrixHullDim`, `IsMatrixLCD`, `extendedRowEquiv`, `extendedBlockCode`, `extendedBlockCode_matrixDual`, `extendedBlockCode_inf`, `hullDim_eq_sub_rank_mul_transpose` |
| `Papers/arxiv_2505_08506/AssociatedCodes.lean` | Sections 2.2 & 2.4, Lemmas 2.1 & 2.5 | `vecToMatrix`, `rank_vecToMatrix`, `assocMatrixCode`, `assocExtendedBlockCode`, `AreTraceDualBases`, `IsSelfDualBasis`, `assocMatrixCode_euclideanDual_of_dualBases`, `assocMatrixCode_euclideanHull_of_isSelfDualBasis`, `assocExtendedBlockCode_euclideanHull_of_isSelfDualBasis` |
| `Papers/arxiv_2505_08506/Equivalence.lean` | Sections 2.3.1 & 2.3.2 | `IsLinearDistIsometry`, `IsMonomialMatrix`, `isMonomialEquivalent_iff_exists_generatorMatrix_mul`, `vectorRankRightMul`, `IsVectorRankEquivalent`, `isVectorRankEquivalent_iff_exists_generatorMatrix_mul`, `equivalence_isVectorRankEquivalent` |
| `Papers/arxiv_2505_08506/MatrixEquivalence.lean` | Sections 2.3.3–2.3.5, Lemmas 2.2 & 2.3 | `IsMatrixRankIsometry`, `IsMatrixCodeEquivalent`, `IsMatrixEquivVecMap`, `matrixEquivVecSubgroup`, `IsLinearMatrixEquivalent`, `IsVectorRankEquivalent.isMatrixCodeEquivalent_assocMatrixCode`, `IsVectorRankEquivalent.isLinearMatrixEquivalent_assocExtendedBlockCode` |
| `Papers/arxiv_2505_08506/HammingAndCrux.lean` | Theorems 3.1 & 3.2, Lemma 3.3, Theorem 3.4 step 1 & Eq. (2) | `exists_systematic_hull_generatorMatrix`, `fromBlocks_mul_transpose_of_hull_cond`, `exists_isMonomialEquivalent_hullDim_eq_of_three_lt_card`, `exists_isMonomialEquivalent_isLCD_of_three_lt_card`, `cruxMatrixZ2`, `cruxMatrixZ3`, `cruxBlockDiag`, `cruxDiag`, `exists_gl_isUnit_mul_transpose_sub_one_of_two_le`, `exists_gl_isUnit_mul_transpose_sub_one_of_three_lt_card` |
| `Papers/arxiv_2505_08506/HullVariation.lean` | Theorems 3.4 & 3.5, Corollary 3.6, Corollaries 4.1 & 4.3 | `exists_isVectorRankEquivalent_hullDim_eq_of_three_lt_card`, `exists_isVectorRankEquivalent_hullDim_eq_of_two_le_hullDim`, `hullSchurS`, `hullSchurP`, `hullSchurQ`, `hullVariationScalar`, `exists_isVectorRankEquivalent_isLCD_of_hullDim_eq_one`, `exists_isVectorRankEquivalent_isLCD`, `exists_isMatrixCodeEquivalent_*`, `exists_isLinearMatrixEquivalent_*` |
| `Papers/arxiv_2505_08506/SelfDualBases.lean` | Sections 2.4 & 4 concrete field extensions and self-dual bases | `F4`, `f4Omega`, `f4SelfDualBasis`, `isSelfDualBasis_f4SelfDualBasis`, `F27`, `f27Alpha`, `f27SelfDualBasis`, `isSelfDualBasis_f27SelfDualBasis`, `F16`, `f16Beta`, `f16SelfDualBasis`, `isSelfDualBasis_f16SelfDualBasis` |
| `Papers/arxiv_2505_08506/Examples.lean` | Section 3 Examples 1 & 2, Section 4 Remark 4.2, and domain witnesses | `example1Code`, `example1Code'`, `example2Code`, `example2Code'`, `example1AssocMatrixCode`, `example1AssocBlockCode`, `example1_matrix_vs_hamming_hullDim_contrast`, `f16_q_gt_3_hull_variation_witness`, `f27_odd_char_selfDual_lcd_witness` |
| `Papers/arxiv_2505_08506.lean` | Root umbrella | Imports all eight submodules |
