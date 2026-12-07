# Systematic Non-Binary Extension of LDPC-CSS Codes Preserving Orthogonality

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Kenta Kasai, *Systematic Non-Binary Extension of LDPC-CSS Codes Preserving Orthogonality* (`arXiv:2510.25583v2`).

## Formalization Notes

### Notation Note: Code vs. Stabilizer Indexing (`main.tex:590`, Section 4)

- In Section 4 (`main.tex:590`), the preprint defines `C_X = ker(H_X)` and `C_Z = ker(H_Z)`, viewing `C_X` as the classical kernel of `H_X` (so `X`-check orthogonal vectors correspond to `Z`-type operators in CSS stabilizer notation). In `TauCeti.CSSCode`, `Q.codeZ = Q.checkX.checkedBy` (`ker(H_X)`) and `Q.stabZ = Q.checkZ.generatedBy` (`rowspace(H_Z)`). `CanonicalSeparable.lean` proves both the matrix-level kernel/row-space statements (`csaLiftX_mem_checkedBy_iff`, `csaLiftX_mem_generatedBy_iff`) and the corresponding `TauCeti.CSSCode` distance bounds (`distZ_csaCode_le`, `distX_csaCode_le`, `minDist_csaCode_le`).

## Source & Attribution

- **Title**: *Systematic Non-Binary Extension of LDPC-CSS Codes Preserving Orthogonality*
- **Author(s)**: Kenta Kasai
- **Copyright**: Copyright © 2025 Kenta Kasai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25583 (`arXiv:2510.25583v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable compiled definitions, constructions, algebraic reductions, concrete examples, and proofs from `main.tex` (`arXiv:2510.25583v2`, up to `\end{document}`, excluding `%`-commented draft material) are formalized in `Papers.arxiv_2510_25583` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and without importing external axiomatized theorems or unproved conjecture hypotheses.

- Informal motivation (`NP-completeness` of multivariate quadratic feasibility) and empirical remarks in Subsection 3.1 (reporting experimental success of `±1`-pivot elimination and heuristic iterative updates on tested LDPC-CSS instances) are computational observations rather than mathematical theorems; the formalization proves the exact algebraic characterizations (integer Smith normal form decomposition, Mersenne-prime finite-field reduction, and the precise conditions under which iterative `±1`-pivot elimination reaches unit-pivot RREF and determines the kernel size).
- Every result is built directly on shared canonical carriers (`TauCeti.CSSCode`, `TauCeti.IsCSSPair`, `QuantumCoding.CSSCode.support`, `QuantumCoding.CSSCode.hgpCode`, `Matrix.exists_rect_smith_normal_form`, `GaloisField`, `IsPrimitiveRoot`, `ZMod`).

## Module Map

- [Defs.lean](Papers/arxiv_2510_25583/Defs.lean) (Section 2, Section 3 setup, Subsection 3.1 RREF predicate): `SameSupport`, `IsSupportPreservingExtension`, `toCSSCodeOfExt`, `overlapSet`, `isCSSPair_iff_sum_eq_zero`, `isCSSPair_zmodTwo_iff_even_overlap`, `ZeroOrTwoOverlap`, `TwoOverlapPair`, `IsUnitPivotRREF`, `exists_primitiveRoot_galoisField_two_pow`, `unitPow`, `mulExtMatrix`, `exists_mulExtMatrix_of_sameSupport`, and `mulExt_mul_transpose_two_overlap_iff`.
- [CongruenceSystem.lean](Papers/arxiv_2510_25583/CongruenceSystem.lean) (Section 3, Subsection 3.1 SNF & Mersenne prime): `stackExponents`, `congruenceMatrix`, `isSupportPreservingExtension_mulExt_iff_congruenceMatrix`, `exists_mulExtMatrix_isSupportPreservingExtension_iff`, `exists_intMatrix_smithNormalForm`, `congruenceKerEquivOfSNF`, `natCard_congruenceKer_of_SNF`, `zmodRingEquivGaloisField`, `finrank_ker_mulVecLin_zmod_prime`, and `natCard_ker_mulVecLin_zmod_prime`.
- [UnitPivotElimination.lean](Papers/arxiv_2510_25583/UnitPivotElimination.lean) (Subsection 3.1 fraction-free `±1`-pivot elimination): kernel preservation under elementary row operations, `unitPivotRREF_kerEquiv`, `natCard_ker_of_isUnitPivotRREF`, `unitPivotClearCol`, `unitPivotStage`, `unitPivotStage_isUnitPivotRREF`, `natCard_ker_of_unitPivotStage`, and concrete witness `sampleCongruenceBlock_unitPivot_ker_card`.
- [HypergraphExample.lean](Papers/arxiv_2510_25583/HypergraphExample.lean) (Subsection 3.1, Example 1): Kronecker HGP construction (`hgpMatrixX`, `hgpMatrixZ`, `isCSSPair_hgpMatrix`, bridge to `QuantumCoding.CSSCode.hgpCode`), block length `hgpBlockLength_eq` (with comparison lemmas `hgpBlockLength_ne_cross` / `hgpBlockLength_example`), explicit `6 × 13` binary matrices `(exHX, exHZ)`, all `16` overlap pairs and mod-`255` congruences (`ex_overlapSet_list`, `ex_congruences_mod_255`), and the `GF(256)` witness `exists_ex_gf256_cssCode`.
- [CanonicalSeparable.lean](Papers/arxiv_2510_25583/CanonicalSeparable.lean) (Section 4): canonical separable assignment (`csaMatrixX`, `csaMatrixZ`, `csaCSSCode`), arbitrary even-overlap orthogonality (`isCSSPair_csaMatrix_of_even_overlap`), codeword and logical-operator lifts (`csaLiftX`, `csaLiftZ`), characteristic-`2` subfield descent (`mem_generatedBy_of_map_mem_generatedBy`), distance bounds (`distX_csaCode_le`, `distZ_csaCode_le`, `minDist_csaCode_le`), and non-vacuity witnesses (`fourQubitCSSCode_csa_minDist_le`, `exists_csa_fourQubitCSSCode_galoisField`).
- `## Formalization Notes`: Notation alignment between `main.tex` (Section 4) and `TauCeti.CSSCode`.
