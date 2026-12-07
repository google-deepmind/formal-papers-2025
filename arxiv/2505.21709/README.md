# Formalization of *Module structure of the Lie algebra $W_n(K)$ over $sl_n(K)$*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Y. Chapovskyi and A. Petravchuk,
*Module structure of the Lie algebra $W_n(K)$ over $sl_n(K)$* (`arXiv:2505.21709`).

## Scope

All compiled definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2505.21709`
(`main.tex`) are formalized in `namespace Papers.arxiv_2505_21709`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using
canonical Mathlib and TauCeti carriers (`MvPolynomial (Fin n) K`, `Derivation`,
`Matrix (Fin n) (Fin n) K`, `LieAlgebra.SpecialLinear.sl (Fin n) K`, and TauCeti's
highest-weight theory for semisimple and general linear Lie algebras).

## Formalization Notes

See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Module structure of the Lie algebra $W_n(K)$ over $sl_n(K)$*
- **Author(s)**: Y. Chapovskyi, A. Petravchuk
- **Copyright**: Copyright © 2025 Y. Chapovskyi, A. Petravchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.21709 (`arXiv:2505.21709v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Paper Correspondence

| Module | Paper Section / Result | Main Declarations |
| --- | --- | --- |
| `Papers/arxiv_2505_21709/Defs.lean` | §1 (lines 96–128), Lemma 1 (`lm:l1`, lines 133–141), Lemma 2 (`lm:l2`, lines 143–153), Prop. 1(2) | `Wn`, `euler`, `divergence`, `divergence_add`, `divergence_sub`, `divergence_smul`, `divergence_lie`, `euler_apply_of_isHomogeneous`, `lie_euler_of_mem_homComp`, `divergence_smul_euler`, `homComp`, `directSum_isInternal_homComp`, `W0Subalgebra`, `glEquivW0`, `M0Subalgebra`, `slEquivM0`, `divFreeSubmodule`, `eulerMultSubmodule`, `affineSubalgebra`, `constDivSubalgebra`, `lieBracketSubmodule` |
| `Papers/arxiv_2505_21709/SemisimpleLemma.lean` | Lemma 3 (`lm:l3`, lines 165–177) | `exists_maximal_vector_of_isKilling`, `isIrreducible_of_unique_maximal_vector`, `eq_bot_or_eq_left_or_eq_right_of_isIrreducible_prod`, `eq_bot_or_eq_or_eq_or_top_of_isCompl_isIrreducible`, `isIrreducible_of_unique_glHighestWeightVector`, `isIrreducible_sl_of_unique_glHighestWeightVector`, `nonempty_slEquiv_iff_exists_add_const_of_isGlHighestWeightVector` |
| `Papers/arxiv_2505_21709/MaximalVectors.lean` | Lemma 4 (`lm:l4`, lines 179–260), Theorem 1 maximal-vector analysis (lines 288–404) | `eulerMaxVec`, `divFreeMaxVec`, `lemma4_upperTriangular_annihilated`, `eq_smul_eulerMaxVec_add_smul_divFreeMaxVec`, `isCompl_divFree_eulerMult`, `eq_smul_divFreeMaxVec_of_mem_divFree`, `eq_smul_eulerMaxVec_of_mem_eulerMult` |
| `Papers/arxiv_2505_21709/MainDecomposition.lean` | Theorem 1 (`Th1`, lines 262–408), Proposition 2 (lines 463–473) | `GlModuleOfW0`, `theorem1_homComp_decomp`, `theorem1_homComp_decomp_sl`, `isEmpty_divFree_M0Equiv_of_ne`, `isEmpty_eulerMult_M0Equiv_of_ne`, `nonempty_divFree_M0Equiv_eulerMult_iff`, `isEmpty_divFree_W0Equiv_eulerMult`, `eq_bot_or_eq_divFree_or_eq_eulerMult_or_eq_homComp` |
| `Papers/arxiv_2505_21709/BracketProducts.lean` | Proposition 1 (`products`, lines 411–452), Corollary 1 (lines 454–461) | `finrank_homComp`, `finrank_eulerMult`, `finrank_divFree_mul`, `finrank_divFree`, `lieBracket_divFree_divFree`, `lieBracket_eulerMult_self`, `lieBracket_eulerMult_eulerMult_of_ne`, `lieBracket_divFree_eulerMult_zero_zero`, `lieBracket_divFree_eulerMult_zero_pos`, `lieBracket_divFree_eulerMult_pos_zero`, `lieBracket_divFree_eulerMult_pos_pos`, `lieBracket_neg_one_eulerMult`, `lieBracket_homComp_zero_zero`, `lieBracket_homComp_neg_one_neg_one`, `corollary1_lieBracket_homComp` |
| `Papers/arxiv_2505_21709/Generation.lean` | Theorem 2 (`Th2`, lines 479–496), Corollary 2 (lines 501–503) | `homPart_mem_of_euler_mem`, `affineSupEulerMultOne`, `affineSupEulerMultOne_ne_top`, `mem_eulerMultWnSubmodule_iff_exists_smul_euler`, `theorem2_lieSpan_affine_eq_top_iff`, `corollary2_isCoatom_constDivSubalgebra`, `nonvacuity_algebraicClosure_rat` |
| `Papers/arxiv_2505_21709.lean` | Umbrella export | Publicly imports all modules above |
