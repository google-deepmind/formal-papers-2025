# Chromatic Numbers of Rank-Two Abelian Cayley Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mike Krebs and Alejandro Leyva, *"Chromatic numbers of rank-two Abelian Cayley graphs"* (`arXiv:2511.03028`, *Graphs and Combinatorics*, 2026).

All 21 compiled definitions, lemmas, theorems, corollaries, and conjectures in `main.tex`—including the previously cited classifications for Heuberger circulants, $2 \times 2$, $3 \times 2$, and $4 \times 2$ Heuberger matrices as well as the paper's $5 \times 2$ base case and $m \ge 5$ induction—are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions.

## Formalization Notes

Source: Mike Krebs and Alejandro Leyva, *"Chromatic numbers of rank-two Abelian Cayley graphs"*, `arXiv:2511.03028` (`main.tex`).

## Source & Attribution

- **Title**: *Chromatic numbers of rank-two Abelian Cayley graphs*
- **Author(s)**: Mike Krebs, Alejandro Leyva
- **Copyright**: Copyright © 2026 Mike Krebs, Alejandro Leyva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03028v1 (`arXiv:2511.03028v1`); DOI: https://doi.org/10.1007/s00373-026-03080-2; *Graphs and Combinatorics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

All declarations live strictly in `namespace Papers.arxiv_2511_03028` and are re-exported by `Papers/arxiv-2511.03028.lean`. Standardized Abelian Cayley graphs (SACGs) are built directly on Mathlib's `QuotientAddGroup` (`(Fin m → ℤ) ⧸ colSpan M`), `SimpleGraph.circulantGraph`, `SimpleGraph.chromaticNumber`, and `SimpleGraph.IsBipartite`.

| Module | Role |
|:--- |:--- |
| `Papers/arxiv-2511.03028/Defs.lean` | Core definitions: Cayley graphs, `SACGGroup`, `sacgSimpleGraph`, `SACGChromaticNumber`, `SACGLoop`, `SACGBipartite`, `SACGHom`, `SACGIso`, `heubergerCirculant`, `IsMHNF`, `MainConjecture` |
| `Papers/arxiv-2511.03028/Basic.lean` | Section 1.2 preliminaries: loop/bipartiteness criteria, isomorphism and homomorphism matrix moves, zero-row deletion, Theorem 1.9 (Tomato Cage), and Lemma 2.1 (`1 × r`) |
| `Papers/arxiv-2511.03028/MainInduction.lean` | Section 3.1 Lemma 3.1 (`rowdiv3`), Section 3.2 induction step for `m ≥ 5`, and rank-1 case of Conjecture 1.2 |
| `Papers/arxiv-2511.03028/CirculantAux.lean` | Auxiliary 3-coloring constructions and discrete 2-runner lemmas for Heuberger circulants $C_n(a, b)$ |
| `Papers/arxiv-2511.03028/HeubergerCirculant.lean` | Theorem 2.3: Heuberger's complete chromatic-number classification of $C_n(a, b)$ |
| `Papers/arxiv-2511.03028/MHNF.lean` | Modified Hermite Normal Form (`IsMHNF`) reduction for $3 \times 2$ matrices and 3-colorability obstructions (`lShaped_not_colorable_three`, `exceptional3x2_not_colorable_three`, `exceptional4x2_not_colorable_three`) |
| `Papers/arxiv-2511.03028/TwoByTwo.lean` | Theorem 2.4: complete chromatic-number classification of $2 \times 2$ Heuberger matrices |
| `Papers/arxiv-2511.03028/DimThree.lean` | Lemma 2.5 (L-shaped $3 \times 2$ matrices), Theorem 2.7 (complete $3 \times 2$ MHNF classification), and Corollary 2.8 |
| `Papers/arxiv-2511.03028/DimFour.lean` | Lemma 2.9 ($4 \times 2$ matrix with a 3-divisible row) and Theorem 2.10 (complete $4 \times 2$ classification) |
| `Papers/arxiv-2511.03028/MainTheorem.lean` | Theorem 3.2 ($5 \times 2$ base case), Theorem 1.1 (`main_theorem` and `main_theorem_simpleGraph`), rank-2 case of Conjecture 1.2, and concrete non-vacuity witnesses |
| `Papers/arxiv-2511.03028.lean` | Umbrella module re-exporting all submodules |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2511_03028.*`) | Module |
|:--- |:--- |:--- |
| Theorem 1.1 (`thm:main`, L197–199) | `main_theorem`, `main_theorem_simpleGraph` | `MainTheorem.lean` |
| Conjecture 1.2 (`conjecture`, L209–210) | `MainConjecture` | `Defs.lean` |
| Remark (`r = 1, 2`, L212) | `mainConjecture_rank_one`, `mainConjecture_rank_two` | `MainInduction.lean`, `MainTheorem.lean` |
| Lemma 1.3 (`lem:loops`, L222–224) | `sacgLoop_iff`, `sacgLoop_iff_exists_coeff` | `Basic.lean` |
| Lemma 1.4 (`lem:isomorphisms`, L227–237) | `sacgIso_permCols`, `sacgIso_negCol`, `sacgIso_addColMul`, `sacgIso_deleteRedundantCol`, `sacgIso_permRows`, `sacgIso_negRow`, `sacgIso_mul_unimodular`, `sacgIso_signedPerm_mul`, `sacgIso_signedPerm_mul_unimodular` | `Basic.lean` |
| Lemma 1.5 (`lem:general-upper-bound`, L245–247) | `cayleyChromaticNumber_le_of_hom`, `sacgChromaticNumber_le_of_hom` | `Defs.lean` |
| Lemma 1.6 (`lem:homomorphisms`, L253–263) | `sacgHom_of_iso`, `sacgHom_trans`, `sacgHom_of_colSpan_le`, `sacgHom_divCol`, `sacgHom_of_signedRowMerge`, `sacgHom_collapseTopTwo`, `sacgHom_collapseRows`, `sacgHom_appendCol`, `sacgHom_appendZeroRow` | `Defs.lean`, `Basic.lean` |
| Lemma 1.7 (`lem:delete-zero-row`, L265–267) | `sacgChromaticNumber_deleteZeroRow` | `Basic.lean` |
| Lemma 1.8 (bipartiteness, L278–280) | `sacgBipartite_iff_even_colSum` | `Basic.lean` |
| Theorem 1.9 (Tomato Cage, `thm:tomato`, L284–290) | `tomato_cage_theorem` | `Basic.lean` |
| Lemma 2.1 (`1 × r`, L297–299) | `one_by_r_sacg_chromaticNumber` | `Basic.lean` |
| Definition 2.2 (Heuberger circulant, L303–305) | `heubergerCirculant`, `IsHeubergerCirculantParams` | `Defs.lean` |
| Theorem 2.3 (Heuberger, L309–320) | `heuberger_circulant_chromaticNumber` | `HeubergerCirculant.lean` |
| Theorem 2.4 (`thm:two-by-two`, L326–339) | `two_by_two_chromaticNumber`, `exists_lowerTriangular_iso_2x2` | `TwoByTwo.lean` |
| Lemma 2.5 (`lemma-L-shaped`, L345–366) | `lShaped_chromaticNumber` | `DimThree.lean` |
| Definition 2.6 (MHNF, L370–388) | `IsMHNF`, `exists_mhnf_iso`, `exists_mhnf_or_rankOne_iso` | `Defs.lean`, `MHNF.lean` |
| Theorem 2.7 (`3by2`, L391–416) | `three_by_two_chromaticNumber`, `IsExceptional3x2` | `DimThree.lean`, `MHNF.lean` |
| Corollary 2.8 (`cor:3-by-2-three-div-row`, L422–424) | `three_by_two_three_div_row` | `DimThree.lean` |
| Lemma 2.9 (`lem:4-by-2-three-div-row`, L430–432) | `four_by_two_three_div_row` | `DimFour.lean` |
| Theorem 2.10 (`thm:four-by-two`, L436–442) | `four_by_two_chromaticNumber`, `IsExceptional4x2Form` | `DimFour.lean` |
| Lemma 3.1 (`rowdiv3`, L454–456) | `exists_row_div_three_or_sum_sub_div_three` | `MainInduction.lean` |
| Theorem 3.2 (`thm:base-case-for-main-thm`, L463–465) | `five_by_two_sacg_chromaticNumber` | `MainTheorem.lean` |
| Section 3.2 (`m > 5` induction, L617–669) | `sacgChromaticNumber_eq_three_step`, `sacgChromaticNumber_eq_three_of_ge_five_of_base` | `MainInduction.lean` |
