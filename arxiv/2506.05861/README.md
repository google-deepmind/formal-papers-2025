# Cubic Graphs with No Eigenvalues in `(-2, 0)` (`arXiv:2506.05861v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the complete spectral classification of finite cubic graphs having no adjacency eigenvalues in the open interval `(-2, 0)`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Formalization Notes

The notes below record minor statement and calculation discrepancies identified during the Lean 4 formalization of Krystal Guo and Gordon F. Royle, *"Cubic graphs with no eigenvalues in the interval (-2,0)"* (`arXiv:2506.05861v1`, 2025-06-06).

1. **Dodecahedron spectrum (`easypart.tex:10`, `arXiv:2506.05861v1`)**
   - **Source text**: In `easypart.tex:10`, the adjacency spectrum of the dodecahedron graph $D$ is written as
     $$\mathrm{sp}(D) = \{3, \sqrt{5}^{(3)}, 0^{(4)}, -2^{(4)}, -\sqrt{5}^{(3)}, 3\},$$
     which omits the eigenvalue $1$ (multiplicity $5$) and lists the eigenvalue $3$ twice (accounting for $15$ eigenvalues with multiplicity rather than $20$).
   - **Formalization witness (`Papers.arxiv_2506_05861`)**: In `Papers/arxiv-2506.05861/SporadicGraphsDodecahedron.lean`, `charpoly_adjMatrix_dodecahedronGraph` establishes that the real adjacency characteristic polynomial of `SimpleGraph.dodecahedronGraph` is
     $$(X - 3)(X^2 - 5)^3 (X - 1)^5 X^4 (X + 2)^4,$$
     `roots_count_one_dodecahedronGraph` proves that $1$ occurs as a root with multiplicity $5$, and `roots_count_three_dodecahedronGraph` proves that $3$ occurs as a simple root with multiplicity $1$.
   - **Sharp correction**: The corrected spectrum is $\{3, \sqrt{5}^{(3)}, 1^{(5)}, 0^{(4)}, -2^{(4)}, -\sqrt{5}^{(3)}\}$. Because $1 \notin (-2, 0)$, the conclusion that $D$ has no eigenvalues in $(-2, 0)$ remains true (`noEigenvaluesInOpenNegTwoZero_dodecahedronGraph`).

2. **Swapped determinant values in the girth-`6` minor (`hardpart.tex:62`, `arXiv:2506.05861v1`)**
   - **Source text**: In the proof of the girth-`6` lemma (`hardpart.tex:30-63`), for the $5 \times 5$ principal submatrix $M_{TT}(\alpha)$ on $T = \{u_0, u_1, u_3, u_4, v_0\}$ (`hardpart.tex:38-46`, where $\alpha = 1$ if $v_0 \sim v_3$ and $\alpha = 0$ otherwise), line `hardpart.tex:62` writes: *"This matrix has determinant $-48$ if $\alpha=0$ and $-12$ if $\alpha=1$"*. The two determinant values are transposed.
   - **Formalization witness (`Papers.arxiv_2506_05861`)**: In `Papers/arxiv-2506.05861/GirthSixSevenNine.lean`, `det_girth6Submatrix` proves $\det(\mathrm{girth6Submatrix}\ \alpha) = -12(1 + \alpha)^2$ for all $\alpha \in \mathbb{R}$, `det_girth6Submatrix_zero` proves `(girth6Submatrix 0).det = -12`, and `det_girth6Submatrix_one` proves `(girth6Submatrix 1).det = -48`.
   - **Sharp correction**: The matrix $M_{TT}(\alpha)$ has determinant $-12$ when $\alpha = 0$ and $-48$ when $\alpha = 1$. Since both determinants are strictly negative, $M(G)$ is not positive semidefinite in either case (`not_noEigenvaluesInOpenNegTwoZero_of_girth_six`).

## Source & Attribution

- **Title**: *Cubic graphs with no eigenvalues in the interval (-2,0)*
- **Author(s)**: Krystal Guo, Gordon F. Royle
- **Copyright**: Copyright © 2025 Krystal Guo, Gordon F. Royle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.05861v1 (`arXiv:2506.05861v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

- **Source version**: `arXiv:2506.05861v1` (submitted 2025-06-06), covering the full compiled source (`main.tex` through `\end{document}` and all `\input` section files).
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Main classification (`Papers.arxiv_2506_05861.mainresult`)**: A finite connected cubic graph `G` has no adjacency eigenvalues in `(-2, 0)` if and only if `G` is isomorphic to:
  - `cubicFamilyGraph n` (`X(n)`, `6n` vertices) for some `n ≥ 2`, or
  - one of the five sporadic cubic graphs: the `3`-prism `K₃ □ K₂`, the complete bipartite graph `K₃,₃` (`completeBipartiteGraph (Fin 3) (Fin 3)` / `SimpleGraph.completeEquipartiteGraph 2 3`), the Petersen graph (`SimpleGraph.petersenGraph`), the dodecahedron (`SimpleGraph.dodecahedronGraph`), or Tutte's `8`-cage (`tutteEightCage`, realized as the Levi incidence graph of the symplectic generalized quadrangle `W(2)`).
- **Componentwise generalization (`mainresult_components`)**: An arbitrary (possibly disconnected) finite cubic graph `G` has no eigenvalues in `(-2, 0)` if and only if each connected component `C.toSimpleGraph` is isomorphic to `cubicFamilyGraph n` (`n ≥ 2`) or one of the five sporadic graphs.
- **Joint non-vacuity (`classifiedGraphs_satisfy_mainresult`)**: Explicitly verifies that `cubicFamilyGraph n` (`n ≥ 2`) and each of the five sporadic graphs are finite, nonempty, `3`-regular, connected, and satisfy `NoEigenvaluesInOpenNegTwoZero`.

## Module Map

| Source section | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| `intro.tex` (Main Theorem) | `Papers/arxiv-2506.05861/Defs.lean`, `MainTheorem.lean` | `NoEigenvaluesInOpenNegTwoZero`, `cubicFamilyGraph`, `tutteEightCage`, `mainresult`, `mainresult_completeEquipartite`, `mainresult_components`, `classifiedGraphs_satisfy_mainresult` |
| `outline.tex` (Overview, Interlacing Lemma) | `SpectralMatrix.lean` | `mMatrix`, `mMatrix_apply_of_isRegularOfDegree_three`, `mMatrix_posSemidef_iff_noEigenvaluesInOpenNegTwoZero`, `not_noEigenvaluesInOpenNegTwoZero_of_det_submatrix_neg`, `exists_adjEigenvalues_in_Icc_of_submatrix` |
| `easypart.tex` (`5-14`, sporadic graphs) | `TutteEightCage.lean`, `SporadicGraphsDodecahedron.lean`, `SporadicGraphs.lean` | `charpoly_adjMatrix_threePrism`, `charpoly_adjMatrix_completeEquipartite_two_three`, `charpoly_adjMatrix_petersenGraph`, `charpoly_adjMatrix_dodecahedronGraph`, `charpoly_adjMatrix_tutteEightCage`, `noEigenvaluesInOpenNegTwoZero_*` |
| `easypart.tex` (Block-Circulant Theorem, Spectral Gap Theorem for `X(n)`) | `CirculantFamily.lean` | `det_of_isBlockCirculant`, `charpoly_adjMatrix_cubicFamilyGraph`, `adjEigenvalues_notMem_intervals_cubicFamilyGraph`, `noEigenvaluesInOpenNegTwoZero_cubicFamilyGraph` |
| `hardpart.tex` (`9-14`, corona & girth preliminaries) | `CycleWalks.lean`, `CycleCorona.lean` | `exists_cycleMap_of_isCycle`, `cycle_adj_iff_of_egirth`, `cycleCoronaSubgraph`, `thirdNeighbor`, `nonempty_iso_of_hom_injective_of_isRegularOfDegree` |
| `girth3.tex` (Two-Triangles Lemma, `3`-Prism Lemma, Quantitative Girth-`3` Lemma) | `GirthThree.lean` | `exists_adjEigenvalues_eq_neg_one_of_two_triangles`, `det_girth3Submatrix`, `girth3LeastEigenvalue_mem_Icc`, `nonempty_iso_threePrism_or_exists_adjEigenvalues_of_girth_three`, `nonempty_iso_threePrism_of_girth_three` |
| `girth4NEW.tex` (`K₃,₃` Edge Lemma, `C₁` Corona Lemma) | `GirthFourSubmatrix.lean`, `GirthFourGadget.lean`, `GirthFourHeadAvoidance.lean`, `GirthFourExtension.lean`, `GirthFourCorona.lean`, `GirthFour.lean` | `iso_completeEquipartiteGraph_two_three_of_isCoronaC3`, `not_isCoronaC2`, `c1lemma`, `girthFour_classification` |
| `girth5X.tex` (Girth-`5` Theorem, Degree-`1` Obstruction Lemma, `X₅`/`X₆` Lemma, `X₉`/`X₁₁` Lemma) | `GirthFiveCorona.lean`, `GirthFiveDodecahedron.lean`, `GirthFiveConfigs.lean`, `GirthFiveSubmatrix.lean`, `GirthFive.lean` | `strongOpenNeighborhood`, `thickeningSubgraph`, `girth5ConfigGraph`, `not_girth5Config_x0_x2_x3_x4_x8_x10_x12`, `not_girth5Config_x9_x11`, `not_girth5Config_x5_x6`, `nonempty_iso_petersenGraph_or_dodecahedronGraph_of_girth_five` |
| `hardpart.tex` (`26-156`, girth `6`, `7`) & `girth9plus.tex` | `GirthSixSevenNine.lean` | `det_girth6Submatrix`, `not_noEigenvaluesInOpenNegTwoZero_of_girth_six`, `not_noEigenvaluesInOpenNegTwoZero_of_girth_seven`, `not_noEigenvaluesInOpenNegTwoZero_of_nine_le_girth` |
| `hardpart.tex` (`158-479`, girth `8`) | `GirthEightCageScaffold.lean`, `GirthEight.lean` | `det_girth8Submatrix_zero`, `existsUnique_commonNeighbor_antipodal_thirdNeighbor`, `tutteModelGraph`, `nonempty_iso_tutteModelGraph_tutteEightCage`, `nonempty_iso_tutteEightCage_of_girth_eight` |
