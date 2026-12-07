# Four Plane Unit Vectors Generate a $3$-Colorable Graph (`arXiv:2511.10813`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2511.10813` (submitted `2025-11-13`, `paper.tex`).

## Source & Attribution

- **Title**: *Four plane unit vectors generate a $3$-colorable graph*
- **Author(s)**: Katherine Eng, Timothy Harris, Mike Krebs, Mason Meeks, Claudia Maria Schmidt
- **Copyright**: Copyright © 2025 Katherine Eng, Timothy Harris, Mike Krebs, Mason Meeks, Claudia Maria Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10813 (`arXiv:2511.10813v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate propositions, main theorems, planar unit-distance embeddings, and errata counterexamples in `Papers.arxiv_2511_10813` are completely proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

All declarations reside strictly inside `namespace Papers.arxiv_2511_10813` and interoperate with canonical shared structures from Mathlib and `PaperLib`:
- `PaperLib.Combinatorics.SmallUnitDistance.Basic` (`SimpleGraph.unitDistGraph`, `SimpleGraph.UnitDistEmbedding`, `SimpleGraph.chromaticNumber_mono_of_hom`, `SimpleGraph.Colorable.of_hom`, `SimpleGraph.Copy`)
- `PaperLib.Combinatorics.SmallUnitDistance.MoserSpindle` (`SimpleGraph.moserSpindle`, `SimpleGraph.chromaticNumber_moserSpindle`, `SimpleGraph.moserSpindlePoint`, `SimpleGraph.four_le_chromaticNumber_unitDistGraph_plane`)
- `PaperLib.Combinatorics.SimpleGraph.DistanceLayerColoring` (`SimpleGraph.colorable_iff_forall_finite_induce`, `SimpleGraph.exists_connected_induce_ncard_neighborSet_ge_of_not_colorable`)

Seven printed statement discrepancies in Section 4 (as well as standing tacit domain hypotheses in Section 2, Section 3, and Proposition 4.1) are repaired in the formalization and verified with explicit counterexamples in `Errata.lean` (see [Formalization Notes](#formalization-notes)). Additionally, `exists_preModifiedHNF` (Proposition 4.11) is proved in the strictly stronger form requiring only `HasNoZeroRows M` and `Matrix.rank (M.map (Int.castRingHom ℚ)) = 2` (since full rank implies `HasNoZeroCols M` and looplessness is unneeded for the normal-form reduction).

## Module & Theorem Inventory

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| Section 1: Heuberger matrices & SACGs | `heubergerSubgroup`, `sacgGroup`, `sacgGenSet`, `sacgGraph`, `IsHeubergerMatrix`, `cayleyIsoSacgGraph`, `HasLoops`, `IsSignedPermMatrix`, `IsUnimodular` | `Defs.lean` |
| Section 1: Unit vector Cayley graphs & $\chi_{\max}(n)$ | `unitVectorGroup`, `unitVectorCayleyGraph`, `chiMax` | `Defs.lean` |
| Section 4, Def 4.5 | `IsModifiedHNF` | `Defs.lean` |
| Section 4, Def 4.10 | `collapseMatrix12`, `collapseMatrix23`, `collapseMatrix34`, `IsPreModifiedHNF` | `Defs.lean` |
| Section 2 (line 243): Lower-triangular minor | `exists_unimodular_lowerTriangular`, `exists_unimodular_row_gcd` | `LowerTriangular.lean` |
| Section 2, Prop 2.1 | `heubergerSubgroup_mul_unimodular`, `sacgGraph_mul_unimodular`, `sacgGraph_signedPerm_mul`, `sacgGraph_permCols`, `sacgGraph_negCol`, `sacgGraph_addCol` | `SACGPrelims.lean` |
| Section 2, Prop 2.2 | `sacgGraph_deleteZeroCol`, `sacgGraph_deleteZeroCol_iso`, `exists_fullRank_heubergerSubgroup_eq` | `SACGPrelims.lean` |
| Section 2, Prop 2.3 | `chromaticNumber_deleteZeroRow` (with explicit `0 < m`, `¬ HasLoops M`) | `SACGPrelims.lean` |
| Section 2 (line 268): Finiteness criterion | `sacgGroup_finite_iff` | `SACGPrelims.lean` |
| Section 2, Prop 2.4 | `tomato_cage_loops`, `tomato_cage_even`, `tomato_cage_odd` | `ColoringTools.lean` |
| Section 4, Prop 4.1 | `sacgGraph_rowSum_hom`, `sacgGraph_rowCollapse_hom`, `sacgGraph_collapse12_hom`, `sacgGraph_collapse23_hom`, `sacgGraph_collapse34_hom` | `ColoringTools.lean` |
| Section 4, Prop 4.2 | `hasLoops_iff_stdBasis_mem` | `ColoringTools.lean` |
| Section 4, Prop 4.3 | `isBipartite_iff_even_colSum`, `chromaticNumber_eq_two_iff_even_colSum` | `ColoringTools.lean` |
| Section 4, Example 4.4 | `example_9_21_1_4_chromaticNumber` | `ColoringTools.lean` |
| Section 4, Thm 4.6 | `exists_modifiedHNF`, `hasLoops_iff_of_isModifiedHNF`, `chromaticNumber_eq_two_of_isModifiedHNF`, `IsExceptionalMHNF`, `chromaticNumber_eq_four_of_isExceptionalMHNF` | `ModifiedHNF.lean` |
| Section 4, Thm 4.6 (non-exceptional $\chi = 3$) | `step5_shift_and_bound`, `step5_main`, `colorable_three_of_isModifiedHNF_nonexceptional`, `chromaticNumber_of_isModifiedHNF` | `ModifiedHNFStep5.lean`, `ModifiedHNFColoring.lean` |
| Section 4, Lem 4.7 | `almost_mHNF_lemma` | `ModifiedHNFColoring.lean` |
| Section 4, Lem 4.8 | `three_divisible_row_lemma` | `ModifiedHNF.lean` |
| Section 4, Lem 4.9 | `triTriangleMatrix`, `IsTriTriangleFour`, `triTriangle_chromaticNumber`, `chromaticNumber_eq_four_of_isTriTriangleFour` | `TriTriangle.lean` |
| Section 4, Errata counterexamples | `erratum_thm4_6_iii_pos_sign`, `erratum_thm4_6_iv_neg_sign`, `erratum_thm4_6_k_zero_loops`, `erratum_thm4_6_vi_k_one_a_one`, `erratum_lem4_9_zero_y42`, `erratum_def4_10_A34_typo`, `erratum_prop4_11_rank_one` | `Errata.lean` |
| Section 4, Prop 4.11 (`exists_preModifiedHNF`) | `exists_preModifiedHNF` (with explicit rank-2 hypothesis) | `PreModifiedHNF.lean` |
| Section 5, Lem 5.1 & Case 1 | `four_by_two_three_divisible_row_lemma`, `thm_main_case1`, `thm_main_case1_pair` | `PreModifiedHNF.lean` |
| Sections 5–6: Cases $e_1$, (v), (i)–(iv)/(vi) | `thm_main_case_e1`, `thm_main_case3_v`, `thm_main_case2_v`, `thm_main_case3_vi_gen`, `thm_main_case2_3_exc_i_to_iv_or_vi`, `thm_main_case2_exc_i_to_iv_or_vi` | `CaseE1.lean`, `CaseV.lean`, `CaseVI.lean` |
| Section 1, Thm 1.2 | `thm_main_colorable_or_triTriangle`, `thm_main` | `MainTheorem.lean` |
| Section 3 & Section 1, Cor 1.1 | `chiMax_mono`, `unitVectorCayleyGraph_fin1_chromaticNumber`, `unitVectorCayleyGraph_fin2_chromaticNumber`, `unitVectorCayleyGraph_fin3_colorable_three`, `unitVectorCayleyGraph_fin4_colorable_three`, `cor_main` | `UnitVectors.lean` |
| Section 1 (lines 186–188): Planar embeddings, de Bruijn–Erdős & Moser spindle | `connected_finite_unitDist_subgraph_unitVectorCayleyGraph`, `chromaticNumber_unitDistGraph_plane_eq_chiMax_of_large`, `four_le_chiMax_seven` | `UnitVectors.lean` |

## Verification Commands

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2511_10813'
```

## Formalization Notes

This document records statement discrepancies and standing tacit hypotheses identified during the Lean 4 formalization of `arXiv:2511.10813` (*Four plane unit vectors generate a $3$-colorable graph*, submitted `2025-11-13`, `paper.tex`), together with machine-checked counterexamples in [Errata.lean](Papers/arxiv_2511_10813/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Verified Counterexamples (`Errata.lean`)

1. **Theorem 4.6(3)(iii) sign choice (`\label{chi-of-mHNF}`, `paper.tex:397`)** — *`erratum_thm4_6_iii_pos_sign`*
   - **Printed statement**: Lists the bottom row of exceptional case `(iii)` as $(-1 \pm 3k,\; 2 + 3k)$.
   - **Discrepancy**: With the $+3k$ sign choice at $k = 1$, the matrix
     $$M = \begin{pmatrix} 1 & 0 \\ -1 & 2 \\ 2 & 5 \end{pmatrix}$$
     is in modified Hermite Normal Form and generates a loopless SACG, yet $\chi(M^{\mathrm{SACG}}) = 3 \neq 4$ (witnessed by the rational-interval coloring $\alpha = (2/5, 1/3, 7/15)$).
   - **Formalized statement**: `IsExceptionalMHNF` uses $(-1 - 3k,\; 2 + 3k)$ with $k \ge 1$.

2. **Theorem 4.6(3)(iv) sign choice (`\label{chi-of-mHNF}`, `paper.tex:405`)** — *`erratum_thm4_6_iv_neg_sign`*
   - **Printed statement**: Lists the bottom row of exceptional case `(iv)` as $(-1 \pm 3k,\; -2 + 3k)$.
   - **Discrepancy**: With the $-3k$ sign choice at $k = 2$, the matrix
     $$M = \begin{pmatrix} 1 & 0 \\ -1 & -2 \\ -7 & 4 \end{pmatrix}$$
     is in modified Hermite Normal Form and generates a loopless SACG, yet $\chi(M^{\mathrm{SACG}}) = 3 \neq 4$ (witnessed by $\alpha = (2/3, 35/54, 31/54)$).
   - **Formalized statement**: `IsExceptionalMHNF` uses $(-1 + 3k,\; -2 + 3k)$ with $k \ge 1$.

3. **Theorem 4.6(3)(i), (ii), (v) at $k = 0$ (`\label{chi-of-mHNF}`, `paper.tex:379-412`)** — *`erratum_thm4_6_k_zero_loops`*
   - **Printed statement**: Quantifies over $k \in \N$.
   - **Discrepancy**: Under the convention $0 \in \mathbb{N}$, setting $k = 0$ in cases `(i)`, `(ii)`, and `(v)` produces matrices whose first column is $e_1$, so each corresponding SACG has loops and chromatic numbers $2$, $2$, and $\le 3$ rather than $4$.
   - **Formalized statement**: `IsExceptionalMHNF` requires $1 \le k$ (matching positive integers $\mathbb{Z}_{\ge 1}$).

4. **Theorem 4.6(3)(vi) at $(k, a) = (1, \pm 1)$ (`\label{chi-of-mHNF}`, `paper.tex:379, 413-418`)** — *`erratum_thm4_6_vi_k_one_a_one`*
   - **Printed statement**: States $3 \nmid a$ without excluding $(k, a) = (1, \pm 1)$.
   - **Discrepancy**: At $(k, a) = (1, 1)$ (and symmetrically $(1, -1)$), the matrix
     $$M = \begin{pmatrix} 1 & 0 \\ -1 & 1 \\ -1 & 1 \end{pmatrix}$$
     fails modified Hermite Normal Form condition (6) ($-|1| \le 2(-1)$ fails), generates an SACG with loops (since $(1,0,0)^t = M (1, 1)^t$), and has chromatic number $2 \neq 4$.
   - **Formalized statement**: `IsExceptionalMHNF` requires $1 \le k$, $3 \nmid a$, and $\neg(k = 1 \land (a = 1 \lor a = -1))$.

5. **Lemma 4.9 missing $y_{42} \neq 0$ hypothesis (`\label{tri-triangle}`, `paper.tex:454-473`)** — *`erratum_lem4_9_zero_y42`*
   - **Printed statement**: States that for a loopless tri-triangle matrix, $\chi(X) = 4$ if $|y_{42}| = 1$ and $3 \mid y_{12} + y_{22} + y_{32}$, and $3$ otherwise.
   - **Discrepancy**: When $y_{42} = 0$, the condition $|y_{42}| = 1$ fails, yet the loopless matrix
     $$M = \begin{pmatrix} 1 & 0 \\ 1 & 2 \\ 1 & 2 \\ 0 & 0 \end{pmatrix}$$
     generates an SACG containing a $K_4$ subgraph and having $\chi(M^{\mathrm{SACG}}) = 4 \neq 3$ (the fourth row contributes an additional independent generator in a bipartite parity component, matching Section 4.4's nonzero-entry assumption).
   - **Formalized statement**: `triTriangle_chromaticNumber` adds the explicit hypothesis `y42 ≠ 0`.

6. **Definition 4.10 printed typo in $A_{3,4}$ (`\label{def:pMHNF}`, `paper.tex:493-497`)** — *`erratum_def4_10_A34_typo`*
   - **Printed statement**: Displays $A_{3,4}$ with second row $(0, 0, 1, 0)$ instead of $(0, 1, 0, 0)$.
   - **Discrepancy**: With second row $(0, 0, 1, 0)$, $A_{3,4} M$ zeroes out row 2 of $M$ and duplicates row 3 instead of collapsing rows 3 and 4 as described in the surrounding text (`paper.tex:509, 601-605`).
   - **Formalized statement**: `collapseMatrix34` uses second row $(0, 1, 0, 0)$.

7. **Proposition 4.11 missing full-rank hypothesis (`paper.tex:511-513`)** — *`erratum_prop4_11_rank_one`*
   - **Printed statement**: Claims every $4 \times 2$ integer matrix with no zero rows, no zero columns, and no loops transforms via $P M U$ into pre-modified Hermite Normal Form.
   - **Discrepancy**: Without requiring $\operatorname{rank}(M) = 2$ (which Section 2 adopts as a standing reduction), the rank-$1$ matrix
     $$M = \begin{pmatrix} 2 & 2 \\ 4 & 4 \\ 6 & 6 \\ 8 & 8 \end{pmatrix}$$
     has no zero rows, no zero columns, and no loops, yet no signed permutation matrix $P$ and unimodular matrix $U$ satisfy `IsPreModifiedHNF (P * M * U)` (any row-collapse of $P M U$ has rank $1$ with no zero rows and top-right entry $0$, forcing its second column to vanish and violating `HasNoZeroCols`).
   - **Formalized statement**: `exists_preModifiedHNF` explicitly requires `Matrix.rank (M.map (Int.castRingHom ℚ)) = 2` (under which `HasNoZeroRows M` alone suffices).

### Standing Hypotheses Made Explicit

- **Proposition 2.3 (`\label{thm:delete-zero-rows}`, `paper.tex:252-253`)**: Deleting a zero row preserves $\chi(M^{\mathrm{SACG}})$ provided $M$ has at least $2$ rows (so the reduced matrix is non-empty; encoded as `m + 1` with `0 < m`) and $M$ has no loops (`¬ HasLoops M`, excluding a $1 \times r$ loop matrix vs. $0 \times r$ loop-free vertex); both are explicit in `chromaticNumber_deleteZeroRow`.
- **Proposition 2.4 (`\label{thm:tomato-cage}`, `paper.tex:261-264`)**: In the even-column-sum case (`tomato_cage_even`), `0 < m` is made explicit (a $0 \times 1$ matrix has column sum $0$ and chromatic number $1 \neq 2$).
- **Proposition 4.1 (`\label{homomorphism-theorem}`, `paper.tex:316-318`)**: Because Lean's `SimpleGraph` is irreflexive, the row-collapse graph homomorphism requires the collapsed target matrix to have no loops (`¬ HasLoops M'`, satisfied whenever the target is non-trivial/irreflexive); this is explicit in `sacgGraph_rowSum_hom`, `sacgGraph_rowCollapse_hom`, `sacgGraph_collapse12_hom`, `sacgGraph_collapse23_hom`, and `sacgGraph_collapse34_hom`.
- **Section 3 rank case split (`paper.tex:285-307`)**: When passing to a full-rank $m \times r$ Heuberger matrix for $n \in \{1, 2, 3, 4\}$ unit vectors, the case $r = 0$ (linearly independent generators over $\mathbb{Z}$, yielding a bipartite free abelian Cayley graph with $\chi = 2$) is omitted in the paper's prose ($r = 1, 2, 3, 4$) and handled explicitly across `unitVectorCayleyGraph_fin1_chromaticNumber`, `unitVectorCayleyGraph_fin2_chromaticNumber`, `unitVectorCayleyGraph_fin3_colorable_three`, and `unitVectorCayleyGraph_fin4_colorable_three`.
