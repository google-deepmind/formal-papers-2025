# On the Computation of Kronecker Coefficients I: Column-Row Polytopes (`arXiv:2510.16278v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ernesto Vallejo and Pedro David Sánchez Salazar, *On the computation of
Kronecker coefficients I: column-row polytopes* (`arXiv:2510.16278v2`). All definitions, theorems,
lemmas, propositions, corollaries, examples, and remarks in the compiled source are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or
`sorry`s.

## Source & Attribution

- **Title**: *On the computation of Kronecker coefficients I: column-row polytopes*
- **Author(s)**: Ernesto Vallejo, Pedro David Sánchez Salazar
- **Copyright**: Copyright © 2026 Ernesto Vallejo, Pedro David Sánchez Salazar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16278 (`arXiv:2510.16278v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Library Background

- [`PaperLib/Combinatorics/Young/ColumnInsertion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/ColumnInsertion.lean):
  canonical tableaux `YoungDiagram.canonicalRows`, column reading words
  `SemistandardYoungTableau.colWord`, Schensted column insertion equivalence `Plactic.colInsertEquiv`,
  column-bumping monotonicity, and Fulton's reverse lattice word characterization
  `YoungDiagram.insertionTableau_eq_canonicalRows_iff`.
- [`PaperLib/Combinatorics/Young/TwoColumnBumping.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/TwoColumnBumping.lean) and
  [`PaperLib/Combinatorics/Young/TableauProduct.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/TableauProduct.lean):
  rightmost-cell corner extraction on skew tableaux, two-column bumping monotonicity, and
  Fulton's tableau-product Littlewood–Richardson bijection `SemistandardYoungTableau.prodLREquiv`.
- [`PaperLib/Combinatorics/Young/MatrixRSK.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/MatrixRSK.lean):
  two-line lexicographic arrays `Matrix.toTwoLineArray`, RSK correspondence on nonnegative integer
  matrices `Matrix.rskRowsEquiv`, vertical block stacking `Matrix.revColStack`, and RSK transpose
  symmetry.
- [`PaperLib/Combinatorics/Young/KostkaMatrix.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Young/KostkaMatrix.lean):
  Kostka matrix `Nat.Partition.kostkaMatrix`, inverse Kostka matrix `Nat.Partition.invKostkaMatrix`,
  unitriangularity and dominance vanishing, permutation-character inversion, and dominance
  monotonicity of Kostka numbers.

## Paper Module Map

All paper declarations live in `namespace Papers.arxiv_2510_16278` and are re-exported by
[`Papers/arxiv_2510_16278.lean`](Papers/arxiv_2510_16278/).

| Module | Paper Section / Results | Key Declarations |
|---|---|---|
| [`Defs.lean`](Papers/arxiv_2510_16278/Defs.lean) | Sections 2, 4, 5, 6, 8, 9 (carriers, polytopes, reduced sums, faces) | `partVec`, `IsWeakComp`, `IsComp`, `LRMultitableau`, `LRMultitableauPair`, `lrMultitableauCount`, `Tensor3`, `matCol`, `matRow`, `marginalAffineSpace`, `transportPolytope`, `contingencyTables`, `crCone`, `crPolytope`, `intPointCount`, `HoldsColIneqC`, `HoldsRowIneqR`, `facesPlus`, `facesMinus` |
| [`WordInsertion.lean`](Papers/arxiv_2510_16278/WordInsertion.lean) | Sections 3 & 10: Lemma 3.1 (`lema:cano-palabra`), Main Lemma 3.2 (`lema:cano-cano`), Corollary 3.3 (`coro:cano-cano`) | `insertionTableau_eq_canonicalRows_iff_of_partVec`, `rskRowsEquiv_fst_eq_canonicalRows_iff`, `rskRowsEquiv_snd_eq_canonicalRows_iff`, `rskRowsEquiv_eq_canonicalRows_iff`, `coro_cano_cano_antidiag_nonzero_false`, `not_antidiag_nonzero_of_canonical_rsk` |
| [`RobinsonTaulbee.lean`](Papers/arxiv_2510_16278/RobinsonTaulbee.lean) | Section 2: eqs. `(2.2)`–`(2.4)` (`ecua:liri caracter`, `ecua:liri number`), Robinson–Taulbee formula (`ecua:robinson-taulbee`, repaired `ecua:kron-rt`) | `compPermChar`, `lrMultitableauCount_eq_characterPairing`, `lrMultitableauCount_comp_perm`, `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_pairing`, `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_lrMultitableauCount`, `ecua_kron_rt_literal_false` |
| [`ColumnRowPolytopes.lean`](Papers/arxiv_2510_16278/ColumnRowPolytopes.lean) | Sections 4 & 5: Theorem 4.1 (`teor:rsk-3`), Propositions 5.1–5.2 (`prop:column-conditions`, `prop:row-conditions`), Theorem 5.4 (`teor:cr-poli`) | `contingencyTablesEquiv`, `contingencyTablesEquiv_spec`, `contingencyTablesEquiv_transpose3`, `contingencyTablesEquiv_P_eq_canonicalRows_iff`, `contingencyTablesEquiv_Q_eq_canonicalRows_iff`, `crPolytopeIntEquiv`, `lrMultitableauCount_eq_intPointCount_crPolytope` |
| [`KroneckerBounds.lean`](Papers/arxiv_2510_16278/KroneckerBounds.lean) | Section 5: Theorem 5.5 (`teor:kron-alternante`), Remark 5.6, Corollaries 5.7, 5.9–5.11 (`coro:kronecker bounds`, `coro:regev`), Remark 5.12 | `spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_intPointCount_crPolytope`, `intPointCount_crPolytope_comp_perm`, `spechtKroneckerCoeff_le_cr_le_transport`, `intPointCount_crPolytope_le_of_dominates`, `spechtKroneckerCoeff_eq_intPointCount_crPolytope_of_maximal`, `spechtKroneckerCoeff_eq_intPointCount_crPolytope_conjugate_of_minimal`, `parts_card_le_mul_of_spechtKroneckerCoeff_pos`, `exists_ordered_triple_of_spechtKroneckerCoeff_pos` |
| [`Cones.lean`](Papers/arxiv_2510_16278/Cones.lean) | Section 6: Remarks 6.1 (`obse:cr-prop`), Proposition 6.2 (`prop:primer-nivel`), Proposition 6.3 (`prop:dim-crcone`), Example 6.4 (`ejem:crcone-362`) | `crConvexCone`, `isPolytope_crPolytope`, `image_transpose3LinearEquiv_crCone`, `isFace_extendTensor3_crCone`, `affineDim_crCone_eq_of_mul_lt`, `firstLevel_isAntiDiagConst_of_le`, `affineDim_crCone_of_le`, `affineDim_crCone`, `affineDim_crCone_three_six_two` |
| [`PolytopeDim.lean`](Papers/arxiv_2510_16278/PolytopeDim.lean) | Section 6: Theorem 6.5 (`teor:cdm`), Clausen–Meier / Dvir Corollary 6.6 (`ecua:young-escuadra`) | `partInterSize`, `rowLen_zero_le_partInterSize_of_nonempty_crPolytope`, `intPointCount_crPolytope_hook_pos`, `intPointCount_crPolytope_eq_sum_kostkaNumber_mul_spechtKroneckerCoeff`, `rowLen_zero_le_partInterSize_of_spechtKroneckerCoeff_pos`, `exists_spechtKroneckerCoeff_pos_rowLen_zero_eq_partInterSize` |
| [`PolytopeDimBounds.lean`](Papers/arxiv_2510_16278/PolytopeDimBounds.lean) | Section 7: Theorem 7.1 (`teor:dim-crpolytope`), Remarks 7.2 (`obses:condiciones en parametros de CR-2`), Example 7.3 (`ejem:grados-de-libertad-cr-363`) | `dimBound`, `affineDim_crPolytope_le`, `crPolytope_rOne_eq_empty`, `crPolytope_rOne_eq_singleton`, `lrMultitableauCount_rOne_eq_ite`, `dimBound_le_of_perm`, `dimBound_three_six_three`, `affineDim_crPolytope_three_six_three_le` |
| [`ReducedInequalities.lean`](Papers/arxiv_2510_16278/ReducedInequalities.lean) | Section 8: reduced column and row inequalities (`ecua:desigualdad Cjt`, `ecua:desigualdad Ris`), Examples 8.2 & 8.4 (`ejem:col ineq-figura 1`, `ejem:row ineq-figura 2`) | `satisfiesColIneq_iff_holdsColIneqC`, `satisfiesRowIneq_iff_holdsRowIneqR`, `mem_crCone_iff_reduced`, `mem_crCone_iff_reduced_split`, `table1_vanishing_4_11_3`, `holdsColIneqC_ex_2_1`, `holdsColIneqC_ex_4_6`, `table2_vanishing_3_8_3`, `holdsRowIneqR_ex_2_1`, `holdsRowIneqR_ex_1_8`, `holdsRowIneqR_ex_2_11` |
| [`JacobiTrudiPairing.lean`](Papers/arxiv_2510_16278/JacobiTrudiPairing.lean) | Section 9: Jacobi–Trudi $2 \times 2$ cofactor expansion (`ecua:kron-con-politopos`) and $\nu = (7, 4, 2, 1)$ example | `validJTPerms`, `pairComp`, `pairCompBar`, `schurPoly_eq_sum_validJTPerms`, `spechtKroneckerCoeff_eq_sum_pairComp_diff`, `intPointCount_crPolytope_eq_of_prod_hsymm_eq`, `schurPoly_nu7421`, `spechtKroneckerCoeff_nu7421` |
| [`GeometricCancellation.lean`](Papers/arxiv_2510_16278/GeometricCancellation.lean) | Section 9: partial cancellation map $\Phi_\ell$ (`ecua:cancelacion parcial`), Lemmas 9.1, 9.3 (`lema:cara-menos`, `lema:cara-mas`), Proposition 9.6 (`prop:cancelacion geometrica`) | `perturbZ`, `cancelMap`, `bijOn_cancelMap_marginalAffineSpace`, `cancelMap_mem_crPolytope_iff_notMem_facesMinus`, `sub_perturbZ_mem_crPolytope_iff_notMem_facesPlus`, `intPointCount_crPolytope_sub_eq_faces` |
| [`DimensionReduction.lean`](Papers/arxiv_2510_16278/DimensionReduction.lean) | Section 9: face dimension bounds, Theorem 9.7 (`teor:kron-eficiente`, `ecua:crdif-pq`), Remarks 9.8 (`ecua:dimension balver`) | `isFace_faceP1`, `isFace_faceP2`, `isFace_faceC`, `isFace_faceR`, `facesPlus_components_isFace_and_affineDim_le`, `facesMinus_components_isFace_and_affineDim_le`, `spechtKroneckerCoeff_eq_sum_faces_diff`, `baldoniVergneBound`, `dimBound_three_six_three_sub_one` |

## Formalization Notes

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Two minor typographical discrepancies in `arXiv:2510.16278v2`
(`computing_kronecker_2.tex`) were resolved with explicit Lean 4
counterexamples and sharp repaired formulations:

1. **Inverse Kostka matrix subscript in eq. (2.4) (`computing_kronecker_2.tex:461-463`, `arXiv:2510.16278v2`)**:
   The printed equation writes $K_{\lambda\gamma}^{(-1)}$ in place of $K_{\gamma\nu}^{(-1)}$
   (compare eq. (1.1) at line 226 and Theorem 5.5 at line 808, which use $K_{\gamma\nu}^{(-1)}$).
   At $n = 3$, $\lambda = (3)$, $\mu = \nu = (2, 1)$,
   the literal printed formula evaluates to $-1 \ne 1$, as verified by
   `Papers.arxiv_2510_16278.ecua_kron_rt_literal_false`. Replacing the subscript with
   $K_{\gamma\nu}^{(-1)}$ gives the exact identity proved in
   `Papers.arxiv_2510_16278.spechtKroneckerCoeff_eq_sum_invKostkaMatrix_mul_lrMultitableauCount`.
2. **Prose parenthetical following Corollary 3.3 (`computing_kronecker_2.tex:553-554`, `arXiv:2510.16278v2`)**:
   The prose remark after items `(i)` and `(ii)` states that the first $m$ anti-diagonals of $B$
   are constant *"and different from zero"*. The entries on these anti-diagonals need not be
   nonzero, only constant along each anti-diagonal with positive row and column sums $\lambda_i$
   and $\mu_j$. For $n = 2$, $\lambda = \mu = (1, 1)$, the matrix
   $B = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ satisfies all standing hypotheses and maps
   under RSK to $(C(1, 1), C(1, 1))$ with $b_{1,1} = 0$, as verified by
   `Papers.arxiv_2510_16278.coro_cano_cano_antidiag_nonzero_false` and
   `Papers.arxiv_2510_16278.not_antidiag_nonzero_of_canonical_rsk`. Dropping the parenthetical
   nonzero requirement yields the exact equivalence proved in
   `Papers.arxiv_2510_16278.rskRowsEquiv_eq_canonicalRows_iff`,
   `Papers.arxiv_2510_16278.rskRowsEquiv_eq_toRows_highestWeight_iff`, and
   `Papers.arxiv_2510_16278.rskRowsEquiv_ofRows_eq_highestWeight_iff`.
