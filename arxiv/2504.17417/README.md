# Obtaining Structural Network Controllability with Higher-Order Local Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi, *"Obtaining Structural Network Controllability with Higher-Order Local Dynamics"* (`arXiv:2504.17417v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record source-level mathematical discrepancies identified during formalization of Marco Peruzzo, Giacomo Baggio, and Francesco Ticozzi, *"Obtaining Structural Network Controllability with Higher-Order Local Dynamics"* (`arXiv:2504.17417v1`), against `paper.tex`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Column-Deletion Range in the Proof of Proposition 4 (`paper.tex:586`)

- **Source location**: `paper.tex:586` (`arXiv:2504.17417v1`, Section IV.D (Case study II), proof of Proposition 4).
- **Statement in source**: For even height $h = 2k \ge 2$, the proof considers the matrix $\bar{C}[\bar{B} \ \ \bar{A}] \in \mathbb{R}^{(2h+1)\times(5h/2+2)}$ (i.e., $(4k+1)\times(5k+2)$) and writes:
  > *"Moreover, by deleting the columns of $\bar{C}[\bar{B} \ \ \bar{A}]$ in position $h+2+3k$, $k \in \{0, 1, 2, \dots, h/2 - 1\}$, we obtain a square matrix $T \in \mathbb{R}^{(2h+1)\times(2h+1)}$ which is lower triangular with nonzero diagonal entries."*
  (Here $k$ inside the deleted-index range is a dummy summation variable shadowing $k = h/2$.)
- **Note**:
  1. The extended network has $\hat{n} = (h+1) + \frac{3h}{2} = 5k + 1$ state variables, so $\bar{C}[\bar{B} \ \ \bar{A}]$ has $5k + 2$ columns (`Fin (5 * k + 2)`). Deleting only the $k = h/2$ columns at 1-based positions $h + 2 + 3m$ for $m \in \{0, 1, \dots, h/2 - 1\}$ leaves $(5k + 2) - k = 4k + 2 = 2h + 2$ columns rather than $2h + 1 = 4k + 1$, so the resulting submatrix is $(4k+1)\times(4k+2)$ and is not square.
  2. In particular, the final column at 1-based position $5k + 2 = h + 2 + 3(h/2)$ (corresponding to the terminal right-branch leaf node, which has no outgoing edges) is not deleted by $m \in \{0, \dots, h/2 - 1\}$ and is identically zero in $\bar{C}[\bar{B} \ \ \bar{A}]$.
- **Public standard-Lean-axiom counterexample & non-vacuity witness** (`Papers/arxiv_2504_17417/SingleBifurcation.lean` & `Papers/arxiv_2504_17417/YNetworks.lean`):
  - Non-vacuity of the Case Study II hypotheses: `singleBifurcationNetwork_isYNetwork` and `bifBar_isRealization` show that for every `1 ≤ k`, `singleBifurcationNetwork k` is a genuine Y-network and `bifBarA k`, `bifBarB k`, `bifBarC k` form a valid structured realization of `singleBifurcationExtension k`.
  - `bifDeletedCols_paper_card` and `bifDeletedCols_paper_ne` show `(Finset.univ \ bifPaperDeletedCols k).card = 4 * k + 2 ≠ 4 * k + 1` for every `k`.
  - `bifPBHMatrix_lastCol_not_deleted` and `bifPBHMatrix_lastCol_zero` prove that for every `1 ≤ k`, column `5 * k + 1` (1-based `5 * k + 2`) of `bifPBHMatrix k` remains undeleted and is identically zero.
  - `bifPBHMatrix_one_paper_card` and `bifPBHMatrix_one_lastCol_zero` exhibit the concrete `k = 1` (`h = 2`) counterexample (`5 × 7` matrix where deleting 1-based column `4` leaves `6 ≠ 5` columns and column `7` vanishes identically).
- **Formalization**:
  - Proposition 4 itself remains true unconditionally (`singleBifurcationExtension_isStructurallyOutputControllable` in [`Papers/arxiv_2504_17417/SingleBifurcation.lean`](Papers/arxiv_2504_17417/SingleBifurcation.lean)). Extending the deleted-column index range to $m \in \{0, 1, \dots, h/2\}$ (1-based positions $h + 2 + 3m$ for $m \le k$, deleting `k + 1` columns including the zero terminal column) yields a square $(2h+1)\times(2h+1) = (4k+1)\times(4k+1)$ lower-triangular matrix $T$ with nonzero diagonal entries (`1` and $m + 1$ for $m < k$).
  - Verified in [`Papers/arxiv_2504_17417/YNetworks.lean`](Papers/arxiv_2504_17417/YNetworks.lean) via `bifRepairedDeletedCols`, `bifRepairedKeptCols_card`, `bifRepairedSubmatrix_isLowerTriangular`, `bifRepairedSubmatrix_diag_ne_zero`, `bifRepairedSubmatrix_det_ne_zero`, and `bifPBHMatrix_rank`.

## Source & Attribution

- **Title**: *Obtaining Structural Network Controllability with Higher-Order Local Dynamics*
- **Author(s)**: Marco Peruzzo, Giacomo Baggio, Francesco Ticozzi
- **Copyright**: Copyright © 2025 Marco Peruzzo, Giacomo Baggio, Francesco Ticozzi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.17417 (`arXiv:2504.17417v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, two explicit counterexamples (Appendix A naive output-PBH rank condition and Section IV.D `paper.tex:586`), and scalable network case studies compiled in `paper.tex` (`arXiv:2504.17417v1`) are formalized inside `namespace Papers.arxiv_2504_17417` using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero open-conjecture hypotheses.

## Module Map

- [`Papers.arxiv_2504_17417`](Papers/arxiv_2504_17417/): root export module re-exporting all 13 submodules.
- [`Defs.lean`](Papers/arxiv_2504_17417/Defs.lean): output controllability, `StructuredSystem`, `FirstOrderNetwork`, `ExtendedNetwork`, system and subsystem digraphs (`systemDigraph`, `subsystemDigraph`), stem-cycle covers, `IsXNetwork` / `IsYNetwork`, `advantageDelta` (Eq. (5)), Lemma 2, and Footnote 2 scalar-shift invariance (`controllabilityRank_add_scalar`).
- [`OutputJordan.lean`](Papers/arxiv_2504_17417/OutputJordan.lean): Appendix A output controllability duality (`Matrix.unobservableSubmodule`), primary uncontrollable decomposition, Danhane–Lohéac–Jungers spectral condition, and `nontrivialJordanEigenvectorSubspace` via `Module.End.JordanChainBasis`.
- [`OutputPBH.lean`](Papers/arxiv_2504_17417/OutputPBH.lean): Appendix A Theorem 4 (`outputPBH_tfae`, `outputPBH_real_tfae`), counterexample to the Appendix A naive output-PBH rank condition (`counterexample_rank_mul_fromCols_not_iff_outputControllable`), and Corollary 4 (`outputPBH_cor`, `outputPBH_cor_real`, `outputPBH_cor_real_zero`).
- [`HosoeUpper.lean`](Papers/arxiv_2504_17417/HosoeUpper.lean), [`HosoeCactus.lean`](Papers/arxiv_2504_17417/HosoeCactus.lean), [`HosoeLower.lean`](Papers/arxiv_2504_17417/HosoeLower.lean), [`Hosoe.lean`](Papers/arxiv_2504_17417/Hosoe.lean): Section III.A Theorem 1, Section IV.B Corollary 1, and Y-network structural acyclicity (`IsYNetwork.isAcyclic`) and distinct-input stem disjointness (`IsYNetwork.stems_disjoint_of_diff_input`).
- [`Accessibility.lean`](Papers/arxiv_2504_17417/Accessibility.lean):
  - Section III.B: Lemma 1 (`FirstOrderNetwork.isInputAccessible_of_isStructurallyOutputControllable`), Proposition 1 (`exists_firstOrder_hetero_isStructurallyOutputControllable`), and the higher-order remark (`exists_higherOrder_hetero_isStructurallyOutputControllable`).
  - Section IV.C: Lemma 3 (`minFirstOrderHeteroCount_eq`) and the advantage index formula (`advantageDelta_eq_of_isInputAccessible`).
- [`XNetworks.lean`](Papers/arxiv_2504_17417/XNetworks.lean): Section IV.C Theorem 2 (`FirstOrderNetwork.IsXNetwork.exists_homogeneous_isStructurallyControllable`), Corollary 2 (`exists_homogeneous_isStructurallyOutputControllable`), Corollary 3 (`exists_xNetwork_advantageDelta_gt`), and Section IV.E general two-step design (`generalNetworkExtensionOfStems_isStructurallyControllable`, `generalNetworkExtension_isStructurallyControllable`, `exists_general_isStructurallyControllable_and_outputControllable`).
- [`YNetworkBounds.lean`](Papers/arxiv_2504_17417/YNetworkBounds.lean): Section IV.D Proposition 2 (`not_isStructurallyOutputControllable_of_isHomogeneous`), stem-only coverability (`isDisjointCoverable_iff_stems`), and Theorem 3 (`minHigherOrderHeteroCount_bounds`, Eqs. (6)–(7)).
- [`BinaryTree.lean`](Papers/arxiv_2504_17417/BinaryTree.lean): Section IV.D Case Study I (`binaryTreeNetwork`, `binaryTreeExtension`, Proposition 3 `binaryTreeExtension_isStructurallyOutputControllable`).
- [`SingleBifurcation.lean`](Papers/arxiv_2504_17417/SingleBifurcation.lean): Section IV.D Case Study II (`singleBifurcationNetwork`, `singleBifurcationExtension`, Proposition 4 `singleBifurcationExtension_isStructurallyOutputControllable`).
- [`YNetworks.lean`](Papers/arxiv_2504_17417/YNetworks.lean): Case Studies I & II `minFirstOrderHeteroCount` and `advantageDelta` evaluations (`binaryTree_advantageDelta`, `singleBifurcation_advantageDelta`), Theorem 3 sharpness (`singleBifurcationExtension_sharp_lower_bound`), and the Proposition 4 (`paper.tex:586`) column-deletion formalization note witness and adjusted formulation (`bifPBHMatrix_rank`).

## Source-to-Lean Result Correspondence

| Paper Result | Location (`paper.tex`) | Lean Declaration(s) |
|:--- |:--- |:--- |
| Scalar shift invariance | Section II.A, Footnote 2 | `controllabilityRank_add_scalar` (`Defs.lean`) |
| System & subsystem digraphs | Section III.A (`paper.tex:161–180`) | `StructuredSystem.systemDigraph`, `ExtendedNetwork.subsystemDigraph` (`Defs.lean`) |
| Theorem 1 (Hosoe's theorem) | Section III.A | `StructuredSystem.genericControllabilityDim_eq_maxDisjointCoverSize`, `isStructurallyControllable_iff_exists_cover` (`Hosoe.lean`) |
| Lemma 1 (necessity of accessibility) | Section III.B (`paper.tex:188–215`) | `FirstOrderNetwork.isInputAccessible_of_isStructurallyOutputControllable` (`Accessibility.lean`) |
| Lemma 2 (controllability → output) | Section III.B | `ExtendedNetwork.isStructurallyOutputControllable_of_isStructurallyControllable`, `card_le_genericControllabilityDim_of_isStructurallyOutputControllable` (`Defs.lean`) |
| Proposition 1 & higher-order remark | Section III.B (`paper.tex:234–240`) | `FirstOrderNetwork.exists_firstOrder_hetero_isStructurallyOutputControllable`, `exists_higherOrder_hetero_isStructurallyOutputControllable` (`Accessibility.lean`) |
| Corollary 1 (critical interconnections) | Section IV.B | `FirstOrderNetwork.not_isStructurallyControllable_iff_forall_cover` (`Hosoe.lean`) |
| Theorem 2 & Corollary 2 (X-networks) | Section IV.C | `FirstOrderNetwork.IsXNetwork.exists_homogeneous_isStructurallyControllable`, `exists_homogeneous_isStructurallyOutputControllable` (`XNetworks.lean`) |
| Lemma 3 (minimal first-order count) | Section IV.C | `FirstOrderNetwork.minFirstOrderHeteroCount_eq` (`Accessibility.lean`) |
| Corollary 3 (unbounded $\Delta$) | Section IV.C (`paper.tex:376–382`) | `exists_xNetwork_advantageDelta_gt` (`XNetworks.lean`) |
| Proposition 2 (Y-network homogeneity) | Section IV.D | `FirstOrderNetwork.IsYNetwork.not_isStructurallyOutputControllable_of_isHomogeneous` (`YNetworkBounds.lean`) |
| Theorem 3 (Y-network bounds, Eqs. (6)–(7)) | Section IV.D | `FirstOrderNetwork.IsYNetwork.minHigherOrderHeteroCount_bounds`, `exists_genericControllabilityDim_bounds`, `div_maxOrder_le_higherOrderHeteroCount`, `exists_higherOrderHetero_le_upper` (`YNetworkBounds.lean`) |
| Case Study I (Binary tree, Proposition 3) | Section IV.D (`paper.tex:443–517`) | `binaryTreeExtension_isStructurallyOutputControllable` (`BinaryTree.lean`), `binaryTree_advantageDelta` (`YNetworks.lean`) |
| Case Study II (Single bifurcation, Proposition 4) | Section IV.D (`paper.tex:522–591`) | `singleBifurcationExtension_isStructurallyOutputControllable` (`SingleBifurcation.lean`), `singleBifurcation_advantageDelta`, `bifPBHMatrix_rank` (`YNetworks.lean`) |
| Two-step general network design | Section IV.E | `generalNetworkExtensionOfStems_isStructurallyControllable`, `generalNetworkExtension_isStructurallyControllable`, `FirstOrderNetwork.exists_general_isStructurallyControllable_and_outputControllable` (`XNetworks.lean`) |
| Theorem 4 (output PBH tests) | Appendix A | `outputPBH_tfae`, `outputPBH_real_tfae` (`OutputPBH.lean`) |
| Counterexample to naive output-PBH rank condition | Appendix A (`paper.tex:697–702`) | `counterexample_rank_mul_fromCols_not_iff_outputControllable` (`OutputPBH.lean`) |
| Corollary 4 (single uncontrollable eig.) | Appendix A | `outputPBH_cor`, `outputPBH_cor_real`, `outputPBH_cor_real_zero` (`OutputPBH.lean`) |
