# Long Paths Need Not Minimize $H$-Colorings Among Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **David Galvin, Emily McMillon, JD Nir, and Amanda Redlich**, *"Long paths need not minimize $H$-colorings among trees"*, `arXiv:2510.18770v1` (2025).

## Formalization Notes

1. **Parenthetical order in Section 4 (`Leontovich_paper-v1_Sep_22.tex`, line 889)**:
   - **Source text**: In the discussion preceding Problem 4.3, line 889 reads:
     *"In Theorem 1.4 we exhibited a target graph $H$ on $78$ vertices that is Leontovich at some $n$ (specifically $n=7$)."*
   - **Discrepancy & verification**: The 78-vertex target graph in Theorem 1.4 is $T(7, 1, 9)$ (`natCard_txyzVertex_7_1_9`). As computed in Section 3 of `arXiv:2510.18770v1` (lines 675 and 679), $\mathrm{hom}(P_7, T(7, 1, 9)) = 106302 < 106932 = \mathrm{hom}(E_7, T(7, 1, 9))$, and in fact $P_7$ minimizes $\mathrm{hom}(T_7, T(7, 1, 9))$ over all 7-vertex trees (`homCount_pathGraph_seven_le_of_isTree_Txyz_7_1_9`), so $T(7, 1, 9)$ is not Leontovich at $n = 7$ (`not_isLeontovichAt_Txyz_7_1_9_seven`; $n = 7$ was the order used in Theorem 1.3 for the 1801-vertex graph $T(18, 3, 32)$).
   - **Resolution**: Theorem 1.4 establishes that $T(7, 1, 9)$ is Leontovich for all sufficiently large odd $n$ (`eventually_odd_isLeontovichAt_Txyz_7_1_9`), with $n = 13$ giving an explicit witness (`161161476 < 161209734`, proved in `isLeontovichAt_Txyz_7_1_9_thirteen`). Consequently, the mathematical claim that the 78-vertex graph $T(7, 1, 9)$ is Leontovich at some $n$ (`exists_isLeontovichAt_Txyz_7_1_9`), yielding the upper bound $m \le 78$ for Problem 4.3, holds without modification.

2. **Display typo in Equation (16) (line 800) and line 850 (`Leontovich_paper-v1_Sep_22.tex`)**:
   - **Source text**: Within the proof of Theorem 1.4, the right-hand column vector of Equation (16) (line 800) is typeset as $[e_1, e_2, e_3, e_4]^{\mathrm{T}}$ instead of $[e_0, e_1, e_2, e_3]^{\mathrm{T}}$ (matching lines 773–785 and immediately used as $e_0, e_1, e_2, e_3$ on line 811), and the right-hand side of line 850 omits $\widehat{f}$ (`0 < -28.386` in place of `0 < \widehat{f}(-28.386)`).
   - **Resolution**: Both Theorem 1.4 statements are unaffected; `StronglyLeontovich.lean` formalizes the exact 0-indexed Vandermonde identity (`coeff_sub_eq_vandermonde`) and the rational sign evaluation $\widehat{f}(-28.386) > 0$ (`exists_roots_charpoly_txyzHat_400_3_800`).

## Source & Attribution

- **Title**: *Long paths need not minimize $H$-colorings among trees*
- **Author(s)**: David Galvin, Emily McMillon, JD Nir, Amanda Redlich
- **Copyright**: Copyright © 2025 David Galvin, Emily McMillon, JD Nir, Amanda Redlich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18770 (`arXiv:2510.18770v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, corollary, and mathematical claim in `arXiv:2510.18770v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external axioms, megatheorems, or conditional conjecture hypotheses. Open problems posed in Section 4 (Problems 4.1, 4.2, 4.3, and 4.4) are research questions rather than theorem claims; all proved quantitative bounds accompanying Section 4 are formalized.

## Module Overview

- `PaperLib/Combinatorics/ExtremalGraphTheory/TreeHomomorphismBound.lean`:
  Reusable proof of Sidorenko's tree homomorphism inequality (`SimpleGraph.IsTree.card_isRelHom_le_starGraph`, `SimpleGraph.IsTree.card_hom_le_starGraph`), the Hoffman–London path-to-star inequality (`SimpleGraph.card_isRelHom_pathGraph_le_starGraph`), and a disconnected-forest sharpness witness (`SimpleGraph.exists_forest_card_hom_gt_starGraph`).
- `Papers/arxiv_2510_18770/Defs.lean`:
  Homomorphism and pinned homomorphism counts (`homCount`, `pinnedHomCount`), `IsLeontovichAt` and `StronglyLeontovich` predicates, the depth-3 spherically symmetric tree $T(x, y, z)$ (`Txyz`), the root-looped target digraph $\widehat{T}(x, y, z)$ (`TxyzHat`), and the loopless double tree (`doubleTxyz`).
- `Papers/arxiv_2510_18770/PathFamilies.lean`:
  Path-like graph extensions (`pathAppend`), the $n$-vertex tree family $E_n$ (`enGraph`), graph isomorphisms realizing $P_{n+1}$, $P_{n+4}$, and $E_{n+4}$ as path-like families, and the factor-of-two homomorphism relation `homCount_doubleTxyz_eq_two_mul`.
- `Papers/arxiv_2510_18770/AutomorphicSimilarity.lean`:
  Section 1–2 general theory: Sidorenko's inequality (`homCount_le_starGraph`, `homCount_fin_tree_le_starGraph`) and diameter-2 star bound (`homCount_pathGraph_le_of_diam_le_two`), automorphic similarity classes (`AutomorphicOrbit`), Lemma 2.1 (`natCard_outNeighbor_inter_eq_of_automorphicallySimilar`) and equitable partition bridge (`isEquitablePartition_orbitProj`), Lemma 2.2 (`pinnedHomCount_eq_of_automorphicallySimilar`), Theorem 2.3 (`homCount_pathAppend_eq`), and Corollary 2.4 (`homCount_pathAppend_eq_sum_eigenvalues`, `exists_eigenvalues_homCount_pathAppend`).
- `Papers/arxiv_2510_18770/TxyzOrbits.lean`:
  Automorphism orbit characterizations, $4 \times 4$ automorphic similarity matrices (`txyzMatrix`, `txyzHatMatrix`), characteristic polynomials (`charpoly_txyzMatrix`, `charpoly_txyzHatMatrix`), and $P_4$ pinned seed vectors for $T(x, y, z)$ and $\widehat{T}(x, y, z)$.
- `Papers/arxiv_2510_18770/ExplicitSeven.lean`:
  Theorem 1.3 (`homCount_enGraph_lt_pathGraph_seven_Txyz_18_3_32`, `isLeontovichAt_Txyz_18_3_32_seven`), the recursive tree homomorphism vector formula (`txyzPinnedVec_eq_prod_neighbors`), 7-vertex tree minimality of $E_7$ for $T(18, 3, 32)$ (`homCount_enGraph_seven_le_of_isTree_Txyz_18_3_32`), non-Leontovich behavior of $T(7, 1, 9)$ at $n = 7$ (`not_isLeontovichAt_Txyz_7_1_9_seven`), and Leontovich witness at $n = 13$ for the 78-vertex graph $T(7, 1, 9)$ (`isLeontovichAt_Txyz_7_1_9_thirteen`, `exists_isLeontovichAt_Txyz_7_1_9`).
- `Papers/arxiv_2510_18770/AsymptoticTxyz.lean`:
  Theorem 1.4, first part: explicit eigenvalues $\pm \lambda, \pm \mu$ of $M(T(x, y, z))$, parity decomposition and $2 \times 2$ linear-system inversion, rational bracketing at $(7, 1, 9)$, eventual odd-$n$ Leontovich property (`eventually_odd_homCount_enGraph_lt_pathGraph_Txyz_7_1_9`, `eventually_odd_isLeontovichAt_Txyz_7_1_9`), and eventual even-$n$ reversal (`eventually_even_homCount_pathGraph_lt_enGraph_Txyz_7_1_9`).
- `Papers/arxiv_2510_18770/StronglyLeontovich.lean`:
  Theorem 1.4, second part: Vandermonde and Vieta leading-coefficient difference formulas for $\widehat{T}(x, y, z)$, root isolation and cubic positivity for $\widehat{T}(400, 3, 800)$, strong Leontovich theorems for both $\widehat{T}(400, 3, 800)$ (`stronglyLeontovich_TxyzHat_400_3_800`) and the connected loopless simple graph `doubleTxyz 400 3 800` (`stronglyLeontovich_doubleTxyz_400_3_800`), and asymptotic ratio bounds $< 0.99994$ (`exists_tendsto_homCount_enGraph_div_pathGraph_TxyzHat_400_3_800`, `exists_tendsto_homCount_enGraph_div_pathGraph_doubleTxyz_400_3_800`).
- `Papers/arxiv_2510_18770/Umbrella.lean`:
  Top-level umbrella module exporting all modules above together with the combined main theorem `path_not_eventually_minimizer`.
