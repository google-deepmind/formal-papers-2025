# Formalization of `arXiv:2503.15296v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Wei-Tian Li and Po-Wen Yang, *"Constructing the antimagic labelings for double stars union paths on three vertices"* (`arXiv:2503.15296v1`).

## Source & Attribution

- **Title**: *Constructing the antimagic labelings for double stars union paths on three vertices*
- **Author(s)**: Wei-Tian Li, Po-Wen Yang
- **Copyright**: Copyright © 2025 Wei-Tian Li, Po-Wen Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.15296 (`arXiv:2503.15296v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open conjectures cited or proposed in the preprint are represented explicitly as `Prop` predicates rather than axioms:
  - Hartsfield–Ringel connected and tree conjectures (`SimpleGraph.HartsfieldRingelConnectedConjecture`, `SimpleGraph.HartsfieldRingelTreeConjecture` in `PaperLib.Combinatorics.SimpleGraph.ArithmeticAntimagic`), verified for all double stars $S_{a,b}$ (`1 ≤ a`, `1 ≤ b`) in `doubleStar_satisfies_hartsfieldRingel_tree`.
  - The Chaves et al. $P_3$-union monotonicity conjecture (`ChavezThreePathConjecture` in `Papers.arxiv_2503_15296.Defs`), proved for all double stars in `isThreePathAntimagicMonotone_doubleStar`.
  - The Li–Yang negative Pell $(1, 1)$-antimagic conjecture (`OneOneAntimagicPellConjecture` in `Papers.arxiv_2503_15296.ArithmeticAntimagic`), verified constructively for the first three positive Pell pairs `(3, 2)`, `(20, 14)`, and `(119, 84)`.

## Formalization Notes

- **Theorem 1 (`\label{theorem}`, `main.tex:137–139`, `arXiv:2503.15296v1`)**: The paper quotes Corollary 2 of Chaves, Le, Lin, Liu, and Shurman (*Discrete Math.* 346, 2023, `113356`) as *"For a graph $G$, $\tau(G) \le \beta(G)$"* without repeating the source paper's no-isolated-vertex hypothesis. Allowing isolated vertices admits a verified counterexample: `Papers.arxiv_2503_15296.isolatedDoubleStarCounterexample` ($K_1 + S_{1,2}$, $n = 6$ vertices, $m = 4$ edges) is antimagic (`isAntimagic_isolatedDoubleStarCounterexample`, hence `0 ≤ tau`), whereas `beta = -1` (`beta_isolatedDoubleStarCounterexample`), proved in `Papers.arxiv_2503_15296.not_tau_le_beta_isolatedDoubleStarCounterexample` and `Papers.arxiv_2503_15296.exists_counterexample_tau_le_beta` under standard Lean axioms. The formalization proves the sharp repaired bound `Papers.arxiv_2503_15296.tau_le_beta` under `∀ v : V, ∃ w : V, G.Adj v w` (verified non-vacuous on all double stars via `doubleStar_no_isolated`) together with the unconditional linear bound `Papers.arxiv_2503_15296.tau_le_linear_bound`, so all downstream results (Equations (1)–(2), Lemmas 3–4, Theorem 2, and Section 4) hold unchanged.
- **Minor display and diagram notes (`arXiv:2503.15296v1`)**:
  - `main.tex:525` (Section 3, $c = 1$): the displayed interval $f_1(E_B) = [a+2, k]$ is a minor display typo for $[a+2, k-2]$ since $\{1, k-1\}$ and $\{k\}$ are already assigned to $E_1$ and $E_I$ (`isAntimagic_doubleStar_unionThreePaths_one`).
  - `main.tex:874` (Section 3, $c = 2m + 6$): the displayed identity $k + c = 7m + 15$ is a minor display typo for $k + c = 7m + 18$, consistent with `main.tex:878–886` (`isAntimagic_doubleStar_two_mul_add_six`).
  - `main.tex:932–935` (Section 4, double counting on $G + c P_3$): the remark at `main.tex:935` inherits the standing no-isolated-vertex hypothesis from `main.tex:932`; `Papers.arxiv_2503_15296.isolatedStarSixFourPaths_counterexample` ($K_1 + S_6 + 4 P_3$, $n = 20$, $m = 14$) witnesses the sharpness of that hypothesis in `isArithmeticAntimagicLabeling_one_one_of_unionThreePaths` (`exists_counterexample_unionThreePaths_pell_not_one_one`).
  - `main.tex:1290` and `main.tex:1362` (Figure 2): the picture environments misprint two circled vertex-sum annotations (`3` for `5` in $2S_3 + 4P_3$ and `19` for `10` in $P_4 + S_3 + 4P_3$), while the red edge labelings themselves are exact $(1, 1)$-antimagic labelings (`labeling2S3Plus4P3`, `labelingP4PlusS3Plus4P3`).

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2503_15296` and are re-exported by [`Papers/arxiv_2503_15296.lean`](Papers/arxiv_2503_15296/); general arithmetic-antimagic theory lives in `PaperLib/Combinatorics/SimpleGraph/ArithmeticAntimagic.lean`.

| Module | Coverage |
| :--- | :--- |
| [`PaperLib/Combinatorics/SimpleGraph/ArithmeticAntimagic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/ArithmeticAntimagic.lean) | Hartsfield–Ringel conjectures, `(a, d)`-antimagic labelings, Bodendiek–Walther necessary condition, negative Pell equation, double-counting `(1, 1)`-antimagic upgrade, odd paths $P_{2k+1}$, odd cycles $C_{2k+1}$, and separation witness `P_4`. |
| [`Defs.lean`](Papers/arxiv_2503_15296/Defs.lean) | Disjoint union `unionThreePaths` ($G + c P_3$), graph invariants `internalEdgeCount` ($\ell$), `threePathComponentCount` ($t$), `beta`, `tau`, `tauZero`, `tauLinear`, `doubleStarTauFormula`, `IsThreePathAntimagicMonotone`, and `ChavezThreePathConjecture`. |
| [`DoubleStarPartition.lean`](Papers/arxiv_2503_15296/DoubleStarPartition.lean) | Double-star vertex/edge decompositions ($u_1, \dots, u_{c+2}$, $E_A, E_B, E_I$), quadratic floor identity `floor_quadratic_eq_tauZero`, Proposition 5 (`isAntimagicLabeling_of_center_weights_eq`), and partition-to-antimagicness bridges. |
| [`SubsetSums.lean`](Papers/arxiv_2503_15296/SubsetSums.lean) | Lemma 6 disjoint pairing construction (`pairFinset`, `usedPairsUnion`), residual label sets `unusedLabels` for $c \in [2m+2, 2m+6]$, and Lemma 7 consecutive-interval `(s, t)`-set theorem over both `ℕ` (`exists_isSTSet_subset_Icc`) and `ℤ` (`exists_subset_Icc_int_card_sum`). |
| [`UpperBounds.lean`](Papers/arxiv_2503_15296/UpperBounds.lean) | Unconditional linear bound `tau_le_linear_bound`, Theorem 1 (`tau_le_beta`), isolated-vertex counterexample `isolatedDoubleStarCounterexample`, Equations (1)–(2), exact evaluations `tauZero_three`–`tauZero_twentySix`, and Lemmas 3–4 (`c_le_doubleStarTauFormula_of_isAntimagic`). |
| [`LowCopiesConstructions.lean`](Papers/arxiv_2503_15296/LowCopiesConstructions.lean) | Explicit antimagic edge labelings of $S_{a,b} + c P_3$ for $c = 0$, $1 \le c \le 2$, $3 \le c \le 5$, and $6 \le c \le 2m + 1$ (`isAntimagic_doubleStar_unionThreePaths_of_le_two_mul_add_one`). |
| [`HighCopiesConstructions.lean`](Papers/arxiv_2503_15296/HighCopiesConstructions.lean) | Explicit antimagic edge labelings of $S_{a,b} + c P_3$ in the five high-copy regimes $2m + 2 \le c \le 2m + 6$ (`isAntimagic_doubleStar_unionThreePaths_of_two_mul_add_two_le`). |
| [`MainTheorem.lean`](Papers/arxiv_2503_15296/MainTheorem.lean) | Main Theorem 2 (`tau_doubleStar`, four branch theorems, and symmetric `tau_doubleStar_symm`), Conjecture 3 on double stars (`isThreePathAntimagicMonotone_doubleStar`), affirmative resolution of Question 4 / Chaves et al. Question 2 (`chavezQuestionTwo_answer` via $S_{1,14}$), and Table 1 regime characterizations (`tau_doubleStar_eq_beta_iff`, `tau_doubleStar_lt_beta_iff_branches`). |
| [`ArithmeticAntimagic.lean`](Papers/arxiv_2503_15296/ArithmeticAntimagic.lean) | Section 4 negative Pell solutions and first-four-solution descent, connected `(1, 1)`-antimagic classification as $P_3$, double-star cases at `(20, 14)`, `(119, 84)`, `(696, 492)`, general $P_3$-component decomposition (`exists_threePathComponent_of_isNegativePellSolution`, `exists_iso_unionThreePaths_of_isArithmeticAntimagic_one_one`), double-counting upgrade (`isArithmeticAntimagicLabeling_one_one_of_unionThreePaths`) with isolated-vertex sharpness witness, and `OneOneAntimagicPellConjecture`. |
| [`TwentyFourteenClassification.lean`](Papers/arxiv_2503_15296/TwentyFourteenClassification.lean) | Complete classification of all `(1, 1)`-antimagic graphs on `20` vertices and `14` edges (`classification_twenty_fourteen`, `isArithmeticAntimagic_one_one_twenty_fourteen_iff`), pairwise non-isomorphism of the six canonical graphs (`pairwise_not_nonempty_iso_twentyFourteen`), and explicit Figure 2 edge labelings (`labelingS12Plus5P3` through `labelingP4PlusS3Plus4P3`). |

## Main Source-to-Lean Index

| Compiled Paper Item | Lean Declaration(s) |
| :--- | :--- |
| Conjectures 1 & 2 (Hartsfield–Ringel) | `SimpleGraph.HartsfieldRingelConnectedConjecture`, `SimpleGraph.HartsfieldRingelTreeConjecture`, `doubleStar_satisfies_hartsfieldRingel_tree` |
| Definition 1 ($\tau(G)$), $\beta(G)$ | `tau`, `beta`, `internalEdgeCount`, `threePathComponentCount` |
| Theorem 1 ($\tau(G) \le \beta(G)$, repaired) | `tau_le_beta`, `tau_le_linear_bound`, `isolatedDoubleStarCounterexample`, `exists_counterexample_tau_le_beta` |
| Conjecture 3 ($P_3$-monotonicity) | `IsThreePathAntimagicMonotone`, `ChavezThreePathConjecture`, `isThreePathAntimagicMonotone_doubleStar` |
| Question 4 (Chaves et al. Question 2) | `ChavezQuestionTwo`, `chavezQuestionTwo_witness_tau`, `chavezQuestionTwo_witness_beta`, `chavezQuestionTwo_answer` |
| Theorem 2 (Main formula for $\tau(S_{a,b})$) | `doubleStarTauFormula`, `tau_doubleStar`, `tau_doubleStar_symm`, `isAntimagic_doubleStar_unionThreePaths_iff` |
| Table 1 & Equations (1)–(2) | `tauZero_three`–`tauZero_twentySix`, `tau_doubleStar_eq_tauZero_of_le_fifteen`, `tau_doubleStar_eq_beta_iff`, `tau_doubleStar_lt_beta_iff_branches` |
| Lemma 3 & Lemma 4 (double-star upper bounds) | `c_le_two_mul_add_one_of_isAntimagic_doubleStar_one`, `c_le_two_mul_add_sub_one_of_isAntimagic_doubleStar`, `c_le_two_mul_add_five_of_isAntimagic_doubleStar_seven`, `c_le_doubleStarTauFormula_of_isAntimagic` |
| Proposition 5 & Figure 1 | `floor_quadratic_eq_tauZero`, `isAntimagicLabeling_of_center_weights_eq`, `isAntimagic_of_prop5_partition` |
| Section 3 constructions, Lemma 6, Lemma 7 | `alphaLabel`, `betaLabel`, `exists_disjoint_pairs_sum_eq`, `exists_isSTSet_subset_Icc`, `exists_subset_Icc_int_card_sum`, `isAntimagic_doubleStar_unionThreePaths_of_le_two_mul_add_one`, `isAntimagic_doubleStar_unionThreePaths_of_two_mul_add_two_le` |
| Section 4: Eq. (12)–(13), odd $P_{2k+1}$, odd $C_{2k+1}$ | `SimpleGraph.IsArithmeticAntimagicLabeling.two_mul_card_verts_eq`, `SimpleGraph.IsArithmeticAntimagic.pell_eq_of_one_one`, `SimpleGraph.isArithmeticAntimagic_pathGraph_odd`, `SimpleGraph.isArithmeticAntimagic_cycleGraph_odd` |
| Section 4: Pell descent & connected graphs | `IsNegativePellSolution`, `infinite_negativePell_solutions`, `connected_isArithmeticAntimagic_one_one_iff_iso_pathGraph_three` |
| Section 4: `(20, 14)`, `(119, 84)`, `(696, 492)` & structure | `isArithmeticAntimagic_one_one_doubleStar_one_two_five`, `isArithmeticAntimagic_one_one_doubleStar_thirtyFour`, `not_isAntimagic_doubleStar_696_492`, `exists_threePathComponent_of_isNegativePellSolution`, `exists_iso_unionThreePaths_of_isArithmeticAntimagic_one_one`, `isArithmeticAntimagicLabeling_one_one_of_unionThreePaths` |
| Section 4: `(20, 14)` classification & Figure 2 | `classification_twenty_fourteen`, `isArithmeticAntimagic_one_one_twenty_fourteen_iff`, `pairwise_not_nonempty_iso_twentyFourteen`, `labelingS12Plus5P3`–`labelingP4PlusS3Plus4P3` |
| Conjecture 5 (Pell $(1, 1)$-antimagic) | `OneOneAntimagicPellConjecture`, `oneOneAntimagicPell_witness_three_two`, `oneOneAntimagicPell_witness_twenty_fourteen`, `oneOneAntimagicPell_witness_oneOneNine_eightyFour` |
