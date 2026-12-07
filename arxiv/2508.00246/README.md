# On the Existence of Optimal Strategies in a Combinatorial Game (`arXiv:2508.00246v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tim Rammenstein, *On the Existence of Optimal Strategies in a Combinatorial
Game* (`arXiv:2508.00246v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *On the Existence of Optimal Strategies in a Combinatorial Game*
- **Author(s)**: Tim Rammenstein
- **Copyright**: Copyright © 2025 Tim Rammenstein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00246 (`arXiv:2508.00246v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Formalization Notes

None.

## Mathematical Scope

For natural numbers $n \geq 4$ and $d \geq 2$, the two-player combinatorial game *Zahlenschlacht*
$Z(n, d)$ starts from the board $\{1, \dots, n\}$. Players $A$ and $B$ alternate crossing out one
number per turn ($A$ moves first) until two numbers remain; Player $A$ wins if the sum of the two
remaining numbers is divisible by $d$, and Player $B$ wins otherwise.

All compiled definitions, lemmas, theorems, concrete examples, and sharpness remarks in Sections
2–3 of `arXiv:2508.00246v1` are formalized inside `namespace Papers.arxiv_2508_00246` under
standard Lean axioms:

- Finite game rules, backward-induction winning strategies, finite Zermelo determinacy, divisor
  monotonicity, trivial divisor $d = 1$, modular reduction $f_d(a) = a \bmod d$, the symmetric
  sum-divisibility relation $R_d$, and superfluous board elements (Section 2).
- Residue counts $a_r$, exact initial residue distribution on $\{1, \dots, n\}$, modular
  board-replacement invariance (via residue counts and remainder multisets), self-inverse residues
  $I_d$, $A$-situations and their disjoint-pair partition characterization, Player $A$'s modular
  pairing strategy, basic winning divisors $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$,
  the two-phase $\{x, y, z\}$-strategy (including self-inverse opening moves when two target
  residues lie in $I_d$) and its sufficient criterion, fixed small divisors
  $d \in \{2, 3, 4, 5, 6\}$, and infinite winning board-size families for even and odd $d \geq 7$
  (Section 3.1).
- Superfluous destruction cost, Player $B$'s winning strategies for $(n + 3) / 2 \leq d \leq n - 1$,
  $d \geq n + 3$, and even $n \geq 4$, plus Player $B$'s greedy winning strategy under suboptimal
  play by Player $A$ for odd $n \geq 5$, $d \neq 2$, and
  $d \in \{(n - 1) / 2, (n + 1) / 2, n, n + 1, n + 2\}$ (Section 3.2).

Section 4 (`Section_4-Conclusion/Conclusion.tex`) summarizes Sections 2–3 and poses two open
questions for future investigation; the external web application referenced in Sections 1 and 3.2
has its underlying greedy move rule formalized via `IsGreedyDestroyMove` and
`BWinsByGreedyDestroy`.

## Module Structure

- `Papers/arxiv_2508_00246.lean`: top-level umbrella module re-exporting all paper modules.
- `Papers/arxiv_2508_00246/Defs.lean`: `Player`, `initBoard`, `AWinsTerm`, `AWinsFrom`,
  `BWinsFrom`, `AWins`, `BWins`, Zermelo determinacy, divisor monotonicity, trivial divisor
  $d = 1$ (`aWinsFrom_one`, `aWins_one`), `residueMap`, `modRel`, and `IsSuperfluous`.
- `Papers/arxiv_2508_00246/ResidueCounts.lean`: `resCount`, `rem`, `selfInvRes`, `MeetsACriterion`,
  `IsASituation`, `resCount_initBoard`, `aWinsFrom_congr_resCount`, `bWinsFrom_congr_resCount`,
  `aWinsFrom_congr_map_residueMap`, and `bWinsFrom_congr_map_residueMap`.
- `Papers/arxiv_2508_00246/PlayerA.lean`: `card_even_of_isASituation`,
  `isASituation_iff_exists_partition_pairs`, `AWinsByPairing`, `aWinsByPairing_of_isASituation`,
  `aWinsFrom_of_isASituation`, `exists_erase_isASituation_of_d_mem_basic`, and
  `aWins_of_d_mem_basic`.
- `Papers/arxiv_2508_00246/XYZStrategy.lean`: `AWinsByYZPhase`, `AWinsByXYZStrategy`,
  `IsXYZSituation`, `isXYZSituation_iff_meetsACriterion`, `isXYZSituation_iff_modRel`,
  `aWinsByXYZStrategy_of_isXYZSituation`, `aWinsByXYZStrategy_of_modRel`,
  `aWinsFrom_of_isXYZSituation`, `not_isXYZSituation_of_selfInv_lt_three`,
  `exists_erase_aWinsByYZPhase_of_two_mem_selfInvRes`, and
  `exists_erase_selfInv_aWinsFrom_of_isXYZSituation`.
- `Papers/arxiv_2508_00246/PlayerAFamilies.lean`: `aWins_of_d_two_three`, `aWins_of_d_le_six`,
  `odd_and_five_le_of_even_divisor_family`, `aWins_of_even_divisor_family`,
  `odd_and_five_le_of_odd_divisor_family`, and `aWins_of_odd_divisor_family`.
- `Papers/arxiv_2508_00246/PlayerB.lean`: `destroyCost`, `destroyCost_eq_zero_iff`,
  `bWinsFrom_of_destroyCost_le`, `bWins_of_d_between`, `bWins_of_d_ge_add_three`, and
  `bWins_of_even`.
- `Papers/arxiv_2508_00246/SuboptimalPlay.lean`: `destroyCost_erase_lt_of_le`,
  `IsGreedyDestroyMove`, `BWinsByGreedyDestroy`, `bWinsFrom_of_suboptimal_move`,
  `bWinsByGreedyDestroy_of_suboptimal_move`, `bWinsByGreedyDestroy_of_nonwinning_move`,
  `bWinsFrom_of_suboptimal_first_move`, `bWinsFrom_of_suboptimal_midgame_move`,
  `two_mul_destroyCost_eq_card_iff_isASituation`,
  `bWinsByGreedyDestroy_of_not_isASituation_of_selfInv_le_two`,
  `aWinsFrom_iff_isASituation_of_even_card`, `aWinsFrom_erase_iff_isASituation_of_odd_card`,
  `aWinsFrom_erase_iff_isASituation`, and `exists_suboptimal_first_move`.
- `Papers/arxiv_2508_00246/Examples.lean`: concrete game instances ($Z(2017, 8)$, $Z(15, 7)$,
  $Z(15, 6)$, $Z(13, 4)$, $Z(17, 5)$, $Z(15, 9)$, $Z(15, 13)$, $Z(29, 7)$, $Z(17, 7)$,
  $Z(23, 26)$, $Z(4, 2)$, $Z(6, 4)$, $d = 42$, $d = 19$) and sharpness witness $Z(5, 2)$.

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2508_00246`:

- **Section 2.2 (Combinatorial game determinacy)** (`Foundations_of_the_Game.tex:35–40`):
  `aWinsFrom_or_bWinsFrom`, `not_aWinsFrom_and_bWinsFrom`, `bWinsFrom_iff_not_aWinsFrom`,
  `bWins_iff_not_aWins`.
- **Section 2.3 & Definition 2.3.1 (General rules of $Z(n, d)$)** (`Foundations_of_the_Game.tex:53–66`):
  `Player`, `initBoard`, `AWinsTerm`, `AWinsFrom`, `BWinsFrom`, `AWins`, `BWins`, `aWinsFrom_one`,
  `aWins_one`.
- **Section 2.4 (Modular reduction)** (`Foundations_of_the_Game.tex:82–89`):
  `residueMap`, `residueMap_lt`, `residueMap_eq_iff_modEq`, `add_modEq_add_residueMap`,
  `dvd_add_residueMap_iff`, `dvd_add_mod_iff`, `dvd_add_iff_mod`, `aWinsFrom_congr_resCount`,
  `bWinsFrom_congr_resCount`, `resCount_eq_count_map_residueMap`, `aWinsFrom_congr_map_residueMap`,
  `bWinsFrom_congr_map_residueMap`.
- **Definition 2.4.2** (`Foundations_of_the_Game.tex:131–146`):
  `modRel`, `modRel_symm`, `IsSuperfluous`, `isSuperfluous_iff_not_mem_modRel`, `resCount`,
  `resCount_eq_card_modEq`, `rem`.
- **Lemma 2.4.3** (`Foundations_of_the_Game.tex:151–159`):
  `resCount_initBoard`.
- **Definition 3.1.1 & pair-partition characterization**
  (`Optimal_Strategies.tex:10–26`):
  `selfInvRes`, `mem_selfInvRes_iff`, `MeetsACriterion`, `IsASituation`,
  `isASituation_iff_exists_partition_pairs`.
- **Lemma 3.1.2** (`Optimal_Strategies.tex:28–30`):
  `AWinsByPairing`, `aWinsByPairing_of_isASituation`, `aWinsFrom_of_isASituation`.
- **Theorem 3.1.4** (`Optimal_Strategies.tex:56–58`):
  `exists_erase_isASituation_of_d_mem_basic`, `aWins_of_d_mem_basic`.
- **Definition 3.1.6** (`Optimal_Strategies.tex:82–89`):
  `AWinsByYZPhaseState`, `AWinsByYZPhase`, `AWinsByXYZStrategy`.
- **Lemma 3.1.7 & self-inverse opening remark**
  (`Optimal_Strategies.tex:93–110`):
  `IsXYZSituation`, `isXYZSituation_iff_meetsACriterion`, `isXYZSituation_iff_modRel`,
  `aWinsByXYZStrategy_of_isXYZSituation`, `aWinsByXYZStrategy_of_modRel`,
  `aWinsFrom_of_isXYZSituation`, `not_isXYZSituation_of_selfInv_lt_three`,
  `exists_erase_aWinsByYZPhase_of_two_mem_selfInvRes`,
  `exists_erase_selfInv_aWinsFrom_of_isXYZSituation`.
- **Theorem 3.1.8** (`Optimal_Strategies.tex:115–123`):
  `aWins_of_d_two_three`, `aWins_of_d_le_six`.
- **Theorem 3.1.10** (`Optimal_Strategies.tex:158–166`):
  `odd_and_five_le_of_even_divisor_family`, `aWins_of_even_divisor_family`,
  `odd_and_five_le_of_odd_divisor_family`, `aWins_of_odd_divisor_family`.
- **Theorem 3.2.1** (`Optimal_Strategies.tex:212–214`):
  `bWins_of_d_between`.
- **Theorem 3.2.3** (`Optimal_Strategies.tex:247–249`):
  `bWins_of_d_ge_add_three`.
- **Theorem 3.2.5** (`Optimal_Strategies.tex:265–267`):
  `bWins_of_even`.
- **Theorem 3.2.6** (`Optimal_Strategies.tex:287–289`):
  `IsGreedyDestroyMove`, `BWinsByGreedyDestroy`,
  `two_mul_destroyCost_le_card_of_selfInv_le_two`,
  `two_mul_destroyCost_eq_card_iff_isASituation`,
  `bWinsByGreedyDestroy_of_not_isASituation_of_selfInv_le_two`,
  `aWinsFrom_iff_isASituation_of_even_card`, `aWinsFrom_erase_iff_isASituation_of_odd_card`,
  `bWinsFrom_of_suboptimal_move`, `bWinsByGreedyDestroy_of_suboptimal_move`,
  `bWinsByGreedyDestroy_of_nonwinning_move`, `bWinsFrom_of_suboptimal_first_move`,
  `bWinsFrom_of_suboptimal_midgame_move`, `aWinsFrom_erase_iff_isASituation`,
  `exists_suboptimal_first_move`.
- **Examples & Sharpness Remarks** (`Foundations_of_the_Game.tex`, `Optimal_Strategies.tex`):
  `isASituation_2017_8_erase`, `aWins_2017_8`, `resCount_initBoard_15_7`,
  `isASituation_15_7_erase`, `aWins_15_7`, `mem_modRel_15_7_3_11`, `aWins_15_basic`,
  `bWins_15_13`, `not_isXYZSituation_15_13`, `not_aWinsByXYZStrategy_15_13`,
  `aWinsByXYZStrategy_15_6`, `aWins_15_6`, `aWinsByXYZStrategy_13_4`, `aWinsByXYZStrategy_17_5`,
  `aWins_42_family`, `aWins_42_examples`, `aWins_19_family`, `aWins_19_examples`,
  `mod_19_of_38_mul_add_35`, `bWins_15_9`, `isSuperfluous_15_9_fig5`, `aWins_29_7`, `bWins_17_7`,
  `isSuperfluous_23_26_iff`, `bWins_23_ge_26`, `bWins_4_2`, `bWins_6_4`,
  `not_isASituation_5_2_erase_2`, `aWinsFrom_5_2_any_first_move`,
  `not_isASituation_15_7_erase_2`, `bWinsByGreedyDestroy_15_7_erase_2`.
