# The $3\times 3$ Solution to the Game of Tak (`arXiv:2509.05844v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

*Source*: Joseph E. Marrow, *"The $3\times 3$ Solution to the Game of Tak"*, `arXiv:2509.05844v1` (`3x3_Solved_Tak.tex`).

### 1. Board-Boundary Off-by-One in Section 2 (Option 4 and Theorem 1)

- **Location**: `3x3_Solved_Tak.tex:99–240` (`arXiv:2509.05844v1`), Section 2: the $4 \times 4$ tall-tower example (Option 4, lines 161–172) and Theorem 1 (lines 233–240).
- **Statement in source**:
  - Lines 99 and 231 state that on a $4 \times 4$ grid, moving the top $4$ stones of a $5$-stone tower to the right admits $8$ options, including Option 4 (lines 161–172), which leaves the bottom stone on the starting square and drops one stone onto each of $4$ successive squares to the right (`[1, 1, 1, 1]`).
  - Theorem 1 (lines 233–240) states: *"There are $2^{\min(n,t)}-1$ possible ways a tower with height $t$ can fall"*, proved via $\sum_{k=1}^{\min(n,t)} 2^{k-1} = 2^{\min(n,t)} - 1$.
- **Note**: The sum $\sum_{k=1}^{\min(n,t)} 2^{k-1} = 2^{\min(n,t)} - 1$ counts unconstrained carry-limit compositions of $k \in \{1, \dots, \min(n,t)\}$ without checking whether the target squares remain on the $n \times n$ board. However, under the paper's own board and movement rules (Section 2, line 97; Section 3, line 256: *"First, $f2$ needs to exist"*), the first drop lands on the square adjacent to the starting square, so a slide dropping stones onto $m$ distinct squares occupies $m + 1$ squares in a row or column. On an $n \times n$ grid, every legal slide therefore satisfies `drops.length < n` (at most $n - 1$ target squares ahead of any square).
  - In the $4 \times 4$ worked example, Option 4 (`[1, 1, 1, 1]`) requires $5$ squares in a row and is illegal from every square and direction on a $4 \times 4$ grid; only $7$ legal options exist for moving all $4$ top stones (Options 1–3 and 5–8), and $14$ legal single-direction fall patterns exist in total from an edge square (not $15$).
  - More generally, for any $t \ge n \ge 1$, the unique all-ones composition `List.replicate n 1` of length $n$ is illegal from every square and direction on an $n \times n$ board, so the maximum number of legal single-direction fall patterns is $2^n - 2$ rather than $2^n - 1$. (When $t < n$, every valid composition has length $\le t \le n - 1$, so all $2^t - 1$ patterns fit from an edge square.)
- **Formalization in `Papers/arxiv-2509.05844/Combinatorics.lean`** (all proved under standard Lean axioms):
  - Unconstrained carry-limit composition count (matching the paper's proof): `Papers.arxiv_2509_05844.card_towerFall` and `Papers.arxiv_2509_05844.card_towerDropList`.
  - Counterexamples on the $n \times n$ board: `Papers.arxiv_2509_05844.option4_illegal_on_4x4` and `Papers.arxiv_2509_05844.replicate_one_illegal_on_board` (with concrete $4 \times 4$ realizability witness `Papers.arxiv_2509_05844.section2_tall_tower_board_witness` showing Options 1–3 and 5–8 are legal East slides while Option 4 is illegal).
  - Sharp repaired count from an unobstructed edge square: `Papers.arxiv_2509_05844.card_boardTowerDropList_edge` and `Papers.arxiv_2509_05844.sharp_board_tower_counts` ($14$ for $n = 4, t = 5$; $6$ for $n = 3, t = 3$).
- **Impact on downstream results**: None. Theorem 2 and Theorem 3 do not depend on the inaccurate all-ones pattern; on the $3 \times 3$ board, the exact legal-move predicates `isLegalMove` and `isLegalMove3` already exclude the off-board 3-step slide `[1, 1, 1]` (`.d111`).

## Source & Attribution

- **Title**: *The $3\times 3$ Solution to the Game of Tak*
- **Author(s)**: Joseph E. Marrow
- **Copyright**: Copyright © 2025 Joseph E. Marrow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05844 (`arXiv:2509.05844v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Joseph E. Marrow's paper *"The $3\times 3$ Solution to the Game of Tak"* (`arXiv:2509.05844v1`). Every theorem, worked example, symmetry reduction, and forced-win game analysis in Sections 1–4 and the Appendix is formalized inside `namespace Papers.arxiv_2509_05844` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no external axioms.

One minor board-boundary discrepancy in Section 2 (Theorem 1 and Option 4 of the $4 \times 4$ tall-tower diagram, where dropping $n$ stones one per square requires $n + 1$ squares in a row) is documented with formal counterexamples and a sharp amended theorem in [Formalization Notes](#formalization-notes). Both the paper's unconstrained composition count $2^{\min(n, t)} - 1$ and the sharp $n \times n$ board-boundary count ($2^t - 1$ for $t < n$, $2^n - 2$ for $t \ge n$) are proved in `Combinatorics.lean`.

## Module Map

- `Papers/arxiv-2509.05844.lean`: Umbrella export module re-exporting all submodules.
- `Papers/arxiv-2509.05844/Defs.lean`: Core rules of $n \times n$ Tak—players, stone kinds (`flat`, `standing`, `capstone`), board coordinates `Coord n = Fin n × Fin n`, towers (`Stack`), boards (`Board n`), orthogonal adjacency (`IsOrthAdj`), road chains (`HasNorthSouthRoad`, `HasEastWestRoad`, `HasRoad`), full-board flat-stone victories (`flatCount`, `HasFlatWin`, `IsWin`), legal placements and tower slides with capstone flattening (`isLegalMove`, `applyMove`), and the Section 3 worked $6 \times 6$ notation example `c2>231` (`section3_c2_east_231_spec`).
- `Papers/arxiv-2509.05844/Combinatorics.lean`: Table 1 piece supplies (`flatStoneSupply`, `capstoneSupply`, `availStones`), **Theorem 1** (`card_towerFall`, `card_towerDropList`) proved via `Mathlib`'s `Composition`, the Section 2 $4 \times 4$ tall-tower example (`section2_tall_tower_example`), the board-boundary counterexamples and adjusted formulation (`option4_illegal_on_4x4`, `replicate_one_illegal_on_board`, `card_boardTowerDropList_edge`, `section2_tall_tower_board_witness`), and **Theorem 2** (`max_game_length_le`, `length_le_placementCount_mul_of_rule`) proved from the contiguous-window $k$-move placement rule (`HasKMovePlacementRule`), together with the single-exhaustion sharpening and tournament 30-move values.
- `Papers/arxiv-2509.05844/Symmetry.lean`: Explicit 9-cell $3 \times 3$ board carrier `Board3` equivalent to `Board 3` (`board3Equiv`), $3 \times 3$ moves (`Move3`, `isLegalMove3`, `applyMove3`, `legalMoves3`), the dihedral group $D_4$ (`BoardSym`), the 7 canonical post-Turn-2 game positions (`game1Board`–`game4Board` and `gameABoard`–`gameCBoard`), pairwise $D_4$-inequivalence (`sevenCanonicalGames_pairwise_inequivalent`), and the exhaustive reduction of all $9 \times 8 = 72$ initial two-stone positions (`initialPosition_reduces_to_sevenCanonicalGames`).
- `Papers/arxiv-2509.05844/AppendixSolutions.lean`: Recursive forced-win predicate `ForcesWhiteWin3`, strategy certificate trees (`BlackNodeStrategy`), sound kernel-checked verifier (`verifyBlackNode_sound`), and forced White wins for Appendix Games A, B, and C (`gameA_forcesWhiteWin3`, `gameB_forcesWhiteWin3`, `gameC_forcesWhiteWin3`).
- `Papers/arxiv-2509.05844/AturanGames123.lean`: Kernel-verified winning strategies and forced White wins for Section 4 Aturan Games 1, 2, and 3 (`game1_forcesWhiteWin3`, `game2_forcesWhiteWin3`, `game3_forcesWhiteWin3`).
- `Papers/arxiv-2509.05844/AturanGame4Main.lean`: Kernel-verified winning strategy and forced White win for Section 4 Aturan Game 4 (`game4_forcesWhiteWin3`), unified 7-game theorem (`sevenCanonicalGames_forcesWhiteWin3`), and **Theorem 3** up to $D_4$ symmetry (`white_forced_win_from_any_initial_position`).
- `Papers/arxiv-2509.05844/Bridge.lean`: Soundness and completeness of the move generator (`mem_legalMoves3_iff`), $D_4$-equivariance of all $3 \times 3$ rules and forced wins (`ForcesWhiteWin3.applySym`), the direct symmetry-unwrapped **Theorem 3** (`white_forced_win_direct`), and the standard corner-opening corollary (`white_forced_win_corner_opening`).
- `Papers/arxiv-2509.05844/BoardEquiv.lean`: Full semantic equivalence between `Board3`/`Move3` and the general `Board 3`/`Move 3` rules (`Board3.hasRoad_iff_hasRoad`, `Board3.isFull_iff_isBoardFull`, `Board3.flatCount_eq`, `Board3.isWin_iff_isWin`, `Board3.isLegalMove3_eq_isLegalMove`, `Board3.exists_move3_of_isLegalMove`, `Board3.toBoard_applyMove3`), stone-supply non-exhaustion within 6 rounds (`Board3.stoneCount_applyMove3_le`, `turn2_stoneCount_within_supply`), and **Theorem 3** stated directly on the general `Defs.lean` rules (`white_forced_win_general`).

## Paper-to-Lean Correspondence

| Paper Reference (`3x3_Solved_Tak.tex`) | Lean Declaration (`Papers.arxiv_2509_05844`) |
| --- | --- |
| Section 2, Table 1 (lines 77–91, 247) | `flatStoneSupply`, `capstoneSupply`, `availStones` |
| Section 2, $4 \times 4$ tall-tower example (lines 99–231) | `section2_tall_tower_example`, `option4_illegal_on_4x4`, `section2_tall_tower_board_witness` |
| Section 2, Theorem 1 (lines 233–240) | `card_towerFall`, `card_towerDropList` (unconstrained); `replicate_one_illegal_on_board`, `card_boardTowerDropList_edge` (board-boundary repair, see `## Formalization Notes`) |
| Section 2, Theorem 2 & sharpness remark (lines 242–249) | `length_le_placementCount_mul_of_rule`, `max_game_length_le`, `max_game_length_single_exhaustion_le`, `tournament_30_move_bound_values` |
| Section 3, `c2>231` example (line 256) | `move_c2_east_231`, `section3_c2_east_231_spec` |
| Section 4 & Appendix, 72-opening reduction (lines 265–353, 767–831) | `sevenCanonicalGames_pairwise_inequivalent`, `initialPosition_reduces_to_sevenCanonicalGames` |
| Section 4, Aturan Games 1–4 (lines 358–741) | `game1_forcesWhiteWin3`, `game2_forcesWhiteWin3`, `game3_forcesWhiteWin3`, `game4_forcesWhiteWin3` |
| Appendix, Corner-Opening Games A–C (lines 838–1268) | `gameA_forcesWhiteWin3`, `gameB_forcesWhiteWin3`, `gameC_forcesWhiteWin3`, `white_forced_win_corner_opening` |
| Section 4, Theorem 3 (lines 261–263) | `white_forced_win_from_any_initial_position`, `white_forced_win_direct`, `white_forced_win_general` |

## Verification

All 7 winning strategies are verified directly by the Lean kernel via `verifyBlackNode_sound` and bridged to the general $n \times n$ Tak rules on `Board 3` in `BoardEquiv.lean`.
