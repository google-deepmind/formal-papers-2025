# Formalization of *A Study Of Sudoku Solving Algorithms: Backtracking and Heuristic* (`arXiv:2507.09708`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the Sudoku problem specification, all eleven
algorithms (Figs. 1–11), and the heuristic cost function from Apekshya Bhattarai, Dinisha Uprety,
Pooja Pathak, Safal Narshing Shrestha, Salina Narkarmi, and Sanjog Sigdel, *"A Study Of Sudoku
Solving Algorithms: Backtracking and Heuristic"* (`arXiv:2507.09708`).

## Source & Attribution

- **Title**: *A Study Of Sudoku Solving Algorithms: Backtracking and Heuristic*
- **Author(s)**: Apekshya Bhattarai, Dinisha Uprety, Pooja Pathak, Safal Narshing Shrestha, Salina Narkarmi, Sanjog Sigdel
- **Copyright**: Copyright © 2025 Apekshya Bhattarai, Dinisha Uprety, Pooja Pathak, Safal Narshing Shrestha, Salina Narkarmi, Sanjog Sigdel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09708 (`arXiv:2507.09708v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization models $9 \times 9$ Sudoku grids over the canonical upstream matrix carrier
`Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))` and bridges directly to
`Matrix.IsSudokuMatrixFinSq` (`n = 3`) from
`PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration`. All algorithmic definitions
and mathematical theorems are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

- **Formalized in full**: the Sudoku problem specification (§1), all 11 algorithmic procedures
  (Figs. 1–11 in §3.3–§3.4), termination/soundness/completeness of recursive backtracking and
  MRV+LCV forward-checking search, lexicographic minimality of deterministic backtracking,
  exact solvability equivalence between both solvers, puzzle-generator correctness across the
  five difficulty clue counts (§3.2), immediate dead-end pruning, zero-backtrack naked-single
  resolution, explicit dead-end and solvable step-count separation witnesses, exact bounds and
  monotonicity of the heuristic cost function $f(s) = g(s) + h(s)$ (§3.4.2), and the speedup
  ratio definition (§4.1).
- **Out of mathematical scope**: empirical wall-clock runtime measurements and charts produced by
  the authors' Django/Postgres web application on 500 generated puzzles (§3.1, §4 Tables 1–2,
  Figs. 12–13), and informal literature remarks on average-case or asymptotic complexity cited
  without proof ([10], [12], [13]).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_09708.lean` | Public umbrella re-exporting all modules below. |
| `Papers/arxiv_2507_09708/Defs.lean` | $9 \times 9$ grid carrier, `getAffectedCells` (Fig. 8), `isValidMove` / `isValidMoveUnified` (Figs. 1 & 9), `findEmpty` (Fig. 2), partial/complete validity, and equivalence with `Matrix.IsSudokuMatrixFinSq`. |
| `Papers/arxiv_2507_09708/Backtracking.lean` | `solveSudoku` (Fig. 3), `solve` (Fig. 5), `solveSteps`, soundness/completeness/lexicographic minimality, and `generateSudoku` (Fig. 4) with `Difficulty` / `targetClues` (§3.2). |
| `Papers/arxiv_2507_09708/Heuristics.lean` | `initializePossibilities` (Fig. 10), `propagateMove` (Fig. 7), `findMostConstrainedCell` (Fig. 11), `lcvSort`, `heuristics` / `solveSudokuWithHeuristics` (Figs. 6–7), solver equivalence, dead-end pruning, and naked-single cascade. |
| `Papers/arxiv_2507_09708/CostFunction.lean` | Heuristic cost function `pathCost`, `heuristicEstimate`, `totalCost` (§3.4.2), bounds, attainment, monotonicity/strict increase, `speedupRatio` (§4.1), separation witnesses, and joint non-vacuity witness. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2507_09708` |
| :--- | :--- |
| §1 Sudoku specification (`main.tex:49-51`) | `PartialGrid`, `CompleteGrid`, `IsValidPartial`, `IsSolutionOf`, `isValidPartial_ofComplete_iff` |
| §3.2 Difficulty clue counts (`main.tex:90`) | `Difficulty`, `targetClues`, `targetClues_le_81` |
| Fig. 1 `IsValidMove` (`main.tex:100-120`) | `isValidMove`, `isValidMove_eq_true_iff`, `isValidPartial_setCell_some_iff` |
| Fig. 2 `FindEmpty` (`main.tex:125-138`) | `findEmpty`, `findEmpty_eq_none_iff`, `findEmpty_eq_some_iff` |
| Fig. 3 `SolveSudoku` (`main.tex:141-160`) | `solveSudoku`, `solveSudoku_sound`, `solveSudoku_complete`, `solveSudoku_isSome_iff` |
| Fig. 4 `GenerateSudoku` (`main.tex:163-186`) | `fillDiagonalBoxes`, `clearCells`, `generateSudoku`, `isValidPartial_fillDiagonalBoxes`, `generateSudoku_sound`, `exists_generateSudoku_some` |
| Fig. 5 `Solve` (`main.tex:200-222`) | `solve`, `solve_sound`, `solve_complete`, `solve_isSome_iff`, `solve_lex_min`, `solveSteps` |
| Fig. 6 `SolveSudokuWithHeuristics` (`main.tex:240-250`) | `solveSudokuWithHeuristics`, `solveSudokuWithHeuristics_sound`, `solveSudokuWithHeuristics_complete`, `solve_isSome_iff_heuristics_isSome` |
| Fig. 7 `Heuristics` & forward checking (`main.tex:253-297`) | `propagateMove`, `propagateMove_invariant`, `heuristics`, `heuristics_sound`, `heuristics_complete`, `heuristicsSteps`, `heuristicsSteps_eq_one_of_deadEnd`, `heuristicsSteps_eq_card_add_one_of_all_nakedSingles` |
| §3.4.2 LCV ordering (`main.tex:71, 231-232`) | `lcvEliminationCount`, `lcvSort`, `mem_lcvSort_iff`, `nodup_lcvSort`, `lcvSort_pairwise`, `lcvValueOrder` |
| Fig. 8 `GetAffectedCells` (`main.tex:302-328`) | `getAffectedCells`, `mem_getAffectedCells_iff`, `mem_getAffectedCells_comm`, `card_getAffectedCells` |
| Fig. 9 `IsValidMove` unified loop (`main.tex:331-348`) | `isValidMoveUnified`, `isValidMoveUnified_eq_isValidMove` |
| Fig. 10 `InitializePossibilities` (`main.tex:352-374`) | `initializePossibilities`, `initializePossibilities_invariant` |
| Fig. 11 `FindMostConstrainedCell` (`main.tex:377-394`) | `findMostConstrainedCell`, `findMostConstrainedCell_eq_none_iff`, `findMostConstrainedCell_spec`, `findMostConstrainedCell_literal_mismatch` |
| §3.4.2 Cost function $f(s) = g(s) + h(s)$ (`main.tex:403-433`) | `pathCost`, `heuristicEstimate`, `totalCost`, `NoDeadEnd`, `pathCost_eq_clueCount`, `heuristicEstimate_bounds`, `totalCost_bounds`, `totalCost_eq_81_iff`, `totalCost_mono_propagateMove`, `totalCost_lt_propagateMove_of_branch`, `totalCost_lt_propagateMove_of_peer_elim` |
| §4.1 Speedup ratio & search-effort comparison (`main.tex:457`) | `speedupRatio`, `one_lt_speedupRatio_iff`, `exists_valid_grid_heuristicsSteps_lt_solveSteps`, `exists_solvable_grid_heuristicsSteps_lt_solveSteps`, `nonvacuity_joint_witness` |

## Formalization Notes

1. **Return expression in Fig. 11 (`main.tex:391`, `arXiv:2507.09708`)**: In the pseudocode for
   `FindMostConstrainedCell`, lines 387–388 update `best_cell ← (row, col)` and
   `best_values ← values` when a strictly smaller candidate set is found, while line 391 writes
   `\Return (row, col, list(best_values))` using the loop variables `(row, col)` rather than
   `best_cell`. Taken literally, this pairs the final scanned empty cell with the minimum-size
   candidate list; `Papers.arxiv_2507_09708.findMostConstrainedCell_literal_mismatch` proves a
   concrete counterexample on a valid partial $9 \times 9$ grid under standard Lean axioms. The
   formalized `findMostConstrainedCell` returns the intended `(best_cell, best_values)` pair.
2. **LCV value ordering in §3.4.2 (`main.tex:71, 231-232` vs. Fig. 7 `main.tex:265-271`)**: The
   prose of Section 3.4.2 describes combining MRV variable selection with Least Constraining Value
   (LCV) value ordering, whereas the pseudocode in Fig. 7 iterates over `values` (optionally
   shuffled when `useRandomization` holds) without showing an explicit LCV sort step. Our
   formalization parameterizes `heuristics` by an abstract `ValueOrder` policy and proves
   soundness, completeness, solver equivalence, dead-end pruning, and separation for both the
   canonical ordering (`canonValueOrder`) and the explicit LCV ordering (`lcvValueOrder`,
   `lcvSort`).
3. **Dead-end domain guard for $h(s)$ (`main.tex:425`)**: The formula
   $h(s) = \sum_{(i,j) \in \mathrm{possibilities}} 1 / |P(i,j)|$ divides by zero whenever an empty
   cell has $|P(i,j)| = 0$ (an immediately unsolvable dead-end state). The theorems in
   `CostFunction.lean` state the explicit dead-end-free hypothesis `NoDeadEnd P`
   ($\forall p \in \mathrm{possDom}\,P,\; 0 < |P(p)|$), which is jointly inhabited alongside all
   other solver predicates by `Papers.arxiv_2507_09708.nonvacuity_joint_witness`.
