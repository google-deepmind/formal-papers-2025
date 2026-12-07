# Random Construction of Quantum LDPC Codes (`arXiv:2511.04634v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, constructions, algebraic reductions,
complexity bounds, and worked example in Koki Okada and Kenta Kasai, *Random Construction of
Quantum LDPC Codes* (`arXiv:2511.04634v2`).

## Source & Attribution

- **Title**: *Random Construction of Quantum LDPC Codes*
- **Author(s)**: Koki Okada, Kenta Kasai
- **Copyright**: Copyright © 2025 Koki Okada, Kenta Kasai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04634 (`arXiv:2511.04634v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All claims in Sections II–IV of `main.tex` (`arXiv:2511.04634v2`)
are proved using canonical `TauCeti.IsCSSPair`, `TauCeti.CSSCode`, `Matrix.IsBiregular`,
`Matrix.tannerNeighbors`, `Matrix.checkSetNeighbors`, `InformationTheory.QCBaseMatrix`, and
`hammingNorm` carriers.

Two minor repairable discrepancies in `arXiv:2511.04634v2` are documented in
[Formalization Notes](#formalization-notes) with formal counter-witnesses and repaired theorems:
1. **Section II-A** (`main.tex:299-308`): Tiled `I_P` block arrays satisfy `H_X H_Zᵀ = 0` over
   `ZMod 2` iff `Even d_r` (for `0 < P`, `0 < d_c`); counter-witness
   `not_isCSSPair_tiledIdentityMatrix_two_two_three`, sharp characterization
   `isCSSPair_tiledIdentityMatrix_iff`.
2. **Section IV** (`main.tex:507`): The quoted rank `31` (`96 - 31 = 65` degrees of freedom)
   applies to the combined mod-`2` parity and signed-balance constraint matrix
   (`exampleCombinedGF2Matrix_rank`), whereas the parity matrix `A_big mod 2` alone has rank `18`
   (`exampleILPParityGF2Matrix_rank`).

(The `v1` typo in the printed matrix `Δ` at rows `6` and `7`, where `1` had appeared in column `18`
instead of column `19`, was corrected by the authors in `v2` at `main.tex:519-520`, and the new
`v2` final-example rank, dimension, minimum-weight representative, and exact CSS distance claims
`[[32, 8, 2]]` at `main.tex:592-603` are fully formalized in
[ExampleRepair.lean](Papers/arxiv_2511_04634/ExampleRepair.lean).)

**Implementation and future-work remarks**: Section II-F references solving the ILP via the
OR-Tools CP-SAT solver, Section III remarks on empirical laptop runtime, and Section V
("Conclusion and Future Work") outlines future directions (density-evolution analysis, trapping
sets, general stabilizer codes, spatially coupled and multi-edge-type extensions); these
implementation and future-work remarks lie outside the mathematical theorem scope, while the
mathematical soundness, optimality, size-independent complexity bounds, and worked example of the
algorithm are fully verified.

## Module Map

- [Papers/arxiv_2511_04634.lean](Papers/arxiv_2511_04634/) — Root module re-exporting all submodules.
- [CrossSwap.lean](Papers/arxiv_2511_04634/CrossSwap.lean) — Initial tiled identity CSS pairs (`tiledIdentityMatrix`,
  `isBiregular_tiledIdentityMatrix`, `isCSSPair_tiledIdentityMatrix_iff`) and the `2 × 2` cross
  swap (`IsCrossSwapSite`, `crossSwap`, `hammingNorm_row_crossSwap`, `hammingNorm_col_crossSwap`,
  `card_filter_hammingNorm_row_crossSwap`, `card_filter_hammingNorm_col_crossSwap`).
- [Localization.lean](Papers/arxiv_2511_04634/Localization.lean) — Violation localization index sets (`violatedRows`,
  `affectedCols`, `affectedChecks`), `GF(2)` submatrix reduction
  (`isCSSPair_add_iff_submatrix_eq`), and signed-balance weight preservation
  (`rowSignedBalance_eq_zero_iff_card_flips`, `hammingNorm_row_add_iff_rowSignedBalance`,
  `hammingNorm_col_add_iff_colSignedBalance`).
- [ILPRepair.lean](Papers/arxiv_2511_04634/ILPRepair.lean) — Local repair ILP (`parity_mod_two_iff_exists_nat_slack`,
  `ilpParityMatrix`, `ilpParityRhs`, `IsLocalRepairILPFeasible`), soundness/completeness
  (`isLocalRepairILPFeasible_iff_repair`, `repairedCSSCode`, `sum_ilpVec_eq_hammingDist`,
  `exists_min_flip_repair_of_feasible`), zero-violation repair, and role-exchanged iteration
  soundness (`crossSwap_and_repair_step`, `alternatingCrossSwapRepair_step`).
- [ComplexityBounds.lean](Papers/arxiv_2511_04634/ComplexityBounds.lean) — Size-independent bounds on `|I|`, `|J|`, `v`,
  `|K|`, `m`, `|I| + |J|`, and `v + m` (`localRepair_complexity_bounds`,
  `localRepair_complexity_bounds_of_isBiregular`, `localRepair_complexity_bounds_three_eight`),
  plus lifting-size independence witness `tiledIdentityMatrix_three_eight_complexity_bounds`.
- [Example.lean](Papers/arxiv_2511_04634/Example.lean) — Worked `12 × 32` `(3, 8)`-regular initial CSS pair
  (`exampleHX`, `exampleHZ`), `(10, 6)/(7, 23)` cross swap (`exampleHX'`), localization sets
  (`exampleI`, `exampleJ`, `exampleK`), and rank analysis (`exampleSubHX'_rank`,
  `exampleCombinedGF2Matrix_rank`, `exampleILPParityGF2Matrix_rank`).
- [ExampleRepair.lean](Papers/arxiv_2511_04634/ExampleRepair.lean) — Printed `Δ` ILP feasibility witness
  (`exampleDelta`, `isLocalRepairILPFeasible_exampleDelta`), verification of `H_Z'`
  (`isCSSPair_example_paperHZ'`, `isBiregular_example_paperHZ'`), and final randomized
  `[[32, 8, 2]]` CSS pair (`exampleRandomizedHX`, `exampleRandomizedHZ`,
  `exampleRandomizedCSSCode`, `exampleRandomizedHX_rank`, `exampleRandomizedHZ_rank`,
  `exampleRandomizedCSSCode_logicalQubits`, `exampleRandomizedCSSCode_finrank_codeX`,
  `exampleRandomizedCSSCode_finrank_codeZ`, `exampleRandomizedRepX`, `exampleRandomizedRepZ`,
  `exampleRandomizedCSSCode_distX`, `exampleRandomizedCSSCode_distZ`,
  `exampleRandomizedCSSCode_minDist`).

## Formalization Notes

This document records minor discrepancies observed during formalization of
Koki Okada and Kenta Kasai, *Random Construction of Quantum LDPC Codes*
(`arXiv:2511.04634v2`, `main.tex`). Each item is
paired with a formal counter-witness and repaired theorem proved under standard Lean axioms.

### 1. Parity Requirement on `d_r` in Tiled Identity Construction (Section II-A)

- **Source location**: `main.tex:299-308` (`arXiv:2511.04634v2`).
- **Discrepancy**: Section II-A states that tiling the `P × P` identity matrix `I_P` in a
  `d_c × d_r` block array yields `H_X = H_Z` satisfying `H_X H_Zᵀ = 0` without specifying that
  `d_r` must be even.
- **Explanation**: Over `GF(2)` (`ZMod 2`), each `(a, a')` block of `H_X * H_Zᵀ` equals
  `d_r • I_P`, which vanishes for `0 < P` and `0 < d_c` if and only if `d_r` is even.
- **Formal witness and repair** (`Papers/arxiv_2511_04634/CrossSwap.lean`):
  - Counterexample: `Papers.arxiv_2511_04634.not_isCSSPair_tiledIdentityMatrix_two_two_three`
    shows `tiledIdentityMatrix 2 2 3` is `(2, 3)`-biregular yet fails `IsCSSPair`.
  - Exact characterization and repair: `Papers.arxiv_2511_04634.tiledIdentityMatrix_mul_transpose_apply`,
    `Papers.arxiv_2511_04634.isCSSPair_tiledIdentityMatrix_of_even`, and
    `Papers.arxiv_2511_04634.isCSSPair_tiledIdentityMatrix_iff`.

### 2. Rank of the Parity System vs. Combined Mod-2 Constraint Matrix (Section IV)

- **Source location**: `main.tex:507` (`arXiv:2511.04634v2`).
- **Discrepancy**: In the worked `12 × 32` example (`v = 96` variables), the text states that
  "the parity matrix has rank 31, yielding 96 - 31 = 65 degrees of freedom".
- **Explanation**: Over `GF(2)`, the parity constraint matrix `A_big` alone consists of six
  independent `6 × 16` blocks `(H_X')_{K,J}` each of rank `3`, so `A_big mod 2` has rank
  `6 × 3 = 18` (`78` degrees of freedom). Rank `31` (`65` degrees of freedom) is the rank of the
  combined mod-`2` system obtained by stacking `A_big mod 2` with the mod-`2` reductions of the
  row and column signed-balance equations (noting `1 - 2 H_{Z,i,j} ≡ 1 (mod 2)`).
- **Formal witness and repair** (`Papers/arxiv_2511_04634/Example.lean`):
  - Parity-only rank: `Papers.arxiv_2511_04634.exampleILPParityGF2Matrix_rank` (rank `18`).
  - Submatrix rank: `Papers.arxiv_2511_04634.exampleSubHX'_rank` (rank `3`).
  - Combined constraint rank and kernel dimension:
    `Papers.arxiv_2511_04634.exampleCombinedGF2Matrix_rank` (rank `31`) and
    `Papers.arxiv_2511_04634.exampleCombinedGF2Matrix_finrank_ker` (`65` DoF).
