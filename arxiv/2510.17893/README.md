# A Closed Form for the Pulsar Sequence (`arXiv:2510.17893v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of all definitions, constructions, lemmas, theorems, and corollaries in *"A Closed Form for the Pulsar Sequence"* by Ryan Liu and Vadim Ponomarenko (`arXiv:2510.17893v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: A Closed Form for the Pulsar Sequence
- **Authors**: Ryan Liu, Vadim Ponomarenko
- **Preprint**: `arXiv:2510.17893v1` (submitted 2025-10-18, updated 2025-10-22), <https://arxiv.org/abs/2510.17893>
- **Copyright**: Copyright © 2025 Ryan Liu, Vadim Ponomarenko
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind (see CC BY 4.0 Section 5 at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adapted work translating the definitions, mathematical statements, and proofs of `arXiv:2510.17893v1` into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by Ryan Liu or Vadim Ponomarenko is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2510_17893` and are re-exported by [`Papers/arxiv_2510_17893.lean`](Papers/arxiv_2510_17893/):

- [`Papers/arxiv_2510_17893/Puzzle.lean`](Papers/arxiv_2510_17893/Puzzle.lean): models an `N × N` Pulsar puzzle as a `LatinSquare (Fin N)` equipped with the clockwise circled spiral predicate `isCircled`, row/column uncircled counts (`rowUncircledCount`, `colUncircledCount`) and their bijectivity (`uncircledCount_bijective`), spiral piece coordinates (`dualCell`, `pulsarCell`), and boundary/interior entry bounds (`IsPulsarPuzzle.corner_values`, `IsPulsarPuzzle.inner_bounds`).
- [`Papers/arxiv_2510_17893/Lifting.lean`](Papers/arxiv_2510_17893/Lifting.lean): proves row/column entry tiering (`IsPulsarPuzzle.hasTieredEntries`), constructs the inductive restriction (`restrictPuzzle`) and lifting (`liftPuzzle`) maps between sizes `m + 1` and `m + 2`, and proves existence and uniqueness of a Pulsar puzzle for every `N ≥ 1` (`existsUnique_pulsarPuzzle`, `pulsarPuzzle`).
- [`Papers/arxiv_2510_17893/Sequence.lean`](Papers/arxiv_2510_17893/Sequence.lean): defines the Pulsar and Dual sequence triangular arrays (`pulsarSeq`, `dualSeq`) and proves the duality identity `d_N(a, b) = N + 1 - p(a, b)` (`dualSeq_eq`), involution (`dualSeq_involutive`), symmetric sum property `p(a, b) + p(a, a + 1 - b) = a + 1` (`pulsarSeq_symm_sum`), spiral-piece partition and single-row/column alignment (`existsUnique_dualCell_of_isCircled`, `existsUnique_pulsarCell_of_not_isCircled`, `dualCell_same_row_or_col`, `pulsarCell_same_row_or_col`), and full-puzzle characterization (`pulsarPuzzle_eq_of_isCircled`, `pulsarPuzzle_eq_of_not_isCircled`).
- [`Papers/arxiv_2510_17893/MainResults.lean`](Papers/arxiv_2510_17893/MainResults.lean): formalizes and proves all six compiled results (`Lemma 1`, `Theorems 2–5`, and `Corollary 1`) in Section *New Main Results* together with an explicit `N = 5` puzzle witness:
  - **Lemma 1** (`first_col_eq_last_col_sub_one`): in rows `2 ≤ j ≤ N`, the first-column entry is one less than the last-column entry.
  - **Theorem 2** (`pulsarSeq_self`): `p(N, N) = 1` for all `N ≥ 1`.
  - **Theorem 3** (`pulsarSeq_one`): `p(N, 1) = N` for all `N ≥ 1`.
  - **Theorem 4** (`first_col_eq_penultimate_col_add_one`, `pulsarSeq_recurrence`): in rows `3 ≤ j ≤ N - 1`, the first-column entry is one greater than the `(N - 1)`-th column entry, and `p(a, b) = p(a - 2, a - b) + 1` for `a ≥ 3` and `2 ≤ b ≤ a - 1`.
  - **Theorem 5** (`pulsarStep`, `pulsarStep_eq_rat`, `pulsarSeq_closedForm`, `pulsarSeq_closedForm_of_eq`, `pulsarSeq_closedForm_exists_step`): closed form `p(a, b) = (a + 1) * (1 + (-1)^n) / 2 - b * (-1)^n` where `n = (a - 1) / 2 - |b - (a + 1) / 2|`, including direct rational-exponent equality and existential step formulations.
  - **Corollary 1** (`pulsarThreshold`, `pulsarSeq_altFormula`): modular parity formula `p(a, b) = a + 1 - b` when `b ≡ q(a, b) [MOD 2]` and `b` otherwise, where `q(a, b) = if 2 * b < a + 1 then 1 else a`.
  - **Explicit `N = 5` Witness** (`exists_nondegenerate_pulsarPuzzle_witness`): explicit non-vacuity witness on the `5 × 5` Pulsar puzzle (`Fin 5`) verifying its solved grid entries.
