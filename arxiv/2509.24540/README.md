# Simple In-Place Yet Comparison-Optimal Mergesort (`arXiv:2509.24540`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Christian Siebert, *Simple in-place yet comparison-optimal Mergesort* (`arXiv:2509.24540`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Simple in-place yet comparison-optimal Mergesort*
- **Author(s)**: Christian Siebert
- **Copyright**: Christian Siebert
- **Source**: https://arxiv.org/abs/2509.24540 (`arXiv:2509.24540v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2509_24540` and are re-exported by `Papers/arxiv_2509_24540.lean`:

| Module | Source section (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Section 1, Definition 1 (`def:inplace`) | `IsTotalPreorder`, `IsStableSort`, `IsTotalPreorder.isStableSort_unique`, `IsTotalPreorder.isStableSort_merge`, `IsTotalPreorder.isStableSort_mergeSort`, `IsInPlace`, `IsStrictlyInPlace`, `isInPlace_of_le_clog`, `not_isInPlace_of_linear_even` |
| `Rotation.lean` | Section 2.1, Algorithm 1 (`alg:rotate`), Examples 1–2, Remark `note:rotate_leftright` | `orbitIdx`, `orbitIdx_bijective`, `optimalRotateRange`, `optimalRotate`, `optimalRotate_toList`, `optimalRotate_moves`, `optimalRotateRange_swap_blocks`, `rotate_right_eq_rotate_left`, `rotate_middle_self_dual`, `rotation_example_coprime`, `rotation_example_noncoprime` |
| `CoRanking.lean` | Section 2.2, Algorithm 2 (`alg:coranking`), Figure 1 (`fig:co-ranking`) | `IsCoRankFn`, `IsCoRank`, `isCoRankFn_unique`, `list_merge_eq_append_of_isCoRankFn`, `coRank_first_iter_kLow_safe`, `coRankFn`, `coRank`, `coRankFn_spec`, `coRankFn_comps_le_log_min`, `coRank_comps_isBigO`, `coRankFn_unconditional`, `selectMerged_eq_getElem_merge`, `coRank_figure1_example`, `coRankFnQ_eval_and_count` |
| `AkraBazzi.lean` | Section 3.1, Equation (2) (`eqn:recurrence`) | `mergeAkraA`, `mergeAkraB`, `mergeAkraG`, `mergeAkra_p_eq_one`, `akraBazzi_merge_eq2_isBigO`, `akraBazzi_merge_balanced_isBigO` |
| `InPlaceMerge.lean` | Section 3, Algorithm 4 (`alg:Merge_inplace`), Section 3.1 | `mergeInplaceVerbatim`, `mergeInplaceVerbatim_spec`, `deepMergeArray`, `mergeInplaceVerbatim_depth_deepMergeArray`, `not_isInPlace_verbatim_merge_depth`, `mergeInplaceMid`, `mergeInplaceMid_spec`, `mergeMidCompRec_isBigO`, `mergeInplaceMid_depth_isInPlace`, `mergeInplaceTailRec`, `mergeInplaceTailRecRange_spec`, `mergeInplaceTailRec_depth_isInPlace`, `mergeInplaceMidRangeQ_eval_and_count` |
| `Mergesort.lean` | Section 3, Algorithm 3 (`alg:Mergesort`), Section 3.1, comparison optimality | `mergesortInplace`, `mergesortInplace_spec`, `mergesortInplace_comps_isBigO`, `mergesortInplace_work_isBigO`, `mergesortInplace_isInPlace`, `mergesortVerbatim`, `mergesortVerbatim_spec`, `mergesortVerbatim_depth_deepMergeArray`, `not_isInPlace_verbatim_mergesort_depth`, `mergesortTailRec`, `mergesortTailRec_spec`, `mergesortInplaceQ`, `mergesortInplaceQ_isSort`, `mergesortInplaceQ_upperBound`, `mergesortInplaceQ_lowerBound`, `mergesortInplace_comparison_optimal`, `mergesortInplace_stability_witness`, `verbatim_vs_repaired_depth_witness` |

## Upstream Reuse

This formalization builds directly on canonical upstream libraries rather than re-proving them:

- **Mathlib**: `AkraBazziRecurrence` (`Mathlib.Computability.AkraBazzi.AkraBazzi`, `GrowsPolynomially`, `growsPolynomially_log`, `isBigO_asympBound`) for solving Equation (2); `List.rotate` (`Mathlib.Data.List.Rotate`) for array rotation semantics; `List.merge` and `List.mergeSort` (`Mathlib.Data.List.Sort`) for canonical stable merge and mergesort specifications; `Asymptotics.IsBigO` and `Nat.log` / `Nat.clog` for complexity bounds.
- **Cslib**: `Cslib.Query.FreeM`, `Cslib.Query.LEQuery`, `Cslib.Query.IsSort`, `Cslib.Query.UpperBound`, `Cslib.Query.LowerBound`, and `Cslib.Query.IsSort.lowerBound_infinite` (`Cslib.Algorithms.Lean.Query.*`) for formalizing comparison-tree query complexity and the `⌈log₂(n!)⌉ = Ω(n log n)` information-theoretic lower bound.

## Formalization Notes

- **Recursion stack depth of verbatim Algorithm 4 (`alg:Merge_inplace`, `main.tex`, lines 779–801, 810–811, 881–885, `arXiv:2509.24540`)**:
  - In Section 3 prose (`main.tex`, lines 742–744), the splitting rank `i` is noted to be chosen close to the middle of the combined array for performance, whereas Algorithm 4's pseudocode (`main.tex`, line 791) sets `i ← n₁` and recurses unconditionally on `(A, j, n₁ - j)` (total size `n₁`) and `(B, k, n₂ - k)` (total size `n₂`).
  - Verbatim Algorithm 4 (`mergeInplaceVerbatim`) and verbatim Algorithm 3 + 4 (`mergesortVerbatim`) still satisfy exact stability (`= List.merge` / `= List.mergeSort`), linear `O(n)` merge comparisons (`≤ 9 * n`), `O(n log n)` sort comparisons, and `O(n log n)` / `O(n log² n)` element moves (`mergeInplaceVerbatim_spec`, `mergesortVerbatim_spec`).
  - However, the `O(log n)` recursion-stack space claim (`main.tex`, lines 783, 810–811, 881–885) does not hold for the verbatim pseudocode `i ← n₁`: on the family of distinct-key equal-half sorted arrays `deepMergeArray m = [1, 2, ..., m, 0, m + 1, ..., 2m - 1]` of length `n = 2m` (`m ≥ 1`), the first call splits at `(j, k) = (m - 1, 1)`, so the non-tail left recursive call has sizes `(m - 1, 1)` and descends linearly `(m - 1, 1) → (m - 2, 1) → ... → (0, 1)` to exact depth `m = n / 2`. This is proved under standard Lean axioms by `Papers.arxiv_2509_24540.mergeInplaceVerbatim_depth_deepMergeArray`, `Papers.arxiv_2509_24540.not_isInPlace_verbatim_merge_depth`, `Papers.arxiv_2509_24540.mergesortVerbatim_depth_deepMergeArray`, and `Papers.arxiv_2509_24540.not_isInPlace_verbatim_mergesort_depth`, with concrete witness `Papers.arxiv_2509_24540.verbatim_vs_repaired_depth_witness`.
  - **Repairs formalized**: We formalize two sharp repairs restoring the claimed `O(log n)` stack space (Definition 1, `c = 1`) along with every downstream stability, comparison, and move bound:
    1. **Repair A (`mergeInplaceMid` / `mergesortInplace`)**: Following Section 3 prose (`main.tex`, lines 742–744), set `i ← ⌊(n₁ + n₂) / 2⌋` and rotate the middle block `A[j .. n₁ + k - 1]` left by `n₁ - j` (or `0` when `k = 0`). Both recursive subproblems have balanced sizes `⌊n / 2⌋` and `⌈n / 2⌉`, matching the Akra–Bazzi Equation (2) recurrence directly (`mergeMidCompRec_isBigO`), achieving `≤ Nat.clog 2 n` merge depth (`mergeInplaceMid_depth_isInPlace`) and `≤ Nat.clog 2 n + 1` sort depth (`mergesortInplace_isInPlace`), as well as `Θ(n log n)` comparison optimality in `Cslib.Query` (`mergesortInplace_comparison_optimal`). Note that for `i = ⌊(n₁ + n₂) / 2⌋` the two middle blocks have lengths `n₁ - j` and `k` which need not be equal, so the self-dual rotation observation in footnote 2 (`main.tex`, lines 754–762, formalized as `rotate_middle_self_dual`) applies specifically to the `i = n₁` case where `n₁ - j = k`.
    2. **Repair B (`mergeInplaceTailRec` / `mergesortTailRec`)**: Keep `i ← n₁` and `optimal_rotate(M, k)` verbatim, recursing on the smaller subproblem (`n₁ ≤ n₂` vs. `n₂ < n₁`) and tail-calling on the larger subproblem, which achieves stack depth `≤ Nat.log 2 n + 1` (`mergeInplaceTailRec_depth_isInPlace`) and `≤ Nat.clog 2 n + 2` for Mergesort (`mergesortTailRec_isInPlace`).
