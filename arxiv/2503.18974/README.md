# Formalization of arXiv:2503.18974 — *A Frequency-Based Algorithm for the Maximal Square Problem in Binary Matrices*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, with no `sorry` or custom axioms) of Swastik Bhandari, *A Frequency-Based Algorithm for the Maximal Square Problem in Binary Matrices*, [arXiv:2503.18974](https://arxiv.org/abs/2503.18974) (`arXiv:2503.18974v4`), built on `Mathlib` and `PaperLib` (`lake build`).

**Scope**: All mathematical definitions, the standard dynamic programming baseline (`dp_lin_1arr` / `dp_quad`), Algorithm 1, the outer and inner loop-invariant correctness proofs (Section 3.3 of `v4`; Theorems 1–2 and Corollary 1 in `v1`), and the explicit and asymptotic $O(mn)$ time and $O(n)$ space complexity bounds (Section 3.4 of `v4`; Theorems 3–4 in `v1`) are formalized in Lean 4. In addition, the formalization includes query-complexity lower bounds and asymptotic optimality (Theorem 5 and Corollary 2 of `v1`), as well as `v1`-only extensions (from the earlier `v1` preprint): the three-dimensional depth-continuous frequency extension (Section 6.2 of `v1`: Definition 1, Proposition 1, Remark 1, Example 1), the Figure 1 $5 \times 5$ step-by-step execution trace, and the Table II edge-case validations (empty, all-zeros, all-ones, single-row, and single-column matrices). Empirical C++ wall-clock runtime and hardware performance counter benchmarks in Sections 4–5 of `v4` (Tables 1–5 and Figures 2–10) are outside formalization scope.

## Formalization Notes

- **Manuscript version alignment (`v4` vs. `v1`)**: The staged source manuscript `main.tex` corresponds to `arXiv:2503.18974v4`, which presents Algorithm 1, its two correctness invariants (Section 3.3), and its $O(mn)$ time / $O(n)$ space analysis (Section 3.4) in prose alongside empirical benchmarks. Earlier material from the `v1` preprint—including explicit theorem numbering (Theorems 1–5, Corollaries 1–2), Eq. (1), Figure 1 ($5 \times 5$ trace), Table II edge cases, and Section 6.2 (3D depth-continuous extension)—is retained and clearly marked in `Papers/arxiv_2503_18974/ThreeDimAndExamples.lean` and the correspondence table below.
- **Faithful alignment with Algorithm 1 (`arXiv:2503.18974v4`)**:
  - `FreqSquareState` maintains a single candidate threshold field `checkMaxSideLength` (matching `check_max_side_length` in Algorithm 1) rather than two lockstep width/height fields, reducing the register space in `freqSquareStateEquiv` and `freqSquareWordCount` to $n + 3$ words.
  - `stepRow` and `freqSquareRowAlg` reset `counter := 0` at row-start (`startRow`) before scanning columns, matching line 4 of Algorithm 1.
  - `freqSquareAlg` charges $n + 3$ initialization steps (`freq[0..n-1] <- 0` plus the three scalar initializations) and executes the outer loop uniformly for all $m, n \in \mathbb{N}$ without short-circuiting `m = 0` or `n = 0`, giving the explicit worst-case step bound $8mn + m + n + 4$ (`freqSquareAlg_hasStepBound`), $17mn$ for $m, n \ge 1$ (`steps_freqSquareAlg_le_of_pos`), and exact empty-matrix step count $m + n + 4$ (`edgeCase_empty`).

## Source & Attribution

- **Title**: *A Frequency-Based Algorithm for the Maximal Square Problem in Binary Matrices*
- **Authors**: Swastik Bhandari
- **Copyright**: Copyright © 2025–2026 Swastik Bhandari (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [arXiv:2503.18974](https://arxiv.org/abs/2503.18974) (`arXiv:2503.18974v4`, with `v1`-only extensions noted above)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties of any kind under Section 5 of CC BY 4.0 (see the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical statements and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Results

1. **Problem Specification, Standard DP, and Frequency Algorithm (`Papers.arxiv_2503_18974.Defs`)**:
   - Exact binary subrectangle and subsquare predicates (`Papers.arxiv_2503_18974.Matrix.HasRectOfOnesEndingAt`, `Papers.arxiv_2503_18974.Matrix.HasSquareEndingAt`, `Papers.arxiv_2503_18974.Matrix.HasSquareOfOnes`), maximal side length `Papers.arxiv_2503_18974.Matrix.maxSquareSide`, and maximal area `Papers.arxiv_2503_18974.Matrix.maxSquareArea`.
   - Column-wise vertical continuity `Papers.arxiv_2503_18974.Matrix.colConsecOnes` and subrectangle characterization `Papers.arxiv_2503_18974.Matrix.hasRectOfOnesEndingAt_iff_forall_colConsecOnes`.
   - Standard dynamic programming table `Papers.arxiv_2503_18974.Matrix.stdDP` and proof of geometric equivalence `Papers.arxiv_2503_18974.Matrix.stdDPMaxSide_eq_maxSquareSide` and `Papers.arxiv_2503_18974.Matrix.stdDPMaxArea_eq_maxSquareArea`.
   - Single-pass frequency state machine (Algorithm 1): `Papers.arxiv_2503_18974.Matrix.FreqSquareState`, `stepCell`, `startRow`, `stepRow`, `runFreqSquare`, `maximalSquareSideAlg`, and `maximalSquareAreaAlg`.

2. **Loop Invariants and Single-Pass Correctness (`Papers.arxiv_2503_18974.Correctness`)**:
   - Outer Loop Invariant (Sec. 3.3 of `v4`; Theorem 1 of `v1`): `Papers.arxiv_2503_18974.Matrix.outer_loop_invariant` and `outer_loop_invariant_at_row` proving `freq j = colConsecOnes M r _ j` after each row.
   - Inner Loop Invariant (Sec. 3.3 of `v4`; Theorem 2 of `v1`): `Papers.arxiv_2503_18974.Matrix.inner_loop_invariant`, `stepCell_trigger_confirms_rect`, and `stepCell_trigger_confirms_square` proving horizontal continuity of qualifying columns and square confirmation when `counter` reaches `checkMaxSideLength`.
   - Single-Pass Correctness (Sec. 3.3 of `v4`; Corollary 1 of `v1`): `Papers.arxiv_2503_18974.Matrix.le_runRowsPrefix_foundMaxWidth_iff`, `maximalSquareSideAlg_eq_maxSquareSide`, `maximalSquareAreaAlg_eq_maxSquareArea`, and `maximalSquareAreaAlg_eq_stdDPMaxArea`.

3. **Time Complexity, Space Complexity, and Query Lower Bound (`Papers.arxiv_2503_18974.Complexity`)**:
   - Deterministic step-counted oracle algorithm `Papers.arxiv_2503_18974.Matrix.freqSquareAlg` matching `maximalSquareAreaAlg` (`run_freqSquareAlg`) with exact query count $m \cdot n$ (`queries_freqSquareAlg`).
   - Time Complexity (Sec. 3.4 of `v4`; Theorem 3 of `v1`): explicit step bounds `Papers.arxiv_2503_18974.Matrix.freqSquareAlg_hasStepBound` ($8mn + m + n + 4$ for all $m, n$, and $17mn$ for $m, n \ge 1$) and asymptotic $O(mn)$ bound `freqSquareAlg_time_isBigO`.
   - Space Complexity (Sec. 3.4 of `v4`; Theorem 4 of `v1`): register decomposition `Papers.arxiv_2503_18974.Matrix.freqSquareStateEquiv` ($n + 3$ words via `freqSquareWordCount`), cell-by-cell register value bounds (`runRowsPrefix_freq_le`, `runRowsPrefix_scalars_le`, `stepRowPrefix_scalars_le`), and $O(n)$ / $\Theta(n)$ word-count bounds (`space_wordCount_isBigO`, `space_wordCount_isTheta`).
   - Query Lower Bound & Asymptotic Optimality (Theorem 5 & Corollary 2 of `v1`): oracle indistinguishability `Papers.arxiv_2503_18974.QueryComplexity.OracleAlg.run_eq_of_eqOn_queriedSet`, adversarial $\Omega(mn)$ lower bounds for both `OracleAlg` and `DTree` (`lower_bound_queries_of_correct_area`, `lower_bound_worstCaseSteps_of_correct_area`, `lower_bound_worstCaseSteps_isOmega`, `lower_bound_dtree_cost_of_correct_area`), exact worst-case query optimality `freqSquareAlg_query_optimal`, and tight $\Theta(mn)$ step optimality `freqSquareAlg_time_isTheta`.

4. **Three-Dimensional Extension, Figure 1 Trace, and Edge Cases (`Papers.arxiv_2503_18974.ThreeDimAndExamples`, `v1`-only extensions)**:
   - Section 6.2 (`v1`): depth-continuous frequency matrix `Papers.arxiv_2503_18974.Matrix.depthFreqAt` (`depthFreqPrefix`, Definition 1 / Eq. (2)), geometric cube detection criterion `hasNatSubsquareAtLeast_depthFreqAt_iff` and `prop_geometric_structure_detection` (Proposition 1), 2D thresholded dimensional reduction `dimensional_reduction_iff` and `dimensional_reduction_freqSquareAlg_iff` (Remark 1), and explicit $3 \times 3 \times 3$ validation (`exampleFreqMatrix`, `exampleCubeTensor`, `exampleCubeTensor_has_cube_2x2x2`, Example 1 / Eqs. (3)–(4)).
   - Figure 1 (`v1`, $5 \times 5$ trace): row-by-row trace `fig1Matrix_row0_trace`, `fig1Matrix_row1_trace`, `fig1Matrix_row2_trace`, and final $3 \times 3$ / area $9$ verification `fig1Matrix_final`.
   - Table II edge cases (`v1`): verified empty, all-zeros, all-ones, single-row, and single-column behavior and DP agreement (`edgeCase_empty`, `edgeCase_allZeros`, `edgeCase_allOnes`, `edgeCase_singleRow`, `edgeCase_singleCol`).

## Paper-to-Lean Correspondence

| Paper Item | Source Version | Lean Declaration (`Papers.arxiv_2503_18974.*`) |
|:--- |:--- |:--- |
| Standard DP recurrence (`dp_lin_1arr` / `dp_quad`) | `v4` Sec. 1–2 (`v1` Sec. 2.1, Eq. (1)) | `Matrix.stdDP`, `Matrix.stdDP_succ_succ_of_true`, `Matrix.stdDPMaxArea_eq_maxSquareArea` |
| Algorithm 1 | `v4` Sec. 3.1–3.2 (`v1` listing / algorithm) | `Matrix.FreqSquareState`, `Matrix.stepCell`, `Matrix.startRow`, `Matrix.stepRow`, `Matrix.runFreqSquare`, `Matrix.maximalSquareAreaAlg` |
| Outer loop invariant | `v4` Sec. 3.3 (`v1` Thm. 1) | `Matrix.outer_loop_invariant`, `Matrix.outer_loop_invariant_at_row` |
| Inner loop invariant | `v4` Sec. 3.3 (`v1` Thm. 2) | `Matrix.inner_loop_invariant`, `Matrix.stepCell_trigger_confirms_rect`, `Matrix.stepCell_trigger_confirms_square` |
| Single-pass correctness | `v4` Sec. 3.3 (`v1` Cor. 1) | `Matrix.le_runRowsPrefix_foundMaxWidth_iff`, `Matrix.maximalSquareSideAlg_eq_maxSquareSide`, `Matrix.maximalSquareAreaAlg_eq_maxSquareArea` |
| Time complexity ($O(mn)$) | `v4` Sec. 3.4 (`v1` Thm. 3) | `Matrix.freqSquareAlg_hasStepBound`, `Matrix.worstCaseSteps_freqSquareAlg_le`, `Matrix.freqSquareAlg_time_isBigO` |
| Space complexity ($O(n)$) | `v4` Sec. 3.4 (`v1` Thm. 4) | `Matrix.freqSquareWordCount`, `Matrix.freqSquareStateEquiv`, `Matrix.runRowsPrefix_freq_le`, `Matrix.stepRowPrefix_scalars_le`, `Matrix.space_wordCount_isBigO`, `Matrix.space_wordCount_isTheta` |
| Computational lower bound ($\Omega(mn)$) | `v1` Sec. 4.2 (Thm. 5) | `Matrix.queriedSet_allZero_eq_univ_of_correct_area`, `Matrix.lower_bound_worstCaseSteps_of_correct_area`, `Matrix.lower_bound_worstCaseSteps_isOmega`, `Matrix.lower_bound_dtree_cost_of_correct_area` |
| Asymptotic optimality ($\Theta(mn)$) | `v1` Sec. 4.2 (Cor. 2) | `Matrix.worstCaseQueries_freqSquareAlg`, `Matrix.freqSquareAlg_query_optimal`, `Matrix.freqSquareAlg_time_isTheta` |
| Empirical wall-clock & perf-counter benchmarks | `v4` Sec. 4–5 | Outside formalization scope |
| Table II edge cases | `v1` Sec. 5.2 | `Matrix.edgeCase_empty`, `Matrix.edgeCase_allZeros`, `Matrix.edgeCase_allOnes`, `Matrix.edgeCase_singleRow`, `Matrix.edgeCase_singleCol` |
| Figure 1 ($5 \times 5$ trace) | `v1` Sec. 3.1, 5.2 | `Matrix.fig1Matrix`, `Matrix.fig1Matrix_row0_trace`, `Matrix.fig1Matrix_row1_trace`, `Matrix.fig1Matrix_row2_trace`, `Matrix.fig1Matrix_final` |
| Definition 1 (Depth-Continuous Frequency, Eq. (2)) | `v1` Sec. 6.2 | `Matrix.depthFreqPrefix`, `Matrix.depthFreqAt`, `Matrix.depthFreqAt_zero`, `Matrix.depthFreqAt_succ`, `Matrix.le_depthFreqAt_iff` |
| Proposition 1 (Geometric Structure Detection) | `v1` Sec. 6.2 | `Matrix.hasNatSubsquareAtLeast_depthFreqAt_iff`, `Matrix.prop_geometric_structure_detection`, `Matrix.hasCubeOfOnes_iff_exists_depthFreqAt` |
| Remark 1 (Dimensional Reduction) | `v1` Sec. 6.2 | `Matrix.thresholdSlice`, `Matrix.dimensional_reduction_endingAt_iff`, `Matrix.dimensional_reduction_iff`, `Matrix.dimensional_reduction_freqSquareAlg_iff` |
| Example 1 ($3 \times 3 \times 3$ validation, Eqs. (3)–(4)) | `v1` Sec. 6.2 | `Matrix.exampleFreqMatrix`, `Matrix.exampleCubeTensor`, `Matrix.depthFreqAt_exampleCubeTensor`, `Matrix.exampleCubeTensor_has_cube_2x2x2` |
