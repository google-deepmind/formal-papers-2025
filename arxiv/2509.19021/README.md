# Optimization of Base-$n$ Radix Sort for Skewed Datasets (`arXiv:2509.19021v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the algorithms, correctness and stability theorems,
complexity crossover analysis, break-even cost model, worked traces, and theoretical performance
predictions from Atharv Pandey and Lakshmanan Kuppusamy, *Optimization of Base-$n$ Radix Sort for
Skewed Datasets* (`arXiv:2509.19021v1`). All theorems are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Optimization of Base-$n$ Radix Sort for Skewed Datasets*
- **Author(s)**: Atharv Pandey, Lakshmanan Kuppusamy
- **Copyright**: Copyright © 2025 Atharv Pandey, Lakshmanan Kuppusamy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19021v1 (`arXiv:2509.19021v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2509_19021` across the four modules in
`Papers/arxiv_2509_19021/`:

| Module | Source sections (`main.tex`) | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2509_19021/Defs.lean` | Sections 2, 4 (`L126–128, L267–334`) | `digitOf`, `listMax`, `numRounds`, Algorithm 2 (`countingSortByDigit`), BNRS (`bnrsTimeM`, `bnrs`, `bnrsNat`), Algorithm 1 (`slprLoop`, `slprSortTimeM`, `slprSort`, `slprSortNat`), and `activeCount` / `smallCount` |
| `Papers/arxiv_2509_19021/Correctness.lean` | Sections 2, 4, Appendix (`L130–204, L267–563, L961–964`) | Permutation, sortedness, key-stability, scatter-index equivalence (`Cslib.Algorithms.CountingSort.position`), extensional equivalence `slprSort_eq_bnrs`, stability witness, and round-by-round worked demonstrations |
| `Papers/arxiv_2509_19021/Complexity.lean` | Sections 1, 3 (`L98, L215–264`) | Comparison-sorting decision-tree lower bound (`Cslib.DecisionTree`), merge-sort upper bound (`Cslib.Algorithms.Lean.TimeM.mergeSort`), BNRS complexity bound, crossover `k < n ^ (log₂ n)`, and 64-bit thresholds (`n > 245`, `n ≥ 256`) |
| `Papers/arxiv_2509_19021/CostAnalysis.lean` | Sections 5, 6.1 (`L564–627, L824–850`) | Three-stage SLPR cost model, break-even theorem `p > 1/2` (`R > 2`), exact algorithmic pass count `2n + 2 ∑_{j=1}^{R-2} a_j`, conservative upper-bound and cascading-shrinkage theorems, and Section 6.1 predictions (`n = 10^6`, `R = 4`, `p = 0.99`) |

## Main Results

- **Algorithm 2 (`Counting-Sort-by-Digit`, `main.tex:306–334`):**
  - `Papers.arxiv_2509_19021.countingSortByDigit_perm`, `countingSortByDigit_stable_key`,
    `countingSortByDigit_pairwise_mod`: stable digit-wise permutation extending sortedness modulo
    `div` to sortedness modulo `div * base`.
  - `Papers.arxiv_2509_19021.countingSortByDigit_getElem_position`: proves every input element
    `xs[i]` lands at exact output index `Cslib.Algorithms.CountingSort.position dkey xs.length i`,
    connecting the bucket definition directly to Algorithm 2's prefix-sum scatter.
- **Base-$n$ Radix Sort (BNRS, `main.tex:126–128`):**
  - `Papers.arxiv_2509_19021.bnrs_correct`, `bnrsNat_correct`: permutation, sortedness, and
    key-stability on arbitrary keyed lists.
  - `Papers.arxiv_2509_19021.bnrsTimeM_time_eq`, `bnrsTimeM_time_le_real`: exact pass count
    `R · n` and real complexity bound `n (log_n k + 1)`.
- **Algorithm 1 (`SLPR-Sort`, `main.tex:270–304`):**
  - `Papers.arxiv_2509_19021.slprSort_correct`, `slprSortNat_correct`, `slprSort_eq_bnrs`:
    full permutation, sortedness, key-stability, and exact extensional equality with BNRS on every
    keyed input list (witnessed on colliding keys by `slprSort_stability_witness`).
  - `Papers.arxiv_2509_19021.demonstration_slpr_section4`, `demonstration_bnrs_appendix`,
    `demonstration_slpr_appendix`: exact verification of the Section 4.1 (`[4, 1, 620, 124, 3]`)
    and Appendix (`[24, 125, 620, 124, 5]`) worked traces.
- **Comparison vs. BNRS Crossover (`main.tex:98, 215–264`):**
  - `Papers.arxiv_2509_19021.comparisonSort_factorial_le_two_pow_depth`,
    `comparisonSort_clog_le_depth`, `comparisonSort_real_lower_bound`: `Ω(n log₂ n)` decision-tree
    lower bound, inhabited by the depth-3 optimal witness `exists_sortsAllPerms_three`, alongside
    `mergeSort_time_le_two_mul_logb`.
  - `Papers.arxiv_2509_19021.bnrs_faster_than_comparison_iff` and `bnrs_le_comparison_iff`:
    `n log_n k < n log₂ n ↔ k < n ^ (log₂ n)` for real `n > 1`, `k > 0`.
  - `Papers.arxiv_2509_19021.int64_max_crossover_le_iff` and `int64_max_crossover_lt_iff`:
    exact integer threshold `2^63 - 1 ≤ n ^ (log₂ n) ↔ 245 < n` (and strict `<`), plus companion
    `uint64_max_crossover_le_iff` (`2^64 - 1 ≤ n ^ (log₂ n) ↔ 256 ≤ n`).
- **SLPR Cost Model, Break-Even Condition, and Performance Prediction (`main.tex:564–627, 824–850`):**
  - `Papers.arxiv_2509_19021.slprModelCost_eq`: `T_SLPR = 2n + 2(R - 2)(1 - p)n`.
  - `Papers.arxiv_2509_19021.slprModelCost_lt_bnrsModelCost_iff`: for `n > 0` and `R > 2`,
    `T_SLPR < T_BNRS ↔ p > 1 / 2` (with `≤`, `=`, and `R = 2` companions).
  - `Papers.arxiv_2509_19021.slprSortTimeM_time_eq`, `slprSortTimeM_time_le_model`,
    `slprSortTimeM_time_lt_bnrsTimeM_of_skew`, `slprSortTimeM_time_lt_model_of_cascade`: exact
    closed-form pass count `2n + 2 ∑_{j=1}^{R-2} a_j` of `slprSortTimeM`, proving Section 5's
    conservative model is a sound upper bound, `p > 1/2` guarantees strictly fewer passes than
    BNRS, and additional later-round partitioning strictly improves on the conservative model
    (witnessed by `skewed_and_nonskewed_cost_witnesses`).
  - `Papers.arxiv_2509_19021.prediction_numRounds_eq_four`, `prediction_bnrs_and_slpr_costs`,
    `prediction_comparison_cost_bounds`, `prediction_speedup_ratios`: exact verification of the
    Section 6.1 model (`n = 10^6`, `R = 4`, `p = 0.99`, `T_BNRS = 4,000,000`,
    `T_SLPR = 2,040,000`, `19,930,000 < 10^6 log₂(10^6) < 19,933,000`).

## Upstream Library Reuse

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `⟪·⟫`, `tick`) for time-monad instrumentation.
- `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`mergeSort`, `mergeSort_time`) for the
  `O(n ⌈log₂ n⌉)` comparison-sorting upper bound.
- `Cslib.Foundations.Data.Nat.Factorial` (`Nat.mul_log_sub_le_log_factorial`) for the real
  `Ω(n log₂ n)` decision-tree lower bound.
- `CslibFrontier.Algorithms.Sorting.Counting` (`Cslib.Algorithms.CountingSort.position`,
  `position_lt`, `sum_count_eq_count_lt`) for canonical stable counting-sort scatter indices.
- `CslibFrontier.Foundations.Data.Nat.Radix` (`Cslib.Radix.digit`, `digit_eq_div_pow_mod`) for
  base-`b` digit extraction.
- `CslibFrontier.Computability.DecisionTree.Basic` (`Cslib.DecisionTree`) for comparison-sorting
  decision trees.
- `CslibFrontier.Foundations.Data.Nat.LogTwoRpow` (`Nat.clog_le_two_mul_logb`) for converting
  ceiling binary logs to real logarithms.

## Formalization Notes

- **Pinned manuscript revision (`arXiv:2509.19021v1`, `main.tex`):** This formalization targets
  the `arXiv:2509.19021v1` manuscript (*Optimization of Base-$n$ Radix Sort for Skewed Datasets*,
  staged as `main.tex`), rather than the subsequent arXiv revision retitled *A Predictive
  Framework for Base-n Radix Sort Optimization*.
- **Compiled TeX scope (`\LV{...}` macro and empirical benchmarks):** The source `main.tex` sets
  `\newcommand{\LV}[1]{}` (`main.tex:17`), so the long-version sections wrapped in `\LV{...}`
  ("Sentinel-Based Approach" at `main.tex:205–211` and "Optimization Model 2: Sentinel-Based Radix
  Sort" at `main.tex:629–817`) are excluded from compilation and accordingly not formalized. The
  hardware/Google Benchmark measurements in Sections 6.2–6.4 (`main.tex:852–928`, Tables 2–3,
  Figures 1–2) are empirical runtime benchmarks rather than mathematical statements.
- **Keyed records and nonnegative integer domain:** Algorithms 1 and 2 are formalized over a
  universe-polymorphic record type `α : Type*` with natural-number key `key : α → ℕ` (specializing
  to `List ℕ` at `key = id`), making stability (`slprSort_stable`, `bnrs_stable`) a genuine
  order-preservation property on distinct records with equal keys. Over `ℕ`, all inputs are
  nonnegative (so Algorithm 1's `max_val < 0` check at `main.tex:279` is automatically satisfied),
  and an all-zero input gives `numRounds n 0 = Nat.log n 0 + 1 = 1`, handled by the `R ≤ 1` branch
  (`main.tex:283–286`).
- **64-bit signed vs. unsigned integer crossover (`main.tex:239–262`):** The prose at `main.tex:242`
  refers to a "64-bit unsigned integer", whereas the displayed inequality at `main.tex:245` uses
  `2^63 - 1` (the signed 64-bit maximum listed at `main.tex:239`). Despite minor intermediate
  decimal rounding in `main.tex:254–258`, the exact integer crossover for `k = 2^63 - 1` is indeed
  `n > 245` (`n ≥ 246`), proved in `int64_max_crossover_le_iff` and `int64_max_crossover_lt_iff`.
  For the unsigned 64-bit maximum `2^64 - 1`, `uint64_max_crossover_le_iff` establishes the
  exact threshold `n ≥ 256`.
- **Stage 3 final round vs. narrative worked traces (`main.tex:301–302, 420–435, 524–541`):**
  Algorithm 1 (`main.tex:291–302`) and Section 5 Stage 3 (`main.tex:569, 595–599`) omit
  `Stable-Partition` during Round `R` and run `Counting-Sort-by-Digit` directly on the remaining
  active suffix, whereas the narrative traces in Section 4.1 (`main.tex:420–435`) and the Appendix
  (`main.tex:524–541`) show an additional partition step in Round 4. Both produce the identical
  sorted output (`demonstration_slpr_section4`, `demonstration_slpr_appendix`, `slprSort_eq_bnrs`).
- **Element-pass cost model (`main.tex:574–622`):** Following Section 5, `TimeM` counts
  element-level pass operations (`xs.length` per `Counting-Sort-by-Digit` or `Stable-Partition`
  call, matching `T_BNRS = R · n` and the three-stage `T_SLPR` formula, omitting Algorithm 2's
  `O(n)` bucket-count initialization/prefix-sum loop at `main.tex:314, 320–322` and its `n ≤ 1`
  constant-time early return at `main.tex:311`). Under this element-pass model, the Section 5
  formula is proved to be an exact upper bound on `slprSortTimeM` (`slprSortTimeM_time_le_model`).
