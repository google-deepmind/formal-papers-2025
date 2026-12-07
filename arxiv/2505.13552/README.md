# Wave Sort (W-Sort): A Novel In-Place Algorithm with Dynamic Pivoting for Consistent Performance and Logarithmic Stack Depth

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jia Xu Wei, *Wave Sort (W-Sort): A Novel In-Place Algorithm with Dynamic Pivoting for Consistent Performance and Logarithmic Stack Depth* (`arXiv:2505.13552v3`).

All definitions and theorems live in `namespace Papers.arxiv_2505_13552` and are proved with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Wave Sort (W-Sort): A Novel In-Place Algorithm with Dynamic Pivoting for Consistent Performance and Logarithmic Stack Depth*
- **Author(s)**: Jia Xu Wei
- **Copyright**: Copyright © 2025 Jia Xu Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.13552 (`arXiv:2505.13552v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all algorithms, combinatorial analyses, exact operation counts, and asymptotic bounds presented in `main.tex` of `arXiv:2505.13552v3`:

1. **Core Basic Wave Sort (Section 1, Listings 1–7, Appendix A):**
   - Two-pointer Hoare-style `partition` (Listing 3) with exact `r - l` comparison count (`partition_comparisons`) and full permutation/ordering specification (`partition_spec`).
   - In-place circular-shift `blockSwap` (`blockSwapSr`, `blockSwapSl`, Listings 4–6) verified via `Nat.gcd` cycle decomposition (`blockSwap_permRange`, `blockSwap_spec`, `blockSwap_get`) with exact move bounds (`blockSwap_moves_le`, `blockSwap_moves_sl`, `blockSwap_moves_sr`).
   - Recursive `downwave` and `upwave` (`waveSort`, Listings 1, 2, 7; Appendix A), complete functional correctness under any decidable total transitive relation (`waveSort_perm`, `waveSort_sorted`, `waveSort_correct`), and exact equivalence of Listing 2 with the Appendix A expansion loop (`upwaveListing2_equiv`).
   - Query-complexity bridge to `Cslib.Algorithms.Lean.Query` (`waveSortQuery`, `waveSortQuery_isSort`, `waveSortQuery_lowerBound`, `waveSortQuery_upperBound`), instantiating `Cslib.Query.IsSort.lowerBound_infinite` and `Cslib.Query.UpperBound`.
2. **Median-Pivot Probability Analysis (Section 2, Equations 1–2):**
   - Closed-form hypergeometric pivot-rank distributions for odd (`oddMedianProb`, Eq. 1) and even (`evenMedianProb`, Eq. 2) sorted-subset sizes, Vandermonde normalization (`sum_oddMedianProb_eq_one`, `sum_evenMedianProb_eq_one`), exact agreement with uniform random permutations (`perm_orderStat_prob`, `perm_odd_median_prob`, `perm_even_median_prob`), and strict superiority of the balanced-split probability over uniform random pivot selection `1 / n` (`oddMedianProb_mid_gt_inv`, `evenMedianProb_mid_gt_inv`).
3. **Worst-Case Complexity, Exact Closed Forms & Counterexamples (Sections 2–3, Tables 1 & 3):**
   - Universal worst-case upper bounds for Basic Wave Sort on arbitrary inputs and comparators: `O(n (log₂ n)²)` comparisons (`waveSort_comparisons_le`, `waveSort_comparisons_isBigO`, `waveSortQuery_upperBound`) and `O((log₂ n)²)` recursion stack depth (`waveSort_maxDownwaveDepth_le`, `waveSort_maxDepth_le`, `waveSort_maxDepth_isBigO`).
   - Exact closed-form analysis on weakly sorted arrays of length `n = 2^k` (`k ≥ 2`): exact `2^(k - 2) * (k^2 - k + 2) = (n / 4) * ((log₂ n)² - log₂ (n / 4))` comparisons, `0` swaps, `0` block swaps, `maxDownwaveDepth = 1 + k(k - 1)/2`, and `maxDepth = 2 + k(k + 1)/2` (`waveSort_sorted_pow2_exact`, `waveSort_sorted_pow2_real_formula`, `table3_exact_values`), plus the algebraic summation identities matching Table 1 (`sum_best_case_exact`, `table1_Cb_exact_values`).
   - Constructive witnesses clarifying two imprecise claims in the preprint (see `## Formalization Notes` below): `sorted_not_worst_case_4`, `stack_depth_exceeds_paper_bound_7`, and `stack_depth_not_logarithmic`.
4. **Trade-off and Adaptive Wave Sort Variants (Sections 4–5, Listings 8–9, Table 5, Appendices B–C):**
   - Auxiliary routines `shiftInsert`, binary insertion sort `insertSortBinary` (Listing 8, Appendices B–C), linear insertion sort `insertSortLinear` (Listing 9), `reverseRange`, and monotone suffix detector `preSorted`.
   - Unified `variantWaveSort` instantiating Trade-off Wave Sort (`tradeOffWaveSort`, Appendix B), Adaptive Wave Sort (`adaptiveWaveSort`, Appendix C), and Adaptive-Linear Wave Sort (`adaptiveLinearWaveSort`, Listing 9), with full functional correctness (`tradeOffWaveSort_correct`, `adaptiveWaveSort_correct`, `adaptiveLinearWaveSort_correct`) and exact `n - 1` linear best-case comparison counts on monotone inputs (`adaptiveWaveSort_strictMono_exact`, `adaptiveWaveSort_antitone_exact`, `adaptiveLinearWaveSort_strictMono_exact`, `table5_adaptive_presorted_values`).

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (`Cslib.FreeM`), `Cslib.Algorithms.Lean.Query.Defs` (`Cslib.Query.QueryAlg`, `Cslib.Query.countQueries`, `Cslib.Query.ComparisonOracle`), and `Cslib.Algorithms.Lean.Query.Bounds` (`Cslib.Query.IsSort`, `Cslib.Query.IsSort.lowerBound_infinite`, `Cslib.Query.UpperBound`).
- **`Mathlib`**: `List.Perm`, `List.Pairwise`, `Equiv.Perm`, `Finset`, `Nat.choose`, `Nat.gcd`, `Nat.log`, `Nat.clog`, `Real.logb`, and `Asymptotics.IsBigO`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2505_13552` | Public umbrella re-exporting all 9 submodules. |
| `Papers.arxiv_2505_13552.Defs` | `WaveStats`, `StrictLtOf`, slice predicates (`EqOutside`, `PermRange`, `SortedRange`, `AllRelLeft`, `AllRelRight`, `RangeRelRange`), `perm_of_bijection`, `core_predicates_nonvacuity`. |
| `Papers.arxiv_2505_13552.Partition` | `partition` (Listing 3), `partition_comparisons`, `partition_spec`, and `Cslib.Query` bridge `partitionQ`. |
| `Papers.arxiv_2505_13552.BlockSwap` | `blockSwapSr`, `blockSwapSl`, `blockSwap` (Listings 4–6), `Nat.gcd` cycle-decomposition proofs, `blockSwap_spec`, `blockSwap_get`, and move counts. |
| `Papers.arxiv_2505_13552.BasicWaveSort` | `downwave`, `upwaveLoop`, `upwave`, `waveSort` (Listings 1–2, 7; Appendix A), `upwaveListing2_equiv`, `waveSort_correct`, and `Cslib.Query` theorems (`waveSortQuery_isSort`, `waveSortQuery_lowerBound`). |
| `Papers.arxiv_2505_13552.PivotAnalysis` | Equations 1–2 (`oddMedianProb`, `evenMedianProb`), Vandermonde sums, uniform permutation order statistics (`perm_odd_median_prob`, `perm_even_median_prob`), and `> 1 / n` bounds. |
| `Papers.arxiv_2505_13552.Complexity` | Universal worst-case upper bounds: `waveSort_comparisons_le`, `waveSort_comparisons_isBigO`, `waveSortQuery_upperBound`, `waveSort_maxDownwaveDepth_le`, `waveSort_maxDepth_le`, `waveSort_maxDepth_isBigO`. |
| `Papers.arxiv_2505_13552.ExactAnalysis` | Exact sorted `2^k` analysis (`waveSort_sorted_pow2_exact`, `waveSort_sorted_pow2_real_formula`, `table3_exact_values`), Table 1 sums (`sum_best_case_exact`, `table1_Cb_exact_values`), and counterexamples (`sorted_not_worst_case_4`, `stack_depth_exceeds_paper_bound_7`, `stack_depth_not_logarithmic`). |
| `Papers.arxiv_2505_13552.Helpers` | `shiftInsert`, `insertSortBinary`, `insertSortLinear`, `reverseRange`, `preSorted`, `VariantConfig`, `runInsertSort`. |
| `Papers.arxiv_2505_13552.Variants` | `tradeOffWaveSort`, `adaptiveWaveSort`, `adaptiveLinearWaveSort`, correctness (`*_correct`), and exact `n - 1` best-case theorems (`adaptiveWaveSort_strictMono_exact`, `adaptiveWaveSort_antitone_exact`, `adaptiveLinearWaveSort_strictMono_exact`, `table5_adaptive_presorted_values`). |

## Mapping from Source Paper to Lean

| Source item (`main.tex`, `arXiv:2505.13552v3`) | Lean declaration(s) (`Papers.arxiv_2505_13552.*`) |
| :--- | :--- |
| §1.1 Driver function (Listing 1, `main.tex:83-92`) | `waveSort`, `waveSort_correct` |
| §1.2 Up-wave (Listing 2, `main.tex:102-123`; Appendix A, `main.tex:783-801`) | `upwave`, `upwaveLoop`, `upwaveListing2`, `upwaveListing2_equiv` |
| §1.3 Partitioning (Listing 3, `main.tex:143-167`) | `partition`, `partition_comparisons`, `partition_spec`, `partitionQ` |
| §1.3 Block swapping (Listings 4–6, `main.tex:182-246`) | `blockSwapSl`, `blockSwapSr`, `blockSwap`, `blockSwap_spec`, `blockSwap_moves_le` |
| §1.3 Down-wave (Listing 7, `main.tex:264-296`; Appendix A, `main.tex:750-781`) | `downwave`, `downwave_permRange`, `waveSort_sorted`, `waveSortQuery_isSort`, `waveSortQuery_lowerBound` |
| §2 Equation (1) (`main.tex:309-311`) | `oddMedianProb`, `sum_oddMedianProb_eq_one`, `perm_odd_median_prob`, `oddMedianProb_mid_gt_inv` |
| §2 Equation (2) (`main.tex:313-315`) | `evenMedianProb`, `sum_evenMedianProb_eq_one`, `perm_even_median_prob`, `evenMedianProb_mid_gt_inv` |
| §2–3 Best-case sum `C_b` & Table 1 (`main.tex:317-332, 348-359`) | `sum_best_case_exact`, `sum_best_case_literal`, `table1_Cb_exact_values` |
| §2–3 Sorted `2^k` formula `C_w` & Table 3 (`main.tex:333-338, 376-389`) | `sortedWaveComp`, `waveSort_sorted_pow2_exact`, `waveSort_sorted_pow2_real_formula`, `table3_exact_values`, `sum_worst_case_intermediate` |
| §2 Worst-case comparison & stack bounds (`main.tex:41, 333-342, 616-622`) | `waveSort_comparisons_le`, `waveSort_comparisons_isBigO`, `waveSortQuery_upperBound`, `waveSort_maxDownwaveDepth_le`, `waveSort_maxDepth_le`, `waveSort_maxDepth_isBigO`; counterexamples `sorted_not_worst_case_4`, `stack_depth_exceeds_paper_bound_7`, `stack_depth_not_logarithmic` |
| §4 & Appendix B Trade-off Wave Sort (Listing 8, `main.tex:397-465, 812-1025`) | `insertSortBinary`, `tradeOffWaveSort`, `tradeOffWaveSort_correct` |
| §5 & Appendix C Adaptive Wave Sort (Listing 9, `main.tex:486-572, 1029-1285`; Table 5, `main.tex:575-586`) | `insertSortLinear`, `reverseRange`, `preSorted`, `adaptiveWaveSort`, `adaptiveLinearWaveSort`, `adaptiveWaveSort_correct`, `adaptiveLinearWaveSort_correct`, `adaptiveWaveSort_strictMono_exact`, `adaptiveWaveSort_antitone_exact`, `adaptiveLinearWaveSort_strictMono_exact`, `table5_adaptive_presorted_values` |

## Formalization Notes

The following mathematical clarifications and refinements were established during formalization of `arXiv:2505.13552v3` (`main.tex`), each backed by a compiling standard-Lean-axioms witness theorem:

1. **Sorted inputs are not the worst case for Basic Wave Sort comparisons (`main.tex:333, 376`).**
   Section 2 (`main.tex:333`) and Section 3 (`main.tex:376`) state that a sorted sequence achieves Basic Wave Sort's worst-case comparison count `C_w(n) = (n / 4) (log₂² n - log₂ (n / 4))`. On weakly sorted arrays of size `n = 2^k` (`k ≥ 2`), `Papers.arxiv_2505_13552.waveSort_sorted_pow2_exact` and `Papers.arxiv_2505_13552.waveSort_sorted_pow2_real_formula` confirm this exact closed form (`2^(k - 2) * (k^2 - k + 2)`, reproducing every entry of Table 3 in `Papers.arxiv_2505_13552.table3_exact_values`). However, `Papers.arxiv_2505_13552.sorted_not_worst_case_4` shows that on `n = 4` the reversed array `#[3, 2, 1, 0]` performs `6` comparisons whereas `C_w(4) = 4`, and `Papers.arxiv_2505_13552.stack_depth_exceeds_paper_bound_7` shows that on `n = 7` the array `#[1, 2, 3, 4, 5, 0, 6]` performs `21` comparisons (exceeding `C_w(7)`). The rigorous universal worst-case bound `O(n (log₂ n)²)` holding for all inputs and all comparators is proved in `Papers.arxiv_2505_13552.waveSort_comparisons_le`, `Papers.arxiv_2505_13552.waveSort_comparisons_isBigO`, and `Papers.arxiv_2505_13552.waveSortQuery_upperBound`.

2. **Worst-case stack depth of Basic Wave Sort is `Θ((log n)²)`, not `O(log n)`, and can exceed `(log₂² n + log₂ n) / 2` (`main.tex:41, 339-342, 616, 622`).**
   The abstract (`main.tex:41`) and conclusion (`main.tex:616, 622`) describe Wave Sort's space complexity as `O(log n)`, while Section 2 (`main.tex:339-342`) states that worst-case stack depth is strictly less than `(log₂² n + log₂ n) / 2`. `Papers.arxiv_2505_13552.waveSort_sorted_pow2_exact` proves that on sorted arrays of size `2^k` (`k ≥ 2`), Basic Wave Sort reaches exact `downwave` recursion depth `1 + k(k - 1) / 2` and total call-stack depth `2 + k(k + 1) / 2`; `Papers.arxiv_2505_13552.stack_depth_not_logarithmic` deduces that no linear function `C * k + D` bounds either recursion depth across `n = 2^k`. Moreover, `Papers.arxiv_2505_13552.stack_depth_exceeds_paper_bound_7` proves that on `#[1, 2, 3, 4, 5, 0, 6]` (`n = 7`), `maxDownwaveDepth = 6 > (log₂² 7 + log₂ 7) / 2` and `maxDepth = 13`. Universal `O((log₂ n)²)` upper bounds valid for all inputs are proved in `Papers.arxiv_2505_13552.waveSort_maxDownwaveDepth_le`, `Papers.arxiv_2505_13552.waveSort_maxDepth_le`, and `Papers.arxiv_2505_13552.waveSort_maxDepth_isBigO`.

3. **Intermediate summation expressions for `C_b` and `C_w` (`main.tex:319, 328, 336-337`).**
   The final closed forms for `C_b` (`main.tex:328`, Table 1) and `C_w` (`main.tex:337`, Table 3) are exact and verified in `Papers.arxiv_2505_13552.table1_Cb_exact_values` and `Papers.arxiv_2505_13552.table3_exact_values`. For the intermediate expanded sums: `Papers.arxiv_2505_13552.sum_best_case_exact` verifies `∑_{r=1}^k r * 2^(r - 1) = (k - 1) * 2^k + 1` (matching `main.tex:328`), whereas the literal sum `∑_{r=1}^{k-1} r * 2^r` equals `(k - 2) * 2^k + 2` (`Papers.arxiv_2505_13552.sum_best_case_literal`); similarly, `Papers.arxiv_2505_13552.sum_worst_case_intermediate` shows that the displayed sum on `main.tex:336` evaluates to `2^(k - 2) * (k^2 - k)`, omitting the `2^(k - 1) = n / 2` base-case comparisons on size-2 blocks that appear in the exact closed form `2^(k - 2) * (k^2 - k + 2)` on `main.tex:337`.

4. **Monotone suffix detection (`preSorted`) on equal trailing elements (`main.tex:484, 519-543`).**
   In `preSorted` (`main.tex:519-543`), the direction flag starts in descending mode (`du = false`) and switches to ascending mode only when `s[end - 1] < s[end]`. Consequently, Adaptive Wave Sort attains exact `n - 1` comparisons and `0` swaps on ascending arrays of length `n ≥ 13` satisfying `lt s[n - 2] s[n - 1] = true` (in particular all strictly ascending arrays; `Papers.arxiv_2505_13552.adaptiveWaveSort_strictMono_exact`, and all `n ≥ 1` for Listing 9 in `Papers.arxiv_2505_13552.adaptiveLinearWaveSort_strictMono_exact`), and exact `n - 1` comparisons with `n / 2` swaps on all non-increasing (antitone) arrays of length `n ≥ 13` (`Papers.arxiv_2505_13552.adaptiveWaveSort_antitone_exact`). On weakly ascending arrays with equal trailing elements, `preSorted` still returns a valid sorted suffix and `adaptiveWaveSort` / `adaptiveLinearWaveSort` remain unconditionally correct (`adaptiveWaveSort_correct`, `adaptiveLinearWaveSort_correct`).
