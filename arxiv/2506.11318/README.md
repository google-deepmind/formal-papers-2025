# String Matching with a Dynamic Pattern (`arXiv:2506.11318`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *String Matching with a Dynamic Pattern*
- **Author(s)**: Bruno Monteiro, Vinicius dos Santos
- **Copyright**: Copyright © 2025 Bruno Monteiro, Vinicius dos Santos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11318 (`arXiv:2506.11318v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes Bruno Monteiro and Vinicius dos Santos, *"String Matching with a Dynamic Pattern"* (`arXiv:2506.11318v1`), in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2506_11318`.

Every compiled definition, lemma, theorem, algorithm, problem specification, worked example, figure, and complexity table in `main.tex` is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Three genuine discrepancies in the compiled preprint — two small pseudocode typos in Algorithms 1 and 3, and an amortized-analysis gap in Theorem 4 when substring copying (`copySub`) is combined with lazy front-merging — along with an explicit non-emptiness guard in Lemma 7 and the oracle abstraction of dynamic suffix-array maintenance in Theorem 4, are documented in [Formalization Notes](#formalization-notes).

## Upstream Library Reuse

This formalization directly reuses canonical string, suffix-array, and query-complexity abstractions from `Cslib` and `CslibFrontier` (all re-exported transparently in `Defs.lean` or used directly in query-bound proofs):

- `CslibFrontier.Algorithms.Lean.SuffixArray.Basic`: `IsSuffixArray`, `suffixArray`, `rankArray`, `suffixArray_unique`, `isSuffixArray_sa`
- `CslibFrontier.Algorithms.Lean.SuffixArray.Kasai`: `lcpArray`
- `CslibFrontier.Algorithms.Lean.SuffixArray.Search`: `saSearch`, `saOccurrences`
- `CslibFrontier.Foundations.Data.List.CommonPrefix`: `List.lcpLen`
- `CslibFrontier.Foundations.Data.List.Lex`: lexicographic list-ordering lemmas
- `Cslib.Computability.FreeM` / `Cslib.Algorithms.Lean.BinarySearch`: `Cslib.FreeM`, `Cslib.Algorithms.Lean.lowerBound`, `Cslib.Query.lowerBoundBy`

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2506_11318/Defs.lean` | Suffix arrays, `isa`, `lcpAdj`, `suffixRange`, occurrence partitions, `minPartitionSize`, Problems 1 & 2 |
| `Papers/arxiv_2506_11318/SuffixRanges.lean` | Lemmas 1–6, Theorems 1–2, Algorithm 1 (`FreeM` query bounds + `eval` bridges + Figure 1 + literal typo witness) |
| `Papers/arxiv_2506_11318/FastRangeSearch.lean` | Algorithms 2–3, Lemma 10 (`O(ℓ + log |T|)` search + literal guard typo witness) |
| `Papers/arxiv_2506_11318/PatternSearch.lean` | Lemma 9, `O(|P| + |P|_T log |T|)` greedy search, `O(|T|)` distinct suffix ranges, `O(|P| log |Σ|)` child-table search & greedy partition |
| `Papers/arxiv_2506_11318/OccurrencePartition.lean` | Lemmas 7–8, maximal range-partition join/split/edit (`≤ 4` concats), worked Section 4 examples |
| `Papers/arxiv_2506_11318/PartitionTree.lean` | Persistent augmented AVL sequence tree (`height ≤ 2 log₂(n + 1) + 1`, `O(log |P|)` split/join, `ofEntries`) |
| `Papers/arxiv_2506_11318/StaticText.lean` | Theorem 3, Section 6 substring edits (`deleteSub`, `transposeSub`, persistent `copySub`), Problem 1 engine (`ofGreedySearch`, `ofChildTableSearch`) & Table 1 bounds |
| `Papers/arxiv_2506_11318/OnlineText.lean` | Weak partitions, lazy front-merging, exact Problem 2 correctness, sharp repaired Theorem 4 (`O(log |T|)` amortized for non-copy ops) |
| `Papers/arxiv_2506_11318/OnlineCounterexample.lean` | Compiling counterexamples refuting constant piece increase and `O(log |T|)` amortized bound under `copySub` |

## Source Coverage

Every declaration below lives in `namespace Papers.arxiv_2506_11318`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Problem 1 (`prob:dyn_pattern_static_text`, L211–224) | `PatternOp`, `PatternOp.Valid`, `applyPatternOp`, `PartTree.stepStatic`, `PartTree.stepStatic_spec` | `Defs.lean`, `StaticText.lean` |
| Definition 1 (`def:sa`, L235–238) | `IsSuffixArray`, `suffixArray`, `isa` (reusing `CslibFrontier`) | `Defs.lean` |
| Definition 2 (`def:lcp`, L242–245) | `lcpAdj`, `getElem_lcpAdj` (reusing `CslibFrontier`) | `Defs.lean` |
| Lemma 1 (`lem:lcprange`, L271–278) | `lcp_range_ge`, `lcp_range_ge_right` | `SuffixRanges.lean` |
| Lemma 2 (`lem:lcp_query`, L280–291) | `lcp_sorted_eq_rangeMin`, `lcp_suffix_eq_rangeMin_lcpAdj` | `SuffixRanges.lean` |
| Definition 3 (`def:suffixrange`, L299–302) | `suffixRange`, `suffixRange_spec`, `suffixRange_len_eq_occurrenceCount` | `Defs.lean` |
| Lemma 3 (`lem:suffixrange`, L304–311) | `suffixRange_is_convex`, `suffixRange_is_range` | `SuffixRanges.lean` |
| Lemma 4 (`lem:concat`, L320–326) | `suffixRange_append_subrange` | `SuffixRanges.lean` |
| Theorem 1 (`th:concat`, L328–335) | `concatRangeFull_eq_suffixRange`, `eval_concatRangeQ`, `concatRangeQ_queries_le` | `SuffixRanges.lean` |
| Figure 1 (`fig:concat_example`, L339–378) | `fig_concat_example` | `SuffixRanges.lean` |
| Lemma 5 (`lem:extend_sr`, L382–389) | `extendSuffixRange_eq_suffixRange`, `eval_extendSuffixRangeQ`, `extendSuffixRangeQ_queries_le` | `SuffixRanges.lean` |
| Algorithm 1 (`alg:concat`, L391–437) | `concatRange`, `concatRangeFull`, `concatRangeQ`, `concatRangeLiteral`, `alg_concat_literal_always_empty` | `SuffixRanges.lean` |
| Lemma 6 (`lem:remove_from_pattern`, L439–448) | `removeSuffixRange`, `removeSuffixRange_eq`, `removePrefixRange`, `removePrefixRange_eq` | `SuffixRanges.lean` |
| Theorem 2 (`th:edit`, L452–459) | `editOccurringInsert_eq`, `editOccurringDelete_eq`, `eval_editOccurringInsertQ`, `eval_editOccurringDeleteQ`, `editOccurringInsertQ_queries_le`, `editOccurringDeleteQ_queries_le` | `SuffixRanges.lean` |
| Definition 4 (`def:partition`, L468–478) | `IsWeakOccurrencePartition`, `IsOccurrencePartition`, `minPartitionSize` | `Defs.lean` |
| Worked non-minimal example (L480) | `non_minimal_partition_example` | `OccurrencePartition.lean` |
| Lemma 7 (`lem:partition_oc`, L482–489) | `occurs_iff_partition_length_eq_one`, `occurs_iff_minPartitionSize_eq_one`, `occurrenceCount_of_isOccurrencePartition`, `occurrenceCount_of_front_maximal` | `OccurrencePartition.lean` |
| Lemma 8 (`lem:fix_maximality`, L497–504) | `editPartitionInsert_spec`, `editPartitionDelete_spec`, `lemma8_fix_maximality` | `OccurrencePartition.lean` |
| Worked 4-concatenation example (L506) | `four_concatenations_tight_example` | `OccurrencePartition.lean` |
| Theorem 3 (`th:edit_full`, L508–515) | `PartTree.insertChar_spec`, `PartTree.deleteChar_spec`, `PartTree.th_edit_full` | `StaticText.lean` |
| Lemma 9 (`lem:greedy`, L522–529) | `greedyPartition`, `greedyPartition_isOccurrencePartition`, `greedyPartition_length_eq_minPartitionSize` | `PatternSearch.lean` |
| Lemma 10 (`lem:sr_faster`, L531–538) | `srFastFirst_spec`, `srFastFirst_cost_le`, `srFastRange_eq_suffixRange`, `srFastRange_cost_le` | `FastRangeSearch.lean` |
| Section 5 greedy & child-table search (L540–542) | `greedySearchWithCost_spec`, `greedySearchWithCost_bound`, `distinctSuffixRanges_card_le`, `childTableLookupQ_queries_le`, `childTableSearch_spec`, `greedyChildSearch_spec`, `greedyChildSearch_bound` | `PatternSearch.lean` |
| Section 6 substring edits & Table 1 (`tab:complexities_static`, L544–570) | `PartTree.deleteSub_spec`, `PartTree.transposeSub_spec`, `PartTree.copySub_spec`, `PartTree.ofGreedySearch_spec`, `PartTree.ofChildTableSearch_spec`, `PartTree.stepStatic_spec`, `PartTree.staticText_nonvacuity_witness` | `StaticText.lean` |
| Problem 2 (`prob:dyn_pattern_online_text`, L577–593) | `OnlineOp`, `OnlineOp.Valid`, `applyOnlineOp`, `stepOnline`, `stepOnline_spec`, `onlineText_nonvacuity_witness` | `Defs.lean`, `OnlineText.lean` |
| Theorem 4 & Table 2 (`th:online`, `tab:complexities_online`, L603–642) | `th_online_single_step_amortized`, `th_online_amortized_sequence` (sharp repair for non-copy ops); `online_copy_piece_increase_unbounded`, `online_copy_refutes_amortized_log` (disproofs for `copySub`) | `OnlineText.lean`, `OnlineCounterexample.lean` |
| Algorithm 2 (`alg:sr_slow`, L671–707) | `srSlowFirst`, `srSlowFirst_spec`, `srSlowFirst_cost_le` | `FastRangeSearch.lean` |
| Algorithm 3 (`alg:sr_fast`, L725–779) | `srFastFirst`, `srFastFirst_spec`, `srFastFirst_cost_le`, `srFastFirstLiteral`, `alg_sr_fast_literal_counterexample` | `FastRangeSearch.lean` |

## Formalization Notes

During formalization of `arXiv:2506.11318v1`, three compiled statements/algorithms required explicit clarification and repair (each backed by a compiling counterexample theorem for the literal preprint wording under standard Lean axioms together with the sharp corrected theorem), one implicit non-emptiness convention was made explicit in Lemma 7, and the dynamic suffix-array backend of Section 7 was modeled via an oracle abstraction.

### 1. Final empty-range test in Algorithm 1 (`alg:concat`, `main.tex:430`)

At the end of Algorithm 1 (`main.tex:430`), after the second binary-search loop `while l < r` terminates and sets `last ← l`, the pseudocode checks `if l = r then return [0, 0) else return [first, last)`. Because the loop invariant guarantees `l = r` on termination (whenever `l ≤ r` initially), the literal condition `l = r` always holds and causes the procedure to return `[0, 0)` on every nonempty input. In addition, the shift probe `ISA[SA[m] + |A|]` assumes `B` is nonempty (`|B| > 0`; when `B = ""`, `SR(A ∘ B, T) = SR(A, T)` directly).

- **Literal discrepancy witness:** `Papers.arxiv_2506_11318.alg_concat_literal_always_empty` (`SuffixRanges.lean`) proves that `concatRangeLiteral` returns `(0, 0)` whenever `srA.1 ≤ srA.2` (i.e., `la ≤ ra`).
- **Repaired formulation:** `Papers.arxiv_2506_11318.concatRange` tests `if first = last then (0, 0) else (first, last)`, and `Papers.arxiv_2506_11318.concatRangeFull` also handles `|B| = 0`. `concatRangeFull_eq_suffixRange`, `eval_concatRangeQ`, and `concatRangeQ_queries_le` prove exact correctness and the `≤ 2 * (Nat.log 2 |T| + 1)` query bound of Theorem 1 (`th:concat`), and `fig_concat_example` verifies Figure 1 (`fig:concat_example`).

### 2. Prefix-exhaustion guard in Algorithm 3 (`alg:sr_fast`, `main.tex:762`)

In the main comparison branch of Algorithm 3 (`main.tex:762`), the pseudocode writes `if m = |T| or (SA[M] + m < |T| and P[m] < T_{SA[M]}[m])` instead of `m = |P|`. Whenever `m = |P| < |T|` (i.e., `P` is a proper prefix of the suffix `T_{SA[M]}`), `m = |T|` is false and indexing `P[m]` is out of bounds (or, if guarded by `m < |P|`, the branch evaluates to false and moves `L` right past the first occurrence of `P`).

- **Literal discrepancy witness:** `Papers.arxiv_2506_11318.alg_sr_fast_literal_counterexample` (`FastRangeSearch.lean`) proves on `T = [0, 1, 2]` and `P = [1]` (where `|P| = 1 < 3 = |T|` and `P` occurs at suffix-array index `1`) that `srFastFirstLiteral` returns `2` instead of the true starting index `1`.
- **Repaired formulation:** `Papers.arxiv_2506_11318.srFastFirst` uses the intended condition `m = P.length`. `srFastFirst_spec`, `srFastFirst_cost_le`, `srFastRange_eq_suffixRange`, and `srFastRange_cost_le` prove exact correctness (including the longest-occurring-prefix length) and the `O(ℓ + log |T|)` character-comparison bound of Lemma 10 (`lem:sr_faster`).

### 3. Substring copy (`copySub`) in the online-text amortized bound (`th:online`, `main.tex:587, 603-621`)

Problem 2 (`prob:dyn_pattern_online_text`, `main.tex:587`) lists substring copying (`copy`) alongside character edits, substring deletion, substring transposition, pattern search, and left text extension. Section 7's online-text algorithm maintains a weak occurrence partition and restores front-maximality lazily via `frontMerge` after every operation (`main.tex:597`). While lazy front-merging preserves exact occurrence-count correctness for **all** Problem 2 operations including `copySub` (proved in `stepOnline_spec`), the proof of Theorem 4 (`th:online`, `main.tex:609-610`) asserts that *"Every operation increases the number of elements by a constant"* and uses `Φ(D) = E(D) · log |T|`.

Two issues arise with the literal statement and proof of Theorem 4:

1. **Substring copying breaks the amortized bound under lazy front-merging:** After `N` left text extensions allow `N` adjacent unmerged pieces `[0], …, [0]` to remain behind a non-occurring leading character `[1]` in `P = 1 · 0^N`, a single persistent `copySub` duplicating `0^N` to the front of `P` increases the pre-merge piece count by `+N` (not `O(1)`), and triggers `N - 1` `frontMerge` concatenations. Alternating `(copySub 1 (N + 1) 0, deleteSub 0 N)` repeats this `Ω(N)` merge burst indefinitely while keeping `|P| < |T|` at every step.
   - `Papers.arxiv_2506_11318.online_copy_piece_increase_unbounded` (`OnlineCounterexample.lean`) proves that for every `N ≥ 2`, starting from the maximal initial state `counterInitState N` (`T₀ = 2^{2N+3}`, `P₀ = 1 · 0^N`) and applying `N` left text extensions with `0`, a single admissible `copySub` increases the piece count from `N + 1` to `2N + 1` and performs `N - 1` `frontMerge` concatenations.
   - `Papers.arxiv_2506_11318.online_copy_refutes_amortized_log` (`OnlineCounterexample.lean`) proves that for every constant `C : ℕ`, there exist a valid maximal initial state `s₀` and an admissible `OnlineOp` trace maintaining `|P| ≤ |T|` at every step whose total number of `frontMerge` concatenations strictly exceeds `C * (ops.length * (Nat.log 2 (|T_final| + 1) + 1) + |T_final|)`.
2. **Text-extension log-drift in the potential function:** Under `extendTextLeft`, `|T|` increases to `|T| + 1`, so `Φ(D) = c · E(D) · log₂(|T| + 4)` incurs a positive drift `c · E(D) · log₂((|T| + 5) / (|T| + 4))`. Using the standing assumption `|P| ≤ |T|` (hence `E(D) ≤ |P| ≤ |T|`), this drift is bounded by `c / ln 2 = O(1)` (proved via `Real.log_le_sub_one_of_pos`), so the potential analysis goes through cleanly for all non-copy operations.

- **Sharp repaired Theorem 4:** `Papers.arxiv_2506_11318.th_online_single_step_amortized` and `Papers.arxiv_2506_11318.th_online_amortized_sequence` (`OnlineText.lean`) prove unconditionally under standard Lean axioms that for every admissible trace of non-copy Problem 2 operations (`OnlineOp.IsNonCopy`: `insertChar`, `deleteChar`, `deleteSub`, `transposeSub`, `extendTextLeft`, and `search`) maintaining `|P| ≤ |T|`, using the potential `onlinePotential s = 20 * s.tree.numPieces * Real.logb 2 (s.text.length + 4)`, every non-copy edit and left text extension has `O(log |T|)` amortized cost and every `search P'` has `O(|P'| + |P'|_T log |T|)` amortized cost. Exact correctness of occurrence counts (`stepOnline_spec`) holds for all seven operations including `copySub`.

### 4. Non-emptiness precondition in Lemma 7 (`lem:partition_oc`, `main.tex:482-489`)

Lemma 7 (`main.tex:482-485`) states that, assuming all characters of `P` occur in `T`, `P` occurs in `T` if and only if an occurrence partition of `P` with respect to `T` has size `1`. For the empty pattern `P = []`, `P` trivially occurs in `T` (every character of `P` vacuously occurs in `T`), yet its unique occurrence partition is the empty list `[]` of length `0 ≠ 1` (and `minPartitionSize T [] = 0`). Accordingly, `Papers.arxiv_2506_11318.occurs_iff_partition_length_eq_one` and `Papers.arxiv_2506_11318.occurs_iff_minPartitionSize_eq_one` (`OccurrencePartition.lean`) make the implicit non-emptiness hypothesis `P ≠ []` explicit, while the occurrence-count readout lemmas (`occurrenceCount_of_isOccurrencePartition`, `occurrenceCount_of_front_maximal`) cover both empty and non-empty patterns.

### 5. Abstraction of initial preprocessing and online suffix-array maintenance (`OnlineText.lean`, `main.tex:595-621`)

In Section 7 (`main.tex:595`), the online-text algorithm relies on the dynamic online suffix array of [monteiro] (maintained in a balanced binary search tree with node pointers for suffix ranges) to support left text extensions in amortized `O(log |T|)` time, alongside `O(|T|)` initial SA/LCP/RMQ preprocessing. Rather than formalizing linear-time SA/LCP/RMQ construction or the dynamic suffix-array BST of [monteiro], `OnlineText.lean` abstracts both: `PartTree.refreshRanges` updates the stored suffix ranges of the partition tree after a left text extension and accounts for it as a single `1`-range-op step (representing the `O(log |T|)` amortized online suffix-array update), while initial `O(|T|)` SA/LCP/RMQ preprocessing is abstracted by specification-level suffix-array and LCP accessors. The amortized complexity bounds in `th_online_single_step_amortized` and `th_online_amortized_sequence` are therefore proved relative to this oracle abstraction of dynamic suffix-array maintenance.
