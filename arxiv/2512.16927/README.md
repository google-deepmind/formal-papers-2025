# Optimizing Text Search: A Novel Pattern Matching Algorithm Based on Ukkonen's Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Xinyu Guan and Shaohua Zhang, *"Optimizing Text Search: A Novel Pattern Matching Algorithm Based on Ukkonen's Approach"* (`arXiv:2512.16927v1`).

## Source & Attribution

- **Title**: *Optimizing Text Search: A Novel Pattern Matching Algorithm Based on Ukkonen's Approach*
- **Author(s)**: Xinyu Guan, Shaohua Zhang
- **Copyright**: Copyright © 2025 Xinyu Guan, Shaohua Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.16927 (`arXiv:2512.16927v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all algorithms, data structures, correctness theorems, exact time/space complexity bounds, and discrete examples from `arXiv:2512.16927v1` unconditionally under standard Lean axioms:

- **Classical pattern-matching baselines (§II, §III.A, Fig. 1, §IV.B):** Naive search (`O(n · m)` worst-case time), Knuth–Morris–Pratt (directly recalling `CslibFrontier.Algorithms.Lean.KMP`), Rabin–Karp rolling-hash congruence and spurious-hit witness, Boyer–Moore bad-character shift soundness, and Aho–Corasick multi-pattern recall (`CslibFrontier.Algorithms.Lean.AhoCorasick`), plus exact verification of Fig. 1 (`"ABCABCABC"`, `LPS = [0, 0, 0, 1, 2, 3, 4, 5, 6]`).
- **Uncompressed Suffix Trie vs. Compressed Suffix Tree (§III.B, §IV.B.2):** Sentinel termination (`terminated`), uncompressed `SuffixTrie` with exact `O(n²)` upper and `Ω(n²)` lower bounds on duplicate-free texts, compressed `SuffixTree` arena with coordinate-pair edges, depth-adjusted leaf coordinate formula, `≤ 2n + 1` node bound, Ukkonen's suffix-link existence theorem (`IsRightBranching.tail`), and exact verification of §IV.B.2 (`"Mississippi$"` has `66` Suffix Trie nodes vs. `19` Suffix Tree nodes).
- **Ukkonen's Online Linear-Time Suffix Tree Construction (§I, §II [14], §III.B, §V):** Executable online algorithm (`ukkonenBuild`) with unconditional linear operation bound (`canonSteps + rule2Steps + rule3Steps ≤ 3 * (n + 1)`), full invariant preservation proof (`ukkonenBuild_isSuffixTree`), sentinel flush, sharp linear space bounds (`≤ 2n + 1` for `t ≠ []`, `= n + 2` for `t.Nodup`), and exact `O(n)` vs. `Ω(n²)` node separation against `SuffixTrie`.
- **Guan–Zhang Two-Stage Pattern Matching Algorithm (§III.B.1–2, Fig. 5, §IV, §V):** Stage 1 compressed-edge descent (`findMatchingNode`, `stage1Comparisons ≤ |p|`) bridged to `CslibFrontier.Foundations.Data.List.CommonPrefix.lcpLen`, Stage 2 subtree leaf collection (`collectSubtreeIndices`, `stage2Visited ≤ 2 * occ`), combined `twoStageSearch` and `twoStageMultiSearch`, 100% accuracy and duplicate-freedom (`mem_twoStageSearch_iff`, `nodup_twoStageSearch`), exact equivalence with all classical baselines and upstream `CslibFrontier` KMP / Aho–Corasick / Suffix Array search, and kernel-verified concrete witnesses on `"Mississippi"`, genomic DNA `"ACGTACGTACGTTACGT"`, and `"ABCABCABC"`.

Empirical runtime, memory-footprint, and CPU-utilization measurements on Reuters and genomic datasets (§IV.B.1–2, Figs. 6–13) are experimental benchmarks outside the scope of mathematical theorem proving; all theoretical properties motivating and explaining those curves are formally proved.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2512_16927.lean` | Umbrella export module |
| `Papers/arxiv_2512_16927/Baselines.lean` | Naive, KMP, Rabin–Karp, Boyer–Moore, Aho–Corasick baselines & Fig. 1 |
| `Papers/arxiv_2512_16927/SuffixTrie.lean` | `terminated`, uncompressed `SuffixTrie`, `Θ(n²)` bounds & `"Mississippi$"` (`66` nodes) |
| `Papers/arxiv_2512_16927/SuffixTreeDefs.lean` | Compressed `SuffixTree` arena, `ValidTreeAt`, `IsSuffixTree`, `≤ 2n + 1` bound, suffix links |
| `Papers/arxiv_2512_16927/Ukkonen.lean` | Executable Ukkonen online construction, `≤ 3(n + 1)` time bound & `"Mississippi$"` (`19` nodes) |
| `Papers/arxiv_2512_16927/UkkonenInv.lean` | `PhaseInv` / `InnerInv`, Rule 1 extension, skip-count `canonizeAux`, Rule 3 completion |
| `Papers/arxiv_2512_16927/UkkonenSurgery.lean` | Rule 2 `validTreeAt_addLeaf` & `validTreeAt_splitEdge`, `activeNode` / `lastNew` invariants |
| `Papers/arxiv_2512_16927/UkkonenCorrect.lean` | End-to-end `ukkonenBuild_isSuffixTree`, sentinel flush, linear space & `SuffixTrie` separation |
| `Papers/arxiv_2512_16927/TwoStageSearch.lean` | Stage 1 + Stage 2 search, 100% accuracy, `O(\|p\| + occ)` complexity, equivalences & witnesses |

## Paper-to-Lean Fidelity Table

| Paper Section / Claim | Lean Declaration (`Papers.arxiv_2512_16927.*`) |
| :--- | :--- |
| §III.A Naive search `O(n · m)` worst-case | `naiveMatches`, `mem_naiveMatches_iff`, `naiveTotalComparisons_le`, `naiveTotalComparisons_worstCase` |
| §III.A KMP & Fig. 1 `"ABCABCABC"` LPS array | `kmpLpsArray`, `kmpMatches`, `kmpMatches_eq_naiveMatches`, `fig1_kmp_lps_abcabcabc` |
| §III.A Rabin–Karp rolling hash & false positives | `polyHash`, `polyHash_rolling_window`, `rabinKarpMatches_eq_naiveMatches`, `exists_rabinKarp_spurious_hit` |
| §III.A Boyer–Moore bad-character skip rule | `badCharShift`, `not_isMatchPos_of_badCharShift`, `boyerMooreMatches_eq_naiveMatches` |
| §I–II Multi-pattern Aho–Corasick baseline | `ahoCorasickSearch`, `mem_ahoCorasickSearch_iff`, `ahoCorasickSearch_singleton` |
| §I, §II [14] Ukkonen suffix-link existence | `IsRightBranching.tail` |
| §I, §II [14], §III.B Online `O(n)` Suffix Tree build | `ukkonenBuild`, `ukkonenBuild_steps_le`, `ukkonenBuild_isSuffixTree` |
| §III.B, §IV.B.2 Linear `O(n)` vs. `Ω(n²)` Trie space | `ukkonenBuild_nodeCount_le`, `ukkonenBuild_nodeCount_terminated_le`, `ukkonenBuild_nodup_nodeCount`, `ukkonenBuild_vs_suffixTrie_separation` |
| §IV.B.2 `"Mississippi$"` 19 vs. 66 nodes | `mississippi_suffixTree_nodeCount`, `mississippi_suffixTrie_nodeCount`, `witness_mississippi_twoStage` |
| §III.B.1, Fig. 5 Stage 1 descent (`O(\|p\|)`) | `findMatchingNode`, `findMatchingNode_spec`, `stage1Comparisons_le`, `prefixMatchLen_eq_lcpLen` |
| §III.B.2, Fig. 5 Stage 2 leaf extraction (`O(occ)`) | `IsSuffixTreeWith.leaf_startIndex_eq`, `collectSubtreeIndices`, `mem_collectSubtreeIndicesAux_iff`, `nodup_collectSubtreeIndicesAux`, `stage2VisitedAux_le` |
| Abstract, §III.B, §V 100% accuracy & `O(\|p\| + occ)` | `twoStageSearch`, `mem_twoStageSearch_iff`, `nodup_twoStageSearch`, `twoStageSearch_total_complexity`, `ukkonen_twoStage_pipeline` |
| §IV.A–B Equivalence with all baselines & Suffix Array | `twoStageSearch_perm_naive`, `twoStageSearch_perm_kmp`, `twoStageSearch_perm_boyerMoore`, `twoStageSearch_perm_rabinKarp`, `twoStageSearch_equiv_ahoCorasick`, `twoStageSearch_equiv_suffixArray` |
| §IV.A.1 Multi-pattern & DNA bioinformatics witnesses | `twoStageMultiSearch`, `twoStageMultiSearch_spec`, `witness_dna_twoStage`, `witness_abcabcabc_unified` |

## Upstream Reuse (`CslibFrontier`)

- `CslibFrontier.Algorithms.Lean.KMP.{Basic, Search}` (`computePrefix`, `IsMatchAt`, `kmpMatchesList`, `mem_kmpMatchesList_iff`, `kmpMatchesList_eq_filter_range`).
- `CslibFrontier.Algorithms.Lean.AhoCorasick.{Basic, Search, KMP}` (`search`, `IsOccurrence`, `mem_search_iff`, `search_singleton`).
- `CslibFrontier.Foundations.Data.List.CommonPrefix` (`List.lcpLen`, `List.lcpLen_le_length_left`, `List.lcpLen_le_length_right`, `List.length_le_lcpLen_append_iff`).
- `CslibFrontier.Algorithms.Lean.SuffixArray.Search` (`IsSuffixArray`, `occurrences`, `mem_occurrences`).

## Formalization Notes

- **Unique terminal sentinel (`$`):** For arbitrary alphabets `α`, `terminated (t : List α) : List (Option α) := t.map some ++ [none]` adjoins a canonical fresh sentinel `none` guaranteed not to occur in `t.map some`. This ensures prefix-freedom of all suffixes (`terminated_suffix_prefix_iff`), flushes all implicit suffixes to explicit leaves at completion (`phaseInv_terminated_remainder_zero`), and reproduces the paper's exact `"Mississippi$"` counts (`19` compressed Suffix Tree nodes vs. `66` uncompressed Suffix Trie nodes, §IV.B.2).
- **Alphabet-independent complexity model:** As in Ukkonen (1995) and the paper's theoretical analysis, `ukkonenBuild_steps_le` (`≤ 3 * (n + 1)`), `stage1Comparisons_le` (`≤ |p|`), and `twoStageSearch_stage2_complexity` (`≤ 2 * occ`) count tree transitions, character comparisons, and visited nodes directly in the standard unit-cost child-lookup model (independent of text length `n`).
