# `glass`: Ordered Set Data Structure for Client-Side Order Books (`arXiv:2506.13991`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *glass: ordered set data structure for client-side order books*
- **Author(s)**: Viktor Krapivensky
- **Copyright**: Copyright © 2025 Viktor Krapivensky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13991 (`arXiv:2506.13991v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, data structures, algorithms, capacity bounds, probability analyses, and correctness claims from Viktor Krapivensky, *"glass: ordered set data structure for client-side order books"* (`arXiv:2506.13991v1`), in Lean 4 (`v4.36.0`). All declarations live in `namespace Papers.arxiv_2506_13991` across the modules under `Papers/arxiv_2506_13991/`.

### Upstream Dependencies Reused

- **`cslib-frontier`** (`CslibFrontier.DataStructure.OrderedSet.Basic`): `Cslib.DataStructure.OrderedSet.{LeastResult, least, least_spec, GreatestResult, greatest, greatest_spec, greatest_eq_iff, predecessor, predecessor_eq_none_iff, predecessor_eq_some_iff}` provide the canonical ordered-set extrema and predecessor semantics used in `OrderedSet.lean`, `BitOps.lean`, `GlassTrie.lean`, `Preemption.lean`, and `AllocatorAndEncoding.lean`.
- **`Mathlib`**: `ProbabilityTheory.binomial` and `ProbabilityTheory.binomial_real_singleton` (`Mathlib.Probability.Distributions.Binomial`), `ZMod` (`Mathlib.Data.ZMod.Basic`), `Finset.sort` (`Mathlib.Data.Finset.Sort`), `WithTop` (`Mathlib.Order.WithBot`), `Nat.log` (`Mathlib.Data.Nat.Log`), and `Equiv.Perm` (`Mathlib.GroupTheory.Perm.Basic`).

## Module Structure & Statement Correspondence

| Paper section (`main.tex`) | Mathematical content | Lean module & main declarations (`Papers.arxiv_2506_13991.*`) |
|---|---|---|
| §2–§3 (`main.tex:99-158`) | Ordered map ADT (`insert`, `erase`, `find`, `min`, `max`, `next`, `prev`), order book, Procedure `adjust(π, Δ)` | `OrderedSet.lean`: `OrderedMap`, `OrderBook`, `OrderBook.adjust`, `OrderBook.{adjustRaw_pos, adjust_amount_self, adjust_find_ne, adjust_deletes_of_zero, adjust_stores_of_pos}`, `orderBook_adjust_witness` |
| §4.1 (`main.tex:206-265`) | Uncompressed `2^C`-ary trie (`glass`) with child-presence bitmasks, bitmask-driven extrema/successor/predecessor, Figure 2 | `GlassTrie.lean`: `TrieBranch`, `TrieNode`, `GlassTrie`, `TrieNode.{minKey_spec, maxKey_spec, nextKey_spec, prevKey_spec}`, `GlassTrie.{minKey_eq, maxKey_eq, nextKey_eq, prevKey_eq, internalNodeCount_le_capacityBound}`, `glassTrie_witness` |
| §4.2 (`main.tex:266-338`) | Index-pointer slot allocator, array growth, `allocate-node`, `deallocate-node`, batch allocation | `AllocatorAndEncoding.lean`: `SlotAllocator`, `SlotAllocator.{init_valid, growArray_valid, allocateNode_valid, deallocateNode_valid, allocateMany_eq_allocateSeq}` |
| §4.3 (`main.tex:339-363`) | Bitmask zeroing for next/previous set bit, edge case at `i = W - 1` | `BitOps.lean`: `zeroLowerBitsMask`, `zeroHigherBitsMask`, `zeroLowerBitsMask_eq_negOne_shift`, `modWidthShift_fails_at_top_bit`, `nextSetBit_eq_least_gt`, `prevSetBit_eq_predecessor` |
| §4.4 (`main.tex:364-438, 1085`) | Worst-case internal-node capacity bound, exact tightness, binary-search inverse, Tables 1–3 | `TrieCapacity.lean`: `rootBits`, `levelBound`, `capacityBound`, `totalInternalNodes_le_capacityBound`, `capacityBound_tight`, `maxSizeForCapacity_spec`, `capacityBound_50_5`, `paper_capacity_table_verified` |
| §4.5 (`main.tex:400-680`) | Order-book preemption (`ob-insert`, `ob-erase`, `ob-find`, `ob-restructure`, `ob-best`, `ob-next-best-after`, max-order-book duality) | `Preemption.lean`: `PreemptedState`, `PreemptedState.Valid`, `literalObInsert_breaks_find_and_erase`, `obErase_threshold_not_iff_overflow_nonempty`, `obInsert_valid`, `obInsert_combinedMap`, `obErase_valid`, `obRestructure_valid`, `obRestructure_combinedMap`, `obBest_spec`, `obNextBestAfter_spec`, `maxOrderBook_best_eq_maxKey`, `repairedPreemption_witness` |
| §4.6 (`main.tex:681-734`) | Depth recovery from bit offset modulo `2^W` via multiplicative inverse of the odd part of `C` | `BitOps.lean`: `trieHeight`, `bitOffset`, `chunk_decomp_unique`, `oddPartInv`, `depthFromOffset_eq` |
| §5.1.1 & §5.1.3 (`main.tex:739-800, 885-1027`) | Cached path, uniform-depth tree red/blue intersection `I = max(0, Z + B + 1 - L)`, post-erasure truncation | `CachedPath.lean`: `UniformDepthTree`, `UniformDepthTree.redBlue_intersection_card`, `CachedPath`, `jumpDepth_spec`, `truncatedNodeCount_exact`, `cachedPath_nodeCount_offByOne_counterexample` |
| §5.1.2 (`main.tex:855-884`) | Common-prefix length `λ(k₁, k₂)` via `clz` (Eq. `(1)`) and constant-divisor shift-multiply for `C ∈ {3, 5, 6}` | `BitOps.lean`: `clz`, `commonPrefixLen`, `clzCommonPrefix_eq_commonPrefixLen`, `clzCommonPrefix_paper_example`, `div3_mul_shift`, `div5_mul_shift`, `div6_mul_shift` |
| §5.2 (`main.tex:1028-1053`) | Bounded-depth separate-chaining cache table (`J` inspections), largest-power-of-two bucket count, order-preserving resize | `HashTable.lean`: `CacheLookupResult`, `CacheTable`, `boundedLookup_eq_{exists,absent,dunno}_imp`, `bucketCount_is_largest_pow2`, `bucketCount_max16bit`, `moveFrontThenReverse_eq_filter`, `resize_preserves_relative_order`, `resize_exactLookup`, `cacheTable_resize_and_lookup_witness` |
| §5.3 (`main.tex:1054-1116`) | `"don't know"` probabilities `p(k)`, `q(k)`, `p_+`, `p_-`, fixed-key `p_+^{key}`, and numerical evaluation at `n = 9210, b = 2^15` | `HashTable.lean`: `bucketSizeProb_eq_binomial`, `card_hash_bucket_size_eq`, `card_perm_first_J_eq`, `pPlus_eq_tail`, `pPlusKey_eq_sizeBiased`, `p0_9210_bounds`, `pPlus_9210_J5_bounds`, `pMinus_9210_J5_bounds`, `pMinus_9210_J6_bounds`, `pPlusKey_9210_J5_bounds` |
| §5.4 (`main.tex:1117-1139`) | Eager and lazy cached first/last iterators and 2-sentinel index headroom | `AllocatorAndEncoding.lean`: `CachedEnd`, `CacheMode`, `CachedExtremaSet`, `insert_valid`, `erase_valid`, `eager_never_bad`, `firstQuery_spec`, `lastQuery_spec`, `sentinel_headroom` |
| §5.5 (`main.tex:1140-1177`) | Trash encoding of `next_free_node`, overflow-freedom for `cap ≤ 2^W - 2`, zero-initialized array, bisimulation | `AllocatorAndEncoding.lean`: `trashEncode`, `trashDecodeRaw`, `trashDecodeBounded`, `trashEncode_no_overflow`, `trashDecodeRaw_encode_{none,some}`, `trashDecode_zero_init_chain`, `trash_deallocate_bisim` |
| §5.6 (`main.tex:1178-1192`) | Compressed iterators (`C ≤ 8`) and bitwise-OR key recovery | `AllocatorAndEncoding.lean`: `UncompressedIter`, `CompressedIter`, `prefix_or_lowChunk_eq`, `decompress_compress_eq`, `compress_decompress_eq`, `allocator_encoding_witness` |

## Formalization Notes

During formalization of `arXiv:2506.13991`, four localized mathematical discrepancies in the source text were identified, verified via compiling Lean 4 counterexamples under standard Lean axioms, and accompanied by sharp repairs whose downstream theorems are all proved:

1. **Preemption `ob-insert` partition invariant (`main.tex:488-493, 551-571`, `arXiv:2506.13991`)**:
   - The pseudocode for `ob-insert(π, a)` inserts `π` into the overflow map `χ` and updates `π_thres ← π` whenever `π ◁ π_thres` and `|Γ| = S`, without checking whether `π ◁ worst(Γ)`. When `π ◁ worst(Γ)`, the worse key `worst(Γ)` remains stranded in `Γ` while being `≥ π_thres`, breaking the threshold partition invariant.
   - **Verified counterexample**: `Papers.arxiv_2506_13991.PreemptedState.literalObInsert_breaks_find_and_erase` constructs `S = 2` (min-order-book) and inserts keys `10, 20, 15`, proving `20 ∈ st3.glass.dom` and `15 ∈ st3.overflow.dom`, yet `st3.obFind 20 = none`, `20 ∈ (st3.obErase 20).glass.dom`, and `st3.glass.nextKey 10 = some 20` (skipping `15`).
   - **Sharp repair**: `Papers.arxiv_2506_13991.PreemptedState.obInsert` evicts `w = worst(Γ)` from `Γ` into `χ`, inserts `π` into `Γ`, and sets `π_thres ← w` whenever `π ◁ w` (and otherwise inserts `π` into `χ` with `π_thres ← π`). Full invariant preservation and exact equivalence with the logical order book are proved in `obInsert_valid`, `obInsert_combinedMap`, `obBest_spec`, `obNextBestAfter_spec`, and `repairedPreemption_witness`.

2. **Preemption threshold-emptiness equivalence (`main.tex:507`, `arXiv:2506.13991`) and minor pseudocode notation (`main.tex:642, 645, 669`)**:
   - `main.tex:507` states parenthetically that `π_thres ≠ ∞̂` is equivalent to `χ ≠ ∅`. However, erasing the sole key from `χ` via `ob-erase` leaves `π_thres` unchanged.
   - **Verified counterexample**: `Papers.arxiv_2506_13991.PreemptedState.obErase_threshold_not_iff_overflow_nonempty` inserts `10, 20, 30` into a capacity-`2` order book and erases `30`, proving `st4.overflow.dom = ∅ ∧ st4.thres ≠ ⊤`.
   - **Sharp repair**: The one-way invariant `χ.Nonempty → π_thres ≠ ⊤` (`PreemptedState.Valid.overflow_nonempty_imp`) is preserved by all operations and suffices for every correctness guarantee, with `obRestructure` resetting `π_thres` to `⊤` whenever `χ` becomes empty. Minor pseudocode typos (`glass-insert(χ, π, a)` on `main.tex:669` instead of `Γ`, and `f(Γ)` omitting the argument `π` on `main.tex:642, 645`) are resolved cleanly in `obRestructure` and `obNextBestAfter`.

3. **Cached-path length `d` convention (`main.tex:751, 756, 805, 971-977`, `arXiv:2506.13991`)**:
   - `main.tex:751, 756` define `d ≤ L` as the number of nodes in the cached path (e.g., `d = L = 4` for a full path in a 4-level trie), whereas `main.tex:805` (`d = 3` for 4 nodes) and `main.tex:971-977` (`Z = min(d, λ)`, `I = max(0, Z + B + 1 - L)`, and `I = d + 1` on root deletion) use `d` as the number of edges (`nodeCount - 1`).
   - **Verified counterexample**: `Papers.arxiv_2506_13991.CachedPath.cachedPath_nodeCount_offByOne_counterexample` shows that substituting node count `d = L = 4` into `Z = min(d, λ)` when `B = 0` (e.g., keys `{6, 7}` in a 4-level binary trie with cached path for `6` while erasing `6`, so `λ = 4` and the pre-leaf survives) yields `I = 1`, falsely discarding the surviving pre-leaf.
   - **Sharp repair**: Separating `nodeCount` from the edge count `R = nodeCount - 1` makes `Z = min(nodeCount - 1, λ)` and `I = max(0, Z + B + 1 - L)` exact (`UniformDepthTree.redBlue_intersection_card` and `truncatedNodeCount_exact`).

4. **Hash-table `"don't know"` probabilities and 16-bit maximum size (`main.tex:1072-1086, 1115`, `arXiv:2506.13991`)**:
   - For `n = 9210`, `b = 2^15 = 32768`, and `J = 5`, `main.tex:1115` reports `p_+ ≈ 3.76 × 10⁻⁷` and `p_- ≈ 2.14 × 10⁻⁸`.
   - **Verified bounds & discrepancy proof**:
     - `Papers.arxiv_2506_13991.pPlus_9210_J5_bounds` confirms `3.76 × 10⁻⁷ < p_+(9210, 2^15, 5) < 3.77 × 10⁻⁷`.
     - `Papers.arxiv_2506_13991.pMinus_9210_J5_bounds` proves `5.37 × 10⁻⁷ < p_-(9210, 2^15, 5) < 5.38 × 10⁻⁷`, showing the exact value of `p_- = ∑_{k=6}^{9210} p(k)` is more than 25× larger than the reported `2.14 × 10⁻⁸`.
     - `Papers.arxiv_2506_13991.pMinus_9210_J6_bounds` proves `2.14 × 10⁻⁸ < p_-(9210, 2^15, 6) < 2.15 × 10⁻⁸`, showing the reported value arises from evaluating the tail from `k = J + 2 = 7` rather than `k = J + 1 = 6`.
     - Furthermore, `p_+` in `main.tex:1074` conditions a fixed bucket on being non-empty; for a fixed present key under simple uniform hashing, its bucket size is size-biased (`1 + Binomial(n - 1, 1 / b)`). `Papers.arxiv_2506_13991.pPlusKey_eq_sizeBiased` and `pPlusKey_9210_J5_bounds` prove `1.99 × 10⁻⁶ < p_+^{key}(9210, 2^15, 5) < 2.00 × 10⁻⁶` and `p_+ < p_+^{key}`.
     - Finally, `main.tex:1085` cites `n = 9210` as the exact upper bound for 16-bit index-pointers; `Papers.arxiv_2506_13991.paper_capacity_table_verified` proves that `capacityBound 50 5 9211 = 65534 = 2^16 - 2` (so `maxSizeForCapacity 50 5 (2^16 - 2) 10000 = 9211`), while `9210` is the exact maximum for `2^16 - 3 = 65533` (`capacityBound 50 5 9210 = 65527`).
