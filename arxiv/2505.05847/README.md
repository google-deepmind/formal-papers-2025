# Smaller and More Flexible Cuckoo Filters (`arXiv:2505.05847`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, addressing and hashing
constructions, zero-false-negative guarantees, distribution-independent false positive rate (FPR)
bounds, bit-parallel SWAR search and lookup algorithms, space-overhead comparisons, and
parallel-subfilter concentration bounds from Johanna Elena Schmitz, Jens Zentgraf, and Sven
Rahmann, *Smaller and More Flexible Cuckoo Filters* (`arXiv:2505.05847`).

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2505_05847`. Hardware runtime benchmarks and
empirical throughput measurements in Sections 4.1, 5.1, 5.3, 5.4, and Appendices B–D are
experimental evaluations rather than mathematical theorems and are outside the scope of formal
proof.

## Source & Attribution

- **Title**: *Smaller and More Flexible Cuckoo Filters*
- **Author(s)**: Johanna Elena Schmitz, Jens Zentgraf, Sven Rahmann
- **Copyright**: Copyright © 2025 Johanna Elena Schmitz, Jens Zentgraf, and Sven Rahmann
- **Source**: https://arxiv.org/abs/2505.05847 (`arXiv:2505.05847`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Scope |
| :--- | :--- |
| `Papers/arxiv_2505_05847/Defs.lean` | Addressing maps, `nonzeroFp`, standard/asymmetric bucketed tables, linear/cyclic windowed tables, bounded-walk insertion |
| `Papers/arxiv_2505_05847/Addressing.lean` | XOR power-of-two characterization, Graf–Lemire and signed-offset involutions, window overlap & keyless reconstruction, Appendix A hash uniformity/balance |
| `Papers/arxiv_2505_05847/Correctness.lean` | Eviction invariants, zero false negatives, exact choice/offset-independent FPR bounds, empty-slot FPR ordering |
| `Papers/arxiv_2505_05847/BitParallel.lean` | General SWAR empty-slot search & `cttz(e)/q` correctness, borrow counterexample & borrow-free repair, XOR lookup, worked examples, 64-bit packing bounds |
| `Papers/arxiv_2505_05847/SpaceAndParallel.lean` | Overhead formulas & `k ≤ 102` crossover, parallel subfilter zero-FN & uneven-load FPR invariance, Binomial/Hoeffding concentration, concrete witnesses |

## Main Results

| Source reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2505_05847` |
| :--- | :--- |
| §2.2, §3.1 XOR addressing involution & power-of-two restriction (`main.tex:327-329`, `372-373`) | `xorAlt_involution`, `xorAltFin_involution`, `xor_closed_iff_isPowTwo`, `nextPowTwo_bounds`, `nextPowTwo_overhead_sharp` |
| §3.1 Graf–Lemire & asymmetric signed-offset addressing (`main.tex:375-381`) | `grafAlt_involution`, `subMod_addMod`, `addMod_subMod`, `altIndex_involution`, `addMod_ne_self`, `BucketedHashScheme.bucket₂_ne_bucket₁`, `BucketedHashScheme.altBucket_bucketOf` |
| §2.1, §3.2 Window count, overlap & keyless reconstruction (`main.tex:304`, `418-425`, `434`) | `window_count_eq`, `adjacent_windows_overlap`, `interior_slot_belongs_to_l_windows`, `cyclic_slot_belongs_to_l_windows`, `currentWindow_windowSlot`, `windowSlot_altWindow_exact` |
| §1, §2.2, §3.2, §5 Zero false negatives (`main.tex:132`, `333-348`, `397-402`, `430-436`, `633`) | `BucketedTable.insertWalk_no_false_negatives`, `BucketedTable.insertList_no_false_negatives`, `WindowedTable.insertWalk_no_false_negatives`, `WindowedTable.lookupAndInsert_no_false_negatives`, `WindowedTable.insertList_no_false_negatives` |
| §2.2 Standard $(2, 4)$ XOR-addressed bucketed FPR `8 · 2^{-(k+3)} = 2^{-k}` (`main.tex:319-320`, `325-329`) | `standardBucketTable_fpr_le_of_bijective`, `standardBucketTable_fpr_le`, `standardBucket_2_4_fpr_le` |
| §3.1 Choice-bit distribution-independent FPR (`main.tex:386-390`) | `bucketedTable_fpr_first_le`, `bucketedTable_fpr_second_le`, `bucketedTable_fpr_le`, `bucketed_2_4_fpr_le` |
| §3.2, §4.2, §5.2 Windowed choice/offset-independent FPR & empty-slot adjustment (`main.tex:426-438`, `512-519`, `706-713`) | `nonzeroFp_ne_zero`, `nonzeroFpEquiv`, `cyclicWindowedTable_fpr_le`, `cyclicWindowed_fpr_le_pow_two`, `cyclicWindowed_nonzeroFp_fpr_le`, `windowedTable_fpr_le`, `windowedTable_fpr_le_pow_two`, `windowedTable_nonzeroFp_fpr_le`, `nonzeroFp_fpr_ordering` |
| §4.3, §5.3 Bit-parallel SWAR search, XOR lookup, worked examples & 64-bit fit (`main.tex:521-566`, `737-741`, `829`) | `emptyMask_ne_zero_iff`, `cttz_emptyMask_div`, `emptyMask_borrow_counterexample`, `exactEmptyMask_getLsbD_iff`, `lookup_emptyMask_ne_zero_iff`, `cttz_lookup_div`, `encodeWindowSlot_ne_zero`, `worked_example_empty_slot`, `worked_example_lookup`, `register_fit_l4`, `register_fit_l2` |
| Abstract, §1, §3.2, §5.2, §6 Space overhead & `k ≤ 102` crossover (`main.tex:102-176`, `438-443`, `691-695`, `823-824`) | `overheadFactor_eq_total_bits_div`, `overheadFactor_strictAnti_k`, `overheadFactor_strictAnti_load`, `overheadFactor_two_lt_three_iff`, `windowed_vs_bucketed_crossover_102`, `overhead_concrete_values`, `windows4_beats_buckets2_for_k_ge_8` |
| §4.4 Parallel subfilter routing, uneven-load FPR invariance & Hoeffding concentration (`main.tex:568-590`) | `subfilterWindowCount_bounds`, `ParallelWindowedTable.insertWalk_no_false_negatives`, `ParallelWindowedTable.fpr_le`, `binomial_subfilter_worked_example`, `subfilterLoad_overload_le`, `all_subfilters_overload_le`, `all_subfilters_overload_tendsto_zero` |
| Appendix A Linear MSB & XOR-shift hash uniformity/balance (`main.tex:853-862`) | `mul_bitvec_bijective_of_odd`, `linearHashPow2_lt`, `linearHashPow2_preimage_card`, `xorShiftRight_involutive`, `xorShiftRight_bijective`, `evenModHash_balanced` |
| Non-vacuity witnesses on non-power-of-two tables & eviction walks | `witness_bucketed_non_pow2`, `witness_windowed_non_pow2_eviction`, `witness_parallel_windowed` |

## Upstream Dependencies Used

- `Mathlib`: `BitVec`, `ZMod`, `Fin`, `Finset`, `Nat.clog`, `Real.log`, `Real.exp`, `Real.sqrt`,
  `Filter.Tendsto`.
- `Cslib` & `CslibFrontier`: `Cslib.Probability.PMF.uniformOfFintype`,
  `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal`, `Cslib.Probability.PMF.pi`, and
  `Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul` (Hoeffding inequality for product PMFs).

## Formalization Notes

1. **Nonzero offset codomain (`main.tex:259`, `main.tex:378-379`, `arXiv:2505.05847`)**: Section
   2.1 defines `[s] := {0, ..., s - 1}`, while Section 3.1 writes `f₂ : [2^q] → [B - 1]` and states
   `b' := (b + f₂(f₀(x))) mod B` with `b' ≠ b`. Taking `f₂(f₀(x)) = 0` yields `b' = b`, witnessed by
   `Papers.arxiv_2505_05847.addMod_zero`. Restricting the offset codomain to nonzero offsets
   `{1, ..., B - 1}` (`0 < offset f ∧ offset f < B`, analogous to Section 4.2's `f₀(x) = f'₀(x) + 1`)
   restores distinctness (`BucketedHashScheme.bucket₂_ne_bucket₁`,
   `WindowedHashScheme.window₂_ne_window₁`) and preserves all downstream addressing and FPR results.
2. **Cross-slot borrow in the bit-parallel empty-slot mask (`main.tex:531-532`,
   `arXiv:2505.05847`)**: Section 4.3 writes that in `e := (x - lo) & (~x) & hi`, "the 1-bits of
   `e` are those 1-bits of `hi` that indicate which slots are empty", and then uses `e ≠ 0` and
   `cttz(e) / q` to detect and locate an empty slot. While the operational test `e ≠ 0` and index
   formula `cttz(e) / q` (returning the least empty slot index) hold unconditionally for all
   `q ≥ 2` and `l * q ≤ W` (`emptyMask_ne_zero_iff`, `cttz_emptyMask_div`), the per-slot
   description fails for higher slots when a lower slot is empty and a higher slot holds value `1`
   (which occurs in valid Cuckoo filter states with `choice = 0`, `offset = 0`, `fp = 1`), witnessed
   by `Papers.arxiv_2505_05847.emptyMask_borrow_counterexample`. The borrow-free variant
   `exactEmptyMask l q W x := ~((x | hi) - lo) & (~x) & hi` satisfies the exact per-slot equivalence
   for every slot (`exactEmptyMask_getLsbD_iff`).
3. **Linear vs. cyclic windowed FPR boundary (`main.tex:304`, `main.tex:419`, `main.tex:438`,
   `arXiv:2505.05847`)**: In the cyclic wrap-around layout (`s = W` slots), the exact union bound
   gives `Pr[FP] ≤ (occupiedCount / W) · 2^{-k} ≤ 2^{-k}` unconditionally
   (`cyclicWindowed_fpr_le_pow_two`). In the linear layout (`W` windows over `s = W + l - 1` slots),
   the same bound gives `Pr[FP] ≤ (occupiedCount / W) · 2^{-k}` (`windowedTable_fpr_le`), which is
   `≤ 2^{-k}` whenever `occupiedCount ≤ W` (`windowedTable_fpr_le_pow_two`).
