# Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision Weights

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lilith Orion Hafner and Adriano Meligrana, *"Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision Weights"* (`arXiv:2506.14062v2`).

## Source & Attribution

- **Title**: *Exact and Efficient Sampling from Dynamic Discrete Distributions with Finite-Precision Weights*
- **Author(s)**: Lilith Orion Hafner, Adriano Meligrana
- **Copyright**: Copyright © 2025 Lilith Orion Hafner and Adriano Meligrana
- **Source**: https://arxiv.org/abs/2506.14062 (`arXiv:2506.14062v2`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, theorems, and corollaries in Section 3 and Appendices A–C of `arXiv:2506.14062v2` are formalized and verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 3.1 & Appendix A (`Model`, `InterLevel`)**: exact finite-precision normalized weight model (`FloatFormat`, `NormalizedWeight`, `PositiveBinaryFloat`, `ieee64FloatFormat`), base-$2^b$ lazy boundary refinement (`boundaryRefinementPMF`, `map_fst_boundaryRefinementPMF_true`, `tsum_steps_boundaryRefinementPMF_le_two`), exact inter-level rejection sampling (`interLevelPMF_toReal_apply`), slow-path overhead (`interLevelTracePMF_expected_boundary_entries_le`), and expected scanned-level and total work bounds (`interLevelRound_expected_scanned_levels_le`, `interLevelTracePMF_expected_work_le`).
- **Section 3.2 & Appendix A (`IntraLevel`)**: exact intra-level rejection sampling (`intraLevelPMF_toReal_apply_eq`, `intraLevelPMF_realVal_eq`), acceptance lower bound `> 1/4` (`one_fourth_lt_intraLevel_acc_prob`), `< 4` expected proposal iterations (`intraLevelTracePMF_expected_iterations_lt_four`), and slot-bijection invariance (`intraLevelItemPMF_apply_toReal`).
- **Section 3.3 & Appendix B (`ShiftPolicy`)**: safe, good, and strongly good shift predicates (`IsSafeShift`, `IsGoodShift`, `IsStronglyGoodShift`), coarse mass estimator (`coarseEstimator_le_tailNormalizedMass`, `tailNormalizedMass_lt_coarseEstimator_add`, `one_le_tailNormalizedMass`), downward-shift bounds (`sum_approxLevelWeight_downshift_le`, `totalApproxWeight_downshift_le`), five-rule global shift policy (`initShift_isSafe_and_isGood`, `levelOverflowShift_isSafe_and_isGood`, `globalOverflowShift_isSafe_and_isGood`, `deletion_preserves_safety`, `lazyIncreaseShift_isSafe_and_isStronglyGood`), `≤ 2b` modified-level summary bound (`card_approxLevelWeight_ne_of_safe_pair`, `card_approxLevelWeight_ne_eagerDecrease`), and efficient downward/upward summary repair (`repair_downward_shift`, `repair_upward_shift`).
- **Section 3.4 (`Amortization`, `DynamicSamplerState`, `DynamicUpdates`)**: geometric resizing potential analysis (`dynArrayStep_amortized_le`, `dynArrayRun_moves_le`), multi-level dynamic bucket tables with swap-and-pop updates (`DynamicBucketTable`), stateful `EBUSSampler` invariants and pre-sample lazy shift restoration (`prepareSample`, `prepareSample_summaryUpdates_le`), $b$-bit / $2b$-bit machine-word bounds (`approx_lt_two_pow_b`, `totalApprox_lt_two_pow_b`, `sigSum_lt_two_pow_two_mul_b`), incremental banded summary repair, amortized $O(1)$ update work (`applyWeightUpdates_totalWork_le`), dynamic $O(n)$ space (`applyWeightUpdates_space_le`), and $O(n)$ single-pass construction (`ofWeights`).
- **Section 3.5 (`CombinedSampler`, `MainGuarantee`)**: canonical floating-point binade and IEEE-754 bridges (`NormalizedWeight.isBinaryFloat`, `PositiveBinaryFloat.isFiniteBinaryFloat`, `existsUnique_positiveBinaryFloat_realVal_iff`, `existsUnique_normalizedWeight_realVal_iff`), combined two-stage EBUS exactness and $O(1)$ worst-case expected sampling work (`ebusSamplePMF_toReal_apply`, `ebusSampleTracePMF_expected_work_le`, `preSampleShift_guarantees`), and the master end-to-end theorems `ebus_main_guarantee` and `ieee64_ebus_main_guarantee`.
- **Appendix C (`BulkSampling`, `MainGuarantee`)**: exact multinomial/within-level bulk decomposition (`bulk_decomposition_sequence`, `bulk_decomposition_counts`, `bulk_decomposition_intraLevel_law`, `EBUSSampler.bulk_samplePMF_decomposition`), sequential binomial reduction (`sequential_binomial_multinomial`, `seqCondProb_levelWeightSimplex_eq`), and fixed-width `< 2b + N` integer representation bounds (`scaledSuffixWeight_lt_two_pow`, `ieee64_scaledSuffixWeight_lt`).

### Non-Theorem & External Implementation Boundaries

- Section 4 (`Experiments`) reports empirical Julia/C++/Rust numerical decay measurements and wall-clock benchmarks (Figures 1–3) outside the formal theorem inventory.
- In Appendix C, the remark pointing to the external Farach–Colton–Tsai (2015) sublinear binomial sampler for sampling from `W_ℓ / ∑_{r ≥ ℓ} W_r` is noted as an implementation option; the Lean formalization establishes the exact reduction to sequential binomials and proves that every conditional success parameter is an exact ratio of integers fitting strictly in `< 2b + N` bits (`< 2^2225 < 2^2226 < 2^(35 * 64)` for IEEE binary64).

## Formalization Notes

All theorem, lemma, and corollary statements in `lineno-lipics-v2021-sample-article.tex` (`arXiv:2506.14062v2`) hold as stated. Two intermediate assertions inside compiled proofs are false as written and are replaced in the formalization by verified proof arguments, accompanied by concrete IEEE-64 counterexamples under standard Lean axioms:

1. **Stopping condition in the proof of Lemma `lem:boundary-refinement`** (`lineno-lipics-v2021-sample-article.tex:1007–1021`, `arXiv:2506.14062v2`, Appendix A):
   - *Source proof assertion*: Taking the smallest integer `D ≥ 1` such that `M_ℓ B^D ∈ ℤ` (with `B = 2^b` and `M_ℓ = W_ℓ 2^G = SS_ℓ 2^{ℓ + G}`), line 1021 asserts that if all `D` digits agree, *"at that point the stopping condition `s ≥ 0` is triggered"*.
   - *Counterexample*: `Papers.arxiv_2506_14062.exists_min_terminating_digit_s_neg` ([`MainGuarantee.lean`](Papers/arxiv_2506_14062/MainGuarantee.lean)) exhibits an IEEE binary64 (`b = 64`) configuration with two items of significand `2^63` in level `ℓ = -128` at shift `G = 0`, giving `SS_ℓ = 2^64` and `M_ℓ = 2^(-64)`. Here `D = 1` satisfies `M_ℓ (2^64)^1 = 1 ∈ ℤ`, yet after `1` step `s_1 = 0 + (-128) + 64 = -64 < 0`, so `boundaryRefinementPMF` runs one more step (`D' = dyadicMinDigits 64 (-128) = 2`).
   - *Formalized proof (`InterLevel.lean`)*: Using `D' = ProbabilityTheory.dyadicMinDigits b (G + ℓ)` (the least `D' ≥ 1` with `0 ≤ G + ℓ + D' b`, matching `while true` with `if ... or s ≥ 0` in `alg:inter-level`) ensures both `0 ≤ G + ℓ + D' b` and `M_ℓ B^{D'} ∈ ℤ`, proving `lem:boundary-refinement` unconditionally (`toReal_map_fst_boundaryRefinementPMF_true`, `tsum_steps_boundaryRefinementPMF_le_two`).

2. **Post-insertion safety of `H = max {G, G'}` in the proof of Theorem `thm:max-updated-levels`** (`lineno-lipics-v2021-sample-article.tex:844`, `arXiv:2506.14062v2`, Section 3.3):
   - *Source proof assertion*: For a policy shift change from `G` to `G'` with `H = max {G, G'}`, line 844 asserts: *"Because the shift change occurs according to the policy, both the old and new shift are safe by Theorem 3.5 (`thm:global-shift-adjustments`). In particular, `H` is safe, so `A(H) < 2^b`."*
   - *Counterexample*: `Papers.arxiv_2506_14062.exists_eagerDecrease_old_shift_post_insertion_unsafe` ([`MainGuarantee.lean`](Papers/arxiv_2506_14062/MainGuarantee.lean)) exhibits an IEEE binary64 single-item insertion under `ieee64ShiftSchedule` (`eMin = -1137`, `b = 64`) starting with one item of significand `2^63` at level `ℓ = -63` and safe pre-update shift `G = 63` (`A_old(63) = 2^63 + 1 < 2^64`). Inserting a second identical item triggers Rule 2 to shift down to `G' = 47 < G`, so `H = max G G' = 63`, where `A_new(63) = 2^64 + 1 ≥ 2^64` (`¬ IsSafeShift _ weights_new (max G G')`).
   - *Formalized proof (`ShiftPolicy.lean`, `DynamicUpdates.lean`)*: Fixed-weight safe shift transitions (such as Rule 5 lazy increases) follow from `card_approxLevelWeight_ne_of_safe_pair` (`ShiftPolicy.lean`), while insertion-triggered eager downward shifts (`G' ≤ G`) are proved in `card_approxLevelWeight_ne_eagerDecrease` (`ShiftPolicy.lean`, executed incrementally in `DynamicUpdates.lean`) directly from pre-update safety of `G` on `W_old`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2506.14062.lean` | Root entry point re-exporting all 10 submodules |
| [`Model.lean`](Papers/arxiv_2506_14062/Model.lean) | `FloatFormat`, `NormalizedWeight`, `PositiveBinaryFloat`, summaries, thresholds, `ShiftSchedule` |
| [`IntraLevel.lean`](Papers/arxiv_2506_14062/IntraLevel.lean) | Exact intra-level rejection sampling, `< 4` runtime bound, slot-array bridge |
| [`InterLevel.lean`](Papers/arxiv_2506_14062/InterLevel.lean) | Boundary refinement, exact inter-level sampling, slow-path overhead, work bounds |
| [`ShiftPolicy.lean`](Papers/arxiv_2506_14062/ShiftPolicy.lean) | Coarse estimator, downshift bounds, global-shift policy, `2b` bound, summary repair |
| [`Amortization.lean`](Papers/arxiv_2506_14062/Amortization.lean) | Geometric resizing potential analysis and `DynamicBucketTable` construction/updates |
| [`BulkSampling.lean`](Papers/arxiv_2506_14062/BulkSampling.lean) | Bulk multinomial decomposition, sequential binomial reduction, `< 2b + N` bit bounds |
| [`CombinedSampler.lean`](Papers/arxiv_2506_14062/CombinedSampler.lean) | Binade & IEEE-754 bridges, two-stage EBUS exactness, coupled trace work, pre-sample restoration |
| [`DynamicSamplerState.lean`](Papers/arxiv_2506_14062/DynamicSamplerState.lean) | `DynamicBucketTable` bounded-capacity/weight invariants, stateful `EBUSSampler`, slot equivalences, word bounds, `prepareSample` |
| [`DynamicUpdates.lean`](Papers/arxiv_2506_14062/DynamicUpdates.lean) | Incremental banded updates, `updateWeight`, `applyWeightUpdates`, and single-pass `ofWeights` |
| [`MainGuarantee.lean`](Papers/arxiv_2506_14062/MainGuarantee.lean) | Master `ebus_main_guarantee`, `ieee64_ebus_main_guarantee`, bulk bridge, IEEE-64 witnesses |

Reusable domain prerequisites in `PaperLib/`:

- `PaperLib.Probability.MonteCarlo.DiscreteRejection.Basic`
- `PaperLib.Probability.MonteCarlo.DiscreteRejection.GeometricCost`
- `PaperLib.Probability.Distributions.MultinomialSequential`
- `PaperLib.NumericalAnalysis.FloatingPoint.Binade`
- `PaperLib.NumericalAnalysis.FloatingPoint.IEEEFormat`

## Verification

```bash
lake build
lake exe runLinter --no-build
```
