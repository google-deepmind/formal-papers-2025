# Blocked Bloom Filters with Choices (`arXiv:2501.18977`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, and analytical
results of *Blocked Bloom Filters with Choices* (`arXiv:2501.18977`, LIPIcs SEA 2025.25), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2501_18977`.

## Source & Attribution

- **Title**: *Blocked Bloom Filters with Choices*
- **Author(s)**: Johanna Elena Schmitz, Jens Zentgraf, Sven Rahmann
- **Copyright**: Copyright © 2025 Johanna Elena Schmitz, Jens Zentgraf, Sven Rahmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.18977 (`arXiv:2501.18977`); DOI: https://doi.org/10.4230/LIPIcs.SEA.2025.25
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

This formalization covers all mathematical definitions, data-structure invariants, algorithms,
equations, and analytical claims in `main.tex` (`arXiv:2501.18977`,
Sections 1–4 and Appendices A–C). Empirical workstation throughput benchmarks, empirical FPR
curves, and genomic FASTA dataset statistics (Sections 4.1–4.3 and Appendices C–D) are
experimental measurements outside formal proof scope.

- **`Papers/arxiv_2501_18977.lean`**: Top-level umbrella re-exporting all five modules.
- **`Papers/arxiv_2501_18977/Defs.lean`**: Core data structures and definitions for Standard
  Bloom filters (`BloomConfig`, `BloomState`, `bloomInsert`, `bloomContains`), Blocked Bloom and
  BlowChoc filters (`BlowChocConfig`, `BlowChocState`, `blowChocInsert`, `blowChocContains`,
  `blockedBloomInsert`, `blockedBloomContains`), block insertion metrics (`totalBitsAfter`,
  `newBitsCount`), cost functions (`mixedCostGen`, `mixedCost`, `lookaheadCost`, `expCost`,
  `goldenExpCost`), analytical load/FPR formulas (`overloadFPR`, `maxAllowedLoad`,
  `exactMaxAllowedLoad`), Appendix B distinct bit-address selection (`distinctInsertStep`,
  `distinctBitAux`, `distinctBitList`, `distinctBitFin`, `distinctBitSet`), parallel sub-array
  partitioning (`ParallelBlowChocConfig`, `ParallelBlowChocState`), and Section 3.4 hash
  functions (`linearHash`, `pow2Hash`, `xorShiftMix`, `evenHash`).
- **`Papers/arxiv_2501_18977/FilterCorrectness.lean`**: Block-cardinality identities
  (`totalBitsAfter_eq_card_add_newBitsCount`, `newBitsCount_eq_totalBitsAfter_sub`), zero false
  negatives (`bloomContains_foldl_of_mem`, `blowChocContains_foldl_of_mem`), single-block update
  locality (`blowChocInsert_locality`), exact bit-growth accounting
  (`totalSetBits_blowChocInsert_eq`), `c = 1` equivalence with Blocked Bloom filters
  (`blowChocInsert_one_eq_blockedBloomInsert`), `Cslib.DataStructure.ApproximateMembership`
  zero-false-negative trace correctness without capacity caps (`blowChocRun_noFalseNegatives`),
  lock-free parallel sub-array commutativity and flattening equivalence
  (`parallelBlowChocInsert_comm_of_ne_subarray`, `parallelBlowChocInsert_flatten`), and
  bijectivity/uniformity of the Section 3.4 hash functions (`mulModPow2_bijective`,
  `pow2Hash_uniform_pushforward`, `xorShiftMix_involutive`, `xorShiftMix_bijective`,
  `evenHashMix_bijective`).
- **`Papers/arxiv_2501_18977/BloomAnalysis.lean`**: Exact Standard Bloom query FPR
  (`bloomRandomQueryFPR`), Eq. (1) unset-bit probability and exponential bound
  (`bloomBitUnsetProb`, `bloomBitUnsetProb_le_exp`), optimal size `m = nk / ln 2` and overhead
  `1.442 < 1 / ln 2 < 1.443` (`bloomOptimalSize_iff`, `bloomOverhead_approx`), Eq. (2)
  overloading FPR derivation, smoothness, strict monotonicity, and 10% overload example
  (`overloadFPR_from_optimal_size`, `overloadFPR_strictMono`, `overloadFPR_contDiff`,
  `overloadFPR_ten_percent_example`), exact Blocked Bloom FPR average and Jensen's inequality
  for heterogeneous block loads (`blockedBloomRandomQueryFPR`, `blockedBloom_jensen_bitLoad`,
  `blockedBloom_jensen_bitLoad_strict`), sharp convexity threshold for Eq. (2)
  (`overloadFPR_convexOn_Ioc`), bit-collision FPR penalty and exact birthday-paradox collision
  probability (`bitCollision_increases_fpr`, `randomBitSet_collision_prob`,
  `birthday_512_10_approx`), multi-choice FPR and maximum allowed block-load analysis
  (`multiChoiceFPR_two`, `multiChoiceFPR_le_mul`, `multiChoiceFPR_ge_sub_sq`,
  `blowChocConditionalFPR`, `maxAllowedLoad_iff`, `exactMaxAllowedLoad_iff`,
  `maxAllowedLoad_strictAnti_c`, `maxAllowedLoad_strictMono_k`, `maxAllowedLoad_tendsto_half`,
  `maxAllowedLoad_paper_examples`), short-circuit lookup bit-examination expectations at load
  `1 / 2` (`expected_examinedBits_iid`, `expected_examinedBits_half`,
  `expected_examinedBits_unsuccessful_half`), and a non-degenerate intended-domain witness
  (`blowChoc_nondegenerate_witness`).
- **`Papers/arxiv_2501_18977/CostFunctions.lean`**: Algebraic identity and target-load
  calibration for `mixedCost` (`mixedCostGen_512_eq_mixedCost`, `mixedCost_at_half_load`),
  explicit formula and domination for `lookaheadCost` (`lookaheadCost_explicit`,
  `mixedCost_one_lt_lookaheadCost`), quarter-load calibration, strict monotonicity, strict
  convexity, and exponentially increasing marginal load penalty for `expCost`
  (`expCost_at_quarter_load`, `expCost_strictConvexOn_j`, `expCost_marginal_strictMono`),
  golden-ratio evaluation (`goldenRatio_approx`, `goldenExpCost_at_half_load`), and Pareto
  block-choice dominance (`expCost_chooseMinCostBlock_zero_of_dominated`).
- **`Papers/arxiv_2501_18977/DistinctBits.lean`**: Complete verification of the Appendix B
  dynamic insertion-sort distinct bit-address algorithm, including strict ascending order
  (`distinctInsertStep_pairwise_lt`, `distinctBitList_pairwise_lt`), occupied-slot offset
  identity (`distinctInsertStep_offset`), explicit bijection with injective `k`-tuples
  (`distinctBitEquiv`), exact `k!`-to-1 fiber cardinality (`distinctBitSet_fiber_card`), exact
  uniformity over all `choose B k` subsets of size `k` (`distinctBitSet_uniform_pushforward`),
  exact local FPR `choose j k / choose B k` (`distinctBitSet_subset_prob`), strict dominance
  over random bit selection for `2 ≤ k ≤ B` and `1 ≤ j < B` (`distinctFPR_le_randomFPR`,
  `distinctFPR_lt_randomFPR`), and the Figure 6 worked example (`fig_distinct_example`).

## Source-to-Lean Map

| Source section / item (`main.tex`) | Lean declarations (`Papers.arxiv_2501_18977.*`) |
| :--- | :--- |
| §1, §2.1 Bloom filter & zero false negatives (`L96, L196-198`) | `BloomConfig`, `BloomState`, `bloomInsert`, `bloomContains`, `bloomContains_foldl_of_mem` |
| §2.1 Query FPR `p₁^k` & Eq. (1) `eq:bloom:p0` (`L199-208`) | `bloomRandomQueryFPR`, `bloomBitUnsetProb`, `bloomBitUnsetProb_le_exp`, `bloomOptimalSize_iff`, `bloomOverhead_approx` |
| §2.1 Eq. (2) `eq:bloom:eps` & 10% overload (`L217-223`) | `overloadFPR`, `overloadFPR_from_optimal_size`, `overloadFPR_strictMono`, `overloadFPR_contDiff`, `overloadFPR_ten_percent_example` |
| §2.2 Blocked Bloom & Jensen's inequality (`L232-239`) | `blockedBloomInsert`, `blockedBloomRandomQueryFPR`, `blockedBloom_jensen_bitLoad`, `blockedBloom_jensen_bitLoad_strict`, `overloadFPR_convexOn_Ioc` |
| §2.2, Fig. 3B Bit collisions & birthday paradox (`L242, L302-303`) | `bitCollision_increases_fpr`, `randomBitSet_collision_prob`, `birthday_512_10_approx` |
| §3.1 BlowChoc operations, locality & `c = 1` (`L272-295, L323, L367`) | `BlowChocConfig`, `BlowChocState`, `blowChocInsert`, `blowChocContains`, `blowChocContains_foldl_of_mem`, `blowChocInsert_locality`, `blowChocInsert_one_eq_blockedBloomInsert`, `blowChocRun_noFalseNegatives` |
| §3.1, Fig. 3A, App. C Multi-choice FPR & max block load (`L278, L301, L308-310, L701-703`) | `multiChoiceFPR_two`, `multiChoiceFPR_le_mul`, `multiChoiceFPR_ge_sub_sq`, `blowChocConditionalFPR`, `maxAllowedLoad_iff`, `exactMaxAllowedLoad_iff`, `maxAllowedLoad_strictAnti_c`, `maxAllowedLoad_strictMono_k`, `maxAllowedLoad_tendsto_half`, `maxAllowedLoad_paper_examples` |
| §3.2, App. A Block metrics & Eqs. (4)–(7) cost functions (`L326-338, L612-644`) | `totalBitsAfter_eq_card_add_newBitsCount`, `newBitsCount_eq_totalBitsAfter_sub`, `mixedCostGen_512_eq_mixedCost`, `mixedCost_at_half_load`, `lookaheadCost_explicit`, `mixedCost_one_lt_lookaheadCost`, `expCost_at_quarter_load`, `expCost_strictConvexOn_j`, `expCost_marginal_strictMono`, `goldenExpCost_at_half_load` |
| §3.3, App. B, Fig. 6 Distinct bit selection (`L357-360, L648-676, L719`) | `distinctInsertStep_pairwise_lt`, `distinctInsertStep_offset`, `distinctBitEquiv`, `distinctBitSet_uniform_pushforward`, `distinctBitSet_subset_prob`, `distinctFPR_lt_randomFPR`, `fig_distinct_example` |
| §3.4 Parallel sub-arrays & hash functions (`L382-397`) | `parallelBlowChocInsert_comm_of_ne_subarray`, `parallelBlowChocInsert_flatten`, `mulModPow2_bijective`, `pow2Hash_uniform_pushforward`, `xorShiftMix_involutive`, `xorShiftMix_bijective`, `evenHashMix_bijective` |
| §4.2 Unsuccessful lookup bit examinations (`L520-522`) | `examinedBits`, `expected_examinedBits_iid`, `expected_examinedBits_half`, `expected_examinedBits_unsuccessful_half` |

## Upstream Declarations Reused

- **`Cslib`**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.uniformOfFinset`,
  `Cslib.Probability.PMF.uniformOfFintype_map_equiv`.
- **`CslibFrontier`**: `Cslib.DataStructure.ApproximateMembership.{Op, Result, Label, stepSet, activeSetFrom, NoFalseNegatives}`,
  `Cslib.DataStructure.TranscriptMatches`, `Cslib.Probability.PMF.{iid, pi, iid_uniformOfFintype, pi_uniformOfFintype, iid_uniformOfFintype_injective, uniformOfFintype_map_apply, toOuterMeasure_apply_toReal, toOuterMeasure_toReal_add_compl, toOuterMeasure_uniformOfFinset}`,
  and `Real.one_sub_pow_le_exp`.
- **`Mathlib`**: `Real.goldenRatio`, `Real.goldenRatio_sq`, `Real.log_two_gt_d9`,
  `Real.log_two_lt_d9`, `convexOn_pow`, `strictConvexOn_pow`, `ConvexOn.map_sum_le`,
  `StrictConvexOn.map_sum_lt`, `convexOn_of_hasDerivWithinAt2_nonneg`, `HasDerivAt.const_rpow`,
  and `Finset.powersetCard`.

## Formalization Notes

Three minor statement discrepancies in `main.tex`
(`arXiv:2501.18977`) were identified and resolved with explicit witness theorems under standard
Lean axioms:

1. **Convexity domain for Jensen's inequality on Eq. (2) (`main.tex:239`)**: Section 2.2 cites
   Eq. (2) (`ε(γ, k) = (1 - 2^(-γ))^k`) together with Jensen's inequality to explain why
   heterogeneous block loads increase the average FPR. As a function of **block bit-load**
   `p ∈ [0, 1]`, the local FPR `p ↦ p^k` is unconditionally convex for all `k` and strictly convex
   for `k ≥ 2` (`blockedBloom_jensen_bitLoad`, `blockedBloom_jensen_bitLoad_strict`). As a
   function of the **overloading factor** `γ > 0`, however, the second derivative
   `hasDerivAt_deriv_overloadFPR` shows that `γ ↦ (1 - 2^(-γ))^k` is convex on `(0, log₂ k]`
   (`overloadFPR_convexOn_Ioc`, which contains `γ = 1` for `k ≥ 3`) and reverses convexity above
   `log₂ k` (and everywhere for `k = 1`). Concrete counterexamples are proved in
   `overloadFPR_concave_counterexample_k1` (`k = 1`) and
   `overloadFPR_concave_counterexample_k2` (`k = 2`, `γ₁ = 1, γ₂ = 3`).
2. **Sign of exponents in the bit-collision FPR remark (`main.tex:242`)**: Section 2.2 states
   that querying `k' < k` distinct bits increases the FPR "from `p₁^(-k)` to `p₁^(-k')`". For
   `0 < p₁ < 1` and `k' < k`, the true FPR increases from `p₁^k` to `p₁^k'`
   (`bitCollision_increases_fpr`), whereas the negative powers satisfy `1 < p₁^(-k') < p₁^(-k)`
   (`bitCollision_neg_exponent_discrepancy`).
3. **Relative size vs. overloading factor (`main.tex:466`)**: Section 4.1 writes that
   overloading by a factor `γ > 1` is equivalent to sizing the filter too small by a factor
   `ρ := 1 / (1 + γ)`. Under the paper's overloading factor convention from Section 2.1
   (`main.tex:217,222`, where `γ n` keys are inserted and 10% overload is `γ = 1.1`), the
   corresponding relative size is `ρ = 1 / γ` (`overload_relative_size_eq`), whereas
   `1 / (1 + γ)` corresponds to overloading by a *fraction* `γ` (`(1 + γ) n` keys). The
   separation `1 / (1 + γ) < 1 / γ` (and `1 / (1 + 1.1) ≠ 1 / 1.1`) is proved in
   `overload_relative_size_ne_one_div_one_add`.
