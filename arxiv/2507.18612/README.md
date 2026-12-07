# Approximate SMT Counting Beyond Discrete Domains (`arXiv:2507.18612`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *"Approximate SMT Counting Beyond Discrete Domains"* by Arijit Shaw and Kuldeep S. Meel (`arXiv:2507.18612`), formalizing the projected model counting problem for hybrid SMT formulas (`Definition 1`), the `pact` algorithm and subroutines (`Algorithms 1–3`), all three pairwise independent bitvector hash families (`ℋ_xor`, `ℋ_shift`, `ℋ_prime`), and the main correctness and query-complexity guarantee (`Theorem 1`), together with concrete `QF_BVLRA` witnesses.

## Source & Attribution

- **Title**: *Approximate SMT Counting Beyond Discrete Domains*
- **Author(s)**: Arijit Shaw, Kuldeep S. Meel
- **Copyright**: Copyright © 2025 Arijit Shaw, Kuldeep S. Meel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18612 (`arXiv:2507.18612v2`); DOI: https://doi.org/10.1109/DAC63849.2025.11133351
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations reside inside `namespace Papers.arxiv_2507_18612` and are exported via `Papers/arxiv_2507_18612.lean`.

| Paper item | Source location (`arXiv:2507.18612`) | Lean declaration (`Papers.arxiv_2507_18612.*`) |
| --- | --- | --- |
| Definition 1 ($\mathsf{Count}\mathcal{T}_{\downarrow \mathcal{P}}(F, S)$) | `main.tex:371-374` | `HybridFormula`, `HybridFormula.projectedSol`, `HybridFormula.projectedCount` (`Defs.lean`) |
| Algorithm 3 (`GetConstants`) | `main.tex:463-475` | `pactPivot`, `pactThresh`, `pactThreshNat`, `pactIters`, `pactInitEll`, `getConstants` (`Defs.lean`) |
| Prime range size $p > 2^\ell$ | `main.tex:432`, `main.tex:495` | `smallestPrimeGtPow`, `hashRangeCard`, `outerRangeCard` (`Defs.lean`) |
| Bitvector slicing | `main.tex:503-508` | `numSlices`, `sliceBitVec`, `sliceProjAssign`, `sliceProjAssign_injective` (`HashFamilies.lean`) |
| Multiply-mod-prime ($\mathcal{H}_{\mathrm{prime}}$) | `main.tex:481-482` | `mulModPrimeHash`, `isPairwiseIndependentHash_mulModPrime` (`HashFamilies.lean`) |
| Multiply-shift ($\mathcal{H}_{\mathrm{shift}}$, Dietzfelbinger 1996) | `main.tex:484-485` | `mulShiftHash`, `isPairwiseIndependentHash_mulShiftHash` (`HashFamilies.lean`) |
| Bitwise XOR ($\mathcal{H}_{\mathrm{xor}}$) | `main.tex:487-488` | `xorHash`, `isPairwiseIndependentHash_xorHash` (`HashFamilies.lean`) |
| Cartesian product of hash families | `main.tex:499-500` | `isPairwiseIndependentHash_prod`, `isPairwiseIndependentHash_pi`, `isPairwiseIndependentHash_singleHashEval` (`HashFamilies.lean`) |
| `SaturatingCounter` & `NextIndex` (galloping search) | `main.tex:509-512` | `SMTOracle`, `saturatingCounter`, `saturatingCounter_result`, `saturatingCounter_calls_le`, `gallopingSearch`, `gallopingSearch_spec`, `gallopingSearch_calls_le` (`Algorithm.lean`) |
| Algorithm 2 (`FixLastHash`, repaired & literal) | `main.tex:436`, `main.tex:442-461` | `fixLastHash`, `fixLastHash_spec`, `fixLastHash_calls_le`, `fixLastHashLiteralShift` (`Algorithm.lean`) |
| Algorithm 1 (`pact`) & exact query bound | `main.tex:398-425` | `pactSingleIter`, `pactRun`, `pactDist`, `pactRun_calls_le` (`Algorithm.lean`) |
| Single-iteration failure probability bounds | `main.tex:428`, `main.tex:521-524` | `dens_levelCell_le` (`Ladder.lean`); `singleIter_fail_prob_xor` ($\le 9/25$), `singleIter_fail_prob_shift` ($\le 189/500$), `singleIter_fail_prob_prime` ($\le 189/500$) (`Analysis.lean`) |
| Median amplification | `main.tex:423`, `main.tex:428` | `findMedian`, `mem_Icc_findMedian_of_card_bad_lt`, `prob_card_bad_ge_half_le`, `median_fail_prob_le_delta` (`Probability.lean`) |
| **Theorem 1** ($(\varepsilon, \delta)$ guarantee & SMT call complexity) | `main.tex:521-524` | `pact_approx_guarantee`, `pact_query_complexity_bigO`, `theorem_1` (`MainTheorem.lean`) |
| Concrete `QF_BVLRA` syntax, non-vacuity witness & concrete counterexample | `main.tex:374`, `main.tex:442-461` | `BVLRAFormula`, `concreteBVLRA`, `concreteBVLRAOracle`, `pact_nonvacuity_witness`, `literal_fixLastHash_counterexample_concrete` (`MainTheorem.lean`) |

## Module Structure

- `Papers/arxiv_2507_18612/Defs.lean`: Hybrid SMT formula carrier (`HybridFormula`), projected solution count (`Definition 1`), multiplicative `(1 + ε)`-approximation (`IsApproxCount`), and `GetConstants` (`Algorithm 3`) parameters with explicit prime range sizes `smallestPrimeGtPow` (`2, 3, 5, 11, 17` for `ℓ = 0, 1, 2, 3, 4`).
- `Papers/arxiv_2507_18612/HashFamilies.lean`: Bitvector slicing (`sliceBitVec`, `sliceProjAssign`), Cartesian product combinators, and exact `IsPairwiseIndependentHash` proofs for all three hash families (`ℋ_prime`, `ℋ_xor`, and Dietzfelbinger's offset-inclusive `ℋ_shift`).
- `Papers/arxiv_2507_18612/Probability.lean`: One-sided Cantelli and shifted two-sided Markov tail bounds for pairwise independent hash cells, the median estimator `findMedian`, and exact Bernoulli MGF confidence amplification (`(4 p (1 - p))^{t/2}`).
- `Papers/arxiv_2507_18612/Algorithm.lean`: Blocking-clause `SaturatingCounter`, galloping + binary search `NextIndex`, repaired and literal `FixLastHash`, the full `pact` algorithm (`pactSingleIter`, `pactRun`, `pactDist`), and deterministic worst-case SMT oracle call bounds (`pactRun_calls_le`).
- `Papers/arxiv_2507_18612/Ladder.lean`: Exact marginal pairwise independence on `IterSeed`, the merged-level ladder event inclusion (`singleIter_fail_subset_ladder`), target level existence (`exists_target_level`), real-valued Cantelli / shifted Markov bounds, and the probabilistic counterexample to literal Algorithm 2 (`fixLastHashLiteralShift_fails_high_prob`).
- `Papers/arxiv_2507_18612/Analysis.lean`: Verified rational interval-arithmetic certificates proving single-iteration failure bounds `≤ 9 / 25` (`ℋ_xor`, 7 boxes) and `≤ 189 / 500` (`ℋ_shift`, 24 boxes; `ℋ_prime`, 51 boxes).
- `Papers/arxiv_2507_18612/MainTheorem.lean`: Theorem 1 (`pact_approx_guarantee`, `pact_query_complexity_bigO`, `theorem_1`), concrete syntactic `QF_BVLRA` formulas (`BVLRAFormula`), non-vacuity witness (`pact_nonvacuity_witness`), and concrete counterexample (`literal_fixLastHash_counterexample_concrete`).
- `Papers/arxiv_2507_18612.lean`: Root export module for `Papers.arxiv_2507_18612`.

## Upstream Dependencies Reused

This formalization builds directly on `Mathlib` and `CslibFrontier`:

- `Cslib.Probability.IsPairwiseIndependentHash` (`CslibFrontier.Probability.PairwiseIndependentHash`): canonical pairwise independent hash family predicate.
- `Cslib.Probability.affineHash`, `Cslib.Probability.isPairwiseIndependentHash_affineHash` (`CslibFrontier.Probability.PairwiseIndependentHash.Affine`): used to prove pairwise independence of `ℋ_prime`.
- `Cslib.BitString.LinearHash.affineHash`, `Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash` (`CslibFrontier.Probability.BitString.AffineHash`): used to prove pairwise independence of `ℋ_xor`.
- `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal`, `Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl` (`CslibFrontier.Probability.Product`, `PMF.Uniform`, `PMF.Event`): product distributions and uniform event probabilities for `pactDist` and median amplification.
- `Finset.dens` (`CslibFrontier.Foundations.Data.Finset.Density`): finite uniform probability density for pairwise independent hash analysis.

## Formalization Notes

During formalization of `arXiv:2507.18612`, we observed two concrete discrepancies in the pseudocode of **Algorithm 2** (`FixLastHash`, `main.tex:442-461`) relative to the accompanying prose (`main.tex:435-436`) and Theorem 1 (`main.tex:521-524`), both cleanly repairable:

1. **Return value upon normal `while` loop exit (`main.tex:459`)**: In Algorithm 2 (`main.tex:449-459`), when `SaturatingCounter` returns `c ≠ ⊤` for every tested value down to `ℓ = 1`, the loop terminates normally and line 459 executes `return ⊥` instead of returning the last valid `(C, H)`. We formalize this literal pseudocode for `ℋ_shift` as `Papers.arxiv_2507_18612.fixLastHashLiteralShift` and prove in `Papers.arxiv_2507_18612.fixLastHashLiteralShift_fails_high_prob` that for any formula with `|Sol(F)_{↓ S}| = 61 = ⌈thresh(1)⌉` at `ε = 1`, `C[1] < 61` (so `FixLastHash` is invoked at `i = 1`) **and** literal Algorithm 2 returns `⊥` with probability strictly greater than `9 / 10`. This is instantiated on a concrete hybrid `QF_BVLRA` formula with uncountable continuous fibers in `Papers.arxiv_2507_18612.literal_fixLastHash_counterexample_concrete`. Returning `(C, H)` on loop exit resolves this issue.
2. **Sub-level partition halving (`main.tex:450` vs. prose `main.tex:436`)**: Line 450 updates the exponent via `ℓ ← ⌊ℓ / 2⌋` (`4 → 2 → 1`, taking square roots of the partition count `16 → 4 → 2` for `ℋ_shift` and `17 → 5 → 3` for `ℋ_prime`), whereas the text (`main.tex:436`) specifies halving the number of partitions (`k ↦ k / 2`). Stepping `ℓ ← ℓ - 1` (`4 → 3 → 2 → 1` giving `[16, 8, 4, 2]` for `ℋ_shift`, and `4 → 3 → 2 → 1 → 0` giving `[17, 11, 5, 3, 2]` for `ℋ_prime`) matches the prose and guarantees adjacent partition ratios `≤ 2.2`, which is needed so that the single-iteration failure probability stays below `0.378` (matching `iters = ⌈23 log₂(3/δ)⌉` from Algorithm 3). Our repaired `Papers.arxiv_2507_18612.fixLastHash` implements both repairs and yields the full unconditional proof of Theorem 1 for all three hash families.

Additionally, we align minor notational conventions in the pseudocode with the surrounding text: `P` in `main.tex:415` is the projection set `S`; the second `H_{[i]}` in `main.tex:434` corresponds to `H_{[i-1]}` as in `main.tex:416`; `H_{[i]}` denotes the first `i` hash constraints (`H_{[0]} = ⊤`, consistent with `C[0]` and `C[i-1]` in `main.tex:406-416`, rather than the off-by-one `h_0 × ... × h_i` at `main.tex:500`); and the complexity parameter `|S|` in `main.tex:512` and `main.tex:523` denotes the total bit-width `totalBitWidth w = ∑_{v ∈ S} w(v)` of the discrete bitvector projection variables.
