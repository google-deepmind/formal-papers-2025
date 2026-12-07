# Thinning to Improve Two-Sample Discrepancy (`arXiv:2506.20932`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gleb Smirnov and Roman Vershynin, *Thinning to improve two-sample discrepancy* (`arXiv:2506.20932`). All results in this formalization are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms, no unproved conjecture hypotheses, and no `sorry`s.

## Source & Attribution

- **Title**: *Thinning to Improve Two‐Sample Discrepancy*
- **Author(s)**: Gleb Smirnov, Roman Vershynin
- **Copyright**: Copyright © 2026 Gleb Smirnov, Roman Vershynin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.20932v2 (`arXiv:2506.20932v2`, 2025–2026); DOI: https://doi.org/10.1002/rsa.70049; *Random Structures & Algorithms* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview & Scope

For two independent i.i.d. samples $X_1, \dots, X_n$ and $Y_1, \dots, Y_n$ drawn from an arbitrary Borel probability distribution $\mu$ on $\mathbb{R}^d$, Smirnov and Vershynin construct a distribution-free randomized online thinning algorithm that discards at most $C n / T$ points in expectation and reduces the expected axis-aligned half-infinite box discrepancy $D_{n,n}$ to at most $T \log_2^{2d} n$ for any $1 \le T \le \sqrt{n}$.

This formalization covers all definitions, intermediate lemmas, footnotes, remarks, propositions, and theorems in `main.tex` (`arXiv:2506.20932v2`), including:

- **Theorem 1** (Two-sample discrepancy) with explicit absolute constant `twoSampleDiscrepancyConst = 512`.
- **Proposition 1** (Sign discrepancy) on online Rademacher stream sign discrepancy for arbitrary Borel probability laws on $\mathbb{R}^d$, with explicit constant `streamDiscrepancyConst = 66`, together with the stronger deterministic dyadic-box bound from the **Dyadic boxes** remark in Section 1.
- **Footnote 1 & Eq. (1.1)** extending both Theorem 1 and Proposition 1 via $2^d$ inclusion-exclusion to all finite axis-aligned boxes $B = [a_1, b_1] \times \cdots \times [a_d, b_d]$, together with a 1D sharpness witness showing the $2^d$ transfer factor is tight.
- **Section 2 reduction to uniform marginals**, including Rüschendorf's randomized probability integral transform (promoted as the reusable `PaperLib.Probability.Cdf.IntegralTransform` leaf), Gaussian mixture perturbation, **Lemma 1** (monotone sign-discrepancy comparison under the coordinate integral transform), and **Lemma 2** (lossless reduction from arbitrary Borel distributions to uniform marginals).
- **Section 3 cube-walk vector thinning**, including **Lemma 3** (cube exit probability bound) and **Proposition 2** (online $\ell^1/\ell^\infty$ vector thinning) with its random-vector Fubini corollary.
- **Section 4 online vector balancing**, including **Lemma 4** (expected maximum of geometric-tail variables) and **Proposition 3** (online vector balancing bound, Eq. (4.1)) via countable-round parallel cube-walk thinning on `Measure.infinitePi`.
- **Section 5 direct Chernoff proof** of binomial slice occupancy concentration.
- **Non-vacuity & sharpness theorems**: intended-domain witnesses in every module (including an atomic mixture law $\mu\{0\} \neq 0$ in the active regime $d = 2, n = 2^{20}, T = 300$ for Theorem 1), a sharpness counterexample showing that breaking independence between samples and Rademacher signs forces $\Omega(n)$ discrepancy, and a 1D sharpness witness for the $2^d$ finite-box transfer bound.

Informal commentary remarks in Section 1 (*Time and memory cost*, asymptotic complexity $O(n \log_2^d n)$, and *Open question* on optimality of $O(\log^{2d} n)$) make no formal theorem claim and are noted for context only.

## Module Map

| Module | Paper Section | Key Declarations |
|---|---|---|
| `PaperLib.Probability.Cdf.IntegralTransform` | §2 prerequisite | `ProbabilityTheory.cdfIntegralTransform`, `ProbabilityTheory.hasLaw_cdfIntegralTransform`, `ProbabilityTheory.ae_forall_le_iff_cdfIntegralTransform_le` |
| `Papers.arxiv_2506_20932.DyadicSlices` | §3 Steps 1–4, §5 | `dyadicInterval`, `dyadicBox`, `dyadicBoxIndicatorVec`, `norm_toLp_dyadicBoxIndicatorVec_le`, `latticeBox`, `exists_finset_dyadicInterval_partition`, `abs_sum_mul_indicator_latticeBox_le`, `unitSlice`, `maxSlicePointCount`, `exists_latticeBox_approx_bound`, `prob_slicePointCount_ge_le`, `prob_maxSlicePointCount_gt_le`, `integral_maxSlicePointCount_le` |
| `Papers.arxiv_2506_20932.UniformReduction` | §1 carriers, §2 | `sampleSetDiscrepancy`, `twoSampleDiscrepancy`, `thinnedTwoSampleDiscrepancy`, `signDiscrepancyAt`, `maxSignDiscrepancy`, `thinnedMaxSignDiscrepancy`, `starDiscrepancy`, `twoSampleDiscrepancy_le_add_starDiscrepancy`, `IsRetainedOnlineStreamRule`, `coordIntegralTransform`, `gaussianMixturePerturb`, `maxSignDiscrepancy_le_coordIntegralTransform_of_strictMono`, `stream_discrepancy_all_of_uniformMarginals`, `exists_coupled_rademacher_linear_signDiscrepancy` |
| `Papers.arxiv_2506_20932.CubeThinning` | §3 | `inCenteredCube`, `cubeUniformMeasure`, `prob_abs_add_gt_half_eq`, `prob_linf_add_gt_half_le`, `cubeThinningKeep`, `isRetainedOnlineStreamRule_cubeThinningKeep`, `norm_toLp_runningSum_cubeThinningKeep_le`, `cubeStepInvolution`, `measurePreserving_cubeStepInvolution`, `exists_online_l1_vector_thinning`, `integral_discards_cubeThinningKeep_random_le` |
| `Papers.arxiv_2506_20932.VectorBalancing` | §4 | `integral_sup_nat_le_of_geom_tail`, `evalOnlineSign`, `IsOnlineSignRule`, `maxPrefixLinfNorm`, `maxL1Norm`, `exists_online_vector_balancing_of_le`, `exists_online_vector_balancing`, `vector_balancing_bound_le_log_card` |
| `Papers.arxiv_2506_20932.StreamDiscrepancy` | §1 Remark & Prop. 1, §3 | `dyadicStreamKeep`, `thinnedSignDiscrepancyAt_dyadicBox_le`, `thinnedSignDiscrepancyAt_latticeBox_le`, `thinnedMaxSignDiscrepancy_dyadicStreamKeep_le`, `integral_discards_dyadicStreamKeep_le`, `streamDiscrepancyConst`, `prob_thinnedMaxSignDiscrepancy_dyadicStreamKeep_gt_le`, `integral_thinnedMaxSignDiscrepancy_dyadicStreamKeep_le`, `exists_online_stream_sign_discrepancy_of_uniformMarginals`, `exists_online_stream_sign_discrepancy` |
| `Papers.arxiv_2506_20932.TwoSampleMain` | §1 Thm. 1 | `coinStopSteps`, `unprocessed_coinStopSteps_eq_abs_sum`, `integral_unprocessed_coinStopSteps_le`, `OnlineTwoSampleAlg`, `evalTwoSampleKeepX`, `evalTwoSampleKeepY`, `twoSampleDiscrepancyConst`, `exists_online_two_sample_discrepancy_thinning`, `exists_nontrivial_twoSampleMain_witness` |
| `Papers.arxiv_2506_20932.FiniteBoxes` | §1 Footnote 1 | `finiteBoxTwoSampleDiscrepancy`, `thinnedFiniteBoxTwoSampleDiscrepancy`, `finiteBoxTwoSampleDiscrepancy_le_two_pow_mul`, `exists_online_finite_box_two_sample_discrepancy_thinning`, `finiteBoxMaxSignDiscrepancy`, `thinnedFiniteBoxMaxSignDiscrepancy`, `finiteBoxMaxSignDiscrepancy_le_two_pow_mul`, `exists_online_finite_box_stream_sign_discrepancy`, `exists_sharp_finiteBox_twoSampleDiscrepancy` |
| `Papers.arxiv_2506_20932` | Entrypoint | Re-exports all seven paper modules above |

## Result Index

- **Two-sample discrepancy `D_{n,n}` (Eq. (1.1))**: `Papers.arxiv_2506_20932.twoSampleDiscrepancy`, `Papers.arxiv_2506_20932.thinnedTwoSampleDiscrepancy`
- **Finite-box discrepancy (Section 1, Footnote 1)**: `Papers.arxiv_2506_20932.finiteBoxTwoSampleDiscrepancy`, `Papers.arxiv_2506_20932.thinnedFiniteBoxTwoSampleDiscrepancy`, `Papers.arxiv_2506_20932.finiteBoxTwoSampleDiscrepancy_le_two_pow_mul`, `Papers.arxiv_2506_20932.exists_online_finite_box_two_sample_discrepancy_thinning`, `Papers.arxiv_2506_20932.finiteBoxMaxSignDiscrepancy`, `Papers.arxiv_2506_20932.thinnedFiniteBoxMaxSignDiscrepancy`, `Papers.arxiv_2506_20932.finiteBoxMaxSignDiscrepancy_le_two_pow_mul`, `Papers.arxiv_2506_20932.exists_online_finite_box_stream_sign_discrepancy`, `Papers.arxiv_2506_20932.exists_sharp_finiteBox_twoSampleDiscrepancy`
- **Theorem 1 (Two-sample discrepancy)**: `Papers.arxiv_2506_20932.exists_online_two_sample_discrepancy_thinning` (with `twoSampleDiscrepancyConst = 512`)
- **Sign discrepancy `disc_k(B)` (Eq. (1.2))**: `Papers.arxiv_2506_20932.signDiscrepancyAt`, `Papers.arxiv_2506_20932.maxSignDiscrepancy`, `Papers.arxiv_2506_20932.thinnedMaxSignDiscrepancy`
- **Proposition 1 (Sign discrepancy)**: `Papers.arxiv_2506_20932.exists_online_stream_sign_discrepancy` (with `streamDiscrepancyConst = 66`)
- **Star discrepancy `D^*`**: `Papers.arxiv_2506_20932.starDiscrepancy`, `Papers.arxiv_2506_20932.twoSampleDiscrepancy_le_add_starDiscrepancy`
- **Remark (*Dyadic boxes*, Section 1 & Eq. (3.1))**: `Papers.arxiv_2506_20932.thinnedSignDiscrepancyAt_dyadicBox_le`
- **Rüschendorf's randomized integral transform (§2)**: `ProbabilityTheory.cdfIntegralTransform`, `ProbabilityTheory.hasLaw_cdfIntegralTransform`
- **Lemma 1 (Integral transform comparison, Section 2)**: `Papers.arxiv_2506_20932.maxSignDiscrepancy_le_coordIntegralTransform_of_strictMono`, `Papers.arxiv_2506_20932.thinnedMaxSignDiscrepancy_le_coordIntegralTransform_of_strictMono`
- **Lemma 2 (Uniform-marginal reduction, Section 2)**: `Papers.arxiv_2506_20932.stream_discrepancy_all_of_uniformMarginals`
- **Proposition 2 (Online $\ell^1/\ell^\infty$ vector thinning, Section 3)**: `Papers.arxiv_2506_20932.exists_online_l1_vector_thinning`
- **Lemma 3 (Cube exit probability bound, Section 3)**: `Papers.arxiv_2506_20932.prob_linf_add_gt_half_le`
- **Lemma 4 (Maximum of geometric-tail variables, Section 4)**: `Papers.arxiv_2506_20932.integral_sup_nat_le_of_geom_tail`
- **Proposition 3 (Online vector balancing, Section 4, Eq. (4.1))**: `Papers.arxiv_2506_20932.exists_online_vector_balancing`, `Papers.arxiv_2506_20932.vector_balancing_bound_le_log_card`
- **Section 5 Chernoff bound (Eq. (3.3))**: `Papers.arxiv_2506_20932.prob_slicePointCount_ge_le`, `Papers.arxiv_2506_20932.prob_slicePointCount_gt_le`, `Papers.arxiv_2506_20932.prob_maxSlicePointCount_gt_le`
