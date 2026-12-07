# Query Efficient Structured Matrix Learning (`arXiv:2507.19290v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Query Efficient Structured Matrix Learning* (`arXiv:2507.19290v2`,
COLT 2026 / PMLR 336:158-194). All declarations in `Papers/arxiv_2507_19290/` are strictly isolated
inside `namespace Papers.arxiv_2507_19290` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Query Efficient Structured Matrix Learning*
- **Author(s)**: Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson
- **Copyright**: Copyright © 2026 Noah Amsel, Pratyush Avi, Tyler Chen, Feyza Duman Keles, Chinmay Hegde, Cameron Musco, Christopher Musco, David Persson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19290 (`arXiv:2507.19290v2`); Proceedings of the 39th Annual Conference on Learning Theory (COLT) 2026, PMLR 336:158-194
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, algorithm, claim, lemma, theorem, and corollary in
`main.tex` (`arXiv:2507.19290v2`) is formalized on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (including Frobenius matrix norms, `Metric.IsCover`,
`ProbabilityTheory.AdaptiveQueryTree`, Rademacher/Gaussian/Wishart measures, median-of-means,
Volumetric ball-covering bounds, and Householder orthonormal complements). Nine paper-independent
library modules were added under `PaperLib/`:

- [`PaperLib/NumericalAnalysis/LinearAlgebra/ExpGammaBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/ExpGammaBounds.lean):
  scalar exponential inequalities and Erlang/Gamma lower-tail CDF bounds.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/WeightedExpConvolution.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/WeightedExpConvolution.lean):
  recursive exponential convolution densities, ODE identity, and weak unimodality.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/WeightedExpIntegral.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/WeightedExpIntegral.lean):
  simplex continuity, maximizer attainment, and recursive convolution integral identities for weighted exponential sums.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/WeightedExpVariational.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/WeightedExpVariational.lean):
  variational kernel root bound and two-value maximizer structure theorem.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/WeightedExpBound.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/WeightedExpBound.lean):
  small-ball probability bounds and sharpness witnesses for weighted exponential sums.
- [`PaperLib/NumericalAnalysis/LinearAlgebra/CoarseFrobeniusSketch.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/LinearAlgebra/CoarseFrobeniusSketch.lean):
  2-column `𝒩(0, 1/2)` Gaussian Frobenius sketching lower and two-sided tail bounds.
- [`PaperLib/Probability/RandomMatrix/OrthogonalConditioning.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/OrthogonalConditioning.lean):
  Borel measurability of Householder frames and conditional Gaussian orthogonal invariance / block splitting.
- [`PaperLib/Probability/RandomMatrix/WishartSchurComplement.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/WishartSchurComplement.lean):
  column appending (`Matrix.snocCol`), Schur-complement rank-one updates, and Householder residual identities.
- [`PaperLib/Probability/RandomMatrix/WishartAdaptiveQuery.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMatrix/WishartAdaptiveQuery.lean):
  orthonormal adaptive Wishart matrix decomposition (`A = Δ + V (Ĝ Ĝᵀ) Vᵀ`).

All paper results and boundary-case witnesses are checked strictly under standard Lean axioms. Minor
mathematical edge-case adjustments and statement discrepancies observed during formalization are
logged with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Source-to-Lean Correspondence

| Source result (`main.tex` line) | Mathematical summary | Lean declaration(s) |
| :--- | :--- | :--- |
| Problem 1 (L196) | Frobenius structured matrix approximation & adaptive query models | [`optFrobSet`](Papers/arxiv_2507_19290/QueryModel.lean#L73), [`optFrob`](Papers/arxiv_2507_19290/QueryModel.lean#L105), [`AdaptiveMatvecAlg`](Papers/arxiv_2507_19290/QueryModel.lean#L251), [`AdaptiveMatvecAlg.IsOneSided`](Papers/arxiv_2507_19290/QueryModel.lean#L325), [`AdaptiveVmvAlg`](Papers/arxiv_2507_19290/QueryModel.lean#L462), [`AdaptiveVmvAlg.IsMeasurable`](Papers/arxiv_2507_19290/QueryModel.lean#L494) |
| Fact 1 (L318) | Rademacher Frobenius-norm sketching `(1 ± ε)` concentration | [`fact_hutch_standard`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L311), [`fact_hutch_standard_le_half`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L342), [`fact_hutch_standard_pi`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L370), [`fact_hutch_standard_counterexample`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L387) |
| Claim 1 (L332) | One-sided `O(log(\|F\|/δ)/ε²)` `(1 + ε)` finite-family algorithm | [`oneSidedHutchAlg`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L522), [`clm_one_sided_hutch`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L621), [`exists_one_sided_hutch_alg`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L712) |
| Algorithm 1 (L346), Claim 2 (L375) | Iterative one-sided candidate refinement with known `M ≥ OPT` | [`oneSidedRefinementAlg`](Papers/arxiv_2507_19290/IterativeRefinement.lean#L183), [`claim_one_sided_cutting_method`](Papers/arxiv_2507_19290/IterativeRefinement.lean#L477), [`exists_one_sided_cutting_method_alg`](Papers/arxiv_2507_19290/IterativeRefinement.lean#L756) |
| Algorithm 2 (L444), Theorem 3 (L487) | Two-sided simulation using `Õ(√(log\|F\|)/ε²)` queries for known `M ≥ OPT` | [`twoSidedSimAlg`](Papers/arxiv_2507_19290/TwoSidedSimAlg.lean#L625), [`thm_main_opt_known`](Papers/arxiv_2507_19290/TwoSidedSimulation.lean#L432), [`exists_two_sided_sim_alg`](Papers/arxiv_2507_19290/TwoSidedSimulation.lean#L560), [`alg_two_sided_simulation_q_erratum`](Papers/arxiv_2507_19290/TwoSidedSimulation.lean#L587) |
| Algorithm 3 (L657), Claim 3 (L672), Claim 4 (L689) | Coarse `O(log(1/δ))` estimation `OPT ≤ M ≤ 6\|F\|·OPT` via 2-col Gaussian sketches | [`clm_hutch_coarse`](Papers/arxiv_2507_19290/CoarseSketching.lean#L75), [`coarseOptAlg`](Papers/arxiv_2507_19290/CoarseSketching.lean#L213), [`coarse_upper_bound_claim`](Papers/arxiv_2507_19290/CoarseSketching.lean#L295), [`exists_coarse_opt_alg`](Papers/arxiv_2507_19290/CoarseSketching.lean#L542) |
| Algorithm 4 (L705), Theorem 1 (L230, L734) | Main finite-family `(3 + ε)` approximation via binary search over `M` | [`binSearchAlg`](Papers/arxiv_2507_19290/BinarySearchAlg.lean#L539), [`binSearchQueries_le`](Papers/arxiv_2507_19290/BinarySearch.lean#L128), [`thm_robust`](Papers/arxiv_2507_19290/BinarySearch.lean#L1034), [`exists_binary_search_alg`](Papers/arxiv_2507_19290/BinarySearch.lean#L1163), [`thm_robust_opt_zero_erratum`](Papers/arxiv_2507_19290/BinarySearch.lean#L1186) |
| Definition 1 (L781), Theorem 4 (L787) | Covering-number extension to arbitrary nonempty matrix families | [`isCover_frobenius_iff`](Papers/arxiv_2507_19290/QueryModel.lean#L140), [`thm_covering_number_approximation`](Papers/arxiv_2507_19290/CoveringApprox.lean#L117), [`exists_covering_approx_alg`](Papers/arxiv_2507_19290/CoveringApprox.lean#L143) |
| Definition 2 (L808), Corollary 1 (L262, L813) | `q`-dimensional linear matrix families in `Õ(√(q log(1/α))/ε²)` queries | [`IsLinearMatrixFamily`](Papers/arxiv_2507_19290/QueryModel.lean#L620), [`linearApproxAlg`](Papers/arxiv_2507_19290/CoveringApprox.lean#L380), [`cor_linear`](Papers/arxiv_2507_19290/CoveringApprox.lean#L1150), [`exists_linear_family_alg`](Papers/arxiv_2507_19290/CoveringApprox.lean#L1281) |
| Lemma 1 (L867) | Adaptive Wishart query decomposition | [`lem_wishart_query_orthonormal`](Papers/arxiv_2507_19290/WishartQueryLemma.lean#L358), [`lem_wishart_query`](Papers/arxiv_2507_19290/WishartQueryLemma.lean#L388), [`lem_wishart_query_requires_orthonormality`](Papers/arxiv_2507_19290/WishartQueryLemma.lean#L464) |
| Lemma 2 (L882) | Inner-product anti-concentration for independent or equal Gaussian vectors | [`lem_gaussian_inner_prod`](Papers/arxiv_2507_19290/GaussianInnerProd.lean#L452) |
| Theorem 2 (L250, L854) | Two-sided `Ω(√(log\|F\| / log γ))` adaptive matvec lower bound | [`thm_two_sided_lower_bound`](Papers/arxiv_2507_19290/LowerBoundsTwoSided.lean#L715), [`thm_two_sided_lower_bound_success_lt`](Papers/arxiv_2507_19290/LowerBoundsTwoSided.lean#L742), [`not_two_sided_lower_bound_of_card_one`](Papers/arxiv_2507_19290/LowerBoundsTwoSided.lean#L768) |
| Corollary 2 (L954) | Rank-1 butterfly / complementary rank-1 `Ω(√n / √(log γ))` lower bound | [`IsComplementaryRankOne`](Papers/arxiv_2507_19290/QueryModel.lean#L687), [`cor_butterfly`](Papers/arxiv_2507_19290/ButterflyLowerBound.lean#L97), [`cor_butterfly_query_lb`](Papers/arxiv_2507_19290/ButterflyLowerBound.lean#L383), [`cor_butterfly_not_i_j_lt_k`](Papers/arxiv_2507_19290/ButterflyLowerBound.lean#L411) |
| Claim 5 (L989) | Vector-matrix-vector `O(log(\|F\|/δ)/ε²)` upper bound & variance check | [`vmvApproxAlg`](Papers/arxiv_2507_19290/VmvUpperBound.lean#L567), [`vmv_finite_family_upper_bound`](Papers/arxiv_2507_19290/VmvUpperBound.lean#L690), [`clm_vmv`](Papers/arxiv_2507_19290/VmvUpperBound.lean#L795), [`exists_fin_two_vmv_variance_gt_frobenius_pow_four`](Papers/arxiv_2507_19290/VmvUpperBound.lean#L344) |
| Lemma 3 (L1049) | Gaussian `ℓ₂`-ball anti-concentration | [`gaussian_closedBall_measureReal_le_of_pos`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean#L339), [`gaussian_closedBall_measureReal_le`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean#L424), [`exists_not_paper_stirling_one`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean#L438), [`exists_not_other_anti_concentration_one`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean#L462) |
| Lemma 4 (L1069) | Conditional distribution of a Gaussian vector after adaptive orthonormal queries | [`one_sided_hidden_gaussian`](Papers/arxiv_2507_19290/OneSidedHiddenGaussian.lean#L346), [`condDistrib_hidden_gaussian_eq`](Papers/arxiv_2507_19290/OneSidedHiddenGaussian.lean#L425) |
| Theorem 5 (L1034) | One-sided matvec and VMV `Ω(log\|F\| / log γ)` lower bounds | [`thm_lower_bound_onesided`](Papers/arxiv_2507_19290/LowerBoundsOneSided.lean#L428), [`lower_bound_onesided_sqrt_corollary`](Papers/arxiv_2507_19290/LowerBoundsOneSided.lean#L449), [`vmv_lower_bound_of_onesided`](Papers/arxiv_2507_19290/LowerBoundsOneSided.lean#L494), [`not_lower_bound_onesided_of_card_one`](Papers/arxiv_2507_19290/LowerBoundsOneSided.lean#L518) |

## Module Structure

- [`../arxiv_2507_19290.lean`](Papers/arxiv_2507_19290/): Barrel module exporting all 25 leaves.
- [`QueryModel.lean`](Papers/arxiv_2507_19290/QueryModel.lean): Frobenius approximation error (`optFrob`, `optFrobSet`), adaptive matvec and VMV query models (with joint measurability `AdaptiveMatvecAlg.IsMeasurable` and `AdaptiveVmvAlg.IsMeasurable`), shared finite argmin helpers, linear matrix families, and complementary rank-1 structure.
- [`VmvUpperBound.lean`](Papers/arxiv_2507_19290/VmvUpperBound.lean): Median-of-means Rademacher VMV estimator and `clm_vmv`.
- [`HutchinsonSketching.lean`](Papers/arxiv_2507_19290/HutchinsonSketching.lean): Rademacher Frobenius-norm sketching (`fact_hutch_standard`) and naive one-sided algorithm (`clm_one_sided_hutch`).
- [`IterativeRefinement.lean`](Papers/arxiv_2507_19290/IterativeRefinement.lean): One-sided iterative refinement (`claim_one_sided_cutting_method`).
- [`CoarseSketching.lean`](Papers/arxiv_2507_19290/CoarseSketching.lean): Coarse `n × 2` Gaussian estimation (`clm_hutch_coarse`, `coarse_upper_bound_claim`).
- [`TwoSidedSimParams.lean`](Papers/arxiv_2507_19290/TwoSidedSimParams.lean), [`TwoSidedSimAlg.lean`](Papers/arxiv_2507_19290/TwoSidedSimAlg.lean), [`TwoSidedSimTrace.lean`](Papers/arxiv_2507_19290/TwoSidedSimTrace.lean), [`TwoSidedSimEvents.lean`](Papers/arxiv_2507_19290/TwoSidedSimEvents.lean), [`TwoSidedSimulation.lean`](Papers/arxiv_2507_19290/TwoSidedSimulation.lean): Adaptive two-sided simulation parameters, measurability, trace correspondence, four-event union bound, and `thm_main_opt_known`.
- [`BinarySearchAlg.lean`](Papers/arxiv_2507_19290/BinarySearchAlg.lean), [`BinarySearchTrace.lean`](Papers/arxiv_2507_19290/BinarySearchTrace.lean), [`BinarySearch.lean`](Papers/arxiv_2507_19290/BinarySearch.lean): Binary search over `M`, trace equivalence, and `thm_robust`.
- [`CoveringApprox.lean`](Papers/arxiv_2507_19290/CoveringApprox.lean): Covering-number theorem (`thm_covering_number_approximation`) and linear-family corollary (`cor_linear`).
- [`GaussianInnerProd.lean`](Papers/arxiv_2507_19290/GaussianInnerProd.lean), [`WishartBlockReduction.lean`](Papers/arxiv_2507_19290/WishartBlockReduction.lean), [`WishartQueryLemma.lean`](Papers/arxiv_2507_19290/WishartQueryLemma.lean), [`LowerBoundsTwoSided.lean`](Papers/arxiv_2507_19290/LowerBoundsTwoSided.lean), [`ButterflyLowerBound.lean`](Papers/arxiv_2507_19290/ButterflyLowerBound.lean): Wishart decomposition (`lem_wishart_query`), two-sided lower bound (`thm_two_sided_lower_bound`), and complementary rank-1 / butterfly lower bound (`cor_butterfly`).
- [`GaussianAntiConcentration.lean`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean), [`GaussianOrthonormalStep.lean`](Papers/arxiv_2507_19290/GaussianOrthonormalStep.lean), [`OneSidedHiddenGaussian.lean`](Papers/arxiv_2507_19290/OneSidedHiddenGaussian.lean), [`OneSidedMatvecReduction.lean`](Papers/arxiv_2507_19290/OneSidedMatvecReduction.lean), [`OneSidedBlockEmbedding.lean`](Papers/arxiv_2507_19290/OneSidedBlockEmbedding.lean), [`LowerBoundsOneSided.lean`](Papers/arxiv_2507_19290/LowerBoundsOneSided.lean): One-sided hidden-Gaussian invariance, Gram–Schmidt reduction, block embedding, `thm_lower_bound_onesided`, and `vmv_lower_bound_of_onesided`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_19290'
lake exe axioms --module 'Papers.arxiv_2507_19290'
```

## Formalization Notes

This section records mathematical statement discrepancies and boundary adjustments observed
between `main.tex` (`arXiv:2507.19290v2`) and the Lean 4
formalization in `Papers/arxiv_2507_19290/`.

1. **Fact 1 (`main.tex` L318) — Missing `log (2 / δ)` or `c` lower bound for `δ` near `1`**:
   - **Source statement**: For any `ε, δ ∈ (0, 1)` and `ℓ ≥ c log(1/δ)/ε²` for a fixed constant
     `c`, `(1 - ε)‖C‖_F ≤ ‖C Π‖_F ≤ (1 + ε)‖C‖_F` holds with probability `> 1 - δ`.
   - **Formalization note**: As `δ → 1⁻`, `log(1/δ) → 0`, so `ℓ ≥ c log(1/δ)/ε²` holds for `ℓ = 1`
     regardless of how large a fixed `c > 0` is chosen, while for `n = 2`, `ℓ = 1`, and a rank-1
     matrix `C` with `‖C‖_F = √2`, every outcome of a `2 × 1` scaled Rademacher matrix satisfies
     `‖C Π‖_F = 0` or `‖C Π‖_F = 2`, missing `[2√2/3, 4√2/3]` with probability `1`.
   - **Lean witness & resolution**: [`fact_hutch_standard_counterexample`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L387)
     witnesses probability `0` for any fixed `c > 0` and `δ₀ < 1`;
     [`fact_hutch_standard`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L311) uses `41 * log(2 / δ) / ε ^ 2 ≤ ℓ`
     (which reduces to `82 * log(1 / δ) / ε ^ 2 ≤ ℓ` for `δ ≤ 1 / 2` in
     [`fact_hutch_standard_le_half`](Papers/arxiv_2507_19290/HutchinsonSketching.lean#L342)).

2. **Algorithm 2 (`main.tex` L454, L614) — Sample count `q` and inverted `δ` in union bound**:
   - **Source statement**: Line 454 sets `q = 2^{1.5 √(log|F|) log(log|F|/δ)}`, and Line 614 writes
     `1 - exp(-1.5 log(log|F|/δ)) ≥ 1 - 1 / (δ log^{1.5}|F|)`.
   - **Formalization note**: Writing `q = 2^{s · u}` with `u = 1.5 log(log|F|/δ)` gives `q / 2^s = 2^{(u - 1) s}`,
     which is smaller than `u` (and can make `q < 2^s`) when `log(log|F|/δ) < 2/3` (e.g. `|F| = 3`,
     `δ = 9/10`). In addition, `exp(-1.5 log(log|F|/δ)) = (δ / log|F|)^{3/2}`, whereas `1 / (δ log^{3/2}|F|)`
     inverts `δ` and exceeds `1` at `|F| = 16, δ = 1/10`.
   - **Lean witness & resolution**: [`alg_two_sided_simulation_q_erratum`](Papers/arxiv_2507_19290/TwoSidedSimulation.lean#L587)
     formalizes both checks; [`twoSidedCoreSampleSize`](Papers/arxiv_2507_19290/TwoSidedSimParams.lean#L395) sets
     `q = max 1 ⌈2 ^ s * log (8 (s + 1) r / δ)⌉`, and `twoSidedSimAlg` dispatches `|F| ≤ 1` (`0`
     queries) and `2 ≤ |F| < 16` (`oneSidedHutchAlg`) to avoid `log log |F| ≤ 0`.

3. **Theorem 1 (`main.tex` L234 vs L708/L736) & Algorithm 4 (`main.tex` L715–728) — Strict inequality at `OPT = 0` and initialization/loop edge cases**:
   - **Source statement**: Line 234 states strict `‖A - B̃‖_F < (3 + ε) OPT`, whereas Lines 708 and
     736 state `≤ (3 + ε) OPT`. Line 715 initializes `B̃ = 0` and Lines 716–727 iterate `while L < R`.
   - **Formalization note**: Whenever `A ∈ F` (so `OPT = 0`), strict `< (3 + ε) OPT` is impossible.
     Moreover, initializing `B̃ = 0` without membership tracking can leave `B̃ = 0 ∉ F` if `z = R`
     is never tested by `L < R`.
   - **Lean witness & resolution**: [`thm_robust_opt_zero_erratum`](Papers/arxiv_2507_19290/BinarySearch.lean#L1186) proves
     the `F = {0}, A = 0` obstruction; [`thm_robust`](Papers/arxiv_2507_19290/BinarySearch.lean#L1034) formalizes the
     non-strict `≤ (3 + ε) optFrob A F` bound using `hasBest` tracking, `L ≤ R` inclusive window
     updates, `binSearchEps ε = ε / 48`, and `0` queries for `|F| ≤ 1`.

4. **Lemma 1 (`main.tex` L867–875) — Omitted linear-independence / orthonormality assumption on adaptive queries**:
   - **Source statement**: States the Wishart decomposition `A = Δ + V W Vᵀ` for arbitrary
     adaptively chosen queries `q₁, ..., q_m ∈ ℝⁿ` without requiring linear independence or
     orthonormality.
   - **Formalization note**: When queries are linearly dependent (e.g., `q₁ = 0` at `n = 2, m = 1`),
     no orthogonal rank-`(n - m)` matrix `V` and rank-`(n - m)` factor `Ĝ` can reconstruct full-rank
     `G Gᵀ` with `Δ` supported solely on the query span.
   - **Lean witness & resolution**: [`lem_wishart_query_requires_orthonormality`](Papers/arxiv_2507_19290/WishartQueryLemma.lean#L464)
     refutes `q₁ = 0` at `n = 2, m = 1`; [`lem_wishart_query_orthonormal`](Papers/arxiv_2507_19290/WishartQueryLemma.lean#L358)
     formalizes the orthonormal statement (Lemma 13 of Braverman–Hazan–Simchowitz 2020), and
     [`lem_wishart_query`](Papers/arxiv_2507_19290/WishartQueryLemma.lean#L388) proves it for arbitrary measurable two-sided
     `AdaptiveMatvecAlg` by running an internal on-the-fly Gram–Schmidt orthonormalization.

5. **Theorem 2 (`main.tex` L855, L894) — Trivial `k = 0` (`|F| = 1`) boundary and `k²` proof typo**:
   - **Source statement**: Line 855 writes `k ≤ c' n² log γ` without a lower bound `1 ≤ k`, and
     Line 894 writes `k² = c' n² log n` instead of `k = c' n² log γ`.
   - **Formalization note**: Allowing `k = 0` forces `|F| = 1`, where a `0`-query algorithm outputs
     the unique member of `F` and achieves `optFrob A F < γ · optFrob A F` whenever `A ∉ F` and
     `γ > 1`.
   - **Lean witness & resolution**: [`not_two_sided_lower_bound_of_card_one`](Papers/arxiv_2507_19290/LowerBoundsTwoSided.lean#L768)
     witnesses the `|F| = 1` case; [`thm_two_sided_lower_bound`](Papers/arxiv_2507_19290/LowerBoundsTwoSided.lean#L715)
     and [`thm_two_sided_lower_bound_success_lt`](Papers/arxiv_2507_19290/LowerBoundsTwoSided.lean#L742) include `1 ≤ k`.

6. **Corollary 2 (`main.tex` L954–962) — Complementary rank-1 index condition and block dimensions**:
   - **Source statement**: Line 957 characterizes complementary rank-1 as every `2^i × 2^j` block
     having rank `≤ 1` "for all `i, j < log₂(n)`", and Lines 955/959 form `n` blocks of size
     `√n × √n`.
   - **Formalization note**: Requiring rank `≤ 1` on all `i, j < k` rather than complementary
     dimensions `i + j = k` prevents the sparse grid `F'` of Line 959 from lying inside `F`: at
     `k = 4` (`n = 16`), an `F'` matrix with `(0, 0)` and `(4, 4)` entries equal to `1` satisfies
     complementary rank-1 (`i + j = 4`), yet its `2³ × 2³` block (`i = j = 3 < 4`) has rank `2`.
     Moreover, `√n × √n` blocks require `k` even when `n = 2^k`.
   - **Lean witness & resolution**: [`cor_butterfly_not_i_j_lt_k`](Papers/arxiv_2507_19290/ButterflyLowerBound.lean#L411)
     constructs the `k = 4` counterexample; [`IsComplementaryRankOne`](Papers/arxiv_2507_19290/QueryModel.lean#L687) uses
     `i + j = k`, and [`cor_butterfly`](Papers/arxiv_2507_19290/ButterflyLowerBound.lean#L97) holds for every `k > 0`
     using `2^{⌊k/2⌋} × 2^{⌈k/2⌉}` grid blocks.

7. **Claim 5 (`main.tex` L1007) — Fourth-moment variance constant**:
   - **Source statement**: Line 1007 asserts `Var[(xᵀ C y)²] ≤ E[(xᵀ C y)⁴] = ‖C‖_F⁴` by dropping
     terms with unpaired `x_i x_j` or `y_j y_ℓ`.
   - **Formalization note**: Terms where row indices repeat in two different ways (`i = k` with
     `j ≠ ℓ`, `j = ℓ` with `i ≠ k`, or `i = k` and `j = ℓ`) contribute non-zero expectation, giving
     `Var[(xᵀ C y)²] = 48` at `C = 1_{2×2}` while `‖C‖_F⁴ = 16`.
   - **Lean witness & resolution**:
     [`exists_fin_two_vmv_variance_gt_frobenius_pow_four`](Papers/arxiv_2507_19290/VmvUpperBound.lean#L344) proves
     `Var = 48 > 16 = ‖1_{2×2}‖_F⁴`; [`variance_vmvSingleEst_le`](Papers/arxiv_2507_19290/VmvUpperBound.lean#L329)
     establishes the sharp bound `Var[(xᵀ C y)²] ≤ 8 ‖C‖_F⁴`, yielding [`clm_vmv`](Papers/arxiv_2507_19290/VmvUpperBound.lean#L795)
     with an `8×` constant-factor increase in inner-block repetitions.

8. **Lemma 3 (`main.tex` L1049–1055) — `n = 1` Stirling factor discrepancy**:
   - **Source statement**: States `Pr[‖g - a‖₂ ≤ ε] ≤ √((n/(4π)) (e ε² / n)^n)` for `g ~ 𝒩(0, I_n)`
     using `Γ(n/2 + 1) ≥ √(2π / (n/2)) ((n/2)/e)^{n/2}` without restricting `n ≥ 2`.
   - **Formalization note**: At `n = 1`, `Γ(3/2) < √(4π) (1/(2e))^{1/2}` and the stated ball bound
     fails at `a = 0, ε = 1/2`.
   - **Lean witness & resolution**: [`exists_not_paper_stirling_one`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean#L438)
     and [`exists_not_other_anti_concentration_one`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean#L462)
     witness `n = 1`; [`gaussian_closedBall_measureReal_le`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean#L424)
     proves the stated bound for `n ≥ 2`, and
     [`gaussian_closedBall_measureReal_le_of_pos`](Papers/arxiv_2507_19290/GaussianAntiConcentration.lean#L339) handles
     all `n ≥ 1` with `n - m ≥ 1`.

9. **Theorem 5 (`main.tex` L1035–1036, L1123) — `log|F|/log γ` vs `√(log|F|)/√(log γ)` and `k = 0` boundary**:
   - **Source statement**: Line 1036 states a threshold `c √(log|F|) / √(log γ)` (whereas the proof
     on Line 1123 uses `c log|F| / log γ`) and omits `1 ≤ k`.
   - **Formalization note**: Using `c log|F| / log γ` matches the tight `O(log|F|)` one-sided
     upper bound of Claim 1, and `1 ≤ k` excludes the trivial `|F| = 1` case.
   - **Lean witness & resolution**: [`not_lower_bound_onesided_of_card_one`](Papers/arxiv_2507_19290/LowerBoundsOneSided.lean#L518)
     witnesses `|F| = 1`; [`thm_lower_bound_onesided`](Papers/arxiv_2507_19290/LowerBoundsOneSided.lean#L428) proves the
     sharp `c log|F| / log γ` bound (`1 ≤ k`), and
     [`lower_bound_onesided_sqrt_corollary`](Papers/arxiv_2507_19290/LowerBoundsOneSided.lean#L449) deduces the weaker
     `c √(log|F|) / √(log γ)` threshold.
