# Multi-Community Spectral Clustering for Geometric Graphs (`arXiv:2508.00893v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luiz Emilio Allem, Konstantin Avrachenkov, Carlos Hoppen, Hariprasad Manjunath, and Lucas Siviero Sibemberg, *Multi-Community Spectral Clustering for Geometric Graphs*, [`arXiv:2508.00893v1`](https://arxiv.org/abs/2508.00893).

## Overview and Modules

All definitions and theorems live in `namespace Papers.arxiv_2508_00893` and are re-exported by [`Papers/arxiv_2508_00893.lean`](Papers/arxiv_2508_00893/).

- [`Papers/arxiv_2508_00893/Defs.lean`](Papers/arxiv_2508_00893/Defs.lean): Soft Geometric Block Model (`sgbmJointMeasure`), torus Fourier modes (`realFourierCoeff`, `expectedDensity`), normalized empirical spectral measure (`spectralMeasureN`), limiting spectral measure (`limitingSpectralMeasure`), balanced community assignments (`IsBalancedAssignment`, `canonicalAssignment`), expected block matrix (`expectedBlockMatrix`), Hamming classification error and loss rate (`absClassificationError`, `hammingLossRate`), `k`-means WCSS objective (`kMeansWCSS`, `IsApproxKMeans`), Algorithm 1 (`IsAlg1Output`), Algorithm 2 local plurality refinement (`localRefinement`, `neighborCount`), a.a.s. convergence (`TendstoAAS`), and Example 1.1 parameter verification (`example1LambdaStar_eq`).
- [`Papers/arxiv_2508_00893/Combinatorics.lean`](Papers/arxiv_2508_00893/Combinatorics.lean): Appendix Theorem A.1 (`sum_card_cyclicBlockPatterns_real`, `card_filter_disagreeCount_real`), circular permutation walk-counting bounds (`card_circularPerm_agreeCount_eq_sum`, `card_circularPerm_agreeCount_error_bound`), Appendix Lemma A.1 (`realFourierCoeff_const`, `sbm_satisfies_conditions`), and Appendix Lemma A.2 (`gbmKernel`, `realFourierCoeff_gbmKernel`, `expectedDensity_gbmKernel`, `gbmBadParams`, `gbm_bad_params_measure_zero`).
- [`Papers/arxiv_2508_00893/LimitingMoments.lean`](Papers/arxiv_2508_00893/LimitingMoments.lean): Torus Riemann–Lebesgue decay (`tendsto_realFourierCoeff_cofinite_zero`), Lemma 3.1 (`cyclicTorusIntegral_eq_iteratedTorusConv_zero`), Parseval trace identity (`cyclicTorusIntegral_eq_tsum_realFourierCoeff`), Lemma 3.2 (`abs_trace_pow_sub_le`), Talagrand bounded-differences concentration (`statement_3_1`, `statement_3_2`, `sgbmJointMeasure_abs_spectralMoment_sub_integral_ge_le`), and Borel–Cantelli summability (`summable_sgbmJointMeasure_abs_spectralMoment_sub_integral`).
- [`Papers/arxiv_2508_00893/SpectralStructure.lean`](Papers/arxiv_2508_00893/SpectralStructure.lean): Property 4.1 (`expectedBlockMatrix_submatrix_eq_kronecker`), Lemma 4.1 and Eq. (27) (`expectedBlockMatrix_mulVec_ones`, `paperEigVecU`, `helmertOrthonormalMatrix`, `orthonormal_eigenbasis_structure`), Lemma 4.2 (`orthonormal_eigenbasis_row_dist_ge`), Lemma 4.3 (`twoSided_chernoff_zero_one`), Theorem 4.1 (`davisKahan_frobenius`, `davisKahan_frobenius_repaired`), Lemma 4.4 (`frobenius_norm_transpose_mul_eq_proj_diff`), and Lemma 4.5 (`orthogonalProcrustes_davisKahan_bound`, `orthogonalProcrustes_svd_minimizer_bound`).
- [`Papers/arxiv_2508_00893/ExpectedMoments.lean`](Papers/arxiv_2508_00893/ExpectedMoments.lean): Limiting spectral moments (`integral_pow_limitingSpectralMeasure`) and convergence of expected empirical spectral moments for `m ≥ 3` (`expectedSpectralMoment_tendsto`).
- [`Papers/arxiv_2508_00893/DavisKahanConcentration.lean`](Papers/arxiv_2508_00893/DavisKahanConcentration.lean): Expected-adjacency block approximation (`frobenius_adj_sub_expectedBlockMatrix_mul_le`), Chernoff and second-moment Markov concentration for `‖(A - E[A]) U‖_F` (`sgbmJointMeasure_adj_sub_expectedAdj_mul_U_chernoff_tail`, `sgbmJointMeasure_adj_sub_expectedAdj_mul_U_markov_tail`), and the finite-`n` Davis–Kahan–Procrustes subspace perturbation bound (`exists_orthogonal_mul_sub_le_of_spectral_gap`).
- [`Papers/arxiv_2508_00893/KMeansAndPlurality.lean`](Papers/arxiv_2508_00893/KMeansAndPlurality.lean): Lemma 5.1 (`absClassificationError_le_of_isApproxKMeans`), Procrustes clustering error bridge (`absClassificationError_le_of_procrustes_bound`), permutation alignment (`exists_perm_hammingDist_eq_absClassificationError`), star-edge Chernoff concentration (`sgbmJointMeasure_not_strongNeighborProperty_le`), and deterministic zero-error recovery for Algorithm 2 (`localRefinement_eq_perm_symm_of_strongNeighborProperty`).
- [`Papers/arxiv_2508_00893/LimitingSpectrum.lean`](Papers/arxiv_2508_00893/LimitingSpectrum.lean): Infinite-product SGBM probability space (`sgbmInfMeasure`), Theorem 2.1 (`limitingDensity_simultaneous`, `limitingDensity`), and Theorem 2.2 (`spectralMeasureN_Ioo_eq_card_eigenvalues`, `intervalMultiplicity`).
- [`Papers/arxiv_2508_00893/Consistency.lean`](Papers/arxiv_2508_00893/Consistency.lean): Theorem 2.4 (`error_rate`), Theorem 5.1 (`weak_consistent_log_rate`, `weak_consistent`), Theorem 5.2 (`strong_consistent`), Theorem 2.3 (`thm_main_formal`), Theorem 1.2 (`thm_main_informal`), Theorem 1.1 (`thm_main_avrachenkov`), and joint-hypothesis non-vacuity witness (`nonvacuity_sgbm_main_hypotheses`).

## Correspondence with Paper Items

| Paper Reference | Description | Lean Declaration(s) |
| --- | --- | --- |
| Eqs. (1), (5), (7) | Soft Geometric Block Model & expected densities | `sgbmJointMeasure`, `sgbmKernel`, `expectedDensity` |
| Eqs. (3), (4) | Community equivalence, `d*_H`, and loss rate `ℓ` | `AssignmentEquiv`, `absClassificationError`, `hammingLossRate` |
| Theorem 1.1 | Two-community (`k = 2`) SGBM spectral recovery | `thm_main_avrachenkov` |
| Theorem 1.2 | Informal multi-community (`k ≥ 2`) recovery | `thm_main_informal` |
| Algorithm 1 | Higher-Order Spectral Clustering (`k - 1` eigenvectors + `k`-means) | `IsAlg1Output`, `IsApproxKMeans`, `kMeansWCSS` |
| Algorithm 2 | Local neighbor-plurality improvement | `localRefinement`, `neighborCount` |
| Example 1.1 | 1D GBM target eigenvalue `λ_* = 160` | `example1LambdaStar_eq` |
| Theorem 2.1 & Eq. (9) | Limiting spectral measure away from `0` | `limitingSpectralMeasure`, `limitingDensity` |
| Theorem 2.2 & Eqs. (10)–(11) | `k - 1` eigenvalues near `λ_*` and spectral gap | `intervalMultiplicity` |
| Theorem 2.3 | Formal main spectral separation, `O(log n / n)` error, and exact recovery | `thm_main_formal` |
| Theorem 2.4 | Orthogonal Procrustes bound `‖V Q - U‖_F ≤ √(12 k^5 log n) / (ε √n)` | `error_rate` |
| Eq. (16) & Lemma 3.1 | Expected spectral moments (`m ≥ 3`) & torus convolution | `expectedSpectralMoment_tendsto`, `cyclicTorusIntegral_eq_iteratedTorusConv_zero` |
| Lemma 3.2 | Trace Lipschitz bound for adjacency matrices | `abs_trace_pow_sub_le`, `abs_trace_pow_adjMatrixOfEdges_sub_le` |
| Statements 3.1–3.2 | Talagrand bounded-differences concentration for spectral moments | `statement_3_1`, `statement_3_2` |
| Property 4.1 | Kronecker block structure of `B_σ` | `expectedBlockMatrix_submatrix_eq_kronecker` |
| Lemma 4.1 & Eq. (27) | Eigenstructure of `B_σ` & orthonormal Helmert eigenbasis | `expectedBlockMatrix_mulVec_ones`, `helmertOrthonormalMatrix`, `orthonormal_eigenbasis_structure` |
| Lemma 4.2 | Row separation `‖u_i - u_ℓ‖_2 ≥ √(k / n)` across communities | `orthonormal_eigenbasis_row_dist_ge` |
| Lemma 4.3 | Two-sided multiplicative Chernoff bound | `twoSided_chernoff_zero_one` |
| Theorem 4.1 | Davis–Kahan Frobenius inequality | `davisKahan_frobenius`, `davisKahan_frobenius_repaired` |
| Lemma 4.4 & Lemma 4.5 | Orthogonal Procrustes & SVD projection bounds | `frobenius_norm_transpose_mul_eq_proj_diff`, `orthogonalProcrustes_davisKahan_bound` |
| Lemma 5.1 | Generalized `(1 + ε)`-approximate `k`-means error bound (`d ≤ k`) | `absClassificationError_le_of_isApproxKMeans` |
| Theorem 5.1 | Weak consistency (`O(log n / n)` and `o(1)`) of Algorithm 1 | `weak_consistent_log_rate`, `weak_consistent` |
| Theorem 5.2 | Strong consistency (zero error) of Algorithm 2 | `strong_consistent` |
| Appendix Theorem A.1 | Cyclic block pattern counting | `sum_card_cyclicBlockPatterns_real`, `card_filter_disagreeCount_real` |
| Appendix Lemma A.1 | SBM Fourier modes and separation conditions | `realFourierCoeff_const`, `sbm_satisfies_conditions` |
| Appendix Lemma A.2 | GBM Fourier modes and Lebesgue-null bad parameters | `realFourierCoeff_gbmKernel`, `gbm_bad_params_measure_zero` |

*(Note: Section 1 figures and Section 6 present empirical visualizations and open research questions without additional theorem statements.)*

## Formalization Notes

During formalization of `arXiv:2508.00893v1`, six minor technical points in the source manuscript were identified, verified via explicit counterexamples in Lean 4, and cleanly repaired so that all main results hold unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Non-orthogonality of the unnormalized block basis for `k ≥ 3` (Eq. (27) in the proof of Lemma 4.1 in `arXiv:2508.00893v1`):**
   In Eq. (27), the `k - 1` columns of `U` (`paperEigVecU`, scaled by `√(k / (2n))`) are eigenvectors of `B_σ` with eigenvalue `λ_* = n(μ_in - μ_out)/k` and unit Euclidean norm (`paperEigVecU_col_norm`), and they are orthonormal for `k = 2` (`paperEigVecU_orthogonal_of_k_eq_two`). However, for `k ≥ 3`, distinct columns have inner product `1 / 2 ≠ 0` (`paperEigVecU_transpose_mul_self_apply`, `errata_lemma41_nonorthogonal_U`). Applying Gram–Schmidt yields the canonical orthonormal Helmert eigenbasis `helmertOrthonormalMatrix` (`helmertOrthonormalMatrix_transpose_mul_self`, `expectedBlockMatrix_mul_helmert`), and every orthonormal `λ_*`-eigenbasis `U` of `B_σ` satisfies the exact structural and row-separation identities (`orthonormal_eigenbasis_structure`, `orthonormal_eigenbasis_row_dist_ge`) required in Sections 4 and 5.
2. **Frobenius norm factor in Eq. (31) (Section 4 of `arXiv:2508.00893v1`):**
   In Eq. (31), the bound `‖F₁ᵀ H E₀‖_F ≤ ‖F₁‖_F ‖H E₀‖_F` is accompanied by `‖F₁‖_F = k - 1` rather than `‖F₁‖_F = √(n - k + 1)` (in general, for any `n × m` matrix `F₁` with orthonormal columns `F₁ᵀ F₁ = 1`, `‖F₁‖_F = √m`, proved in `errata_frobenius_norm_orth_cols`). Since `F₁` has orthonormal columns (`‖F₁‖_op ≤ 1`), submultiplicativity directly gives the sharper bound `‖F₁ᵀ H E₀‖_F ≤ ‖H E₀‖_F` (`frobenius_norm_transpose_mul_le_of_orth`, `davisKahan_frobenius_repaired`).
3. **Second spectral moment (`m = 2`) in Eq. (16) (proof of Theorem 2.1 in `arXiv:2508.00893v1`):**
   The expected moment convergence `lim_{n → ∞} E[μ_n(P_m)] = μ(P_m)` holds for all `m ≥ 3` (`expectedSpectralMoment_tendsto`). For `m = 2`, however, because `A` is symmetric with `{0, 1}` entries and zero diagonal (`A_{ij}² = A_{ij}`), `E[n⁻² tr(A²)] = n⁻² ∑_{i ≠ j} E[A_{ij}]` converges to `(μ_in + (k - 1) μ_out) / k` (`1 / 2` for `F_in = F_out = 1 / 2`), whereas `μ(P₂) = 1 / 4` (`errata_eq492_moment2_fails`). Because weak convergence on sets bounded away from `0` is completely determined by moments of order `m ≥ 3`, Theorem 2.1 (`limitingDensity`) holds verbatim.
4. **Pointwise Fourier inversion at `0` in Theorems 2.1 and 2.3 (`arXiv:2508.00893v1`):**
   The statements of Theorems 2.1 and 2.3 assume that `F_in(0)` and `F_out(0)` equal the sums of their Fourier series at `0`. Because SGBM edge distributions depend on torus positions only through Haar integrals on `T^d`, modifying `F_in` or `F_out` on a Lebesgue-null set (such as `{0}`) leaves `sgbmJointMeasure`, `expectedDensity`, and `realFourierCoeff` unchanged (`errata_limitingDensity_no_fourier_inversion_at_zero`). Theorems 2.1–2.4 and 5.1–5.2 are proved without pointwise assumptions at `0`.
5. **Torus wrap-around for large GBM radii in Appendix Lemma A.2 (`arXiv:2508.00893v1`):**
   When `r ≥ 1 / 2`, the `L^∞` ball `{x ∈ T^d : ‖x‖_∞ ≤ r}` covers the entire flat unit torus `T^d` (`gbmKernel_eq_one_of_half_le`), so `gbmKernel r ≡ 1`. Consequently, on the full 2D sector `1 / 2 ≤ r_out < r_in`, both `F_in ≡ 1` and `F_out ≡ 1`, giving `μ_in - μ_out = 0` and `F̂_in(z) = F̂_out(z) = 0` for every `z ≠ 0` so the first spectral separation condition Eq. (10) fails (`errata_lemmaA3_large_radii`); thus the bad-parameter set has Lebesgue measure at least `1 / 8` on `(0, 1)²` and infinite 2D Lebesgue measure `⊤` on `ℝ₊²` (`errata_lemmaA3_Rplus_infinite_measure`). Restricting to the non-overlapping torus regime `(r_in, r_out) ∈ (0, 1 / 2)²` with `r_out < r_in` and including both separation conditions Eqs. (10)–(11) (`gbmBadParams`) restores both the sinc product formula (`realFourierCoeff_gbmKernel`) and Lebesgue measure zero (`gbm_bad_params_measure_zero`). (Similarly, in Appendix Lemma A.1, the product upper limit is the dimension `d` rather than `k`, and in Eq. (21) the count `|S(α)| = p` tracks cyclic disagreements `m - |S(α)| = p`.)
6. **Plurality vs. strict majority in Algorithm 2 and Theorems 1.2(c), 2.3(c) (`arXiv:2508.00893v1`):**
   While the prose of Theorems 1.2(c) and 2.3(c) informally says "if most neighbors `j` of `i` in `G` satisfy `σ_hat_j = m`", Algorithm 2 uses neighbor plurality (`arg max_{ℓ ∈ [k]} ∑_j A_{ij} 1(σ_tilde_j = ℓ)`, also restoring the adjacency factor `A_{ij}` omitted in the Algorithm 2 display and present in the proof of Theorem 5.2). For `k ≥ 3`, a vertex can have a strict plurality in its true community without having an absolute majority (`> deg(v) / 2`) of neighbors (`errata_plurality_vs_majority`). Using `localRefinement` gives exact recovery for all `k ≥ 2` (`strong_consistent`) and reduces to strict majority when `k = 2` (`thm_main_avrachenkov`).

## Source & Attribution

- **Source paper:** *Multi-Community Spectral Clustering for Geometric Graphs*, by Luiz Emilio Allem, Konstantin Avrachenkov, Carlos Hoppen, Hariprasad Manjunath, and Lucas Siviero Sibemberg (`arXiv:2508.00893v1`, https://arxiv.org/abs/2508.00893).
- **Copyright and license of source paper:** Original paper copyright (c) 2025 the author(s), licensed under the Creative Commons Attribution 4.0 International License (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of warranties (§5):** The source material and this formalization are provided "as is", without warranty of any kind, express or implied, including without limitation warranties of merchantability, fitness for a particular purpose, or non-infringement.
- **Adaptation notice:** This Lean 4 formalization is an AI-authored mathematical adaptation produced by Google DeepMind and distributed under the Apache-2.0 license. No endorsement by the original authors is implied.
