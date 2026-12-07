# Formalization of `arXiv:2502.00882v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Worth Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing* under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *Worth Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing*
- **Author(s)**: Gil Goldshlager, Jiang Hu, Lin Lin
- **Copyright**: Copyright © 2025 Gil Goldshlager, Jiang Hu, Lin Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00882 (`arXiv:2502.00882v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All declarations reside inside `namespace Papers.arxiv_2502_00882` and use canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Matrix`, `EuclideanSpace ℝ`, `Matrix.pinv`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.minPosSingularValue`, `Matrix.l2CondNumber`, `Matrix.pinvL2CondNumber`, `Matrix.rowSubmatrix`, `Matrix.uniformSubsetSketchPMF`, `stdGaussianMatrix`, `multivariateGaussian`, `matrixNormalMeasure`, `nonsingularWishartMeasure`, `wishartMinEigenvalue`, `gramSym`).

The formalization covers Sections 2–5 and Appendices A–E of `arXiv:2502.00882v3`:
- **Section 2 & Appendix A**: Generalized randomized block iteration (`alg:gen`), weighted least-squares target `x^{(ρ)}` and residual `r^{(ρ)}` (`eq:xrh`), error recursion (`eq:it_nice`), row-space invariance (`lemma:range`), `P̄` contraction (`lemma:P`), residual and bias bounds (`lemma:res`), filtration adaptedness and conditional expectation contraction (`lemma:expect`), and tail-averaged mean-square bounds (`lemma:tail`).
- **Section 3 & Appendix B**: Uniform Randomized Block Kaczmarz without preprocessing (`thm:rbk`, `lemma:rbk`), including convergence in expectation, `O(1 / (T - T_b))` tail-averaged MSE (for `A ≠ 0`, ensuring `0 < α`), general-position bounds on `κ(W̄)`, `‖r^{(ρ)}‖`, `‖x^{(ρ)} - x^*‖`, and `V`, plus the `3 × 2` isosceles counterexample (`prop:rbk_fail`, `eq:isosceles`, `thm:no-go`) demonstrating fourfold divergence as `ε → 0⁺`.
- **Section 4 & Appendix B**: Statistical least squares with Gaussian data (`eq:stat_ls`, `thm:rbk_gaussian`), spectral lower bound `eq:alpha-bound` (with `C_{n,k} → 1`), inverse-Wishart variance bound `eq:variance-gauss`, polynomial-decay comparison against mSGD (`coro:gauss`), and an explicit `n = 12, k = 6, β = 2` intended-domain witness. In the formalization:
  - `rbk_gaussian_convergence_of_rowBlock` and `rbk_gaussian_convergence_of_stdGaussian` take `1 ≤ k` and `k + 2 ≤ n` so that `𝔼‖(Z₁ Lₙᵀ)⁺‖² < ∞`;
  - `rbk_gaussian_theorem` takes `6 ≤ k` and `2k ≤ n` for the inverse-Wishart variance bound `eq:variance-gauss`;
  - `coro_gauss` and `msgd_spectral_rate_le` model `"for convergent step sizes"` of mSGD via the explicit second-moment contraction hypothesis `𝔼‖(I - (η/k) Aᵀ A) v‖² ≤ ‖v‖² - η ⟪v, Q_n v⟫`.
- **Section 5 & Appendix C**: Regularized Block Kaczmarz (`ReBlocK-U`, `thm:reblock`, `lemma:reblock`) with general-data conditioning, residual, bias, and variance bounds independent of general-position assumptions (with `A ≠ 0` in `reblock_main_theorem` so `0 < α`), plus recovery (`‖r^{(ρ)}(ε)‖, ‖x^{(ρ)}(ε) - x^*(ε)‖, V(ε) → 0`) on the isosceles family.
- **Appendix D**: Noisy statistical linear regression (`eq:noisy_prob`) with zero-mean `L²` measurement noise `νz`, non-trivial row distribution `νa` (`¬ (∀ᵐ a ∂νa, a = 0)`), `k ≥ 1` i.i.d. row/noise draws per step, fixed-point recovery `x^{(ρ)} = x^*` (under `x_ρ - x^* ∈ range(P̄)`, plus finite-matrix specialization `weightedLSSol_noisy_finite_eq_self` when `range(P̄) = range(Aᵀ)`), and convergence/variance bounds for RBK-U (`thm:rbk_noisy`, assuming `Integrable (fun X ↦ ‖X.pinv‖ ^ 2) (rowBlockMeasure k νa)` and bounding `V ≤ (∫ ‖X⁺‖² dνA) · σ_z²` with `σ_z² = k ∫ r² dνz`) and ReBlocK-U (`thm:reblock_noisy`, unconditionally bounding `V ≤ (1 / (4 λ k)) σ_z²`), plus a concrete `3 × 2` symmetric-noise witness.
- **Appendix E**: ReBlocK with regularized `k`-DPP sampling (`eq:dpp`, `thm:dpp`), exact expected-weight diagonalization (`eq:53`), zero-bias recovery `x^{(ρ)} = x^*`, variance bound, and tail-spectrum lower bound on `α` (`eq:alpha`).

Section 6 (`sec:ngd`) and Appendices F–G (`app:synth`, `app:nn`) present motivation and empirical CPU/GPU numerical experiments without formal theorem statements.

## Module Inventory

| Paper Section / Labels | Module | Main Declarations |
| :--- | :--- | :--- |
| Entrypoint | `Papers/arxiv_2502_00882.lean` | Public re-export of all 12 modules |
| Sec 2 (`alg:gen`, `eq:xrh`, `eq:it_nice`), App A (`lemma:range`, `lemma:P`, `lemma:res`) | `Papers/arxiv_2502_00882/GeneralizedFramework.lean` | `maxRowNormSq`, `genWeightMatrix`, `genProjMatrix`, `weightedLSSol`, `weightedResidual`, `genIterate`, `randBlockIterate`, `tailAverage`, `genIterate_mem_range_transpose`, `norm_one_sub_pow_le_of_mem_range`, `weightedResidual_norm_sq_le`, `weightedLSSol_sub_lsSol_norm_le` |
| App A (`lemma:expect`) | `Papers/arxiv_2502_00882/ConditionalExpectation.lean` | `sampleFiltration`, `randBlockIterate_stronglyMeasurable`, `randBlockIterate_condExp_sub`, `genIterate_condExp_sub`, `integral_genIterate_sub` |
| App A (`lemma:tail`, `eq:mse_sum`) | `Papers/arxiv_2502_00882/TailAveraging.lean` | `tailAverage_randBlockIterate_norm_sq_expect_le`, `tailAverage_norm_sq_expect_le`, `generalizedFramework_witness_three_two` |
| Sec 3 (`sec:rbku`, `thm:rbk`), App B (`lemma:rbk`) | `Papers/arxiv_2502_00882/UniformRBK.lean` | `rbkMassMatrix`, `rbkStepVariance`, `rbk_norm_sq_expect_le`, `uniformRBK_expectedProjMatrix_props`, `uniformRBK_expect_norm_le`, `uniformRBK_tailAverage_norm_sq_expect_le`, `uniformRBK_generalPosition_bounds` |
| Sec 5 (`sec:reblock`, `thm:reblock`), App C (`lemma:reblock`) | `Papers/arxiv_2502_00882/ReBlocK.lean` | `reblockMassMatrix`, `reblock_iterate_norm_sq_expect_le`, `reblock_expectation_converge`, `reblock_tailAverage_converge`, `reblock_unconditional_bounds`, `reblock_main_theorem` |
| Sec 3 (`prop:rbk_fail`, `eq:isosceles`, `thm:no-go`), Sec 5 Corollary | `Papers/arxiv_2502_00882/IsoscelesCounterexample.lean` | `isoscelesMat`, `isoscelesRhs`, `isosceles_rbk_weightedLSSol_eq`, `isosceles_rbk_no_go`, `isosceles_reblock_corollary` |
| App D (`eq:noisy_prob`, `app:noisy`) | `Papers/arxiv_2502_00882/NoisyRegression.lean` | `noisyRegressionRisk`, `noisyRegressionRisk_eq_add_noise_var`, `isGlobalMin_noisyRegressionRisk`, `noisy_zero_bias_and_fixedPoint`, `noisy_fixedPoint_eq_star`, `weightedLSSol_noisy_finite_eq_self`, `rowBlockMeasure`, `noiseBlockMeasure`, `expectedBlockProj`, `noisyStepVariance`, `expectedBlockProj_props`, `posDef_expectedBlockProj_of_cov_posDef`, `noisy_unified_convergence` |
| App D (`thm:rbk_noisy`, `thm:reblock_noisy`) | `Papers/arxiv_2502_00882/NoisyLeastSquares.lean` | `reblock_noisy_stepVariance_le`, `rbk_noisy_iterate_norm_sq_expect_le`, `rbk_noisy_main_theorem`, `reblock_noisy_iterate_norm_sq_expect_le`, `reblock_noisy_main_theorem`, `noisyLeastSquares_witness_three_two` |
| Sec 4 (`eq:alpha-bound`), App B | `Papers/arxiv_2502_00882/GaussianRBKSpectral.lean` | `gaussianRBKRateConst`, `expectedGaussianProj`, `posDef_expectedGaussianProj`, `minPosSingularValue_expectedGaussianProj_ge` |
| Sec 4 (`eq:stat_ls`), App B | `Papers/arxiv_2502_00882/GaussianRBKStat.lean` | `gaussianStatRisk`, `gaussianStatLSSol`, `exists_lowerTriangular_cholesky_partition`, `gaussianRowBlockMeasure`, `integrable_l2_opNorm_pinv_sq_stdGaussianMatrix_mul`, `gaussianRBK_moment_conditions` |
| Sec 4 (`thm:rbk_gaussian`, `eq:variance-gauss`, `coro:gauss`), App B | `Papers/arxiv_2502_00882/GaussianRBK.lean` | `gaussianRBKStepVariance`, `rbk_gaussian_theorem`, `polyDecayRateConst`, `rbk_gaussian_polyDecay_rate_ge`, `msgd_spectral_rate_le`, `coro_gauss`, `rbk_gaussian_witness` |
| App E (`app:dpp`, `eq:dpp`, `eq:53`, `eq:alpha`, `thm:dpp`) | `Papers/arxiv_2502_00882/DPPSampling.lean` | `kDppPMF`, `dpp_expectedWeightMatrix_eq`, `dpp_minPosSingularValue_ge`, `dppLimitVar_le`, `dpp_main_theorem` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2502_00882'
```

## Formalization Notes

Formalization of Gil Goldshlager, Jiang Hu, and Lin Lin, *Worth Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing* (`arXiv:2502.00882v3`).
