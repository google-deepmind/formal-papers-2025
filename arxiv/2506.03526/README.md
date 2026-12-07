# A randomized progressive iterative regularization method for data fitting problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dakang Cen, Wenlong Zhang, and Junbin Zhong, *"A randomized progressive iterative regularization method for data fitting problems"* (`arXiv:2506.03526v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below refer to the compiled LaTeX source `2025_data_fitting_01.tex` (`arXiv:2506.03526v1`, submitted `2025-06-04`, updated `2025-06-05`). Compiling Lean 4 counterexamples on genuine carriers appear in [`Errata.lean`](Papers/arxiv_2506_03526/Errata.lean), and the amended statements appear in [`TikhonovTransform.lean`](Papers/arxiv_2506_03526/TikhonovTransform.lean), [`SpectralFilter.lean`](Papers/arxiv_2506_03526/SpectralFilter.lean), [`StochasticEstimate.lean`](Papers/arxiv_2506_03526/StochasticEstimate.lean), and [`Parametrization.lean`](Papers/arxiv_2506_03526/Parametrization.lean).

### 1. Unsquared misfit norm in eq. `(5.1)` (Section 5, Theorem 5.1, line 454)

- **Compiled source**: Equation `(5.1)` writes the objective
  `min_{\hat{p} ∈ ℝ^n} ‖Q \hat{p} - q^e‖ + λ ‖\hat{p}‖^2`
  (omitting the square on `‖Q \hat{p} - q^e‖`), while the proof (eq. `(5.2)`, line 466) characterizes `\hat{p^*} = (Q^T Q + λ I)^{-1} Q^T q^e` via the variational equation of the squared Tikhonov functional `‖Q \hat{p} - q^e‖^2 + λ ‖\hat{p}‖^2`.
- **Counterexample (`erratum_sec5_un_squared_misfit_not_stationary`)**: For `Q = I_2` (satisfying `SpectralDecayAssumption Q 4 2`), `q^e = (2, 0)`, and `λ = 1`, the ridge vector `\hat{p^*} = (1, 0)` has unsquared objective `‖(1, 0) - (2, 0)‖₂ + 1 · ‖(1, 0)‖₂^2 = 2`, whereas `(1/2, 0)` achieves `3/2 + 1/4 = 7/4 < 2`.
- **Formalization repair**: `isUniqueMin_tikhonovTransformed` and `tikhonovTransformed_variational_eq` in [`TikhonovTransform.lean`](Papers/arxiv_2506_03526/TikhonovTransform.lean) use the squared misfit objective `euclidNormSq (Q *ᵥ p - qNoisy) + lam * euclidNormSq p`.

### 2. Missing lower bound on decay exponent `α` in Assumption 1 (Section 5, lines 448 & 456–460)

- **Compiled source**: Assumption 1 assumes `ρ_k ≤ C k^{-α}` (`k = 1, ..., n`) without specifying `α > 0`. If `α < 0`, `λ^{-1/α}` vanishes as `λ → 0^+`, making the stated bound of Theorem 5.1 converge to `0` while the estimation variance remains bounded away from `0`.
- **Counterexample (`erratum_sec5_alpha_neg_counterexample`)**: With `Q = I_1`, `C = 1`, `α = -1` (satisfying `SpectralDecayAssumption Q 1 (-1)`), `pBar = (1)`, `ε = 0`, and unit-variance Rademacher noise `e` (`σ² = 1`), for every `λ₀ > 0` and every `C' > 0`, taking `0 < λ ≤ min(λ₀/2, 1/2, 1/(9 C'))` gives `C' λ ‖pBar‖^2 + C' (1 / λ^{-1}) = 2 C' λ ≤ 2/9`, whereas `𝔼[‖Q \hat{p^*} - Q pBar‖^2] = (λ^2 + 1) / (1 + λ)^2 ≥ 4/9 > 2/9`.
- **Formalization repair**: `stochastic_error_estimate_of_pos_alpha` explicitly assumes `0 < α` (recovering the existential Theorem 5.1 bound across all `α > 0`), and `stochastic_error_estimate` assumes `1 < α` for the explicit `n`-independent constant `C_tot`.

### 3. Divergence of the tail integral for `0 < α ≤ 1` in the proof of Theorem 5.1 (Section 5, unnumbered display, lines 448 & 527–529)

- **Compiled source**: The proof of Theorem 5.1 bounds `∑_{k=1}^n (1 + λ k^α)^{-1}` by the improper integral `∫_1^∞ (1 + λ t^α)^{-1} dt` (unnumbered display, lines 527–529) without requiring `α > 1`.
- **Counterexample (`erratum_sec5_alpha_le_one_divergent_integral`)**: For any `λ > 0` and `α ≤ 1` (in particular `0 < α ≤ 1`, e.g. `α = 1`), `(1 + λ t^α)^{-1} ≥ (1 + λ)^{-1} t^{-1}` on `(1, ∞)`, so `∫_1^∞ (1 + λ t^α)^{-1} dt` diverges (`¬ IntegrableOn`).
- **Formalization repair**: `spectralFilterSum_le_rpow` ([`SpectralFilter.lean`](Papers/arxiv_2506_03526/SpectralFilter.lean)) and `stochastic_error_estimate` ([`StochasticEstimate.lean`](Papers/arxiv_2506_03526/StochasticEstimate.lean)) explicitly require `1 < α`, while `stochastic_error_estimate_of_pos_alpha` handles `0 < α ≤ 1` separately via direct finite-sum estimates.

### 4. Omission of the `k = 1` term in the proof of Theorem 5.1 (Section 5, unnumbered display, lines 525–527)

- **Compiled source**: The unnumbered display in the proof of Theorem 5.1 (lines 525–527) states `∑_{k=1}^n (1 + λ k^α)^{-1} ≤ ∫_1^∞ (1 + λ t^α)^{-1} dt`. Because `t ↦ (1 + λ t^α)^{-1}` is decreasing, `∫_1^∞ (1 + λ t^α)^{-1} dt` only bounds the sum starting at `k = 2`, omitting the `k = 1` term `(1 + λ)^{-1} ≤ 1`.
- **Counterexample (`erratum_sec5_integral_drops_first_term`)**: At `C = 1`, `α = 2`, `λ = 1`, `n = 3`, `∑_{k=1}^3 (1 + k^2)^{-1} = 1/2 + 1/5 + 1/10 = 4/5 = 0.8`, whereas `∫_1^∞ (1 + t^2)^{-1} dt = π / 4 < 3.15 / 4 = 0.7875 < 0.8`.
- **Formalization repair**: `spectralFilterSum_le_rpow` in [`SpectralFilter.lean`](Papers/arxiv_2506_03526/SpectralFilter.lean) separates the head terms `k < N` from the integrable tail `N ≤ k`, obtaining `C^{1/α} (1 + 2^{α - 1} / (α - 1)) λ^{-1/α}`.

### 5. Truncated bias sum `∑_{i=1}^n ε_i^2` in place of `∑_{i=1}^m ε_i^2` (Section 5, Theorem 5.1 & Remark 5.1, lines 458, 491, 506, 514, 546, 550–552)

- **Compiled source**: Throughout Section 5 (where `q^e = A pBar + ε + e ∈ ℝ^m` and Remark 5.1 explicitly notes `m > n`), the bias error sum is printed as `∑_{i=1}^n ε_i^2` (summing only to `n` instead of `m`), including inside Theorem 5.1 and Remark 5.1.
- **Counterexample (`erratum_sec5_remark_missing_tail_bias`)**: For `m = 2 > n = 1`, `A = [[1], [1]]`, `Γ = B = 1`, `pBar = (1)`, `α = 2`, `C = 2`, and unit-variance i.i.d. Rademacher noise (`σ² = 1`), for every `C' > 0` and every `λ > 0`, choosing `ε = (0, E)` with sufficiently large `E` satisfies `∑_{i=1}^1 ε_i^2 = 0 < σ²` while violating the truncated Remark 5.1 MSE inequality.
- **Formalization repair**: `stochastic_error_estimate`, `stochastic_error_estimate_of_pos_alpha`, `remark_unnormalized_mse_bound`, `remark_normalized_mse_bound`, and `remark_optimalRegParam_mse_bound` in [`StochasticEstimate.lean`](Papers/arxiv_2506_03526/StochasticEstimate.lean) use the full data-space norm `euclidNormSq eps = ∑ i : Fin m, (eps i)^2`.

### 6. Sign convention for the Dirichlet difference matrix `Γ` (Section 5, lines 440, 548 vs. Section 7, lines 642–651, 797–819)

- **Compiled source**: Section 5 (lines 440 and 548) states that `Γ` is positive definite, while Section 7 defines `Γ = C · tridiag(1, -2, 1)` (`C > 0`), which is negative definite.
- **Counterexample (`erratum_sec5_dirichlet_negative_definite`)**: For all `n` and `C > 0`, `¬ (dirichletDiff2 (n + 1) C).PosDef` (the first standard basis vector yields quadratic form `-2 C < 0`), while `(-dirichletDiff2 (n + 1) C).PosDef`, `IsUnit (dirichletDiff2 (n + 1) C)`, and `((dirichletDiff2 (n + 1) C)ᵀ * dirichletDiff2 (n + 1) C).PosDef` hold.
- **Formalization repair**: Section 5 results require only `Γ * B = 1` with `IsUnit B` (matching the change of variables `Q = A B` on line 441), accommodating both positive-definite and negative-definite nonsingular `Γ`.

## Source & Attribution

- **Title**: *A randomized progressive iterative regularization method for data fitting problems*
- **Authors**: Dakang Cen, Wenlong Zhang, Junbin Zhong
- **Copyright**: Copyright © 2025 Dakang Cen, Wenlong Zhang, Junbin Zhong (retained under CC BY 4.0).
- **Source**: `arXiv:2506.03526v1` (`arXiv math.NA (2025)`, submitted `2025-06-04`, updated `2025-06-05`; LaTeX source `2025_data_fitting_01.tex`), [https://arxiv.org/abs/2506.03526](https://arxiv.org/abs/2506.03526)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2506_03526.lean`, `Papers/arxiv_2506_03526/*.lean`, `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, algorithms, theorems, and counterexamples of the preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

All mathematical definitions, algorithms, and theorems from Sections 2–7 of the compiled preprint `2025_data_fitting_01.tex` are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms.

- The numerical plots and multi-run empirical runtime comparisons in Section 7 (`Figures 1–12`) are empirical computer experiments rather than formal theorems, while the exact curve/surface parametrizations (chord-length parametrizations, clamped cubic B-spline knots, Examples 7.1–7.3, Dirichlet second-order difference matrices `Γ`, and relative fitting errors `E_k(λ)`) are formalized and checked on concrete witnesses.
- Section 5 exhibits several statement and proof discrepancies in the compiled preprint (eq. `(5.1)`, Assumption 1, the unnumbered integral estimate in the proof of Theorem 5.1 on lines 525–529, `∑_{i=1}^n ε_i^2` vs. `∑_{i=1}^m ε_i^2`, and the sign of `Γ`); see `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2506_03526/Errata.lean) for compiling counterexamples and amended statements.

## Module Mapping

| Source Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Shared definitions (Sections 2–7) | [`Defs.lean`](Papers/arxiv_2506_03526/Defs.lean) | `fittingCurve`, `fittingSurface`, `collocationMatrix`, `euclidNormSq`, `scaledVecNormSq`, `scaledMatNormSq`, `augCurveMatrix`, `augSurfaceTarget`, `BlockPartition`, `curveTikhonovSol`, `surfaceTikhonovSol`, `tikhonovTransformedSol`, `lambdaNormSq`, `spectralEigenvalue`, `dirichletDiff2` |
| Sections 2–3 (augmented least squares & sampling PMFs) | [`Foundations.lean`](Papers/arxiv_2506_03526/Foundations.lean) | `fittingCurve_eq_collocation_mulVec`, `fittingSurface_eq_collocation_mul`, `augCurve_norm_sq_eq`, `augCurve_frobenius_sq_eq`, `augSurface_frobenius_sq_eq`, `sum_colBlockSubmatrix_mul_transpose`, `sum_frobenius_norm_sq_colBlockSubmatrix`, `rpiaBlockPMF` |
| Sections 2–4 (one-step RPIA updates & residual transitions) | [`RpiaStep.lean`](Papers/arxiv_2506_03526/RpiaStep.lean) | `regRpiaCurveStep`, `regRpiaCurveStep_zero_lam`, `aug_mulVec_regRpiaCurveStep_sub`, `regRpiaSurfaceStep`, `regRpiaSurfaceStep_zero_lam`, `aug_mul_regRpiaSurfaceStep_sub` |
| Sections 4–6 (Gram positivity & spectral contractions) | [`SpectralContraction.lean`](Papers/arxiv_2506_03526/SpectralContraction.lean) | `posDef_transpose_mul_self_of_injective`, `posDef_transpose_mul_self_add_smul_gram`, `posDef_one_add_smul_gram`, `tendsto_one_sub_inv_frobSq_smul_gram_pow`, `tendsto_one_sub_inv_frobSq_smul_kronecker_pow` |
| Section 4.1 (Algorithm 1 & Theorem 4.1) | [`CurveConvergence.lean`](Papers/arxiv_2506_03526/CurveConvergence.lean) | `regRpiaCurveIter`, `rpiaCurveMeasure`, `isLeastSquares_curve_iff_normal`, `isUniqueMin_leastSquaresCurve`, `tendsto_expectation_regRpiaCurveIter`, `tendsto_expectation_regRpiaFittingCurve`, `tendsto_expectation_regRpiaFittingCurve_collocation` |
| Section 4.2 (Algorithm 2 expectation recurrence) | [`SurfaceExpectation.lean`](Papers/arxiv_2506_03526/SurfaceExpectation.lean) | `regRpiaSurfaceIter`, `regRpiaSurfaceIter_zero_lam`, `rpiaSurfaceMeasure`, `sum_rpiaBlockPMF_surface_outer`, `expectation_aug_sub_regRpiaSurfaceIter_succ`, `expectation_regRpiaSurfaceIter_vec_eq`, `expectation_regRpiaSurfaceIter_eq` |
| Section 4.2 (Theorem 4.2 convergence & uniqueness) | [`SurfaceConvergence.lean`](Papers/arxiv_2506_03526/SurfaceConvergence.lean) | `tendsto_expectation_regRpiaSurfaceIter`, `tendsto_expectation_regRpiaFittingSurface`, `isLeastSquares_surface_iff_normal`, `isUniqueMin_leastSquaresSurface`, `tendsto_expectation_regRpiaFittingSurface_collocation` |
| Section 5 (two-step denoising, change of variables, spectral energy bound) | [`TikhonovTransform.lean`](Papers/arxiv_2506_03526/TikhonovTransform.lean) | `twoStepDenoiseVec_isUniqueMin`, `twoStepFitSol_isUniqueMin`, `isUniqueMin_curveTikhonov`, `tikhonovTransformedSol_mulVec_eq`, `tikhonovTransformed_variational_eq`, `isUniqueMin_tikhonovTransformed`, `sq_dotProduct_mulVec_le_lambdaNormSq_mul_spectral`, `euclidNormSq_tikhonovTransformed_sub_le` |
| Section 5 (Assumption 1, spectral filter integral & noise projection) | [`SpectralFilter.lean`](Papers/arxiv_2506_03526/SpectralFilter.lean) | `SpectralDecayAssumption`, `spectralFilterSum_le_rpow`, `integral_sq_dotProduct_add_le`, `integral_euclidNormSq_tikhonov_sub_le_of_filter` |
| Section 5 (Theorem 5.1, Remark 5.1 & optimal `λ`) | [`StochasticEstimate.lean`](Papers/arxiv_2506_03526/StochasticEstimate.lean) | `stochastic_error_estimate`, `stochastic_error_estimate_iid`, `stochastic_error_estimate_of_pos_alpha`, `remark_unnormalized_mse_bound`, `remark_normalized_mse_bound`, `optimalRegParamBalance_pow`, `remark_optimalRegParam_mse_bound` |
| Section 6 (Tables 6.1–6.2 self-consistent algorithms) | [`SelfConsistent.lean`](Papers/arxiv_2506_03526/SelfConsistent.lean) | `isUniqueMin_surfaceTikhonov`, `selfConsistentInitParam`, `selfConsistentCurveIter`, `selfConsistentCurveStep_pow`, `selfConsistentSurfaceIter`, `selfConsistentSurfaceStep_pow`, `selfConsistentStop`, `runSelfConsistentSeq` |
| Section 7 (chord-length & B-spline setup, `Γ`, Examples 7.1–7.3) | [`Parametrization.lean`](Papers/arxiv_2506_03526/Parametrization.lean) | `pointDist_eq_dist`, `chordLengthParams`, `surfaceChordParamsU`, `surfaceChordParamsV`, `cubicBSplineKnots`, `cubicBSplineKnots_interior`, `sum_cubicBSplineClampedBasis_eq_one`, `initCurveCtrlPts`, `initSurfaceCtrlPts`, `posDef_neg_dirichletDiff2`, `roseCurvePolar`, `blobCurvePolar`, `boySurface`, `curveFittingError`, `surfaceFittingError` |
| Section 5 discrepancies & counterexamples | [`Errata.lean`](Papers/arxiv_2506_03526/Errata.lean) | `erratum_sec5_un_squared_misfit_not_stationary`, `erratum_sec5_alpha_neg_counterexample`, `erratum_sec5_alpha_le_one_divergent_integral`, `erratum_sec5_integral_drops_first_term`, `erratum_sec5_remark_missing_tail_bias`, `erratum_sec5_dirichlet_negative_definite` |
| Full paper re-export | [`../arxiv_2506_03526.lean`](Papers/arxiv_2506_03526/) | Re-exports all 13 leaf modules above |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2506_03526
lake exe axioms --module Papers.arxiv_2506_03526
```
