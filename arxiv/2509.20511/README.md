# Recovery Theory for Diffusion Priors (`arXiv:2509.20511v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Oscar Leong and Yann Traonmilin, *A Recovery Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm* (`arXiv:2509.20511v1`).

## Formalization Notes

During formalization of Oscar Leong and Yann Traonmilin, *A Recovery Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm* (`arXiv:2509.20511v1`), six discrepancies were identified between the literal compiled statements in the source archive and what holds under the paper's standing assumptions. Each discrepancy is backed by a genuine-carrier counterexample proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2509_20511/Errata.lean) or [`ErrataConvex.lean`](Papers/arxiv_2509_20511/ErrataConvex.lean), together with a sharp amended theorem.

### 1. `cor:linear_convergence` (`sections/sec-theory.tex:89-93`, `aistats-version-supp.tex:184-223`)

- **Compiled statement**: Assumes exponential decay of the unit-sphere operator norm `‖P^n - P_Σ‖_op = sup_{‖x‖ = 1} ‖P^n(x) - P_Σ(x)‖ ≤ O(e^{-cn})` (`sections/sec-background-related-work.tex:17`) and concludes `‖x_n - \hat{x}‖ ≤ C (δ β)^{n/2} + D e^{-(c/2)n}`. In the proof (`aistats-version-supp.tex:191`), `‖P^n(x_n) - P_Σ(x_n)‖` is bounded above by `‖P^n - P_Σ‖_op ‖x_n‖`, which only holds on the unit sphere unless `P^n - P_Σ` is positively homogeneous.
- **Counterexample (`erratum_linear_convergence` in `Errata.lean`)**: Take `d = m = 1`, `Σ = ℝ`, `P_Σ = id`, `A = √(1/2) I`, `μ = 1` (`δ = 1/2`, `β = 1`), `\hat{x} = 1`, `x₀ = 3`, and the smooth nonlinear map `P_n(z) = (1 + (‖z‖² - 1)²) z`. Since `P_n(z) = z` on the unit sphere, `‖P_n - P_Σ‖_op = 0 ≤ e^{-n}`, yet `‖x_n - \hat{x}‖ ≥ 2` for all `n`.
- **Amended form (`linear_convergence_of_radialBound`, `linear_convergence_of_radialOpNorm` in `GeneralConvergence.lean`)**: Replacing the unit-sphere norm with either the pointwise radial bound `‖P_n(z) - P_Σ(z)‖ ≤ M e^{-cn} ‖z‖` or `radialOpNorm (P_n - P_Σ) ≤ M e^{-cn}` together with `P_n(0) = P_Σ(0)` yields the stated linear convergence rate.

### 2. `claim:convex-projection` & `prop:uniform-convex` (`aistats-version-supp.tex:231-235`, `sections/sec-theory.tex:103-105`)

- **Compiled statements**:
  1. Neither statement constrains the upper range of `σ`: for `σ ≥ 1`, `log(1/σ) ≤ 0`, so `√(σ² log(1/σ))` is `0` (in real-valued `Real.sqrt`) or undefined, and even on `σ ∈ (0, 1)` the RHS tends to `0` as `σ → 1⁻` while `‖D_σ - P_Σ^⊥‖_op` remains bounded away from `0`.
  2. When `R_Σ = sup_{z ∈ Σ} ‖z‖ < 1`, omitting `max 1 R_Σ²` makes the RHS scale like `R_Σ² σ² log(1/σ)` while for `‖y‖ = 1` the left-hand side can scale like `R_Σ²` unless `σ` depends on `R_Σ`, because `sSup` norm bounds in Step 3 (`aistats-version-supp.tex:307-321`) implicitly bounded `1` and `R²` uniformly.
  3. Notice also that `prop:uniform-convex` writes `s² R_Σ` in the radicand whereas `claim:convex-projection` derives `s R_Σ²` (for `‖x‖ = 1`, `max 1 (dist x Σ)^s = 1` because `0 ∈ Σ`).
- **Counterexamples (`ErrataConvex.lean`)**:
  - `erratum_claim_convex_projection_sigma_one` and `erratum_prop_uniform_convex`: for `d = 1`, `Σ = [-1, 1]`, and `σ → 1⁻`, `‖D_σ - P_Σ^⊥‖_op ≥ e^{-2}/8 > 0` while `σ² log(1/σ) → 0`.
  - `erratum_claim_convex_projection_small_radius`: for any `C > 0` and `σ₀ > 0`, taking small `σ ∈ (0, σ₀]` and `Σ = [-σ³, σ³] ⊂ ℝ¹` at `y = 1` gives `‖D_σ(y) - P_Σ^⊥(y)‖² ≥ (e^{-2}/4) R_Σ²`, exceeding `C (R_Σ² λ₁(Σ) / κ) σ² log(1/σ) = 2 C R_Σ² σ² log(1/σ)`.
- **Amended form (`claim_convex_projection_repaired`, `prop_uniform_convex_repaired` in `ConvexUniform.lean`)**: Restricting `0 < σ ≤ e⁻¹` (ensuring `log(1/σ) ≥ 1`), requiring `1 ≤ Module.finrank ℝ (affineSpan ℝ Σ).direction` (`s ≥ 1`) and `0 ∈ ri(Σ)` on finite-dimensional `E`, and scaling `R_Σ²` to `max 1 (R_Σ²)` with `s · max 1 (R_Σ²) · max 1 (dist(y, Σ))^s` yields explicit constant `64` (squared) / `8` (unit sphere).

### 3. `lem:technical-volume-est` (`aistats-version-supp.tex:329-335`)

- **Compiled statement**: Assumes only that `Σ` is compact, convex, contains the origin `0 ∈ Σ`, and has non-empty relative interior `(ri(Σ)).Nonempty`, then defines `r := sup {t > 0 : B_{aff(Σ)}(0, t) ⊆ Σ}` and `κ := κ_s (min{r, 1} / (2 max{R + r, 1}))^s > 0`. If `0` lies on the relative boundary `Σ \ ri(Σ)`, no ball around `0` is contained in `Σ`, so `r = 0` and `κ = 0`.
- **Counterexample (`erratum_technical_volume_est` in `ErrataConvex.lean`)**: In `d = 1`, `Σ = [0, 1]` is compact and convex with `0 ∈ Σ` and `(ri(Σ)).Nonempty` (`1/2 ∈ ri(Σ)`), yet `affineInradius Σ 0 = 0` and `intrinsicBallVolumeConst 1 0 R = 0`.
- **Amended form (`intrinsicBallVolumeLower_of_affineRadii`, `exists_intrinsicBallVolumeLower_of_isCompact` in `PaperLib/Geometry/Convex/IntrinsicBallVolume.lean`)**: Requiring positive intrinsic dimension `1 ≤ Module.finrank ℝ (affineSpan ℝ Σ).direction` (`s ≥ 1`) and strengthening `0 ∈ Σ` and `(ri(Σ)).Nonempty` to `0 ∈ intrinsicInterior ℝ Σ` ensures `0 < r` and `κ > 0`.

### 4. `cor:convex-convergence` (`sections/sec-theory.tex:108-112`, `aistats-version-supp.tex:352-356`)

- **Compiled statement**: Replaces the window maximum `max_{l ∈ [⌊n/2⌋, n]} σ_l √(log(1/σ_l))` in `th:conv_var_proj` with the pointwise evaluation `σ_n √(log(1/σ_n))` under a general vanishing noise schedule `σ_n → 0`.
- **Counterexample (`erratum_convex_convergence` in `ErrataConvex.lean`)**: On `d = m = 1`, `Σ = [-1, 1]`, `A = √(1/2) I`, `μ = 1`, `x₀ = \hat{x} = 1`, a strictly positive, strictly decreasing schedule `badConvexSchedule` (`σ_n → 0`) that plateaus near `s_k` until index `n = badBreak (k + 1)` and then drops sharply to `s_{k+1} = exp(-4 / s_k²)` causes `‖x_n - \hat{x}‖` to retain memory of scale `s_k` while `δ^{n/2} + σ_n √(log(1/σ_n))` is `O(s_k²)`.
- **Amended form (`convex_convergence_repaired` in `ConvexUniform.lean`)**: Keeping `max_{l ∈ [⌊n/2⌋, n]} σ_l √(log(1/σ_l))` preserves convergence for every positive schedule `σ_n → 0` and yields the geometric rate under geometric schedules (`convex_convergence_geometric`).

### 5. `th:local_convergence` (`aistats-version-supp.tex:631-636`)

- **Compiled statement**: States `‖x_{n₁+n} - \hat{x}‖ ≤ C₁ (√(δ β))^n ‖x_{n₁} - \hat{x}‖ + C₂ (e^{-c / σ_{n/2}²} + σ_{n/2}²)` once `x_{n₁} ∈ B(\hat{x}, C)`. Whenever `x_{n₁} = \hat{x}`, the factor `‖x_{n₁} - \hat{x}‖` annihilates the geometric contraction term `C₁ (√(δ β))^n`, forcing the residual `‖x_{n₁+n} - \hat{x}‖` to be bounded purely by `C₂ (e^{-c / σ_{n/2}²} + σ_{n/2}²)`. However, the shrinkage factor `1 / (1 + σ_k²)` in `P^k` perturbs `x_{n₁+1}` strictly away from `\hat{x}`, and the resulting discrepancy decays only at the linear rate `(δ β)^n`, which dominates a super-exponential noise schedule such as `σ_m = exp(-2^m)`.
- **Counterexample (`erratum_local_convergence` in `Errata.lean`)**: In `d = m = 2` with the two orthogonal coordinate axes `ℝ e₀, ℝ e₁`, uniform weights `(1/2, 1/2)`, `A = √(3/4) I`, `μ = 1` (`δ = 1/4`), `\hat{x} = e₀`, and `σ_m = exp(-2^m)`: by the intermediate value theorem on scalar iterations along `ℝ e₀`, for any `n₀` there exists an initialization `x₀ = α₀ e₀` such that `x_{n₀} = e₀ ∈ B(e₀, C)`. Then `x_{n₀ + 1} = y₁ e₀` with `y₁ < 1`, giving `1 - y_n ≥ (1 - y₁)(1/4)^{n-1}` while `C₁ (√(δ β))^n ‖x_{n₀} - e₀‖ = 0` and `(4^n) σ_{⌊n/2⌋}² → 0`.
- **Amended form (`local_convergence_repaired` in `GaussianMixtureConvergence.lean`)**: Dropping the factor `‖x_{n₁} - \hat{x}‖` (replacing it with the basin radius constant absorbed into `C₁`) and relaxing strict monotonicity from `StrictAnti σ` to `Antitone σ` yields the valid local convergence estimate inside `B(\hat{x}, C) ⊂ Ω_η` (while `erratum_local_convergence` provides a counterexample to the literal `th:local_convergence` claim even under `StrictAnti σ`).

### 6. `lem:continuity_argument` (`aistats-version-supp.tex:726-745`)

- **Compiled statement**: Defines `η_n^{L_n} = min_{l ∈ L_n, l ≠ k} (‖P_{E_l}^⊥(x_n) - x_n‖² - ‖P_{E_k}^⊥(x_n) - x_n‖²)` (with minimum over `L_n`) and claims `η_n^{L_n} → 0` implies `dist(x_n, F_{L_n}) → 0`. Taking `min_{l ∈ L_n}` only enforces proximity to one subspace in `L_n`, rather than all subspaces in `L_n` simultaneously.
- **Counterexample (`erratum_continuity_argument` in `Errata.lean`)**: In `d = 3` with the three coordinate axes `E_0, E_1, E_2`, `L_n = {0, 1, 2}`, and constant sequence `x_n = e₀ + e₁`, `x_n` is equidistant to `E_0` and `E_1` (so the minimum gap over `l ∈ L_n` vanishes identically), whereas every point in `F_{{0,1,2}}` has equal squared coordinates `v₀² = v₁² = v₂²`, giving `dist(x_n, F_{{0,1,2}}) ≥ √(2/3) > 0`.
- **Amended form (`tendsto_infDist_lrgmmFrontier_of_isCompact` in `GaussianMixtureConvergence.lean`, using `lrgmmGap` from `Defs.lean`)**: Defining the frontier gap via the maximum `sup_{l ∈ L_n}` (`lrgmmGap S (L n) (x n)`) matches the zero locus `F_{L_n}` and makes the continuity argument hold on compact sets (applied on the unit sphere in `global_convergence_gmm`).

## Source & Attribution

- **Title**: *A Recovery Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm*
- **Author(s)**: Oscar Leong, Yann Traonmilin
- **Copyright**: Copyright © 2025 Oscar Leong, Yann Traonmilin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20511 (`arXiv:2509.20511v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero `sorry`s.

- Every compiled mathematical definition, lemma, proposition, theorem, corollary, remark, and noise-schedule definition in the source archive (`arxiv-version-main.tex` through `\end{document}`, including `sections/` and `aistats-version-supp.tex`) is formalized.
- Numerical simulation plots (`fig:gmm-prior-convergence`, `fig:distance-to-subspaces`) are empirical visualizations outside formal theorem scope; the four experimental noise schedules in `sec-exps-arxiv.tex` and non-degenerate joint satisfiability witnesses for the main recovery theorems are formalized in [`SchedulesAndWitnesses.lean`](Papers/arxiv_2509_20511/SchedulesAndWitnesses.lean).
- Six statement discrepancies in the compiled preprint—concerning `cor:linear_convergence`, `claim:convex-projection`/`prop:uniform-convex`, `lem:technical-volume-est`, `cor:convex-convergence`, `th:local_convergence`, and `lem:continuity_argument`—are documented with genuine-carrier counterexamples and sharp amended theorems in `## Formalization Notes`.

## Shared Mathematical Foundations Reused

Paper-independent variational-analytic and convex-geometric foundations live in reusable library modules imported directly:

- `PaperLib.Optimization.VariationalAnalysis.NearestPoint`: `VariationalAnalysis.nearestPts`, `VariationalAnalysis.IsMetricProj`, existence for closed and closed convex sets.
- `PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz`: secant restricted isometry constant (`VariationalAnalysis.HasSecantRIC`, `secantRIC`), single-valued and set-valued restricted Lipschitz properties (`VariationalAnalysis.IsRestrictedLipschitzOn`, `IsRestrictedLipschitz`, `restrictedLipschitzConst`), `β = 1` for convex projections, and `β ≤ 2` for general metric projections.
- `PaperLib.Optimization.SparseSphere.Basic`: canonical $\ell_0$ support cardinality `EuclideanSpace.l0Norm` (`l0Norm_def`, `l0Norm_single_of_ne_zero`).
- `PaperLib.LinearAlgebra.TensorProduct.ModeProduct` & `PaperLib.Analysis.Matrix.SingularSubspacePerturbation`: orthonormal-column predicate `Matrix.IsOrthonormalCols` (`isOrthonormalCols_iff`, `le_of_fin`, `toLinearIsometry`, `toEuclideanLin_mul_transpose_eq_starProjection`).
- `PaperLib.MeasureTheory.Geometric.SubspaceBall`: canonical $s$-dimensional unit Euclidean ball volume `EuclideanSpace.unitBallVolume` (`unitBallVolume_def`, `unitBallVolume_one`, `unitBallVolume_pos`).
- `PaperLib.Geometry.Convex.IntrinsicBallVolume`: `Convex.affineInradius`, `Convex.affineOutradius`, `Convex.intrinsicBallVolumeConst`, Euclidean Hausdorff measure of balls in affine subspaces, and Ahlfors-type intrinsic ball volume lower bounds (`lem:technical-volume-est`).
- `PaperLib.Statistics.Resampling.Bootstrap`: uniform standard simplex `ProbabilityTheory.uniformStdSimplex`.
- `TauCeti.Probability.Distributions.Gaussian.{Affine,Density,Mixture.Multivariate}` and `TauCeti.Analysis.Matrix.EuclideanLin`: multivariate Gaussian measures, densities, mixtures, and Euclidean matrix linear maps.

## Module Structure

- [`Papers/arxiv-2509.20511.lean`](Papers/arxiv_2509_20511/): root export module importing all ten submodules.
- [`Defs.lean`](Papers/arxiv_2509_20511/Defs.lean): `gpgdOperator`, `gpgdVPIterates`, `unitSphereOpNorm`, `radialOpNormOn`, `radialOpNorm`, `convexUniformDenoiser`, `lrgmmSubspaceUnion`, `lrgmmCovMatrix`, `lrgmmNoisyCovMatrix`, `lrgmmNu`, `lrgmmWeight`, `lrgmmProjOp`, `lrgmmFrontier`, `lrgmmAwayFromFrontier`, `lrgmmGap`, `lrgmmMinGap`, and the four schedules `geomSchedule`, `linearSqSchedule`, `cosineSchedule`, `infGeomSchedule`.
- [`GeneralConvergence.lean`](Papers/arxiv_2509_20511/GeneralConvergence.lean): score-step equivalence (`scoreStep_eq_gpgdStep`, `gpgdVPIterates_one_eq_score_step`), one-step and unrolled bounds (`bound_iterates_gen2_step`, `bound_iterates_gen2`), `conv_var_proj` (`th:conv_var_proj`), `slow_convergence` (`cor:slow_convergence`), and repaired `linear_convergence_of_radialBound` / `linear_convergence_of_radialOpNorm` (`cor:linear_convergence`).
- [`ConvexUniform.lean`](Papers/arxiv_2509_20511/ConvexUniform.lean): Tweedie score formula for uniform measures on compact convex sets (`smul_gradient_log_convexUniformSmoothedDensity`, `convexUniformDenoiser_sub_proj_eq`), repaired projection bounds (`claim_convex_projection_repaired`, `prop_uniform_convex_repaired`), operator-norm convergence (`tendsto_unitSphereOpNorm_convexUniformDenoiser`), and GPGD-VP convergence rates (`convex_convergence_repaired`, `convex_convergence_geometric`).
- [`GaussianMixtureScore.lean`](Papers/arxiv_2509_20511/GaussianMixtureScore.lean): determinant and inverse covariance identities (`det_lrgmmNoisyCovMatrix`, `inner_inv_lrgmmNoisyCovMatrix`), LR-GMM noise convolution density and Tweedie score (`lrgmmConvolvedMeasure_eq_withDensity`, `tweedie_score_lrgmm`, `smul_gradient_log_lrgmm_eq`), limiting weights (`tendsto_lrgmmWeight_eq_zero_of_lt`, `tendsto_lrgmmWeight_eq_one_of_strict_max`, `tendsto_lrgmmWeight_equalDim`), and limiting projection (`tendsto_lrgmmProjOp_unique`, `tendsto_lrgmmProjOp_equalDim`).
- [`GaussianMixtureConvergence.lean`](Papers/arxiv_2509_20511/GaussianMixtureConvergence.lean): restricted radial norm estimates on `lrgmmAwayFromFrontier` (`radialOpNormOn_lrgmmAwayFromFrontier_le`, `radialOpNormOn_lrgmmAwayFromFrontier_isBigO`), local basin stability (`stability_local`), repaired local convergence (`local_convergence_repaired`), frontier escape estimates (`bound_iterates_F`, `bound_tail_omega`), repaired frontier continuity (`tendsto_infDist_lrgmmFrontier_of_isCompact`), and global/geometric LR-GMM convergence (`global_convergence_gmm`, `global_convergence_gmm_geometric`).
- [`SingleSubspace.lean`](Papers/arxiv_2509_20511/SingleSubspace.lean): exact single-subspace operator norm `σ² / (1 + σ²)` (`unitSphereOpNorm_lrgmmProjOp_unique_eq`), single-subspace GPGD-VP rates (`single_subspace_convergence`, `single_subspace_convergence_geometric`), and almost-sure unique-subspace membership (`ae_unique_subspace_lrgmm`).
- [`SparseVectors.lean`](Papers/arxiv_2509_20511/SparseVectors.lean): `SparseSupport`, `sparseBasisMatrix` (`Matrix.IsOrthonormalCols`), equivalence of `sparseGenerativeMeasure` with the uniform `binom(d, s)`-component LR-GMM (`sparseGenerativeMeasure_eq_lrgmm`), almost-sure exact sparsity (`EuclideanSpace.l0Norm x = s` in `ae_exactSparse_sparseGenerativeMeasure`), `β ≤ √((3 + √5) / 2)` (`isRestrictedLipschitzOn_nearestPts_sparse`), and sparse recovery corollaries (`sparse_convergence_gmm`, `sparse_convergence_gmm_geometric`).
- [`SchedulesAndWitnesses.lean`](Papers/arxiv_2509_20511/SchedulesAndWitnesses.lean): monotonicity/positivity/range/limit theorems for the experimental noise schedules and concrete joint satisfiability witnesses (`exists_joint_witness_convex_convergence`, `exists_joint_witness_single_subspace`, `exists_joint_witness_lrgmm_sparse`).
- [`ErrataConvex.lean`](Papers/arxiv_2509_20511/ErrataConvex.lean): counterexamples for `claim:convex-projection`, `prop:uniform-convex`, `lem:technical-volume-est`, and `cor:convex-convergence`.
- [`Errata.lean`](Papers/arxiv_2509_20511/Errata.lean): counterexamples for `cor:linear_convergence`, `th:local_convergence`, and `lem:continuity_argument`.

## Source Correspondence Summary

| Compiled Source Item | Lean Declaration(s) |
|:--- |:--- |
| `eq:iterations1`, `eq:iterations2`, `eq:main-iterations` | `gpgdVPIterates`, `scoreStep_eq_gpgdStep`, `gpgdVPIterates_one_eq_score_step` |
| `def:RIC` (`sec-theory.tex:36-43`) | `VariationalAnalysis.HasSecantRIC`, `VariationalAnalysis.secantRIC` |
| `def:lip_const` (`sec-theory.tex:50-58`) | `VariationalAnalysis.IsRestrictedLipschitzOn`, `IsRestrictedLipschitz`, `restrictedLipschitzConst`, `IsMetricProj.isRestrictedLipschitz_one_of_convex`, `isRestrictedLipschitzOn_nearestPts`, `isRestrictedLipschitzOn_nearestPts_sparse` |
| `lem:bound_iterates_gen2` (`supp:55-64`) | `bound_iterates_gen2_step`, `bound_iterates_gen2` |
| `th:conv_var_proj` (`sec-theory.tex:63-68`) | `conv_var_proj` |
| `cor:slow_convergence` (`sec-theory.tex:84-88`) | `slow_convergence`, `slow_convergence_tendsto` |
| `cor:linear_convergence` (`sec-theory.tex:89-93`) | `erratum_linear_convergence`; repaired `linear_convergence_of_radialBound`, `linear_convergence_of_radialOpNorm` |
| `lem:technical-volume-est` (`supp:329-335`) | `erratum_technical_volume_est`; repaired `Convex.intrinsicBallVolumeLower_of_affineRadii`, `exists_intrinsicBallVolumeLower_of_isCompact` |
| `claim:convex-projection` (`supp:231-235`) | `erratum_claim_convex_projection_sigma_one`, `erratum_claim_convex_projection_small_radius`; repaired `claim_convex_projection_repaired` |
| `prop:uniform-convex` (`sec-theory.tex:103-105`) | `erratum_prop_uniform_convex`; repaired `prop_uniform_convex_repaired`, `tendsto_unitSphereOpNorm_convexUniformDenoiser` |
| `cor:convex-convergence` (`sec-theory.tex:108-115`) | `erratum_convex_convergence`; repaired `convex_convergence_repaired`, `convex_convergence_geometric` |
| `eq:expr_P_n`, `def:Pn_GMM` (`sec-theory.tex:127-135`) | `lrgmmProjOp`, `lrgmmConvolvedMeasure_eq_withDensity`, `tweedie_score_lrgmm`, `smul_gradient_log_lrgmm_eq` |
| Single-subspace rate (`sec-theory.tex:137-141`) | `lrgmmProjOp_unique_eq`, `unitSphereOpNorm_lrgmmProjOp_unique_eq`, `single_subspace_convergence`, `single_subspace_convergence_geometric` |
| `lem:limit_omega` (`supp:387-410`) | `tendsto_lrgmmWeight_eq_zero_of_lt`, `tendsto_lrgmmWeight_eq_one_of_strict_max`, `tendsto_lrgmmWeight_equalDim` |
| `lem:limit_proj_GMM` (`sec-theory.tex:143-157`) | `tendsto_lrgmmProjOp_unique`, `tendsto_lrgmmProjOp_equalDim` |
| `lem:bound_op_norm1` (`supp:562-573`) | `lrgmmProjOp_sub_metricProj_norm_le_of_mem_away`, `radialOpNormOn_lrgmmAwayFromFrontier_le`, `radialOpNormOn_lrgmmAwayFromFrontier_isBigO` |
| `lem:stability_local` (`supp:617-619`) | `stability_local` |
| `th:local_convergence` (`supp:631-636`) | `erratum_local_convergence`; repaired `local_convergence_repaired` |
| `lem:bound_iterates_F` (`supp:651-659`) | `bound_iterates_F`, `bound_iterates_F_norm` |
| `lem:bound_tail_omega` (`supp:701-706`) | `bound_tail_omega` |
| `lem:continuity_argument` (`supp:732-735`) | `erratum_continuity_argument`; repaired `tendsto_infDist_lrgmmFrontier_of_isCompact` |
| `th:global_convergence_gmm` (`sec-theory.tex:165-174`) | `global_convergence_gmm`, `global_convergence_gmm_geometric`, `ae_unique_subspace_lrgmm` |
| Remark: Random sparse vectors (`sec-theory.tex:178-182`) | `sparseGenerativeMeasure_eq_lrgmm`, `ae_unique_subspace_sparseGenerativeMeasure`, `sparse_convergence_gmm`, `sparse_convergence_gmm_geometric` |
| Noise schedules (`sec-exps-arxiv.tex:5-10`) | `geomSchedule`, `linearSqSchedule`, `cosineSchedule`, `infGeomSchedule` (`SchedulesAndWitnesses.lean`) |
