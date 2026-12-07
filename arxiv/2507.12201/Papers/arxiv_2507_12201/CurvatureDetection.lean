module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Tian, Pengfei Jin, Mingze Yuan, Na Li,
   Bo Zeng, Quanzheng Li, "RODS: Robust Optimization Inspired Diffusion Sampling for Detecting
   and Reducing Hallucination in Generative Models", arXiv:2507.12201 (v2),
   https://arxiv.org/abs/2507.12201v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Basic
public import PaperLib.Optimization.TrustRegion.QuadraticModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Curvature Change Detection Index, Hessian Spectral Norm, and Empirical ROC

Formalization of the local curvature change detection mechanism, its second-order Taylor and
spectral analysis, and empirical ROC threshold monotonicity from Section 4.1, Algorithm 2,
Appendix A.2, and Section A.3.2 of `arXiv:2507.12201v2` (RODS).

## Main declarations

- **Score norm and its gradient**:
  - `Papers.arxiv_2507_12201.scoreNorm`: Euclidean norm `‖v x‖` of a score vector field `v`.
  - `Papers.arxiv_2507_12201.hasGradientAt_scoreNorm`,
    `Papers.arxiv_2507_12201.gradient_scoreNorm`,
    `Papers.arxiv_2507_12201.gradient_scoreNorm_gradient`,
    `Papers.arxiv_2507_12201.gradient_scoreNorm_of_gradient`: exact gradient formulas for `‖v x‖`
    and for `v = -∇ f` or `v = ∇ f` via `Optimization.gradHessian f x`.
- **Curvature change detection index**:
  - `Papers.arxiv_2507_12201.curvatureDiff`: local gradient variation
    `‖∇ (scoreNorm v) (x + δ) - ∇ (scoreNorm v) x‖`.
  - `Papers.arxiv_2507_12201.fullCurvatureIndex`: supremum of `curvatureDiff v x δ` over the
    sphere `Metric.sphere 0 ρ`.
  - `Papers.arxiv_2507_12201.exists_isMaxOn_scoreNorm_sphere`,
    `Papers.arxiv_2507_12201.approxCurvaturePerturb`,
    `Papers.arxiv_2507_12201.approxCurvatureIndex`,
    `Papers.arxiv_2507_12201.curvatureDiff_le_fullCurvatureIndex`,
    `Papers.arxiv_2507_12201.approxCurvatureIndex_le_fullCurvatureIndex`: sphere-maximizing
    perturbation of `scoreNorm v` and comparison with `fullCurvatureIndex`.
- **First-order Taylor expansion and Hessian spectral norm**:
  - `Papers.arxiv_2507_12201.scoreNormHessian`: gradient Hessian `Optimization.gradHessian` of
    `scoreNorm v` and its symmetry (`isSymmetric_scoreNormHessian`).
  - `Papers.arxiv_2507_12201.norm_grad_scoreNorm_sub_sub_hessian_le`,
    `Papers.arxiv_2507_12201.abs_curvatureDiff_sub_norm_hessian_le`: quadratic remainder bounds
    on `Metric.closedBall 0 ρ` under a local Lipschitz bound on `scoreNormHessian v`.
  - `Papers.arxiv_2507_12201.sSup_norm_clm_sphere`,
    `Papers.arxiv_2507_12201.tendsto_inv_mul_fullCurvatureIndex_zero`: exact scaling identity
    `sSup ((fun δ ↦ ‖H δ‖) '' Metric.sphere 0 ρ) = ρ * ‖H‖` and small-radius limit
    `ρ⁻¹ * fullCurvatureIndex v ρ x → ‖H‖` as `ρ → 0⁺`.
  - `Papers.arxiv_2507_12201.opNorm_eq_iSup_abs_eigenvalues`,
    `Papers.arxiv_2507_12201.opNorm_eq_iSup_eigenvalues_of_isPositive`: operator norm of a
    finite-dimensional symmetric operator as `⨆ i, |λᵢ|` in general and `⨆ i, λᵢ` when positive.
- **Threshold detection and empirical ROC monotonicity**:
  - `Papers.arxiv_2507_12201.isHighRiskStep`, `Papers.arxiv_2507_12201.isStrictHighRiskStep`:
    nonstrict (`ε ≤ H_val`) and strict (`ε < H_val`) threshold predicates.
  - `Papers.arxiv_2507_12201.empiricalTPR`, `Papers.arxiv_2507_12201.empiricalFPR`: empirical
    true positive and false positive rates with empty-class guards, `[0, 1]` bounds, antitonicity
    in the threshold `ε`, and endpoint saturation lemmas.

## Source correspondence

- `ArXiv_2.tex` (`arXiv:2507.12201v2`):
  - Section 4.1 (, , line 387), Figure 1(c), and
    Algorithm 2 (, lines 341–344): `scoreNorm`, `curvatureDiff`,
    `fullCurvatureIndex`, `curvatureDiff_le_fullCurvatureIndex`, `approxCurvaturePerturb`,
    `approxCurvatureIndex`, `isHighRiskStep`, `isStrictHighRiskStep`. Note the minor boundary
    convention between Algorithm 2 (, line 344) & Figure 1(c) (`H(x_i) ≥ ε`,
    formalized by `isHighRiskStep`) and Section 4.1 prose (line 387, `H(x) > ε`, formalized by
    `isStrictHighRiskStep`); both agree whenever `H(x) ≠ ε`
    (`isHighRiskStep_iff_isStrictHighRiskStep_of_ne`).
  - Appendix A.2: `scoreNormHessian`,
    `norm_grad_scoreNorm_sub_sub_hessian_le`, `sSup_norm_clm_sphere`,
    `tendsto_inv_mul_fullCurvatureIndex_zero`, `opNorm_eq_iSup_abs_eigenvalues`,
    `opNorm_eq_iSup_eigenvalues_of_isPositive`.
  - Section A.3.2: `empiricalTPR`,
    `empiricalFPR`, `empiricalTPR_antitone`, `empiricalFPR_antitone`, and saturation identities.
-/

@[expose] public section

namespace Papers.arxiv_2507_12201

open Filter Metric Set
open scoped Gradient InnerProductSpace Topology

/-! ### Section 1: Score Norm and Its Gradient -/

section ScoreNorm

/-- Euclidean norm `‖v x‖` of a vector field `v` at `x`. -/
def scoreNorm {E : Type*} [NormedAddCommGroup E] (v : E → E) (x : E) : ℝ :=
  ‖v x‖

lemma scoreNorm_def {E : Type*} [NormedAddCommGroup E] (v : E → E) (x : E) :
    scoreNorm v x = ‖v x‖ := rfl

@[simp, grind =]
lemma scoreNorm_apply {E : Type*} [NormedAddCommGroup E] (v : E → E) (x : E) :
    scoreNorm v x = ‖v x‖ := rfl

/-- The score norm `scoreNorm v x` is unconditionally nonnegative. -/
lemma scoreNorm_nonneg {E : Type*} [NormedAddCommGroup E] (v : E → E) (x : E) :
    0 ≤ scoreNorm v x :=
  norm_nonneg (v x)

private lemma adjoint_eq_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {B : E →L[ℝ] E}
    (hB : (B : E →ₗ[ℝ] E).IsSymmetric) : B.adjoint = B := by
  ext u
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact (hB u w).symm

/-- Chain rule for the gradient of `y ↦ ‖v y‖`: if `v` has Fréchet derivative `Dv` at `x` and
`v x ≠ 0`, then `scoreNorm v` has gradient `(1 / ‖v x‖) • Dv† (v x)` at `x`. -/
theorem hasGradientAt_scoreNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {Dv : E →L[ℝ] E} {x : E}
    (hv : HasFDerivAt v Dv x) (hvx : v x ≠ 0) :
    HasGradientAt (scoreNorm v)
      ((1 / ‖v x‖) • ContinuousLinearMap.adjoint Dv (v x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq_ne : ‖v x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hvx)
  have hsqrt : HasFDerivAt (fun y : E ↦ √(‖v y‖ ^ 2))
      ((1 / (2 * √(‖v x‖ ^ 2))) • ((2 : ℕ) • (innerSL ℝ (v x)).comp Dv)) x :=
    hv.norm_sq.sqrt hsq_ne
  have hfun : (fun y : E ↦ √(‖v y‖ ^ 2)) = scoreNorm v := by
    ext y
    exact Real.sqrt_sq (norm_nonneg (v y))
  rw [hfun] at hsqrt
  refine hsqrt.congr_fderiv ?_
  ext u
  rw [Real.sqrt_sq (norm_nonneg (v x))]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, nsmul_eq_mul,
    Nat.cast_ofNat, smul_eq_mul, real_inner_smul_left]
  rw [ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Formula for `gradient (scoreNorm v) x` when `v` has Fréchet derivative `Dv` at `x` and
`v x ≠ 0`. -/
theorem gradient_scoreNorm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {Dv : E →L[ℝ] E} {x : E}
    (hv : HasFDerivAt v Dv x) (hvx : v x ≠ 0) :
    gradient (scoreNorm v) x = (1 / ‖v x‖) • ContinuousLinearMap.adjoint Dv (v x) :=
  (hasGradientAt_scoreNorm hv hvx).gradient

/-- Gradient of `scoreNorm (gradient f)` in terms of `Optimization.gradHessian f x`. -/
theorem gradient_scoreNorm_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hgrad : DifferentiableAt ℝ (gradient f) x) (hne : gradient f x ≠ 0) :
    gradient (scoreNorm (gradient f)) x =
      (1 / ‖gradient f x‖) • Optimization.gradHessian f x (gradient f x) := by
  have hfd : HasFDerivAt (gradient f) (Optimization.gradHessian f x) x :=
    Optimization.hasFDerivAt_gradHessian hgrad
  have hsym : (Optimization.gradHessian f x : E →ₗ[ℝ] E).IsSymmetric :=
    Optimization.isSymmetric_gradHessian_of_eventually hf
  rw [gradient_scoreNorm hfd hne, adjoint_eq_of_isSymmetric hsym]

/-- Gradient of `scoreNorm v` for a negative-gradient score field `v = fun y ↦ -gradient f y`
in terms of `Optimization.gradHessian f x`. -/
theorem gradient_scoreNorm_of_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {v : E → E} {x : E}
    (hv : v = fun y ↦ -gradient f y)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hgrad : DifferentiableAt ℝ (gradient f) x) (hne : gradient f x ≠ 0) :
    gradient (scoreNorm v) x =
      (1 / ‖gradient f x‖) • Optimization.gradHessian f x (gradient f x) := by
  subst hv
  have hfd : HasFDerivAt (fun y : E ↦ -gradient f y) (-Optimization.gradHessian f x) x :=
    (Optimization.hasFDerivAt_gradHessian hgrad).neg
  have hne' : -gradient f x ≠ 0 := neg_ne_zero.mpr hne
  have hsym : (Optimization.gradHessian f x : E →ₗ[ℝ] E).IsSymmetric :=
    Optimization.isSymmetric_gradHessian_of_eventually hf
  have hadj : ContinuousLinearMap.adjoint (-Optimization.gradHessian f x) (-gradient f x) =
      Optimization.gradHessian f x (gradient f x) := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, neg_apply,
      inner_neg_left, inner_neg_right, neg_neg]
    exact (hsym (gradient f x) w).symm
  rw [gradient_scoreNorm hfd hne', hadj, norm_neg]

end ScoreNorm

/-! ### Section 2: Curvature Change Detection Index -/

section CurvatureIndex

/-- Norm of the spatial variation of `gradient (scoreNorm v)` under perturbation `δ` at `x`:
`‖∇ (scoreNorm v) (x + δ) - ∇ (scoreNorm v) x‖`. -/
noncomputable def curvatureDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x δ : E) : ℝ :=
  ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x‖

lemma curvatureDiff_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x δ : E) :
    curvatureDiff v x δ = ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x‖ := rfl

@[simp, grind =]
lemma curvatureDiff_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x δ : E) :
    curvatureDiff v x δ = ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x‖ := rfl

/-- `curvatureDiff v x δ` is unconditionally nonnegative. -/
lemma curvatureDiff_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x δ : E) :
    0 ≤ curvatureDiff v x δ :=
  norm_nonneg _

/-- At zero perturbation `δ = 0`, `curvatureDiff v x 0 = 0`. -/
lemma curvatureDiff_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x : E) :
    curvatureDiff v x 0 = 0 := by
  simp

/-- Translation invariance of the spatial gradient of the score norm: differentiating
`y ↦ ‖v (y + δ)‖` with respect to `y` at `x` agrees unconditionally with evaluating the
gradient of `scoreNorm v` at `x + δ`, matching `∇_{x_i} ‖v(x_i + δ)‖` in Algorithm 2
and the spatial-gradient formulation of the curvature index. -/
theorem gradient_scoreNorm_comp_add_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x δ : E) :
    gradient (fun y ↦ scoreNorm v (y + δ)) x = gradient (scoreNorm v) (x + δ) := by
  rw [gradient, gradient, fderiv_comp_add_right]

/-- Spatial-differentiation form of `curvatureDiff`: `curvatureDiff v x δ` equals the norm of
`∇ (y ↦ ‖v (y + δ)‖) x - ∇ (scoreNorm v) x`, matching `‖∇_x ‖v(x + δ)‖ - ∇_x ‖v(x)‖‖` in
Algorithm 2 and the curvature index definition. -/
theorem curvatureDiff_eq_gradient_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x δ : E) :
    curvatureDiff v x δ =
      ‖gradient (fun y ↦ scoreNorm v (y + δ)) x - gradient (scoreNorm v) x‖ := by
  rw [curvatureDiff_def, gradient_scoreNorm_comp_add_right]

/-- Full sphere-supremum curvature change detection index at radius `ρ` around `x`:
`sSup (curvatureDiff v x '' Metric.sphere 0 ρ)`. Defaults to `0` if the sphere is empty or the
image is unbounded above. -/
noncomputable def fullCurvatureIndex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (ρ : ℝ) (x : E) : ℝ :=
  sSup (curvatureDiff v x '' Metric.sphere 0 ρ)

lemma fullCurvatureIndex_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (ρ : ℝ) (x : E) :
    fullCurvatureIndex v ρ x = sSup (curvatureDiff v x '' Metric.sphere 0 ρ) := rfl

/-- `fullCurvatureIndex v ρ x` is unconditionally nonnegative. -/
theorem fullCurvatureIndex_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (ρ : ℝ) (x : E) :
    0 ≤ fullCurvatureIndex v ρ x := by
  rw [fullCurvatureIndex_def]
  apply Real.sSup_nonneg
  rintro _ ⟨δ, -, rfl⟩
  exact curvatureDiff_nonneg v x δ

private lemma sphere_nonempty_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (Metric.sphere (0 : E) ρ).Nonempty := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨(ρ * ‖u‖⁻¹) • u, ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu), mul_one]

/-- Existence of a sphere maximizer for `δ ↦ scoreNorm v (x + δ)` on a finite-dimensional
nontrivial inner product space when `0 ≤ ρ` and `δ ↦ scoreNorm v (x + δ)` is continuous on
`Metric.sphere 0 ρ`. -/
theorem exists_isMaxOn_scoreNorm_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E → E) (ρ : ℝ) (x : E) (hρ : 0 ≤ ρ)
    (hcont : ContinuousOn (fun δ ↦ scoreNorm v (x + δ)) (Metric.sphere 0 ρ)) :
    ∃ δ ∈ Metric.sphere (0 : E) ρ,
      IsMaxOn (fun δ' ↦ scoreNorm v (x + δ')) (Metric.sphere (0 : E) ρ) δ :=
  (isCompact_sphere (0 : E) ρ).exists_isMaxOn (sphere_nonempty_of_nonneg hρ) hcont

/-- Perturbation `δ ∈ Metric.sphere 0 ρ` chosen to maximize `δ' ↦ scoreNorm v (x + δ')` on the
sphere when such a maximizer exists, and `0` otherwise. -/
noncomputable def approxCurvaturePerturb {E : Type*} [NormedAddCommGroup E]
    (v : E → E) (ρ : ℝ) (x : E) : E :=
  @dite E (∃ δ ∈ Metric.sphere (0 : E) ρ,
      IsMaxOn (fun δ' ↦ scoreNorm v (x + δ')) (Metric.sphere (0 : E) ρ) δ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

lemma approxCurvaturePerturb_def {E : Type*} [NormedAddCommGroup E]
    (v : E → E) (ρ : ℝ) (x : E) :
    approxCurvaturePerturb v ρ x =
      @dite E (∃ δ ∈ Metric.sphere (0 : E) ρ,
          IsMaxOn (fun δ' ↦ scoreNorm v (x + δ')) (Metric.sphere (0 : E) ρ) δ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- Practical curvature detection index evaluated at the score-norm maximizing sphere
perturbation `approxCurvaturePerturb v ρ x`. -/
noncomputable def approxCurvatureIndex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (ρ : ℝ) (x : E) : ℝ :=
  curvatureDiff v x (approxCurvaturePerturb v ρ x)

lemma approxCurvatureIndex_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (ρ : ℝ) (x : E) :
    approxCurvatureIndex v ρ x = curvatureDiff v x (approxCurvaturePerturb v ρ x) := rfl

/-- When `0 ≤ ρ` and `δ ↦ scoreNorm v (x + δ)` is continuous on `Metric.sphere 0 ρ` in finite
dimensions, `approxCurvaturePerturb v ρ x` lies on `Metric.sphere 0 ρ`. -/
theorem approxCurvaturePerturb_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E → E) (ρ : ℝ) (x : E) (hρ : 0 ≤ ρ)
    (hcont : ContinuousOn (fun δ ↦ scoreNorm v (x + δ)) (Metric.sphere 0 ρ)) :
    approxCurvaturePerturb v ρ x ∈ Metric.sphere (0 : E) ρ := by
  have hex : ∃ δ ∈ Metric.sphere (0 : E) ρ,
      IsMaxOn (fun δ' ↦ scoreNorm v (x + δ')) (Metric.sphere (0 : E) ρ) δ :=
    exists_isMaxOn_scoreNorm_sphere v ρ x hρ hcont
  rw [approxCurvaturePerturb_def]
  split_ifs
  exact (Classical.choose_spec hex).1

/-- When `0 ≤ ρ` and `δ ↦ scoreNorm v (x + δ)` is continuous on `Metric.sphere 0 ρ` in finite
dimensions, `approxCurvaturePerturb v ρ x` maximizes `δ' ↦ scoreNorm v (x + δ')` on
`Metric.sphere 0 ρ`. -/
theorem approxCurvaturePerturb_isMaxOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E → E) (ρ : ℝ) (x : E) (hρ : 0 ≤ ρ)
    (hcont : ContinuousOn (fun δ ↦ scoreNorm v (x + δ)) (Metric.sphere 0 ρ)) :
    IsMaxOn (fun δ' ↦ scoreNorm v (x + δ')) (Metric.sphere (0 : E) ρ)
      (approxCurvaturePerturb v ρ x) := by
  have hex : ∃ δ ∈ Metric.sphere (0 : E) ρ,
      IsMaxOn (fun δ' ↦ scoreNorm v (x + δ')) (Metric.sphere (0 : E) ρ) δ :=
    exists_isMaxOn_scoreNorm_sphere v ρ x hρ hcont
  rw [approxCurvaturePerturb_def]
  split_ifs
  exact (Classical.choose_spec hex).2

/-- `approxCurvatureIndex v ρ x` is unconditionally nonnegative. -/
lemma approxCurvatureIndex_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (ρ : ℝ) (x : E) :
    0 ≤ approxCurvatureIndex v ρ x :=
  curvatureDiff_nonneg v x (approxCurvaturePerturb v ρ x)

/-- Continuity of `δ ↦ gradient (scoreNorm v) (x + δ)` on `Metric.sphere 0 ρ` in finite
dimensions guarantees `BddAbove (curvatureDiff v x '' Metric.sphere 0 ρ)`. -/
theorem bddAbove_curvatureDiff_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → E) (ρ : ℝ) (x : E)
    (hgrad : ContinuousOn (fun δ ↦ gradient (scoreNorm v) (x + δ)) (Metric.sphere 0 ρ)) :
    BddAbove (curvatureDiff v x '' Metric.sphere 0 ρ) := by
  have hcont : ContinuousOn (curvatureDiff v x) (Metric.sphere 0 ρ) := by
    change ContinuousOn (fun δ ↦ ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x‖)
      (Metric.sphere 0 ρ)
    exact (hgrad.sub continuousOn_const).norm
  exact (isCompact_sphere (0 : E) ρ).image_of_continuousOn hcont |>.bddAbove

/-- For every sphere point `δ ∈ Metric.sphere 0 ρ`, `curvatureDiff v x δ` is bounded above by
`fullCurvatureIndex v ρ x` whenever `δ' ↦ gradient (scoreNorm v) (x + δ')` is continuous on
`Metric.sphere 0 ρ` in finite dimensions (in particular for every sphere maximizer `δ ∈ argmax`,
independent of `Classical.choose`). -/
theorem curvatureDiff_le_fullCurvatureIndex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → E) (ρ : ℝ) (x : E)
    (hgrad : ContinuousOn (fun δ' ↦ gradient (scoreNorm v) (x + δ')) (Metric.sphere 0 ρ))
    {δ : E} (hδ : δ ∈ Metric.sphere (0 : E) ρ) :
    curvatureDiff v x δ ≤ fullCurvatureIndex v ρ x := by
  rw [fullCurvatureIndex_def]
  exact le_csSup (bddAbove_curvatureDiff_sphere v ρ x hgrad) ⟨δ, hδ, rfl⟩

/-- Under `BddAbove`, `approxCurvatureIndex v ρ x ≤ fullCurvatureIndex v ρ x`. -/
theorem approxCurvatureIndex_le_fullCurvatureIndex_of_bddAbove {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E → E) (ρ : ℝ) (x : E) (hρ : 0 ≤ ρ)
    (hcont : ContinuousOn (fun δ ↦ scoreNorm v (x + δ)) (Metric.sphere 0 ρ))
    (hbdd : BddAbove (curvatureDiff v x '' Metric.sphere 0 ρ)) :
    approxCurvatureIndex v ρ x ≤ fullCurvatureIndex v ρ x := by
  rw [approxCurvatureIndex_def, fullCurvatureIndex_def]
  exact le_csSup hbdd ⟨approxCurvaturePerturb v ρ x,
    approxCurvaturePerturb_mem_sphere v ρ x hρ hcont, rfl⟩

/-- The sphere-maximizing approximation `approxCurvatureIndex v ρ x` is bounded above by the full
sphere supremum `fullCurvatureIndex v ρ x`. -/
theorem approxCurvatureIndex_le_fullCurvatureIndex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (v : E → E) (ρ : ℝ) (x : E) (hρ : 0 ≤ ρ)
    (hcont : ContinuousOn (fun δ ↦ scoreNorm v (x + δ)) (Metric.sphere 0 ρ))
    (hgrad : ContinuousOn (fun δ ↦ gradient (scoreNorm v) (x + δ)) (Metric.sphere 0 ρ)) :
    approxCurvatureIndex v ρ x ≤ fullCurvatureIndex v ρ x :=
  approxCurvatureIndex_le_fullCurvatureIndex_of_bddAbove v ρ x hρ hcont
    (bddAbove_curvatureDiff_sphere v ρ x hgrad)

end CurvatureIndex

/-! ### Section 3: First-Order Taylor Expansion and Hessian Spectral Norm -/

section TaylorAndSpectrum

/-- Gradient Hessian `Optimization.gradHessian (scoreNorm v) x` of the score norm `‖v x‖`. -/
noncomputable def scoreNormHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x : E) : E →L[ℝ] E :=
  Optimization.gradHessian (scoreNorm v) x

lemma scoreNormHessian_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x : E) :
    scoreNormHessian v x = Optimization.gradHessian (scoreNorm v) x := rfl

@[simp, grind =]
lemma scoreNormHessian_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v : E → E) (x u : E) :
    scoreNormHessian v x u = Optimization.gradHessian (scoreNorm v) x u := rfl

/-- Symmetry of `scoreNormHessian v x` when `scoreNorm v` is differentiable near `x`. -/
theorem isSymmetric_scoreNormHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {x : E}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (scoreNorm v) y) :
    (scoreNormHessian v x : E →ₗ[ℝ] E).IsSymmetric :=
  Optimization.isSymmetric_gradHessian_of_eventually h

/-- Symmetry of `scoreNormHessian v x` when `v` is differentiable near `x` and `v x ≠ 0`. -/
theorem isSymmetric_scoreNormHessian_of_eventually {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {x : E}
    (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y) (hvx : v x ≠ 0) :
    (scoreNormHessian v x : E →ₗ[ℝ] E).IsSymmetric := by
  have hcont : ContinuousAt v x := hv.self_of_nhds.continuousAt
  have hne : ∀ᶠ y in 𝓝 x, v y ≠ 0 := hcont.eventually_ne hvx
  exact isSymmetric_scoreNormHessian ((hv.and hne).mono fun _ hy ↦ hy.1.norm ℝ hy.2)

/-- First-order Taylor remainder bound for `gradient (scoreNorm v)` on `Metric.closedBall 0 ρ`
under a local Lipschitz bound on `scoreNormHessian v`:
`‖∇ (scoreNorm v) (x + δ) - ∇ (scoreNorm v) x - scoreNormHessian v x δ‖ ≤ (M / 2) * ‖δ‖ ^ 2`. -/
theorem norm_grad_scoreNorm_sub_sub_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {x : E} {ρ M : ℝ}
    (hdiff : ∀ y ∈ Metric.closedBall x ρ, DifferentiableAt ℝ (gradient (scoreNorm v)) y)
    (hlip : ∀ y ∈ Metric.closedBall x ρ,
      ‖scoreNormHessian v y - scoreNormHessian v x‖ ≤ M * ‖y - x‖)
    {δ : E} (hδ : δ ∈ Metric.closedBall (0 : E) ρ) :
    ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x -
      scoreNormHessian v x δ‖ ≤ (M / 2) * ‖δ‖ ^ 2 := by
  let g : E → E := gradient (scoreNorm v)
  let H : E → E →L[ℝ] E := scoreNormHessian v
  have hδ_norm : ‖δ‖ ≤ ρ := mem_closedBall_zero_iff.mp hδ
  have hmem : ∀ τ ∈ Set.Icc (0 : ℝ) 1, x + τ • δ ∈ Metric.closedBall x ρ := by
    intro τ hτ
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hτ.1]
    exact (mul_le_mul hτ.2 hδ_norm (norm_nonneg δ) zero_le_one).trans_eq (one_mul ρ)
  let φ : ℝ → E := fun τ ↦ g (x + τ • δ) - g x - τ • H x δ
  have hφ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ ((H (x + τ • δ) - H x) δ) τ := by
    intro τ hτ
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • δ) δ τ := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const δ).const_add x
    have hgτ : HasFDerivAt g (H (x + τ • δ)) (x + τ • δ) :=
      Optimization.hasFDerivAt_gradHessian (hdiff (x + τ • δ) (hmem τ hτ))
    have h1 := hgτ.comp_hasDerivAt τ hline
    have h2 : HasDerivAt (fun t : ℝ ↦ t • H x δ) (H x δ) τ := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id τ).smul_const (H x δ)
    exact ((h1.sub_const (g x)).sub h2).congr_deriv (by simp [H])
  let B : ℝ → ℝ := fun τ ↦ (M / 2) * ‖δ‖ ^ 2 * τ ^ 2
  let B' : ℝ → ℝ := fun τ ↦ M * ‖δ‖ ^ 2 * τ
  have hB : ∀ τ : ℝ, HasDerivAt B (B' τ) τ := fun τ ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * τ) τ := by
      simpa using hasDerivAt_pow 2 τ
    convert hsq.const_mul ((M / 2) * ‖δ‖ ^ 2) using 1
    simp only [B']
    ring
  have hbound : ∀ τ ∈ Set.Ico (0 : ℝ) 1, ‖(H (x + τ • δ) - H x) δ‖ ≤ B' τ := by
    intro τ hτ
    have hτ_cc : τ ∈ Set.Icc (0 : ℝ) 1 := Set.Ico_subset_Icc_self hτ
    have hlipτ : ‖H (x + τ • δ) - H x‖ ≤ M * (τ * ‖δ‖) := by
      have h := hlip (x + τ • δ) (hmem τ hτ_cc)
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1] at h
    calc ‖(H (x + τ • δ) - H x) δ‖
        ≤ ‖H (x + τ • δ) - H x‖ * ‖δ‖ := ContinuousLinearMap.le_opNorm _ δ
      _ ≤ (M * (τ * ‖δ‖)) * ‖δ‖ := mul_le_mul_of_nonneg_right hlipτ (norm_nonneg δ)
      _ = B' τ := by simp only [B']; ring
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun τ hτ ↦ (hφ τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hφ τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (by simp [φ, B]) hB hbound (Set.right_mem_Icc.mpr zero_le_one)
  have hres' : ‖φ 1‖ ≤ B 1 := hres
  simpa only [φ, B, one_smul, one_pow, mul_one] using hres'

/-- Corollary of `norm_grad_scoreNorm_sub_sub_hessian_le` bounding
`|curvatureDiff v x δ - ‖scoreNormHessian v x δ‖|` by `(M / 2) * ‖δ‖ ^ 2`. -/
theorem abs_curvatureDiff_sub_norm_hessian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {x : E} {ρ M : ℝ}
    (hdiff : ∀ y ∈ Metric.closedBall x ρ, DifferentiableAt ℝ (gradient (scoreNorm v)) y)
    (hlip : ∀ y ∈ Metric.closedBall x ρ,
      ‖scoreNormHessian v y - scoreNormHessian v x‖ ≤ M * ‖y - x‖)
    {δ : E} (hδ : δ ∈ Metric.closedBall (0 : E) ρ) :
    |curvatureDiff v x δ - ‖scoreNormHessian v x δ‖| ≤ (M / 2) * ‖δ‖ ^ 2 := by
  rw [curvatureDiff_apply]
  exact (abs_norm_sub_norm_le _ _).trans
    (norm_grad_scoreNorm_sub_sub_hessian_le hdiff hlip hδ)

/-- Coarse `M * ‖δ‖ ^ 2` Taylor remainder bound for `gradient (scoreNorm v)` on
`Metric.closedBall 0 ρ`. -/
theorem norm_grad_scoreNorm_sub_sub_hessian_le_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {x : E} {ρ M : ℝ}
    (hdiff : ∀ y ∈ Metric.closedBall x ρ, DifferentiableAt ℝ (gradient (scoreNorm v)) y)
    (hM : 0 ≤ M)
    (hlip : ∀ y ∈ Metric.closedBall x ρ,
      ‖scoreNormHessian v y - scoreNormHessian v x‖ ≤ M * ‖y - x‖)
    {δ : E} (hδ : δ ∈ Metric.closedBall (0 : E) ρ) :
    ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x -
      scoreNormHessian v x δ‖ ≤ M * ‖δ‖ ^ 2 := by
  have h1 := norm_grad_scoreNorm_sub_sub_hessian_le hdiff hlip hδ
  have h2 : (M / 2) * ‖δ‖ ^ 2 ≤ M * ‖δ‖ ^ 2 := by nlinarith [sq_nonneg ‖δ‖]
  exact h1.trans h2

/-- Coarse `M * ‖δ‖ ^ 2` bound for `|curvatureDiff v x δ - ‖scoreNormHessian v x δ‖|`. -/
theorem abs_curvatureDiff_sub_norm_hessian_le_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {v : E → E} {x : E} {ρ M : ℝ}
    (hdiff : ∀ y ∈ Metric.closedBall x ρ, DifferentiableAt ℝ (gradient (scoreNorm v)) y)
    (hM : 0 ≤ M)
    (hlip : ∀ y ∈ Metric.closedBall x ρ,
      ‖scoreNormHessian v y - scoreNormHessian v x‖ ≤ M * ‖y - x‖)
    {δ : E} (hδ : δ ∈ Metric.closedBall (0 : E) ρ) :
    |curvatureDiff v x δ - ‖scoreNormHessian v x δ‖| ≤ M * ‖δ‖ ^ 2 := by
  rw [curvatureDiff_apply]
  exact (abs_norm_sub_norm_le _ _).trans
    (norm_grad_scoreNorm_sub_sub_hessian_le_mul hdiff hM hlip hδ)

/-- Sphere-supremum characterization of the operator norm of a continuous linear endomorphism:
for `[Nontrivial E]` and `0 < ρ`, `sSup ((fun δ : E ↦ ‖H δ‖) '' Metric.sphere 0 ρ) = ρ * ‖H‖`. -/
theorem sSup_norm_clm_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (H : E →L[ℝ] E) {ρ : ℝ} (hρ : 0 < ρ) :
    sSup ((fun δ : E ↦ ‖H δ‖) '' Metric.sphere 0 ρ) = ρ * ‖H‖ := by
  let S : Set ℝ := (fun δ : E ↦ ‖H δ‖) '' Metric.sphere (0 : E) ρ
  have hne : S.Nonempty := (sphere_nonempty_of_nonneg hρ.le).image _
  have hle : ∀ y ∈ S, y ≤ ρ * ‖H‖ := by
    rintro _ ⟨δ, hδ, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hδ
    calc ‖H δ‖ ≤ ‖H‖ * ‖δ‖ := H.le_opNorm δ
      _ = ρ * ‖H‖ := by rw [hδ, mul_comm]
  have hbdd : BddAbove S := ⟨ρ * ‖H‖, hle⟩
  refine le_antisymm (csSup_le hne hle) ?_
  have hsSup_nonneg : 0 ≤ sSup S := Real.sSup_nonneg (by rintro _ ⟨δ, -, rfl⟩; exact norm_nonneg _)
  have hop : ‖H‖ ≤ ρ⁻¹ * sSup S := by
    refine ContinuousLinearMap.opNorm_le_bound H (by positivity) fun x ↦ ?_
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let δ : E := (ρ * ‖x‖⁻¹) • x
      have hδ_mem : δ ∈ Metric.sphere (0 : E) ρ := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity),
          mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one]
      have hHδ : ‖H δ‖ ≤ sSup S := le_csSup hbdd ⟨δ, hδ_mem, rfl⟩
      have hscale : ‖H δ‖ = (ρ * ‖x‖⁻¹) * ‖H x‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hscale] at hHδ
      calc ‖H x‖ = (ρ⁻¹ * ‖x‖) * ((ρ * ‖x‖⁻¹) * ‖H x‖) := by
            field_simp [hρ.ne', hx_pos.ne']
        _ ≤ (ρ⁻¹ * ‖x‖) * sSup S :=
            mul_le_mul_of_nonneg_left hHδ (by positivity)
        _ = (ρ⁻¹ * sSup S) * ‖x‖ := by ring
  calc ρ * ‖H‖ ≤ ρ * (ρ⁻¹ * sSup S) := mul_le_mul_of_nonneg_left hop hρ.le
    _ = sSup S := by field_simp [hρ.ne']

/-- Small-radius limit of the normalized curvature index: if `gradient (scoreNorm v)` has
Fréchet derivative `H` at `x` on a nontrivial Hilbert space `E`, then
`ρ⁻¹ * fullCurvatureIndex v ρ x → ‖H‖` as `ρ → 0⁺`. -/
theorem tendsto_inv_mul_fullCurvatureIndex_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {v : E → E} {H : E →L[ℝ] E} {x : E}
    (hH : HasFDerivAt (gradient (scoreNorm v)) H x) :
    Tendsto (fun ρ : ℝ ↦ ρ⁻¹ * fullCurvatureIndex v ρ x) (𝓝[>] 0) (𝓝 ‖H‖) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hlittle := Asymptotics.isLittleO_iff.mp hH.isLittleO (half_pos hε)
  rw [Metric.eventually_nhds_iff] at hlittle
  obtain ⟨r, hr_pos, hr⟩ := hlittle
  refine ⟨r, hr_pos, fun ρ hρ_pos hρ_dist ↦ ?_⟩
  have hρ : 0 < ρ := hρ_pos
  have hρ_lt : ρ < r := by
    simpa [Real.dist_eq, sub_zero, abs_of_pos hρ] using hρ_dist
  have hdiff_ball : ∀ δ ∈ Metric.sphere (0 : E) ρ,
      ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x - H δ‖ ≤ (ε / 2) * ρ := by
    intro δ hδ
    rw [mem_sphere_zero_iff_norm] at hδ
    have hdist : dist (x + δ) x < r := by
      simpa [dist_eq_norm, add_sub_cancel_left, hδ] using hρ_lt
    have h := hr hdist
    simpa [add_sub_cancel_left, hδ] using h
  have hsph_ne : (Metric.sphere (0 : E) ρ).Nonempty := sphere_nonempty_of_nonneg hρ.le
  have himg_ne : (curvatureDiff v x '' Metric.sphere (0 : E) ρ).Nonempty := hsph_ne.image _
  have hupper_pt : ∀ δ ∈ Metric.sphere (0 : E) ρ,
      curvatureDiff v x δ ≤ (‖H‖ + ε / 2) * ρ := by
    intro δ hδ
    have hδ_norm : ‖δ‖ = ρ := mem_sphere_zero_iff_norm.mp hδ
    have htri : ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x‖ ≤
        ‖H δ‖ + ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x - H δ‖ := by
      calc ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x‖
          = ‖H δ + (gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x - H δ)‖ := by
              abel_nf
        _ ≤ ‖H δ‖ + ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x - H δ‖ :=
            norm_add_le _ _
    have hHδ : ‖H δ‖ ≤ ‖H‖ * ρ := by simpa [hδ_norm] using H.le_opNorm δ
    rw [curvatureDiff_apply]
    linarith [hdiff_ball δ hδ]
  have hbdd : BddAbove (curvatureDiff v x '' Metric.sphere (0 : E) ρ) :=
    ⟨(‖H‖ + ε / 2) * ρ, by rintro _ ⟨δ, hδ, rfl⟩; exact hupper_pt δ hδ⟩
  have hfull_upper : fullCurvatureIndex v ρ x ≤ (‖H‖ + ε / 2) * ρ :=
    csSup_le himg_ne (by rintro _ ⟨δ, hδ, rfl⟩; exact hupper_pt δ hδ)
  have hfull_lower : ρ * ‖H‖ - (ε / 2) * ρ ≤ fullCurvatureIndex v ρ x := by
    have hH_le : ∀ δ ∈ Metric.sphere (0 : E) ρ,
        ‖H δ‖ ≤ fullCurvatureIndex v ρ x + (ε / 2) * ρ := by
      intro δ hδ
      have hrev : ‖H δ‖ - ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x - H δ‖ ≤
          ‖gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x‖ := by
        rw [norm_sub_rev (gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x) (H δ)]
        simpa [sub_sub_cancel] using
          norm_sub_norm_le (H δ)
            (H δ - (gradient (scoreNorm v) (x + δ) - gradient (scoreNorm v) x))
      have hle_sup : curvatureDiff v x δ ≤ fullCurvatureIndex v ρ x :=
        le_csSup hbdd ⟨δ, hδ, rfl⟩
      rw [curvatureDiff_apply] at hle_sup
      linarith [hdiff_ball δ hδ]
    have hsSup_H : sSup ((fun δ : E ↦ ‖H δ‖) '' Metric.sphere 0 ρ) ≤
        fullCurvatureIndex v ρ x + (ε / 2) * ρ :=
      csSup_le (hsph_ne.image _) (by rintro _ ⟨δ, hδ, rfl⟩; exact hH_le δ hδ)
    rw [sSup_norm_clm_sphere H hρ] at hsSup_H
    linarith
  have hdiv_upper : ρ⁻¹ * fullCurvatureIndex v ρ x ≤ ‖H‖ + ε / 2 := by
    calc ρ⁻¹ * fullCurvatureIndex v ρ x
        ≤ ρ⁻¹ * ((‖H‖ + ε / 2) * ρ) := mul_le_mul_of_nonneg_left hfull_upper (by positivity)
      _ = ‖H‖ + ε / 2 := by field_simp [hρ.ne']
  have hdiv_lower : ‖H‖ - ε / 2 ≤ ρ⁻¹ * fullCurvatureIndex v ρ x := by
    calc ‖H‖ - ε / 2
        = ρ⁻¹ * (ρ * ‖H‖ - (ε / 2) * ρ) := by field_simp [hρ.ne']
      _ ≤ ρ⁻¹ * fullCurvatureIndex v ρ x := mul_le_mul_of_nonneg_left hfull_lower (by positivity)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Specialization of `tendsto_inv_mul_fullCurvatureIndex_zero` when `gradient (scoreNorm v)`
is differentiable at `x`, with limit `‖scoreNormHessian v x‖`. -/
theorem tendsto_inv_mul_fullCurvatureIndex_zero_of_differentiableAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {v : E → E} {x : E} (h : DifferentiableAt ℝ (gradient (scoreNorm v)) x) :
    Tendsto (fun ρ : ℝ ↦ ρ⁻¹ * fullCurvatureIndex v ρ x) (𝓝[>] 0)
      (𝓝 ‖scoreNormHessian v x‖) :=
  tendsto_inv_mul_fullCurvatureIndex_zero (Optimization.hasFDerivAt_gradHessian h)

/-- Spectral norm identity for a symmetric continuous linear operator on a finite-dimensional
nontrivial real inner product space, parameterized by `hn : Module.finrank ℝ E = n`:
`‖H‖ = ⨆ i : Fin n, |hH.eigenvalues hn i|`. -/
theorem opNorm_eq_iSup_abs_eigenvalues_of_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ‖H‖ = ⨆ i : Fin n, |hH.eigenvalues hn i| := by
  have hn_pos : 0 < n := hn ▸ Module.finrank_pos
  let i0 : Fin n := ⟨0, hn_pos⟩
  have : Nonempty (Fin n) := ⟨i0⟩
  let b := hH.eigenvectorBasis hn
  let μ := hH.eigenvalues hn
  let M : ℝ := ⨆ i : Fin n, |μ i|
  have hM_nonneg : 0 ≤ M :=
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (abs_nonneg (μ i0))
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound H hM_nonneg fun x ↦ ?_
    have hsq : ‖H x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      have hHx_sq : ‖b.repr (H x)‖ ^ 2 = ∑ i : Fin n, ‖b.repr (H x) i‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (b.repr (H x))
      have hx_sq : ‖b.repr x‖ ^ 2 = ∑ i : Fin n, ‖b.repr x i‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (b.repr x)
      rw [← b.repr.norm_map (H x), ← b.repr.norm_map x, hHx_sq, mul_pow, hx_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcoord : b.repr (H x) i = μ i * b.repr x i :=
        hH.eigenvectorBasis_apply_self_apply hn x i
      rw [hcoord, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_pow]
      have hi_le : |μ i| ≤ M :=
        le_ciSup (f := fun j : Fin n ↦ |μ j|) (Finite.bddAbove_range _) i
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [abs_nonneg (μ i)]) hi_le) (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg hM_nonneg (norm_nonneg x))
  · refine ciSup_le fun i ↦ ?_
    have hbi_norm : ‖b i‖ = 1 := b.norm_eq_one i
    have hHbi : H (b i) = μ i • b i := hH.apply_eigenvectorBasis hn i
    calc |μ i| = |μ i| * ‖b i‖ := by rw [hbi_norm, mul_one]
      _ = ‖μ i • b i‖ := (norm_smul (μ i) (b i)).symm
      _ = ‖H (b i)‖ := by rw [hHbi]
      _ ≤ ‖H‖ * ‖b i‖ := H.le_opNorm (b i)
      _ = ‖H‖ := by rw [hbi_norm, mul_one]

/-- Spectral norm identity for a symmetric continuous linear operator on a finite-dimensional
nontrivial real inner product space:
`‖H‖ = ⨆ i : Fin (Module.finrank ℝ E), |hH.eigenvalues rfl i|`. -/
theorem opNorm_eq_iSup_abs_eigenvalues {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) :
    ‖H‖ = ⨆ i : Fin (Module.finrank ℝ E), |hH.eigenvalues rfl i| :=
  opNorm_eq_iSup_abs_eigenvalues_of_finrank hH rfl

/-- When `H` is positive semidefinite (`LinearMap.IsPositive`), all eigenvalues are nonnegative
and the operator norm equals `⨆ i : Fin n, hH.isSymmetric.eigenvalues hn i`. -/
theorem opNorm_eq_iSup_eigenvalues_of_isPositive_of_finrank {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ‖H‖ = ⨆ i : Fin n, hH.isSymmetric.eigenvalues hn i := by
  rw [opNorm_eq_iSup_abs_eigenvalues_of_finrank hH.isSymmetric hn]
  refine iSup_congr fun i ↦ ?_
  exact abs_of_nonneg (hH.nonneg_eigenvalues hn i)

/-- When `H` is positive semidefinite (`LinearMap.IsPositive`), the operator norm equals
`⨆ i : Fin (Module.finrank ℝ E), hH.isSymmetric.eigenvalues rfl i`. -/
theorem opNorm_eq_iSup_eigenvalues_of_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive) :
    ‖H‖ = ⨆ i : Fin (Module.finrank ℝ E), hH.isSymmetric.eigenvalues rfl i :=
  opNorm_eq_iSup_eigenvalues_of_isPositive_of_finrank hH rfl

/-- Since Mathlib's ordered eigenbasis lists eigenvalues in decreasing order, the operator norm
of a positive semidefinite operator on a nontrivial finite-dimensional space equals its leading
eigenvalue `hH.isSymmetric.eigenvalues rfl ⟨0, Module.finrank_pos⟩`. -/
theorem opNorm_eq_largest_eigenvalue_of_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive) :
    ‖H‖ = hH.isSymmetric.eigenvalues rfl ⟨0, Module.finrank_pos⟩ := by
  have : NeZero (Module.finrank ℝ E) := ⟨Module.finrank_pos.ne'⟩
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨0⟩
  rw [opNorm_eq_iSup_eigenvalues_of_isPositive hH]
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun i ↦ hH.isSymmetric.eigenvalues_antitone rfl (Fin.zero_le i)
  · exact le_ciSup (Finite.bddAbove_range _) (0 : Fin (Module.finrank ℝ E))

end TaylorAndSpectrum

/-! ### Section 4: Threshold Detection and Empirical ROC Monotonicity -/

section DetectionAndROC

/-- High-risk step detection predicate: a step with curvature index `H_val` is flagged at
threshold `ε` when `ε ≤ H_val`. -/
def isHighRiskStep (H_val ε : ℝ) : Prop :=
  ε ≤ H_val

lemma isHighRiskStep_def (H_val ε : ℝ) :
    isHighRiskStep H_val ε ↔ ε ≤ H_val := Iff.rfl

@[simp, grind =]
lemma isHighRiskStep_iff (H_val ε : ℝ) :
    isHighRiskStep H_val ε ↔ ε ≤ H_val := Iff.rfl

/-- Lowering the detection threshold `ε` weakly enlarges the set of flagged steps:
`isHighRiskStep H_val` is antitone in `ε`. -/
theorem antitone_isHighRiskStep (H_val : ℝ) :
    Antitone (isHighRiskStep H_val) :=
  fun _ _ hε h ↦ hε.trans h

/-- Explicit implication form of `antitone_isHighRiskStep`. -/
theorem isHighRiskStep.mono_threshold {H_val ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (h : isHighRiskStep H_val ε₂) : isHighRiskStep H_val ε₁ :=
  antitone_isHighRiskStep H_val hε h

/-- Strict high-risk step detection predicate (Section 4.1 prose, line 387): a step with
curvature index `H_val` is strictly flagged at threshold `ε` when `ε < H_val`. -/
def isStrictHighRiskStep (H_val ε : ℝ) : Prop :=
  ε < H_val

lemma isStrictHighRiskStep_def (H_val ε : ℝ) :
    isStrictHighRiskStep H_val ε ↔ ε < H_val := Iff.rfl

@[simp, grind =]
lemma isStrictHighRiskStep_iff (H_val ε : ℝ) :
    isStrictHighRiskStep H_val ε ↔ ε < H_val := Iff.rfl

/-- Lowering the detection threshold `ε` weakly enlarges the set of strictly flagged steps:
`isStrictHighRiskStep H_val` is antitone in `ε`. -/
theorem antitone_isStrictHighRiskStep (H_val : ℝ) :
    Antitone (isStrictHighRiskStep H_val) :=
  fun _ _ hε h ↦ hε.trans_lt h

/-- Every strict high-risk step (`ε < H_val`) satisfies the nonstrict threshold predicate
(`ε ≤ H_val`). -/
theorem isStrictHighRiskStep.isHighRiskStep {H_val ε : ℝ}
    (h : isStrictHighRiskStep H_val ε) : isHighRiskStep H_val ε :=
  le_of_lt h

/-- Away from the boundary `H_val = ε`, nonstrict (`isHighRiskStep`) and strict
(`isStrictHighRiskStep`) threshold detection coincide. -/
theorem isHighRiskStep_iff_isStrictHighRiskStep_of_ne {H_val ε : ℝ} (hne : H_val ≠ ε) :
    isHighRiskStep H_val ε ↔ isStrictHighRiskStep H_val ε :=
  ⟨fun h ↦ lt_of_le_of_ne h hne.symm, fun h ↦ le_of_lt h⟩

/-- Empirical true positive rate (TPR) on finite sample set `S` with ground-truth label
`isHall` and detection score `index` at threshold `ε`. Returns `0` when `S` contains no
positive (`isHall x = true`) samples. -/
noncomputable def empiricalTPR {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) : ℝ :=
  if (S.filter (fun x ↦ isHall x = true)).card = 0 then 0
  else ((S.filter (fun x ↦ isHall x = true ∧ ε ≤ index x)).card : ℝ) /
    ((S.filter (fun x ↦ isHall x = true)).card : ℝ)

lemma empiricalTPR_def {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) :
    empiricalTPR S isHall index ε =
      if (S.filter (fun x ↦ isHall x = true)).card = 0 then 0
      else ((S.filter (fun x ↦ isHall x = true ∧ ε ≤ index x)).card : ℝ) /
        ((S.filter (fun x ↦ isHall x = true)).card : ℝ) := rfl

/-- Empirical false positive rate (FPR) on finite sample set `S` with ground-truth label
`isHall` and detection score `index` at threshold `ε`. Returns `0` when `S` contains no
negative (`isHall x = false`) samples. -/
noncomputable def empiricalFPR {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) : ℝ :=
  if (S.filter (fun x ↦ isHall x = false)).card = 0 then 0
  else ((S.filter (fun x ↦ isHall x = false ∧ ε ≤ index x)).card : ℝ) /
    ((S.filter (fun x ↦ isHall x = false)).card : ℝ)

lemma empiricalFPR_def {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) :
    empiricalFPR S isHall index ε =
      if (S.filter (fun x ↦ isHall x = false)).card = 0 then 0
      else ((S.filter (fun x ↦ isHall x = false ∧ ε ≤ index x)).card : ℝ) /
        ((S.filter (fun x ↦ isHall x = false)).card : ℝ) := rfl

private lemma empiricalRate_nonneg {α : Type*} (S : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    0 ≤ if (S.filter p).card = 0 then (0 : ℝ)
      else ((S.filter (fun x ↦ p x ∧ q x)).card : ℝ) / ((S.filter p).card : ℝ) := by
  split_ifs
  · exact le_rfl
  · positivity

private lemma empiricalRate_le_one {α : Type*} (S : Finset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (if (S.filter p).card = 0 then (0 : ℝ)
      else ((S.filter (fun x ↦ p x ∧ q x)).card : ℝ) / ((S.filter p).card : ℝ)) ≤ 1 := by
  split_ifs with h0
  · exact zero_le_one
  · have hpos : (0 : ℝ) < ((S.filter p).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hsub : S.filter (fun x ↦ p x ∧ q x) ⊆ S.filter p := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)

private lemma empiricalRate_antitone_threshold {α : Type*} (S : Finset α)
    (p : α → Prop) [DecidablePred p] (index : α → ℝ) :
    Antitone (fun ε : ℝ ↦
      if (S.filter p).card = 0 then (0 : ℝ)
      else ((S.filter (fun x ↦ p x ∧ ε ≤ index x)).card : ℝ) /
        ((S.filter p).card : ℝ)) := by
  intro ε₁ ε₂ hε
  dsimp only
  split_ifs with h0
  · exact le_rfl
  · have hpos : (0 : ℝ) < ((S.filter p).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hsub : S.filter (fun x ↦ p x ∧ ε₂ ≤ index x) ⊆
        S.filter (fun x ↦ p x ∧ ε₁ ≤ index x) := by
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1, hε.trans hx.2.2⟩
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) hpos.le

/-- `0 ≤ empiricalTPR S isHall index ε`. -/
theorem empiricalTPR_nonneg {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) :
    0 ≤ empiricalTPR S isHall index ε := by
  rw [empiricalTPR_def]
  exact empiricalRate_nonneg S (fun x ↦ isHall x = true) (fun x ↦ ε ≤ index x)

/-- `empiricalTPR S isHall index ε ≤ 1`. -/
theorem empiricalTPR_le_one {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) :
    empiricalTPR S isHall index ε ≤ 1 := by
  rw [empiricalTPR_def]
  exact empiricalRate_le_one S (fun x ↦ isHall x = true) (fun x ↦ ε ≤ index x)

/-- `0 ≤ empiricalFPR S isHall index ε`. -/
theorem empiricalFPR_nonneg {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) :
    0 ≤ empiricalFPR S isHall index ε := by
  rw [empiricalFPR_def]
  exact empiricalRate_nonneg S (fun x ↦ isHall x = false) (fun x ↦ ε ≤ index x)

/-- `empiricalFPR S isHall index ε ≤ 1`. -/
theorem empiricalFPR_le_one {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ) :
    empiricalFPR S isHall index ε ≤ 1 := by
  rw [empiricalFPR_def]
  exact empiricalRate_le_one S (fun x ↦ isHall x = false) (fun x ↦ ε ≤ index x)

/-- `empiricalTPR S isHall index` is antitone in the threshold `ε`: lowering `ε` never
decreases TPR. -/
theorem empiricalTPR_antitone {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) :
    Antitone (empiricalTPR S isHall index) := by
  intro ε₁ ε₂ hε
  rw [empiricalTPR_def, empiricalTPR_def]
  exact empiricalRate_antitone_threshold S (fun x ↦ isHall x = true) index hε

/-- `empiricalFPR S isHall index` is antitone in the threshold `ε`: lowering `ε` never
decreases FPR. -/
theorem empiricalFPR_antitone {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) :
    Antitone (empiricalFPR S isHall index) := by
  intro ε₁ ε₂ hε
  rw [empiricalFPR_def, empiricalFPR_def]
  exact empiricalRate_antitone_threshold S (fun x ↦ isHall x = false) index hε

/-- Joint ROC monotonicity: if `ε₁ ≤ ε₂`, both `empiricalFPR` and `empiricalTPR` at `ε₁` are
at least those at `ε₂`. -/
theorem empiricalROC_monotone {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    empiricalFPR S isHall index ε₂ ≤ empiricalFPR S isHall index ε₁ ∧
      empiricalTPR S isHall index ε₂ ≤ empiricalTPR S isHall index ε₁ :=
  ⟨empiricalFPR_antitone S isHall index hε, empiricalTPR_antitone S isHall index hε⟩

private lemma empiricalRate_eq_one_of_le_min {α : Type*} (S : Finset α) (p : α → Prop)
    [DecidablePred p] (index : α → ℝ) (ε : ℝ) (hp : (S.filter p).Nonempty)
    (hmin : ε ≤ (S.filter p).inf' hp index) :
    (if (S.filter p).card = 0 then (0 : ℝ)
      else ((S.filter (fun x ↦ p x ∧ ε ≤ index x)).card : ℝ) /
        ((S.filter p).card : ℝ)) = 1 := by
  have hne : (S.filter p).card ≠ 0 := hp.card_pos.ne'
  split_ifs with h0
  · exact False.elim (hne h0)
  · have heq : S.filter (fun x ↦ p x ∧ ε ≤ index x) = S.filter p := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hx, hpx, _⟩ ↦ ⟨hx, hpx⟩, fun ⟨hx, hpx⟩ ↦
        ⟨hx, hpx, (Finset.le_inf'_iff hp index).mp hmin x (Finset.mem_filter.mpr ⟨hx, hpx⟩)⟩⟩
    rw [heq]
    exact div_self (Nat.cast_ne_zero.mpr hne)

private lemma empiricalRate_eq_zero_of_max_lt {α : Type*} (S : Finset α) (p : α → Prop)
    [DecidablePred p] (index : α → ℝ) (ε : ℝ) (hp : (S.filter p).Nonempty)
    (hmax : (S.filter p).sup' hp index < ε) :
    (if (S.filter p).card = 0 then (0 : ℝ)
      else ((S.filter (fun x ↦ p x ∧ ε ≤ index x)).card : ℝ) /
        ((S.filter p).card : ℝ)) = 0 := by
  have hne : (S.filter p).card ≠ 0 := hp.card_pos.ne'
  split_ifs with h0
  · exact False.elim (hne h0)
  · have hempty : S.filter (fun x ↦ p x ∧ ε ≤ index x) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Finset.mem_filter] at hx
      have hlt := (Finset.sup'_lt_iff hp).mp hmax x (Finset.mem_filter.mpr ⟨hx.1, hx.2.1⟩)
      linarith [hx.2.2]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- When `S` contains at least one positive sample and `ε` is at most the minimum index on
positive samples, `empiricalTPR S isHall index ε = 1`. -/
theorem empiricalTPR_eq_one_of_le_min {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ)
    (hpos : (S.filter (fun x ↦ isHall x = true)).Nonempty)
    (hmin : ε ≤ (S.filter (fun x ↦ isHall x = true)).inf' hpos index) :
    empiricalTPR S isHall index ε = 1 := by
  rw [empiricalTPR_def]
  exact empiricalRate_eq_one_of_le_min S (fun x ↦ isHall x = true) index ε hpos hmin

/-- Universal-inequality form of `empiricalTPR_eq_one_of_le_min`. -/
theorem empiricalTPR_eq_one_of_forall_le {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ)
    (hpos : ∃ x ∈ S, isHall x = true)
    (hmin : ∀ x ∈ S, isHall x = true → ε ≤ index x) :
    empiricalTPR S isHall index ε = 1 := by
  obtain ⟨x₀, hx₀, hh₀⟩ := hpos
  have hne : (S.filter (fun x ↦ isHall x = true)).Nonempty :=
    ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hh₀⟩⟩
  refine empiricalTPR_eq_one_of_le_min S isHall index ε hne ?_
  rw [Finset.le_inf'_iff]
  intro x hx
  rw [Finset.mem_filter] at hx
  exact hmin x hx.1 hx.2

/-- When `S` contains at least one positive sample and the maximum index on positive samples is
strictly below `ε`, `empiricalTPR S isHall index ε = 0`. -/
theorem empiricalTPR_eq_zero_of_max_lt {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ)
    (hpos : (S.filter (fun x ↦ isHall x = true)).Nonempty)
    (hmax : (S.filter (fun x ↦ isHall x = true)).sup' hpos index < ε) :
    empiricalTPR S isHall index ε = 0 := by
  rw [empiricalTPR_def]
  exact empiricalRate_eq_zero_of_max_lt S (fun x ↦ isHall x = true) index ε hpos hmax

/-- Universal-inequality form of `empiricalTPR_eq_zero_of_max_lt`, valid even if `S` has no
positive samples. -/
theorem empiricalTPR_eq_zero_of_forall_lt {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ)
    (hmax : ∀ x ∈ S, isHall x = true → index x < ε) :
    empiricalTPR S isHall index ε = 0 := by
  by_cases hpos : (S.filter (fun x ↦ isHall x = true)).Nonempty
  · exact empiricalTPR_eq_zero_of_max_lt S isHall index ε hpos
      ((Finset.sup'_lt_iff hpos).mpr fun x hx ↦
        hmax x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
  · have hemp : (S.filter (fun x ↦ isHall x = true)).card = 0 :=
      Finset.not_nonempty_iff_eq_empty.mp hpos ▸ Finset.card_empty
    rw [empiricalTPR_def]
    split_ifs
    rfl

/-- When `S` contains at least one negative sample and `ε` is at most the minimum index on
negative samples, `empiricalFPR S isHall index ε = 1`. -/
theorem empiricalFPR_eq_one_of_le_min {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ)
    (hneg : (S.filter (fun x ↦ isHall x = false)).Nonempty)
    (hmin : ε ≤ (S.filter (fun x ↦ isHall x = false)).inf' hneg index) :
    empiricalFPR S isHall index ε = 1 := by
  rw [empiricalFPR_def]
  exact empiricalRate_eq_one_of_le_min S (fun x ↦ isHall x = false) index ε hneg hmin

/-- When `S` contains at least one negative sample and the maximum index on negative samples is
strictly below `ε`, `empiricalFPR S isHall index ε = 0`. -/
theorem empiricalFPR_eq_zero_of_max_lt {α : Type*} (S : Finset α) (isHall : α → Bool)
    (index : α → ℝ) (ε : ℝ)
    (hneg : (S.filter (fun x ↦ isHall x = false)).Nonempty)
    (hmax : (S.filter (fun x ↦ isHall x = false)).sup' hneg index < ε) :
    empiricalFPR S isHall index ε = 0 := by
  rw [empiricalFPR_def]
  exact empiricalRate_eq_zero_of_max_lt S (fun x ↦ isHall x = false) index ε hneg hmax

end DetectionAndROC

/-! ### Section 5: Intended-Domain Benchmark Witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: for the linear score field
`v x = (-x₀, -3 x₁)`, at `x = (1, 0)` we have `v x ≠ 0`, `scoreNorm v x = 1`,
`gradient (scoreNorm v) x = (1, 0)`, and `approxCurvatureIndex v ρ x ≤ fullCurvatureIndex v ρ x`
for every `0 ≤ ρ < 1`. -/
theorem exists_score_curvature_witness :
    ∃ (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)),
      v x ≠ 0 ∧
      scoreNorm v x = 1 ∧
      gradient (scoreNorm v) x = EuclideanSpace.single 0 1 ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 →
        approxCurvatureIndex v ρ x ≤ fullCurvatureIndex v ρ x := by
  let vLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![-u 0, -3 * u 1]
      map_add' := fun u w ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  let Dv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    vLin.toContinuousLinearMap
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Dv
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx0 : x 0 = 1 := by simp [x]
  have hx1 : x 1 = 0 := by simp [x]
  have hinner : ∀ u w : EuclideanSpace ℝ (Fin 2),
      ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := fun u w ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  have hDv_sym : (Dv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
    intro u w
    change ⟪Dv u, w⟫_ℝ = ⟪u, Dv w⟫_ℝ
    rw [hinner, hinner]
    change (-u 0) * w 0 + (-3 * u 1) * w 1 = u 0 * (-w 0) + u 1 * (-3 * w 1)
    ring
  have hvx : v x ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    change -x 0 = 0 at h0
    rw [hx0] at h0
    norm_num at h0
  have hnorm_sq : ‖v x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hinner]
    change (-x 0) * (-x 0) + (-3 * x 1) * (-3 * x 1) = 1
    rw [hx0, hx1]
    norm_num
  have hnorm : scoreNorm v x = 1 := by
    rw [scoreNorm_apply, ← Real.sqrt_sq (norm_nonneg (v x)), hnorm_sq, Real.sqrt_one]
  have hgrad : gradient (scoreNorm v) x = x := by
    rw [gradient_scoreNorm Dv.hasFDerivAt hvx, adjoint_eq_of_isSymmetric hDv_sym,
      show ‖v x‖ = 1 from hnorm]
    ext i
    fin_cases i
    · change (1 / (1 : ℝ)) * (-(-x 0)) = x 0
      rw [hx0]; norm_num
    · change (1 / (1 : ℝ)) * (-3 * (-3 * x 1)) = x 1
      rw [hx1]; norm_num
  refine ⟨v, x, hvx, hnorm, hgrad, fun ρ hρ hρ1 ↦ ?_⟩
  have hcont_norm : ContinuousOn (fun δ ↦ scoreNorm v (x + δ)) (Metric.sphere 0 ρ) :=
    (Dv.continuous.comp (continuous_const.add continuous_id)).norm.continuousOn
  have hne_sphere : ∀ δ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) ρ, v (x + δ) ≠ 0 := by
    intro δ hδ h0
    rw [mem_sphere_zero_iff_norm] at hδ
    have hc0 : (x + δ) 0 = 0 := by
      have := congr_fun (congr_arg WithLp.ofLp h0) 0
      change -(x + δ) 0 = 0 at this
      linarith
    have hc1 : (x + δ) 1 = 0 := by
      have := congr_fun (congr_arg WithLp.ofLp h0) 1
      change -3 * (x + δ) 1 = 0 at this
      linarith
    have hxd : x + δ = 0 := by
      ext i; fin_cases i <;> simp [hc0, hc1]
    have hx_norm : ‖x‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg x), ← real_inner_self_eq_norm_sq, hinner, hx0, hx1]
      norm_num
    have htri : ‖x‖ - ‖δ‖ ≤ ‖x + δ‖ := by simpa using norm_sub_norm_le x (-δ)
    rw [hδ, hx_norm, hxd, norm_zero] at htri
    linarith
  have hcont_grad : ContinuousOn (fun δ ↦ gradient (scoreNorm v) (x + δ))
      (Metric.sphere 0 ρ) := by
    have hcongr : Set.EqOn (fun δ ↦ gradient (scoreNorm v) (x + δ))
        (fun δ ↦ (1 / ‖v (x + δ)‖) • Dv (v (x + δ))) (Metric.sphere 0 ρ) := by
      intro δ hδ
      dsimp only [v]
      rw [gradient_scoreNorm Dv.hasFDerivAt (hne_sphere δ hδ),
        adjoint_eq_of_isSymmetric hDv_sym]
    have hv_cont : Continuous (fun δ ↦ v (x + δ)) :=
      Dv.continuous.comp (continuous_const.add continuous_id)
    have hdiv : ContinuousOn (fun δ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) / ‖v (x + δ)‖)
        (Metric.sphere 0 ρ) :=
      continuousOn_const.div hv_cont.norm.continuousOn
        fun δ hδ ↦ norm_ne_zero_iff.mpr (hne_sphere δ hδ)
    exact (hdiv.smul (Dv.continuous.comp hv_cont).continuousOn).congr hcongr
  exact approxCurvatureIndex_le_fullCurvatureIndex v ρ x hρ hcont_norm hcont_grad

/-- Concrete finite-sample ROC witness on `Fin 4`: with two positive samples (indices `0.12`,
`0.08`) and two negative samples (indices `0.05`, `0.03`), lowering the threshold from `1 / 10`
to `3 / 50` raises `empiricalTPR` from `1 / 2` to `1` while keeping `empiricalFPR = 0`. -/
theorem exists_empiricalROC_witness :
    let S : Finset (Fin 4) := Finset.univ
    let isHall : Fin 4 → Bool := ![true, true, false, false]
    let index : Fin 4 → ℝ := ![0.12, 0.08, 0.05, 0.03]
    empiricalTPR S isHall index (1 / 10) = 1 / 2 ∧
      empiricalFPR S isHall index (1 / 10) = 0 ∧
      empiricalTPR S isHall index (3 / 50) = 1 ∧
      empiricalFPR S isHall index (3 / 50) = 0 := by
  intro S isHall index
  have hpos_card : (S.filter (fun x ↦ isHall x = true)).card = 2 := by decide
  have hneg_card : (S.filter (fun x ↦ isHall x = false)).card = 2 := by decide
  have htpr10 : (S.filter (fun x ↦ isHall x = true ∧ (1 / 10 : ℝ) ≤ index x)).card = 1 := by
    have heq : S.filter (fun x ↦ isHall x = true ∧ (1 / 10 : ℝ) ≤ index x) = {0} := by
      ext x
      fin_cases x <;> simp [S, isHall, index] <;> norm_num
    rw [heq, Finset.card_singleton]
  have hfpr10 : (S.filter (fun x ↦ isHall x = false ∧ (1 / 10 : ℝ) ≤ index x)).card = 0 := by
    have heq : S.filter (fun x ↦ isHall x = false ∧ (1 / 10 : ℝ) ≤ index x) = ∅ := by
      ext x
      fin_cases x <;> simp [S, isHall, index] <;> norm_num
    rw [heq, Finset.card_empty]
  have htpr06 : (S.filter (fun x ↦ isHall x = true ∧ (3 / 50 : ℝ) ≤ index x)).card = 2 := by
    have heq : S.filter (fun x ↦ isHall x = true ∧ (3 / 50 : ℝ) ≤ index x) = {0, 1} := by
      ext x
      fin_cases x <;> simp [S, isHall, index] <;> norm_num
    rw [heq]; decide
  have hfpr06 : (S.filter (fun x ↦ isHall x = false ∧ (3 / 50 : ℝ) ≤ index x)).card = 0 := by
    have heq : S.filter (fun x ↦ isHall x = false ∧ (3 / 50 : ℝ) ≤ index x) = ∅ := by
      ext x
      fin_cases x <;> simp [S, isHall, index] <;> norm_num
    rw [heq, Finset.card_empty]
  rw [empiricalTPR_def, empiricalTPR_def, empiricalFPR_def, empiricalFPR_def,
    hpos_card, hneg_card, htpr10, hfpr10, htpr06, hfpr06]
  norm_num

end Witnesses

end Papers.arxiv_2507_12201
