module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2507_13836.EmbeddedBundles
public import Papers.arxiv_2507_13836.SobolevCurves

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2507_13836.IntegralCalculusHelpers
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Elastic Geodesics in a Force Field and Piecewise-Linear Discretization

Formalization under standard Lean axioms of the geodesic Dirichlet energy and variational geodesic
equation from Section 1 together with Section 6.1 on the Sobolev curve manifold `H¹([0, T], ℝ^d)`
of Laura Weigl, Ronny Bergmann, and Anton Schiela,
*"Newton's method for nonlinear mappings into vector bundles Part II: Application to Variational
Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **Sphere projection, normalization retraction, and non-conservative winding force**:
  `sphereOrthProj`, `sphereOrthProj_eq_starProjection`,
  `sphereOrthProj_eq_submersedFiber_starProjection`,
  `mem_sphereSubmersedFiber_iff_sphereOrthProj`, `sphereOrthProjDeriv`,
  `hasFDerivAt_sphereOrthProj`, `sphereNormRetraction`, `norm_add_sq_eq_one_add_norm_sq`,
  `sphereNormRetraction_mem_sphere`, `hasFDerivAt_sphereNormRetraction_zero`, `windingForce`,
  `windingForce_not_symmetric_fderiv`.
- **Parametric calculus helpers**: defined in `IntegralCalculusHelpers.lean`
  (`hasDerivAt_const_add_smul`, `hasDerivAt_clm_apply_const`, `hasDerivAt_clm_apply_fun`,
  `hasDerivAt_intervalIntegral_of_continuous`, `hasDerivAt_integral_transported_inner`,
  `hasDerivAt_integral_dual_transport`).
- **Dirichlet energy, `H¹` admissible curves, and elastic geodesic Newton derivative**:
  `IsAdmissibleCurve`, `isAdmissibleCurve_sphereNormRetraction`, `geodesicDirichletEnergy`,
  `elasticGeodesicResidual`, `elasticGeodesicResidual_zero_force`,
  `hasDerivAt_geodesicDirichletEnergy`, `elasticGeodesicResidual_eq_projected`,
  `elasticGeodesicEuclideanDeriv`, `hasDerivAt_elasticGeodesicResidual`.
- **Piecewise-linear finite-element discretization, `H¹` bridge, and Newton system assembly**:
  `hatScalar`, `pwLinear`, `deriv_pwLinear_Ioo`, `integral_inner_deriv_pwLinear_subinterval`,
  `integral_inner_deriv_pwLinear`, `exists_h1Curve_pwLinear`, `hatBasis`, `pwLinear_hatBasis`,
  `discreteGeodesicRHS`, `discreteGeodesicEuclideanDeriv`, `discreteGeodesicMatrixForm`,
  `discreteGeodesicMatrixForm_eq_add`, `assembledGeodesicRHS`, `assembledGeodesicMatrix`,
  `assembledGeodesicMatrix_eq_zero_of_not_adjacent`, `discreteNewtonNodalDir`,
  `discreteNewtonCurve`, `discreteNewtonCurve_eq_pwLinear`, `mulVec_assembledGeodesicMatrix`,
  `assembledNewtonSystem_iff_variational`, `discreteInfNorm`, `discreteInfNorm_pwLinear_interior`.

## Source correspondence

Anchored to `contentMain.tex` (`arXiv:2507.13836v1`):
- Section 1 Dirichlet energy and variational geodesic formulation (lines 10–25, 592):
  `IsAdmissibleCurve`, `geodesicDirichletEnergy`, `elasticGeodesicResidual_zero_force`,
  `hasDerivAt_geodesicDirichletEnergy`.
- Section 6.1 (lines 569–616) and the covariant derivative formula (lines 603–609):
  `elasticGeodesicResidual`, `elasticGeodesicResidual_eq_projected`,
  `elasticGeodesicEuclideanDeriv`, `hasDerivAt_elasticGeodesicResidual`.
- Discretization and Newton system assembly (lines 618–730):
  `hatScalar`, `pwLinear`, `integral_inner_deriv_pwLinear`, `exists_h1Curve_pwLinear`, `hatBasis`,
  `discreteGeodesicRHS`, `discreteGeodesicEuclideanDeriv`, `discreteGeodesicMatrixForm`,
  `assembledGeodesicRHS`, `assembledGeodesicMatrix`,
  `assembledGeodesicMatrix_eq_zero_of_not_adjacent`, `discreteNewtonNodalDir`,
  `discreteNewtonCurve`, `mulVec_assembledGeodesicMatrix`,
  `assembledNewtonSystem_iff_variational`.
- Numerical sphere setting (lines 731–810):
  `discreteInfNorm`, `windingForce`, `windingForce_not_symmetric_fderiv`, `sphereOrthProj`,
  `sphereOrthProj_eq_submersedFiber_starProjection`, `sphereOrthProjDeriv`,
  `sphereNormRetraction`, `isAdmissibleCurve_sphereNormRetraction`.

## Formalization Notes

- In Section 6.1, `H¹([0, T], M)` is formalized via `H1Curve T d` (`SobolevCurves.lean`) with
  tangent space `TangentH1Curve T d hT P γ`. Admissibility and pointwise sphere constraints are
  evaluated on the continuous `H¹` representative `h1CurveExtVal hT γ`.
-/

public section

open scoped InnerProductSpace Topology

namespace Papers.arxiv_2507_13836

/-! ### Sphere orthogonal projection, normalization retraction, and winding force -/

section SphereGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthogonal projection onto the hyperplane orthogonal to `y`: `Id - ⟪y, ·⟫ • y`. -/
noncomputable def sphereOrthProj (y : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ y).smulRight y
/-- Definitional formula for `sphereOrthProj`. -/
theorem sphereOrthProj_def (y : E) :
    sphereOrthProj y = ContinuousLinearMap.id ℝ E - (innerSL ℝ y).smulRight y := by rfl
@[simp, grind =] theorem sphereOrthProj_apply (y u : E) :
    sphereOrthProj y u = u - ⟪y, u⟫_ℝ • y := by rfl
/-- `sphereOrthProj y` fixes every vector orthogonal to `y`. -/
theorem sphereOrthProj_eq_self_of_inner_eq_zero {y v : E} (hv : ⟪y, v⟫_ℝ = 0) :
    sphereOrthProj y v = v := by simp [hv]
/-- For unit `y`, the image of `sphereOrthProj y` is orthogonal to `y`. -/
theorem inner_sphereOrthProj_left {y : E} (hy : ‖y‖ = 1) (u : E) :
    ⟪y, sphereOrthProj y u⟫_ℝ = 0 := by
  simp [sphereOrthProj_apply, inner_sub_right, inner_smul_right, hy]
/-- For unit `y`, `sphereOrthProj y` annihilates `y`. -/
theorem sphereOrthProj_self {y : E} (hy : ‖y‖ = 1) : sphereOrthProj y y = 0 := by simp [hy]
/-- For unit `y`, `sphereOrthProj y` is pointwise idempotent. -/
theorem sphereOrthProj_idem {y : E} (hy : ‖y‖ = 1) (u : E) :
    sphereOrthProj y (sphereOrthProj y u) = sphereOrthProj y u :=
  sphereOrthProj_eq_self_of_inner_eq_zero (inner_sphereOrthProj_left hy u)
/-- For unit `y`, `sphereOrthProj y` is idempotent as a continuous linear operator. -/
theorem sphereOrthProj_comp_self {y : E} (hy : ‖y‖ = 1) :
    (sphereOrthProj y).comp (sphereOrthProj y) = sphereOrthProj y := by
  ext u; exact sphereOrthProj_idem hy u
/-- For unit `y`, `sphereOrthProj y` equals `(ℝ ∙ y)ᗮ.starProjection`. -/
theorem sphereOrthProj_eq_starProjection {y : E} (hy : ‖y‖ = 1) :
    sphereOrthProj y = (ℝ ∙ y)ᗮ.starProjection := by
  have : CompleteSpace (ℝ ∙ y) := FiniteDimensional.completeSpace ℝ (ℝ ∙ y)
  rw [Submodule.starProjection_orthogonal (ℝ ∙ y)]
  ext u; simp [Submodule.starProjection_unit_singleton ℝ hy u]

/-- On `S² ⊂ ℝ³`, `sphereOrthProj y` agrees with the orthogonal projection `starProjection`
onto the submersed tangent fibre `submersedFiber sphereConstraintDeriv y`. -/
theorem sphereOrthProj_eq_submersedFiber_starProjection
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereOrthProj (y : EuclideanSpace ℝ (Fin 3)) =
      (submersedFiber sphereConstraintDeriv y).starProjection := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [sphereOrthProj_eq_starProjection hy]
  have hSub := sphereSubmersedFiber_eq y
  exact Eq.symm (by generalize_proofs h1 h2; revert h1; rw [hSub]; intro _; rfl)

/-- Membership in `submersedFiber sphereConstraintDeriv y` is invariance under
`sphereOrthProj y`. -/
theorem mem_sphereSubmersedFiber_iff_sphereOrthProj
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ submersedFiber sphereConstraintDeriv y ↔
      sphereOrthProj (y : EuclideanSpace ℝ (Fin 3)) v = v := by
  have hy : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  rw [mem_submersedFiber_iff, sphereConstraintDeriv_apply]
  refine ⟨fun h ↦ sphereOrthProj_eq_self_of_inner_eq_zero (by linarith), fun hv ↦ ?_⟩
  rw [show ⟪(y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ = 0 from hv ▸ inner_sphereOrthProj_left hy v,
    mul_zero]

/-- Fréchet derivative of `y ↦ sphereOrthProj y` at `y`: `v u ↦ -(⟪v, u⟫ • y) - (⟪y, u⟫ • v)`. -/
noncomputable def sphereOrthProjDeriv (y : E) : E →L[ℝ] E →L[ℝ] E :=
  -((ContinuousLinearMap.smulRightL ℝ E E).flip y ∘L (innerSL ℝ : E →L[ℝ] StrongDual ℝ E) +
    ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ y))
/-- Definitional formula for `sphereOrthProjDeriv`. -/
theorem sphereOrthProjDeriv_def (y : E) :
    sphereOrthProjDeriv y =
      -((ContinuousLinearMap.smulRightL ℝ E E).flip y ∘L (innerSL ℝ : E →L[ℝ] StrongDual ℝ E) +
        ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ y)) := by rfl
@[simp, grind =] theorem sphereOrthProjDeriv_apply (y v u : E) :
    sphereOrthProjDeriv y v u = -(⟪v, u⟫_ℝ • y) - (⟪y, u⟫_ℝ • v) := by
  simp [sphereOrthProjDeriv_def]; abel
/-- `sphereOrthProj` has Fréchet derivative `sphereOrthProjDeriv` at every `y : E`. -/
theorem hasFDerivAt_sphereOrthProj (y : E) :
    HasFDerivAt (sphereOrthProj (E := E)) (sphereOrthProjDeriv y) y := by
  let S : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp (innerSL ℝ : E →L[ℝ] StrongDual ℝ E)
  have hS : HasFDerivAt (fun x : E ↦ S x x)
      ((S y).comp (ContinuousLinearMap.id ℝ E) + S.flip y) y :=
    S.hasFDerivAt.clm_apply (hasFDerivAt_id y)
  change HasFDerivAt (fun x ↦ ContinuousLinearMap.id ℝ E - S x x) _ y
  convert (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) y).sub hS using 1
  ext v u; simp [S, sphereOrthProjDeriv_apply]; abel
/-- Exact `fderiv` formula for `sphereOrthProj`. -/
@[simp] theorem fderiv_sphereOrthProj (y : E) :
    fderiv ℝ (sphereOrthProj (E := E)) y = sphereOrthProjDeriv y :=
  (hasFDerivAt_sphereOrthProj y).fderiv
/-- `sphereOrthProj` is infinitely smooth on `E`. -/
theorem contDiff_sphereOrthProj {n : WithTop ℕ∞} : ContDiff ℝ n (sphereOrthProj (E := E)) := by
  let S : E →L[ℝ] E →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ E E).comp (innerSL ℝ : E →L[ℝ] StrongDual ℝ E)
  exact contDiff_const.sub (S.contDiff.clm_apply contDiff_id)
/-- Pointwise normalization retraction `R_y(v) = ‖y + v‖⁻¹ • (y + v)` on the unit sphere. -/
noncomputable def sphereNormRetraction (y v : E) : E := ‖y + v‖⁻¹ • (y + v)
/-- Definitional formula for `sphereNormRetraction`. -/
theorem sphereNormRetraction_def (y v : E) :
    sphereNormRetraction y v = ‖y + v‖⁻¹ • (y + v) := by rfl
@[simp, grind =] theorem sphereNormRetraction_apply (y v : E) :
    sphereNormRetraction y v = ‖y + v‖⁻¹ • (y + v) := by rfl
/-- Pythagorean identity `‖y + v‖ ^ 2 = 1 + ‖v‖ ^ 2` for unit `y` and orthogonal `v`. -/
theorem norm_add_sq_eq_one_add_norm_sq {y v : E} (hy : ‖y‖ = 1) (hv : ⟪y, v⟫_ℝ = 0) :
    ‖y + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by simp [norm_add_sq_real, hy, hv]
/-- For unit `y` and `⟪y, v⟫ = 0`, `sphereNormRetraction y v` lies on the unit sphere. -/
theorem sphereNormRetraction_mem_sphere {y v : E} (hy : ‖y‖ = 1) (hv : ⟪y, v⟫_ℝ = 0) :
    sphereNormRetraction y v ∈ Metric.sphere (0 : E) 1 := by
  have hsq : ‖y + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := norm_add_sq_eq_one_add_norm_sq hy hv
  have hpos : 0 < ‖y + v‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
    have : (1 : ℝ) + ‖v‖ ^ 2 = 0 := by simpa [← h] using hsq.symm
    linarith [sq_nonneg ‖v‖]
  rw [mem_sphere_zero_iff_norm, sphereNormRetraction_apply, norm_smul, norm_inv,
    Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ hpos.ne']
/-- Zero-step retraction identity: `sphereNormRetraction y 0 = y` for unit `y`. -/
theorem sphereNormRetraction_zero {y : E} (hy : ‖y‖ = 1) : sphereNormRetraction y 0 = y := by
  simp [hy]
/-- For unit `y`, `sphereNormRetraction y` has Fréchet derivative `sphereOrthProj y` at `0`. -/
theorem hasFDerivAt_sphereNormRetraction_zero {y : E} (hy : ‖y‖ = 1) :
    HasFDerivAt (sphereNormRetraction y) (sphereOrthProj y) 0 := by
  have hAdd : HasFDerivAt (fun v : E ↦ y + v) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0 : E)).const_add y
  have hNormSq : HasFDerivAt (fun v : E ↦ ‖y + v‖ ^ 2) ((2 : ℝ) • innerSL ℝ y) 0 :=
    hAdd.norm_sq.congr_fderiv (by ext v; simp)
  have hSqrt : HasFDerivAt (fun v : E ↦ ‖y + v‖) (innerSL ℝ y) 0 :=
    (((Real.hasDerivAt_sqrt (by simp [hy])).comp_hasFDerivAt 0 hNormSq).congr_fderiv
      (by ext v; simp [hy])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v ↦ (Real.sqrt_sq (norm_nonneg (y + v))).symm)
  have hInv : HasFDerivAt (fun v : E ↦ ‖y + v‖⁻¹) (-innerSL ℝ y) 0 := by
    refine ((hasFDerivAt_inv (by simp [hy])).comp 0 hSqrt).congr_fderiv ?_; ext v; simp [hy]
  exact ((hInv.smul hAdd).congr_fderiv (by ext v; simp [hy]; abel)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
/-- First-order consistency of `sphereNormRetraction` on the tangent space: for unit `y` and `v`
orthogonal to `y`, the directional derivative of `sphereNormRetraction y` at `0` along `v` is
`v`. -/
theorem fderiv_sphereNormRetraction_zero_of_inner_eq_zero {y v : E}
    (hy : ‖y‖ = 1) (hv : ⟪y, v⟫_ℝ = 0) : fderiv ℝ (sphereNormRetraction y) 0 v = v := by
  rw [(hasFDerivAt_sphereNormRetraction_zero hy).fderiv]
  exact sphereOrthProj_eq_self_of_inner_eq_zero hv
/-- Scaled non-conservative winding force field on `ℝ³`:
`ω(y) = (3 y₂ / (y₀² + y₁²)) ⟪(-y₁, y₀, 0), ·⟫`. -/
noncomputable def windingForce (y : EuclideanSpace ℝ (Fin 3)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (3 * y 2 / (y 0 ^ 2 + y 1 ^ 2)) •
    innerSL ℝ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-y 1, y 0, 0])
/-- Definitional formula for `windingForce`. -/
theorem windingForce_def (y : EuclideanSpace ℝ (Fin 3)) :
    windingForce y = (3 * y 2 / (y 0 ^ 2 + y 1 ^ 2)) •
      innerSL ℝ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-y 1, y 0, 0]) := by rfl
@[simp, grind =] theorem windingForce_apply (y v : EuclideanSpace ℝ (Fin 3)) :
    windingForce y v = (3 * y 2 / (y 0 ^ 2 + y 1 ^ 2)) * (-y 1 * v 0 + y 0 * v 1) := by
  rw [windingForce_def, smul_apply, smul_eq_mul, innerSL_apply_apply, PiLp.inner_apply,
    Fin.sum_univ_three]
  simp only [Fin.isValue, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]; ring

/-- Fréchet derivative of `windingForce` at the equatorial base point `(1, 0, 0)`. -/
theorem hasFDerivAt_windingForce_base :
    let y₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
    HasFDerivAt windingForce
      (((3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).smulRight (innerSL ℝ e₁))
      y₀ := by
  intro y₀ e₁
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1
  let p2 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  let num : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 3 * y 2
  let den : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ y 0 ^ 2 + y 1 ^ 2
  let vec : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y ↦ (-y 1) • y₀ + y 0 • e₁
  have hNum : HasFDerivAt num ((3 : ℝ) • p2) y₀ := p2.hasFDerivAt.const_mul 3
  have hDen : HasFDerivAt den ((2 : ℝ) • p0) y₀ :=
    ((p0.hasFDerivAt.pow 2).fun_add (p1.hasFDerivAt.pow 2)).congr_fderiv
      (by ext u; simp [p0, p1, y₀])
  have hScal : HasFDerivAt (fun y ↦ num y / den y) ((3 : ℝ) • p2) y₀ := by
    have hInv : HasFDerivAt (fun y ↦ (den y)⁻¹) ((-(2 : ℝ)) • p0) y₀ :=
      ((hasFDerivAt_inv (by simp [den, y₀])).comp y₀ hDen).congr_fderiv
        (by ext u; simp [den, y₀, p0])
    refine ((hNum.fun_mul hInv).congr_fderiv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv (num y) (den y)).symm)
    ext u; simp [num, den, y₀, p2]
  have hVec : HasFDerivAt (fun y ↦ innerSL ℝ (vec y))
      ((innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).comp (((-p1).smulRight y₀) + p0.smulRight e₁))
      y₀ :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      StrongDual ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp y₀
      ((p1.hasFDerivAt.fun_neg.smul_const y₀).fun_add (p0.hasFDerivAt.smul_const e₁))
  have hVecY0 : vec y₀ = e₁ := by ext i; fin_cases i <;> simp [vec, y₀, e₁]
  have hScalY0 : num y₀ / den y₀ = 0 := by simp [num, den, y₀]
  refine ((hScal.smul hVec).congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ ?_)
  · ext u v; simp [hScalY0, hVecY0, p2]
  · have hVecEq : vec u = (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-u 1, u 0, 0] := by
      ext i; fin_cases i <;> simp [vec, y₀, e₁]
    change windingForce u = (num u / den u) • innerSL ℝ (vec u); rw [windingForce_def, hVecEq]

/-- Non-conservativity of `windingForce`: at `y₀ = (1, 0, 0) ∈ S²` with tangent vectors
`e₁ = (0, 1, 0)` and `e₂ = (0, 0, 1)`, `fderiv ℝ windingForce y₀` is asymmetric (`3 ≠ 0`). -/
theorem windingForce_not_symmetric_fderiv :
    let y₀ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 1]
    y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      ⟪y₀, e₁⟫_ℝ = 0 ∧ ⟪y₀, e₂⟫_ℝ = 0 ∧
      fderiv ℝ windingForce y₀ e₂ e₁ = 3 ∧ fderiv ℝ windingForce y₀ e₁ e₂ = 0 ∧
      fderiv ℝ windingForce y₀ e₂ e₁ ≠ fderiv ℝ windingForce y₀ e₁ e₂ := by
  intro y₀ e₁ e₂
  have hy₀ : y₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, y₀]
  have he₁ : ⟪y₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, y₀, e₁]
  have he₂ : ⟪y₀, e₂⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, y₀, e₂]
  have hfderiv : fderiv ℝ windingForce y₀ =
      ((3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)).smulRight (innerSL ℝ e₁) :=
    hasFDerivAt_windingForce_base.fderiv
  have he11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, e₁]
  have he12 : ⟪e₁, e₂⟫_ℝ = 0 := by rw [PiLp.inner_apply]; simp [Fin.sum_univ_three, e₁, e₂]
  have h21 : fderiv ℝ windingForce y₀ e₂ e₁ = 3 := by
    rw [hfderiv, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, he11]
    simp [e₂]
  have h12 : fderiv ℝ windingForce y₀ e₁ e₂ = 0 := by
    rw [hfderiv, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, he12]; simp
  exact ⟨hy₀, he₁, he₂, h21, h12, by rw [h21, h12]; norm_num⟩

end SphereGeometry

/-! ### Dirichlet energy, admissible curves, and continuous elastic geodesic Newton derivative -/
section ElasticGeodesics
open Filter MeasureTheory Set

private lemma ae_uIoc_of_ae_Ioo {T : ℝ} (hT : 0 < T) {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), P t) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T → P t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h,
    compl_mem_ae_iff.mpr (measure_singleton T)] with t ht hne hmem
  rw [Set.uIoc_of_le hT.le] at hmem; exact ht ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩

/-- Admissibility of an `H¹` curve `γ : H1Curve T d` on `[0, T]` taking values in `M` and
connecting boundary points `γ 0 = γ₀` and `γ T = γT`. -/
def IsAdmissibleCurve {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) {T : ℝ} (hT : 0 < T)
    (γ₀ γT : EuclideanSpace ℝ (Fin d)) (γ : H1Curve T d) : Prop :=
  h1CurveExtVal hT γ 0 = γ₀ ∧ h1CurveExtVal hT γ T = γT ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T, h1CurveExtVal hT γ t ∈ M
theorem isAdmissibleCurve_def {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) {T : ℝ} (hT : 0 < T)
    (γ₀ γT : EuclideanSpace ℝ (Fin d)) (γ : H1Curve T d) :
    IsAdmissibleCurve M hT γ₀ γT γ =
      (h1CurveExtVal hT γ 0 = γ₀ ∧ h1CurveExtVal hT γ T = γT ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, h1CurveExtVal hT γ t ∈ M) := by rfl
theorem isAdmissibleCurve_iff {d : ℕ} (M : Set (EuclideanSpace ℝ (Fin d))) {T : ℝ} (hT : 0 < T)
    (γ₀ γT : EuclideanSpace ℝ (Fin d)) (γ : H1Curve T d) :
    IsAdmissibleCurve M hT γ₀ γT γ ↔
      h1CurveExtVal hT γ 0 = γ₀ ∧ h1CurveExtVal hT γ T = γT ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T, h1CurveExtVal hT γ t ∈ M := by exact Iff.rfl

/-- Pointwise sphere normalization retraction maps any `H¹` sphere curve `γ` and `H¹` tangent
perturbation `δγ` vanishing at `{0, T}` to an admissible `H¹` sphere curve. -/
theorem isAdmissibleCurve_sphereNormRetraction {T : ℝ} (hT : 0 < T) {d : ℕ}
    {γ₀ γT : EuclideanSpace ℝ (Fin d)} {γ δγ : H1Curve T d}
    (hγ : IsAdmissibleCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hT γ₀ γT γ)
    (hδ0 : h1CurveExtVal hT δγ 0 = 0) (hδT : h1CurveExtVal hT δγ T = 0)
    (htan : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ⟪h1CurveExtVal hT γ t, h1CurveExtVal hT δγ t⟫_ℝ = 0) :
    ∃ u : H1Curve T d,
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        h1CurveExtVal hT u t =
          sphereNormRetraction (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t)) ∧
      IsAdmissibleCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) hT γ₀ γT u := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : E × E → E := fun p ↦ sphereNormRetraction p.1 p.2
  let U : Set (E × E) := {p | p.1 + p.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage (continuous_fst.add continuous_snd)
  have hF_on : ContDiffOn ℝ 1 F U := fun p hp ↦ by
    have hp' : p.1 + p.2 ≠ 0 := hp
    have hNormInv : ContDiffAt ℝ 1 (fun z : E ↦ ‖z‖⁻¹ • z) (p.1 + p.2) :=
      ((contDiffAt_norm ℝ hp').inv (norm_ne_zero_iff.mpr hp')).smul contDiffAt_id
    exact (hNormInv.comp p (contDiffAt_fst.add contDiffAt_snd)).contDiffWithinAt
  have hγmem := hγ.2.2
  have hpair_mem : ∀ t ∈ Set.Icc (0 : ℝ) T,
      (h1CurveExtVal hT γ t, h1CurveExtVal hT δγ t) ∈ U := fun t ht h0 ↦ by
    have hnorm : ‖h1CurveExtVal hT γ t‖ = 1 := mem_sphere_zero_iff_norm.mp (hγmem t ht)
    have hsq := norm_add_sq_eq_one_add_norm_sq hnorm (htan t ht)
    have hzero : (1 : ℝ) + ‖h1CurveExtVal hT δγ t‖ ^ 2 = 0 := by simpa [h0] using hsq.symm
    linarith [sq_nonneg ‖h1CurveExtVal hT δγ t‖]
  let pair : ℝ → E × E := fun t ↦ (h1CurveExtVal hT γ t, h1CurveExtVal hT δγ t)
  have hpair_ac : AbsolutelyContinuousOnInterval pair 0 T := by
    have hγi := intervalIntegrable_h1CurveVel hT.le γ
    have hδi := intervalIntegrable_h1CurveVel hT.le δγ
    let p1 : E →L[ℝ] E × E := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)
    let p2 : E →L[ℝ] E × E := (0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)
    have h1i : IntervalIntegrable (fun r ↦ p1 (h1CurveVel γ r)) volume 0 T :=
      ⟨p1.integrable_comp hγi.1, p1.integrable_comp hγi.2⟩
    have h2i : IntervalIntegrable (fun r ↦ p2 (h1CurveVel δγ r)) volume 0 T :=
      ⟨p2.integrable_comp hδi.1, p2.integrable_comp hδi.2⟩
    have hpi : IntervalIntegrable (fun r ↦ (h1CurveVel γ r, h1CurveVel δγ r)) volume 0 T :=
      (h1i.add h2i).congr fun _ _ ↦ by simp [p1, p2]
    refine (((LipschitzWith.const (pair 0)).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hpi.absolutelyContinuousOnInterval_intervalIntegral'
        (Set.left_mem_uIcc (a := (0 : ℝ)) (b := T)))).congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hpi_t : IntervalIntegrable (fun r ↦ (h1CurveVel γ r, h1CurveVel δγ r)) volume 0 t :=
      hpi.mono_set (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc_right ht.2)
    have h1 := ((ContinuousLinearMap.fst ℝ E E).intervalIntegral_comp_comm hpi_t).symm
    have h2 := ((ContinuousLinearMap.snd ℝ E E).intervalIntegral_comp_comm hpi_t).symm
    apply Prod.ext
    · change (pair 0).1 + (ContinuousLinearMap.fst ℝ E E)
        (∫ r in (0 : ℝ)..t, (h1CurveVel γ r, h1CurveVel δγ r)) = (pair t).1
      rw [h1]; exact (eq_add_of_sub_eq' (h1CurveExtVal_sub_eq_integral hT γ
        (left_mem_Icc.mpr hT.le) ht)).symm
    · change (pair 0).2 + (ContinuousLinearMap.snd ℝ E E)
        (∫ r in (0 : ℝ)..t, (h1CurveVel γ r, h1CurveVel δγ r)) = (pair t).2
      rw [h2]; exact (eq_add_of_sub_eq' (h1CurveExtVal_sub_eq_integral hT δγ
        (left_mem_Icc.mpr hT.le) ht)).symm
  have hac : AbsolutelyContinuousOnInterval (F ∘ pair) 0 T :=
    hpair_ac.comp_of_contDiffAt fun q ⟨t, ht, hqt⟩ ↦ by
      rw [Set.uIcc_of_le hT.le] at ht
      exact hqt ▸ (hF_on _ (hpair_mem t ht)).contDiffAt (hU.mem_nhds (hpair_mem t ht))
  have hDF_on : ContinuousOn (fderiv ℝ F) U :=
    (hF_on.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun p hp ↦
      (fderivWithin_of_isOpen hU hp).symm
  have hDF_cont : ContinuousOn (fun t ↦ fderiv ℝ F (pair t)) (Set.Icc 0 T) :=
    hDF_on.comp ((continuous_h1CurveExtVal hT γ).prodMk
      (continuous_h1CurveExtVal hT δγ)).continuousOn fun t ht ↦ hpair_mem t ht
  obtain ⟨MDF, hMDF⟩ := isCompact_Icc.exists_bound_of_continuousOn hDF_cont
  have hMDF_nn : 0 ≤ MDF := (norm_nonneg _).trans (hMDF 0 (left_mem_Icc.mpr hT.le))
  let g : ℝ → E := fun t ↦ fderiv ℝ F (pair t) (h1CurveVel γ t, h1CurveVel δγ t)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) T)) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hDF_cont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioo
        Ioo_subset_Icc_self).prodMk ((memLp_h1CurveVel γ).aestronglyMeasurable.prodMk
          (memLp_h1CurveVel δγ).aestronglyMeasurable))
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine memLp_Ioo_of_norm_le_sum 0 MDF MDF hg_meas (memLp_h1CurveVel γ)
      (memLp_h1CurveVel δγ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMDF t (Ioo_subset_Icc_self ht))
      (max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
      (norm_nonneg _) hMDF_nn)).trans_eq (by ring)
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt (F ∘ pair) (g t) t := by
    filter_upwards [ae_hasDerivAt_h1CurveExtVal hT γ, ae_hasDerivAt_h1CurveExtVal hT δγ,
      ae_restrict_mem measurableSet_Ioo] with t hγd hδd ht
    exact (((hF_on _ (hpair_mem t (Ioo_subset_Icc_self ht))).contDiffAt
      (hU.mem_nhds (hpair_mem t (Ioo_subset_Icc_self ht)))).differentiableAt one_ne_zero
      |>.hasFDerivAt).comp_hasDerivAt t (hγd.prodMk hδd)
  obtain ⟨u, hu_val, _⟩ := exists_h1Curve_of_ac_ae_hasDerivAt hT hac hg_mem hderiv
  refine ⟨u, hu_val, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [hu_val 0 (left_mem_Icc.mpr hT.le)]
    have hnorm0 : ‖h1CurveExtVal hT γ 0‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hγmem 0 (left_mem_Icc.mpr hT.le))
    dsimp only [Function.comp_apply, pair, F]; rw [hδ0, sphereNormRetraction_zero hnorm0, hγ.1]
  · rw [hu_val T (right_mem_Icc.mpr hT.le)]
    have hnormT : ‖h1CurveExtVal hT γ T‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hγmem T (right_mem_Icc.mpr hT.le))
    dsimp only [Function.comp_apply, pair, F]; rw [hδT, sphereNormRetraction_zero hnormT, hγ.2.1]
  · rw [hu_val t ht]
    exact sphereNormRetraction_mem_sphere (mem_sphere_zero_iff_norm.mp (hγmem t ht)) (htan t ht)

/-- Dirichlet energy `(1 / 2) * ∫₀ᵀ ‖γ'(t)‖² dt` of an `H¹` curve `γ : H1Curve T d` on `[0, T]`. -/
noncomputable def geodesicDirichletEnergy {T : ℝ} (_hT : 0 < T) {d : ℕ} (γ : H1Curve T d) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖h1CurveVel γ t‖ ^ 2
theorem geodesicDirichletEnergy_def {T : ℝ} (hT : 0 < T) {d : ℕ} (γ : H1Curve T d) :
    geodesicDirichletEnergy hT γ = (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖h1CurveVel γ t‖ ^ 2 := by rfl

/-- Weak variational residual `F(γ)φ = ∫₀ᵀ (⟪γ'(t), φ'(t)⟫ + ω(γ(t))(φ(t))) dt` for an elastic
geodesic in a force field `ω` on `H1Curve T d`. -/
noncomputable def elasticGeodesicResidual {T : ℝ} (hT : 0 < T) {d : ℕ}
    (ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (γ φ : H1Curve T d) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ + ω (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t))
theorem elasticGeodesicResidual_def {T : ℝ} (hT : 0 < T) {d : ℕ}
    (ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (γ φ : H1Curve T d) :
    elasticGeodesicResidual hT ω γ φ =
      ∫ t in (0 : ℝ)..T,
        (⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ + ω (h1CurveExtVal hT γ t) (h1CurveExtVal hT φ t)) := by
  rfl

/-- For zero external force `ω = 0`, `elasticGeodesicResidual` reduces to the classical
variational geodesic pairing `∫₀ᵀ ⟪γ'(t), φ'(t)⟫ dt`. -/
@[simp] theorem elasticGeodesicResidual_zero_force {T : ℝ} (hT : 0 < T) {d : ℕ}
    (γ φ : H1Curve T d) :
    elasticGeodesicResidual hT 0 γ φ = ∫ t in (0 : ℝ)..T, ⟪h1CurveVel γ t, h1CurveVel φ t⟫_ℝ := by
  simp [elasticGeodesicResidual_def]

/-- First variation of `geodesicDirichletEnergy`: differentiating `geodesicDirichletEnergy` along
`γ + ε • φ` at `ε = 0` yields `elasticGeodesicResidual hT 0 γ φ` for all `γ φ : H1Curve T d`. -/
theorem hasDerivAt_geodesicDirichletEnergy {T : ℝ} (hT : 0 < T) {d : ℕ} (γ φ : H1Curve T d) :
    HasDerivAt (fun ε ↦ geodesicDirichletEnergy hT (γ + ε • φ))
      (elasticGeodesicResidual hT 0 γ φ) (0 : ℝ) := by
  let G : ℝ → ℝ → ℝ := fun ε t ↦ (1 / 2 : ℝ) * ‖h1CurveVel γ t + ε • h1CurveVel φ t‖ ^ 2
  let G' : ℝ → ℝ → ℝ := fun ε t ↦ ⟪h1CurveVel γ t + ε • h1CurveVel φ t, h1CurveVel φ t⟫_ℝ
  let B : ℝ → ℝ := fun t ↦ (‖h1CurveVel γ t‖ + ‖h1CurveVel φ t‖) * ‖h1CurveVel φ t‖
  have hγ_m := (memLp_h1CurveVel γ).aestronglyMeasurable
  have hφ_m := (memLp_h1CurveVel φ).aestronglyMeasurable
  have hGm : ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      AEStronglyMeasurable (G ε) (volume.restrict (Set.uIoc 0 T)) := fun ε _ ↦ by
    rw [Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (((hγ_m.add (hφ_m.const_smul ε)).norm.pow 2).const_mul (1 / 2 : ℝ))
  have hGi : IntervalIntegrable (G 0) volume 0 T := by
    simpa [G] using (intervalIntegrable_norm_h1CurveVel_sq hT.le γ).const_mul (1 / 2 : ℝ)
  have hG'm : AEStronglyMeasurable (G' 0) (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    simpa [G'] using hγ_m.inner (𝕜 := ℝ) hφ_m
  have hBi : IntervalIntegrable B volume 0 T := by
    have h1 : IntervalIntegrable (fun t ↦ ‖h1CurveVel γ t‖ * ‖h1CurveVel φ t‖) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact IntegrableOn.congr_set_ae
        ((memLp_h1CurveVel γ).norm.integrable_mul (memLp_h1CurveVel φ).norm) Ioo_ae_eq_Ioc.symm
    exact (h1.add (intervalIntegrable_norm_h1CurveVel_sq hT.le φ)).congr
      fun t _ ↦ by dsimp only [B]; ring
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖G' ε t‖ ≤ B t :=
    Eventually.of_forall fun t _ ε hε ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε; rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hsm : ‖ε • h1CurveVel φ t‖ ≤ ‖h1CurveVel φ t‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) hε.le
      exact (norm_add_le _ _).trans (add_le_add le_rfl hsm)
  have hderiv : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T →
      ∀ ε ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun x ↦ G x t) (G' ε t) ε :=
    Eventually.of_forall fun t _ ε _ ↦ by
      convert ((hasDerivAt_const_add_smul (h1CurveVel γ t) (h1CurveVel φ t) ε).norm_sq).const_mul
        (1 / 2 : ℝ) using 1; ring
  have hIntDeriv := hasDerivAt_intervalIntegral_of_dominated_ae hGm hGi hG'm hbound hBi hderiv
  have hFunEq : (fun ε ↦ geodesicDirichletEnergy hT (γ + ε • φ)) =
      fun ε ↦ ∫ t in (0 : ℝ)..T, G ε t := by
    ext ε; rw [geodesicDirichletEnergy_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hvel := (h1CurveVel_add γ (ε • φ)).trans (EventuallyEq.rfl.add (h1CurveVel_smul ε φ))
    filter_upwards [ae_uIoc_of_ae_Ioo hT hvel] with t ht htmem
    have hteq := ht htmem; simp only [Pi.add_apply] at hteq; dsimp only [G]; rw [hteq]
  rw [hFunEq]; simpa [G', elasticGeodesicResidual_zero_force] using hIntDeriv

/-- Projected representation of `elasticGeodesicResidual`: for any `φ : TangentH1Curve T d hT P γ`,
replacing `φ` by `transportedH1Curve hT P hP γ φ.1` leaves `elasticGeodesicResidual` unchanged. -/
theorem elasticGeodesicResidual_eq_projected {T : ℝ} (hT : 0 < T) {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hP : ContDiff ℝ 1 P) (γ : H1Curve T d) (φ : TangentH1Curve T d hT P γ) :
    elasticGeodesicResidual hT ω γ φ.1 =
      elasticGeodesicResidual hT ω γ (transportedH1Curve hT P hP γ φ.1) := by
  obtain ⟨hTanVal, hTanVel⟩ := tangentH1Curve_deriv_ae_eq hT P hP γ φ
  have hVelAE := ae_uIoc_of_ae_Ioo hT
    ((h1CurveVel_transportedH1Curve hT P hP γ φ.1).trans hTanVel)
  rw [elasticGeodesicResidual_def, elasticGeodesicResidual_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hVelAE] with t ht htmem
  have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
    rw [Set.uIoc_of_le hT.le] at htmem; exact Set.Ioc_subset_Icc_self htmem
  rw [ht htmem, h1CurveExtVal_transportedH1Curve hT P hP γ φ.1 htIcc, hTanVal t htIcc]

/-- Ambient Euclidean derivative `F'_{\mathbb{R}^d}(γ)δγ φ = ∫₀ᵀ (⟪δγ'(t), φ'(t)⟫ +
ω'(γ(t))δγ(t)φ(t)) dt` of the elastic geodesic residual on `H1Curve T d`. -/
noncomputable def elasticGeodesicEuclideanDeriv {T : ℝ} (hT : 0 < T) {d : ℕ}
    (ω' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (γ δγ φ : H1Curve T d) : ℝ :=
  ∫ t in (0 : ℝ)..T,
    (⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ +
      ω' (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t))

/-- Definitional formula for `elasticGeodesicEuclideanDeriv`. -/
theorem elasticGeodesicEuclideanDeriv_def {T : ℝ} (hT : 0 < T) {d : ℕ}
    (ω' : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (γ δγ φ : H1Curve T d) :
    elasticGeodesicEuclideanDeriv hT ω' γ δγ φ =
      ∫ t in (0 : ℝ)..T,
        (⟪h1CurveVel δγ t, h1CurveVel φ t⟫_ℝ +
          ω' (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) := by rfl

private noncomputable def egC {T : ℝ} (hT : 0 < T) {d : ℕ} (γ δγ : H1Curve T d) (ε t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  h1CurveExtVal hT γ t + ε • h1CurveExtVal hT δγ t

private noncomputable def egV {T : ℝ} {d : ℕ} (γ δγ : H1Curve T d) (ε t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  h1CurveVel γ t + ε • h1CurveVel δγ t

private noncomputable def egK {T : ℝ} {d : ℕ} (γ : H1Curve T d) : ℝ :=
  TauCeti.sobolevIntervalConst T * ‖γ‖

private noncomputable def egS {T : ℝ} {d : ℕ} (γ δγ φ : H1Curve T d) (t : ℝ) : ℝ :=
  ‖h1CurveVel γ t‖ + ‖h1CurveVel δγ t‖ + ‖h1CurveVel φ t‖ + 1

private noncomputable def egG {T : ℝ} (hT : 0 < T) {d : ℕ}
    (ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γ δγ φ : H1Curve T d) (ε t : ℝ) : ℝ :=
  ⟪egV γ δγ ε t,
    fderiv ℝ P (egC hT γ δγ ε t) (egV γ δγ ε t) (h1CurveExtVal hT φ t) +
      P (egC hT γ δγ ε t) (h1CurveVel φ t)⟫_ℝ +
    ω (egC hT γ δγ ε t) (P (egC hT γ δγ ε t) (h1CurveExtVal hT φ t))

private noncomputable def egG' {T : ℝ} (hT : 0 < T) {d : ℕ}
    (ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d)))
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γ δγ φ : H1Curve T d) (ε t : ℝ) : ℝ :=
  ⟪h1CurveVel δγ t,
    fderiv ℝ P (egC hT γ δγ ε t) (egV γ δγ ε t) (h1CurveExtVal hT φ t) +
      P (egC hT γ δγ ε t) (h1CurveVel φ t)⟫_ℝ +
    ⟪egV γ δγ ε t,
      fderiv ℝ (fderiv ℝ P) (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t) (egV γ δγ ε t)
          (h1CurveExtVal hT φ t) +
        fderiv ℝ P (egC hT γ δγ ε t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t) +
        fderiv ℝ P (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t)⟫_ℝ +
    (ω (egC hT γ δγ ε t)
        (fderiv ℝ P (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) +
      fderiv ℝ ω (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t)
        (P (egC hT γ δγ ε t) (h1CurveExtVal hT φ t)))

private theorem egAesmCLM {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {μ : Measure ℝ}
    {f : ℝ → A →L[ℝ] B} {u : ℝ → A}
    (hf : AEStronglyMeasurable f μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t ↦ f t (u t)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hf.prodMk hu)

private theorem egG_aesm {T : ℝ} (hT : 0 < T) {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hω : ContDiff ℝ 1 ω) (hP : ContDiff ℝ 2 P) (γ δγ φ : H1Curve T d) (ε : ℝ) :
    AEStronglyMeasurable (egG hT ω P γ δγ φ ε) (volume.restrict (Ioo (0 : ℝ) T)) := by
  let E := EuclideanSpace ℝ (Fin d); let μ0 := volume.restrict (Ioo (0 : ℝ) T)
  have hc : Continuous (egC hT γ δγ ε) := (continuous_h1CurveExtVal hT γ).add
    ((continuous_const (y := ε)).smul (continuous_h1CurveExtVal hT δγ))
  have hP_c : Continuous (fun t ↦ P (egC hT γ δγ ε t)) := hP.continuous.comp hc
  have hDPφ_c : Continuous (fun t ↦
      (fderiv ℝ P (egC hT γ δγ ε t)).flip (h1CurveExtVal hT φ t)) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp
      ((hP.continuous_fderiv (by simp)).comp hc)).clm_apply (continuous_h1CurveExtVal hT φ)
  have hωP_c : Continuous (fun t ↦
      ω (egC hT γ δγ ε t) (P (egC hT γ δγ ε t) (h1CurveExtVal hT φ t))) :=
    (hω.continuous.comp hc).clm_apply (hP_c.clm_apply (continuous_h1CurveExtVal hT φ))
  have hvε := (memLp_h1CurveVel γ).aestronglyMeasurable.add
    ((memLp_h1CurveVel δγ).aestronglyMeasurable.const_smul ε)
  have hInn : AEStronglyMeasurable (fun t ↦ ⟪egV γ δγ ε t,
      fderiv ℝ P (egC hT γ δγ ε t) (egV γ δγ ε t) (h1CurveExtVal hT φ t) +
        P (egC hT γ δγ ε t) (h1CurveVel φ t)⟫_ℝ) μ0 :=
    (hvε.inner (𝕜 := ℝ)
      ((egAesmCLM (hDPφ_c.aestronglyMeasurable (μ := μ0)) hvε).add
        (egAesmCLM (hP_c.aestronglyMeasurable (μ := μ0))
          (memLp_h1CurveVel φ).aestronglyMeasurable))).congr
      (Eventually.of_forall fun t ↦ by
        simp only [egV, Pi.add_apply, Pi.smul_apply, ContinuousLinearMap.flip_apply])
  exact hInn.add (hωP_c.aestronglyMeasurable (μ := μ0))

private theorem egG'_aesm_zero {T : ℝ} (hT : 0 < T) {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hω : ContDiff ℝ 1 ω) (hP : ContDiff ℝ 2 P) (γ δγ φ : H1Curve T d) :
    AEStronglyMeasurable (egG' hT ω P γ δγ φ 0) (volume.restrict (Set.uIoc 0 T)) := by
  rw [Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  let E := EuclideanSpace ℝ (Fin d); let μ0 := volume.restrict (Ioo (0 : ℝ) T)
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hc0 : Continuous (egC hT γ δγ 0) := (continuous_h1CurveExtVal hT γ).add
    ((continuous_const (y := (0 : ℝ))).smul (continuous_h1CurveExtVal hT δγ))
  have hδ0 := continuous_h1CurveExtVal hT δγ; have hφ0 := continuous_h1CurveExtVal hT φ
  have hP_c : Continuous (fun t ↦ P (egC hT γ δγ 0 t)) := hP.continuous.comp hc0
  have hDP_c : Continuous (fun t ↦ fderiv ℝ P (egC hT γ δγ 0 t)) :=
    (hP.continuous_fderiv (by simp)).comp hc0
  have hDPφ_c : Continuous (fun t ↦
      (fderiv ℝ P (egC hT γ δγ 0 t)).flip (h1CurveExtVal hT φ t)) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp hDP_c).clm_apply hφ0
  have hD2Pδφ_c : Continuous (fun t ↦
      (fderiv ℝ (fderiv ℝ P) (egC hT γ δγ 0 t) (h1CurveExtVal hT δγ t)).flip
        (h1CurveExtVal hT φ t)) :=
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp
      (((hDP.continuous_fderiv one_ne_zero).comp hc0).clm_apply hδ0)).clm_apply hφ0
  have hDPδ_c : Continuous (fun t ↦ fderiv ℝ P (egC hT γ δγ 0 t) (h1CurveExtVal hT δγ t)) :=
    hDP_c.clm_apply hδ0
  have hC3_c : Continuous (fun t ↦
      ω (egC hT γ δγ 0 t)
          (fderiv ℝ P (egC hT γ δγ 0 t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) +
        fderiv ℝ ω (egC hT γ δγ 0 t) (h1CurveExtVal hT δγ t)
          (P (egC hT γ δγ 0 t) (h1CurveExtVal hT φ t))) :=
    ((hω.continuous.comp hc0).clm_apply (hDPδ_c.clm_apply hφ0)).add
      ((((hω.continuous_fderiv one_ne_zero).comp hc0).clm_apply hδ0).clm_apply
        (hP_c.clm_apply hφ0))
  have hγ_m := (memLp_h1CurveVel γ).aestronglyMeasurable
  have hδ_m := (memLp_h1CurveVel δγ).aestronglyMeasurable
  have hφ_m := (memLp_h1CurveVel φ).aestronglyMeasurable
  have hT1 : AEStronglyMeasurable (fun t ↦ ⟪h1CurveVel δγ t,
      fderiv ℝ P (egC hT γ δγ 0 t) (egV γ δγ 0 t) (h1CurveExtVal hT φ t) +
        P (egC hT γ δγ 0 t) (h1CurveVel φ t)⟫_ℝ) μ0 :=
    (hδ_m.inner (𝕜 := ℝ) ((egAesmCLM (hDPφ_c.aestronglyMeasurable (μ := μ0)) hγ_m).add
      (egAesmCLM (hP_c.aestronglyMeasurable (μ := μ0)) hφ_m))).congr
      (Eventually.of_forall fun _ ↦ by simp [egV])
  have hT2 : AEStronglyMeasurable (fun t ↦ ⟪egV γ δγ 0 t,
      fderiv ℝ (fderiv ℝ P) (egC hT γ δγ 0 t) (h1CurveExtVal hT δγ t) (egV γ δγ 0 t)
          (h1CurveExtVal hT φ t) +
        fderiv ℝ P (egC hT γ δγ 0 t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t) +
        fderiv ℝ P (egC hT γ δγ 0 t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t)⟫_ℝ) μ0 :=
    (hγ_m.inner (𝕜 := ℝ) (((egAesmCLM (hD2Pδφ_c.aestronglyMeasurable (μ := μ0)) hγ_m).add
      (egAesmCLM (hDPφ_c.aestronglyMeasurable (μ := μ0)) hδ_m)).add
      (egAesmCLM (hDPδ_c.aestronglyMeasurable (μ := μ0)) hφ_m))).congr
      (Eventually.of_forall fun _ ↦ by simp [egV])
  exact ((hT1.add hT2).add (hC3_c.aestronglyMeasurable (μ := μ0)))

private theorem egG'_term2_le {T : ℝ} (hT : 0 < T) {d : ℕ}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (γ δγ φ : H1Curve T d) {MDP MD2P ε t : ℝ} (hMDP_nn : 0 ≤ MDP) (hMD2P_nn : 0 ≤ MD2P)
    (hDPb : ‖fderiv ℝ P (egC hT γ δγ ε t)‖ ≤ MDP)
    (hD2Pb : ‖fderiv ℝ (fderiv ℝ P) (egC hT γ δγ ε t)‖ ≤ MD2P)
    (hv_bd : ‖egV γ δγ ε t‖ ≤ egS γ δγ φ t) :
    |⟪egV γ δγ ε t,
        fderiv ℝ (fderiv ℝ P) (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t) (egV γ δγ ε t)
            (h1CurveExtVal hT φ t) +
          fderiv ℝ P (egC hT γ δγ ε t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t) +
          fderiv ℝ P (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t)⟫_ℝ| ≤
      (MD2P * egK δγ * egK φ + MDP * egK φ + MDP * egK δγ) * egS γ δγ φ t ^ 2 := by
  have hCS := TauCeti.sobolevIntervalConst_nonneg T
  have hδ0 : ‖h1CurveExtVal hT δγ t‖ ≤ egK δγ := norm_h1CurveExtVal_le hT δγ t
  have hφ0 : ‖h1CurveExtVal hT φ t‖ ≤ egK φ := norm_h1CurveExtVal_le hT φ t
  have hδ_bd : ‖h1CurveVel δγ t‖ ≤ egS γ δγ φ t := by
    dsimp only [egS]; linarith [norm_nonneg (h1CurveVel γ t), norm_nonneg (h1CurveVel φ t)]
  have hφ_bd : ‖h1CurveVel φ t‖ ≤ egS γ δγ φ t := by
    dsimp only [egS]; linarith [norm_nonneg (h1CurveVel γ t), norm_nonneg (h1CurveVel δγ t)]
  have h2a := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
    ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
      (mul_le_mul hD2Pb hδ0 (norm_nonneg _) hMD2P_nn) hv_bd (norm_nonneg _)
      (mul_nonneg hMD2P_nn (mul_nonneg hCS (norm_nonneg _)))))
    hφ0 (norm_nonneg _) (mul_nonneg (mul_nonneg hMD2P_nn (mul_nonneg hCS (norm_nonneg _)))
      ((norm_nonneg _).trans hv_bd)))
  have h2b := (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
    (mul_le_mul hDPb hδ_bd (norm_nonneg _) hMDP_nn) hφ0 (norm_nonneg _)
    (mul_nonneg hMDP_nn ((norm_nonneg _).trans hδ_bd)))
  have h2c := (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
    (mul_le_mul hDPb hδ0 (norm_nonneg _) hMDP_nn) hφ_bd (norm_nonneg _)
    (mul_nonneg hMDP_nn (mul_nonneg hCS (norm_nonneg _))))
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hv_bd ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h2a h2b)) h2c))
    (norm_nonneg _) ((norm_nonneg _).trans hv_bd)).trans_eq (by ring))

private theorem egG'_norm_le {T : ℝ} (hT : 0 < T) {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (γ δγ φ : H1Curve T d) {MP MDP MD2P Mω MDω : ℝ}
    (hMP_nn : 0 ≤ MP) (hMDP_nn : 0 ≤ MDP) (hMD2P_nn : 0 ≤ MD2P) (hMω_nn : 0 ≤ Mω)
    (hMDω_nn : 0 ≤ MDω)
    (hMP : ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T, ‖P (egC hT γ δγ q.1 q.2)‖ ≤ MP)
    (hMDP : ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T,
      ‖fderiv ℝ P (egC hT γ δγ q.1 q.2)‖ ≤ MDP)
    (hMD2P : ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T,
      ‖fderiv ℝ (fderiv ℝ P) (egC hT γ δγ q.1 q.2)‖ ≤ MD2P)
    (hMω : ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T, ‖ω (egC hT γ δγ q.1 q.2)‖ ≤ Mω)
    (hMDω : ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T,
      ‖fderiv ℝ ω (egC hT γ δγ q.1 q.2)‖ ≤ MDω)
    {t : ℝ} (ht : t ∈ Set.uIoc 0 T) {ε : ℝ} (hε : ε ∈ Metric.ball (0 : ℝ) 1) :
    ‖egG' hT ω P γ δγ φ ε t‖ ≤
      (MDP * egK φ + MP + (MD2P * egK δγ * egK φ + MDP * egK φ + MDP * egK δγ) +
        (Mω * MDP * egK δγ * egK φ + MDω * egK δγ * MP * egK φ)) * egS γ δγ φ t ^ 2 := by
  have hCS := TauCeti.sobolevIntervalConst_nonneg T
  have hKδ0 : 0 ≤ egK δγ := mul_nonneg hCS (norm_nonneg _)
  have hKφ0 : 0 ≤ egK φ := mul_nonneg hCS (norm_nonneg _)
  rw [Set.uIoc_of_le hT.le] at ht; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
  have hq : (ε, t) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T :=
    ⟨⟨hε.1.le, hε.2.le⟩, Set.Ioc_subset_Icc_self ht⟩
  have hδ0 : ‖h1CurveExtVal hT δγ t‖ ≤ egK δγ := norm_h1CurveExtVal_le hT δγ t
  have hφ0 : ‖h1CurveExtVal hT φ t‖ ≤ egK φ := norm_h1CurveExtVal_le hT φ t
  have hS1 : (1 : ℝ) ≤ egS γ δγ φ t := by
    dsimp only [egS]; linarith [norm_nonneg (h1CurveVel γ t),
      norm_nonneg (h1CurveVel δγ t), norm_nonneg (h1CurveVel φ t)]
  have hv_bd : ‖egV γ δγ ε t‖ ≤ egS γ δγ φ t := by
    have h1 : ‖ε • h1CurveVel δγ t‖ ≤ ‖h1CurveVel δγ t‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨hε.1.le, hε.2.le⟩)
    have htri := (norm_add_le (h1CurveVel γ t) (ε • h1CurveVel δγ t)).trans (add_le_add le_rfl h1)
    change ‖h1CurveVel γ t + ε • h1CurveVel δγ t‖ ≤ egS γ δγ φ t
    dsimp only [egS]; linarith [norm_nonneg (h1CurveVel φ t)]
  have hδ_bd : ‖h1CurveVel δγ t‖ ≤ egS γ δγ φ t := by
    dsimp only [egS]; linarith [norm_nonneg (h1CurveVel γ t), norm_nonneg (h1CurveVel φ t)]
  have hφ_bd : ‖h1CurveVel φ t‖ ≤ egS γ δγ φ t := by
    dsimp only [egS]; linarith [norm_nonneg (h1CurveVel γ t), norm_nonneg (h1CurveVel δγ t)]
  have h1a := (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
    (mul_le_mul (hMDP _ hq) hv_bd (norm_nonneg _) hMDP_nn) hφ0 (norm_nonneg _)
    (mul_nonneg hMDP_nn (zero_le_one.trans hS1)))
  have h1b := (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hMP _ hq) hφ_bd (norm_nonneg _) hMP_nn)
  have hTerm1 : |⟪h1CurveVel δγ t, fderiv ℝ P (egC hT γ δγ ε t) (egV γ δγ ε t)
      (h1CurveExtVal hT φ t) + P (egC hT γ δγ ε t) (h1CurveVel φ t)⟫_ℝ| ≤
      (MDP * egK φ + MP) * egS γ δγ φ t ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul hδ_bd ((norm_add_le _ _).trans
      (add_le_add h1a h1b)) (norm_nonneg _) (zero_le_one.trans hS1)).trans_eq (by ring))
  have hTerm2 := egG'_term2_le hT γ δγ φ hMDP_nn hMD2P_nn (hMDP _ hq) (hMD2P _ hq) hv_bd
  have h3a : |ω (egC hT γ δγ ε t) (fderiv ℝ P (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t)
      (h1CurveExtVal hT φ t))| ≤ Mω * MDP * egK δγ * egK φ :=
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMω _ hq)
      ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul (hMDP _ hq) hδ0
        (norm_nonneg _) hMDP_nn) hφ0 (norm_nonneg _) (mul_nonneg hMDP_nn hKδ0)))
      (norm_nonneg _) hMω_nn)).trans_eq (by ring)
  have h3b : |fderiv ℝ ω (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t)
      (P (egC hT γ δγ ε t) (h1CurveExtVal hT φ t))| ≤ MDω * egK δγ * MP * egK φ :=
    ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul (mul_le_mul (hMDω _ hq) hδ0
      (norm_nonneg _) hMDω_nn) ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMP _ hq)
      hφ0 (norm_nonneg _) hMP_nn)) (norm_nonneg _) (mul_nonneg hMDω_nn hKδ0))).trans_eq (by ring)
  have hTerm3 : |ω (egC hT γ δγ ε t) (fderiv ℝ P (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t)
        (h1CurveExtVal hT φ t)) + fderiv ℝ ω (egC hT γ δγ ε t) (h1CurveExtVal hT δγ t)
        (P (egC hT γ δγ ε t) (h1CurveExtVal hT φ t))| ≤
      (Mω * MDP * egK δγ * egK φ + MDω * egK δγ * MP * egK φ) * egS γ δγ φ t ^ 2 :=
    ((abs_add_le _ _).trans (add_le_add h3a h3b)).trans (le_mul_of_one_le_right (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hMω_nn hMDP_nn) hKδ0) hKφ0)
      (mul_nonneg (mul_nonneg (mul_nonneg hMDω_nn hKδ0) hMP_nn) hKφ0)) (one_le_pow₀ hS1))
  rw [Real.norm_eq_abs]; dsimp only [egG']
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add hTerm1 hTerm2)) hTerm3)).trans_eq (by ring)

private theorem egG_hasDerivAt {T : ℝ} (hT : 0 < T) {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hω : ContDiff ℝ 1 ω) (hP : ContDiff ℝ 2 P) (γ δγ φ : H1Curve T d) (t ε : ℝ) :
    HasDerivAt (fun x ↦ egG hT ω P γ δγ φ x t) (egG' hT ω P γ δγ φ ε t) ε := by
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hc' := hasDerivAt_const_add_smul (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) ε
  have hv' := hasDerivAt_const_add_smul (h1CurveVel γ t) (h1CurveVel δγ t) ε
  have hP' := (hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt ε hc'
  have hDP' := (hDP.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hc'
  have hω' := (hω.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt ε hc'
  have hd1 := hasDerivAt_clm_apply_const (hasDerivAt_clm_apply_fun hDP' hv') (h1CurveExtVal hT φ t)
  have hSum := (hv'.inner ℝ (hd1.fun_add (hasDerivAt_clm_apply_const hP' (h1CurveVel φ t)))).fun_add
    (hasDerivAt_clm_apply_fun hω' (hasDerivAt_clm_apply_const hP' (h1CurveExtVal hT φ t)))
  refine hSum.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_) |>.congr_deriv ?_
  · simp [egG, egC, egV]
  · simp [egG', egC, egV, inner_add_right]; abel

/-- Continuous covariant Newton derivative identity for elastic geodesics on `H¹([0, T], M)` under
pointwise orthogonal-projection covector back-transport. -/
theorem hasDerivAt_elasticGeodesicResidual {T : ℝ} (hT : 0 < T) {d : ℕ}
    {ω : EuclideanSpace ℝ (Fin d) → StrongDual ℝ (EuclideanSpace ℝ (Fin d))}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {γ δγ : H1Curve T d} (hω : ContDiff ℝ 1 ω) (hP : ContDiff ℝ 2 P)
    (φ : TangentH1Curve T d hT P γ) :
    HasDerivAt (fun ε ↦ elasticGeodesicResidual hT ω (γ + ε • δγ)
        (transportedH1Curve hT P (hP.of_le one_le_two) (γ + ε • δγ) φ.1))
      (elasticGeodesicEuclideanDeriv hT (fderiv ℝ ω) γ δγ φ.1 + elasticGeodesicResidual hT ω γ
        (bilinearEvalH1Curve hT (fderiv ℝ P) (hP.fderiv_right (m := 1) le_rfl) γ δγ φ.1))
      (0 : ℝ) := by
  have hP1 : ContDiff ℝ 1 P := hP.of_le one_le_two
  have hDP : ContDiff ℝ 1 (fderiv ℝ P) := hP.fderiv_right (m := 1) le_rfl
  have hc_cont : Continuous (fun q : ℝ × ℝ ↦ egC hT γ δγ q.1 q.2) :=
    (continuous_h1CurveExtVal hT γ).comp continuous_snd |>.add
      (continuous_fst.smul ((continuous_h1CurveExtVal hT δγ).comp continuous_snd))
  have exbd : ∀ {F : Type} [NormedAddCommGroup F]
      (f : EuclideanSpace ℝ (Fin d) → F), Continuous f → ∃ M : ℝ, 0 ≤ M ∧
        ∀ q ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) T, ‖f (egC hT γ δγ q.1 q.2)‖ ≤ M :=
    fun f hf ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (hf.comp hc_cont).continuousOn
      exact ⟨M, (norm_nonneg _).trans (hM (0, 0) ⟨⟨by norm_num, by norm_num⟩,
        left_mem_Icc.mpr hT.le⟩), hM⟩
  obtain ⟨MP, hMP_nn, hMP⟩ := exbd P hP.continuous
  obtain ⟨MDP, hMDP_nn, hMDP⟩ := exbd (fderiv ℝ P) (hP.continuous_fderiv (by simp))
  obtain ⟨MD2P, hMD2P_nn, hMD2P⟩ := exbd (fderiv ℝ (fderiv ℝ P)) (hDP.continuous_fderiv one_ne_zero)
  obtain ⟨Mω, hMω_nn, hMω⟩ := exbd ω hω.continuous
  obtain ⟨MDω, hMDω_nn, hMDω⟩ := exbd (fderiv ℝ ω) (hω.continuous_fderiv one_ne_zero)
  have hS_mem : MemLp (egS γ δγ φ.1) 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    exact (((memLp_h1CurveVel γ).norm.add (memLp_h1CurveVel δγ).norm).add
      (memLp_h1CurveVel φ.1).norm).add (memLp_const 1)
  have hBi : IntervalIntegrable (fun t ↦
      (MDP * egK φ.1 + MP + (MD2P * egK δγ * egK φ.1 + MDP * egK φ.1 + MDP * egK δγ) +
        (Mω * MDP * egK δγ * egK φ.1 + MDω * egK δγ * MP * egK φ.1)) * egS γ δγ φ.1 t ^ 2)
      volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact IntegrableOn.congr_set_ae ((hS_mem.integrable_sq).const_mul _) Ioo_ae_eq_Ioc.symm
  have hGm : ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      AEStronglyMeasurable (egG hT ω P γ δγ φ.1 ε) (volume.restrict (Set.uIoc 0 T)) :=
    fun ε _ ↦ by
      rw [Set.uIoc_of_le hT.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact egG_aesm hT hω hP γ δγ φ.1 ε
  have hGi : IntervalIntegrable (egG hT ω P γ δγ φ.1 0) volume 0 T := by
    have h1 := intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ)
      (memLp_h1CurveVel (transportedH1Curve hT P hP1 γ φ.1))
    have h2 : IntervalIntegrable (fun t ↦ ω (h1CurveExtVal hT γ t)
        (h1CurveExtVal hT (transportedH1Curve hT P hP1 γ φ.1) t)) volume 0 T :=
      (((hω.continuous.comp (continuous_h1CurveExtVal hT γ)).clm_apply (continuous_h1CurveExtVal hT
        (transportedH1Curve hT P hP1 γ φ.1))).continuousOn).intervalIntegrable
    refine (h1.add h2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    filter_upwards [ae_uIoc_of_ae_Ioo hT
      (h1CurveVel_transportedH1Curve hT P hP1 γ φ.1)] with t ht htmem
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
      rw [Set.uIoc_of_le hT.le] at htmem; exact Set.Ioc_subset_Icc_self htmem
    dsimp only [egG, egC, egV]
    rw [ht htmem, h1CurveExtVal_transportedH1Curve hT P hP1 γ φ.1 htIcc]; simp
  have hIntDeriv := hasDerivAt_intervalIntegral_of_dominated_ae hGm hGi
    (egG'_aesm_zero hT hω hP γ δγ φ.1)
    (Eventually.of_forall fun t ht ε hε ↦ egG'_norm_le hT γ δγ φ.1 hMP_nn hMDP_nn hMD2P_nn
      hMω_nn hMDω_nn hMP hMDP hMD2P hMω hMDω ht hε)
    hBi (Eventually.of_forall fun t _ ε _ ↦ egG_hasDerivAt hT hω hP γ δγ φ.1 t ε)
  have hFunEq : ∀ ε : ℝ, elasticGeodesicResidual hT ω (γ + ε • δγ)
        (transportedH1Curve hT P (hP.of_le one_le_two) (γ + ε • δγ) φ.1) =
      ∫ t in (0 : ℝ)..T, egG hT ω P γ δγ φ.1 ε t := fun ε ↦ by
    rw [elasticGeodesicResidual_def]; refine intervalIntegral.integral_congr_ae ?_
    have hγ_vel := (h1CurveVel_add γ (ε • δγ)).trans (EventuallyEq.rfl.add (h1CurveVel_smul ε δγ))
    filter_upwards [ae_uIoc_of_ae_Ioo hT hγ_vel, ae_uIoc_of_ae_Ioo hT
      (h1CurveVel_transportedH1Curve hT P (hP.of_le one_le_two) (γ + ε • δγ) φ.1)] with
      t ht1 ht2 htmem
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
      rw [Set.uIoc_of_le hT.le] at htmem; exact Set.Ioc_subset_Icc_self htmem
    dsimp only [egG, egC, egV]
    rw [ht2 htmem, ht1 htmem,
      h1CurveExtVal_transportedH1Curve hT P (hP.of_le one_le_two) (γ + ε • δγ) φ.1 htIcc]
    simp only [h1CurveExtVal_add, h1CurveExtVal_smul, Pi.add_apply]
  refine (hIntDeriv.congr_of_eventuallyEq (Eventually.of_forall hFunEq)).congr_deriv ?_
  let η : H1Curve T d := bilinearEvalH1Curve hT (fderiv ℝ P) hDP γ δγ φ.1
  obtain ⟨hTanVal, hTanVel⟩ := tangentH1Curve_deriv_ae_eq hT P hP1 γ φ
  have hAE : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T → egG' hT ω P γ δγ φ.1 0 t =
      (⟪h1CurveVel δγ t, h1CurveVel φ.1 t⟫_ℝ +
        fderiv ℝ ω (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t)) +
      (⟪h1CurveVel γ t, h1CurveVel η t⟫_ℝ + ω (h1CurveExtVal hT γ t) (h1CurveExtVal hT η t)) := by
    filter_upwards [ae_uIoc_of_ae_Ioo hT hTanVel,
      ae_uIoc_of_ae_Ioo hT (h1CurveVel_bilinearEvalH1Curve hT (fderiv ℝ P) hDP γ δγ φ.1)] with
      t ht1 ht2 htmem
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
      rw [Set.uIoc_of_le hT.le] at htmem; exact Set.Ioc_subset_Icc_self htmem
    have hSchwarz := ((hP.contDiffAt (x := h1CurveExtVal hT γ t)).isSymmSndFDerivAt
      (by simp)).eq (h1CurveExtVal hT δγ t) (h1CurveVel γ t)
    dsimp only [egG', egC, egV]; simp only [zero_smul, add_zero]
    rw [ht1 htmem, hTanVal t htIcc, ht2 htmem,
      h1CurveExtVal_bilinearEvalH1Curve hT (fderiv ℝ P) hDP γ δγ φ.1 htIcc, hSchwarz]
    simp only [inner_add_right]; ring
  have hJ1 : IntervalIntegrable (fun t ↦ ⟪h1CurveVel δγ t, h1CurveVel φ.1 t⟫_ℝ +
      fderiv ℝ ω (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ.1 t))
      volume 0 T :=
    (intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel δγ) (memLp_h1CurveVel φ.1)).add
      (((((hω.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).clm_apply
        (continuous_h1CurveExtVal hT δγ)).clm_apply
          (continuous_h1CurveExtVal hT φ.1)).continuousOn.intervalIntegrable)
  have hJ2 : IntervalIntegrable (fun t ↦ ⟪h1CurveVel γ t, h1CurveVel η t⟫_ℝ +
      ω (h1CurveExtVal hT γ t) (h1CurveExtVal hT η t)) volume 0 T :=
    (intervalIntegrable_inner_of_memLp hT.le (memLp_h1CurveVel γ) (memLp_h1CurveVel η)).add
      (((hω.continuous.comp (continuous_h1CurveExtVal hT γ)).clm_apply
        (continuous_h1CurveExtVal hT η)).continuousOn.intervalIntegrable)
  rw [intervalIntegral.integral_congr_ae hAE, intervalIntegral.integral_add hJ1 hJ2]; rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Piecewise-linear finite-element discretization -/

/-- Scalar piecewise-linear hat function centered at grid node `i : Fin (N + 2)`. -/
noncomputable def hatScalar {N : ℕ} (h : ℝ) (i : Fin (N + 2)) (t : ℝ) : ℝ :=
  max 0 (1 - |t / h - (i : ℝ)|)
theorem hatScalar_def {N : ℕ} (h : ℝ) (i : Fin (N + 2)) (t : ℝ) :
    hatScalar h i t = max 0 (1 - |t / h - (i : ℝ)|) := by rfl
@[simp, grind =] theorem hatScalar_node {N : ℕ} {h : ℝ} (hh : 0 < h) (i j : Fin (N + 2)) :
    hatScalar h i ((j : ℝ) * h) = if i = j then 1 else 0 := by
  rw [hatScalar_def, mul_div_cancel_right₀ _ hh.ne']
  by_cases hij : i = j
  · subst hij; simp
  · have hge : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
      rcases lt_or_gt_of_ne (fun hval ↦ hij (Fin.ext hval.symm)) with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    simp [hij, max_eq_left (sub_nonpos.mpr hge)]

/-- `hatScalar h i t` vanishes outside `((i : ℝ) - 1) * h .. ((i : ℝ) + 1) * h` for `h > 0`. -/
theorem hatScalar_eq_zero_of_outside {N : ℕ} {h : ℝ} (hh : 0 < h) (i : Fin (N + 2)) {t : ℝ}
    (ht : t ≤ ((i : ℝ) - 1) * h ∨ ((i : ℝ) + 1) * h ≤ t) : hatScalar h i t = 0 := by
  rw [hatScalar_def, max_eq_left (sub_nonpos.mpr (le_abs.mpr ?_))]
  rcases ht with ht | ht
  · right; have hdiv : t / h ≤ (i : ℝ) - 1 := (div_le_iff₀ hh).mpr ht; linarith
  · left; have hdiv : (i : ℝ) + 1 ≤ t / h := (le_div_iff₀ hh).mpr ht; linarith

/-- Continuous piecewise-linear interpolant with nodal values `y : Fin (N + 2) → E`. -/
noncomputable def pwLinear {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E) (t : ℝ) : E :=
  ∑ i : Fin (N + 2), hatScalar h i t • y i
theorem pwLinear_def {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E) (t : ℝ) :
    pwLinear h y t = ∑ i : Fin (N + 2), hatScalar h i t • y i := by rfl
@[simp] theorem pwLinear_node {N : ℕ} {h : ℝ} (hh : 0 < h) (y : Fin (N + 2) → E)
    (k : Fin (N + 2)) : pwLinear h y ((k : ℝ) * h) = y k := by
  simp [pwLinear_def, hatScalar_node hh]
@[simp] theorem pwLinear_zero {N : ℕ} {h : ℝ} (hh : 0 < h) (y : Fin (N + 2) → E) :
    pwLinear h y 0 = y 0 := by simpa using pwLinear_node hh y 0
@[simp] theorem pwLinear_end {N : ℕ} {h : ℝ} (hh : 0 < h) (y : Fin (N + 2) → E) :
    pwLinear h y (((N : ℝ) + 1) * h) = y (Fin.last (N + 1)) := by
  simpa [Fin.val_last, Nat.cast_add, Nat.cast_one] using pwLinear_node hh y (Fin.last (N + 1))

/-- On `[k * h, (k + 1) * h]`, `pwLinear h y` equals the affine interpolant of `y`. -/
theorem pwLinear_eq_on_subinterval {N : ℕ} {h : ℝ} (hh : 0 < h) (y : Fin (N + 2) → E)
    (k : Fin (N + 1)) {t : ℝ} (ht₀ : (k : ℝ) * h ≤ t) (ht₁ : t ≤ ((k : ℝ) + 1) * h) :
    pwLinear h y t = y k.castSucc + ((t - (k : ℝ) * h) / h) • (y k.succ - y k.castSucc) := by
  have hklt : k.castSucc ≠ k.succ := fun hEq ↦ by have := congr_arg Fin.val hEq; simp at this
  have hZero : ∀ i : Fin (N + 2), i ∉ ({k.castSucc, k.succ} : Finset _) →
      hatScalar h i t • y i = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    have hout : t ≤ ((i : ℝ) - 1) * h ∨ ((i : ℝ) + 1) * h ≤ t := by
      rcases lt_or_gt_of_ne (fun hEq ↦ hi.1 (Fin.ext hEq)) with hlt | hgt
      · right; exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh.le) ht₀
      · left
        have hgt' : (k : ℕ) < (i : ℕ) := by simpa [Fin.val_castSucc] using hgt
        have hne' : (i : ℕ) ≠ (k : ℕ) + 1 := fun hEq ↦
          hi.2 (Fin.ext (by simpa [Fin.val_succ] using hEq))
        have hlt1 : (k : ℕ) + 1 < (i : ℕ) := by omega
        have hle : ((k : ℝ) + 1) ≤ (i : ℝ) - 1 := by
          have : ((k : ℕ) + 2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hlt1
          linarith
        exact le_trans ht₁ (mul_le_mul_of_nonneg_right hle hh.le)
    rw [hatScalar_eq_zero_of_outside hh i hout, zero_smul]
  rw [pwLinear_def, ← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset _))
    (fun i _ hi ↦ hZero i hi), Finset.sum_pair hklt]
  have hθ0 : 0 ≤ t / h - (k : ℝ) := sub_nonneg.mpr ((le_div_iff₀ hh).mpr ht₀)
  have hθ1 : t / h - (k : ℝ) ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hh]; linarith
  have hHat0 : hatScalar h k.castSucc t = 1 - (t / h - (k : ℝ)) := by
    rw [hatScalar_def, Fin.val_castSucc, abs_of_nonneg hθ0, max_eq_right]; linarith
  have hHat1 : hatScalar h k.succ t = t / h - (k : ℝ) := by
    rw [hatScalar_def, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      abs_of_nonpos (by linarith), max_eq_right] <;> linarith
  rw [hHat0, hHat1, ← show (t - (k : ℝ) * h) / h = t / h - (k : ℝ) by field_simp [hh.ne'],
    sub_smul, one_smul, smul_sub]; abel

/-- Constant finite-difference derivative `h⁻¹ • (z_{k+1} - z_k)` of `pwLinear h z` on each open
subinterval `(k * h, (k + 1) * h)`. -/
theorem deriv_pwLinear_Ioo {N : ℕ} {h : ℝ} (hh : 0 < h) (z : Fin (N + 2) → E)
    (k : Fin (N + 1)) {t : ℝ} (ht : t ∈ Set.Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h)) :
    deriv (pwLinear h z) t = h⁻¹ • (z k.succ - z k.castSucc) := by
  let a := (k : ℝ) * h
  have hScalar : HasDerivAt (fun s ↦ (s - a) / h) h⁻¹ t := by
    simpa [one_div] using ((hasDerivAt_id t).sub_const a).div_const h
  have hLin : HasDerivAt (fun s ↦ z k.castSucc + ((s - a) / h) • (z k.succ - z k.castSucc))
      (h⁻¹ • (z k.succ - z k.castSucc)) t := by
    simpa using (hasDerivAt_const t (z k.castSucc)).fun_add
      (hScalar.smul_const (z k.succ - z k.castSucc))
  exact (hLin.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
    fun s hs ↦ pwLinear_eq_on_subinterval hh z k hs.1.le hs.2.le)).deriv

/-- Exactness of the Dirichlet inner-product integral on `[k * h, (k + 1) * h]` for `h > 0`. -/
theorem integral_inner_deriv_pwLinear_subinterval {N : ℕ} {h : ℝ} (hh : 0 < h)
    (y δy : Fin (N + 2) → E) (k : Fin (N + 1)) :
    ∫ t in ((k : ℝ) * h)..(((k : ℝ) + 1) * h),
      ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ =
      h * ⟪h⁻¹ • (y k.succ - y k.castSucc), h⁻¹ • (δy k.succ - δy k.castSucc)⟫_ℝ := by
  let a := (k : ℝ) * h; let b := ((k : ℝ) + 1) * h
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hAE : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b →
      ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ =
        ⟪h⁻¹ • (y k.succ - y k.castSucc), h⁻¹ • (δy k.succ - δy k.castSucc)⟫_ℝ := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) b)] with t ht hIoc
    have hIoo : t ∈ Set.Ioo a b := ⟨hIoc.1, lt_of_le_of_ne hIoc.2 (by simpa using ht)⟩
    rw [deriv_pwLinear_Ioo hh y k hIoo, deriv_pwLinear_Ioo hh δy k hIoo]
  rw [intervalIntegral.integral_congr_ae hAE, intervalIntegral.integral_const, smul_eq_mul,
    show b - a = h from by dsimp [a, b]; ring]

/-- Exactness of the total Dirichlet inner-product integral on `[0, (N + 1) * h]`. -/
theorem integral_inner_deriv_pwLinear {N : ℕ} {h : ℝ} (hh : 0 < h) (y δy : Fin (N + 2) → E) :
    ∫ t in (0 : ℝ)..((N + 1 : ℝ) * h),
      ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ =
      h * ∑ i : Fin (N + 1),
        ⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (δy i.succ - δy i.castSucc)⟫_ℝ := by
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hInt : ∀ k < N + 1, IntervalIntegrable
      (fun t ↦ ⟪deriv (pwLinear h y) t, deriv (pwLinear h δy) t⟫_ℝ) volume (a k) (a (k + 1)) :=
    fun k hk ↦ by
      let kFin : Fin (N + 1) := ⟨k, hk⟩
      have hab : a k ≤ a (k + 1) := by simp only [a, Nat.cast_add, Nat.cast_one]; nlinarith
      refine (intervalIntegrable_const (c := ⟪h⁻¹ • (y kFin.succ - y kFin.castSucc),
        h⁻¹ • (δy kFin.succ - δy kFin.castSucc)⟫_ℝ)).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (a (k + 1)))] with
        t ht hIoc
      have hIoo : t ∈ Set.Ioo ((kFin : ℝ) * h) (((kFin : ℝ) + 1) * h) :=
        ⟨by simpa [a, kFin] using hIoc.1,
          lt_of_le_of_ne (by simpa [a, kFin] using hIoc.2) (by simpa [a, kFin] using ht)⟩
      rw [deriv_pwLinear_Ioo hh y kFin hIoo, deriv_pwLinear_Ioo hh δy kFin hIoo]
  have hSum := intervalIntegral.sum_integral_adjacent_intervals hInt
  rw [show a 0 = 0 from by simp [a], show a (N + 1) = (N + 1 : ℝ) * h from by simp [a]] at hSum
  rw [← hSum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa [a] using integral_inner_deriv_pwLinear_subinterval hh y δy k

/-- Every piecewise-linear interpolant `pwLinear h y` on `[0, (N + 1) * h]` (`h > 0`) lifts to
an `H1Curve (((N : ℝ) + 1) * h) d` matching `pwLinear h y` pointwise on `[0, (N + 1) * h]` and
matching `deriv (pwLinear h y)` a.e. on `(0, (N + 1) * h)`. -/
theorem exists_h1Curve_pwLinear {N d : ℕ} {h : ℝ} (hh : 0 < h)
    (y : Fin (N + 2) → EuclideanSpace ℝ (Fin d)) :
    ∃ u : H1Curve (((N : ℝ) + 1) * h) d,
      (∀ t ∈ Set.Icc (0 : ℝ) (((N : ℝ) + 1) * h),
        h1CurveExtVal (by positivity : 0 < ((N : ℝ) + 1) * h) u t = pwLinear h y t) ∧
      h1CurveVel u =ᵐ[volume.restrict (Ioo (0 : ℝ) (((N : ℝ) + 1) * h))]
        deriv (pwLinear h y) := by
  let T : ℝ := ((N : ℝ) + 1) * h; have hT : 0 < T := by positivity
  have hCont : Continuous (pwLinear h y) := continuous_finsetSum Finset.univ fun _ _ ↦
    ((continuous_const.max (continuous_const.sub
      ((continuous_id.div_const h).sub continuous_const).abs)).smul continuous_const)
  let s : Set ℝ := ↑((Finset.univ : Finset (Fin (N + 2))).image fun k : Fin (N + 2) ↦ (k : ℝ) * h)
  have hs : s.Countable := Finset.countable_toSet _
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ ∑ k : Fin (N + 1),
    Set.indicator (Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h))
      (fun _ ↦ h⁻¹ • (y k.succ - y k.castSucc)) t
  have hg_bd : ∀ t : ℝ, ‖g t‖ ≤ ∑ k : Fin (N + 1), ‖h⁻¹ • (y k.succ - y k.castSucc)‖ := fun t ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      by_cases ht : t ∈ Set.Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h) <;> simp [ht])
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
    exact (memLp_const _).mono' (Finset.measurable_sum Finset.univ fun _ _ ↦
      measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable (Eventually.of_forall
      fun t ↦ by simpa [Real.norm_of_nonneg (norm_nonneg (g t))] using hg_bd t)
  have hg_int : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact IntegrableOn.congr_set_ae (hg_mem.integrable one_le_two) Ioo_ae_eq_Ioc.symm
  have h_loc : ∀ t ∈ Ioo (0 : ℝ) T \ s, HasDerivAt (pwLinear h y) (g t) t := by
    rintro t ⟨⟨ht0, htT⟩, hts⟩
    have hdiv0 : 0 ≤ t / h := div_nonneg ht0.le hh.le
    let k : Fin (N + 1) := ⟨Nat.floor (t / h), (Nat.floor_lt hdiv0).mpr (by
      rw [← div_lt_iff₀ hh] at htT; exact_mod_cast htT)⟩
    have hk0 : (k : ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le hdiv0)
    have hk1 : t < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
    have hne : t ≠ (k : ℝ) * h := fun hEq ↦ hts (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨k.castSucc, Finset.mem_univ _, by simpa using hEq.symm⟩))
    have hIoo : t ∈ Set.Ioo ((k : ℝ) * h) (((k : ℝ) + 1) * h) := ⟨lt_of_le_of_ne hk0 hne.symm, hk1⟩
    have hg_eq : g t = h⁻¹ • (y k.succ - y k.castSucc) := by
      dsimp only [g]
      rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Set.indicator_of_notMem (fun hmem ↦ by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk') with hlt | hgt
        · have : ((k' : ℝ) + 1) * h ≤ k * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh.le
          linarith [hIoo.1, hmem.2]
        · have : ((k : ℝ) + 1) * h ≤ k' * h :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh.le
          linarith [hIoo.2, hmem.1]) _) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      exact Set.indicator_of_mem hIoo _
    have hLin : HasDerivAt (fun r ↦ y k.castSucc + ((r - (k : ℝ) * h) / h) •
        (y k.succ - y k.castSucc)) (h⁻¹ • (y k.succ - y k.castSucc)) t := by
      simpa [one_div] using (hasDerivAt_const t (y k.castSucc)).fun_add
        ((((hasDerivAt_id t).sub_const ((k : ℝ) * h)).div_const h).smul_const
          (y k.succ - y k.castSucc))
    rw [hg_eq]; exact hLin.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds
      hIoo) fun r hr ↦ pwLinear_eq_on_subinterval hh y k hr.1.le hr.2.le)
  have hderiv_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt (pwLinear h y) (g t) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (hs.measure_zero volume))] with t ht hts
    exact h_loc t ⟨ht, hts⟩
  obtain ⟨u, hu_val, hu_vel⟩ := exists_h1Curve_of_ac_ae_hasDerivAt hT
    (hCont.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hs
      (fun t ht ↦ h_loc t (by simpa [min_eq_left hT.le, max_eq_right hT.le] using ht)) hg_int)
    hg_mem hderiv_ae
  exact ⟨u, hu_val, hu_vel.trans (by filter_upwards [hderiv_ae] with t ht; exact ht.deriv.symm)⟩

end ElasticGeodesics

/-! ### Nodal hat basis and assembled Newton linear system -/
section HatBasisSection
variable {E : Type*} [Zero E]
/-- Nodal basis vector `hatBasis v i j` supported on interior node `i.1 + 1`, vanishing at
boundary nodes `0` and `N + 1` and taking value `v i j` at `i.1 + 1`. -/
def hatBasis {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) : Fin (N + 2) → E :=
  fun k ↦ if k = i.castSucc.succ then v i j else 0
theorem hatBasis_def {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) :
    hatBasis v i j = fun k ↦ if k = i.castSucc.succ then v i j else 0 := by rfl
@[simp, grind =] theorem hatBasis_zero {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) :
    hatBasis v i j 0 = 0 := by simp [hatBasis_def, Fin.ext_iff]
@[simp, grind =] theorem hatBasis_last {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) :
    hatBasis v i j (Fin.last (N + 1)) = 0 := by
  have hne : Fin.last (N + 1) ≠ i.castSucc.succ := fun hEq ↦ by
    have := congr_arg Fin.val hEq; simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc] at this
    omega
  simp [hatBasis_def, hne]
@[simp, grind =] theorem hatBasis_succ {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) :
    hatBasis v i j i.castSucc.succ = v i j := by simp [hatBasis_def]
theorem hatBasis_eq_zero_of_ne {N m : ℕ} (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m)
    {k : Fin (N + 2)} (hk : k ≠ i.castSucc.succ) : hatBasis v i j k = 0 := by
  simp [hatBasis_def, hk]
end HatBasisSection

section DiscretizedAssembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Piecewise-linear interpolant of `hatBasis v i j`. -/
theorem pwLinear_hatBasis {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m)
    (t : ℝ) : pwLinear h (hatBasis v i j) t = hatScalar h i.castSucc.succ t • v i j := by
  simp [pwLinear_def, hatBasis_def]
/-- `pwLinear h (hatBasis v i j)` vanishes outside `[(i : ℝ) * h, ((i : ℝ) + 2) * h]`. -/
theorem pwLinear_hatBasis_eq_zero_of_not_mem {N m : ℕ} {h : ℝ} (hh : 0 < h)
    (v : Fin N → Fin m → E) (i : Fin N) (j : Fin m) {t : ℝ}
    (ht : t ≤ (i : ℝ) * h ∨ ((i : ℝ) + 2) * h ≤ t) :
    pwLinear h (hatBasis v i j) t = 0 := by
  rw [pwLinear_hatBasis, hatScalar_eq_zero_of_outside hh i.castSucc.succ, zero_smul]
  rcases ht with ht | ht
  · left; simpa [Fin.val_succ, Fin.val_castSucc] using ht
  · right; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; linarith
/-- Trapezoidal discretization of the elastic geodesic residual `F(γ)φ`. -/
noncomputable def discreteGeodesicRHS {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (δy : Fin (N + 2) → E) : ℝ :=
  h * ∑ i : Fin (N + 1), (⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (δy i.succ - δy i.castSucc)⟫_ℝ +
    (w i.castSucc (δy i.castSucc) + w i.succ (δy i.succ)) / 2)
theorem discreteGeodesicRHS_def {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (δy : Fin (N + 2) → E) :
    discreteGeodesicRHS h y w δy = h * ∑ i : Fin (N + 1),
      (⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (δy i.succ - δy i.castSucc)⟫_ℝ +
        (w i.castSucc (δy i.castSucc) + w i.succ (δy i.succ)) / 2) := by rfl
/-- Trapezoidal discretization of the Euclidean derivative `F'_{\mathbb{R}^d}(γ)δy₂ δy₁`. -/
noncomputable def discreteGeodesicEuclideanDeriv {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (δy₂ δy₁ : Fin (N + 2) → E) : ℝ :=
  h * ∑ i : Fin (N + 1), (⟪h⁻¹ • (δy₂ i.succ - δy₂ i.castSucc),
    h⁻¹ • (δy₁ i.succ - δy₁ i.castSucc)⟫_ℝ +
    (w' (y i.succ) (δy₂ i.succ) (δy₁ i.succ) + w' (y i.castSucc) (δy₂ i.castSucc) (δy₁ i.castSucc))
      / 2)
theorem discreteGeodesicEuclideanDeriv_def {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (δy₂ δy₁ : Fin (N + 2) → E) :
    discreteGeodesicEuclideanDeriv h y w' δy₂ δy₁ = h * ∑ i : Fin (N + 1),
      (⟪h⁻¹ • (δy₂ i.succ - δy₂ i.castSucc), h⁻¹ • (δy₁ i.succ - δy₁ i.castSucc)⟫_ℝ +
        (w' (y i.succ) (δy₂ i.succ) (δy₁ i.succ) +
          w' (y i.castSucc) (δy₂ i.castSucc) (δy₁ i.castSucc)) / 2) := by rfl
/-- Full three-sum trapezoidal discretization of `Q^*_{F(γ)} ∘ F'(γ)δy₂ δy₁`. -/
noncomputable def discreteGeodesicMatrixForm {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δy₂ δy₁ : Fin (N + 2) → E) : ℝ :=
  let P : Fin (N + 2) → E := fun i ↦ P' (y i) (δy₂ i) (δy₁ i)
  h * ∑ i : Fin (N + 1), (⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (P i.succ - P i.castSucc)⟫_ℝ +
      (w i.castSucc (P i.castSucc) + w i.succ (P i.succ)) / 2) +
  h * ∑ i : Fin (N + 1), ⟪h⁻¹ • (δy₂ i.succ - δy₂ i.castSucc),
    h⁻¹ • (δy₁ i.succ - δy₁ i.castSucc)⟫_ℝ +
  h * ∑ i : Fin (N + 1),
    (w' (y i.succ) (δy₂ i.succ) (δy₁ i.succ) +
      w' (y i.castSucc) (δy₂ i.castSucc) (δy₁ i.castSucc)) / 2
theorem discreteGeodesicMatrixForm_def {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δy₂ δy₁ : Fin (N + 2) → E) :
    discreteGeodesicMatrixForm h y w w' P' δy₂ δy₁ =
      (let P : Fin (N + 2) → E := fun i ↦ P' (y i) (δy₂ i) (δy₁ i)
      h * ∑ i : Fin (N + 1), (⟪h⁻¹ • (y i.succ - y i.castSucc), h⁻¹ • (P i.succ - P i.castSucc)⟫_ℝ +
          (w i.castSucc (P i.castSucc) + w i.succ (P i.succ)) / 2) +
      h * ∑ i : Fin (N + 1), ⟪h⁻¹ • (δy₂ i.succ - δy₂ i.castSucc),
        h⁻¹ • (δy₁ i.succ - δy₁ i.castSucc)⟫_ℝ +
      h * ∑ i : Fin (N + 1), (w' (y i.succ) (δy₂ i.succ) (δy₁ i.succ) +
          w' (y i.castSucc) (δy₂ i.castSucc) (δy₁ i.castSucc)) / 2) := by rfl
theorem discreteGeodesicMatrixForm_eq_add {N : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (δy₂ δy₁ : Fin (N + 2) → E) :
    discreteGeodesicMatrixForm h y w w' P' δy₂ δy₁ =
      discreteGeodesicRHS h y w (fun i ↦ P' (y i) (δy₂ i) (δy₁ i)) +
        discreteGeodesicEuclideanDeriv h y w' δy₂ δy₁ := by
  rw [discreteGeodesicMatrixForm_def, discreteGeodesicRHS_def, discreteGeodesicEuclideanDeriv_def]
  simp_rw [Finset.sum_add_distrib, mul_add]; ring
/-- Linearity of `discreteGeodesicRHS` wrt finite linear combinations of test nodal vectors. -/
theorem discreteGeodesicRHS_sum {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w : Fin (N + 2) → StrongDual ℝ E) (c : ι → ℝ)
    (δy : ι → Fin (N + 2) → E) :
    discreteGeodesicRHS h y w (fun k ↦ ∑ q ∈ s, c q • δy q k) =
      ∑ q ∈ s, c q * discreteGeodesicRHS h y w (δy q) := by
  simp only [discreteGeodesicRHS_def, ← Finset.sum_sub_distrib, Finset.smul_sum, inner_sum,
    map_sum, map_smul, smul_eq_mul, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, smul_comm h⁻¹ (c q), inner_smul_right]; ring
/-- Linearity of `discreteGeodesicEuclideanDeriv` in its first perturbation argument `δy₂`. -/
theorem discreteGeodesicEuclideanDeriv_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w' : E → E →L[ℝ] StrongDual ℝ E) (c : ι → ℝ)
    (δy₂ : ι → Fin (N + 2) → E) (δy₁ : Fin (N + 2) → E) :
    discreteGeodesicEuclideanDeriv h y w' (fun k ↦ ∑ q ∈ s, c q • δy₂ q k) δy₁ =
      ∑ q ∈ s, c q * discreteGeodesicEuclideanDeriv h y w' (δy₂ q) δy₁ := by
  simp only [discreteGeodesicEuclideanDeriv_def, ← Finset.sum_sub_distrib, Finset.smul_sum,
    sum_inner, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, ← Finset.sum_add_distrib,
    Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, smul_comm h⁻¹ (c q), inner_smul_left, RCLike.conj_to_real]; ring
/-- Linearity of `discreteGeodesicEuclideanDeriv` in its second test argument `δy₁`. -/
theorem discreteGeodesicEuclideanDeriv_sum_right {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w' : E → E →L[ℝ] StrongDual ℝ E) (δy₂ : Fin (N + 2) → E)
    (c : ι → ℝ) (δy₁ : ι → Fin (N + 2) → E) :
    discreteGeodesicEuclideanDeriv h y w' δy₂ (fun k ↦ ∑ p ∈ s, c p • δy₁ p k) =
      ∑ p ∈ s, c p * discreteGeodesicEuclideanDeriv h y w' δy₂ (δy₁ p) := by
  simp only [discreteGeodesicEuclideanDeriv_def, ← Finset.sum_sub_distrib, Finset.smul_sum,
    inner_sum, map_sum, map_smul, smul_eq_mul, ← Finset.sum_add_distrib, Finset.sum_div,
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_sub, smul_comm h⁻¹ (c p), inner_smul_right]; ring
/-- Linearity of `discreteGeodesicMatrixForm` in its perturbation argument `δy₂`. -/
theorem discreteGeodesicMatrixForm_sum_left {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w : Fin (N + 2) → StrongDual ℝ E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (P' : E → E →L[ℝ] E →L[ℝ] E)
    (c : ι → ℝ) (δy₂ : ι → Fin (N + 2) → E) (δy₁ : Fin (N + 2) → E) :
    discreteGeodesicMatrixForm h y w w' P' (fun k ↦ ∑ q ∈ s, c q • δy₂ q k) δy₁ =
      ∑ q ∈ s, c q * discreteGeodesicMatrixForm h y w w' P' (δy₂ q) δy₁ := by
  have hP : (fun i ↦ P' (y i) (∑ q ∈ s, c q • δy₂ q i) (δy₁ i)) =
      fun i ↦ ∑ q ∈ s, c q • P' (y i) (δy₂ q i) (δy₁ i) := by
    ext i; rw [map_sum, sum_apply]; exact Finset.sum_congr rfl fun q _ ↦ by simp [map_smul]
  rw [discreteGeodesicMatrixForm_eq_add, hP, discreteGeodesicRHS_sum,
    discreteGeodesicEuclideanDeriv_sum_left, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [discreteGeodesicMatrixForm_eq_add, mul_add]
/-- Linearity of `discreteGeodesicMatrixForm` in its test argument `δy₁`. -/
theorem discreteGeodesicMatrixForm_sum_right {N : ℕ} {ι : Type*} (s : Finset ι) (h : ℝ)
    (y : Fin (N + 2) → E) (w : Fin (N + 2) → StrongDual ℝ E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (P' : E → E →L[ℝ] E →L[ℝ] E)
    (δy₂ : Fin (N + 2) → E) (c : ι → ℝ) (δy₁ : ι → Fin (N + 2) → E) :
    discreteGeodesicMatrixForm h y w w' P' δy₂ (fun k ↦ ∑ p ∈ s, c p • δy₁ p k) =
      ∑ p ∈ s, c p * discreteGeodesicMatrixForm h y w w' P' δy₂ (δy₁ p) := by
  have hP : (fun i ↦ P' (y i) (δy₂ i) (∑ p ∈ s, c p • δy₁ p i)) =
      fun i ↦ ∑ p ∈ s, c p • P' (y i) (δy₂ i) (δy₁ p i) := by
    ext i; rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul _ _ _
  rw [discreteGeodesicMatrixForm_eq_add, hP, discreteGeodesicRHS_sum,
    discreteGeodesicEuclideanDeriv_sum_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [discreteGeodesicMatrixForm_eq_add, mul_add]
/-- Assembled right-hand side vector `b_{(i, j)} = F(γ) φ_{(i, j)}` over `Fin N × Fin m`. -/
noncomputable def assembledGeodesicRHS {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (v : Fin N → Fin m → E) : Fin N × Fin m → ℝ :=
  fun p ↦ discreteGeodesicRHS h y w (hatBasis v p.1 p.2)
theorem assembledGeodesicRHS_def {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (v : Fin N → Fin m → E) :
    assembledGeodesicRHS h y w v = fun p ↦ discreteGeodesicRHS h y w (hatBasis v p.1 p.2) := by rfl
@[simp, grind =] theorem assembledGeodesicRHS_apply {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (v : Fin N → Fin m → E) (p : Fin N × Fin m) :
    assembledGeodesicRHS h y w v p = discreteGeodesicRHS h y w (hatBasis v p.1 p.2) := by rfl
/-- Assembled Newton matrix `A_{(i₁, j₁), (i₂, j₂)} = Q^*_{F(γ)} ∘ F'(γ) φ_{(i₂, j₂)}
φ_{(i₁, j₁)}`. -/
noncomputable def assembledGeodesicMatrix {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) :
    Matrix (Fin N × Fin m) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦
    discreteGeodesicMatrixForm h y w w' P' (hatBasis v q.1 q.2) (hatBasis v p.1 p.2)
theorem assembledGeodesicMatrix_def {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) :
    assembledGeodesicMatrix h y w w' P' v = Matrix.of fun p q ↦
      discreteGeodesicMatrixForm h y w w' P' (hatBasis v q.1 q.2) (hatBasis v p.1 p.2) := by rfl
@[simp, grind =] theorem assembledGeodesicMatrix_apply {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) (p q : Fin N × Fin m) :
    assembledGeodesicMatrix h y w w' P' v p q =
      discreteGeodesicMatrixForm h y w w' P' (hatBasis v q.1 q.2) (hatBasis v p.1 p.2) := by rfl
/-- Block-tridiagonal sparsity of the assembled Newton matrix: if `i₁.1 + 1 < i₂.1 ∨
i₂.1 + 1 < i₁.1`, then `assembledGeodesicMatrix ... (i₁, j₁) (i₂, j₂) = 0`. -/
theorem assembledGeodesicMatrix_eq_zero_of_not_adjacent {N m : ℕ} (h : ℝ)
    (y : Fin (N + 2) → E) (w : Fin (N + 2) → StrongDual ℝ E)
    (w' : E → E →L[ℝ] StrongDual ℝ E) (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E)
    {i₁ i₂ : Fin N} (j₁ j₂ : Fin m) (hadj : i₁.1 + 1 < i₂.1 ∨ i₂.1 + 1 < i₁.1) :
    assembledGeodesicMatrix h y w w' P' v (i₁, j₁) (i₂, j₂) = 0 := by
  have hProdZero : ∀ k : Fin (N + 2), hatBasis v i₂ j₂ k = 0 ∨ hatBasis v i₁ j₁ k = 0 := fun k ↦ by
    by_cases hk1 : k = i₁.castSucc.succ
    · left; refine hatBasis_eq_zero_of_ne v i₂ j₂ fun hk2 ↦ by
        have := congr_arg Fin.val (hk1.symm.trans hk2)
        simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
    · exact Or.inr (hatBasis_eq_zero_of_ne v i₁ j₁ hk1)
  have hP0 : ∀ k, P' (y k) (hatBasis v i₂ j₂ k) (hatBasis v i₁ j₁ k) = 0 :=
    fun k ↦ by rcases hProdZero k with hk | hk <;> simp [hk]
  have hw0 : ∀ k, w' (y k) (hatBasis v i₂ j₂ k) (hatBasis v i₁ j₁ k) = 0 :=
    fun k ↦ by rcases hProdZero k with hk | hk <;> simp [hk]
  have hDiff0 : ∀ k : Fin (N + 1), (hatBasis v i₂ j₂ k.succ - hatBasis v i₂ j₂ k.castSucc = 0) ∨
      (hatBasis v i₁ j₁ k.succ - hatBasis v i₁ j₁ k.castSucc = 0) := fun k ↦ by
    by_cases hk1 : k.1 = i₁.1 ∨ k.1 = i₁.1 + 1
    · left; simp only [hatBasis_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | (exfalso; omega) | simp
    · right; simp only [hatBasis_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | (exfalso; omega) | simp
  rw [assembledGeodesicMatrix_apply, discreteGeodesicMatrixForm_def]; dsimp only
  simp only [hP0, hw0, sub_zero, smul_zero, inner_zero_right, map_zero, add_zero, zero_div,
    Finset.sum_const_zero, mul_zero, zero_add]
  rw [Finset.sum_eq_zero fun k _ ↦ by rcases hDiff0 k with hk | hk <;> simp [hk], mul_zero]

/-- Reconstructed nodal Newton direction `δy_k = ∑_{(i, j)} ξ_{(i, j)} φ_{(i, j)}(t_k)` from
basis coordinates `ξ : Fin N × Fin m → ℝ`. -/
noncomputable def discreteNewtonNodalDir {N m : ℕ} (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) : Fin (N + 2) → E :=
  fun k ↦ ∑ p : Fin N × Fin m, ξ p • hatBasis v p.1 p.2 k
theorem discreteNewtonNodalDir_def {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ) :
    discreteNewtonNodalDir v ξ = fun k ↦ ∑ p : Fin N × Fin m, ξ p • hatBasis v p.1 p.2 k := by rfl
@[simp, grind =] theorem discreteNewtonNodalDir_apply {N m : ℕ} (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (k : Fin (N + 2)) :
    discreteNewtonNodalDir v ξ k = ∑ p : Fin N × Fin m, ξ p • hatBasis v p.1 p.2 k := by rfl
theorem discreteNewtonNodalDir_zero {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ) :
    discreteNewtonNodalDir v ξ 0 = 0 := by simp
theorem discreteNewtonNodalDir_last {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ) :
    discreteNewtonNodalDir v ξ (Fin.last (N + 1)) = 0 := by simp

/-- At each interior node `i.castSucc.succ`, `discreteNewtonNodalDir v ξ` expands in `v i`. -/
theorem discreteNewtonNodalDir_succ {N m : ℕ} (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ)
    (i : Fin N) : discreteNewtonNodalDir v ξ i.castSucc.succ = ∑ j : Fin m, ξ (i, j) • v i j := by
  rw [discreteNewtonNodalDir_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : i.castSucc.succ ≠ i'.castSucc.succ := fun hEq ↦ hi' (Fin.ext (by
      have := congr_arg Fin.val hEq; simp only [Fin.val_succ, Fin.val_castSucc] at this; omega))
    rw [hatBasis_eq_zero_of_ne v i' j hne, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Piecewise-linear Newton direction curve `δγ(t) = ∑_{(i, j)} ξ_{(i, j)} φ_{(i, j)}(t)`. -/
noncomputable def discreteNewtonCurve {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (t : ℝ) : E :=
  ∑ p : Fin N × Fin m, ξ p • pwLinear h (hatBasis v p.1 p.2) t
theorem discreteNewtonCurve_def {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (t : ℝ) : discreteNewtonCurve h v ξ t =
      ∑ p : Fin N × Fin m, ξ p • pwLinear h (hatBasis v p.1 p.2) t := by rfl
@[simp, grind =] theorem discreteNewtonCurve_apply {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (t : ℝ) : discreteNewtonCurve h v ξ t =
      ∑ p : Fin N × Fin m, ξ p • pwLinear h (hatBasis v p.1 p.2) t := by rfl
/-- `discreteNewtonCurve h v ξ` equals the piecewise-linear interpolant of
`discreteNewtonNodalDir v ξ`. -/
theorem discreteNewtonCurve_eq_pwLinear {N m : ℕ} (h : ℝ) (v : Fin N → Fin m → E)
    (ξ : Fin N × Fin m → ℝ) (t : ℝ) :
    discreteNewtonCurve h v ξ t = pwLinear h (discreteNewtonNodalDir v ξ) t := by
  simp only [discreteNewtonCurve_apply, pwLinear_def, discreteNewtonNodalDir_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
/-- Matrix-vector action `(A *ᵥ ξ)_p` evaluates `discreteGeodesicMatrixForm` on
`discreteNewtonNodalDir v ξ` and `hatBasis v p.1 p.2`. -/
theorem mulVec_assembledGeodesicMatrix {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ)
    (p : Fin N × Fin m) : (assembledGeodesicMatrix h y w w' P' v).mulVec ξ p =
      discreteGeodesicMatrixForm h y w w' P' (discreteNewtonNodalDir v ξ) (hatBasis v p.1 p.2) := by
  rw [discreteNewtonNodalDir_def, discreteGeodesicMatrixForm_sum_left Finset.univ, Matrix.mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [assembledGeodesicMatrix_apply, mul_comm]
/-- Galerkin equivalence for the assembled discrete Newton system: `A *ᵥ ξ + b = 0` iff
the discrete linearized equation holds for all `discreteNewtonNodalDir v η`. -/
theorem assembledNewtonSystem_iff_variational {N m : ℕ} (h : ℝ) (y : Fin (N + 2) → E)
    (w : Fin (N + 2) → StrongDual ℝ E) (w' : E → E →L[ℝ] StrongDual ℝ E)
    (P' : E → E →L[ℝ] E →L[ℝ] E) (v : Fin N → Fin m → E) (ξ : Fin N × Fin m → ℝ) :
    (assembledGeodesicMatrix h y w w' P' v).mulVec ξ + assembledGeodesicRHS h y w v = 0 ↔
      ∀ η : Fin N × Fin m → ℝ, discreteGeodesicMatrixForm h y w w' P'
        (discreteNewtonNodalDir v ξ) (discreteNewtonNodalDir v η) +
          discreteGeodesicRHS h y w (discreteNewtonNodalDir v η) = 0 := by
  refine ⟨fun hSys η ↦ ?_, fun hVar ↦ ?_⟩
  · rw [discreteNewtonNodalDir_def v η, discreteGeodesicMatrixForm_sum_right Finset.univ,
      discreteGeodesicRHS_sum Finset.univ, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp := congr_fun hSys p
    simp only [Pi.add_apply, Pi.zero_apply, mulVec_assembledGeodesicMatrix,
      assembledGeodesicRHS_apply] at hp; rw [← mul_add, hp, mul_zero]
  · ext p; simp only [Pi.add_apply, Pi.zero_apply, mulVec_assembledGeodesicMatrix,
      assembledGeodesicRHS_apply]
    let η : Fin N × Fin m → ℝ := fun q ↦ if q = p then 1 else 0
    have hη : discreteNewtonNodalDir v η = hatBasis v p.1 p.2 := by
      ext k; simp [discreteNewtonNodalDir_apply, η]
    simpa [hη] using hVar η
end DiscretizedAssembly
/-! ### Discrete infinity norm over interior grid points -/
section DiscreteInfNormSection
/-- Discrete infinity norm `‖δγ‖_{γ, ∞} = max_{i} ‖δy_i‖` over `N > 0` interior grid points. -/
noncomputable def discreteInfNorm {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖δy i‖)
theorem discreteInfNorm_def {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) : discreteInfNorm δy = Finset.univ.sup' Finset.univ_nonempty (‖δy ·‖) := by rfl
theorem norm_le_discreteInfNorm {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) (i : Fin N) : ‖δy i‖ ≤ discreteInfNorm δy :=
  Finset.le_sup' (‖δy ·‖) (Finset.mem_univ i)
theorem discreteInfNorm_nonneg {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) : 0 ≤ discreteInfNorm δy :=
  (norm_nonneg (δy 0)).trans (norm_le_discreteInfNorm δy 0)
@[simp] theorem discreteInfNorm_le_iff {E : Type*} [NormedAddCommGroup E] {N : ℕ} [NeZero N]
    (δy : Fin N → E) {C : ℝ} : discreteInfNorm δy ≤ C ↔ ∀ i : Fin N, ‖δy i‖ ≤ C := by
  simp [discreteInfNorm_def]
/-- Evaluating `discreteInfNorm` on interior nodes of `pwLinear h δy`. -/
theorem discreteInfNorm_pwLinear_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {N : ℕ} [NeZero N] {h : ℝ} (hh : 0 < h) (δy : Fin (N + 2) → E) :
    discreteInfNorm (fun i : Fin N ↦ pwLinear h δy (((i : ℝ) + 1) * h)) =
      discreteInfNorm (fun i : Fin N ↦ δy i.castSucc.succ) := by
  congr 1; ext i; simpa [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] using
    pwLinear_node hh δy i.castSucc.succ
/-- Non-degenerate admissible curve witness on `S² ⊂ ℝ³` via `sphereNormRetraction`. -/
theorem isAdmissibleCurve_sphere_witness :
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    ∃ γ : H1Curve 1 3, h1CurveExtVal zero_lt_one γ 0 ≠ h1CurveExtVal zero_lt_one γ 1 ∧
      IsAdmissibleCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        zero_lt_one (sphereNormRetraction v 0) (sphereNormRetraction v w) γ := by
  intro v w; let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ sphereNormRetraction v (t • w)
  have hnz : ∀ t : ℝ, v + t • w ≠ 0 := fun t h ↦ by
    have h0 := congrArg (· 0) h; simp [v, w, PiLp.add_apply] at h0
  have hf : ContDiff ℝ 1 f := by
    simp only [f, sphereNormRetraction_apply]; refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
    have hadd : ContDiffAt ℝ 1 (fun s : ℝ ↦ v + s • w) t :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact ((hadd.norm ℝ (hnz t)).inv (norm_ne_zero_iff.mpr (hnz t))).smul hadd
  have hExt := fun t ht ↦ h1CurveExtVal_h1CurveOfContDiff zero_lt_one hf (t := t) ht
  refine ⟨h1CurveOfContDiff zero_lt_one hf, fun hEq ↦ ?_,
    by simpa [f] using hExt 0 ⟨le_rfl, zero_le_one⟩,
    by simpa [f] using hExt 1 ⟨zero_le_one, le_rfl⟩, fun t ht ↦ ?_⟩
  · have h1 := congrArg (· 1) hEq
    rw [hExt 0 ⟨le_rfl, zero_le_one⟩, hExt 1 ⟨zero_le_one, le_rfl⟩] at h1; simp only [f] at h1
    have hv_norm : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    rw [zero_smul, one_smul, sphereNormRetraction_zero hv_norm, sphereNormRetraction_apply,
      PiLp.smul_apply, smul_eq_mul, show v 1 = 0 from rfl,
      show (v + w) 1 = 1 from by simp [v, w, PiLp.add_apply], mul_one] at h1
    linarith [inv_pos.mpr (norm_pos_iff.mpr (by simpa using hnz 1))]
  · rw [hExt t ht, mem_sphere_zero_iff_norm]; simp only [f, sphereNormRetraction_apply, norm_smul,
      norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hnz t))]
end DiscreteInfNormSection
end Papers.arxiv_2507_13836
