module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changyou Wang, "A remark on isolated
   removable singularity of harmonic maps in dimension two", arXiv:2503.12804,
   https://arxiv.org/abs/2503.12804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PlanarPohozaev
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.TensionField
public import PaperLib.Geometry.Riemannian.SubmanifoldGeometry
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import TauCeti.Geometry.Euclidean.Volume.Polar
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Manifold.TubularNeighborhood.NormalFrame

/-!
# Planar Polar Calculus, Pohozaev Flux, and Extrinsic Harmonic Map Equations

Foundational geometric and analytic infrastructure under standard Lean axioms for Changyou Wang,
*"A remark on isolated removable singularity of harmonic maps in dimension two"*
(`arXiv:2503.12804`):

1. **Planar Euclidean-complex & polar geometry**: the linear isometry equivalence `planeToComplex`
   identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`, its Lebesgue measure preservation and ball /
   sphere image laws, the quarter-turn rotation `rot90`, polar coordinates `polarPoint`, and the
   unit radial vector field `unitRadial`.
2. **Directional derivatives, Hilbert-Schmidt gradient norm, circle integrals & Pohozaev flux**:
   `radialDeriv`, `angularDeriv`, `gradSq`, `gradNorm`, polar orthogonal decomposition of `gradSq`,
   operator-norm comparisons, the one-dimensional Hausdorff measure circle integration formula
   `setIntegral_sphere_eq_intervalIntegral_polarPoint`, the radial-angular flux `pohozaevFlux`,
   and the spherical mean `circleAverage`.
3. **Extrinsic & intrinsic harmonic map equation and smooth tubular extension**: the componentwise
   Laplacian `vecLaplacian`, the normal-valued extrinsic second fundamental form
   `extrinsicSecondFundForm` of an isometrically embedded compact boundaryless smooth Riemannian
   submanifold `N ↪ ℝ^L`, the intrinsic-extrinsic tension field and harmonic map equivalences, and
   the smooth tubular retraction and ambient bilinear extension
   `exists_smooth_retraction_and_ambientSecondFundForm`.

## Main declarations

* `Papers.«arxiv-2503.12804».planeToComplex`, `Papers.«arxiv-2503.12804».rot90`,
  `Papers.«arxiv-2503.12804».polarPoint`, `Papers.«arxiv-2503.12804».unitRadial`.
* `Papers.«arxiv-2503.12804».radialDeriv`, `Papers.«arxiv-2503.12804».angularDeriv`,
  `Papers.«arxiv-2503.12804».gradSq`, `Papers.«arxiv-2503.12804».gradNorm`,
  `Papers.«arxiv-2503.12804».gradSq_eq_radialDeriv_sq_add_angularDeriv_sq`.
* `Papers.«arxiv-2503.12804».setIntegral_sphere_eq_intervalIntegral_polarPoint`,
  `Papers.«arxiv-2503.12804».pohozaevFlux`,
  `Papers.«arxiv-2503.12804».pohozaevFlux_eq_intervalIntegral`,
  `Papers.«arxiv-2503.12804».circleAverage`,
  `Papers.«arxiv-2503.12804».circleAverage_eq_intervalAverage`.
* `Papers.«arxiv-2503.12804».vecLaplacian`,
  `Papers.«arxiv-2503.12804».extrinsicSecondFundForm`,
  `Papers.«arxiv-2503.12804».vecLaplacian_add_sum_extrinsicSecondFundForm_eq`,
  `Papers.«arxiv-2503.12804».isHarmonicMapAt_iff_extrinsic_pde`,
  `Papers.«arxiv-2503.12804».isHarmonicMapAt_iff_vecLaplacian_inner_mfderiv_eq_zero`,
  `Papers.«arxiv-2503.12804».exists_smooth_retraction_and_ambientSecondFundForm`.

## Source correspondence

* `main.tex`:
  * `\eqref{hm0}`: `vecLaplacian`, `extrinsicSecondFundForm`, `isHarmonicMapAt_iff_extrinsic_pde`,
    `isHarmonicMapAt_iff_vecLaplacian_inner_mfderiv_eq_zero`,
    `exists_smooth_retraction_and_ambientSecondFundForm`.
  * `\eqref{self-similar1}`, `\eqref{self-similar2}`: `gradSq`, `gradNorm`,
    `norm_fderiv_le_gradNorm`, `gradNorm_le_sqrt_two_mul_norm_fderiv`.
  * `\eqref{equal-dist0}`, `\eqref{equal-dist2}`, `\eqref{equal-dist3}`: `radialDeriv`,
    `angularDeriv`, `gradSq_eq_radialDeriv_sq_add_angularDeriv_sq`, `pohozaevFlux`,
    `pohozaevFlux_eq_intervalIntegral`, `sum_pohozaevBdryIntegrand_eq`.
  * Spherical averages `\fint_{\partial B_r(0)} u \, d\sigma`: `circleAverage`,
    `circleAverage_eq_intervalAverage`, `setIntegral_sphere_eq_intervalIntegral_polarPoint`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2503_12804

open Bundle Complex Filter Function InnerProductSpace Laplacian Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold Real Topology

/-! ### 1. Planar Euclidean-Complex and Polar Geometry -/

/-- The `ℝ`-linear isometry equivalence `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending
`x ↦ ⟨x 0, x 1⟩` with inverse `z ↦ !₂[z.re, z.im]`. -/
def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := ⟨x 0, x 1⟩
  invFun z := !₂[z.re, z.im]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv z := by cases z; rfl
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' c x := by apply Complex.ext <;> simp
  norm_map' x := by
    dsimp only
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [sq]

@[simp]
theorem planeToComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex x = ⟨x 0, x 1⟩ := rfl

@[simp]
theorem planeToComplex_symm_apply (z : ℂ) :
    planeToComplex.symm z = !₂[z.re, z.im] := rfl

/-- `planeToComplex` preserves two-dimensional Lebesgue measure. -/
theorem measurePreserving_planeToComplex :
    MeasurePreserving planeToComplex (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  planeToComplex.measurePreserving

/-- Pushforward of planar Lebesgue measure by `planeToComplex` is Lebesgue measure on `ℂ`. -/
@[simp]
theorem map_planeToComplex_volume :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).map planeToComplex = volume :=
  planeToComplex.measurePreserving.map_eq

/-- Pushforward of Lebesgue measure on `ℂ` by `planeToComplex.symm` is planar Lebesgue measure. -/
@[simp]
theorem map_planeToComplex_symm_volume :
    (volume : Measure ℂ).map planeToComplex.symm = volume :=
  planeToComplex.symm.measurePreserving.map_eq

/-- Image of a metric ball under `planeToComplex`. -/
theorem planeToComplex_image_ball (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    planeToComplex '' Metric.ball x r = Metric.ball (planeToComplex x) r :=
  planeToComplex.toIsometryEquiv.image_ball x r

/-- Image of a closed metric ball under `planeToComplex`. -/
theorem planeToComplex_image_closedBall (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    planeToComplex '' Metric.closedBall x r = Metric.closedBall (planeToComplex x) r :=
  planeToComplex.toIsometryEquiv.image_closedBall x r

/-- Image of a metric sphere under `planeToComplex`. -/
theorem planeToComplex_image_sphere (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    planeToComplex '' Metric.sphere x r = Metric.sphere (planeToComplex x) r :=
  planeToComplex.toIsometryEquiv.image_sphere x r

/-- Preimage of a metric ball under `planeToComplex`. -/
theorem planeToComplex_preimage_ball (z : ℂ) (r : ℝ) :
    planeToComplex ⁻¹' Metric.ball z r = Metric.ball (planeToComplex.symm z) r :=
  planeToComplex.toIsometryEquiv.preimage_ball z r

/-- Preimage of a closed metric ball under `planeToComplex`. -/
theorem planeToComplex_preimage_closedBall (z : ℂ) (r : ℝ) :
    planeToComplex ⁻¹' Metric.closedBall z r = Metric.closedBall (planeToComplex.symm z) r :=
  planeToComplex.toIsometryEquiv.preimage_closedBall z r

/-- Preimage of a metric sphere under `planeToComplex`. -/
theorem planeToComplex_preimage_sphere (z : ℂ) (r : ℝ) :
    planeToComplex ⁻¹' Metric.sphere z r = Metric.sphere (planeToComplex.symm z) r :=
  planeToComplex.toIsometryEquiv.preimage_sphere z r

/-- Counterclockwise quarter-turn rotation `x ↦ !₂[-x 1, x 0]` on `EuclideanSpace ℝ (Fin 2)`. -/
def rot90 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[-x 1, x 0]
  invFun x := !₂[x 1, -x 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    ring

@[simp]
theorem rot90_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rot90 x = !₂[-x 1, x 0] := rfl

@[simp]
theorem rot90_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rot90.symm x = !₂[x 1, -x 0] := rfl

/-- `rot90 x` is orthogonal to `x` at every planar vector `x`. -/
theorem inner_self_rot90 (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rot90 x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [rot90_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- `rot90` preserves the Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_rot90 (x : EuclideanSpace ℝ (Fin 2)) : ‖rot90 x‖ = ‖x‖ :=
  rot90.norm_map x

/-- Under `planeToComplex`, `rot90` corresponds to multiplication by `Complex.I`. -/
theorem planeToComplex_rot90 (x : EuclideanSpace ℝ (Fin 2)) :
    planeToComplex (rot90 x) = I * planeToComplex x := by
  apply Complex.ext <;> simp

/-- Planar polar coordinate map `(r, θ) ↦ !₂[r * cos θ, r * sin θ]`. -/
def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos θ, r * Real.sin θ]

/-- Unfolded formula for `polarPoint`. -/
theorem polarPoint_def (r θ : ℝ) :
    polarPoint r θ = !₂[r * Real.cos θ, r * Real.sin θ] := rfl

@[simp]
theorem polarPoint_zero_left (θ : ℝ) : polarPoint 0 θ = 0 := by
  ext i; fin_cases i <;> simp [polarPoint]

/-- Radial homogeneity `polarPoint r θ = r • polarPoint 1 θ`. -/
theorem polarPoint_eq_smul (r θ : ℝ) : polarPoint r θ = r • polarPoint 1 θ := by
  ext i; fin_cases i <;> simp [polarPoint]

/-- Continuity of `θ ↦ polarPoint r θ`. -/
theorem continuous_polarPoint (r : ℝ) : Continuous (polarPoint r) := by
  have hfun : polarPoint r = fun θ ↦
      (r * Real.cos θ) • EuclideanSpace.single 0 1 +
        (r * Real.sin θ) • EuclideanSpace.single 1 1 := by
    ext θ i; fin_cases i <;> simp [polarPoint]
  rw [hfun]
  exact ((continuous_const.mul Real.continuous_cos).smul continuous_const).add
    ((continuous_const.mul Real.continuous_sin).smul continuous_const)

/-- Under `planeToComplex`, `polarPoint r θ` equals `circleMap 0 r θ`. -/
theorem planeToComplex_polarPoint (r θ : ℝ) :
    planeToComplex (polarPoint r θ) = circleMap 0 r θ := by
  apply Complex.ext
  · simp [polarPoint, circleMap]
  · simp [polarPoint, circleMap]

/-- Euclidean norm of `polarPoint r θ` for arbitrary real `r`. -/
theorem norm_polarPoint_eq_abs (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  rw [← planeToComplex.norm_map, planeToComplex_polarPoint, norm_circleMap_zero]

/-- Euclidean norm of `polarPoint r θ` when `0 ≤ r`. -/
theorem norm_polarPoint {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarPoint r θ‖ = r := by
  rw [norm_polarPoint_eq_abs, abs_of_nonneg hr]

/-- For `0 ≤ r`, `polarPoint r θ` lies on the centered circle of radius `r`. -/
theorem polarPoint_mem_sphere {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    polarPoint r θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
  rw [mem_sphere_zero_iff_norm, norm_polarPoint hr]

/-- Angular derivative of `polarPoint r` at `θ` equals `rot90 (polarPoint r θ)`. -/
theorem hasDerivAt_polarPoint_theta (r θ : ℝ) :
    HasDerivAt (polarPoint r) (rot90 (polarPoint r θ)) θ := by
  have hfun : polarPoint r = fun t ↦
      (r * Real.cos t) • EuclideanSpace.single 0 1 +
        (r * Real.sin t) • EuclideanSpace.single 1 1 := by
    ext t i; fin_cases i <;> simp [polarPoint]
  rw [hfun]
  refine (((Real.hasDerivAt_cos θ).const_mul r).smul_const (EuclideanSpace.single 0 1) |>.add
    (((Real.hasDerivAt_sin θ).const_mul r).smul_const (EuclideanSpace.single 1 1))).congr_deriv ?_
  ext i; fin_cases i <;> simp

/-- Radial derivative of `ρ ↦ polarPoint ρ θ` at `r` equals `polarPoint 1 θ`. -/
theorem hasDerivAt_polarPoint_r (r θ : ℝ) :
    HasDerivAt (fun ρ ↦ polarPoint ρ θ) (polarPoint 1 θ) r := by
  have hfun : (fun ρ : ℝ ↦ polarPoint ρ θ) = fun ρ : ℝ ↦ ρ • polarPoint 1 θ :=
    funext fun ρ ↦ polarPoint_eq_smul ρ θ
  rw [hfun]
  simpa using (hasDerivAt_id r).smul_const (polarPoint 1 θ)

/-- Unit radial vector `‖x‖⁻¹ • x` on `EuclideanSpace ℝ (Fin 2)` (vanishing at the origin). -/
def unitRadial (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ‖x‖⁻¹ • x

/-- Unfolded formula for `unitRadial`. -/
theorem unitRadial_def (x : EuclideanSpace ℝ (Fin 2)) : unitRadial x = ‖x‖⁻¹ • x := rfl

@[simp]
theorem unitRadial_zero : unitRadial 0 = 0 := by
  simp [unitRadial]

/-- Rescaling `unitRadial x` by `‖x‖` recovers `x` for every `x : EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem norm_smul_unitRadial (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ • unitRadial x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x

/-- Away from the origin, `unitRadial x` has unit Euclidean norm. -/
theorem norm_unitRadial {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : ‖unitRadial x‖ = 1 := by
  rw [unitRadial_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- At `polarPoint r θ` with `0 < r`, the unit radial vector is `polarPoint 1 θ`. -/
theorem unitRadial_polarPoint {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    unitRadial (polarPoint r θ) = polarPoint 1 θ := by
  rw [unitRadial_def, norm_polarPoint hr.le, polarPoint_eq_smul, inv_smul_smul₀ hr.ne']

/-! ### 2. Derivatives, Gradient Norm, Circle Integrals, Pohozaev Flux, and Circle Average -/

section NormedTarget

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Radial directional derivative `∂U / ∂r (x) = DU(x)(x / |x|)` on `ℝ²`. -/
def radialDeriv (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : F :=
  fderiv ℝ U x (unitRadial x)

/-- Unfolded formula for `radialDeriv`. -/
theorem radialDeriv_def (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    radialDeriv U x = fderiv ℝ U x (unitRadial x) := rfl

/-- Scaling `radialDeriv U x` by `‖x‖` gives the Euler radial derivative `DU(x)(x)`. -/
theorem norm_smul_radialDeriv (U : EuclideanSpace ℝ (Fin 2) → F)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖x‖ • radialDeriv U x = fderiv ℝ U x x := by
  rw [radialDeriv_def, ← (fderiv ℝ U x).map_smul, unitRadial_def,
    smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

/-- Unconditional Euler scaling `‖x‖ • radialDeriv U x = DU(x)(x)` (including `x = 0`). -/
theorem norm_smul_radialDeriv_all (U : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ • radialDeriv U x = fderiv ℝ U x x := by
  rw [radialDeriv_def, ← (fderiv ℝ U x).map_smul, norm_smul_unitRadial]

/-- Radial chain rule along `ρ ↦ U (polarPoint ρ θ)` for `0 < r`. -/
theorem hasDerivAt_radial_polarPoint {U : EuclideanSpace ℝ (Fin 2) → F} {r : ℝ} (hr : 0 < r)
    (θ : ℝ) (hU : DifferentiableAt ℝ U (polarPoint r θ)) :
    HasDerivAt (fun ρ ↦ U (polarPoint ρ θ)) (radialDeriv U (polarPoint r θ)) r := by
  rw [radialDeriv_def, unitRadial_polarPoint hr θ]
  exact hU.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPoint_r r θ)

/-- Angular directional derivative `∂U / ∂θ (x) = DU(x)(rot90 x)` on `ℝ²`. -/
def angularDeriv (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : F :=
  fderiv ℝ U x (rot90 x)

/-- Unfolded formula for `angularDeriv`. -/
theorem angularDeriv_def (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    angularDeriv U x = fderiv ℝ U x (rot90 x) := rfl

/-- Angular chain rule along `t ↦ U (polarPoint r t)`. -/
theorem hasDerivAt_angular_polarPoint {U : EuclideanSpace ℝ (Fin 2) → F} (r θ : ℝ)
    (hU : DifferentiableAt ℝ U (polarPoint r θ)) :
    HasDerivAt (fun t ↦ U (polarPoint r t)) (angularDeriv U (polarPoint r θ)) θ :=
  hU.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarPoint_theta r θ)

/-- One-dimensional `deriv` of `t ↦ U (polarPoint r t)` equals `angularDeriv U (polarPoint r θ)`. -/
theorem deriv_polarPoint_eq_angularDeriv {U : EuclideanSpace ℝ (Fin 2) → F} (r θ : ℝ)
    (hU : DifferentiableAt ℝ U (polarPoint r θ)) :
    deriv (fun t ↦ U (polarPoint r t)) θ = angularDeriv U (polarPoint r θ) :=
  (hasDerivAt_angular_polarPoint r θ hU).deriv

/-- Squared Hilbert-Schmidt gradient norm `|∇U(x)|² = ∑_{i=0}^1 ‖∂_i U(x)‖²` on `ℝ²`. -/
def gradSq (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2

/-- Unfolded formula for `gradSq`. -/
theorem gradSq_def (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    gradSq U x = ∑ i : Fin 2, ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2 := rfl

/-- Explicit two-coordinate sum for `gradSq`. -/
theorem gradSq_eq_add (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    gradSq U x = ‖fderiv ℝ U x (EuclideanSpace.single 0 1)‖ ^ 2 +
      ‖fderiv ℝ U x (EuclideanSpace.single 1 1)‖ ^ 2 :=
  Fin.sum_univ_two _

/-- `gradSq U x` is always nonnegative. -/
theorem gradSq_nonneg (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ gradSq U x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Hilbert-Schmidt gradient norm `|∇U(x)| = √(gradSq U x)` on `ℝ²`. -/
def gradNorm (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (gradSq U x)

/-- Unfolded formula for `gradNorm`. -/
theorem gradNorm_def (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    gradNorm U x = Real.sqrt (gradSq U x) := rfl

/-- `gradNorm U x` is always nonnegative. -/
theorem gradNorm_nonneg (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ gradNorm U x :=
  Real.sqrt_nonneg _

/-- Squaring `gradNorm U x` recovers `gradSq U x`. -/
@[simp]
theorem sq_gradNorm (U : EuclideanSpace ℝ (Fin 2) → F) (x : EuclideanSpace ℝ (Fin 2)) :
    gradNorm U x ^ 2 = gradSq U x :=
  Real.sq_sqrt (gradSq_nonneg U x)

private lemma vec_eq_sum_single (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- Operator norm of `fderiv ℝ U x` is bounded above by the Hilbert-Schmidt norm `gradNorm U x`. -/
theorem norm_fderiv_le_gradNorm (U : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ U x‖ ≤ gradNorm U x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (gradNorm_nonneg U x) fun v ↦ ?_
  set L := fderiv ℝ U x
  set a := ‖L (EuclideanSpace.single 0 1)‖
  set b := ‖L (EuclideanSpace.single 1 1)‖
  have hv : L v = v 0 • L (EuclideanSpace.single 0 1) + v 1 • L (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [vec_eq_sum_single v]
    rw [map_add, map_smul, map_smul]
  have htri : ‖L v‖ ≤ |v 0| * a + |v 1| * b := by
    rw [hv]
    exact (norm_add_le _ _).trans (by simp [norm_smul, a, b])
  have hcs : (|v 0| * a + |v 1| * b) ^ 2 ≤ (v 0 ^ 2 + v 1 ^ 2) * (a ^ 2 + b ^ 2) := by
    have hsq := sq_nonneg (|v 0| * b - |v 1| * a)
    have h0 : |v 0| ^ 2 = v 0 ^ 2 := sq_abs (v 0)
    have h1 : |v 1| ^ 2 = v 1 ^ 2 := sq_abs (v 1)
    nlinarith
  have hvnorm : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  have hab : a ^ 2 + b ^ 2 = gradNorm U x ^ 2 := by
    rw [sq_gradNorm, gradSq_eq_add]
  have hsq_le : ‖L v‖ ^ 2 ≤ (gradNorm U x * ‖v‖) ^ 2 := by
    calc ‖L v‖ ^ 2 ≤ (|v 0| * a + |v 1| * b) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (v 0 ^ 2 + v 1 ^ 2) * (a ^ 2 + b ^ 2) := hcs
      _ = (gradNorm U x * ‖v‖) ^ 2 := by rw [hvnorm, hab]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (gradNorm_nonneg U x) (norm_nonneg v))).mp hsq_le

/-- `gradNorm U x` is at most `√2` times the operator norm `‖fderiv ℝ U x‖`. -/
theorem gradNorm_le_sqrt_two_mul_norm_fderiv (U : EuclideanSpace ℝ (Fin 2) → F)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradNorm U x ≤ Real.sqrt 2 * ‖fderiv ℝ U x‖ := by
  have hle (i : Fin 2) : ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ^ 2 ≤ ‖fderiv ℝ U x‖ ^ 2 := by
    have hnorm1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      rw [← EuclideanSpace.basisFun_apply]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one i
    have h1 : ‖fderiv ℝ U x (EuclideanSpace.single i 1)‖ ≤ ‖fderiv ℝ U x‖ := by
      simpa [hnorm1] using (fderiv ℝ U x).le_opNorm (EuclideanSpace.single i (1 : ℝ))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsum : gradSq U x ≤ (Real.sqrt 2 * ‖fderiv ℝ U x‖) ^ 2 := by
    rw [gradSq_eq_add, mul_pow, Real.sq_sqrt (by positivity)]
    linarith [hle 0, hle 1]
  rw [gradNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum⟩

end NormedTarget

section InnerProductTarget

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Polar orthogonal decomposition of `gradSq`: away from the origin,
`|∇U(x)|² = |∂U/∂r(x)|² + |∂U/∂θ(x)|² / |x|²`. -/
theorem gradSq_eq_radialDeriv_sq_add_angularDeriv_sq (U : EuclideanSpace ℝ (Fin 2) → F)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    gradSq U x = ‖radialDeriv U x‖ ^ 2 + ‖angularDeriv U x‖ ^ 2 / ‖x‖ ^ 2 := by
  set L := fderiv ℝ U x
  set a := L (EuclideanSpace.single 0 1)
  set b := L (EuclideanSpace.single 1 1)
  have hr0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hr2 : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  have hLx : L x = x 0 • a + x 1 • b := by
    conv_lhs => rw [vec_eq_sum_single x]
    rw [map_add, map_smul, map_smul]
  have hLrot : angularDeriv U x = (-x 1) • a + x 0 • b := by
    change L (rot90 x) = (-x 1) • a + x 0 • b
    conv_lhs => rw [vec_eq_sum_single (rot90 x)]
    rw [map_add, map_smul, map_smul]
    simp [a, b]
  have hrad : ‖radialDeriv U x‖ ^ 2 = ‖L x‖ ^ 2 / ‖x‖ ^ 2 := by
    rw [radialDeriv_def, unitRadial_def, map_smul, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_norm, mul_pow, inv_pow, div_eq_inv_mul]
  have hsum_sq : ‖L x‖ ^ 2 + ‖angularDeriv U x‖ ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    rw [hLx, hLrot, norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, abs_neg, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [hrad, ← add_div, hsum_sq, hr2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hr0), gradSq_eq_add]

end InnerProductTarget

/-! ### 3. Circle Surface-Measure Bridge, Pohozaev Flux, and Circle Average -/

private lemma arg_planeToComplex_polarPoint_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (planeToComplex (polarPoint 1 θ)).arg = θ := by
  have heq : planeToComplex (polarPoint 1 θ) = Complex.cos θ + Complex.sin θ * I := by
    apply Complex.ext
    · simp [polarPoint, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    · simp [polarPoint, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  rw [heq]
  exact Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩

private lemma injOn_polarPoint_one : Set.InjOn (polarPoint 1) (Set.Ioo (-Real.pi) Real.pi) :=
  fun _ h₁ _ h₂ h ↦ by
    rw [← arg_planeToComplex_polarPoint_one h₁, ← arg_planeToComplex_polarPoint_one h₂, h]

private lemma image_polarPoint_one_Ioo :
    polarPoint 1 '' Set.Ioo (-Real.pi) Real.pi =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 \ {!₂[-1, 0]} := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨polarPoint_mem_sphere zero_le_one θ, fun hneg ↦ ?_⟩
    have harg := arg_planeToComplex_polarPoint_one hθ
    have hneg_c : planeToComplex !₂[(-1 : ℝ), 0] = -1 := by apply Complex.ext <;> simp
    rw [hneg, hneg_c, Complex.arg_neg_one] at harg
    exact hθ.2.ne harg.symm
  · rintro ⟨hx_sph, hx_ne⟩
    set z := planeToComplex x
    have hz_norm' : ‖z‖ = 1 := by
      rw [planeToComplex.norm_map]; exact mem_sphere_zero_iff_norm.mp hx_sph
    have hz_ne : z ≠ -1 := fun h ↦ hx_ne <| planeToComplex.injective <| by
      change z = _
      rw [h]
      apply Complex.ext <;> simp
    have harg_lt : z.arg < Real.pi := by
      rw [Complex.arg_lt_pi_iff]
      by_contra! hbad
      apply hz_ne
      have hre_sq : z.re ^ 2 = 1 := by
        have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
          have h := congrArg (· ^ 2) hz_norm'
          rw [Complex.sq_norm, Complex.normSq_apply] at h
          linarith
        rw [hbad.2] at hsq; linarith
      have hre : z.re = -1 := by nlinarith [hbad.1]
      exact Complex.ext (by simp [hre]) (by simp [hbad.2])
    refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, harg_lt⟩, planeToComplex.injective ?_⟩
    have hcexp : circleMap 0 1 z.arg = z := by
      simpa [circleMap, hz_norm', mul_comm] using Complex.norm_mul_exp_arg_mul_I z
    rw [planeToComplex_polarPoint, hcexp]

private lemma fderiv_polarPoint_one_apply_one (θ : ℝ) :
    fderiv ℝ (polarPoint 1) θ 1 = rot90 (polarPoint 1 θ) := by
  have hd := DFunLike.congr_fun (hasDerivAt_polarPoint_theta 1 θ).hasFDerivAt.fderiv 1
  simpa using hd

private lemma normDet_fderiv_polarPoint_one (θ : ℝ) :
    (fderiv ℝ (polarPoint 1) θ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).normDet = 1 := by
  rw [LinearMap.normDet_eq_norm_apply_one]
  change ‖fderiv ℝ (polarPoint 1) θ 1‖ = 1
  rw [fderiv_polarPoint_one_apply_one, norm_rot90, norm_polarPoint zero_le_one]

private lemma injective_fderiv_polarPoint_one (θ : ℝ) :
    Function.Injective (fderiv ℝ (polarPoint 1) θ) := by
  intro a b hab
  have h1_ne : fderiv ℝ (polarPoint 1) θ 1 ≠ 0 := by
    rw [fderiv_polarPoint_one_apply_one]
    exact norm_ne_zero_iff.mp (by rw [norm_rot90, norm_polarPoint zero_le_one]; norm_num)
  have hsub : (a - b) • fderiv ℝ (polarPoint 1) θ 1 = 0 := by
    rw [← (fderiv ℝ (polarPoint 1) θ).map_smul, smul_eq_mul, mul_one, map_sub, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right h1_ne)

private lemma measurableEmbedding_polarPoint_one_subtype :
    MeasurableEmbedding
      (fun θ : Set.Ioo (-Real.pi) Real.pi ↦ polarPoint 1 (θ : ℝ)) := by
  let s₀ := Set.Ioo (-Real.pi) Real.pi
  let φ : s₀ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ polarPoint 1 (θ : ℝ)
  have hcont_φ : Continuous φ := (continuous_polarPoint 1).comp continuous_subtype_val
  have hinj_φ : Function.Injective φ :=
    fun a b hab ↦ Subtype.ext (injOn_polarPoint_one a.2 b.2 hab)
  have hind : Topology.IsInducing φ := by
    rw [Topology.isInducing_iff_nhds]
    intro θ
    refine le_antisymm (hcont_φ.tendsto θ).le_comap ?_
    have hslit : planeToComplex (φ θ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra! hbad
      have hsq : (planeToComplex (φ θ)).re ^ 2 + (planeToComplex (φ θ)).im ^ 2 = 1 := by
        have h := congrArg (· ^ 2)
          ((planeToComplex.norm_map (φ θ)).trans (norm_polarPoint zero_le_one θ.1))
        rw [Complex.sq_norm, Complex.normSq_apply] at h
        linarith
      have hre : (planeToComplex (φ θ)).re = -1 := by
        rw [hbad.2] at hsq
        nlinarith [hbad.1]
      have hneg1 : planeToComplex (φ θ) = -1 :=
        Complex.ext (by rw [hre]; simp) (by rw [hbad.2]; simp)
      have harg := arg_planeToComplex_polarPoint_one θ.2
      rw [hneg1, Complex.arg_neg_one] at harg
      exact θ.2.2.ne harg.symm
    have harg_cont : ContinuousAt (fun x ↦ (planeToComplex x).arg) (φ θ) :=
      (Complex.continuousAt_arg hslit).comp planeToComplex.continuous.continuousAt
    rw [nhds_subtype_eq_comap]
    have hcomp_id : Filter.comap φ (Filter.comap (fun x ↦ (planeToComplex x).arg)
        (𝓝 (planeToComplex (φ θ)).arg)) ≤ Filter.comap (Subtype.val : s₀ → ℝ) (𝓝 (θ : ℝ)) := by
      rw [Filter.comap_comap, arg_planeToComplex_polarPoint_one θ.2]
      have heq : ((fun x ↦ (planeToComplex x).arg) ∘ φ) = Subtype.val :=
        funext fun t ↦ arg_planeToComplex_polarPoint_one t.2
      rw [heq]
    exact (Filter.comap_mono harg_cont.tendsto.le_comap).trans hcomp_id
  have hemb : Topology.IsEmbedding φ := ⟨hind, hinj_φ⟩
  have hrange : MeasurableSet (Set.range φ) := by
    have hr_eq : Set.range φ = polarPoint 1 '' s₀ := by ext y; simp [φ, s₀]
    rw [hr_eq, image_polarPoint_one_Ioo]
    exact isClosed_sphere.measurableSet.diff (measurableSet_singleton _)
  exact hemb.measurableEmbedding hrange

/-- On the unit circle in `ℝ²`, `μHE[1]` coincides with the pushforward of Lebesgue measure on
`(-π, π)` under `polarPoint 1`. -/
theorem euclideanHausdorffMeasure_restrict_sphere_zero_one_eq_map_polarPoint :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (Metric.sphere 0 1) =
      (volume.restrict (Set.Ioo (-Real.pi) Real.pi)).map (polarPoint 1) := by
  let s₀ := Set.Ioo (-Real.pi) Real.pi
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  have hcont_polar : Continuous (polarPoint 1) := continuous_polarPoint 1
  have hp₀_null : (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) {p₀} = 0 := by
    have hp₀_img : polarPoint 1 '' ({Real.pi} : Set ℝ) = {p₀} := by
      rw [Set.image_singleton]
      apply congrArg singleton
      ext i; fin_cases i <;> simp [polarPoint, p₀]
    have harea0 := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
      (measurableSet_singleton Real.pi)
      (fun θ _ ↦ (hasDerivAt_polarPoint_theta 1 θ).differentiableAt)
      (fun θ _ ↦ injective_fderiv_polarPoint_one θ)
      (Set.injOn_singleton _ _)
    rw [Module.finrank_self, hp₀_img] at harea0
    rw [← harea0]
    simp [normDet_fderiv_polarPoint_one]
  ext E hE
  rw [Measure.restrict_apply hE, Measure.map_apply hcont_polar.measurable hE,
    Measure.restrict_apply (hE.preimage hcont_polar.measurable)]
  set t := polarPoint 1 ⁻¹' E ∩ s₀
  have ht_meas : MeasurableSet t :=
    (hE.preimage hcont_polar.measurable).inter measurableSet_Ioo
  have ht_sub : t ⊆ s₀ := Set.inter_subset_right
  have himg : polarPoint 1 '' t = (E ∩ Metric.sphere 0 1) \ {p₀} := by
    change polarPoint 1 '' (polarPoint 1 ⁻¹' E ∩ s₀) = _
    rw [Set.inter_comm (polarPoint 1 ⁻¹' E) s₀, Set.image_inter_preimage,
      image_polarPoint_one_Ioo]
    ext y; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, p₀]; tauto
  have hd : ∀ θ ∈ t, DifferentiableAt ℝ (polarPoint 1) θ :=
    fun θ _ ↦ (hasDerivAt_polarPoint_theta 1 θ).differentiableAt
  have hinj_d : ∀ θ ∈ t, Function.Injective (fderiv ℝ (polarPoint 1) θ) :=
    fun θ _ ↦ injective_fderiv_polarPoint_one θ
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    ht_meas hd hinj_d (injOn_polarPoint_one.mono ht_sub)
  rw [Module.finrank_self, himg] at harea
  have hlint : ∫⁻ θ in t, ENNReal.ofReal
      (fderiv ℝ (polarPoint 1) θ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).normDet = volume t := by
    simp_rw [normDet_fderiv_polarPoint_one, ENNReal.ofReal_one, setLIntegral_one]
  rw [← hlint, harea]
  exact (measure_sdiff_null hp₀_null).symm

section SphereIntegration

variable {F : Type*} [NormedAddCommGroup F]

/-- Integrability on `sphere 0 r` with respect to `μHE[1]` (`0 < r`) is equivalent to interval
integrability of `θ ↦ f (polarPoint r θ)` on `[-π, π]`. -/
theorem integrableOn_sphere_iff_intervalIntegrable_polarPoint {r : ℝ} (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin 2) → F} :
    IntegrableOn f (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r) μHE[1] ↔
      IntervalIntegrable (fun θ ↦ f (polarPoint r θ)) volume (-Real.pi) Real.pi := by
  rw [TauCeti.integrableOn_sphere_iff 1 0 hr, IntegrableOn,
    euclideanHausdorffMeasure_restrict_sphere_zero_one_eq_map_polarPoint]
  let s₀ := Set.Ioo (-Real.pi) Real.pi
  let φ : s₀ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ polarPoint 1 (θ : ℝ)
  have hmap : (volume.restrict s₀).map (polarPoint 1) =
      ((volume : Measure ℝ).comap (Subtype.val : s₀ → ℝ)).map φ := by
    conv_lhs => rw [show s₀ = Set.range (Subtype.val : s₀ → ℝ) from Subtype.range_coe.symm]
    rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioo).map_comap,
      Measure.map_map (continuous_polarPoint 1).measurable measurable_subtype_coe]
    rfl
  rw [hmap, measurableEmbedding_polarPoint_one_subtype.integrable_map_iff,
    show ((fun u ↦ f (0 + r • u)) ∘ φ) =
      ((fun u ↦ f (0 + r • u)) ∘ polarPoint 1) ∘ (Subtype.val : s₀ → ℝ) from rfl,
    ← (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff,
    (MeasurableEmbedding.subtype_coe measurableSet_Ioo).map_comap,
    Subtype.range_coe,
    intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [Real.pi_pos])]
  simp only [IntegrableOn, Function.comp_def, zero_add, ← polarPoint_eq_smul]

variable [NormedSpace ℝ F]

/-- **Circle surface-measure integration formula**: for `0 < r` and any `f : ℝ² → F`,
`∫_{∂B_r(0)} f dμHE[1] = r • ∫_{-π}^π f(polarPoint r θ) dθ`. -/
theorem setIntegral_sphere_eq_intervalIntegral_polarPoint {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin 2) → F) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, f x ∂μHE[1] =
      r • ∫ θ in -Real.pi..Real.pi, f (polarPoint r θ) := by
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one 1 0 hr f, pow_one]
  congr 1
  change ∫ u, f (0 + r • u) ∂((μHE[1] : Measure _).restrict (Metric.sphere 0 1)) = _
  rw [euclideanHausdorffMeasure_restrict_sphere_zero_one_eq_map_polarPoint]
  let s₀ := Set.Ioo (-Real.pi) Real.pi
  let φ : s₀ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ polarPoint 1 (θ : ℝ)
  have hmap : (volume.restrict s₀).map (polarPoint 1) =
      ((volume : Measure ℝ).comap (Subtype.val : s₀ → ℝ)).map φ := by
    conv_lhs => rw [show s₀ = Set.range (Subtype.val : s₀ → ℝ) from Subtype.range_coe.symm]
    rw [← (MeasurableEmbedding.subtype_coe measurableSet_Ioo).map_comap,
      Measure.map_map (continuous_polarPoint 1).measurable measurable_subtype_coe]
    rfl
  rw [hmap, measurableEmbedding_polarPoint_one_subtype.integral_map,
    integral_subtype_comap measurableSet_Ioo (fun θ ↦ f (0 + r • polarPoint 1 θ)),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
  rw [zero_add, ← polarPoint_eq_smul]

/-- Pohozaev radial-angular flux
`φ(r) = r ∫_{∂B_r(0)} (|∂U/∂r|² - |∂U/∂θ|² / r²) dμHE[1]`. -/
def pohozaevFlux (U : EuclideanSpace ℝ (Fin 2) → F) (r : ℝ) : ℝ :=
  r * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
    (‖radialDeriv U x‖ ^ 2 - ‖angularDeriv U x‖ ^ 2 / r ^ 2) ∂μHE[1]

/-- Unfolded formula for `pohozaevFlux`. -/
theorem pohozaevFlux_def (U : EuclideanSpace ℝ (Fin 2) → F) (r : ℝ) :
    pohozaevFlux U r =
      r * ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r,
        (‖radialDeriv U x‖ ^ 2 - ‖angularDeriv U x‖ ^ 2 / r ^ 2) ∂μHE[1] := rfl

/-- Polar interval-integral representation of `pohozaevFlux` for `0 < r`. -/
theorem pohozaevFlux_eq_intervalIntegral (U : EuclideanSpace ℝ (Fin 2) → F) {r : ℝ}
    (hr : 0 < r) :
    pohozaevFlux U r = r ^ 2 * ∫ θ in -Real.pi..Real.pi,
      (‖radialDeriv U (polarPoint r θ)‖ ^ 2 - ‖angularDeriv U (polarPoint r θ)‖ ^ 2 / r ^ 2) := by
  rw [pohozaevFlux_def, setIntegral_sphere_eq_intervalIntegral_polarPoint hr, smul_eq_mul,
    ← mul_assoc, sq]

/-- Spherical mean `(2π r)⁻¹ • ∫_{∂B_r(0)} U dμHE[1]` on the circle of radius `r`. -/
def circleAverage (U : EuclideanSpace ℝ (Fin 2) → F) (r : ℝ) : F :=
  (2 * Real.pi * r)⁻¹ • ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, U x ∂μHE[1]

/-- Unfolded formula for `circleAverage`. -/
theorem circleAverage_def (U : EuclideanSpace ℝ (Fin 2) → F) (r : ℝ) :
    circleAverage U r =
      (2 * Real.pi * r)⁻¹ • ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r, U x ∂μHE[1] :=
  rfl

/-- For `0 < r`, `circleAverage U r` equals the interval average
`⨍ θ in -π..π, U (polarPoint r θ)`. -/
theorem circleAverage_eq_intervalAverage (U : EuclideanSpace ℝ (Fin 2) → F) {r : ℝ}
    (hr : 0 < r) :
    circleAverage U r = ⨍ θ in -Real.pi..Real.pi, U (polarPoint r θ) := by
  rw [circleAverage_def, setIntegral_sphere_eq_intervalIntegral_polarPoint hr,
    interval_average_eq, show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_smul]
  congr 1
  field_simp [Real.pi_pos.ne', hr.ne']

end SphereIntegration

/-- Coordinate sum of `TauCeti.PDE.pohozaevBdryIntegrand` equals the polar integrand of
`pohozaevFlux` for `U : ℝ² → ℝ^L` and `0 < r`. -/
theorem sum_pohozaevBdryIntegrand_eq {L : ℕ}
    (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hU : DifferentiableAt ℝ U (polarPoint r θ)) :
    (∑ ℓ : Fin L, TauCeti.PDE.pohozaevBdryIntegrand 0
        (fun z ↦ U (planeToComplex.symm z) ℓ) (fun z ↦ U (planeToComplex.symm z) ℓ) r θ) =
      r ^ 2 * (‖radialDeriv U (polarPoint r θ)‖ ^ 2 -
        ‖angularDeriv U (polarPoint r θ)‖ ^ 2 / r ^ 2) := by
  set x := polarPoint r θ
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_polarPoint hr.le]; exact hr.ne')
  have hζ : circleMap 0 r θ = planeToComplex x := (planeToComplex_polarPoint r θ).symm
  have hfderiv_coord (ℓ : Fin L) (w : ℂ) :
      fderiv ℝ (fun z ↦ U (planeToComplex.symm z) ℓ) (planeToComplex x) w =
        (fderiv ℝ U x (planeToComplex.symm w)) ℓ := by
    have hU' : HasFDerivAt U (fderiv ℝ U x) (planeToComplex.symm (planeToComplex x)) := by
      rw [planeToComplex.symm_apply_apply]; exact hU.hasFDerivAt
    have h1 := (EuclideanSpace.proj ℓ).hasFDerivAt.comp
      (planeToComplex.symm (planeToComplex x)) hU'
    have h2 := h1.comp (planeToComplex x)
      planeToComplex.symm.toContinuousLinearMap.hasFDerivAt
    exact (DFunLike.congr_fun h2.fderiv w).trans (by simp)
  have he0 : planeToComplex.symm 1 = EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp
  have he1 : planeToComplex.symm I = EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have hsum : (∑ ℓ : Fin L, TauCeti.PDE.pohozaevBdryIntegrand 0
        (fun z ↦ U (planeToComplex.symm z) ℓ) (fun z ↦ U (planeToComplex.symm z) ℓ) r θ) =
      2 * ‖fderiv ℝ U x x‖ ^ 2 - r ^ 2 * gradSq U x := by
    simp only [TauCeti.PDE.pohozaevBdryIntegrand_def, hζ, hfderiv_coord,
      planeToComplex.symm_apply_apply, he0, he1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hnorm_rad :
        (∑ ℓ : Fin L, fderiv ℝ U x x ℓ * fderiv ℝ U x x ℓ) = ‖fderiv ℝ U x x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [sq]
    have hnorm_grad : (∑ ℓ : Fin L, (fderiv ℝ U x (EuclideanSpace.single 0 1) ℓ *
          fderiv ℝ U x (EuclideanSpace.single 0 1) ℓ +
        fderiv ℝ U x (EuclideanSpace.single 1 1) ℓ *
          fderiv ℝ U x (EuclideanSpace.single 1 1) ℓ)) = gradSq U x := by
      rw [Finset.sum_add_distrib, gradSq_eq_add, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp [sq]
    have h2mul : (∑ ℓ : Fin L, 2 * fderiv ℝ U x x ℓ * fderiv ℝ U x x ℓ) =
        2 * ∑ ℓ : Fin L, fderiv ℝ U x x ℓ * fderiv ℝ U x x ℓ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2mul, hnorm_rad, hnorm_grad]
  have hrad_x : ‖fderiv ℝ U x x‖ ^ 2 = r ^ 2 * ‖radialDeriv U x‖ ^ 2 := by
    rw [← norm_smul_radialDeriv U hx0, norm_smul, Real.norm_eq_abs, abs_norm,
      norm_polarPoint hr.le, mul_pow]
  have hgrad := gradSq_eq_radialDeriv_sq_add_angularDeriv_sq U hx0
  rw [norm_polarPoint hr.le] at hgrad
  rw [hsum, hrad_x, hgrad]
  ring

/-! ### 4. Extrinsic & Intrinsic Harmonic Map Equation and Smooth Tubular Extension -/

/-- Componentwise planar Laplacian `(vecLaplacian U x) ℓ = Δ (fun y ↦ U y ℓ) x` for
`U : ℝ² → ℝ^L`. -/
def vecLaplacian {L : ℕ} (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 fun ℓ : Fin L ↦ Δ (fun y ↦ U y ℓ) x

/-- Unfolded formula for `vecLaplacian`. -/
theorem vecLaplacian_def {L : ℕ} (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin 2)) :
    vecLaplacian U x = WithLp.toLp 2 fun ℓ : Fin L ↦ Δ (fun y ↦ U y ℓ) x := rfl

@[simp]
theorem vecLaplacian_apply {L : ℕ} (U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin 2)) (ℓ : Fin L) :
    vecLaplacian U x ℓ = Δ (fun y ↦ U y ℓ) x := rfl

/-- For `U` of class `C²` at `x`, `vecLaplacian U x` equals the vector-valued Laplacian `Δ U x`. -/
theorem vecLaplacian_eq_laplacian {L : ℕ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)} {x : EuclideanSpace ℝ (Fin 2)}
    (hU : ContDiffAt ℝ 2 U x) :
    vecLaplacian U x = Δ U x := by
  ext ℓ
  rw [vecLaplacian_apply]
  exact hU.laplacian_CLM_comp_left (l := EuclideanSpace.proj ℓ)

/-- Second Fréchet derivative trace expansion of `vecLaplacian U x` when `U` is `C²` at `x`. -/
theorem vecLaplacian_eq_sum_fderiv_fderiv {L : ℕ}
    {U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin L)} {x : EuclideanSpace ℝ (Fin 2)}
    (hU : ContDiffAt ℝ 2 U x) :
    vecLaplacian U x = ∑ i : Fin 2,
      fderiv ℝ (fderiv ℝ U) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [vecLaplacian_eq_laplacian hU]
  have h := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis U
    (EuclideanSpace.basisFun (Fin 2) ℝ)) x
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

section ExtrinsicHarmonicMaps

variable {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] (I_N : ModelWithCorners ℝ E_N H_N)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

/-- Extrinsic normal-valued second fundamental form `A = -II_ι` of `ι : N → ℝ^L`, matching the
sign convention `Δ(ι ∘ u) + ∑_i A(u x)(∂_i u, ∂_i u) = dι(τ(u))`. -/
def extrinsicSecondFundForm {L : ℕ} (ι : N → EuclideanSpace ℝ (Fin L)) (y : N)
    (v w : TangentSpace I_N y) : EuclideanSpace ℝ (Fin L) :=
  -NormedSpace.fromTangentSpace (ι y)
    (TauCeti.Manifold.manifoldSecondFundamentalForm I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y v w)

variable {I_N}

/-- Unfolded formula for `extrinsicSecondFundForm`. -/
theorem extrinsicSecondFundForm_def {L : ℕ} (ι : N → EuclideanSpace ℝ (Fin L)) (y : N)
    (v w : TangentSpace I_N y) :
    extrinsicSecondFundForm I_N ι y v w =
      -NormedSpace.fromTangentSpace (ι y)
        (TauCeti.Manifold.manifoldSecondFundamentalForm I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L))
          ι y v w) := rfl

/-- `extrinsicSecondFundForm` is orthogonal to every tangent pushforward `dι_y(z)`. -/
@[simp]
theorem inner_extrinsicSecondFundForm_mfderiv_eq_zero {L : ℕ} (ι : N → EuclideanSpace ℝ (Fin L))
    (y : N) (v w z : TangentSpace I_N y) :
    ⟪extrinsicSecondFundForm I_N ι y v w,
      NormedSpace.fromTangentSpace (ι y)
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y z)⟫_ℝ = 0 := by
  rw [extrinsicSecondFundForm_def, inner_neg_left, neg_eq_zero,
    ← TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  exact TauCeti.Manifold.inner_manifoldSecondFundamentalForm_mfderiv_eq_zero ι y v w z

/-- `extrinsicSecondFundForm` lies in `TauCeti.normalSubspace I_N ι y`. -/
theorem extrinsicSecondFundForm_mem_normalSubspace {L : ℕ} (ι : N → EuclideanSpace ℝ (Fin L))
    (y : N) (v w : TangentSpace I_N y) :
    extrinsicSecondFundForm I_N ι y v w ∈ TauCeti.normalSubspace I_N ι y := by
  rw [TauCeti.mem_normalSubspace_iff]
  intro z
  exact inner_extrinsicSecondFundForm_mfderiv_eq_zero ι y v w (z : TangentSpace I_N y)

section BoundarylessTarget

variable [I_N.Boundaryless]

private lemma hessian_innerSL_euclideanSpace_eq_zero {L : ℕ} (e y : EuclideanSpace ℝ (Fin L))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) y) :
    TauCeti.Manifold.hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) (innerSL ℝ e) y v w = 0 := by
  have hgrad : DifferentiableAt ℝ (gradient (innerSL ℝ e : EuclideanSpace ℝ (Fin L) → ℝ)) y := by
    rw [show gradient (innerSL ℝ e : EuclideanSpace ℝ (Fin L) → ℝ) = fun _ ↦ e from
      funext fun _ ↦ ((hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)).2
        (innerSL ℝ e).hasFDerivAt).gradient]
    exact differentiableAt_const e
  rw [TauCeti.Manifold.hessian_eq_iteratedFDeriv_model_space hgrad, iteratedFDeriv_two_apply,
    show fderiv ℝ (innerSL ℝ e : EuclideanSpace ℝ (Fin L) → ℝ) = fun _ ↦ innerSL ℝ e from
      funext fun _ ↦ (innerSL ℝ e).fderiv, fderiv_const_apply, zero_apply, zero_apply]

private lemma mgradient_innerSL_euclideanSpace {L : ℕ} (e y : EuclideanSpace ℝ (Fin L)) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) (innerSL ℝ e) y =
      (NormedSpace.fromTangentSpace y).symm e := by
  rw [TauCeti.Manifold.mgradient_eq_gradient]
  have hgrad : gradient (innerSL ℝ e : EuclideanSpace ℝ (Fin L) → ℝ) y = e :=
    ((hasGradientAt_iff_hasFDerivAt (𝕜 := ℝ)).2 (innerSL ℝ e).hasFDerivAt).gradient
  rw [hgrad]
  rfl

/-- **Intrinsic-extrinsic tension field decomposition**: for an isometric embedding
`ι : N → ℝ^L` and a map `u : ℝ² → N` that is `C²` at `x`,
`vecLaplacian (ι ∘ u) x + ∑_i A(u x)(∂_i u, ∂_i u) = dι_{u x}(τ(u)(x))`. -/
theorem vecLaplacian_add_sum_extrinsicSecondFundForm_eq {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {u : EuclideanSpace ℝ (Fin 2) → N} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u x) :
    vecLaplacian (ι ∘ u) x +
        ∑ i : Fin 2, extrinsicSecondFundForm I_N ι (u x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1)) =
      NormedSpace.fromTangentSpace (ι (u x))
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι (u x)
          (TauCeti.Manifold.tensionField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x)) := by
  let _ : T2Space N := hι.isEmbedding.t2Space
  let _ : IsManifold I_N 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun y : N ↦ TangentSpace I_N y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let e_tan : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (NormedSpace.fromTangentSpace x).toLinearEquiv.isometryOfInner
      TauCeti.Manifold.inner_tangentSpace_vectorSpace
  let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).map e_tan.symm
  have hb (i : Fin 2) : b i =
      (EuclideanSpace.single i 1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) := by
    apply (NormedSpace.fromTangentSpace x).injective
    change (NormedSpace.fromTangentSpace x) (e_tan.toLinearEquiv.symm
      (EuclideanSpace.basisFun (Fin 2) ℝ i)) = EuclideanSpace.single i 1
    rw [show e_tan.toLinearEquiv = (NormedSpace.fromTangentSpace x).toLinearEquiv from
      LinearEquiv.isometryOfInner_toLinearEquiv _ _,
      LinearEquiv.coe_symm_mk]
    simp [NormedSpace.fromTangentSpace, EuclideanSpace.basisFun_apply]
  ext ℓ
  set eℓ : EuclideanSpace ℝ (Fin L) := EuclideanSpace.single ℓ 1
  let fℓ : N → ℝ := (innerSL ℝ eℓ) ∘ ι
  have hι2 : ContMDiffAt I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) 2 ι (u x) :=
    (hι.contMDiff.of_le (by simp)) (u x)
  have hfℓ : ContMDiffAt I_N 𝓘(ℝ) 2 fℓ (u x) :=
    ((innerSL ℝ eℓ).contMDiff (n := 2)).contMDiffAt.comp (u x) hι2
  have hchain := TauCeti.Manifold.laplaceBeltrami_comp_manifold hu hfℓ b
  have hU_cd : ContDiffAt ℝ 2 (ι ∘ u) x := contMDiffAt_iff_contDiffAt.mp (hι2.comp x hu)
  have hfℓ_u_cd : ContDiffAt ℝ 2 (fℓ ∘ u) x :=
    (innerSL ℝ eℓ).contDiff.contDiffAt.comp x hU_cd
  have hLB : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fℓ ∘ u) x =
      vecLaplacian (ι ∘ u) x ℓ := by
    have hgrad_eq : gradient (fℓ ∘ u) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ∘ fderiv ℝ (fℓ ∘ u) :=
      funext fun y ↦ rfl
    have hgrad_diff : DifferentiableAt ℝ (gradient (fℓ ∘ u)) x := by
      rw [hgrad_eq]
      exact (InnerProductSpace.toDual ℝ _).symm.differentiableAt.comp x
        ((hfℓ_u_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient hgrad_diff]
    have hcoord : fℓ ∘ u = fun y ↦ (ι ∘ u) y ℓ := by
      ext y; simp [fℓ, eℓ, PiLp.inner_apply]
    rw [hcoord, vecLaplacian_apply]
  have htau : inner ℝ (TauCeti.Manifold.mgradient I_N fℓ (u x))
        (TauCeti.Manifold.tensionField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) =
      (NormedSpace.fromTangentSpace (ι (u x))
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι (u x)
          (TauCeti.Manifold.tensionField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x))) ℓ := by
    rw [TauCeti.Manifold.inner_mgradient, show fℓ = (innerSL ℝ eℓ) ∘ ι from rfl,
      mvfderiv_comp_apply (u x) (((innerSL ℝ eℓ).contMDiff (n := 1)).contMDiffAt.mdifferentiableAt
        one_ne_zero) (hι2.mdifferentiableAt (by norm_num)),
      mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, (innerSL ℝ eℓ).fderiv]
    simp [eℓ, PiLp.inner_apply]
  have hhess (i : Fin 2) :
      TauCeti.Manifold.hessian I_N fℓ (u x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (b i))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (b i)) =
      -(extrinsicSecondFundForm I_N ι (u x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))) ℓ := by
    rw [hb i]
    have hp := TauCeti.Manifold.hessian_comp_isIsometricImmersion
      (hι.isIsometricImmersion.of_le (by simp))
      ((innerSL ℝ eℓ).contMDiff (n := 2)).contMDiffAt
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))
    change TauCeti.Manifold.hessian I_N ((innerSL ℝ eℓ) ∘ ι) (u x) _ _ = _
    rw [hp, hessian_innerSL_euclideanSpace_eq_zero, zero_add, mgradient_innerSL_euclideanSpace,
      TauCeti.Manifold.inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply,
      extrinsicSecondFundForm_def]
    simp [eℓ, PiLp.inner_apply]
  rw [hLB, htau] at hchain
  simp only [hhess, Finset.sum_neg_distrib, Fin.sum_univ_two] at hchain
  simp only [Fin.sum_univ_two, PiLp.add_apply]
  linarith

/-- Pairing `vecLaplacian (ι ∘ u) x` against any pushed-forward tangent vector `dι(w)` recovers
the Riemannian inner product `⟪τ(u)(x), w⟫`. -/
theorem inner_vecLaplacian_mfderiv_eq_inner_tensionField {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {u : EuclideanSpace ℝ (Fin 2) → N} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u x)
    (w : TangentSpace I_N (u x)) :
    ⟪vecLaplacian (ι ∘ u) x,
      NormedSpace.fromTangentSpace (ι (u x))
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι (u x) w)⟫_ℝ =
      inner ℝ (TauCeti.Manifold.tensionField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x) w := by
  have heq : vecLaplacian (ι ∘ u) x =
      NormedSpace.fromTangentSpace (ι (u x))
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι (u x)
          (TauCeti.Manifold.tensionField 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x)) -
      ∑ i : Fin 2, extrinsicSecondFundForm I_N ι (u x)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1)) :=
    eq_sub_of_add_eq (vecLaplacian_add_sum_extrinsicSecondFundForm_eq hι hu)
  rw [heq, inner_sub_left, sum_inner,
    ← TauCeti.Manifold.inner_tangentSpace_vectorSpace, hι.inner_mfderiv]
  simp only [inner_extrinsicSecondFundForm_mfderiv_eq_zero, Finset.sum_const_zero, sub_zero]

/-- **Intrinsic-extrinsic harmonic map PDE equivalence**: a `C²` map `u : ℝ² → N` at `x` is
harmonic at `x` if and only if `Δ(ι ∘ u)(x) + ∑_i A(u x)(∂_i u, ∂_i u) = 0`. -/
theorem isHarmonicMapAt_iff_extrinsic_pde {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {u : EuclideanSpace ℝ (Fin 2) → N} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u x) :
    TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x ↔
      vecLaplacian (ι ∘ u) x +
        ∑ i : Fin 2, extrinsicSecondFundForm I_N ι (u x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1)) = 0 := by
  rw [TauCeti.Manifold.isHarmonicMapAt_iff, vecLaplacian_add_sum_extrinsicSecondFundForm_eq hι hu]
  refine ⟨fun ⟨_, hτ⟩ ↦ by rw [hτ, map_zero, map_zero], fun h0 ↦ ⟨hu, ?_⟩⟩
  apply hι.isIsometricImmersion.mfderiv_injective (u x)
  rw [map_zero]
  exact (NormedSpace.fromTangentSpace (ι (u x))).injective (by rw [h0, map_zero])

/-- **Normal-orthogonality characterization of harmonic maps**: a `C²` map `u : ℝ² → N` at `x` is
harmonic at `x` iff `vecLaplacian (ι ∘ u) x` is orthogonal to `dι_{u x}(T_{u x} N)`. -/
theorem isHarmonicMapAt_iff_vecLaplacian_inner_mfderiv_eq_zero {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {u : EuclideanSpace ℝ (Fin 2) → N} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u x) :
    TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x ↔
      ∀ w : TangentSpace I_N (u x),
        ⟪vecLaplacian (ι ∘ u) x,
          NormedSpace.fromTangentSpace (ι (u x))
            (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι (u x) w)⟫_ℝ = 0 := by
  rw [TauCeti.Manifold.isHarmonicMapAt_iff]
  simp_rw [inner_vecLaplacian_mfderiv_eq_inner_tensionField hι hu]
  refine ⟨fun ⟨_, hτ⟩ w ↦ by rw [hτ, inner_zero_left], fun h ↦ ⟨hu, ?_⟩⟩
  exact inner_self_eq_zero.mp (h _)

/-- Equivalent `TauCeti.normalSubspace` formulation of harmonicity at `x`. -/
theorem isHarmonicMapAt_iff_vecLaplacian_mem_normalSubspace {L : ℕ}
    {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι)
    {u : EuclideanSpace ℝ (Fin 2) → N} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u x) :
    TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x ↔
      vecLaplacian (ι ∘ u) x ∈ TauCeti.normalSubspace I_N ι (u x) := by
  rw [isHarmonicMapAt_iff_vecLaplacian_inner_mfderiv_eq_zero hι hu, TauCeti.mem_normalSubspace_iff]
  rfl

/-- **Smooth tubular retraction and ambient second fundamental form extension**: for a nonempty
compact boundaryless smooth Riemannian manifold `(N, I_N)` isometrically embedded in `ℝ^L` via `ι`,
there exist an open tubular neighborhood `W ⊇ range ι`, a smooth retraction `π_N : W → N`, a
smooth ambient bilinear field `A_amb` on `W`, and a uniform constant `C_A ≥ 0` bounding
`‖A_amb (ι y)‖` on `N`, such that `A_amb` extends `extrinsicSecondFundForm` along `dι`, and every
harmonic map `u : ℝ² → N` at `x` satisfies the ambient PDE
`vecLaplacian (ι ∘ u) x + ∑_i A_amb (ι (u x)) (∂_i (ι ∘ u) x) (∂_i (ι ∘ u) x) = 0` (which
characterizes `IsHarmonicMapAt` among maps `C²` at `x`). -/
theorem exists_smooth_retraction_and_ambientSecondFundForm [CompactSpace N] [Nonempty N]
    {L : ℕ} {ι : N → EuclideanSpace ℝ (Fin L)}
    (hι : TauCeti.IsIsometricEmbedding I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ∞ ι) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin L))) (π_N : EuclideanSpace ℝ (Fin L) → N)
      (A_amb : EuclideanSpace ℝ (Fin L) →
        (EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L)))
      (C_A : ℝ),
      IsOpen W ∧ Set.range ι ⊆ W ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) I_N ∞ π_N W ∧
      (∀ y : N, π_N (ι y) = y) ∧
      ContDiffOn ℝ ∞ A_amb W ∧
      0 ≤ C_A ∧ (∀ y : N, ‖A_amb (ι y)‖ ≤ C_A) ∧
      (∀ (y : N) (v w : TangentSpace I_N y),
        A_amb (ι y)
          (NormedSpace.fromTangentSpace (ι y) (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y v))
          (NormedSpace.fromTangentSpace (ι y) (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y w)) =
        extrinsicSecondFundForm I_N ι y v w) ∧
      (∀ (u : EuclideanSpace ℝ (Fin 2) → N) (x : EuclideanSpace ℝ (Fin 2)),
        TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x →
          vecLaplacian (ι ∘ u) x +
            ∑ i : Fin 2, A_amb (ι (u x))
              (fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1))
              (fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1)) = 0) ∧
      (∀ (u : EuclideanSpace ℝ (Fin 2) → N) (x : EuclideanSpace ℝ (Fin 2)),
        ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u x →
          (TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x ↔
            vecLaplacian (ι ∘ u) x +
              ∑ i : Fin 2, A_amb (ι (u x))
                (fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1))
                (fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1)) = 0)) := by
  obtain ⟨W, hW_open, hW_range, -, π_N, hπ_smooth, hπ_retr⟩ :=
    TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction
      (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding ι hι.isSmoothEmbedding)
      isOpen_univ (Set.subset_univ _)
  simp only [TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding,
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply] at hW_range hπ_retr
  let ρ : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) := ι ∘ π_N
  have hρ_smooth : ContDiffOn ℝ ∞ ρ W :=
    contMDiffOn_iff_contDiffOn.mp (hι.contMDiff.comp_contMDiffOn hπ_smooth)
  have hD2ρ_smooth : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ ρ)) W :=
    (hρ_smooth.fderiv_of_isOpen hW_open (m := ∞) (by simp)).fderiv_of_isOpen hW_open
      (m := ∞) (by simp)
  let _ : IsManifold I_N ((∞ : WithTop ℕ∞) + 1) N := by
    simpa using (inferInstance : IsManifold I_N ∞ N)
  have hι_succ : ContMDiff I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ((∞ : WithTop ℕ∞) + 1) ι := by
    simpa using hι.contMDiff
  have hP_N : ContMDiff I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L)) ∞
      (fun y : N ↦ (TauCeti.normalSubspace I_N ι y).starProjection) :=
    TauCeti.contMDiff_normalSubspace_starProjection hι_succ
      hι.isIsometricImmersion.mfderiv_injective
  have hP_W : ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin L) ↦
        (TauCeti.normalSubspace I_N ι (π_N z)).starProjection) W :=
    contMDiffOn_iff_contDiffOn.mp (hP_N.comp_contMDiffOn hπ_smooth)
  let compL_V := ContinuousLinearMap.compL ℝ
    (EuclideanSpace ℝ (Fin L)) (EuclideanSpace ℝ (Fin L)) (EuclideanSpace ℝ (Fin L))
  let A_amb : EuclideanSpace ℝ (Fin L) →
      (EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L) →L[ℝ] EuclideanSpace ℝ (Fin L)) :=
    fun z ↦ -((compL_V ((TauCeti.normalSubspace I_N ι (π_N z)).starProjection)).comp
      (fderiv ℝ (fderiv ℝ ρ) z))
  have hA_smooth : ContDiffOn ℝ ∞ A_amb W :=
    ((compL_V.contDiff.comp_contDiffOn hP_W).clm_comp hD2ρ_smooth).neg
  have hA_cont_N : Continuous (fun y : N ↦ ‖A_amb (ι y)‖) :=
    continuous_norm.comp (hA_smooth.continuousOn.comp_continuous hι.contMDiff.continuous
      fun y ↦ hW_range (Set.mem_range_self y))
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hA_cont_N.continuousOn
  set C_A : ℝ := ‖A_amb (ι y₀)‖
  have hP_dρ_at (y : N) (w : EuclideanSpace ℝ (Fin L)) :
      (TauCeti.normalSubspace I_N ι y).starProjection (fderiv ℝ ρ (ι y) w) = 0 := by
    have hW_nhds : W ∈ 𝓝 (ι y) := hW_open.mem_nhds (hW_range (Set.mem_range_self y))
    have hπ_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) I_N ∞ π_N (ι y) :=
      hπ_smooth.contMDiffAt hW_nhds
    let w_tan : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) (ι y) := w
    have hcomp : fderiv ℝ ρ (ι y) w =
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι (π_N (ι y)))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) I_N π_N (ι y) w_tan) := by
      have hm := mfderiv_comp_apply (ι y)
        (hι.contMDiff (π_N (ι y)) |>.mdifferentiableAt (by simp))
        (hπ_at.mdifferentiableAt (by simp)) w_tan
      rwa [mfderiv_eq_fderiv] at hm
    rw [hcomp, hπ_retr y]
    exact Submodule.starProjection_orthogonal_apply_eq_zero
      (LinearMap.mem_range_self
        (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y :
          E_N →L[ℝ] EuclideanSpace ℝ (Fin L)).toLinearMap _)
  have hA_ext (y : N) (v w : TangentSpace I_N y) :
      A_amb (ι y)
        (NormedSpace.fromTangentSpace (ι y) (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y v))
        (NormedSpace.fromTangentSpace (ι y) (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y w)) =
      extrinsicSecondFundForm I_N ι y v w := by
    let _ : T2Space N := hι.isEmbedding.t2Space
    let _ : IsManifold I_N 2 N := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsManifold I_N (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
    let _ : IsContMDiffRiemannianBundle I_N 1 E_N (fun z : N ↦ TangentSpace I_N z) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hW_nhds : W ∈ 𝓝 (ι y) := hW_open.mem_nhds (hW_range (Set.mem_range_self y))
    have hρ_cd : ContDiffAt ℝ 2 ρ (ι y) := (hρ_smooth.contDiffAt hW_nhds).of_le (by simp)
    have hρ_ι : ρ ∘ ι = ι := funext fun z ↦ congrArg ι (hπ_retr z)
    set W_vf : (z : N) → TangentSpace I_N z := FiberBundle.extend E_N w
    have hW_vf : MDiffAt (T% W_vf) y := FiberBundle.mdifferentiableAt_extend I_N E_N w
    let ψ : N → EuclideanSpace ℝ (Fin L) := fun z ↦ mvfderiv I_N ι z (W_vf z)
    have hψ_diff : MDiffAt ψ y :=
      TauCeti.mdifferentiableAt_mvfderiv_apply ((hι.contMDiff.of_le (m := 2) (by simp)) y)
        (by simp) hW_vf
    have hev : (fun z ↦ fderiv ℝ ρ (ι z) (ψ z)) =ᶠ[𝓝 y] ψ := by
      filter_upwards [hι.contMDiff.continuous.continuousAt.eventually hW_nhds] with z hzW
      have hzρ : DifferentiableAt ℝ ρ (ι z) :=
        (hρ_smooth.contDiffAt (hW_open.mem_nhds hzW)).differentiableAt (by simp)
      have hcomp := mvfderiv_comp_apply z hzρ.mdifferentiableAt
        ((hι.contMDiff z).mdifferentiableAt (by simp)) (W_vf z)
      rw [hρ_ι] at hcomp
      rw [mvfderiv_eq_fderiv] at hcomp
      exact hcomp.symm
    have heq_deriv : mvfderiv I_N ψ y v =
        fderiv ℝ (fderiv ℝ ρ) (ι y)
          (NormedSpace.fromTangentSpace (ι y)
            (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y v)) (ψ y) +
        fderiv ℝ ρ (ι y) (mvfderiv I_N ψ y v) := by
      let φ_c := extChartAt I_N y
      set u_v : E_N := tangentSpaceCastModel I_N y v
      have hψ_chart : mvfderiv I_N ψ y v = fderiv ℝ (ψ ∘ φ_c.symm) (φ_c y) u_v := by
        have hm := hψ_diff.tangentSpaceCastModel_mfderiv_apply v
        rw [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.id_comp] at hm
        exact hm
      have hι_chart : NormedSpace.fromTangentSpace (ι y)
            (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y v) =
          fderiv ℝ (ι ∘ φ_c.symm) (φ_c y) u_v := by
        have hm :=
          ((hι.contMDiff y).mdifferentiableAt (by simp)).tangentSpaceCastModel_mfderiv_apply v
        rw [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
          Function.id_comp] at hm
        exact hm
      have hψ_da : DifferentiableAt ℝ (ψ ∘ φ_c.symm) (φ_c y) :=
        hψ_diff.differentiableAt_comp_extChartAt_symm
      have hι_da : DifferentiableAt ℝ (ι ∘ φ_c.symm) (φ_c y) :=
        ((hι.contMDiff y).mdifferentiableAt (by simp)).differentiableAt_comp_extChartAt_symm
      have hφ_ey : φ_c.symm (φ_c y) = y := φ_c.left_inv (mem_extChartAt_source y)
      have hev_c : (fun q ↦ fderiv ℝ ρ (ι (φ_c.symm q)) (ψ (φ_c.symm q))) =ᶠ[𝓝 (φ_c y)]
          ψ ∘ φ_c.symm := by
        have hcont_symm : ContinuousAt φ_c.symm (φ_c y) :=
          ((contMDiffOn_extChartAt_symm (I := I_N) (n := ∞) y).contMDiffAt
            ((isOpen_extChartAt_target y).mem_nhds (mem_extChartAt_target y))).continuousAt
        have hev' : ∀ᶠ q in 𝓝 (φ_c y),
            fderiv ℝ ρ (ι (φ_c.symm q)) (ψ (φ_c.symm q)) = ψ (φ_c.symm q) :=
          hcont_symm.eventually (hφ_ey.symm ▸ hev)
        exact hev'
      have hρ_cd' : ContDiffAt ℝ 2 ρ (ι (φ_c.symm (φ_c y))) := by
        rwa [hφ_ey]
      have hg₁ : HasFDerivAt (fun q ↦ fderiv ℝ ρ (ι (φ_c.symm q)))
          ((fderiv ℝ (fderiv ℝ ρ) (ι (φ_c.symm (φ_c y)))).comp
            (fderiv ℝ (ι ∘ φ_c.symm) (φ_c y))) (φ_c y) :=
        ((hρ_cd'.fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt.comp (φ_c y) hι_da.hasFDerivAt
      have huniq := DFunLike.congr_fun
        (hψ_da.hasFDerivAt.unique
          ((hg₁.clm_apply hψ_da.hasFDerivAt).congr_of_eventuallyEq hev_c.symm)) u_v
      simp only [add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply, Function.comp_apply] at huniq
      rw [hφ_ey] at huniq
      rw [hψ_chart, hι_chart]
      exact huniq.trans (add_comm _ _)
    have hP_psi : (TauCeti.normalSubspace I_N ι y).starProjection (mvfderiv I_N ψ y v) =
        -A_amb (ι y)
          (NormedSpace.fromTangentSpace (ι y) (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y v))
          (NormedSpace.fromTangentSpace (ι y)
            (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y w)) := by
      have hψy : ψ y =
          NormedSpace.fromTangentSpace (ι y)
            (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y w) := by
        simp [ψ, W_vf, mvfderiv]
      rw [heq_deriv, map_add, hP_dρ_at, add_zero, hψy]
      simp [A_amb, compL_V, hπ_retr y]
    have hgauss : mvfderiv I_N ψ y v =
        NormedSpace.fromTangentSpace (ι y) (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y
          (CovariantDerivative.leviCivitaConnection I_N N W_vf y v)) -
        extrinsicSecondFundForm I_N ι y v w := by
      have hsingle_inner (z : EuclideanSpace ℝ (Fin L)) (ℓ : Fin L) :
          ⟪EuclideanSpace.single ℓ 1, z⟫_ℝ = z ℓ := by
        rw [← EuclideanSpace.basisFun_apply]
        simpa [EuclideanSpace.basisFun_repr] using
          ((EuclideanSpace.basisFun (Fin L) ℝ).repr_apply_apply z ℓ).symm
      ext ℓ
      set eℓ : EuclideanSpace ℝ (Fin L) := EuclideanSpace.single ℓ 1
      have hcoord : (innerSL ℝ eℓ) ∘ ψ = fun z ↦ mvfderiv I_N ((innerSL ℝ eℓ) ∘ ι) z (W_vf z) := by
        ext z
        rw [Function.comp_apply, mvfderiv_comp_apply z
          (((innerSL ℝ eℓ).contMDiff (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
          ((hι.contMDiff z).mdifferentiableAt (by simp)),
          mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, (innerSL ℝ eℓ).fderiv]
        rfl
      have hlhs : (mvfderiv I_N ψ y v) ℓ =
          mvfderiv I_N (fun z ↦ mvfderiv I_N ((innerSL ℝ eℓ) ∘ ι) z (W_vf z)) y v := by
        have hm := (innerSL ℝ eℓ).mvfderiv_comp_apply hψ_diff v
        rw [hcoord, innerSL_apply_apply, hsingle_inner] at hm
        exact hm.symm
      have hfℓ2 : ContMDiffAt I_N 𝓘(ℝ) 2 ((innerSL ℝ eℓ) ∘ ι) y :=
        ((innerSL ℝ eℓ).contMDiff (n := 2)).contMDiffAt.comp y
          ((hι.contMDiff.of_le (by simp)) y)
      have hhess1 := TauCeti.Manifold.hessian_apply_eq_mvfderiv_sub y hfℓ2
        (FiberBundle.extend E_N v) W_vf hW_vf
      have hWy : W_vf y = w := FiberBundle.extend_apply_self E_N w
      rw [FiberBundle.extend_apply_self, hWy] at hhess1
      have hhess2 := TauCeti.Manifold.hessian_comp_isIsometricImmersion
        (hι.isIsometricImmersion.of_le (by simp))
        ((innerSL ℝ eℓ).contMDiff (n := 2)).contMDiffAt v w
      change TauCeti.Manifold.hessian I_N ((innerSL ℝ eℓ) ∘ ι) y v w = _ at hhess2
      rw [hessian_innerSL_euclideanSpace_eq_zero, zero_add, mgradient_innerSL_euclideanSpace,
        TauCeti.Manifold.inner_tangentSpace_vectorSpace, ContinuousLinearEquiv.apply_symm_apply]
        at hhess2
      have hconn_coord : mvfderiv I_N ((innerSL ℝ eℓ) ∘ ι) y
          (CovariantDerivative.leviCivitaConnection I_N N W_vf y v) =
          (NormedSpace.fromTangentSpace (ι y) (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y
            (CovariantDerivative.leviCivitaConnection I_N N W_vf y v))) ℓ := by
        rw [mvfderiv_comp_apply y
          (((innerSL ℝ eℓ).contMDiff (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
          ((hι.contMDiff y).mdifferentiableAt (by simp)),
          mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, (innerSL ℝ eℓ).fderiv,
          innerSL_apply_apply, hsingle_inner]
        rfl
      have hII_coord : ⟪eℓ, NormedSpace.fromTangentSpace (ι y)
          (TauCeti.Manifold.manifoldSecondFundamentalForm I_N
            𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y v w)⟫_ℝ =
          -(extrinsicSecondFundForm I_N ι y v w) ℓ := by
        rw [extrinsicSecondFundForm_def, hsingle_inner]
        simp
      rw [hhess1, hconn_coord, hII_coord] at hhess2
      rw [hlhs, PiLp.sub_apply]
      linarith
    have hP_tan (z : TangentSpace I_N y) :
        (TauCeti.normalSubspace I_N ι y).starProjection
          (NormedSpace.fromTangentSpace (ι y)
            (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y z)) = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero
        (LinearMap.mem_range_self
          (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι y :
            E_N →L[ℝ] EuclideanSpace ℝ (Fin L)).toLinearMap z)
    have hP_gauss : (TauCeti.normalSubspace I_N ι y).starProjection (mvfderiv I_N ψ y v) =
        -extrinsicSecondFundForm I_N ι y v w := by
      rw [hgauss, map_sub, hP_tan, zero_sub, Submodule.starProjection_eq_self_iff.mpr
        (extrinsicSecondFundForm_mem_normalSubspace ι y v w)]
    exact neg_injective (hP_psi.symm.trans hP_gauss)
  have hpde_iff (u : EuclideanSpace ℝ (Fin 2) → N) (x : EuclideanSpace ℝ (Fin 2))
      (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N 2 u x) :
      TauCeti.Manifold.IsHarmonicMapAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x ↔
        vecLaplacian (ι ∘ u) x +
          ∑ i : Fin 2, A_amb (ι (u x))
            (fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1))
            (fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1)) = 0 := by
    rw [isHarmonicMapAt_iff_extrinsic_pde hι hu]
    have hsum_eq : (∑ i : Fin 2, A_amb (ι (u x))
          (fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1))
          (fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1))) =
        ∑ i : Fin 2, extrinsicSecondFundForm I_N ι (u x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdf : fderiv ℝ (ι ∘ u) x (EuclideanSpace.single i 1) =
          NormedSpace.fromTangentSpace (ι (u x))
            (mfderiv I_N 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) ι (u x)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I_N u x (EuclideanSpace.single i 1))) := by
        have hm := mvfderiv_comp_apply x
          ((hι.contMDiff (u x)).mdifferentiableAt (by simp))
          (hu.mdifferentiableAt (by norm_num))
          (EuclideanSpace.single i 1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x)
        rw [mvfderiv_eq_fderiv] at hm
        exact hm
      rw [hdf, hA_ext]
    rw [hsum_eq]
  refine ⟨W, π_N, A_amb, C_A, hW_open, hW_range, hπ_smooth, hπ_retr, hA_smooth,
    norm_nonneg _, fun y ↦ hy₀ (Set.mem_univ y), hA_ext,
    fun u x hh ↦ (hpde_iff u x (TauCeti.Manifold.isHarmonicMapAt_iff.mp hh).1).mp hh,
    hpde_iff⟩

end BoundarylessTarget

end ExtrinsicHarmonicMaps

end Papers.arxiv_2503_12804

end
