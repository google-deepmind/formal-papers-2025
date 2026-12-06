module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NumberOperator
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Continuum Landau Field Theory, Gauging, and Effective Maxwell/BF Actions

Continuum geometric and field-theoretic constructions of Kiyoharu Kawana's *Landau theory for
lattice higher gauge theory and Kramers-Wannier duality* (`arXiv:2507.06555v1`), built on
`TauCeti`'s smooth differential forms, Hodge star, codifferential, and smooth singular Stokes.

## Main declarations

- `tangentFrame`, `inducedMetric`, `inducedVolumeDensity`, `nambuBracket`,
  `inducedVolumeIntegral_reparam`, `normalizedVolumeTensor_reparam_pos`: induced metric,
  Nambu bracket, and reparametrization invariance (Section 3.2).
- `maxwellAction`, `maxwellAction_nonneg`, `maxwellAction_add_mextDeriv`,
  `maxwellAction_add_closed`, `closed_hodgeStar_iff_codifferential_eq_zero`,
  `maxwellAction_sub_smul`: $p$-form Maxwell action, conserved currents, and shifts (Sec. 3.2,
  App. A).
- `bfPairing`, `bfAction`, `bfPairing_add_mextDeriv_left`, `bfPairing_add_mextDeriv_right`,
  `stuckelbergField`, `lagrangeMultiplierAction`, `exp_lagrangeMultiplierAction_shift`: BF
  theory, Stückelberg gauging, and quantized shifts (Section 5.2, Appendix A).
- `chainAreaDeriv`, `covChainAreaDeriv`, `wilsonConeFactor`, `projectedFieldDeriv`,
  `isotropicPlaneKinetic_eq`, `pointwiseMaxwellKinetic_integral`: area derivatives, covariant
  derivative, Wilson cone, and isotropic frame averaging (Section 3.2, 5.2, Appendix B).
- `massDimField`, `massDimQuartic`, `upperCriticalDim`, `hausdorff_random_surface_scaling`:
  scaling dimensions, $D_H = 2(p + 1)$, and $D_c = 4(p + 1)$ (Section 3.3).
-/

public section
noncomputable section

open Bundle MeasureTheory Set TauCeti
open scoped Bundle ContDiff Manifold Matrix RealInnerProductSpace

namespace Papers.arxiv_2507_06555

section InducedVolumeAndNambu

section TangentAndMetric
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Tangent pushforward frame `∂_i X(ξ) = mfderiv X ξ (e_i)` for `X : (Fin p → ℝ) → M`. -/
def tangentFrame (I : ModelWithCorners ℝ E H) {p : ℕ} (X : (Fin p → ℝ) → M) (ξ : Fin p → ℝ)
    (i : Fin p) : TangentSpace I (X ξ) := mfderiv 𝓘(ℝ, Fin p → ℝ) I X ξ (Pi.single i 1)
lemma tangentFrame_def {I : ModelWithCorners ℝ E H} {p : ℕ} (X : (Fin p → ℝ) → M)
    (ξ : Fin p → ℝ) : tangentFrame I X ξ =
      fun i ↦ mfderiv 𝓘(ℝ, Fin p → ℝ) I X ξ (Pi.single i 1) := by rfl
@[simp] lemma tangentFrame_apply {I : ModelWithCorners ℝ E H} {p : ℕ} (X : (Fin p → ℝ) → M)
    (ξ : Fin p → ℝ) (i : Fin p) :
    tangentFrame I X ξ i = mfderiv 𝓘(ℝ, Fin p → ℝ) I X ξ (Pi.single i 1) := by rfl

/-- Induced metric matrix `h_{ij}(ξ) = g(∂_i X(ξ), ∂_j X(ξ))` on a parametrized `p`-surface. -/
def inducedMetric (I : ModelWithCorners ℝ E H) [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {p : ℕ} (X : (Fin p → ℝ) → M) (ξ : Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner (X ξ)
    (tangentFrame I X ξ i) (tangentFrame I X ξ j)
lemma inducedMetric_def {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ} (X : (Fin p → ℝ) → M)
    (ξ : Fin p → ℝ) : inducedMetric I X ξ = Matrix.of fun i j ↦
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner (X ξ)
        (tangentFrame I X ξ i) (tangentFrame I X ξ j) := by rfl
@[simp] lemma inducedMetric_apply {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ} (X : (Fin p → ℝ) → M)
    (ξ : Fin p → ℝ) (i j : Fin p) : inducedMetric I X ξ i j =
      (RiemannianBundle.g (E := fun x : M ↦ TangentSpace I x)).inner (X ξ)
        (tangentFrame I X ξ i) (tangentFrame I X ξ j) := by rfl

/-- The induced metric Gram matrix is positive semidefinite. -/
theorem inducedMetric_posSemidef {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (X : (Fin p → ℝ) → M) (ξ : Fin p → ℝ) : (inducedMetric I X ξ).PosSemidef := by
  have h : inducedMetric I X ξ = Matrix.gram ℝ (tangentFrame I X ξ) := by
    rw [inducedMetric_def]; rfl
  rw [h]; exact Matrix.posSemidef_gram ℝ (tangentFrame I X ξ)

/-- The induced metric determinant satisfies `h(ξ) ≥ 0`. -/
theorem inducedMetric_det_nonneg {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (X : (Fin p → ℝ) → M) (ξ : Fin p → ℝ) : 0 ≤ (inducedMetric I X ξ).det :=
  (inducedMetric_posSemidef X ξ).det_nonneg

/-- Induced Riemannian volume density `√(det h(ξ))` of a parametrized `p`-surface. -/
def inducedVolumeDensity (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (X : (Fin p → ℝ) → M) (ξ : Fin p → ℝ) : ℝ := Real.sqrt (inducedMetric I X ξ).det
lemma inducedVolumeDensity_def {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (X : (Fin p → ℝ) → M) (ξ : Fin p → ℝ) :
    inducedVolumeDensity I X ξ = Real.sqrt (inducedMetric I X ξ).det := by rfl
@[simp] theorem inducedVolumeDensity_nonneg {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (X : (Fin p → ℝ) → M) (ξ : Fin p → ℝ) : 0 ≤ inducedVolumeDensity I X ξ := by
  rw [inducedVolumeDensity_def]; exact Real.sqrt_nonneg _
@[simp] theorem inducedVolumeDensity_sq {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ} (X : (Fin p → ℝ) → M)
    (ξ : Fin p → ℝ) : inducedVolumeDensity I X ξ ^ 2 = (inducedMetric I X ξ).det :=
  Real.sq_sqrt (inducedMetric_det_nonneg X ξ)
end TangentAndMetric

/-- Jacobian matrix `(J_φ)_{k,i} = ∂φ^k / ∂ζ^i` of a parameter reparametrization `φ`. -/
def reparamJacobian {p : ℕ} (φ : (Fin p → ℝ) → (Fin p → ℝ)) (ζ : Fin p → ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin p)) (Pi.basisFun ℝ (Fin p))
    (fderiv ℝ φ ζ : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ))
lemma reparamJacobian_def {p : ℕ} (φ : (Fin p → ℝ) → (Fin p → ℝ)) (ζ : Fin p → ℝ) :
    reparamJacobian φ ζ = LinearMap.toMatrix (Pi.basisFun ℝ (Fin p)) (Pi.basisFun ℝ (Fin p))
      (fderiv ℝ φ ζ : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ)) := by rfl
@[simp] lemma reparamJacobian_apply {p : ℕ} (φ : (Fin p → ℝ) → (Fin p → ℝ)) (ζ : Fin p → ℝ)
    (k i : Fin p) : reparamJacobian φ ζ k i = fderiv ℝ φ ζ (Pi.single i 1) k := by
  rw [reparamJacobian_def, LinearMap.toMatrix_apply]; simp [Pi.basisFun_apply]
lemma reparamJacobian_det_eq {p : ℕ} (φ : (Fin p → ℝ) → (Fin p → ℝ)) (ζ : Fin p → ℝ) :
    (reparamJacobian φ ζ).det = (fderiv ℝ φ ζ).det := by
  rw [reparamJacobian_def, LinearMap.det_toMatrix]

section Reparametrization
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private lemma tangentFrame_comp {p : ℕ} (X : (Fin p → ℝ) → M)
    {φ : (Fin p → ℝ) → (Fin p → ℝ)} {ζ : Fin p → ℝ}
    (hX : MDifferentiableAt 𝓘(ℝ, Fin p → ℝ) I X (φ ζ)) (hφ : DifferentiableAt ℝ φ ζ)
    (i : Fin p) : tangentFrame I (X ∘ φ) ζ i =
      ∑ k : Fin p, reparamJacobian φ ζ k i • tangentFrame I X (φ ζ) k := by
  have hcomp := mfderiv_comp ζ (I := 𝓘(ℝ, Fin p → ℝ)) (I' := 𝓘(ℝ, Fin p → ℝ)) (I'' := I)
    hX hφ.mdifferentiableAt
  rw [tangentFrame_apply, hcomp]
  have harg : mfderiv 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ) φ ζ (Pi.single i 1) =
      ∑ k : Fin p, reparamJacobian φ ζ k i •
        (Pi.single k (1 : ℝ) : TangentSpace 𝓘(ℝ, Fin p → ℝ) (φ ζ)) := by
    rw [mfderiv_eq_fderiv]; erw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe]
    erw [NormedSpace.fromTangentSpace_apply (𝕜 := ℝ) (E := Fin p → ℝ) ζ
      (Pi.single i 1 : TangentSpace 𝓘(ℝ, Fin p → ℝ) ζ)]
    refine funext fun m ↦ ?_; simp [reparamJacobian_apply, Pi.single_apply]
  change (mfderiv 𝓘(ℝ, Fin p → ℝ) I X (φ ζ))
      (mfderiv 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ) φ ζ (Pi.single i 1)) = _
  rw [harg]; erw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    erw [ContinuousLinearMap.map_smul]; rw [tangentFrame_apply]

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Reparametrization transformation of the induced metric: `h'(ζ) = Jᵀ h(φ(ζ)) J`. -/
theorem inducedMetric_reparam {p : ℕ} (X : (Fin p → ℝ) → M)
    {φ : (Fin p → ℝ) → (Fin p → ℝ)} {ζ : Fin p → ℝ}
    (hX : MDifferentiableAt 𝓘(ℝ, Fin p → ℝ) I X (φ ζ)) (hφ : DifferentiableAt ℝ φ ζ) :
    inducedMetric I (X ∘ φ) ζ =
      (reparamJacobian φ ζ)ᵀ * inducedMetric I X (φ ζ) * reparamJacobian φ ζ := by
  ext i j; rw [inducedMetric_apply, tangentFrame_comp X hX hφ i, tangentFrame_comp X hX hφ j]
  simp only [Function.comp_apply, map_sum, sum_apply, ContinuousLinearMap.map_smul, smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, inducedMetric_apply,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Reparametrization transformation of `det h`: `det h'(ζ) = (det J)^2 det h(φ(ζ))`. -/
theorem inducedMetric_det_reparam {p : ℕ} (X : (Fin p → ℝ) → M)
    {φ : (Fin p → ℝ) → (Fin p → ℝ)} {ζ : Fin p → ℝ}
    (hX : MDifferentiableAt 𝓘(ℝ, Fin p → ℝ) I X (φ ζ)) (hφ : DifferentiableAt ℝ φ ζ) :
    (inducedMetric I (X ∘ φ) ζ).det =
      (reparamJacobian φ ζ).det ^ 2 * (inducedMetric I X (φ ζ)).det := by
  rw [inducedMetric_reparam X hX hφ, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring

/-- Reparametrization transformation of the volume density:
`√(det h'(ζ)) = |det J| √(det h(φ(ζ)))`. -/
theorem inducedVolumeDensity_reparam {p : ℕ} (X : (Fin p → ℝ) → M)
    {φ : (Fin p → ℝ) → (Fin p → ℝ)} {ζ : Fin p → ℝ}
    (hX : MDifferentiableAt 𝓘(ℝ, Fin p → ℝ) I X (φ ζ)) (hφ : DifferentiableAt ℝ φ ζ) :
    inducedVolumeDensity I (X ∘ φ) ζ =
      |(reparamJacobian φ ζ).det| * inducedVolumeDensity I X (φ ζ) := by
  rw [inducedVolumeDensity_def, inducedMetric_det_reparam X hX hφ, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, inducedVolumeDensity_def]

/-- Reparametrization invariance of `∫ d^p ξ √(h(ξ))` (equation (39)). -/
theorem inducedVolumeIntegral_reparam {p : ℕ} (X : (Fin p → ℝ) → M)
    {φ : (Fin p → ℝ) → (Fin p → ℝ)} {s : Set (Fin p → ℝ)} (hs : MeasurableSet s)
    (hinj : Set.InjOn φ s) (hφ : ∀ ζ ∈ s, DifferentiableAt ℝ φ ζ)
    (hX : ∀ ζ ∈ s, MDifferentiableAt 𝓘(ℝ, Fin p → ℝ) I X (φ ζ)) :
    ∫ ξ in φ '' s, inducedVolumeDensity I X ξ =
      ∫ ζ in s, inducedVolumeDensity I (X ∘ φ) ζ := by
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun ζ hζ ↦ (hφ ζ hζ).hasFDerivAt.hasFDerivWithinAt) hinj (inducedVolumeDensity I X)]
  refine setIntegral_congr_fun hs fun ζ hζ ↦ ?_
  rw [smul_eq_mul, ← reparamJacobian_det_eq, inducedVolumeDensity_reparam X (hX ζ hζ) (hφ ζ hζ)]
end Reparametrization

/-- Continuum Nambu bracket `{X^{μ₁}, …, X^{μ_p}}` (equation (42)). -/
def nambuBracket {p D : ℕ} (X : (Fin p → ℝ) → EuclideanSpace ℝ (Fin D))
    (μ : Fin p → Fin D) (ξ : Fin p → ℝ) : ℝ := ∑ σ : Equiv.Perm (Fin p),
  (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin p, fderiv ℝ X ξ (Pi.single (σ i) 1) (μ i)
lemma nambuBracket_def {p D : ℕ} (X : (Fin p → ℝ) → EuclideanSpace ℝ (Fin D))
    (μ : Fin p → Fin D) (ξ : Fin p → ℝ) : nambuBracket X μ ξ = ∑ σ : Equiv.Perm (Fin p),
      (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin p, fderiv ℝ X ξ (Pi.single (σ i) 1) (μ i) := by rfl

/-- The Nambu bracket equals the determinant of the `p × p` coordinate Jacobian matrix. -/
theorem nambuBracket_eq_det {p D : ℕ} (X : (Fin p → ℝ) → EuclideanSpace ℝ (Fin D))
    (μ : Fin p → Fin D) (ξ : Fin p → ℝ) : nambuBracket X μ ξ =
      (Matrix.of fun i j : Fin p ↦ fderiv ℝ X ξ (Pi.single j 1) (μ i)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']; simp [nambuBracket_def]

/-- Antisymmetry of the Nambu bracket under target coordinate permutations. -/
theorem nambuBracket_perm {p D : ℕ} (X : (Fin p → ℝ) → EuclideanSpace ℝ (Fin D))
    (μ : Fin p → Fin D) (τ : Equiv.Perm (Fin p)) (ξ : Fin p → ℝ) :
    nambuBracket X (μ ∘ τ) ξ = (Equiv.Perm.sign τ : ℝ) * nambuBracket X μ ξ := by
  rw [nambuBracket_eq_det, nambuBracket_eq_det]
  have hsub : (Matrix.of fun i j : Fin p ↦ fderiv ℝ X ξ (Pi.single j 1) ((μ ∘ τ) i)) =
      Matrix.submatrix (Matrix.of fun i j : Fin p ↦ fderiv ℝ X ξ (Pi.single j 1) (μ i))
        τ id := by ext i j; rfl
  rw [hsub, Matrix.det_permute]

/-- Reparametrization covariance of the Nambu bracket: `{X ∘ φ} = (det J_φ) {X}`. -/
theorem nambuBracket_reparam {p D : ℕ} (X : (Fin p → ℝ) → EuclideanSpace ℝ (Fin D))
    {φ : (Fin p → ℝ) → (Fin p → ℝ)} {ζ : Fin p → ℝ} (hX : DifferentiableAt ℝ X (φ ζ))
    (hφ : DifferentiableAt ℝ φ ζ) (μ : Fin p → Fin D) :
    nambuBracket (X ∘ φ) μ ζ = (reparamJacobian φ ζ).det * nambuBracket X μ (φ ζ) := by
  rw [nambuBracket_eq_det, nambuBracket_eq_det]
  have hmat : (Matrix.of fun i j : Fin p ↦ fderiv ℝ (X ∘ φ) ζ (Pi.single j 1) (μ i)) =
      (Matrix.of fun i k : Fin p ↦ fderiv ℝ X (φ ζ) (Pi.single k 1) (μ i)) *
        reparamJacobian φ ζ := by
    ext i j
    simp only [Matrix.of_apply, fderiv_comp ζ hX hφ, ContinuousLinearMap.comp_apply,
      Matrix.mul_apply]
    have hvec : fderiv ℝ φ ζ (Pi.single j 1) =
        ∑ k : Fin p, reparamJacobian φ ζ k j • Pi.single k (1 : ℝ) := by
      ext m; simp [reparamJacobian_apply, Pi.single_apply]
    rw [hvec, map_sum]; simp [mul_comm]
  rw [hmat, Matrix.det_mul, mul_comm]

/-- Normalized surface volume tensor `(E_p)^{μ₁…μ_p} = {X^{μ₁}, …, X^{μ_p}} / √(det h)`
(equation (41)). -/
def normalizedVolumeTensor {p D : ℕ} (X : (Fin p → ℝ) → EuclideanSpace ℝ (Fin D))
    (μ : Fin p → Fin D) (ξ : Fin p → ℝ) : ℝ :=
  nambuBracket X μ ξ / inducedVolumeDensity 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) X ξ
lemma normalizedVolumeTensor_def {p D : ℕ} (X : (Fin p → ℝ) → EuclideanSpace ℝ (Fin D))
    (μ : Fin p → Fin D) (ξ : Fin p → ℝ) : normalizedVolumeTensor X μ ξ =
      nambuBracket X μ ξ / inducedVolumeDensity 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) X ξ := by rfl

/-- Orientation-preserving reparametrizations leave the normalized volume tensor invariant. -/
theorem normalizedVolumeTensor_reparam_pos {p D : ℕ} (X : (Fin p → ℝ) → EuclideanSpace ℝ (Fin D))
    {φ : (Fin p → ℝ) → (Fin p → ℝ)} {ζ : Fin p → ℝ} (hX : DifferentiableAt ℝ X (φ ζ))
    (hφ : DifferentiableAt ℝ φ ζ) (hdet : 0 < (reparamJacobian φ ζ).det) (μ : Fin p → Fin D) :
    normalizedVolumeTensor (X ∘ φ) μ ζ = normalizedVolumeTensor X μ (φ ζ) := by
  rw [normalizedVolumeTensor_def, normalizedVolumeTensor_def, nambuBracket_reparam X hX hφ μ,
    inducedVolumeDensity_reparam (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin D))) X hX.mdifferentiableAt hφ,
    abs_of_pos hdet, mul_div_mul_left _ _ hdet.ne']

end InducedVolumeAndNambu

section MaxwellAndBF

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Bianchi identity / emergent magnetic $(D - p - 2)$-form symmetry: `d(dA) = 0`. -/
@[simp] theorem maxwellField_isClosed {p : ℕ} (A : SmoothForm I M ℝ p) :
    mextDerivₗ I (p + 1) (mextDerivₗ I p A) = 0 := by
  rw [← LinearMap.comp_apply (mextDerivₗ I (p + 1)) (mextDerivₗ I p),
    mextDerivₗ_comp_mextDerivₗ, LinearMap.zero_apply]

/-- Stückelberg flat-gauge combination `N A - dΦ` (equation (141)). -/
def stuckelbergField (N : ℕ) {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Φ : SmoothForm I M ℝ q) : SmoothForm I M ℝ (q + 1) := (N : ℝ) • A - mextDerivₗ I q Φ
lemma stuckelbergField_def (N : ℕ) {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Φ : SmoothForm I M ℝ q) : stuckelbergField N A Φ = (N : ℝ) • A - mextDerivₗ I q Φ := by rfl

/-- Gauge invariance of `N A - dΦ` under `A ↦ A + dΛ`, `Φ ↦ Φ + N Λ + dσ` (equation (143)). -/
@[simp] theorem stuckelbergField_gaugeTransform (N : ℕ) {r : ℕ}
    (A : SmoothForm I M ℝ (r + 1 + 1)) (Φ : SmoothForm I M ℝ (r + 1))
    (Λ : SmoothForm I M ℝ (r + 1)) (σf : SmoothForm I M ℝ r) :
    stuckelbergField N (A + mextDerivₗ I (r + 1) Λ)
        (Φ + (N : ℝ) • Λ + mextDerivₗ I r σf) = stuckelbergField N A Φ := by
  rw [stuckelbergField_def, stuckelbergField_def, map_add, map_add, map_smul,
    maxwellField_isClosed, add_zero, smul_add]; abel

private lemma castForm_add {a b : ℕ} (h : a = b) (α β : SmoothForm I M ℝ a) :
    LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) h (α + β) =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) h α +
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) h β := by subst h; rfl
private lemma castForm_sub {a b : ℕ} (h : a = b) (α β : SmoothForm I M ℝ a) :
    LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) h (α - β) =
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) h α -
      LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) h β := by subst h; rfl
private lemma castForm_smul {a b : ℕ} (h : a = b) (c : ℝ) (α : SmoothForm I M ℝ a) :
    LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) h (c • α) =
      c • LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) h α := by subst h; rfl

section OrientedForms
variable [FiniteDimensional ℝ E]

private lemma integralTopForm_smooth_add [CompactSpace M] {D : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (α β : SmoothForm I M ℝ D) :
    integralTopForm o (α + β).1 = integralTopForm o α.1 + integralTopForm o β.1 :=
  integralTopForm_add_of_compactSpace o (α.isSmoothForm.of_le (by simp))
    (β.isSmoothForm.of_le (by simp))
private lemma integralTopForm_smooth_smul {D : ℕ} (o : Manifold.Orientation I M (Fin D))
    (c : ℝ) (α : SmoothForm I M ℝ D) :
    integralTopForm o (c • α).1 = c * integralTopForm o α.1 := integralTopForm_smul o c α.1
private lemma integralTopForm_smooth_sub [CompactSpace M] {D : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (α β : SmoothForm I M ℝ D) :
    integralTopForm o (α - β).1 = integralTopForm o α.1 - integralTopForm o β.1 := by
  rw [sub_eq_add_neg, integralTopForm_smooth_add, ← neg_one_smul ℝ β,
    integralTopForm_smooth_smul]; ring

private theorem integralTopForm_cast_eq_zero_of_mem_exact {D n : ℕ} [BoundarylessManifold I M]
    [T2Space M] [CompactSpace M] (o : Manifold.Orientation I M (Fin D)) (h : n = D)
    {φ : SmoothForm I M ℝ n} (hφ : φ ∈ exactForms I M n) : integralTopForm o
      (LinearEquiv.cast (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ k) h φ).1 = 0 := by
  subst h
  have hcs : φ ∈ exactCompactlySupportedForms I M n := by
    cases n with
    | zero => rw [exactForms_zero, Submodule.mem_bot] at hφ; rw [hφ]; exact zero_mem _
    | succ m =>
      rw [exactForms_succ, LinearMap.mem_range] at hφ; obtain ⟨ψ, rfl⟩ := hφ
      rw [exactCompactlySupportedForms_succ]
      exact Submodule.mem_map_of_mem (by rw [compactlySupportedForms_eq_top]; trivial)
  exact integralTopForm_eq_zero_of_mem_exactCompactlySupportedForms o hcs

/-- Continuum topological BF pairing `∫_M B ∧ dA` (equation (94)). -/
def bfPairing {D p l : ℕ} (o : Manifold.Orientation I M (Fin D)) (hkl : l + (p + 1) = D)
    (A : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ l) : ℝ := integralTopForm o
  (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hkl
    (SmoothForm.wedge B (mextDerivₗ I p A))).1
lemma bfPairing_def {D p l : ℕ} (o : Manifold.Orientation I M (Fin D)) (hkl : l + (p + 1) = D)
    (A : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ l) : bfPairing o hkl A B = integralTopForm o
      (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hkl
        (SmoothForm.wedge B (mextDerivₗ I p A))).1 := by rfl

/-- Continuum level-`N` BF action `(N / (2π)) ∫_M B ∧ dA` (equations (94), (156)). -/
def bfAction (N : ℕ) {D p l : ℕ} (o : Manifold.Orientation I M (Fin D)) (hkl : l + (p + 1) = D)
    (A : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ l) : ℝ :=
  ((N : ℝ) / (2 * Real.pi)) * bfPairing o hkl A B
lemma bfAction_def (N : ℕ) {D p l : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hkl : l + (p + 1) = D) (A : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ l) :
    bfAction N o hkl A B = ((N : ℝ) / (2 * Real.pi)) * bfPairing o hkl A B := by rfl

/-- Gauge invariance of `bfPairing` under `A ↦ A + dΛ`. -/
@[simp] theorem bfPairing_add_mextDeriv_left {D k l : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hkl : l + (k + 1 + 1) = D) (A : SmoothForm I M ℝ (k + 1)) (B : SmoothForm I M ℝ l)
    (Λ : SmoothForm I M ℝ k) :
    bfPairing o hkl (A + mextDerivₗ I k Λ) B = bfPairing o hkl A B := by
  have hd : mextDerivₗ I (k + 1) (A + mextDerivₗ I k Λ) = mextDerivₗ I (k + 1) A := by
    rw [map_add, maxwellField_isClosed, add_zero]
  simp only [bfPairing_def, hd]

/-- Gauge invariance of `bfPairing` under `B ↦ B + dσ` on a closed oriented manifold. -/
theorem bfPairing_add_mextDeriv_right [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    {D p r : ℕ} (o : Manifold.Orientation I M (Fin D)) (hkl : (r + 1) + (p + 1) = D)
    (A : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ (r + 1)) (σf : SmoothForm I M ℝ r) :
    bfPairing o hkl A (B + mextDerivₗ I r σf) = bfPairing o hkl A B := by
  rw [bfPairing_def, bfPairing_def, LinearMap.map_add, LinearMap.add_apply, castForm_add,
    integralTopForm_smooth_add]
  have hex : SmoothForm.wedge (mextDerivₗ I r σf) (mextDerivₗ I p A) ∈
      exactForms I M ((r + 1) + (p + 1)) := SmoothForm.wedge_mem_exactForms_of_left_mem
    (by rw [exactForms_succ]; exact LinearMap.mem_range_self _ σf)
    (mextDerivₗ_mem_closedForms I p A)
  rw [integralTopForm_cast_eq_zero_of_mem_exact o hkl hex, add_zero]

/-- Shift invariance of `bfAction` under `A ↦ A + θ • Λ` for any closed form `Λ`. -/
theorem bfAction_add_closed (N : ℕ) {D p l : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hkl : l + (p + 1) = D) (θ : ℝ) (A : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ l)
    {Λ : SmoothForm I M ℝ p} (hΛ : mextDerivₗ I p Λ = 0) :
    bfAction N o hkl (A + θ • Λ) B = bfAction N o hkl A B := by
  have hd : mextDerivₗ I p (A + θ • Λ) = mextDerivₗ I p A := by
    rw [map_add, map_smul, hΛ, smul_zero, add_zero]
  simp only [bfAction_def, bfPairing_def, hd]

/-- Appendix A shifted BF pairing:
`bfPairing (A + c • δ) B = bfPairing A B + c * bfPairing δ B`. -/
theorem bfPairing_add_smul [CompactSpace M] {D p l : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hkl : l + (p + 1) = D) (c : ℝ) (A δ : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ l) :
    bfPairing o hkl (A + c • δ) B = bfPairing o hkl A B + c * bfPairing o hkl δ B := by
  rw [bfPairing_def, bfPairing_def, bfPairing_def, map_add, map_smul, map_add, map_smul,
    castForm_add, castForm_smul, integralTopForm_smooth_add, integralTopForm_smooth_smul]

/-- Appendix A shifted BF action identity under `A ↦ A + (2π m / N) • δ`. -/
theorem bfAction_add_smul_zmod [CompactSpace M] (N : ℕ) (hN : N ≠ 0) {D p l : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hkl : l + (p + 1) = D) (m : ℤ)
    (A δ : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ l) :
    bfAction N o hkl (A + ((2 * Real.pi * (m : ℝ)) / N) • δ) B =
      bfAction N o hkl A B + (m : ℝ) * bfPairing o hkl δ B := by
  rw [bfAction_def, bfAction_def, bfPairing_add_smul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero; field_simp

/-- Appendix A shifted BF action matching the operator insertion `(2π m / N) ∫ dδ ∧ B`. -/
theorem bfAction_add_smul_operator [CompactSpace M] (N : ℕ) (hN : N ≠ 0) {D p l : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hkl : l + (p + 1) = D) (m : ℤ)
    (A δ : SmoothForm I M ℝ p) (B : SmoothForm I M ℝ l) :
    bfAction N o hkl (A + (((2 * Real.pi) ^ 2 * (m : ℝ)) / (N : ℝ) ^ 2) • δ) B =
      bfAction N o hkl A B + ((2 * Real.pi * (m : ℝ)) / N) * bfPairing o hkl δ B := by
  rw [bfAction_def, bfAction_def, bfPairing_add_smul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero; field_simp

/-- Gauged discrete higher-form Lagrange-multiplier action
`(2π)⁻¹ ∫_M (N A - dΦ) ∧ B` (equation (142)). -/
def lagrangeMultiplierAction (N : ℕ) {D q l : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hkl : (q + 1) + l = D) (A : SmoothForm I M ℝ (q + 1)) (Φ : SmoothForm I M ℝ q)
    (B : SmoothForm I M ℝ l) : ℝ := (2 * Real.pi)⁻¹ * integralTopForm o
  (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hkl
    (SmoothForm.wedge (stuckelbergField N A Φ) B)).1
lemma lagrangeMultiplierAction_def (N : ℕ) {D q l : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hkl : (q + 1) + l = D) (A : SmoothForm I M ℝ (q + 1)) (Φ : SmoothForm I M ℝ q)
    (B : SmoothForm I M ℝ l) : lagrangeMultiplierAction N o hkl A Φ B = (2 * Real.pi)⁻¹ *
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hkl
        (SmoothForm.wedge (stuckelbergField N A Φ) B)).1 := by rfl

/-- Gauge invariance of `lagrangeMultiplierAction` under the Stückelberg gauge transformation. -/
@[simp] theorem lagrangeMultiplierAction_gaugeTransform (N : ℕ) {D r l : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hkl : (r + 1 + 1) + l = D)
    (A : SmoothForm I M ℝ (r + 1 + 1)) (Φ : SmoothForm I M ℝ (r + 1))
    (Λ : SmoothForm I M ℝ (r + 1)) (σf : SmoothForm I M ℝ r) (B : SmoothForm I M ℝ l) :
    lagrangeMultiplierAction N o hkl (A + mextDerivₗ I (r + 1) Λ)
        (Φ + (N : ℝ) • Λ + mextDerivₗ I r σf) B =
      lagrangeMultiplierAction N o hkl A Φ B := by
  simp only [lagrangeMultiplierAction_def, stuckelbergField_gaugeTransform]

/-- Period-quantized $\mathbb{Z}_N$ shift invariance of `exp (i S)`: shifting `A ↦ A + N⁻¹ • Λ`
leaves `exp (i lagrangeMultiplierAction)` invariant when `(2π)⁻¹ ∫_M Λ ∧ B ∈ 2π ℤ` (eq. (144)). -/
theorem exp_lagrangeMultiplierAction_shift [CompactSpace M] (N : ℕ) (hN : N ≠ 0) {D q l : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hkl : (q + 1) + l = D)
    (A Λ : SmoothForm I M ℝ (q + 1)) (Φ : SmoothForm I M ℝ q) (B : SmoothForm I M ℝ l) {m : ℤ}
    (hquant : (2 * Real.pi)⁻¹ * integralTopForm o (LinearEquiv.cast (R := ℝ)
        (M := fun k ↦ SmoothForm I M ℝ k) hkl (SmoothForm.wedge Λ B)).1 = 2 * Real.pi * (m : ℝ)) :
    Complex.exp (Complex.I * (lagrangeMultiplierAction N o hkl (A + ((N : ℝ)⁻¹) • Λ) Φ B : ℂ)) =
      Complex.exp (Complex.I * (lagrangeMultiplierAction N o hkl A Φ B : ℂ)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hst : stuckelbergField N (A + ((N : ℝ)⁻¹) • Λ) Φ = stuckelbergField N A Φ + Λ := by
    rw [stuckelbergField_def, stuckelbergField_def, smul_add, smul_smul, mul_inv_cancel₀ hN',
      one_smul]; abel
  have hact : lagrangeMultiplierAction N o hkl (A + ((N : ℝ)⁻¹) • Λ) Φ B =
      lagrangeMultiplierAction N o hkl A Φ B + 2 * Real.pi * (m : ℝ) := by
    rw [lagrangeMultiplierAction_def, lagrangeMultiplierAction_def, hst, LinearMap.map_add₂,
      castForm_add, integralTopForm_smooth_add, mul_add, hquant]
  rw [hact]; push_cast
  rw [mul_add, Complex.exp_add,
    show Complex.I * (2 * ↑Real.pi * ↑m) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) from by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

section RiemannianMaxwell
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Continuum $p$-form Maxwell action `S_eff[A] = (v^2 / (2β)) ∫_M dA ∧ ⋆dA`
(equations (90), (151)). -/
def maxwellAction {D p q : ℕ} (o : Manifold.Orientation I M (Fin D)) (hp : p + 1 + q = D)
    (β v : ℝ) (A : SmoothForm I M ℝ p) : ℝ := (v ^ 2 / (2 * β)) * integralTopForm o
  (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hp
    (SmoothForm.wedge (mextDerivₗ I p A) (SmoothForm.hodgeStar o hp (mextDerivₗ I p A)))).1
lemma maxwellAction_def {D p q : ℕ} (o : Manifold.Orientation I M (Fin D)) (hp : p + 1 + q = D)
    (β v : ℝ) (A : SmoothForm I M ℝ p) : maxwellAction o hp β v A = (v ^ 2 / (2 * β)) *
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hp
        (SmoothForm.wedge (mextDerivₗ I p A)
          (SmoothForm.hodgeStar o hp (mextDerivₗ I p A)))).1 := by rfl

/-- The Maxwell action equals the integrated $L^2$ norm squared of `F = dA`. -/
theorem maxwellAction_eq_integralTopForm_inner {D p q : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hp : p + 1 + q = D) (β v : ℝ) (A : SmoothForm I M ℝ p) :
    maxwellAction o hp β v A = (v ^ 2 / (2 * β)) * integralTopForm o (fun x ↦
      alternatingFormInner (TangentSpace I x) (p + 1)
        ((mextDerivₗ I p A).1 x) ((mextDerivₗ I p A).1 x) • riemannianVolumeForm o x) := by
  rw [maxwellAction_def, ← SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hp]

/-- Positivity of the Euclidean Maxwell action when `0 ≤ v^2 / (2β)`. -/
theorem maxwellAction_nonneg {D p q : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hp : p + 1 + q = D) {β v : ℝ} (hcoeff : 0 ≤ v ^ 2 / (2 * β))
    (A : SmoothForm I M ℝ p) : 0 ≤ maxwellAction o hp β v A := by
  have : NeZero D := ⟨by omega⟩; rw [maxwellAction_eq_integralTopForm_inner]
  exact mul_nonneg hcoeff
    (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o _)

/-- Gauge invariance of the Maxwell action under `A ↦ A + dΛ`. -/
@[simp] theorem maxwellAction_add_mextDeriv {D k q : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hp : (k + 1) + 1 + q = D) (β v : ℝ) (A : SmoothForm I M ℝ (k + 1))
    (Λ : SmoothForm I M ℝ k) :
    maxwellAction o hp β v (A + mextDerivₗ I k Λ) = maxwellAction o hp β v A := by
  have hd : mextDerivₗ I (k + 1) (A + mextDerivₗ I k Λ) = mextDerivₗ I (k + 1) A := by
    rw [map_add, maxwellField_isClosed, add_zero]
  simp only [maxwellAction_def, hd]

/-- Continuum $p$-form shift invariance under `A ↦ A + θ • Λ` for closed `Λ` (eq. (56)). -/
theorem maxwellAction_add_closed {D p q : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hp : p + 1 + q = D) (β v θ : ℝ) (A : SmoothForm I M ℝ p) {Λ : SmoothForm I M ℝ p}
    (hΛ : mextDerivₗ I p Λ = 0) :
    maxwellAction o hp β v (A + θ • Λ) = maxwellAction o hp β v A := by
  have hd : mextDerivₗ I p (A + θ • Λ) = mextDerivₗ I p A := by
    rw [map_add, map_smul, hΛ, smul_zero, add_zero]
  simp only [maxwellAction_def, hd]

/-- Conserved $(p + 1)$-form current relation: `d(⋆J) = 0 ↔ d*J = 0` (equation (58)). -/
theorem closed_hodgeStar_iff_codifferential_eq_zero {D p q : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hp : p + 1 + q = D) (J : SmoothForm I M ℝ (p + 1)) :
    mextDerivₗ I q (SmoothForm.hodgeStar o hp J) = 0 ↔
      SmoothForm.codifferential o hp J = 0 := by
  have hp' : p + (q + 1) = D := by omega
  have h := SmoothForm.hodgeStar_codifferential o hp hp' J
  constructor
  · intro hm; rw [hm, smul_zero] at h
    have hinv := congrArg (SmoothForm.hodgeStar o (show (q + 1) + p = D by omega)) h
    rw [SmoothForm.hodgeStar_hodgeStar, map_zero] at hinv
    rw [← inv_smul_smul₀ (pow_ne_zero (p * (q + 1)) (by norm_num : (-1 : ℝ) ≠ 0))
      (SmoothForm.codifferential o hp J), hinv, smul_zero]
  · intro hc; rw [hc, map_zero] at h
    rw [← inv_smul_smul₀ (pow_ne_zero (p + 1) (by norm_num : (-1 : ℝ) ≠ 0))
      (mextDerivₗ I q (SmoothForm.hodgeStar o hp J)), ← h, smul_zero]

/-- Topological deformation invariance of `Q_p[C] = ∫_C ⋆J_{p+1}` (equation (59)). -/
theorem conservedCharge_invariant_of_homologous {D p q : ℕ}
    (o : Manifold.Orientation I M (Fin D)) (hp : p + 1 + q = D) {J : SmoothForm I M ℝ (p + 1)}
    (hJ : mextDerivₗ I q (SmoothForm.hodgeStar o hp J) = 0)
    {c₁ c₂ : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X q}
    {σ : ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X (q + 1)}
    (hdiff : c₁ - c₂ = (((smoothSingularSubcomplex I M : SSet).chainComplex
      (ModuleCat.of ℝ ℝ)).d (q + 1) q).hom σ) :
    (integrationCochain (SmoothForm.hodgeStar o hp J).1).hom c₁ =
      (integrationCochain (SmoothForm.hodgeStar o hp J).1).hom c₂ := by
  have hstokes := TauCeti.d_comp_integrationCochain_eq_zero
    ((SmoothForm.hodgeStar o hp J).isSmoothForm.of_le (by simp))
    (by simpa [mextDerivₗ_apply] using congrArg Subtype.val hJ)
  have hsub : (integrationCochain (SmoothForm.hodgeStar o hp J).1).hom (c₁ - c₂) = 0 := by
    rw [hdiff]
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using congrArg (fun f ↦ f.hom σ) hstokes
  rwa [map_sub, sub_eq_zero] at hsub

/-- Cross-term pairing `∫_M Δ ∧ ⋆F` appearing in shifted Maxwell actions (Appendix A). -/
def maxwellCrossTerm {D p q : ℕ} (o : Manifold.Orientation I M (Fin D)) (hp : p + 1 + q = D)
    (F Δ : SmoothForm I M ℝ (p + 1)) : ℝ := integralTopForm o
  (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hp
    (SmoothForm.wedge Δ (SmoothForm.hodgeStar o hp F))).1
lemma maxwellCrossTerm_def {D p q : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hp : p + 1 + q = D) (F Δ : SmoothForm I M ℝ (p + 1)) : maxwellCrossTerm o hp F Δ =
      integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun k ↦ SmoothForm I M ℝ k) hp
        (SmoothForm.wedge Δ (SmoothForm.hodgeStar o hp F))).1 := by rfl

/-- Appendix A Maxwell shifted-action expansion on a compact manifold: shifting `A ↦ A - θ • δ`
shifts `F = dA` to `F' = dA - θ • dδ` and expands `S[A - θ • δ]`. -/
theorem maxwellAction_sub_smul [CompactSpace M] {D p q : ℕ} (o : Manifold.Orientation I M (Fin D))
    (hp : p + 1 + q = D) (β v θ : ℝ) (A δ : SmoothForm I M ℝ p) :
    maxwellAction o hp β v (A - θ • δ) = maxwellAction o hp β v A -
      (v ^ 2 / β) * θ * maxwellCrossTerm o hp (mextDerivₗ I p A) (mextDerivₗ I p δ) +
      (v ^ 2 / (2 * β)) * θ ^ 2 *
        maxwellCrossTerm o hp (mextDerivₗ I p δ) (mextDerivₗ I p δ) := by
  let F := mextDerivₗ I p A; let Δ := mextDerivₗ I p δ
  have hcomm : maxwellCrossTerm o hp Δ F = maxwellCrossTerm o hp F Δ := by
    rw [maxwellCrossTerm_def, maxwellCrossTerm_def,
      ← SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hp F Δ,
      ← SmoothForm.inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar o hp Δ F,
      RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm]
  have hwedge : SmoothForm.wedge (F - θ • Δ) (SmoothForm.hodgeStar o hp (F - θ • Δ)) =
      SmoothForm.wedge F (SmoothForm.hodgeStar o hp F) -
        θ • SmoothForm.wedge Δ (SmoothForm.hodgeStar o hp F) -
        θ • SmoothForm.wedge F (SmoothForm.hodgeStar o hp Δ) +
        (θ ^ 2) • SmoothForm.wedge Δ (SmoothForm.hodgeStar o hp Δ) := by
    simp only [sub_eq_add_neg, map_add, map_neg, map_smul, LinearMap.add_apply,
      LinearMap.neg_apply, LinearMap.smul_apply]; module
  rw [maxwellAction_def, maxwellAction_def,
    show mextDerivₗ I p (A - θ • δ) = F - θ • Δ from by rw [map_sub, map_smul],
    hwedge, castForm_add, castForm_sub, castForm_sub, castForm_smul, castForm_smul,
    castForm_smul, integralTopForm_smooth_add, integralTopForm_smooth_sub,
    integralTopForm_smooth_sub, integralTopForm_smooth_smul, integralTopForm_smooth_smul,
    integralTopForm_smooth_smul, ← maxwellCrossTerm_def o hp F Δ, ← maxwellCrossTerm_def o hp Δ F,
    ← maxwellCrossTerm_def o hp Δ Δ, hcomm]
  dsimp only [F, Δ]; ring
end RiemannianMaxwell
end OrientedForms
end MaxwellAndBF

section FunctionalAreaDerivativeAndEffectiveKinetic

section Chains
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth singular `p`-chain carrier on `M`. -/
abbrev SmoothChain (p : ℕ) : Type :=
  ((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).X p

/-- Boundary operator `∂ : C_{p+1}(M) →ₗ[ℝ] C_p(M)` on smooth singular chains. -/
def chainBdry (p : ℕ) : SmoothChain I M (p + 1) →ₗ[ℝ] SmoothChain I M p :=
  (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d (p + 1) p).hom
lemma chainBdry_def (p : ℕ) : chainBdry I M p =
    (((smoothSingularSubcomplex I M : SSet).chainComplex (ModuleCat.of ℝ ℝ)).d
      (p + 1) p).hom := by rfl
end Chains

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Continuum functional area derivative `δΨ[C] / δσ` evaluated on a `(p + 1)`-chain variation
`σ`: directional derivative at `t = 0` of `t ↦ Ψ(C + t • ∂σ)`. -/
def chainAreaDeriv {p : ℕ} (Ψ : SmoothChain I M p → ℂ) (C : SmoothChain I M p)
    (σ : SmoothChain I M (p + 1)) : ℂ := deriv (fun t : ℝ ↦ Ψ (C + t • chainBdry I M p σ)) 0
lemma chainAreaDeriv_def {p : ℕ} (Ψ : SmoothChain I M p → ℂ) (C : SmoothChain I M p)
    (σ : SmoothChain I M (p + 1)) :
    chainAreaDeriv Ψ C σ = deriv (fun t : ℝ ↦ Ψ (C + t • chainBdry I M p σ)) 0 := by rfl

/-- Orientation-reversal antisymmetry $\frac{\delta \Psi[C]}{\delta(-\sigma)} =
-\frac{\delta \Psi[C]}{\delta \sigma}$ for arbitrary (including nonlinear) chain functionals
(Section 3.2, `arXiv_ver1.tex:874-876`). -/
theorem chainAreaDeriv_neg {p : ℕ} (Ψ : SmoothChain I M p → ℂ) (C : SmoothChain I M p)
    (σ : SmoothChain I M (p + 1)) :
    chainAreaDeriv Ψ C (-σ) = -chainAreaDeriv Ψ C σ := by
  rw [chainAreaDeriv_def, chainAreaDeriv_def]
  have hfun : (fun t : ℝ ↦ Ψ (C + t • chainBdry I M p (-σ))) =
      fun t : ℝ ↦ Ψ (C + (-t) • chainBdry I M p σ) := by
    ext t; rw [map_neg, smul_neg, ← neg_smul]
  rw [hfun]
  simpa using deriv_comp_neg (fun t : ℝ ↦ Ψ (C + t • chainBdry I M p σ)) 0

section SmoothChainsAndForms
variable [IsManifold I ∞ M]

/-- Integral pairing `∫_C B` between a smooth `p`-form `B` and a smooth singular `p`-chain `C`. -/
def chainPairing {p : ℕ} (B : SmoothForm I M ℝ p) (C : SmoothChain I M p) : ℝ :=
  (integrationCochain B.1).hom C
lemma chainPairing_def {p : ℕ} (B : SmoothForm I M ℝ p) (C : SmoothChain I M p) :
    chainPairing B C = (integrationCochain B.1).hom C := by rfl
@[simp] lemma chainPairing_add_chain {p : ℕ} (B : SmoothForm I M ℝ p)
    (C₁ C₂ : SmoothChain I M p) :
    chainPairing B (C₁ + C₂) = chainPairing B C₁ + chainPairing B C₂ := by
  rw [chainPairing_def, map_add, chainPairing_def, chainPairing_def]
@[simp] lemma chainPairing_smul_chain {p : ℕ} (B : SmoothForm I M ℝ p) (t : ℝ)
    (C : SmoothChain I M p) : chainPairing B (t • C) = t * chainPairing B C := by
  rw [chainPairing_def, map_smul, smul_eq_mul, chainPairing_def]
@[simp] lemma chainPairing_add_form {p : ℕ} (B₁ B₂ : SmoothForm I M ℝ p)
    (C : SmoothChain I M p) :
    chainPairing (B₁ + B₂) C = chainPairing B₁ C + chainPairing B₂ C := by
  rw [chainPairing_def, chainPairing_def, chainPairing_def,
    show (B₁ + B₂).1 = B₁.1 + B₂.1 from rfl,
    integrationCochain_add (B₁.isSmoothForm.of_le (by simp)) (B₂.isSmoothForm.of_le (by simp))]
  rfl

/-- Stokes' theorem on smooth singular chains: `∫_{∂σ} B = ∫_σ dB`. -/
theorem chainPairing_chainBdry {p : ℕ} (B : SmoothForm I M ℝ p)
    (σ : SmoothChain I M (p + 1)) :
    chainPairing B (chainBdry I M p σ) = chainPairing (mextDerivₗ I p B) σ := by
  rw [chainPairing_def, chainBdry_def, chainPairing_def, mextDerivₗ_apply]
  simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using congrArg (fun f ↦ f.hom σ)
    (d_comp_integrationCochain (B.isSmoothForm.of_le (by simp)))

/-- Fundamental area-derivative identity: `δ(∫_C B) / δσ = ∫_σ dB` (equation (46)). -/
theorem chainAreaDeriv_chainPairing {p : ℕ} (B : SmoothForm I M ℝ p) (C : SmoothChain I M p)
    (σ : SmoothChain I M (p + 1)) :
    chainAreaDeriv (fun C' ↦ (chainPairing B C' : ℂ)) C σ =
      (chainPairing (mextDerivₗ I p B) σ : ℂ) := by
  rw [chainAreaDeriv_def]
  have hfun : (fun t : ℝ ↦ (chainPairing B (C + t • chainBdry I M p σ) : ℂ)) =
      fun t : ℝ ↦ ((chainPairing B C + t * chainPairing (mextDerivₗ I p B) σ : ℝ) : ℂ) := by
    ext t; rw [chainPairing_add_chain, chainPairing_smul_chain, chainPairing_chainBdry]
  have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const
    (chainPairing (mextDerivₗ I p B) σ)).const_add (chainPairing B C)).ofReal_comp
  rw [one_mul] at hd; rw [hfun]; exact hd.deriv

/-- Chain rule for functional area derivatives of `f(∫_C B)` (equation (47)). -/
theorem chainAreaDeriv_comp {p : ℕ} {f : ℝ → ℂ} (B : SmoothForm I M ℝ p)
    (C : SmoothChain I M p) (σ : SmoothChain I M (p + 1))
    (hf : HasDerivAt f (deriv f (chainPairing B C)) (chainPairing B C)) :
    chainAreaDeriv (fun C' ↦ f (chainPairing B C')) C σ =
      chainPairing (mextDerivₗ I p B) σ • deriv f (chainPairing B C) := by
  rw [chainAreaDeriv_def]
  have hlin : HasDerivAt (fun t : ℝ ↦ chainPairing B C + t * chainPairing (mextDerivₗ I p B) σ)
      (chainPairing (mextDerivₗ I p B) σ) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (chainPairing (mextDerivₗ I p B) σ)).const_add (chainPairing B C)
  have hfun : (fun t : ℝ ↦ f (chainPairing B (C + t • chainBdry I M p σ))) =
      (fun t : ℝ ↦ f (chainPairing B C + t * chainPairing (mextDerivₗ I p B) σ)) := by
    ext t; rw [chainPairing_add_chain, chainPairing_smul_chain, chainPairing_chainBdry]
  have hf' : HasDerivAt f (deriv f (chainPairing B C))
      (chainPairing B C + (0 : ℝ) * chainPairing (mextDerivₗ I p B) σ) := by simpa using hf
  have hd := (HasDerivAt.scomp (0 : ℝ) hf' hlin).deriv
  simp only [Function.comp_def] at hd; rw [hfun, hd]

/-- Phase-modulation ansatz `ϕ[C] = (v / √2) exp (i ∫_C A)` (equation (88)). -/
def phaseModulation (v : ℝ) {p : ℕ} (A : SmoothForm I M ℝ p) (C : SmoothChain I M p) : ℂ :=
  ((v / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (chainPairing A C : ℂ))
lemma phaseModulation_def (v : ℝ) {p : ℕ} (A : SmoothForm I M ℝ p) (C : SmoothChain I M p) :
    phaseModulation v A C =
      ((v / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (chainPairing A C : ℂ)) := by rfl

/-- Area derivative of `ϕ[C]` produces `i (∫_σ dA) ϕ[C]` (Appendix B). -/
theorem chainAreaDeriv_phaseModulation (v : ℝ) {p : ℕ} (A : SmoothForm I M ℝ p)
    (C : SmoothChain I M p) (σ : SmoothChain I M (p + 1)) :
    chainAreaDeriv (phaseModulation v A) C σ =
      Complex.I * (chainPairing (mextDerivₗ I p A) σ : ℂ) * phaseModulation v A C := by
  let f : ℝ → ℂ := fun r ↦ ((v / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (r : ℂ))
  have hf_at : ∀ r : ℝ, HasDerivAt f (Complex.I * (((v / Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (r : ℂ)))) r := by
    intro r; have h1 := ((hasDerivAt_id' r).ofReal_comp).const_mul Complex.I
    simpa [f, mul_assoc, mul_left_comm, mul_comm] using
      ((Complex.hasDerivAt_exp (Complex.I * (r : ℂ))).scomp r h1).const_mul
        ((v / Real.sqrt 2 : ℝ) : ℂ)
  have hf' : HasDerivAt f (deriv f (chainPairing A C)) (chainPairing A C) := by
    rw [(hf_at (chainPairing A C)).deriv]; exact hf_at (chainPairing A C)
  have hcr := chainAreaDeriv_comp A C σ hf'
  change chainAreaDeriv (phaseModulation v A) C σ = _ at hcr
  rw [hcr, (hf_at (chainPairing A C)).deriv, phaseModulation_def, Complex.real_smul]; ring

/-- Gauged covariant area derivative `D_σ Ψ[C] = (δ/δσ - i ∫_σ A) Ψ[C]` (equation (147)). -/
def covChainAreaDeriv {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Ψ : SmoothChain I M q → ℂ) (C : SmoothChain I M q) (σ : SmoothChain I M (q + 1)) : ℂ :=
  chainAreaDeriv Ψ C σ - Complex.I * (chainPairing A σ : ℂ) * Ψ C
lemma covChainAreaDeriv_def {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Ψ : SmoothChain I M q → ℂ) (C : SmoothChain I M q) (σ : SmoothChain I M (q + 1)) :
    covChainAreaDeriv A Ψ C σ =
      chainAreaDeriv Ψ C σ - Complex.I * (chainPairing A σ : ℂ) * Ψ C := by rfl

/-- Gauge covariance of `covChainAreaDeriv` under `Ψ[C] ↦ exp(i ∫_C Λ) Ψ[C]` and
`A ↦ A + dΛ` (equation (148)). -/
theorem covChainAreaDeriv_gaugeTransform {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Λ : SmoothForm I M ℝ q) (Ψ : SmoothChain I M q → ℂ) (C : SmoothChain I M q)
    (σ : SmoothChain I M (q + 1))
    (hΨ : DifferentiableAt ℝ (fun t : ℝ ↦ Ψ (C + t • chainBdry I M q σ)) 0) :
    covChainAreaDeriv (A + mextDerivₗ I q Λ)
        (fun C' ↦ Complex.exp (Complex.I * (chainPairing Λ C' : ℂ)) * Ψ C') C σ =
      Complex.exp (Complex.I * (chainPairing Λ C : ℂ)) * covChainAreaDeriv A Ψ C σ := by
  rw [covChainAreaDeriv_def, covChainAreaDeriv_def, chainAreaDeriv_def, chainAreaDeriv_def]
  have hlin : HasDerivAt (fun t : ℝ ↦ chainPairing Λ C + t * chainPairing (mextDerivₗ I q Λ) σ)
      (chainPairing (mextDerivₗ I q Λ) σ) 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (chainPairing (mextDerivₗ I q Λ) σ)).const_add (chainPairing Λ C)
  have hexp0 : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * ((chainPairing Λ C +
      t * chainPairing (mextDerivₗ I q Λ) σ : ℝ) : ℂ))) (Complex.I *
      (chainPairing (mextDerivₗ I q Λ) σ : ℂ) * Complex.exp (Complex.I * (chainPairing Λ C : ℂ)))
      0 := by
    have h0 := (Complex.hasDerivAt_exp (Complex.I * ((chainPairing Λ C + (0 : ℝ) *
      chainPairing (mextDerivₗ I q Λ) σ : ℝ) : ℂ))).scomp 0 (hlin.ofReal_comp.const_mul Complex.I)
    simpa [Function.comp_def, mul_comm] using h0
  have hfun : (fun t : ℝ ↦ Complex.exp (Complex.I *
        (chainPairing Λ (C + t • chainBdry I M q σ) : ℂ))) =
      fun t : ℝ ↦ Complex.exp (Complex.I *
        ((chainPairing Λ C + t * chainPairing (mextDerivₗ I q Λ) σ : ℝ) : ℂ)) := by
    ext t; rw [chainPairing_add_chain, chainPairing_smul_chain, chainPairing_chainBdry]
  have hphase : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (Complex.I * (chainPairing Λ (C + t • chainBdry I M q σ) : ℂ)))
      (Complex.I * (chainPairing (mextDerivₗ I q Λ) σ : ℂ) *
        Complex.exp (Complex.I * (chainPairing Λ C : ℂ))) 0 := by rw [hfun]; exact hexp0
  have hprod : deriv (fun t : ℝ ↦ Complex.exp (Complex.I *
      (chainPairing Λ (C + t • chainBdry I M q σ) : ℂ)) * Ψ (C + t • chainBdry I M q σ)) 0 =
      (Complex.I * (chainPairing (mextDerivₗ I q Λ) σ : ℂ) *
        Complex.exp (Complex.I * (chainPairing Λ C : ℂ))) * Ψ C +
      Complex.exp (Complex.I * (chainPairing Λ C : ℂ)) *
        deriv (fun t : ℝ ↦ Ψ (C + t • chainBdry I M q σ)) 0 := by
    simpa [Pi.mul_def] using (hphase.mul hΨ.hasDerivAt).deriv
  rw [hprod, chainPairing_add_form]; push_cast; ring

/-- Wilson-cone gauge-invariant composite `exp(-i ∫_M A) Ψ[∂M]` (Section 5.2, compiled
Eq. (170), `arXiv_ver1.tex:2197, 2201`; repairs the paper's `exp(+i ∫_M A)` sign to cancel the
`exp(+i ∫_{∂M} Λ)` transformation of `Ψ[∂M]` in compiled Eq. (169)). -/
def wilsonConeFactor {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Mchain : SmoothChain I M (q + 1)) (Ψ : SmoothChain I M q → ℂ) : ℂ :=
  Complex.exp (-Complex.I * (chainPairing A Mchain : ℂ)) * Ψ (chainBdry I M q Mchain)
lemma wilsonConeFactor_def {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Mchain : SmoothChain I M (q + 1)) (Ψ : SmoothChain I M q → ℂ) :
    wilsonConeFactor A Mchain Ψ = Complex.exp (-Complex.I * (chainPairing A Mchain : ℂ)) *
      Ψ (chainBdry I M q Mchain) := by rfl

/-- Gauge invariance of `wilsonConeFactor` when `∂M = C` via Stokes' theorem (Section 5.2,
compiled Eqs. (169)–(170), `arXiv_ver1.tex:2190, 2197, 2201`). -/
theorem wilsonConeFactor_gaugeTransform {q : ℕ} (A : SmoothForm I M ℝ (q + 1))
    (Λ : SmoothForm I M ℝ q) (Mchain : SmoothChain I M (q + 1)) (Ψ : SmoothChain I M q → ℂ) :
    wilsonConeFactor (A + mextDerivₗ I q Λ) Mchain
        (fun C' ↦ Complex.exp (Complex.I * (chainPairing Λ C' : ℂ)) * Ψ C') =
      wilsonConeFactor A Mchain Ψ := by
  rw [wilsonConeFactor_def, wilsonConeFactor_def, chainPairing_add_form,
    ← chainPairing_chainBdry Λ Mchain]
  push_cast
  rw [show -Complex.I * (↑(chainPairing A Mchain) + ↑(chainPairing Λ (chainBdry I M q Mchain))) =
      -Complex.I * ↑(chainPairing A Mchain) +
        -(Complex.I * ↑(chainPairing Λ (chainBdry I M q Mchain))) by ring,
    Complex.exp_add, mul_assoc, ← mul_assoc (Complex.exp (-(Complex.I * _))),
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Pointwise projected field derivative `F_{μ ν₁…ν_p}(x) u^μ e^{ν₁…ν_p}` (eq. (48), App. B). -/
def projectedFieldDeriv {p : ℕ} (F : SmoothForm I M ℝ (p + 1)) (x : M)
    (u : TangentSpace I x) (e : Fin p → TangentSpace I x) : ℝ := F.1 x (Fin.cons u e)
lemma projectedFieldDeriv_def {p : ℕ} (F : SmoothForm I M ℝ (p + 1)) (x : M)
    (u : TangentSpace I x) (e : Fin p → TangentSpace I x) :
    projectedFieldDeriv F x u e = F.1 x (Fin.cons u e) := by rfl

section EffectiveKinetic
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

lemma projectedFieldDeriv_eq_curryLeft {p : ℕ} (F : SmoothForm I M ℝ (p + 1)) (x : M)
    (u : TangentSpace I x) (e : Fin p → TangentSpace I x) :
    projectedFieldDeriv F x u e = (F.1 x).curryLeft u e := by rfl

/-- Isotropic average over all orthonormal `p`-coordinate planes of `(F_{μ s})^2` (Appendix B). -/
def isotropicPlaneKinetic {D p : ℕ} (F : SmoothForm I M ℝ (p + 1)) (x : M)
    (b : OrthonormalBasis (Fin D) ℝ (TangentSpace I x)) : ℝ :=
  (Nat.choose D p : ℝ)⁻¹ * ∑ s : powersetCard (Fin D) p, ∑ μ : Fin D,
    (projectedFieldDeriv F x (b μ) (b ∘ powersetCard.ofFinEmbEquiv.symm s)) ^ 2
lemma isotropicPlaneKinetic_def {D p : ℕ} (F : SmoothForm I M ℝ (p + 1)) (x : M)
    (b : OrthonormalBasis (Fin D) ℝ (TangentSpace I x)) :
    isotropicPlaneKinetic F x b = (Nat.choose D p : ℝ)⁻¹ *
      ∑ s : powersetCard (Fin D) p, ∑ μ : Fin D,
        (projectedFieldDeriv F x (b μ) (b ∘ powersetCard.ofFinEmbEquiv.symm s)) ^ 2 := by rfl

section FiniteDimKinetic
variable [FiniteDimensional ℝ E]

/-- Appendix B isotropic contraction identity: averaging over all orthonormal $p$-planes in
`T_x M` reproduces `((p + 1) / C(D, p)) ⟨F_x, F_x⟩` independently of the orthonormal frame `b`. -/
theorem isotropicPlaneKinetic_eq {D p : ℕ} (F : SmoothForm I M ℝ (p + 1)) (x : M)
    (b : OrthonormalBasis (Fin D) ℝ (TangentSpace I x)) :
    isotropicPlaneKinetic F x b = ((p + 1 : ℝ) / (Nat.choose D p : ℝ)) *
      alternatingFormInner (TangentSpace I x) (p + 1) (F.1 x) (F.1 x) := by
  rw [isotropicPlaneKinetic_def, Finset.sum_comm]
  have hinner : ∀ μ : Fin D, (∑ s : powersetCard (Fin D) p,
        (projectedFieldDeriv F x (b μ) (b ∘ powersetCard.ofFinEmbEquiv.symm s)) ^ 2) =
      alternatingFormInner (TangentSpace I x) p
        ((F.1 x).curryLeft (b μ)) ((F.1 x).curryLeft (b μ)) := by
    intro μ; rw [alternatingFormInner_eq_sum b]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [projectedFieldDeriv_eq_curryLeft, sq]
  simp_rw [hinner, b.sum_alternatingFormInner_curryLeft (F.1 x)]; ring

/-- Basis-independent pointwise Maxwell kinetic density `(v^2 / (2β)) ⟨F_x, F_x⟩`. -/
def pointwiseMaxwellKinetic (p : ℕ) (β v : ℝ) (F : SmoothForm I M ℝ (p + 1)) (x : M) : ℝ :=
  (v ^ 2 / (2 * β)) * alternatingFormInner (TangentSpace I x) (p + 1) (F.1 x) (F.1 x)
lemma pointwiseMaxwellKinetic_def (p : ℕ) (β v : ℝ) (F : SmoothForm I M ℝ (p + 1)) (x : M) :
    pointwiseMaxwellKinetic p β v F x = (v ^ 2 / (2 * β)) *
      alternatingFormInner (TangentSpace I x) (p + 1) (F.1 x) (F.1 x) := by rfl

/-- Pointwise phase-modulation kinetic term matches the Maxwell density after fixing the
isotropic normalization factor `𝒩 = C(D, p) / (p + 1)` (Appendix B, equation (167)). -/
theorem normFactor_mul_isotropicPlaneKinetic {D p : ℕ} (hpD : p ≤ D) (β v : ℝ)
    (F : SmoothForm I M ℝ (p + 1)) (x : M) (b : OrthonormalBasis (Fin D) ℝ (TangentSpace I x)) :
    ((Nat.choose D p : ℝ) / (p + 1 : ℝ)) * (v ^ 2 / (2 * β)) *
        isotropicPlaneKinetic F x b = pointwiseMaxwellKinetic p β v F x := by
  have hch : (Nat.choose D p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hpD).ne'
  have hp1 : (p + 1 : ℝ) ≠ 0 := by positivity
  rw [isotropicPlaneKinetic_eq, pointwiseMaxwellKinetic_def]; field_simp

/-- Integrating the normalized pointwise Maxwell kinetic density against the Riemannian volume
form recovers `maxwellAction o hp β v A` (equation (90)). -/
theorem pointwiseMaxwellKinetic_integral
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {D p q : ℕ} (o : Manifold.Orientation I M (Fin D)) (hp : p + 1 + q = D) (β v : ℝ)
    (A : SmoothForm I M ℝ p) : integralTopForm o (fun x ↦
      pointwiseMaxwellKinetic p β v (mextDerivₗ I p A) x • riemannianVolumeForm o x) =
      maxwellAction o hp β v A := by
  have hsmul : (fun x ↦ pointwiseMaxwellKinetic p β v (mextDerivₗ I p A) x •
        riemannianVolumeForm o x) =
      (v ^ 2 / (2 * β)) • (fun x ↦ alternatingFormInner (TangentSpace I x) (p + 1)
        ((mextDerivₗ I p A).1 x) ((mextDerivₗ I p A).1 x) • riemannianVolumeForm o x) := by
    funext x; simp [pointwiseMaxwellKinetic_def, smul_smul]
  rw [hsmul, integralTopForm_smul, maxwellAction_eq_integralTopForm_inner]
end FiniteDimKinetic
end EffectiveKinetic
end SmoothChainsAndForms
end FunctionalAreaDerivativeAndEffectiveKinetic

section MassDimensionsAndCriticalDimension

/-- Mass dimension of the area derivative `[δ/δS^μ] = [δ/δσ] = p + 1` (equation (59)). -/
def massDimAreaDeriv (p : ℕ) : ℝ := (p : ℝ) + 1
lemma massDimAreaDeriv_def (p : ℕ) : massDimAreaDeriv p = (p : ℝ) + 1 := by rfl
/-- Mass dimension of the surface path-integral measure `[𝒩 DX] = -D` (equation (59)). -/
def massDimMeasure (D : ℕ) : ℝ := -(D : ℝ)
lemma massDimMeasure_def (D : ℕ) : massDimMeasure D = -(D : ℝ) := by rfl
/-- Mass dimension of the continuum brane field `[ϕ[C_p]] = (D - 2(p + 1)) / 2` (eq. (60)). -/
def massDimField (D p : ℕ) : ℝ := ((D : ℝ) - 2 * ((p : ℝ) + 1)) / 2
lemma massDimField_def (D p : ℕ) :
    massDimField D p = ((D : ℝ) - 2 * ((p : ℝ) + 1)) / 2 := by rfl
/-- Mass dimension of the quadratic brane-tension coupling `[μ] = 2(p + 1)` (equation (62)). -/
def massDimQuadratic (p : ℕ) : ℝ := 2 * ((p : ℝ) + 1)
lemma massDimQuadratic_def (p : ℕ) : massDimQuadratic p = 2 * ((p : ℝ) + 1) := by rfl
/-- Mass dimension of the quartic self-coupling `[λ] = 4(p + 1) - D` (equation (62)). -/
def massDimQuartic (D p : ℕ) : ℝ := 4 * ((p : ℝ) + 1) - (D : ℝ)
lemma massDimQuartic_def (D p : ℕ) : massDimQuartic D p = 4 * ((p : ℝ) + 1) - (D : ℝ) := by rfl
/-- Hausdorff dimension of random $p$-surfaces `D_H = 2(p + 1)` (equation (66)). -/
def hausdorffDimRandomSurface (p : ℕ) : ℝ := 2 * ((p : ℝ) + 1)
lemma hausdorffDimRandomSurface_def (p : ℕ) :
    hausdorffDimRandomSurface p = 2 * ((p : ℝ) + 1) := by rfl
/-- Parisi intersection dimension `d(S_A ∩ S_B) = 2 D_H - D` (equation (64)). -/
def parisiIntersectionDim (D p : ℕ) : ℝ := 2 * hausdorffDimRandomSurface p - (D : ℝ)
lemma parisiIntersectionDim_def (D p : ℕ) :
    parisiIntersectionDim D p = 2 * hausdorffDimRandomSurface p - (D : ℝ) := by rfl
/-- Naive upper critical dimension `D_c = 4(p + 1)` (equation (67)). -/
def upperCriticalDim (p : ℕ) : ℕ := 4 * (p + 1)
lemma upperCriticalDim_def (p : ℕ) : upperCriticalDim p = 4 * (p + 1) := by rfl

/-- At `p = 0`, `massDimField` reproduces `(D - 2) / 2`. -/
@[simp] theorem massDimField_zero (D : ℕ) : massDimField D 0 = ((D : ℝ) - 2) / 2 := by
  rw [massDimField_def]; ring
/-- At `p = 1`, `massDimField` reproduces `(D - 4) / 2`. -/
@[simp] theorem massDimField_one (D : ℕ) : massDimField D 1 = ((D : ℝ) - 4) / 2 := by
  rw [massDimField_def]; norm_num
/-- Scale invariance of the continuum kinetic term determines `[ϕ[C_p]]`. -/
theorem kinetic_scale_invariant (D p : ℕ) :
    massDimMeasure D + 2 * massDimField D p + 2 * massDimAreaDeriv p = 0 := by
  rw [massDimMeasure_def, massDimField_def, massDimAreaDeriv_def]; ring
/-- Scale invariance of the quadratic mass term determines `[μ] = 2(p + 1)`. -/
theorem quadratic_scale_invariant (D p : ℕ) :
    massDimMeasure D + massDimQuadratic p + 2 * massDimField D p = 0 := by
  rw [massDimMeasure_def, massDimQuadratic_def, massDimField_def]; ring
/-- Scale invariance of the quartic term determines `[λ] = 4(p + 1) - D`. -/
theorem quartic_scale_invariant (D p : ℕ) :
    massDimMeasure D + massDimQuartic D p + 4 * massDimField D p = 0 := by
  rw [massDimMeasure_def, massDimQuartic_def, massDimField_def]; ring
/-- Parisi intersection dimension coincides identically with `[λ]`. -/
theorem parisiIntersectionDim_eq_massDimQuartic (D p : ℕ) :
    parisiIntersectionDim D p = massDimQuartic D p := by
  rw [parisiIntersectionDim_def, hausdorffDimRandomSurface_def, massDimQuartic_def]; ring

/-- Marginality of the quartic self-coupling `[λ] = 0` holds iff `D = 4(p + 1)`. -/
theorem massDimQuartic_eq_zero_iff (D p : ℕ) :
    massDimQuartic D p = 0 ↔ D = upperCriticalDim p := by
  rw [massDimQuartic_def, upperCriticalDim_def]
  constructor
  · intro h; exact Nat.cast_injective (by push_cast; linarith : (D : ℝ) = ((4 * (p + 1) : ℕ) : ℝ))
  · intro h; subst h; push_cast; ring

/-- Vanishing of the Parisi intersection dimension holds iff `D = 4(p + 1)`. -/
theorem parisiIntersectionDim_eq_zero_iff (D p : ℕ) :
    parisiIntersectionDim D p = 0 ↔ D = upperCriticalDim p := by
  rw [parisiIntersectionDim_eq_massDimQuartic, massDimQuartic_eq_zero_iff]

/-- Central-limit scaling `⟨Vol[M_{p+1}]⟩_n = a^{p+1} n^{1/2}` yields
`(L / a)^{D_H} = n` with Hausdorff dimension `D_H = 2(p + 1)` (equations (65)–(66)). -/
theorem hausdorff_random_surface_scaling {a n : ℝ} (ha : 0 < a) (hn : 0 < n) (p : ℕ) :
    let L := (a ^ (p + 1) * Real.sqrt n) ^ ((1 : ℝ) / ((p : ℝ) + 1))
    (L / a) ^ hausdorffDimRandomSurface p = n := by
  intro L; have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  have hdiv : L / a = (Real.sqrt n) ^ ((1 : ℝ) / ((p : ℝ) + 1)) := by
    have hpow : a ^ (p + 1) = a ^ ((p : ℝ) + 1) := by
      rw [← Real.rpow_natCast a (p + 1)]; push_cast; rfl
    dsimp [L]; rw [Real.mul_rpow (by positivity) (by positivity), hpow, ← Real.rpow_mul ha.le,
      mul_one_div_cancel hp1, Real.rpow_one, mul_div_cancel_left₀ _ ha.ne']
  rw [hdiv, hausdorffDimRandomSurface_def, ← Real.rpow_mul (Real.sqrt_nonneg n),
    show (1 : ℝ) / ((p : ℝ) + 1) * (2 * ((p : ℝ) + 1)) = 2 from by field_simp,
    Real.rpow_two, Real.sq_sqrt hn.le]

end MassDimensionsAndCriticalDimension

-- Suppress `defsWithUnderscore` triggered by the underscore in `Papers.arxiv_2507_06555`.
attribute [nolint defsWithUnderscore]
  tangentFrame inducedMetric inducedVolumeDensity reparamJacobian nambuBracket
  normalizedVolumeTensor stuckelbergField bfPairing bfAction lagrangeMultiplierAction
  maxwellAction maxwellCrossTerm SmoothChain chainBdry chainAreaDeriv chainPairing
  phaseModulation covChainAreaDeriv wilsonConeFactor projectedFieldDeriv
  isotropicPlaneKinetic pointwiseMaxwellKinetic massDimAreaDeriv massDimMeasure
  massDimField massDimQuadratic massDimQuartic hausdorffDimRandomSurface
  parisiIntersectionDim upperCriticalDim

end Papers.arxiv_2507_06555
