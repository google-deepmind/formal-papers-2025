module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Elbrächter, Giovanni S. Alberti,
   Matteo Santacesaria, "MAD: Manifold Attracted Diffusion", arXiv:2509.24710 (v3),
   https://arxiv.org/abs/2509.24710. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2509_24710.ExtendedScore
public import Papers.arxiv_2509_24710.GaussianConvCalculus

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Product Measures and Rigid-Motion Equivariance

This module formalizes the product-measure splitting and rigid-motion equivariance results of
Appendix A (`sec:product`) of `arXiv:2509.24710v3`, building on the Gaussian convolution
calculus in `Papers.«arxiv-2509.24710».GaussianConvCalculus`:

1. **Coordinate Splitting and Product Measures**:
   - `Papers.«arxiv-2509.24710».joinVec` and `Papers.«arxiv-2509.24710».splitVec` identifying
     `EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)` with
     `EuclideanSpace ℝ (Fin (d₁ + d₂))`, together with `continuous_joinVec` and
     `isClosedEmbedding_joinVec`,
   - Factorization `Papers.«arxiv-2509.24710».gaussianDensity_joinVec` of the isotropic Gaussian
     kernel `g_γ^(d₁ + d₂)(x₁, x₂) = g_γ^(d₁)(x₁) g_γ^(d₂)(x₂)`,
   - Product measure `Papers.«arxiv-2509.24710».prodMeasure` on `EuclideanSpace ℝ (Fin (d₁ + d₂))`.
2. **Extended Score of Product Measures (`lem:score-product`)**:
   - Factorization `Papers.«arxiv-2509.24710».measureGaussianConv_prodMeasure` and
     `Papers.«arxiv-2509.24710».score_measureGaussianConv_prodMeasure`,
   - Regularized extended score `Papers.«arxiv-2509.24710».regularizedExtendedScore_prodMeasure`,
   - Closure `Papers.«arxiv-2509.24710».hasExtendedScore_prodMeasure` of `\widetilde{M}` under
     products and `Papers.«arxiv-2509.24710».extendedScore_prodMeasure`:
     `H_0^(d₁ + d₂)(p₁ ⊗ p₂)(x₁, x₂) = (H_0^(d₁)(p₁)(x₁), H_0^(d₂)(p₂)(x₂))`.
3. **Rotation and Translation Equivariance (`sec:product`, line 457)**:
   - Equivariance of `IsPositiveDensity`, `score`, `measureGaussianConv`,
     `regularizedExtendedScore`, `HasExtendedScore`, and `extendedScore` under rigid motions
     `y ↦ R y + v` for `R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` and
     translations `v`.

## Source correspondence

- `sec:product`, `lem:score-product`: `joinVec`, `splitVec`, `gaussianDensity_joinVec`,
  `prodMeasure`, `measureGaussianConv_prodMeasure`, `score_measureGaussianConv_prodMeasure`,
  `regularizedExtendedScore_prodMeasure`, `hasExtendedScore_prodMeasure`,
  `extendedScore_prodMeasure`.
- `sec:product` (equivariance, line 457): `isPositiveDensity_comp_linearIsometryEquiv_sub`,
  `score_comp_linearIsometryEquiv_sub`, `measureGaussianConv_map_rigid`,
  `score_measureGaussianConv_map_rigid`, `regularizedExtendedScore_map_rigid`,
  `hasExtendedScore_map_rigid_iff`, `extendedScore_map_rigid`.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace
open scoped Gradient

@[expose] public section

noncomputable section

/-! ### 1. Coordinate splitting and product measures on `EuclideanSpace ℝ (Fin (d₁ + d₂))` -/

/-- Concatenate `x₁ : EuclideanSpace ℝ (Fin d₁)` and `x₂ : EuclideanSpace ℝ (Fin d₂)` into a
vector `(x₁, x₂) : EuclideanSpace ℝ (Fin (d₁ + d₂))`. -/
def joinVec {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp x₁) (WithLp.ofLp x₂))

theorem joinVec_def {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    joinVec x₁ x₂ = WithLp.toLp 2 (Fin.append (WithLp.ofLp x₁) (WithLp.ofLp x₂)) :=
  rfl

@[simp]
theorem joinVec_castAdd {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    joinVec x₁ x₂ (Fin.castAdd d₂ i) = x₁ i := by
  simp [joinVec_def]

@[simp]
theorem joinVec_natAdd {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    joinVec x₁ x₂ (Fin.natAdd d₁ j) = x₂ j := by
  simp [joinVec_def]

/-- Split a vector `x : EuclideanSpace ℝ (Fin (d₁ + d₂))` into its first `d₁` coordinates and its
last `d₂` coordinates. -/
def splitVec {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
  (WithLp.toLp 2 (fun i ↦ x (Fin.castAdd d₂ i)), WithLp.toLp 2 (fun j ↦ x (Fin.natAdd d₁ j)))

theorem splitVec_def {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    splitVec x =
      (WithLp.toLp 2 (fun i ↦ x (Fin.castAdd d₂ i)),
        WithLp.toLp 2 (fun j ↦ x (Fin.natAdd d₁ j))) :=
  rfl

@[simp]
theorem splitVec_fst_apply {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (i : Fin d₁) :
    (splitVec x).1 i = x (Fin.castAdd d₂ i) :=
  rfl

@[simp]
theorem splitVec_snd_apply {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (j : Fin d₂) :
    (splitVec x).2 j = x (Fin.natAdd d₁ j) :=
  rfl

@[simp]
theorem joinVec_splitVec {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    joinVec (splitVec x).1 (splitVec x).2 = x := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp]
theorem splitVec_joinVec {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    splitVec (joinVec x₁ x₂) = (x₁, x₂) := by
  ext <;> simp

@[simp]
theorem joinVec_zero (d₁ d₂ : ℕ) :
    joinVec (0 : EuclideanSpace ℝ (Fin d₁)) (0 : EuclideanSpace ℝ (Fin d₂)) = 0 := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp]
theorem joinVec_add {d₁ d₂ : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    joinVec (x₁ + y₁) (x₂ + y₂) = joinVec x₁ x₂ + joinVec y₁ y₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp]
theorem joinVec_sub {d₁ d₂ : ℕ} (x₁ y₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    joinVec (x₁ - y₁) (x₂ - y₂) = joinVec x₁ x₂ - joinVec y₁ y₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp]
theorem joinVec_neg {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    joinVec (-x₁) (-x₂) = -joinVec x₁ x₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

@[simp]
theorem joinVec_smul {d₁ d₂ : ℕ} (c : ℝ) (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    joinVec (c • x₁) (c • x₂) = c • joinVec x₁ x₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private def joinVecCLM (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →L[ℝ]
      EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ joinVec q.1 q.2
      map_add' := fun p q ↦ joinVec_add p.1 q.1 p.2 q.2
      map_smul' := fun c q ↦ joinVec_smul c q.1 q.2 }

private def splitVecCLM (d₁ d₂ : ℕ) :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ]
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := splitVec
      map_add' := fun x y ↦ by ext <;> simp
      map_smul' := fun c x ↦ by ext <;> simp }

/-- Concatenating coordinates `joinVec` is continuous on the product space. -/
theorem continuous_joinVec (d₁ d₂ : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      joinVec q.1 q.2) :=
  (joinVecCLM d₁ d₂).continuous

/-- Concatenating coordinates `joinVec` is a closed embedding into `ℝ^{d₁ + d₂}`. -/
theorem isClosedEmbedding_joinVec (d₁ d₂ : ℕ) :
    IsClosedEmbedding (fun q : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      joinVec q.1 q.2) := by
  let e : (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₜ
      EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    { toFun := fun q ↦ joinVec q.1 q.2
      invFun := splitVec
      left_inv := fun q ↦ splitVec_joinVec q.1 q.2
      right_inv := joinVec_splitVec
      continuous_toFun := continuous_joinVec d₁ d₂
      continuous_invFun := (splitVecCLM d₁ d₂).continuous }
  exact e.isClosedEmbedding

/-- The squared Euclidean norm splits orthogonally: `‖(x₁, x₂)‖² = ‖x₁‖² + ‖x₂‖²`. -/
theorem norm_joinVec_sq {d₁ d₂ : ℕ} (x₁ : EuclideanSpace ℝ (Fin d₁))
    (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    ‖joinVec x₁ x₂‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fin.sum_univ_add]
  simp

/-- Factorization of the isotropic Gaussian density across orthogonal coordinates:
`g_γ^(d₁ + d₂)(x₁, x₂) = g_γ^(d₁)(x₁) * g_γ^(d₂)(x₂)` for `γ > 0`. -/
theorem gaussianDensity_joinVec {d₁ d₂ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    gaussianDensity (d₁ + d₂) γ (joinVec x₁ x₂) =
      gaussianDensity d₁ γ x₁ * gaussianDensity d₂ γ x₂ := by
  have hpiγ : 0 < 2 * Real.pi * γ := mul_pos (mul_pos two_pos Real.pi_pos) hγ
  simp only [gaussianDensity_def, Nat.cast_add]
  have hexp1 : -(↑d₁ + ↑d₂ : ℝ) / 2 = -(d₁ : ℝ) / 2 + -(d₂ : ℝ) / 2 := by ring
  have hexp2 : -‖joinVec x₁ x₂‖ ^ 2 / (2 * γ) =
      -‖x₁‖ ^ 2 / (2 * γ) + -‖x₂‖ ^ 2 / (2 * γ) := by
    rw [norm_joinVec_sq]
    ring
  rw [hexp1, Real.rpow_add hpiγ, hexp2, Real.exp_add]
  ring

/-- Product measure `p₁ ⊗ p₂` on `EuclideanSpace ℝ (Fin (d₁ + d₂))` formed by pushing forward the
product measure `p₁ × p₂` along `joinVec`. -/
def prodMeasure {d₁ d₂ : ℕ} (p₁ : Measure (EuclideanSpace ℝ (Fin d₁)))
    (p₂ : Measure (EuclideanSpace ℝ (Fin d₂))) :
    Measure (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  (p₁.prod p₂).map (fun q ↦ joinVec q.1 q.2)

theorem prodMeasure_def {d₁ d₂ : ℕ} (p₁ : Measure (EuclideanSpace ℝ (Fin d₁)))
    (p₂ : Measure (EuclideanSpace ℝ (Fin d₂))) :
    prodMeasure p₁ p₂ = (p₁.prod p₂).map (fun q ↦ joinVec q.1 q.2) :=
  rfl

instance isProbabilityMeasure_prodMeasure {d₁ d₂ : ℕ}
    (p₁ : Measure (EuclideanSpace ℝ (Fin d₁))) (p₂ : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] :
    IsProbabilityMeasure (prodMeasure p₁ p₂) where
  measure_univ := by
    rw [prodMeasure_def]
    change (Measure.map (joinVecCLM d₁ d₂) (p₁.prod p₂)) Set.univ = 1
    rw [Measure.map_apply (joinVecCLM d₁ d₂).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-! ### 2. Extended score of product measures (`lem:score-product`) -/

/-- For probability measures `p₁, p₂` and `γ > 0`, the Gaussian convolution of `p₁ ⊗ p₂` factors
componentwise: `((p₁ ⊗ p₂) * g_γ)(x₁, x₂) = (p₁ * g_γ)(x₁) * (p₂ * g_γ)(x₂)`. -/
theorem measureGaussianConv_prodMeasure {d₁ d₂ : ℕ}
    (p₁ : Measure (EuclideanSpace ℝ (Fin d₁))) (p₂ : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] {γ : ℝ} (hγ : 0 < γ)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    measureGaussianConv (prodMeasure p₁ p₂) γ (joinVec x₁ x₂) =
      measureGaussianConv p₁ γ x₁ * measureGaussianConv p₂ γ x₂ := by
  rw [measureGaussianConv_def, prodMeasure_def]
  have hmeas : Measurable (fun q : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      joinVec q.1 q.2) :=
    (joinVecCLM d₁ d₂).continuous.measurable
  have haes : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin (d₁ + d₂)) ↦ gaussianDensity (d₁ + d₂) γ (joinVec x₁ x₂ - y))
      ((p₁.prod p₂).map (fun q ↦ joinVec q.1 q.2)) :=
    ((continuous_gaussianDensity hγ).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  rw [integral_map hmeas.aemeasurable haes]
  have hcongr : (fun q : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
      gaussianDensity (d₁ + d₂) γ (joinVec x₁ x₂ - joinVec q.1 q.2)) =
      fun q ↦ gaussianDensity d₁ γ (x₁ - q.1) * gaussianDensity d₂ γ (x₂ - q.2) := by
    ext q
    rw [← joinVec_sub, gaussianDensity_joinVec hγ]
  rw [hcongr, integral_prod_mul (fun y₁ ↦ gaussianDensity d₁ γ (x₁ - y₁))
      (fun y₂ ↦ gaussianDensity d₂ γ (x₂ - y₂)),
    measureGaussianConv_def, measureGaussianConv_def]

private lemma hasGradientAt_comp_clm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) {f : F → ℝ} {g : F} {x : E} (hf : HasGradientAt f g (L x)) :
    HasGradientAt (fun y ↦ f (L y)) (L.adjoint g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.comp x L.hasFDerivAt).congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- For probability measures `p₁, p₂` and `γ > 0`, the score of `(p₁ ⊗ p₂) * g_γ` splits as
`S((p₁ ⊗ p₂) * g_γ)(x₁, x₂) = (S(p₁ * g_γ)(x₁), S(p₂ * g_γ)(x₂))`. -/
theorem score_measureGaussianConv_prodMeasure {d₁ d₂ : ℕ}
    (p₁ : Measure (EuclideanSpace ℝ (Fin d₁))) (p₂ : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] {γ : ℝ} (hγ : 0 < γ)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    score (measureGaussianConv (prodMeasure p₁ p₂) γ) (joinVec x₁ x₂) =
      joinVec (score (measureGaussianConv p₁ γ) x₁) (score (measureGaussianConv p₂ γ) x₂) := by
  let f₁ : EuclideanSpace ℝ (Fin d₁) → ℝ := fun y₁ ↦ Real.log (measureGaussianConv p₁ γ y₁)
  let f₂ : EuclideanSpace ℝ (Fin d₂) → ℝ := fun y₂ ↦ Real.log (measureGaussianConv p₂ γ y₂)
  have hf₁ : HasGradientAt f₁ (score (measureGaussianConv p₁ γ) x₁) x₁ := by
    rw [score_eq_inv_smul_gradient (differentiable_measureGaussianConv p₁ hγ x₁)
      (measureGaussianConv_pos p₁ hγ x₁).ne']
    exact hasGradientAt_log_comp (differentiable_measureGaussianConv p₁ hγ x₁).hasGradientAt
      (measureGaussianConv_pos p₁ hγ x₁).ne'
  have hf₂ : HasGradientAt f₂ (score (measureGaussianConv p₂ γ) x₂) x₂ := by
    rw [score_eq_inv_smul_gradient (differentiable_measureGaussianConv p₂ hγ x₂)
      (measureGaussianConv_pos p₂ hγ x₂).ne']
    exact hasGradientAt_log_comp (differentiable_measureGaussianConv p₂ hγ x₂).hasGradientAt
      (measureGaussianConv_pos p₂ hγ x₂).ne'
  let p₁L : EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))).comp
      (splitVecCLM d₁ d₂)
  let p₂L : EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₂) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin d₁)) (EuclideanSpace ℝ (Fin d₂))).comp
      (splitVecCLM d₁ d₂)
  have hadj₁ : ∀ u₁ : EuclideanSpace ℝ (Fin d₁), p₁L.adjoint u₁ = joinVec u₁ 0 := by
    intro u₁
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, p₁L, splitVecCLM,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.coe_fst', splitVec_fst_apply]
    rw [Fin.sum_univ_add]
    simp
  have hadj₂ : ∀ u₂ : EuclideanSpace ℝ (Fin d₂), p₂L.adjoint u₂ = joinVec 0 u₂ := by
    intro u₂
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, p₂L, splitVecCLM,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, ContinuousLinearMap.coe_snd', splitVec_snd_apply]
    rw [Fin.sum_univ_add]
    simp
  have hg₁ : HasGradientAt (fun y ↦ f₁ (splitVec y).1)
      (joinVec (score (measureGaussianConv p₁ γ) x₁) 0) (joinVec x₁ x₂) := by
    have h1 : HasGradientAt (fun y ↦ f₁ (p₁L y))
        (p₁L.adjoint (score (measureGaussianConv p₁ γ) x₁)) (joinVec x₁ x₂) :=
      hasGradientAt_comp_clm p₁L (x := joinVec x₁ x₂)
        (by simpa [p₁L, splitVecCLM] using hf₁)
    rw [hadj₁] at h1
    exact h1
  have hg₂ : HasGradientAt (fun y ↦ f₂ (splitVec y).2)
      (joinVec 0 (score (measureGaussianConv p₂ γ) x₂)) (joinVec x₁ x₂) := by
    have h2 : HasGradientAt (fun y ↦ f₂ (p₂L y))
        (p₂L.adjoint (score (measureGaussianConv p₂ γ) x₂)) (joinVec x₁ x₂) :=
      hasGradientAt_comp_clm p₂L (x := joinVec x₁ x₂)
        (by simpa [p₂L, splitVecCLM] using hf₂)
    rw [hadj₂] at h2
    exact h2
  have hsum : HasGradientAt (fun y ↦ f₁ (splitVec y).1 + f₂ (splitVec y).2)
      (joinVec (score (measureGaussianConv p₁ γ) x₁) (score (measureGaussianConv p₂ γ) x₂))
      (joinVec x₁ x₂) := by
    have hadd :
        joinVec (score (measureGaussianConv p₁ γ) x₁) 0 +
          joinVec 0 (score (measureGaussianConv p₂ γ) x₂) =
        joinVec (score (measureGaussianConv p₁ γ) x₁) (score (measureGaussianConv p₂ γ) x₂) := by
      rw [← joinVec_add, add_zero, zero_add]
    rw [hasGradientAt_iff_hasFDerivAt, ← hadd, map_add]
    exact (hasGradientAt_iff_hasFDerivAt.mp hg₁).add (hasGradientAt_iff_hasFDerivAt.mp hg₂)
  have hfun : (fun y ↦ Real.log (measureGaussianConv (prodMeasure p₁ p₂) γ y)) =
      fun y ↦ f₁ (splitVec y).1 + f₂ (splitVec y).2 := by
    ext y
    have hy : y = joinVec (splitVec y).1 (splitVec y).2 := (joinVec_splitVec y).symm
    conv_lhs => rw [hy, measureGaussianConv_prodMeasure p₁ p₂ hγ]
    rw [Real.log_mul (measureGaussianConv_pos p₁ hγ _).ne' (measureGaussianConv_pos p₂ hγ _).ne']
  rw [score_def, hfun]
  exact hsum.gradient

/-- For probability measures `p₁, p₂` and `γ > 0`, the regularized extended score splits
componentwise: `H_γ^(d₁ + d₂)(p₁ ⊗ p₂)(x₁, x₂) = (H_γ^(d₁)(p₁)(x₁), H_γ^(d₂)(p₂)(x₂))`. -/
theorem regularizedExtendedScore_prodMeasure {d₁ d₂ : ℕ}
    (p₁ : Measure (EuclideanSpace ℝ (Fin d₁))) (p₂ : Measure (EuclideanSpace ℝ (Fin d₂)))
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂] {γ : ℝ} (hγ : 0 < γ)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    regularizedExtendedScore (prodMeasure p₁ p₂) γ (joinVec x₁ x₂) =
      joinVec (regularizedExtendedScore p₁ γ x₁) (regularizedExtendedScore p₂ γ x₂) := by
  have hev : (fun t ↦ score (measureGaussianConv (prodMeasure p₁ p₂) t) (joinVec x₁ x₂)) =ᶠ[nhds γ]
      (fun t ↦ (joinVecCLM d₁ d₂)
        (score (measureGaussianConv p₁ t) x₁, score (measureGaussianConv p₂ t) x₂)) := by
    filter_upwards [lt_mem_nhds hγ] with t ht
    exact score_measureGaussianConv_prodMeasure p₁ p₂ ht x₁ x₂
  have hd₁ : HasDerivAt (fun t ↦ score (measureGaussianConv p₁ t) x₁)
      (deriv (fun t ↦ score (measureGaussianConv p₁ t) x₁) γ) γ :=
    (differentiableAt_score_measureGaussianConv_gamma p₁ hγ x₁).hasDerivAt
  have hd₂ : HasDerivAt (fun t ↦ score (measureGaussianConv p₂ t) x₂)
      (deriv (fun t ↦ score (measureGaussianConv p₂ t) x₂) γ) γ :=
    (differentiableAt_score_measureGaussianConv_gamma p₂ hγ x₂).hasDerivAt
  have hd12 : HasFDerivAt
      (fun t ↦ (score (measureGaussianConv p₁ t) x₁, score (measureGaussianConv p₂ t) x₂)) _ γ :=
    hd₁.prodMk hd₂
  have hderiv :
      deriv (fun t ↦ score (measureGaussianConv (prodMeasure p₁ p₂) t) (joinVec x₁ x₂)) γ =
      joinVec (deriv (fun t ↦ score (measureGaussianConv p₁ t) x₁) γ)
        (deriv (fun t ↦ score (measureGaussianConv p₂ t) x₂) γ) := by
    rw [hev.deriv_eq]
    have hcomp := ((joinVecCLM d₁ d₂).hasFDerivAt.comp_hasDerivAt γ hd12.hasDerivAt).deriv
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul] at hcomp
    exact hcomp
  rw [regularizedExtendedScore_def, score_measureGaussianConv_prodMeasure p₁ p₂ hγ x₁ x₂, hderiv,
    ← joinVec_smul, ← joinVec_smul, ← joinVec_add, regularizedExtendedScore_def,
    regularizedExtendedScore_def]

/-- Lemma A.1 (`lem:score-product`), part 1: if `p₁ ∈ \widetilde{M}(ℝ^{d₁})` and
`p₂ ∈ \widetilde{M}(ℝ^{d₂})`, then `p₁ ⊗ p₂ ∈ \widetilde{M}(ℝ^{d₁ + d₂})`. -/
theorem hasExtendedScore_prodMeasure {d₁ d₂ : ℕ}
    {p₁ : Measure (EuclideanSpace ℝ (Fin d₁))} {p₂ : Measure (EuclideanSpace ℝ (Fin d₂))}
    (hp₁ : HasExtendedScore p₁) (hp₂ : HasExtendedScore p₂) :
    HasExtendedScore (prodMeasure p₁ p₂) := by
  have := hp₁.isProbabilityMeasure
  have := hp₂.isProbabilityMeasure
  refine ⟨inferInstance, fun x ↦ ?_⟩
  refine ⟨joinVec (extendedScore p₁ (splitVec x).1) (extendedScore p₂ (splitVec x).2), ?_⟩
  have h1 := hp₁.tendsto_regularizedExtendedScore (splitVec x).1
  have h2 := hp₂.tendsto_regularizedExtendedScore (splitVec x).2
  have hprod := (joinVecCLM d₁ d₂).continuous.continuousAt.tendsto.comp (h1.prodMk_nhds h2)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  have hx : x = joinVec (splitVec x).1 (splitVec x).2 := (joinVec_splitVec x).symm
  conv_rhs => rw [hx]
  exact (regularizedExtendedScore_prodMeasure p₁ p₂ hγ (splitVec x).1 (splitVec x).2).symm

/-- Lemma A.1 (`lem:score-product`), part 2: for `p₁ ∈ \widetilde{M}(ℝ^{d₁})` and
`p₂ ∈ \widetilde{M}(ℝ^{d₂})`,
`H_0^(d₁ + d₂)(p₁ ⊗ p₂)(x₁, x₂) = (H_0^(d₁)(p₁)(x₁), H_0^(d₂)(p₂)(x₂))`. -/
theorem extendedScore_prodMeasure {d₁ d₂ : ℕ}
    {p₁ : Measure (EuclideanSpace ℝ (Fin d₁))} {p₂ : Measure (EuclideanSpace ℝ (Fin d₂))}
    (hp₁ : HasExtendedScore p₁) (hp₂ : HasExtendedScore p₂)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    extendedScore (prodMeasure p₁ p₂) (joinVec x₁ x₂) =
      joinVec (extendedScore p₁ x₁) (extendedScore p₂ x₂) := by
  have := hp₁.isProbabilityMeasure
  have := hp₂.isProbabilityMeasure
  apply extendedScore_eq_of_tendsto
  have h1 := hp₁.tendsto_regularizedExtendedScore x₁
  have h2 := hp₂.tendsto_regularizedExtendedScore x₂
  have hprod := (joinVecCLM d₁ d₂).continuous.continuousAt.tendsto.comp (h1.prodMk_nhds h2)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (regularizedExtendedScore_prodMeasure p₁ p₂ hγ x₁ x₂).symm

/-! ### 3. Rotation and translation equivariance (`sec:product`, line 457) -/

/-- Pushing forward a positive `C¹` density `p ∈ P(ℝ^d)` under a rigid motion `y ↦ R y + v`
preserves membership in `P(ℝ^d)`: `y ↦ p (R⁻¹ (y - v))` lies in `P(ℝ^d)`. -/
theorem isPositiveDensity_comp_linearIsometryEquiv_sub {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) :
    IsPositiveDensity fun y ↦ p (R.symm (y - v)) := by
  refine ⟨?_, ?_, fun y ↦ hp.pos (R.symm (y - v))⟩
  · have hlin : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin d) ↦ R.symm (y - v)) :=
      R.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
        (contDiff_id.sub contDiff_const)
    exact hp.contDiff.comp hlin
  · have hshift : ∫ y, p (R.symm (y - v)) = ∫ y, p (R.symm y) := by
      simpa [sub_eq_add_neg] using
        integral_add_right_eq_self (μ := volume) (fun y ↦ p (R.symm y)) (-v)
    have hrot : ∫ y, p (R.symm y) = ∫ z, p z :=
      R.symm.measurePreserving.integral_comp R.symm.toHomeomorph.measurableEmbedding p
    rw [hshift, hrot, hp.integral_eq_one]

private lemma hasGradientAt_comp_linearIsometryEquiv_sub {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d)} (x : EuclideanSpace ℝ (Fin d))
    (hf : HasGradientAt f g (R.symm (x - v))) :
    HasGradientAt (fun y ↦ f (R.symm (y - v))) (R g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ R.symm (y - v)) L x :=
    L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const v)
  refine (hf.comp x hsub).congr_fderiv ?_
  ext w
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, L]
  exact (R.inner_map_eq_flip g w).symm

/-- Equivariance of the standard score under rigid motions: if `p` is differentiable and nonzero
at `R⁻¹(x - v)`, then `S(p ∘ R⁻¹(· - v))(x) = R(S(p)(R⁻¹(x - v)))`. -/
theorem score_comp_linearIsometryEquiv_sub {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p (R.symm (x - v)))
    (hne : p (R.symm (x - v)) ≠ 0) :
    score (fun y ↦ p (R.symm (y - v))) x = R (score p (R.symm (x - v))) := by
  have hg : HasGradientAt (fun y ↦ Real.log (p (R.symm (y - v))))
      (R (score p (R.symm (x - v)))) x := by
    refine hasGradientAt_comp_linearIsometryEquiv_sub (f := fun z ↦ Real.log (p z)) R v x ?_
    rw [score_eq_inv_smul_gradient hp hne]
    exact hasGradientAt_log_comp hp.hasGradientAt hne
  exact hg.gradient

/-- Equivariance of the standard score under rigid motions for `p ∈ P(ℝ^d)`. -/
theorem IsPositiveDensity.score_comp_linearIsometryEquiv_sub {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x : EuclideanSpace ℝ (Fin d)) :
    score (fun y ↦ p (R.symm (y - v))) x = R (score p (R.symm (x - v))) :=
  Papers.arxiv_2509_24710.score_comp_linearIsometryEquiv_sub R v
    (hp.differentiableAt _) (hp.ne_zero _)

/-- Rigid-motion equivariance of the standard score evaluated at `R y + v`. -/
theorem score_comp_linearIsometryEquiv_sub_apply {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} (hp : DifferentiableAt ℝ p y) (hne : p y ≠ 0) :
    score (fun z ↦ p (R.symm (z - v))) (R y + v) = R (score p y) := by
  have hy : R.symm ((R y + v) - v) = y := by
    rw [add_sub_cancel_right, R.symm_apply_apply]
  have h := score_comp_linearIsometryEquiv_sub R v (x := R y + v) (by rwa [hy]) (by rwa [hy])
  rwa [hy] at h

/-- Rigid-motion equivariance of the standard score for `p ∈ P(ℝ^d)` evaluated at `R y + v`. -/
theorem IsPositiveDensity.score_comp_linearIsometryEquiv_sub_apply {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (y : EuclideanSpace ℝ (Fin d)) :
    score (fun z ↦ p (R.symm (z - v))) (R y + v) = R (score p y) :=
  Papers.arxiv_2509_24710.score_comp_linearIsometryEquiv_sub_apply R v
    (hp.differentiableAt y) (hp.ne_zero y)

/-- Pure rotation equivariance of the standard score for `p ∈ P(ℝ^d)`. -/
theorem IsPositiveDensity.score_comp_linearIsometryEquiv {d : ℕ}
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : IsPositiveDensity p)
    (x : EuclideanSpace ℝ (Fin d)) :
    score (fun y ↦ p (R.symm y)) x = R (score p (R.symm x)) := by
  simpa using hp.score_comp_linearIsometryEquiv_sub R 0 x

/-- Pure translation equivariance of the standard score for `p ∈ P(ℝ^d)`. -/
theorem IsPositiveDensity.score_comp_sub_const {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) (x : EuclideanSpace ℝ (Fin d)) :
    score (fun y ↦ p (y - v)) x = score p (x - v) :=
  hp.score_comp_linearIsometryEquiv_sub (LinearIsometryEquiv.refl ℝ _) v x

/-- Isotropic Gaussian convolution commutes with rigid motions:
`((p_* (y ↦ R y + v)) * g_γ)(x) = (p * g_γ)(R⁻¹(x - v))`. -/
theorem measureGaussianConv_map_rigid {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d)))
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    measureGaussianConv (p.map (fun y ↦ R y + v)) γ x =
      measureGaussianConv p γ (R.symm (x - v)) := by
  have hcont_map : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ R y + v) :=
    R.continuous.add continuous_const
  have hcont_int : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ gaussianDensity d γ (x - y)) := by
    simp_rw [gaussianDensity_def]
    fun_prop
  rw [measureGaussianConv_def, integral_map hcont_map.measurable.aemeasurable
    hcont_int.aestronglyMeasurable, measureGaussianConv_def]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hdiff : x - (R y + v) = R (R.symm (x - v) - y) := by
    rw [map_sub, R.apply_symm_apply]
    abel
  rw [hdiff, gaussianDensity_def, gaussianDensity_def, R.norm_map]

/-- The score of a Gaussian-convolved finite measure is equivariant under rigid motions:
`S((p_* (y ↦ R y + v)) * g_γ)(x) = R(S(p * g_γ)(R⁻¹(x - v)))`. -/
theorem score_measureGaussianConv_map_rigid {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure p]
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    score (measureGaussianConv (p.map (fun y ↦ R y + v)) γ) x =
      R (score (measureGaussianConv p γ) (R.symm (x - v))) := by
  have hfun : measureGaussianConv (p.map (fun y ↦ R y + v)) γ =
      fun z ↦ measureGaussianConv p γ (R.symm (z - v)) :=
    funext fun z ↦ measureGaussianConv_map_rigid p R v γ z
  rw [hfun]
  by_cases hp0 : p = 0
  · subst hp0
    have hzero : measureGaussianConv (0 : Measure (EuclideanSpace ℝ (Fin d))) γ = fun _ ↦ 0 := by
      ext z
      simp [measureGaussianConv_def]
    simp [hzero, score_def]
  · have hpos : measureGaussianConv p γ (R.symm (x - v)) ≠ 0 := by
      rw [measureGaussianConv_def]
      refine ne_of_gt ?_
      rw [integral_pos_iff_support_of_nonneg (fun y ↦ gaussianDensity_nonneg hγ _)
        (integrable_gaussianDensity_sub p hγ _)]
      have hsupp : Function.support (fun y ↦ gaussianDensity d γ (R.symm (x - v) - y)) =
          Set.univ := by
        ext y
        simp [gaussianDensity_ne_zero hγ]
      rw [hsupp]
      exact Measure.measure_univ_pos.mpr hp0
    exact score_comp_linearIsometryEquiv_sub R v
      (differentiable_measureGaussianConv p hγ (R.symm (x - v))) hpos

/-- The regularized extended score `H_γ` is equivariant under rigid motions:
`H_γ(p_* (y ↦ R y + v))(x) = R(H_γ(p)(R⁻¹(x - v)))`. -/
theorem regularizedExtendedScore_map_rigid {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure p]
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regularizedExtendedScore (p.map (fun y ↦ R y + v)) γ x =
      R (regularizedExtendedScore p γ (R.symm (x - v))) := by
  have hev : (fun t ↦ score (measureGaussianConv (p.map (fun y ↦ R y + v)) t) x) =ᶠ[nhds γ]
      (fun t ↦ (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d)) (score (measureGaussianConv p t) (R.symm (x - v)))) := by
    filter_upwards [lt_mem_nhds hγ] with t ht
    exact score_measureGaussianConv_map_rigid p R v ht x
  have hd := differentiableAt_score_measureGaussianConv_gamma p hγ (R.symm (x - v))
  have hderiv : deriv (fun t ↦ score (measureGaussianConv (p.map (fun y ↦ R y + v)) t) x) γ =
      R (deriv (fun t ↦ score (measureGaussianConv p t) (R.symm (x - v))) γ) := by
    rw [hev.deriv_eq]
    exact ((R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)).hasFDerivAt.comp_hasDerivAt γ hd.hasDerivAt).deriv
  rw [regularizedExtendedScore_def, score_measureGaussianConv_map_rigid p R v hγ x, hderiv,
    regularizedExtendedScore_def, map_add, map_smul, map_smul]

/-- Membership in `\widetilde{M}(ℝ^d)` is preserved under pushforward by a rigid motion
`y ↦ R y + v`. -/
theorem HasExtendedScore.map_rigid {d : ℕ} {p : Measure (EuclideanSpace ℝ (Fin d))}
    (hp : HasExtendedScore p)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasExtendedScore (p.map (fun y ↦ R y + v)) := by
  have := hp.isProbabilityMeasure
  have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ R y + v) :=
    (R.continuous.add continuous_const).measurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance,
    fun x ↦ ?_⟩
  refine ⟨R (extendedScore p (R.symm (x - v))), ?_⟩
  have hlim := R.continuous.continuousAt.tendsto.comp
    (hp.tendsto_regularizedExtendedScore (R.symm (x - v)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (regularizedExtendedScore_map_rigid p R v hγ x).symm

/-- A probability measure `p` belongs to `\widetilde{M}(ℝ^d)` if and only if its rigid pushforward
`p_* (y ↦ R y + v)` does. -/
theorem hasExtendedScore_map_rigid_iff {d : ℕ}
    (p : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure p]
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    HasExtendedScore (p.map (fun y ↦ R y + v)) ↔ HasExtendedScore p := by
  constructor
  · intro hp_map
    refine ⟨inferInstance, fun y ↦ ?_⟩
    obtain ⟨L, hL⟩ := hp_map.2 (R y + v)
    refine ⟨R.symm L, ?_⟩
    have hlim := R.symm.continuous.continuousAt.tendsto.comp hL
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
    have hy : R.symm ((R y + v) - v) = y := by
      rw [add_sub_cancel_right, R.symm_apply_apply]
    simp only [Function.comp_apply]
    rw [regularizedExtendedScore_map_rigid p R v hγ (R y + v), hy, R.symm_apply_apply]
  · exact fun hp ↦ hp.map_rigid R v

/-- Rigid-motion equivariance of the limiting extended score `H_0`:
`H_0(p_* (y ↦ R y + v))(x) = R(H_0(p)(R⁻¹(x - v)))`. -/
theorem extendedScore_map_rigid {d : ℕ} {p : Measure (EuclideanSpace ℝ (Fin d))}
    (hp : HasExtendedScore p)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (p.map (fun y ↦ R y + v)) x = R (extendedScore p (R.symm (x - v))) := by
  have := hp.isProbabilityMeasure
  apply extendedScore_eq_of_tendsto
  have hlim := R.continuous.continuousAt.tendsto.comp
    (hp.tendsto_regularizedExtendedScore (R.symm (x - v)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ (hγ : 0 < γ)
  exact (regularizedExtendedScore_map_rigid p R v hγ x).symm

/-- Rigid-motion equivariance of `H_0` evaluated at `R y + v`:
`H_0(p_* (z ↦ R z + v))(R y + v) = R(H_0(p)(y))`. -/
theorem extendedScore_map_rigid_apply {d : ℕ} {p : Measure (EuclideanSpace ℝ (Fin d))}
    (hp : HasExtendedScore p)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    extendedScore (p.map (fun z ↦ R z + v)) (R y + v) = R (extendedScore p y) := by
  rw [extendedScore_map_rigid hp R v (R y + v), add_sub_cancel_right, R.symm_apply_apply]

/-- Pure rotation preservation of `\widetilde{M}(ℝ^d)`. -/
theorem hasExtendedScore_map_linearIsometryEquiv {d : ℕ}
    {p : Measure (EuclideanSpace ℝ (Fin d))} (hp : HasExtendedScore p)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    HasExtendedScore (p.map R) := by
  simpa using hp.map_rigid R 0

/-- Pure rotation equivariance of `H_0`: `H_0(p_* R)(x) = R(H_0(p)(R⁻¹ x))`. -/
theorem extendedScore_map_linearIsometryEquiv {d : ℕ}
    {p : Measure (EuclideanSpace ℝ (Fin d))} (hp : HasExtendedScore p)
    (R : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (p.map R) x = R (extendedScore p (R.symm x)) := by
  simpa using extendedScore_map_rigid hp R 0 x

/-- Pure translation preservation of `\widetilde{M}(ℝ^d)`. -/
theorem hasExtendedScore_map_add_const {d : ℕ}
    {p : Measure (EuclideanSpace ℝ (Fin d))} (hp : HasExtendedScore p)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasExtendedScore (p.map (fun y ↦ y + v)) := by
  simpa using hp.map_rigid (LinearIsometryEquiv.refl ℝ _) v

/-- Pure translation equivariance of `H_0`: `H_0(p_* (· + v))(x) = H_0(p)(x - v)`. -/
theorem extendedScore_map_add_const {d : ℕ}
    {p : Measure (EuclideanSpace ℝ (Fin d))} (hp : HasExtendedScore p)
    (v x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (p.map (fun y ↦ y + v)) x = extendedScore p (x - v) :=
  extendedScore_map_rigid hp (LinearIsometryEquiv.refl ℝ _) v x

end

end

end Papers.arxiv_2509_24710
