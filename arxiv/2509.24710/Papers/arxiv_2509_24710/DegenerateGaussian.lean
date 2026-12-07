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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2509_24710.DensityExtension
public import Papers.arxiv_2509_24710.GaussianSemigroup
public import Papers.arxiv_2509_24710.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Block
import TauCeti.MeasureTheory.Measure.Support

/-!
# Degenerate Distributions and Canonical Multivariate Gaussians

This module formalizes the degenerate product-measure corollaries and canonical multivariate
Gaussian score identities from Appendix A.1 (`sec:product`) of `arXiv:2509.24710v3`,
building on `Papers.«arxiv-2509.24710».DensityExtension`,
`Papers.«arxiv-2509.24710».GaussianSemigroup`, and `Papers.«arxiv-2509.24710».ProductMeasure`:

1. **Degenerate Distributions on Affine Subspaces**: `hasExtendedScore_prodMeasure_dirac_zero`,
   `extendedScore_prodMeasure_dirac_zero`, `extendedScore_densityMeasure_prodMeasure_dirac_zero`,
   `hasExtendedScore_affineSubspace_densityMeasure_prod_dirac_zero`,
   `extendedScore_affineSubspace_densityMeasure_prod_dirac_zero`, and
   `support_map_rigid_densityMeasure_prod_dirac_zero` — support and extended score
   `H_0((p₁ ⊗ δ_{d₂})_* (y ↦ R y + v))(R(x₁, x₂) + v) = R(S(p₁)(x₁), -x₂)`.
2. **Canonical Multivariate Gaussians & Degenerate Consistency**:
   `isPositiveDensity_multivariateGaussianPDFReal`, `densityMeasure_multivariateGaussianPDFReal`,
   `score_multivariateGaussianPDFReal`, `hasExtendedScore_multivariateGaussian`,
   `extendedScore_multivariateGaussian`, `hasExtendedScore_multivariateGaussian_prod_dirac_zero`,
   `extendedScore_multivariateGaussian_prod_dirac_zero`, `score_multivariateGaussian_fromBlocks_eq`,
   `extendedScore_multivariateGaussian_prod_dirac_zero_eq_fromBlocks`,
   `extendedScore_multivariateGaussian_prod_dirac_zero_eq_score_fromBlocks`, and
   `exists_degenerate_multivariateGaussian_witness` — showing
   `H_0(N(μ₁, S₁) ⊗ δ_{d₂})(x₁, x₂) = (-S₁⁻¹(x₁ - μ₁), -x₂) = S(N((μ₁, 0), diag(S₁, I_{d₂})))`.

## Source correspondence

- `sec:product` (`arxiv-v2.tex`): all declarations in this module.
-/

namespace Papers.arxiv_2509_24710

open MeasureTheory Filter Topology InnerProductSpace
open scoped Gradient

public section

noncomputable section

/-! ### 1. Degenerate distributions and affine-subspace support (`sec:product`, lines 457–466) -/

/-- If `p₁ ∈ \widetilde{M}(ℝ^{d₁})`, then the degenerate product `p₁ ⊗ δ_{d₂}` supported on
`ℝ^{d₁} × {0_{d₂}}` belongs to `\widetilde{M}(ℝ^{d₁ + d₂})`. -/
theorem hasExtendedScore_prodMeasure_dirac_zero {d₁ : ℕ} (d₂ : ℕ)
    {p₁ : Measure (EuclideanSpace ℝ (Fin d₁))} (hp₁ : HasExtendedScore p₁) :
    HasExtendedScore (prodMeasure p₁ (Measure.dirac (0 : EuclideanSpace ℝ (Fin d₂)))) :=
  hasExtendedScore_prodMeasure hp₁ (hasExtendedScore_dirac d₂ 0)

/-- Degenerate distribution corollary (`sec:product`): for `p₁ ∈ \widetilde{M}(ℝ^{d₁})`,
`H_0^d(p₁ ⊗ δ_{d₂})(x₁, x₂) = (H_0^(d₁)(p₁)(x₁), -x₂)`. -/
theorem extendedScore_prodMeasure_dirac_zero {d₁ d₂ : ℕ}
    {p₁ : Measure (EuclideanSpace ℝ (Fin d₁))} (hp₁ : HasExtendedScore p₁)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    extendedScore (prodMeasure p₁ (Measure.dirac 0)) (joinVec x₁ x₂) =
      joinVec (extendedScore p₁ x₁) (-x₂) := by
  rw [extendedScore_prodMeasure hp₁ (hasExtendedScore_dirac d₂ 0) x₁ x₂, extendedScore_dirac_zero]

/-- Unconditional degenerate distribution corollary for positive `C¹` densities (`sec:product`,
line 464): combining Lemma 3.2 and Lemma A.1 yields
`H_0^d(p₁ ⊗ δ_{d₂})(x₁, x₂) = (S^(d₁)(p₁)(x₁), -x₂)` for any `p₁ ∈ P(ℝ^{d₁})`. -/
theorem extendedScore_densityMeasure_prodMeasure_dirac_zero {d₁ d₂ : ℕ}
    {p₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} (hp₁ : IsPositiveDensity p₁)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    extendedScore (prodMeasure (densityMeasure p₁) (Measure.dirac 0)) (joinVec x₁ x₂) =
      joinVec (score p₁ x₁) (-x₂) := by
  rw [extendedScore_prodMeasure_dirac_zero (hasExtendedScore_densityMeasure hp₁) x₁ x₂,
    extendedScore_densityMeasure_apply hp₁ x₁]

/-- Affine-subspace degenerate distribution corollary (`sec:product`, line 457): any rigid
pushforward of `p₁ ⊗ δ_{d₂}` with `p₁ ∈ P(ℝ^{d₁})` belongs to `\widetilde{M}(ℝ^{d₁ + d₂})`. -/
theorem hasExtendedScore_affineSubspace_densityMeasure_prod_dirac_zero {d₁ d₂ : ℕ}
    {p₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} (hp₁ : IsPositiveDensity p₁)
    (R : EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (v : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    HasExtendedScore ((prodMeasure (densityMeasure p₁)
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin d₂)))).map (fun y ↦ R y + v)) :=
  (hasExtendedScore_prodMeasure_dirac_zero d₂ (hasExtendedScore_densityMeasure hp₁)).map_rigid R v

/-- Affine-subspace degenerate distribution extended score (`sec:product`, line 457):
`H_0^d((p₁ ⊗ δ_{d₂})_* (y ↦ R y + v))(R(x₁, x₂) + v) = R(S^(d₁)(p₁)(x₁), -x₂)`. -/
theorem extendedScore_affineSubspace_densityMeasure_prod_dirac_zero {d₁ d₂ : ℕ}
    {p₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} (hp₁ : IsPositiveDensity p₁)
    (R : EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (v : EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    extendedScore ((prodMeasure (densityMeasure p₁)
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin d₂)))).map (fun y ↦ R y + v))
      (R (joinVec x₁ x₂) + v) = R (joinVec (score p₁ x₁) (-x₂)) := by
  have hp := hasExtendedScore_prodMeasure_dirac_zero d₂ (hasExtendedScore_densityMeasure hp₁)
  rw [extendedScore_map_rigid_apply hp R v (joinVec x₁ x₂),
    extendedScore_densityMeasure_prodMeasure_dirac_zero hp₁ x₁ x₂]

private lemma densityMeasure_pos_of_isOpen {d : ℕ} {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : IsPositiveDensity p) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (hne : U.Nonempty) :
    0 < densityMeasure p U := by
  rw [densityMeasure_apply p hU.measurableSet]
  refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (p x)) :=
    hp.continuous.measurable.ennreal_ofReal
  have hae : (fun x ↦ ENNReal.ofReal (p x)) =ᵐ[volume.restrict U] 0 :=
    (lintegral_eq_zero_iff hmeas).mp hzero
  have hset : {x | ENNReal.ofReal (p x) ≠ 0} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hp.pos x)).ne'
  have hzero_u : volume.restrict U Set.univ = 0 := by
    rw [← hset]
    exact ae_iff.mp hae
  rw [Measure.restrict_apply_univ] at hzero_u
  exact (hU.measure_pos volume hne).ne' hzero_u

private lemma support_prod_densityMeasure_dirac_zero {d₁ d₂ : ℕ}
    {p₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} (hp₁ : IsPositiveDensity p₁) :
    ((densityMeasure p₁).prod (Measure.dirac (0 : EuclideanSpace ℝ (Fin d₂)))).support =
      Set.univ ×ˢ {(0 : EuclideanSpace ℝ (Fin d₂))} := by
  have : IsProbabilityMeasure (densityMeasure p₁) := hp₁.isProbabilityMeasure_densityMeasure
  ext ⟨x₁, x₂⟩
  rw [Measure.mem_support_iff_forall]
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · intro h
    by_contra hx₂
    have hopen : IsOpen (Set.univ ×ˢ ({(0 : EuclideanSpace ℝ (Fin d₂))}ᶜ)) :=
      (isOpen_univ : IsOpen (Set.univ : Set (EuclideanSpace ℝ (Fin d₁)))).prod
        isClosed_singleton.isOpen_compl
    have hmem : (x₁, x₂) ∈ Set.univ ×ˢ ({(0 : EuclideanSpace ℝ (Fin d₂))}ᶜ) := ⟨trivial, hx₂⟩
    have hpos := h _ (hopen.mem_nhds hmem)
    rw [Measure.prod_prod, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
      at hpos
    simp at hpos
  · rintro rfl W hW
    obtain ⟨U, V, hU, hxU, hV, hxV, hUV⟩ := mem_nhds_prod_iff'.mp hW
    have hpos₁ : 0 < densityMeasure p₁ U := densityMeasure_pos_of_isOpen hp₁ hU ⟨x₁, hxU⟩
    have hpos₂ : 0 < Measure.dirac (0 : EuclideanSpace ℝ (Fin d₂)) V := by
      rw [Measure.dirac_apply' _ hV.measurableSet, Set.indicator_of_mem hxV]
      exact zero_lt_one
    have hprod_pos :
        0 < ((densityMeasure p₁).prod (Measure.dirac (0 : EuclideanSpace ℝ (Fin d₂))))
          (U ×ˢ V) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos hpos₁.ne' hpos₂.ne'
    exact hprod_pos.trans_le (measure_mono hUV)

/-- Topological support of the rigid-motion pushforward of `p₁ ⊗ δ_{d₂}` (`sec:product`, line 457):
for `p₁ ∈ P(ℝ^{d₁})`, `(p₁ ⊗ δ_{d₂})_* (y ↦ R y + v)` is supported on the `d₁`-dimensional affine
subspace `{R(x₁, 0) + v : x₁ ∈ ℝ^{d₁}}`. -/
theorem support_map_rigid_densityMeasure_prod_dirac_zero {d₁ d₂ : ℕ}
    {p₁ : EuclideanSpace ℝ (Fin d₁) → ℝ} (hp₁ : IsPositiveDensity p₁)
    (R : EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (v : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ((prodMeasure (densityMeasure p₁)
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin d₂)))).map (fun y ↦ R y + v)).support =
      Set.range (fun x₁ : EuclideanSpace ℝ (Fin d₁) ↦ R (joinVec x₁ 0) + v) := by
  let splitCLM : EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ]
      EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) :=
    LinearMap.toContinuousLinearMap
      { toFun := splitVec
        map_add' := fun x y ↦ by ext <;> simp
        map_smul' := fun c x ↦ by ext <;> simp }
  let e₁ : (EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂)) ≃ₜ
      EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    { toFun := fun q ↦ joinVec q.1 q.2
      invFun := splitVec
      left_inv := fun q ↦ splitVec_joinVec q.1 q.2
      right_inv := joinVec_splitVec
      continuous_toFun := continuous_joinVec d₁ d₂
      continuous_invFun := splitCLM.continuous }
  let e₂ : EuclideanSpace ℝ (Fin (d₁ + d₂)) ≃ₜ EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
    { toFun := fun y ↦ R y + v
      invFun := fun y ↦ R.symm (y - v)
      left_inv := fun y ↦ by simp
      right_inv := fun y ↦ by simp
      continuous_toFun := R.continuous.add continuous_const
      continuous_invFun := R.symm.continuous.comp (continuous_id.sub continuous_const) }
  change ((prodMeasure (densityMeasure p₁) (Measure.dirac 0)).map e₂).support = _
  rw [Measure.support_map_homeomorph _ e₂, prodMeasure_def]
  change e₂ '' (((densityMeasure p₁).prod (Measure.dirac 0)).map e₁).support = _
  rw [Measure.support_map_homeomorph _ e₁, support_prod_densityMeasure_dirac_zero hp₁]
  ext z
  simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
    Prod.exists, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨x₁, x₂, rfl, rfl⟩, rfl⟩
    exact ⟨x₁, rfl⟩
  · rintro ⟨x₁, rfl⟩
    exact ⟨e₁ (x₁, 0), ⟨x₁, 0, rfl, rfl⟩, rfl⟩

/-! ### 2. Canonical multivariate Gaussians (`sec:product`, lines 468–478) -/

/-- The canonical multivariate Gaussian density `TauCeti.Probability.multivariateGaussianPDFReal`
belongs to `P(ℝ^d)` whenever `S` is positive definite. -/
theorem isPositiveDensity_multivariateGaussianPDFReal {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsPositiveDensity (TauCeti.Probability.multivariateGaussianPDFReal μ S) := by
  refine ⟨?_, ?_, TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ⟩
  · have hfun : TauCeti.Probability.multivariateGaussianPDFReal μ S =
        fun x ↦ (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-inner ℝ (x - μ)
            ((Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap (x - μ)) / 2) :=
      TauCeti.Probability.multivariateGaussianPDFReal_def μ S
    rw [hfun]
    have hsub : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ x - μ) :=
      contDiff_id.sub contDiff_const
    have hlin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
        (Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap (x - μ)) :=
      (Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap.contDiff.comp hsub
    exact contDiff_const.mul (((hsub.inner ℝ hlin).neg.div_const 2).exp)
  · have hl : ∫⁻ x, TauCeti.Probability.multivariateGaussianPDF μ S x ∂volume = 1 := by
      rw [← Measure.restrict_univ (μ := volume),
        ← withDensity_apply (TauCeti.Probability.multivariateGaussianPDF μ S) MeasurableSet.univ,
        ← TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ, measure_univ]
    have hfin : HasFiniteIntegral (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume := by
      rw [hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S))]
      simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
      rw [hl]
      exact ENNReal.one_lt_top
    have hint : Integrable (TauCeti.Probability.multivariateGaussianPDFReal μ S) volume :=
      ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable, hfin⟩
    have heq : ENNReal.ofReal (∫ x, TauCeti.Probability.multivariateGaussianPDFReal μ S x) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ S))]
      simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
      exact hl
    exact ENNReal.ofReal_eq_one.mp heq

/-- For `S.PosDef`, the `densityMeasure` of `TauCeti.Probability.multivariateGaussianPDFReal μ S`
coincides with `ProbabilityTheory.multivariateGaussian μ S`. -/
theorem densityMeasure_multivariateGaussianPDFReal {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    densityMeasure (TauCeti.Probability.multivariateGaussianPDFReal μ S) =
      ProbabilityTheory.multivariateGaussian μ S := by
  rw [densityMeasure_def, TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
    TauCeti.Probability.multivariateGaussianPDF_def]

/-- The standard score of the canonical multivariate Gaussian density with `S.PosDef` is
`S(N(μ, S))(x) = -S⁻¹(x - μ)`. -/
theorem score_multivariateGaussianPDFReal {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    score (TauCeti.Probability.multivariateGaussianPDFReal μ S) x =
      -Matrix.toEuclideanLin S⁻¹ (x - μ) := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin S⁻¹).toContinuousLinearMap
  have hA_symm : ∀ u v : EuclideanSpace ℝ (Fin d), inner ℝ u (A v) = inner ℝ (A u) v := by
    intro u v
    have hHerm : S⁻¹.conjTranspose = S⁻¹ := hS.inv.isHermitian
    have hadj : (Matrix.toEuclideanLin S⁻¹).adjoint = Matrix.toEuclideanLin S⁻¹ := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hHerm]
    simpa [A, hadj] using LinearMap.adjoint_inner_right (Matrix.toEuclideanLin S⁻¹) u v
  have hshift : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - μ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const μ
  have hquad : HasGradientAt (fun y ↦ inner ℝ (y - μ) (A (y - μ))) ((2 : ℝ) • A (x - μ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hA : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ A (y - μ))
        (A.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) x :=
      A.hasFDerivAt.comp x hshift
    have hinner := hshift.inner ℝ hA
    refine hinner.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      InnerProductSpace.toDual_apply_apply]
    have h1 : inner ℝ (x - μ) (A v) = inner ℝ v (A (x - μ)) := by
      rw [hA_symm (x - μ) v, real_inner_comm]
    rw [h1, real_inner_smul_left, real_inner_comm (A (x - μ)) v]
    ring
  have hscale : HasGradientAt (fun y ↦ -inner ℝ (y - μ) (A (y - μ)) / 2)
      (-A (x - μ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hquad ⊢
    have h1 := hquad.const_smul (-(1 / 2 : ℝ))
    convert h1 using 1
    · ext y
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [← map_smul, smul_smul]
      norm_num
  have hexp : HasGradientAt (fun y ↦ Real.exp (-inner ℝ (y - μ) (A (y - μ)) / 2))
      ((Real.exp (-inner ℝ (x - μ) (A (x - μ)) / 2)) • (-A (x - μ))) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hscale ⊢
    refine ((Real.hasDerivAt_exp _).comp_hasFDerivAt x hscale).congr_fderiv ?_
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_smul_left]
  let c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hdens : HasGradientAt (TauCeti.Probability.multivariateGaussianPDFReal μ S)
      ((TauCeti.Probability.multivariateGaussianPDFReal μ S x) • (-A (x - μ))) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hexp ⊢
    have h1 := hexp.const_smul c
    have hfun : TauCeti.Probability.multivariateGaussianPDFReal μ S =
        fun y ↦ c * Real.exp (-inner ℝ (y - μ) (A (y - μ)) / 2) :=
      TauCeti.Probability.multivariateGaussianPDFReal_def μ S
    rw [hfun]
    convert h1 using 1
    dsimp only
    rw [← map_smul, smul_smul]
  have hne : TauCeti.Probability.multivariateGaussianPDFReal μ S x ≠ 0 :=
    (TauCeti.Probability.multivariateGaussianPDFReal_pos hS.det_pos μ x).ne'
  rw [score_eq_inv_smul_gradient hdens.differentiableAt hne,
    hdens.gradient, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rfl

/-- Every non-degenerate multivariate Gaussian `ProbabilityTheory.multivariateGaussian μ S`
with `S.PosDef` belongs to `\widetilde{M}(ℝ^d)`. -/
theorem hasExtendedScore_multivariateGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    HasExtendedScore (ProbabilityTheory.multivariateGaussian μ S) := by
  rw [← densityMeasure_multivariateGaussianPDFReal μ hS]
  exact hasExtendedScore_densityMeasure (isPositiveDensity_multivariateGaussianPDFReal μ hS)

/-- The extended score of a non-degenerate multivariate Gaussian
`ProbabilityTheory.multivariateGaussian μ S` with `S.PosDef` is
`H_0(N(μ, S))(x) = -S⁻¹(x - μ)`. -/
theorem extendedScore_multivariateGaussian {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    extendedScore (ProbabilityTheory.multivariateGaussian μ S) x =
      -Matrix.toEuclideanLin S⁻¹ (x - μ) := by
  rw [← densityMeasure_multivariateGaussianPDFReal μ hS,
    extendedScore_densityMeasure_apply (isPositiveDensity_multivariateGaussianPDFReal μ hS) x,
    score_multivariateGaussianPDFReal μ hS x]

/-- For `S₁.PosDef`, the degenerate multivariate Gaussian `N(μ₁, S₁) ⊗ δ_{d₂}` belongs to
`\widetilde{M}(ℝ^{d₁ + d₂})`. -/
theorem hasExtendedScore_multivariateGaussian_prod_dirac_zero {d₁ : ℕ} (d₂ : ℕ)
    (μ₁ : EuclideanSpace ℝ (Fin d₁)) {S₁ : Matrix (Fin d₁) (Fin d₁) ℝ} (hS₁ : S₁.PosDef) :
    HasExtendedScore (prodMeasure (ProbabilityTheory.multivariateGaussian μ₁ S₁)
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin d₂)))) :=
  hasExtendedScore_prodMeasure_dirac_zero d₂ (hasExtendedScore_multivariateGaussian μ₁ hS₁)

/-- Degenerate multivariate Gaussian corollary (`sec:product`, line 470): unconditionally for any
`S₁.PosDef`, `H_0^d(N(μ₁, S₁) ⊗ δ_{d₂})(x₁, x₂) = (-S₁⁻¹(x₁ - μ₁), -x₂)`. -/
theorem extendedScore_multivariateGaussian_prod_dirac_zero {d₁ d₂ : ℕ}
    (μ₁ : EuclideanSpace ℝ (Fin d₁)) {S₁ : Matrix (Fin d₁) (Fin d₁) ℝ} (hS₁ : S₁.PosDef)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    extendedScore (prodMeasure (ProbabilityTheory.multivariateGaussian μ₁ S₁) (Measure.dirac 0))
        (joinVec x₁ x₂) =
      joinVec (-Matrix.toEuclideanLin S₁⁻¹ (x₁ - μ₁)) (-x₂) := by
  rw [extendedScore_prodMeasure_dirac_zero (hasExtendedScore_multivariateGaussian μ₁ hS₁) x₁ x₂,
    extendedScore_multivariateGaussian μ₁ hS₁ x₁]

private lemma posDef_fromBlocks_one {d₁ d₂ : ℕ} {S₁ : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hS₁ : S₁.PosDef) :
    (Matrix.fromBlocks S₁ 0 0 (1 : Matrix (Fin d₂) (Fin d₂) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · simp [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hS₁.isHermitian).eq]
  · have hmul : (Matrix.fromBlocks S₁ 0 0 (1 : Matrix (Fin d₂) (Fin d₂) ℝ)).mulVec v =
        Sum.elim (S₁.mulVec (v ∘ Sum.inl)) (v ∘ Sum.inr) := by
      ext (i | j) <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hmul, dotProduct, Fintype.sum_sum_type]
    simp only [star_trivial, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    have h1 : 0 ≤ ∑ a₁, v (Sum.inl a₁) * S₁.mulVec (v ∘ Sum.inl) a₁ := by
      simpa [dotProduct] using hS₁.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have h2 : 0 ≤ ∑ a₂, v (Sum.inr a₂) * v (Sum.inr a₂) :=
      Finset.sum_nonneg fun a₂ _ ↦ mul_self_nonneg (v (Sum.inr a₂))
    rcases eq_or_ne (v ∘ Sum.inl) 0 with hL | hL
    · have hR : v ∘ Sum.inr ≠ 0 := by
        intro hR
        apply hv
        ext (i | j)
        · exact congr_fun hL i
        · exact congr_fun hR j
      have h2pos : 0 < ∑ a₂, v (Sum.inr a₂) * v (Sum.inr a₂) := by
        refine lt_of_le_of_ne h2 (Ne.symm fun hzero ↦ ?_)
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun a₂ _ ↦ mul_self_nonneg (v (Sum.inr a₂)))] at hzero
        apply hR
        ext a₂
        exact mul_self_eq_zero.mp (hzero a₂ (Finset.mem_univ a₂))
      linarith
    · have h1pos : 0 < ∑ a₁, v (Sum.inl a₁) * S₁.mulVec (v ∘ Sum.inl) a₁ := by
        simpa [dotProduct] using hS₁.dotProduct_mulVec_pos hL
      linarith

private lemma inv_fromBlocks_one {d₁ d₂ : ℕ} {S₁ : Matrix (Fin d₁) (Fin d₁) ℝ}
    (hS₁ : S₁.PosDef) :
    (Matrix.fromBlocks S₁ 0 0 (1 : Matrix (Fin d₂) (Fin d₂) ℝ))⁻¹ =
      Matrix.fromBlocks S₁⁻¹ 0 0 1 := by
  let _ := hS₁.isUnit.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- Score of the non-degenerate block-diagonal Gaussian `N((μ₁, 0), diag(S₁, I_{d₂}))` on `ℝ^d`
(`sec:product`, line 473):
`S(N((μ₁, 0), diag(S₁, I_{d₂})))(x₁, x₂) = (-S₁⁻¹(x₁ - μ₁), -x₂)`. -/
theorem score_multivariateGaussian_fromBlocks_eq {d₁ d₂ : ℕ}
    (μ₁ : EuclideanSpace ℝ (Fin d₁)) {S₁ : Matrix (Fin d₁) (Fin d₁) ℝ} (hS₁ : S₁.PosDef)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    score (TauCeti.Probability.multivariateGaussianPDFReal
      (joinVec μ₁ (0 : EuclideanSpace ℝ (Fin d₂)))
      (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S₁ 0 0 (1 : Matrix (Fin d₂) (Fin d₂) ℝ)))) (joinVec x₁ x₂) =
      joinVec (-Matrix.toEuclideanLin S₁⁻¹ (x₁ - μ₁)) (-x₂) := by
  let B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ := Matrix.fromBlocks S₁ 0 0 1
  let S : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv B
  have hS : S.PosDef := (posDef_fromBlocks_one hS₁).submatrix finSumFinEquiv.symm.injective
  rw [score_multivariateGaussianPDFReal _ hS]
  have hinv : S⁻¹ =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks S₁⁻¹ 0 0 1) := by
    rw [Matrix.inv_reindex, inv_fromBlocks_one hS₁]
  have hsub : joinVec x₁ x₂ - joinVec μ₁ (0 : EuclideanSpace ℝ (Fin d₂)) =
      joinVec (x₁ - μ₁) x₂ := by
    rw [← joinVec_sub, sub_zero]
  have hlin :
      Matrix.toEuclideanLin (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks S₁⁻¹ 0 0 1)) (joinVec (x₁ - μ₁) x₂) =
      joinVec (Matrix.toEuclideanLin S₁⁻¹ (x₁ - μ₁)) x₂ := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
        joinVec_castAdd, WithLp.ofLp_toLp]
      rw [Fin.sum_univ_add]
      simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂]
    · simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
        joinVec_natAdd, WithLp.ofLp_toLp]
      rw [Fin.sum_univ_add]
      simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  rw [hinv, hsub, hlin, joinVec_neg]

/-- Coincidence of the degenerate Gaussian extended score `H_0^d(N(μ₁, S₁) ⊗ δ_{d₂})` with the
extended score of `N((μ₁, 0), diag(S₁, I_{d₂}))` (`sec:product`, lines 470–478). -/
theorem extendedScore_multivariateGaussian_prod_dirac_zero_eq_fromBlocks {d₁ d₂ : ℕ}
    (μ₁ : EuclideanSpace ℝ (Fin d₁)) {S₁ : Matrix (Fin d₁) (Fin d₁) ℝ} (hS₁ : S₁.PosDef)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    extendedScore (prodMeasure (ProbabilityTheory.multivariateGaussian μ₁ S₁) (Measure.dirac 0))
        (joinVec x₁ x₂) =
      extendedScore (ProbabilityTheory.multivariateGaussian
        (joinVec μ₁ (0 : EuclideanSpace ℝ (Fin d₂)))
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks S₁ 0 0 (1 : Matrix (Fin d₂) (Fin d₂) ℝ)))) (joinVec x₁ x₂) := by
  let S : Matrix (Fin (d₁ + d₂)) (Fin (d₁ + d₂)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks S₁ 0 0 (1 : Matrix (Fin d₂) (Fin d₂) ℝ))
  have hS : S.PosDef := (posDef_fromBlocks_one hS₁).submatrix finSumFinEquiv.symm.injective
  rw [extendedScore_multivariateGaussian_prod_dirac_zero μ₁ hS₁ x₁ x₂,
    extendedScore_multivariateGaussian _ hS,
    ← score_multivariateGaussianPDFReal _ hS,
    score_multivariateGaussian_fromBlocks_eq μ₁ hS₁ x₁ x₂]

/-- Coincidence of the degenerate Gaussian extended score `H_0^d(N(μ₁, S₁) ⊗ δ_{d₂})` with the
standard score of `N((μ₁, 0), diag(S₁, I_{d₂}))` (`sec:product`, lines 470–478). -/
theorem extendedScore_multivariateGaussian_prod_dirac_zero_eq_score_fromBlocks {d₁ d₂ : ℕ}
    (μ₁ : EuclideanSpace ℝ (Fin d₁)) {S₁ : Matrix (Fin d₁) (Fin d₁) ℝ} (hS₁ : S₁.PosDef)
    (x₁ : EuclideanSpace ℝ (Fin d₁)) (x₂ : EuclideanSpace ℝ (Fin d₂)) :
    extendedScore (prodMeasure (ProbabilityTheory.multivariateGaussian μ₁ S₁) (Measure.dirac 0))
        (joinVec x₁ x₂) =
      score (TauCeti.Probability.multivariateGaussianPDFReal
        (joinVec μ₁ (0 : EuclideanSpace ℝ (Fin d₂)))
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks S₁ 0 0 (1 : Matrix (Fin d₂) (Fin d₂) ℝ)))) (joinVec x₁ x₂) := by
  rw [extendedScore_multivariateGaussian_prod_dirac_zero μ₁ hS₁ x₁ x₂,
    score_multivariateGaussian_fromBlocks_eq μ₁ hS₁ x₁ x₂]

/-- Concrete non-degenerate witness for the degenerate multivariate Gaussian formulas: on
`ℝ¹ × ℝ¹` with `S₁ = 2 I₁`, `μ₁ = 3`, `x₁ = 5`, `x₂ = 7`, `N(μ₁, S₁) ⊗ δ₁` lies in
`\widetilde{M}(ℝ²)`, has nonzero extended score `(-1, -7)`, and matches
`N((μ₁, 0), diag(S₁, I₁))`. -/
theorem exists_degenerate_multivariateGaussian_witness :
    ∃ (μ₁ x₁ : EuclideanSpace ℝ (Fin 1)) (x₂ : EuclideanSpace ℝ (Fin 1))
      (S₁ : Matrix (Fin 1) (Fin 1) ℝ),
      S₁.PosDef ∧
      HasExtendedScore (prodMeasure (ProbabilityTheory.multivariateGaussian μ₁ S₁)
        (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1)))) ∧
      extendedScore (prodMeasure (ProbabilityTheory.multivariateGaussian μ₁ S₁)
          (Measure.dirac 0)) (joinVec x₁ x₂) ≠ 0 ∧
      extendedScore (prodMeasure (ProbabilityTheory.multivariateGaussian μ₁ S₁)
          (Measure.dirac 0)) (joinVec x₁ x₂) =
        extendedScore (ProbabilityTheory.multivariateGaussian
          (joinVec μ₁ (0 : EuclideanSpace ℝ (Fin 1)))
          (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks S₁ 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))) (joinVec x₁ x₂) := by
  let μ₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 3)
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 5)
  let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 7)
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hS₁ : S₁.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)
  refine ⟨μ₁, x₁, x₂, S₁, hS₁,
    hasExtendedScore_multivariateGaussian_prod_dirac_zero 1 μ₁ hS₁, ?_,
    extendedScore_multivariateGaussian_prod_dirac_zero_eq_fromBlocks μ₁ hS₁ x₁ x₂⟩
  intro hzero
  have heq := congrArg (fun z ↦ z (Fin.natAdd 1 0)) hzero
  rw [extendedScore_multivariateGaussian_prod_dirac_zero μ₁ hS₁ x₁ x₂, joinVec_natAdd] at heq
  simp [x₂] at heq

end

end

end Papers.arxiv_2509_24710
