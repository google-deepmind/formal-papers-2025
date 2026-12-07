module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Possibilistic inferential
   models: a review", arXiv:2507.09007 (v2), https://arxiv.org/abs/2507.09007, DOI:
   https://doi.org/10.1080/01621459.2025.2606127. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09007.Regularity
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Regularity Instantiation for the Multivariate Gaussian Location Model

Concrete instantiation of the single-observation parametric regularity framework
(`IsRegularIIDModel` and `HasTwiceDiffLikelihood`) on the multivariate Gaussian location family
`{N_d(θ, Σ) : θ ∈ ℝ^d}` with positive-definite covariance `Σ`, together with the exact
finite-sample possibilistic IM contour equality (`gaussianLoc_possibilisticIMContour_eq`) for
`imreview.tex` (`arXiv:2507.09007v2`, Section 3.3.2, Theorem 3).

## Main declarations

- `Papers.arxiv_2507_09007.gaussianLocMeasure`,
  `Papers.arxiv_2507_09007.gaussianLocDensity`,
  `Papers.arxiv_2507_09007.gaussianLocScore`,
  `Papers.arxiv_2507_09007.gaussianLocFisherInfo`
- `Papers.arxiv_2507_09007.isRegularIIDModel_gaussianLoc`
- `Papers.arxiv_2507_09007.hasTwiceDiffLikelihood_gaussianLoc`
- `Papers.arxiv_2507_09007.gaussianLoc_possibilisticIMContour_eq`

## Source correspondence

Corresponds to `imreview.tex` (`arXiv:2507.09007v2`):
- Section 3.3.2, Theorem 3 (`imreview.tex:509-532`): concrete multivariate
  Gaussian location model satisfying both `IsRegularIIDModel` and `HasTwiceDiffLikelihood`, and
  exact finite-sample agreement between the relative-likelihood possibilistic IM contour and the
  sample-mean Gaussian possibility contour.

## Formalization notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09007

open Complex Filter Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Multivariate Gaussian Location Model Definitions -/

section GaussianLocDefs

variable {d : ℕ}

/-- Multivariate Gaussian location sampling law `N_d(θ, S)` on `EuclideanSpace ℝ (Fin d)`. -/
def gaussianLocMeasure (S : Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian θ S

lemma gaussianLocMeasure_def (S : Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianLocMeasure S θ = multivariateGaussian θ S := by rfl

/-- Multivariate Gaussian location density `z ↦ p_θ(z)` with respect to `volume`. -/
def gaussianLocDensity (S : Matrix (Fin d) (Fin d) ℝ) (θ z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  multivariateGaussianPDFReal θ S z

lemma gaussianLocDensity_def (S : Matrix (Fin d) (Fin d) ℝ) (θ z : EuclideanSpace ℝ (Fin d)) :
    gaussianLocDensity S θ z = multivariateGaussianPDFReal θ S z := by rfl

/-- Score vector `s_θ(z) = S⁻¹ (z - θ)` for the multivariate Gaussian location model. -/
def gaussianLocScore (S : Matrix (Fin d) (Fin d) ℝ) (θ z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  S⁻¹.toEuclideanLin (z - θ)

lemma gaussianLocScore_def (S : Matrix (Fin d) (Fin d) ℝ) (θ z : EuclideanSpace ℝ (Fin d)) :
    gaussianLocScore S θ z = S⁻¹.toEuclideanLin (z - θ) := by rfl

/-- Constant Fisher information matrix `I_θ = S⁻¹` for the Gaussian location model. -/
def gaussianLocFisherInfo (S : Matrix (Fin d) (Fin d) ℝ) (_ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  S⁻¹

lemma gaussianLocFisherInfo_def (S : Matrix (Fin d) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianLocFisherInfo S θ = S⁻¹ := by rfl

end GaussianLocDefs

/-! ### 2. Quadratic Form Bounds and Regularity Verification -/

section GaussianLocRegularity

private lemma inv_isSymm_of_posDef {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    S⁻¹.IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.inv.isHermitian.eq

private lemma inner_inv_comm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, S⁻¹.toEuclideanLin v⟫ = ⟪v, S⁻¹.toEuclideanLin u⟫ := by
  have hadj : S⁻¹ᴴ = S⁻¹ := hS.inv.isHermitian.eq
  calc
    ⟪u, S⁻¹.toEuclideanLin v⟫ = ⟪S⁻¹ᴴ.toEuclideanLin u, v⟫ := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    _ = ⟪S⁻¹.toEuclideanLin u, v⟫ := by rw [hadj]
    _ = ⟪v, S⁻¹.toEuclideanLin u⟫ := real_inner_comm _ _

private lemma posDef_quad_lower_bound {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    ∃ c_min > 0, ∀ v : EuclideanSpace ℝ (Fin d), c_min * ‖v‖ ^ 2 ≤ ⟪v, S⁻¹.toEuclideanLin v⟫ := by
  let B : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨(B⁻¹) ^ 2, by positivity, fun v ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin d) := ((CFC.sqrt S)⁻¹).toEuclideanLin v
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt S).det := isUnit_iff_ne_zero.mpr fun h ↦ by
    have hp := hS.det_pos
    rw [← hsq, Matrix.det_mul, h, mul_zero] at hp
    exact lt_irrefl 0 hp
  have hv_eq : Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x = v := by
    rw [Matrix.toEuclideanCLM_apply]
    dsimp [x]
    exact PiLp.ext fun i ↦ by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hu]
  have hv_norm : ‖v‖ ≤ B * ‖x‖ := by
    calc
      ‖v‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x‖ := by rw [hv_eq]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ x
      _ ≤ B * ‖x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x)
  have hsq_le : ‖v‖ ^ 2 ≤ B ^ 2 * ‖x‖ ^ 2 := by
    calc
      ‖v‖ ^ 2 ≤ (B * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
      _ = B ^ 2 * ‖x‖ ^ 2 := by ring
  have hmul := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (B⁻¹))
  have hmah : ‖x‖ ^ 2 = ⟪v, S⁻¹.toEuclideanLin v⟫ :=
    (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS v).symm.trans (mahalanobisForm_def S v)
  rw [← hmah]
  have hB2 : (B⁻¹) ^ 2 * (B ^ 2 * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by
    field_simp [hB_pos.ne']
  linarith

private lemma inner_inv_le_opNorm {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, S⁻¹.toEuclideanLin v⟫ ≤ max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ 1 * ‖v‖ ^ 2 := by
  let c_max : ℝ := max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ 1
  have h1 : ⟪v, S⁻¹.toEuclideanLin v⟫ ≤ ‖v‖ * ‖S⁻¹.toEuclideanLin v‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm v _)
  have h2 : ‖S⁻¹.toEuclideanLin v‖ ≤ c_max * ‖v‖ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) S⁻¹ v]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  calc
    ⟪v, S⁻¹.toEuclideanLin v⟫ ≤ ‖v‖ * (c_max * ‖v‖) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg v))
    _ = c_max * ‖v‖ ^ 2 := by ring

private lemma log_gaussianLocDensity_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (θ z : EuclideanSpace ℝ (Fin d)) :
    Real.log (gaussianLocDensity S θ z) =
      Real.log ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) -
        (1 / 2) * ⟪z - θ, S⁻¹.toEuclideanLin (z - θ)⟫ := by
  have hC : 0 < (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) := by
    have := hS.det_pos; positivity
  rw [gaussianLocDensity_def, multivariateGaussianPDFReal_def]
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private lemma log_gaussianLocDensity_sub {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (ϑ θ z : EuclideanSpace ℝ (Fin d)) :
    Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z) =
      -(1 / 2) * ⟪z - ϑ, S⁻¹.toEuclideanLin (z - ϑ)⟫ +
        (1 / 2) * ⟪z - θ, S⁻¹.toEuclideanLin (z - θ)⟫ := by
  rw [log_gaussianLocDensity_eq hS ϑ z, log_gaussianLocDensity_eq hS θ z]
  ring

private lemma log_gaussianLocDensity_taylor_exact {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (ϑ θ z : EuclideanSpace ℝ (Fin d)) :
    Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z) -
        ⟪ϑ - θ, gaussianLocScore S θ z⟫ =
      -(1 / 2) * ⟪ϑ - θ, S⁻¹.toEuclideanLin (ϑ - θ)⟫ := by
  rw [log_gaussianLocDensity_sub hS ϑ θ z, gaussianLocScore_def]
  have hsplit : z - ϑ = (z - θ) - (ϑ - θ) := by module
  rw [hsplit, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_inv_comm hS (z - θ) (ϑ - θ)]
  ring

private lemma abs_log_gaussianLocDensity_sub_le {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) {R_out : ℝ} {ϑ₁ ϑ₂ : EuclideanSpace ℝ (Fin d)}
    (hϑ₁ : ϑ₁ ∈ Metric.closedBall 0 R_out) (hϑ₂ : ϑ₂ ∈ Metric.closedBall 0 R_out)
    (z : EuclideanSpace ℝ (Fin d)) :
    |Real.log (gaussianLocDensity S ϑ₁ z) - Real.log (gaussianLocDensity S ϑ₂ z)| ≤
      max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ 1 * (‖z‖ + R_out) * ‖ϑ₁ - ϑ₂‖ := by
  let c_max : ℝ := max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ 1
  have hc_max_pos : 0 < c_max := by positivity
  rw [log_gaussianLocDensity_sub hS ϑ₁ ϑ₂ z]
  have hfac : ⟪ϑ₁ - ϑ₂, S⁻¹.toEuclideanLin ((z - ϑ₂) + (z - ϑ₁))⟫ =
      ⟪z - ϑ₂, S⁻¹.toEuclideanLin (z - ϑ₂)⟫ - ⟪z - ϑ₁, S⁻¹.toEuclideanLin (z - ϑ₁)⟫ := by
    have hsub1 : ϑ₁ - ϑ₂ = (z - ϑ₂) - (z - ϑ₁) := by module
    rw [hsub1, map_add, inner_sub_left, inner_add_right, inner_add_right,
      inner_inv_comm hS (z - ϑ₁) (z - ϑ₂)]
    ring
  have heq : -(1 / 2) * ⟪z - ϑ₁, S⁻¹.toEuclideanLin (z - ϑ₁)⟫ +
        (1 / 2) * ⟪z - ϑ₂, S⁻¹.toEuclideanLin (z - ϑ₂)⟫ =
      (1 / 2) * ⟪ϑ₁ - ϑ₂, S⁻¹.toEuclideanLin ((z - ϑ₂) + (z - ϑ₁))⟫ := by
    linarith [hfac]
  rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have h1 : |⟪ϑ₁ - ϑ₂, S⁻¹.toEuclideanLin ((z - ϑ₂) + (z - ϑ₁))⟫| ≤
      ‖ϑ₁ - ϑ₂‖ * ‖S⁻¹.toEuclideanLin ((z - ϑ₂) + (z - ϑ₁))‖ :=
    abs_real_inner_le_norm _ _
  have h2 : ‖S⁻¹.toEuclideanLin ((z - ϑ₂) + (z - ϑ₁))‖ ≤
      c_max * ‖(z - ϑ₂) + (z - ϑ₁)‖ := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ) S⁻¹]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h3 : ‖(z - ϑ₂) + (z - ϑ₁)‖ ≤ 2 * (‖z‖ + R_out) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hϑ₁ hϑ₂
    have htri := (norm_add_le (z - ϑ₂) (z - ϑ₁)).trans
      (add_le_add (norm_sub_le z ϑ₂) (norm_sub_le z ϑ₁))
    linarith
  calc
    1 / 2 * |⟪ϑ₁ - ϑ₂, S⁻¹.toEuclideanLin ((z - ϑ₂) + (z - ϑ₁))⟫|
        ≤ 1 / 2 * (‖ϑ₁ - ϑ₂‖ * (c_max * (2 * (‖z‖ + R_out)))) := by
      gcongr
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (mul_le_mul_of_nonneg_left h3 hc_max_pos.le)) (norm_nonneg _))
    _ = c_max * (‖z‖ + R_out) * ‖ϑ₁ - ϑ₂‖ := by ring

private lemma hasFDerivAt_log_gaussianLocDensity {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (θ z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun ϑ ↦ Real.log (gaussianLocDensity S ϑ z))
      (innerSL ℝ (gaussianLocScore S θ z)) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let c_max : ℝ := max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ 1
  have hc_max_pos : 0 < c_max := by positivity
  have ho : (fun h : EuclideanSpace ℝ (Fin d) ↦ (c_max / 2) * ‖h‖ ^ 2) =o[𝓝 0] id := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
      (by positivity : 0 < 2 * ε / c_max)] with h hh
    simp only [Metric.mem_ball, dist_zero_right] at hh
    rw [id_eq, Real.norm_of_nonneg (by positivity), sq]
    calc
      c_max / 2 * (‖h‖ * ‖h‖) = (c_max / 2 * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right (by
        calc
          c_max / 2 * ‖h‖ ≤ c_max / 2 * (2 * ε / c_max) :=
            mul_le_mul_of_nonneg_left hh.le (by positivity)
          _ = ε := by field_simp [hc_max_pos.ne']) (norm_nonneg h)
  refine Asymptotics.IsBigO.trans_isLittleO ?_ ho
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ ?_)
  have heq : Real.log (gaussianLocDensity S (θ + h) z) - Real.log (gaussianLocDensity S θ z) -
        (innerSL ℝ (gaussianLocScore S θ z)) h =
      -(1 / 2) * ⟪h, S⁻¹.toEuclideanLin h⟫ := by
    have ht := log_gaussianLocDensity_taylor_exact hS (θ + h) θ z
    rw [add_sub_cancel_left] at ht
    simpa [innerSL_apply_apply, real_inner_comm] using ht
  rw [heq, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    one_mul, Real.norm_of_nonneg (by positivity)]
  have hnonneg : 0 ≤ ⟪h, S⁻¹.toEuclideanLin h⟫ :=
    (mahalanobisForm_nonneg hS h).trans_eq (mahalanobisForm_def S h)
  rw [abs_of_nonneg hnonneg]
  linarith [inner_inv_le_opNorm S h]

private lemma measurable_gaussianLocScore {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : Measurable (gaussianLocScore S θ) := by
  rw [show gaussianLocScore S θ = fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (z - θ) from
    funext fun z ↦ by rw [gaussianLocScore_def, Matrix.toEuclideanCLM_apply]]
  fun_prop

private lemma map_gaussianLocScore_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianLocMeasure S θ).map (gaussianLocScore S θ) = multivariateGaussian 0 S⁻¹ := by
  have hmap := map_affine_multivariateGaussian θ hS.posSemidef S⁻¹ (-S⁻¹.toEuclideanLin θ)
  have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦ S⁻¹.toEuclideanLin x + -S⁻¹.toEuclideanLin θ) =
      gaussianLocScore S θ := by
    ext x
    rw [gaussianLocScore_def, map_sub, sub_eq_add_neg]
  have hcov : S⁻¹ * S * S⁻¹ᵀ = S⁻¹ := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), Matrix.one_mul,
      (inv_isSymm_of_posDef hS).eq]
  rw [hfn, add_neg_cancel, hcov] at hmap
  exact hmap

private lemma map_sub_gaussianLocMeasure_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianLocMeasure S θ).map (fun z ↦ z - θ) = multivariateGaussian 0 S := by
  have hmap := map_affine_multivariateGaussian θ hS.posSemidef (1 : Matrix (Fin d) (Fin d) ℝ) (-θ)
  have hfn :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x + -θ) =
        fun x ↦ x - θ := by
    ext x; simp [sub_eq_add_neg]
  have h1θ : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin θ + -θ = 0 := by simp
  rw [hfn, h1θ, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hmap
  exact hmap

private lemma integrable_sub_gaussianLocMeasure {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (θ : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f (multivariateGaussian 0 S)) :
    Integrable (fun z ↦ f (z - θ)) (gaussianLocMeasure S θ) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z - θ) := by fun_prop
  have h1 : Integrable f ((gaussianLocMeasure S θ).map (fun z ↦ z - θ)) := by
    rwa [map_sub_gaussianLocMeasure_eq hS θ]
  have hae : AEStronglyMeasurable f ((gaussianLocMeasure S θ).map (fun z ↦ z - θ)) := by
    rw [map_sub_gaussianLocMeasure_eq hS θ]
    exact hf.aestronglyMeasurable
  exact (integrable_map_measure hae hm.aemeasurable).mp h1

private lemma integral_sub_gaussianLocMeasure {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (θ : EuclideanSpace ℝ (Fin d)) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (multivariateGaussian 0 S)) :
    ∫ z, f (z - θ) ∂(gaussianLocMeasure S θ) = ∫ y, f y ∂(multivariateGaussian 0 S) := by
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ z - θ) := by fun_prop
  have h1 : AEStronglyMeasurable f ((gaussianLocMeasure S θ).map (fun z ↦ z - θ)) := by
    rwa [map_sub_gaussianLocMeasure_eq hS θ]
  rw [← integral_map hm.aemeasurable h1, map_sub_gaussianLocMeasure_eq hS θ]

private lemma gaussianLoc_integrable_norm_pow {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (m : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : k ≠ 0) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ k) (multivariateGaussian m S) :=
  (IsGaussian.memLp_id (multivariateGaussian m S) k (by simp)).integrable_norm_pow hk

private lemma norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h2 := pow_le_pow_left₀ (norm_nonneg (u + v)) (norm_add_le u v) 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

private lemma norm_add_pow_four_le {E : Type*} [NormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 4 ≤ 8 * ‖u‖ ^ 4 + 8 * ‖v‖ ^ 4 := by
  have h1 : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    linarith [norm_add_sq_le u v]
  have h2 : ‖u + v‖ ^ 4 ≤ 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
    calc
      ‖u + v‖ ^ 4 = (‖u + v‖ ^ 2) ^ 2 := by ring
      _ ≤ (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = 4 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by ring
  nlinarith [sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]

/-- **Gaussian location regularity**: for any positive-definite covariance matrix `S`, the
multivariate Gaussian location family `{N_d(θ, S) : θ ∈ ℝ^d}` satisfies `IsRegularIIDModel`. -/
theorem isRegularIIDModel_gaussianLoc {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    IsRegularIIDModel (volume : Measure (EuclideanSpace ℝ (Fin d))) (gaussianLocMeasure S) univ
      (gaussianLocDensity S) (gaussianLocScore S) (gaussianLocFisherInfo S) where
  isOpen_paramSet := isOpen_univ
  pos_density θ _ z := multivariateGaussianPDFReal_pos hS.det_pos θ z
  measurable_density θ _ := measurable_multivariateGaussianPDFReal θ S
  eq_withDensity θ _ := by
    rw [gaussianLocMeasure_def, multivariateGaussian_eq_withDensity hS θ]
    simp_rw [gaussianLocDensity_def, multivariateGaussianPDF_def]
  isProb θ _ := by
    rw [gaussianLocMeasure_def]
    infer_instance
  hasFDerivAt_log_density θ _ z := hasFDerivAt_log_gaussianLocDensity hS θ z
  continuousOn_log_density z := fun θ _ ↦
    (hasFDerivAt_log_gaussianLocDensity hS θ z).continuousAt.continuousWithinAt
  measurable_score θ _ := measurable_gaussianLocScore S θ
  integral_score_eq_zero θ _ := by
    calc
      ∫ z, gaussianLocScore S θ z ∂(gaussianLocMeasure S θ)
          = ∫ y, y ∂((gaussianLocMeasure S θ).map (gaussianLocScore S θ)) :=
        (integral_map (measurable_gaussianLocScore S θ).aemeasurable
          aestronglyMeasurable_id).symm
      _ = ∫ y, y ∂(multivariateGaussian 0 S⁻¹) := by rw [map_gaussianLocScore_eq hS θ]
      _ = 0 := integral_id_multivariateGaussian
  covMatrix_score θ _ := by
    rw [map_gaussianLocScore_eq hS θ, covMatrix_multivariateGaussian 0 hS.inv.posSemidef,
      gaussianLocFisherInfo_def]
  posDef_fisherInfo _ _ := hS.inv
  continuousOn_fisherInfo := by
    rw [show gaussianLocFisherInfo S = fun _ ↦ S⁻¹ from
      funext fun _ ↦ gaussianLocFisherInfo_def S _]
    exact continuousOn_const
  score_cube_bound _ _ _ := by
    refine ⟨∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 3 ∂(multivariateGaussian 0 S⁻¹),
      fun θ _ ↦ ?_, fun θ _ ↦ ?_⟩
    · have hint := gaussianLoc_integrable_norm_pow S⁻¹ 0 (by norm_num : 3 ≠ 0)
      rw [← map_gaussianLocScore_eq hS θ] at hint
      have hae : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3)
          ((gaussianLocMeasure S θ).map (gaussianLocScore S θ)) := by
        rw [map_gaussianLocScore_eq hS θ]; fun_prop
      exact ((integrable_map_measure hae
        (measurable_gaussianLocScore S θ).aemeasurable).mp hint).congr (ae_of_all _ fun _ ↦ rfl)
    · have hae : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 3)
          ((gaussianLocMeasure S θ).map (gaussianLocScore S θ)) := by
        rw [map_gaussianLocScore_eq hS θ]; fun_prop
      have heq : ∫ z, ‖gaussianLocScore S θ z‖ ^ 3 ∂(gaussianLocMeasure S θ) =
          ∫ y, ‖y‖ ^ 3 ∂((gaussianLocMeasure S θ).map (gaussianLocScore S θ)) :=
        (integral_map (measurable_gaussianLocScore S θ).aemeasurable hae).symm
      rw [heq, map_gaussianLocScore_eq hS θ]
  local_score_and_concavity _ _ := by
    obtain ⟨c_min, hc_min_pos, hc_min⟩ := posDef_quad_lower_bound hS
    let M₀ : ℝ := max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ 1
    have hM₀_pos : 0 < M₀ := by positivity
    refine ⟨1, zero_lt_one, subset_univ _, fun _ ↦ M₀, fun _ ↦ c_min, M₀ ^ 2, 0, c_min, c_min ^ 2,
      measurable_const, fun _ ↦ hM₀_pos.le, measurable_const, hc_min_pos, le_rfl,
      fun θ _ ↦ ?_, fun θ _ ↦ ?_, fun z θ₁ _ θ₂ _ ↦ ?_, fun θ _ ϑ _ ↦ ?_, fun z θ₁ _ θ₂ _ ↦ ?_⟩
    · have _ : IsProbabilityMeasure (gaussianLocMeasure S θ) := by
        rw [gaussianLocMeasure_def]; infer_instance
      exact ⟨integrable_const _, by simp⟩
    · have _ : IsProbabilityMeasure (gaussianLocMeasure S θ) := by
        rw [gaussianLocMeasure_def]; infer_instance
      exact ⟨integrable_const _, by simp, by simp⟩
    · have hdiff : gaussianLocScore S θ₁ z - gaussianLocScore S θ₂ z =
          Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ (θ₂ - θ₁) := by
        rw [gaussianLocScore_def, gaussianLocScore_def, Matrix.toEuclideanCLM_apply, ← map_sub]
        congr 1; module
      rw [hdiff]
      refine (ContinuousLinearMap.le_opNorm _ (θ₂ - θ₁)).trans ?_
      rw [norm_sub_rev]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    · have hdiff : (fun z ↦ gaussianLocScore S ϑ z - gaussianLocScore S θ z) =
          fun _ ↦ -(gaussianLocFisherInfo S θ).toEuclideanLin (ϑ - θ) := by
        funext z
        rw [gaussianLocScore_def, gaussianLocScore_def, gaussianLocFisherInfo_def, ← map_sub,
          ← map_neg]
        congr 1; abel
      have _ : IsProbabilityMeasure (gaussianLocMeasure S θ) := by
        rw [gaussianLocMeasure_def]; infer_instance
      rw [hdiff, integral_const, probReal_univ, one_smul, neg_add_cancel, norm_zero]
      exact mul_nonneg le_rfl (sq_nonneg _)
    · rw [log_gaussianLocDensity_taylor_exact hS θ₂ θ₁ z]
      nlinarith [hc_min (θ₂ - θ₁)]
  wald_outer_separation K _ hK_comp δ hδ := by
    obtain ⟨c_min, hc_min_pos, hc_min⟩ := posDef_quad_lower_bound hS
    let c_max : ℝ := max ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹‖ 1
    have hc_max_ge : 1 ≤ c_max := le_max_right _ _
    have hc_max_pos : 0 < c_max := by positivity
    obtain ⟨R_K, hR_K⟩ := hK_comp.isBounded.subset_closedBall 0
    let M_K : ℝ := max R_K 1
    have hK_M : ∀ θ ∈ K, ‖θ‖ ≤ M_K := fun θ hθ ↦ by
      have := hR_K hθ
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    let α : ℝ := min (1 / 4 : ℝ) (Real.sqrt (c_min / (8 * c_max)))
    have hα_pos : 0 < α := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hα_le : α ≤ 1 / 4 := min_le_left _ _
    have hα_sq : α ^ 2 ≤ c_min / (8 * c_max) := by
      have h1 : α ≤ Real.sqrt (c_min / (8 * c_max)) := min_le_right _ _
      calc
        α ^ 2 ≤ (Real.sqrt (c_min / (8 * c_max))) ^ 2 := pow_le_pow_left₀ hα_pos.le h1 2
        _ = c_min / (8 * c_max) := Real.sq_sqrt (by positivity)
    let γ₀ : Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian 0 S
    have hI2_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) γ₀ :=
      gaussianLoc_integrable_norm_pow S 0 (by norm_num)
    have hI4_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 4) γ₀ :=
      gaussianLoc_integrable_norm_pow S 0 (by norm_num)
    let H_tail : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      c_max * (8 * ‖y‖ ^ 4 + 8 * M_K ^ 4) + (c_max * M_K ^ 2 + 2) * (2 * ‖y‖ ^ 2 + 2 * M_K ^ 2)
    have hH_int : Integrable H_tail γ₀ :=
      (((hI4_int.const_mul 8).add (integrable_const _)).const_mul c_max).add
        (((hI2_int.const_mul 2).add (integrable_const _)).const_mul (c_max * M_K ^ 2 + 2))
    let B_mom : ℝ := ∫ y, H_tail y ∂γ₀
    have hH_nn : ∀ y, 0 ≤ H_tail y := fun y ↦ by dsimp [H_tail]; positivity
    have hB_mom_nn : 0 ≤ B_mom := integral_nonneg hH_nn
    let R_out : ℝ := max (max M_K 1)
      (max (Real.sqrt ((8 * (c_max * M_K ^ 2 + 2)) / c_min) + 1)
        (Real.sqrt (B_mom + 1) / α + 1))
    have hR_ge_M : M_K ≤ R_out := (le_max_left _ _).trans (le_max_left _ _)
    have hR_pos : 0 < R_out :=
      lt_of_lt_of_le zero_lt_one ((le_max_right M_K 1).trans (le_max_left _ _))
    have hR_quad : c_max * M_K ^ 2 + 2 ≤ (c_min / 8) * R_out ^ 2 := by
      have h1 : Real.sqrt ((8 * (c_max * M_K ^ 2 + 2)) / c_min) ≤ R_out := by
        have := (le_max_left (Real.sqrt ((8 * (c_max * M_K ^ 2 + 2)) / c_min) + 1)
          (Real.sqrt (B_mom + 1) / α + 1)).trans (le_max_right (max M_K 1) _)
        linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      have h3 : 8 * (c_max * M_K ^ 2 + 2) ≤ c_min * R_out ^ 2 := by
        calc
          8 * (c_max * M_K ^ 2 + 2) = c_min * ((8 * (c_max * M_K ^ 2 + 2)) / c_min) := by
            field_simp [hc_min_pos.ne']
          _ ≤ c_min * R_out ^ 2 := mul_le_mul_of_nonneg_left h2 hc_min_pos.le
      linarith
    have hR_tail : B_mom / (α * R_out) ^ 2 ≤ 1 := by
      have h1 : Real.sqrt (B_mom + 1) / α ≤ R_out := by
        have := (le_max_right (Real.sqrt ((8 * (c_max * M_K ^ 2 + 2)) / c_min) + 1)
          (Real.sqrt (B_mom + 1) / α + 1)).trans (le_max_right (max M_K 1) _)
        linarith
      have h2 : Real.sqrt (B_mom + 1) ≤ α * R_out := by
        calc
          Real.sqrt (B_mom + 1) = α * (Real.sqrt (B_mom + 1) / α) := by
            field_simp [hα_pos.ne']
          _ ≤ α * R_out := mul_le_mul_of_nonneg_left h1 hα_pos.le
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rw [Real.sq_sqrt (by positivity)] at h3
      exact (div_le_one (by positivity : 0 < (α * R_out) ^ 2)).mpr (by linarith)
    let η : ℝ := min (1 / 2 : ℝ) (c_min * δ ^ 2 / 4)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    let K_out : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 R_out
    let g_out : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      if ‖z‖ ≤ α * R_out then (-2 : ℝ) else c_max * (‖z‖ ^ 2 + M_K ^ 2)
    let L_out : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ c_max * (‖z‖ + R_out)
    let H_g2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      4 + 2 * c_max ^ 2 * (8 * ‖y‖ ^ 4 + 8 * M_K ^ 4 + M_K ^ 4)
    let H_L2 : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      2 * c_max ^ 2 * (2 * ‖y‖ ^ 2 + 2 * M_K ^ 2 + R_out ^ 2)
    let C_g : ℝ := ∫ y, H_g2 y ∂γ₀
    let C_L : ℝ := ∫ y, H_L2 y ∂γ₀
    let C_v : ℝ := (R_out + M_K) ^ 2 * C_L
    have hHg2_int : Integrable H_g2 γ₀ :=
      (integrable_const _).add
        (((((hI4_int.const_mul 8).add (integrable_const _)).add
          (integrable_const _)).const_mul (2 * c_max ^ 2)))
    have hHL2_int : Integrable H_L2 γ₀ :=
      (((hI2_int.const_mul 2).add (integrable_const _)).add
        (integrable_const _)).const_mul (2 * c_max ^ 2)
    have hg_meas : Measurable g_out :=
      Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const
        (by fun_prop)
    have hL_meas : Measurable L_out := by dsimp [L_out]; fun_prop
    have hL2_bound_of_mem {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ K) :
        Integrable (fun z ↦ (L_out z) ^ 2) (gaussianLocMeasure S θ) ∧
          ∫ z, (L_out z) ^ 2 ∂(gaussianLocMeasure S θ) ≤ C_L := by
      have hθ_norm : ‖θ‖ ≤ M_K := hK_M θ hθ
      have hL2_dom (z : EuclideanSpace ℝ (Fin d)) : (L_out z) ^ 2 ≤ H_L2 (z - θ) := by
        have hz_eq : z = θ + (z - θ) := by abel
        have hz2 : ‖z‖ ^ 2 ≤ 2 * ‖z - θ‖ ^ 2 + 2 * M_K ^ 2 := by
          calc
            ‖z‖ ^ 2 = ‖θ + (z - θ)‖ ^ 2 := by rw [← hz_eq]
            _ ≤ 2 * ‖θ‖ ^ 2 + 2 * ‖z - θ‖ ^ 2 := norm_add_sq_le θ (z - θ)
            _ ≤ 2 * M_K ^ 2 + 2 * ‖z - θ‖ ^ 2 := by gcongr
            _ = 2 * ‖z - θ‖ ^ 2 + 2 * M_K ^ 2 := by ring
        dsimp only [L_out, H_L2]
        have hsq_le : (c_max * (‖z‖ + R_out)) ^ 2 ≤ 2 * c_max ^ 2 * (‖z‖ ^ 2 + R_out ^ 2) := by
          nlinarith [sq_nonneg (‖z‖ - R_out), sq_nonneg c_max]
        have : 2 * c_max ^ 2 * (‖z‖ ^ 2 + R_out ^ 2) ≤
            2 * c_max ^ 2 * (2 * ‖z - θ‖ ^ 2 + 2 * M_K ^ 2 + R_out ^ 2) := by gcongr
        exact hsq_le.trans this
      have hcomp_int := integrable_sub_gaussianLocMeasure hS θ hHL2_int
      have hL2_int : Integrable (fun z ↦ (L_out z) ^ 2) (gaussianLocMeasure S θ) :=
        Integrable.mono' hcomp_int (hL_meas.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hL2_dom z)
      refine ⟨hL2_int, ?_⟩
      calc
        ∫ z, (L_out z) ^ 2 ∂(gaussianLocMeasure S θ)
            ≤ ∫ z, H_L2 (z - θ) ∂(gaussianLocMeasure S θ) :=
          integral_mono hL2_int hcomp_int hL2_dom
        _ = C_L := integral_sub_gaussianLocMeasure hS θ hHL2_int.aestronglyMeasurable
    refine ⟨η, hη_pos, K_out, fun θ hθ ↦ ?_, subset_univ _, isCompact_closedBall 0 R_out,
      g_out, L_out, C_g, C_L, C_v, hg_meas, hL_meas, fun z ↦ by dsimp [L_out]; positivity,
      fun θ hθ ↦ ?_, fun θ hθ ↦ hL2_bound_of_mem hθ, fun θ hθ ϑ hϑ z ↦ ?_,
      fun ϑ₁ hϑ₁ ϑ₂ hϑ₂ z ↦ abs_log_gaussianLocDensity_sub_le hS hϑ₁ hϑ₂ z,
      fun θ hθ ϑ hϑ ↦ ?_, fun θ hθ ϑ _ hdist ↦ ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (hK_M θ hθ).trans hR_ge_M
    · have hθ_norm : ‖θ‖ ≤ M_K := hK_M θ hθ
      have hg2_dom (z : EuclideanSpace ℝ (Fin d)) : (g_out z) ^ 2 ≤ H_g2 (z - θ) := by
        have hz_eq : z = θ + (z - θ) := by abel
        have hz4 : ‖z‖ ^ 4 ≤ 8 * ‖z - θ‖ ^ 4 + 8 * M_K ^ 4 := by
          calc
            ‖z‖ ^ 4 = ‖θ + (z - θ)‖ ^ 4 := by rw [← hz_eq]
            _ ≤ 8 * ‖θ‖ ^ 4 + 8 * ‖z - θ‖ ^ 4 := norm_add_pow_four_le θ (z - θ)
            _ ≤ 8 * M_K ^ 4 + 8 * ‖z - θ‖ ^ 4 := by gcongr
            _ = 8 * ‖z - θ‖ ^ 4 + 8 * M_K ^ 4 := by ring
        dsimp only [g_out, H_g2]
        split_ifs
        · norm_num; positivity
        · have hsq_le : (c_max * (‖z‖ ^ 2 + M_K ^ 2)) ^ 2 ≤
              2 * c_max ^ 2 * (‖z‖ ^ 4 + M_K ^ 4) := by
            nlinarith [sq_nonneg (‖z‖ ^ 2 - M_K ^ 2), sq_nonneg c_max]
          have : 2 * c_max ^ 2 * (‖z‖ ^ 4 + M_K ^ 4) ≤
              2 * c_max ^ 2 * (8 * ‖z - θ‖ ^ 4 + 8 * M_K ^ 4 + M_K ^ 4) := by gcongr
          linarith [hsq_le, this]
      have hcomp_g2 := integrable_sub_gaussianLocMeasure hS θ hHg2_int
      have hg2_int : Integrable (fun z ↦ (g_out z) ^ 2) (gaussianLocMeasure S θ) :=
        Integrable.mono' hcomp_g2 (hg_meas.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hg2_dom z)
      have hg2_bound : ∫ z, (g_out z) ^ 2 ∂(gaussianLocMeasure S θ) ≤ C_g := by
        calc
          ∫ z, (g_out z) ^ 2 ∂(gaussianLocMeasure S θ)
              ≤ ∫ z, H_g2 (z - θ) ∂(gaussianLocMeasure S θ) :=
            integral_mono hg2_int hcomp_g2 hg2_dom
          _ = C_g := integral_sub_gaussianLocMeasure hS θ hHg2_int.aestronglyMeasurable
      have _ : IsProbabilityMeasure (gaussianLocMeasure S θ) := by
        rw [gaussianLocMeasure_def]; infer_instance
      have hg_int1 : Integrable g_out (gaussianLocMeasure S θ) :=
        ((memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr hg2_int).integrable
          one_le_two
      have hg_dom : ∀ z, g_out z ≤ -2 + (if α * R_out < ‖z‖ then
          (c_max * (‖z‖ ^ 2 + M_K ^ 2) + 2) else 0) := fun z ↦ by
        dsimp only [g_out]
        split_ifs with h1 h2 h2
        · linarith
        · linarith
        · linarith [not_le.mp h1]
        · linarith
      have htail_dom (z : EuclideanSpace ℝ (Fin d)) :
          (if α * R_out < ‖z‖ then (c_max * (‖z‖ ^ 2 + M_K ^ 2) + 2) else 0) ≤
            H_tail (z - θ) / (α * R_out) ^ 2 := by
        have hz_eq : z = θ + (z - θ) := by abel
        have hz2 : ‖z‖ ^ 2 ≤ 2 * ‖z - θ‖ ^ 2 + 2 * M_K ^ 2 := by
          calc
            ‖z‖ ^ 2 = ‖θ + (z - θ)‖ ^ 2 := by rw [← hz_eq]
            _ ≤ 2 * ‖θ‖ ^ 2 + 2 * ‖z - θ‖ ^ 2 := norm_add_sq_le θ (z - θ)
            _ ≤ 2 * M_K ^ 2 + 2 * ‖z - θ‖ ^ 2 := by gcongr
            _ = 2 * ‖z - θ‖ ^ 2 + 2 * M_K ^ 2 := by ring
        have hz4 : ‖z‖ ^ 4 ≤ 8 * ‖z - θ‖ ^ 4 + 8 * M_K ^ 4 := by
          calc
            ‖z‖ ^ 4 = ‖θ + (z - θ)‖ ^ 4 := by rw [← hz_eq]
            _ ≤ 8 * ‖θ‖ ^ 4 + 8 * ‖z - θ‖ ^ 4 := norm_add_pow_four_le θ (z - θ)
            _ ≤ 8 * M_K ^ 4 + 8 * ‖z - θ‖ ^ 4 := by gcongr
            _ = 8 * ‖z - θ‖ ^ 4 + 8 * M_K ^ 4 := by ring
        split_ifs with hlt
        · have hden : 0 < (α * R_out) ^ 2 := by positivity
          have h1 : 1 ≤ ‖z‖ ^ 2 / (α * R_out) ^ 2 :=
            (one_le_div hden).mpr (pow_le_pow_left₀ (by positivity) hlt.le 2)
          calc
            c_max * (‖z‖ ^ 2 + M_K ^ 2) + 2
                = (c_max * ‖z‖ ^ 2 + (c_max * M_K ^ 2 + 2)) * 1 := by ring
            _ ≤ (c_max * ‖z‖ ^ 2 + (c_max * M_K ^ 2 + 2)) * (‖z‖ ^ 2 / (α * R_out) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (c_max * ‖z‖ ^ 4 + (c_max * M_K ^ 2 + 2) * ‖z‖ ^ 2) / (α * R_out) ^ 2 := by ring
            _ ≤ H_tail (z - θ) / (α * R_out) ^ 2 := by dsimp only [H_tail]; gcongr
        · exact div_nonneg (hH_nn _) (sq_nonneg _)
      have hH_comp_int : Integrable (fun z ↦ H_tail (z - θ) / (α * R_out) ^ 2)
          (gaussianLocMeasure S θ) :=
        (integrable_sub_gaussianLocMeasure hS θ hH_int).div_const _
      have hg_mean_le : ∫ z, g_out z ∂(gaussianLocMeasure S θ) ≤ -2 * η := by
        have hupper_int : Integrable (fun z ↦ -2 + H_tail (z - θ) / (α * R_out) ^ 2)
            (gaussianLocMeasure S θ) := (integrable_const _).add hH_comp_int
        have hg_le_int : ∫ z, g_out z ∂(gaussianLocMeasure S θ) ≤
            ∫ z, (-2 + H_tail (z - θ) / (α * R_out) ^ 2) ∂(gaussianLocMeasure S θ) :=
          integral_mono hg_int1 hupper_int fun z ↦
            (hg_dom z).trans (add_le_add_right (htail_dom z) _)
        have hint_val : ∫ z, (-2 + H_tail (z - θ) / (α * R_out) ^ 2) ∂(gaussianLocMeasure S θ) =
            -2 + B_mom / (α * R_out) ^ 2 := by
          rw [integral_add (integrable_const _) hH_comp_int, integral_const, integral_div,
            probReal_univ, one_smul]
          congr 2
          exact integral_sub_gaussianLocMeasure hS θ hH_int.aestronglyMeasurable
        have hη_le : η ≤ 1 / 2 := min_le_left _ _
        linarith
      exact ⟨hg2_int, hg2_bound, hg_mean_le⟩
    · rw [log_gaussianLocDensity_sub hS ϑ θ z]
      have hpos_zϑ : 0 ≤ ⟪z - ϑ, S⁻¹.toEuclideanLin (z - ϑ)⟫ :=
        (mahalanobisForm_nonneg hS (z - ϑ)).trans_eq (mahalanobisForm_def S (z - ϑ))
      have hle_zθ : (1 / 2 : ℝ) * ⟪z - θ, S⁻¹.toEuclideanLin (z - θ)⟫ ≤
          c_max * (‖z‖ ^ 2 + M_K ^ 2) := by
        have hzθ : ‖z - θ‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * M_K ^ 2 := by
          calc
            ‖z - θ‖ ^ 2 = ‖z + (-θ)‖ ^ 2 := by rw [sub_eq_add_neg]
            _ ≤ 2 * ‖z‖ ^ 2 + 2 * ‖-θ‖ ^ 2 := norm_add_sq_le z (-θ)
            _ ≤ 2 * ‖z‖ ^ 2 + 2 * M_K ^ 2 := by
              rw [norm_neg]; gcongr; exact hK_M θ hθ
        have h1 : ⟪z - θ, S⁻¹.toEuclideanLin (z - θ)⟫ ≤ c_max * ‖z - θ‖ ^ 2 :=
          inner_inv_le_opNorm S (z - θ)
        nlinarith [hc_max_pos]
      dsimp only [g_out]
      split_ifs with hz_in
      · have hϑ_gt : R_out < ‖ϑ‖ := by
          have hnot := hϑ.2
          rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
        have hzϑ : (1 - α) * R_out ≤ ‖z - ϑ‖ := by
          have htri := norm_sub_norm_le ϑ z
          rw [norm_sub_rev] at htri
          linarith
        have hlb_zϑ : (c_min / 2) * ((1 - α) * R_out) ^ 2 ≤
            (1 / 2 : ℝ) * ⟪z - ϑ, S⁻¹.toEuclideanLin (z - ϑ)⟫ := by
          have h1 := hc_min (z - ϑ)
          have h2 : ((1 - α) * R_out) ^ 2 ≤ ‖z - ϑ‖ ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (by linarith) hR_pos.le) hzϑ 2
          nlinarith
        have h1a : (1 / 2 : ℝ) ≤ (1 - α) ^ 2 := by nlinarith [hα_pos, hα_le]
        have hlb_R : (c_min / 4) * R_out ^ 2 ≤
            (1 / 2 : ℝ) * ⟪z - ϑ, S⁻¹.toEuclideanLin (z - ϑ)⟫ := by
          have h1 : (c_min / 4) * R_out ^ 2 ≤ (c_min / 2) * ((1 - α) * R_out) ^ 2 := by
            have hmul : (c_min / 2) * (1 / 2 : ℝ) * R_out ^ 2 ≤
                (c_min / 2) * (1 - α) ^ 2 * R_out ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1a (by positivity)) (sq_nonneg R_out)
            linarith
          exact h1.trans hlb_zϑ
        have hub_zθ : (1 / 2 : ℝ) * ⟪z - θ, S⁻¹.toEuclideanLin (z - θ)⟫ ≤
            (c_min / 8) * R_out ^ 2 + c_max * M_K ^ 2 := by
          have h1 : c_max * ‖z‖ ^ 2 ≤ (c_min / 8) * R_out ^ 2 := by
            have hz2 : ‖z‖ ^ 2 ≤ α ^ 2 * R_out ^ 2 := by
              calc
                ‖z‖ ^ 2 ≤ (α * R_out) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz_in 2
                _ = α ^ 2 * R_out ^ 2 := by ring
            have hc1 : c_max * α ^ 2 ≤ c_min / 8 := by
              calc
                c_max * α ^ 2 ≤ c_max * (c_min / (8 * c_max)) :=
                  mul_le_mul_of_nonneg_left hα_sq hc_max_pos.le
                _ = c_min / 8 := by field_simp [hc_max_pos.ne']
            calc
              c_max * ‖z‖ ^ 2 ≤ c_max * (α ^ 2 * R_out ^ 2) :=
                mul_le_mul_of_nonneg_left hz2 hc_max_pos.le
              _ = (c_max * α ^ 2) * R_out ^ 2 := by ring
              _ ≤ (c_min / 8) * R_out ^ 2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg R_out)
          linarith
        linarith
      · linarith
    · obtain ⟨hL2_int, hL2_bound⟩ := hL2_bound_of_mem hθ
      have hθ_norm : ‖θ‖ ≤ M_K := hK_M θ hθ
      have hθ_out : θ ∈ K_out := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hθ_norm.trans hR_ge_M
      have hdiff_dist : ‖ϑ - θ‖ ≤ R_out + M_K := by
        rw [Metric.mem_closedBall, dist_zero_right] at hϑ
        exact (norm_sub_le ϑ θ).trans (add_le_add hϑ hθ_norm)
      have hpt_le (z : EuclideanSpace ℝ (Fin d)) :
          (Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z)) ^ 2 ≤
            (R_out + M_K) ^ 2 * (L_out z) ^ 2 := by
        have habs := abs_log_gaussianLocDensity_sub_le hS hϑ hθ_out z
        have hsq : (Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z)) ^ 2 ≤
            (L_out z * ‖ϑ - θ‖) ^ 2 := by
          rw [← sq_abs (Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z))]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc
          (Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z)) ^ 2
              ≤ (L_out z) ^ 2 * ‖ϑ - θ‖ ^ 2 := by linarith [hsq]
          _ ≤ (L_out z) ^ 2 * (R_out + M_K) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff_dist 2) (sq_nonneg _)
          _ = (R_out + M_K) ^ 2 * (L_out z) ^ 2 := by ring
      have hmeas_diff : Measurable fun z ↦
          Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z) :=
        (Real.measurable_log.comp (measurable_multivariateGaussianPDFReal ϑ S)).sub
          (Real.measurable_log.comp (measurable_multivariateGaussianPDFReal θ S))
      have hint_sq : Integrable
          (fun z ↦ (Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z)) ^ 2)
          (gaussianLocMeasure S θ) :=
        Integrable.mono' (hL2_int.const_mul ((R_out + M_K) ^ 2))
          (hmeas_diff.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_le z)
      refine ⟨hint_sq, ?_⟩
      calc
        ∫ z, (Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z)) ^ 2
            ∂(gaussianLocMeasure S θ)
            ≤ ∫ z, (R_out + M_K) ^ 2 * (L_out z) ^ 2 ∂(gaussianLocMeasure S θ) :=
          integral_mono hint_sq (hL2_int.const_mul _) hpt_le
        _ = (R_out + M_K) ^ 2 * ∫ z, (L_out z) ^ 2 ∂(gaussianLocMeasure S θ) :=
          integral_const_mul _ _
        _ ≤ C_v := mul_le_mul_of_nonneg_left hL2_bound (sq_nonneg _)
    · have hpt (z : EuclideanSpace ℝ (Fin d)) :
          Real.log (gaussianLocDensity S ϑ z) - Real.log (gaussianLocDensity S θ z) =
            ⟪ϑ - θ, gaussianLocScore S θ z⟫ - (1 / 2) * ⟪ϑ - θ, S⁻¹.toEuclideanLin (ϑ - θ)⟫ := by
        linarith [log_gaussianLocDensity_taylor_exact hS ϑ θ z]
      have hsc_int : Integrable (gaussianLocScore S θ) (gaussianLocMeasure S θ) :=
        ((integrable_map_measure (by
          rw [map_gaussianLocScore_eq hS θ]; exact aestronglyMeasurable_id)
          (measurable_gaussianLocScore S θ).aemeasurable).mp
            (by rw [map_gaussianLocScore_eq hS θ]; exact IsGaussian.integrable_id)).congr
              (ae_of_all _ fun _ ↦ rfl)
      have hlin_int : Integrable (fun z ↦ ⟪ϑ - θ, gaussianLocScore S θ z⟫)
          (gaussianLocMeasure S θ) :=
        (innerSL ℝ (ϑ - θ)).integrable_comp hsc_int
      have _ : IsProbabilityMeasure (gaussianLocMeasure S θ) := by
        rw [gaussianLocMeasure_def]; infer_instance
      have hmean_sc : ∫ z, ⟪ϑ - θ, gaussianLocScore S θ z⟫ ∂(gaussianLocMeasure S θ) = 0 := by
        have hsc0 : ∫ z, gaussianLocScore S θ z ∂(gaussianLocMeasure S θ) = 0 := by
          calc
            ∫ z, gaussianLocScore S θ z ∂(gaussianLocMeasure S θ)
                = ∫ y, y ∂((gaussianLocMeasure S θ).map (gaussianLocScore S θ)) :=
              (integral_map (measurable_gaussianLocScore S θ).aemeasurable
                aestronglyMeasurable_id).symm
            _ = 0 := by rw [map_gaussianLocScore_eq hS θ, integral_id_multivariateGaussian]
        have hcomm := ((innerSL ℝ (ϑ - θ)).integral_comp_comm hsc_int).symm
        rw [hsc0, map_zero] at hcomm
        exact hcomm.symm
      simp_rw [hpt]
      rw [integral_sub hlin_int (integrable_const _), hmean_sc, integral_const,
        probReal_univ, one_smul, zero_sub]
      have hlb : c_min * δ ^ 2 ≤ ⟪ϑ - θ, S⁻¹.toEuclideanLin (ϑ - θ)⟫ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hdist 2) hc_min_pos.le).trans
          (hc_min (ϑ - θ))
      have hη_le : η ≤ c_min * δ ^ 2 / 4 := min_le_right _ _
      linarith

/-- **Twice-differentiability of the Gaussian location likelihood**: around any `θ₀`,
`ϑ ↦ gaussianLocScore S ϑ z` has constant derivative `-S⁻¹`. -/
theorem hasTwiceDiffLikelihood_gaussianLoc {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (θ₀ : EuclideanSpace ℝ (Fin d)) :
    HasTwiceDiffLikelihood (gaussianLocMeasure S) univ (gaussianLocScore S) θ₀
      (fun _ _ ↦ S⁻¹) where
  exists_nhds_twiceDiff := by
    have _ : IsProbabilityMeasure (gaussianLocMeasure S θ₀) := by
      rw [gaussianLocMeasure_def]; infer_instance
    refine ⟨1, zero_lt_one, subset_univ _, fun z θ _ ↦ ?_, fun _ _ _ ↦ inv_isSymm_of_posDef hS,
      fun _ _ ↦ measurable_const, fun _ _ ↦ integrable_const _,
      fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl, integrable_const _, fun _ _ _ _ ↦ by simp⟩
    have hfn : (fun ϑ ↦ gaussianLocScore S ϑ z) =
        fun ϑ ↦ S⁻¹.toEuclideanLin z - Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ ϑ := by
      ext ϑ
      rw [gaussianLocScore_def, map_sub, Matrix.toEuclideanCLM_apply]
    rw [hfn]
    exact ((hasFDerivAt_const (S⁻¹.toEuclideanLin z) θ).fun_sub
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹).hasFDerivAt).congr_fderiv (by ext x; simp)

end GaussianLocRegularity

/-! ### 3. Finite-Sample Exact Possibilistic IM Contour Formula -/

section GaussianLocFiniteSample

private lemma sum_inner_inv_sub_eq_sampleMean {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (ϑ : EuclideanSpace ℝ (Fin d)) :
    let wbar : EuclideanSpace ℝ (Fin d) := ((n + 1 : ℝ)⁻¹) • ∑ i : Fin (n + 1), w i
    ∑ i : Fin (n + 1), ⟪w i - ϑ, S⁻¹.toEuclideanLin (w i - ϑ)⟫ =
      (∑ i : Fin (n + 1), ⟪w i - wbar, S⁻¹.toEuclideanLin (w i - wbar)⟫) +
        (n + 1 : ℝ) * ⟪wbar - ϑ, S⁻¹.toEuclideanLin (wbar - ϑ)⟫ := by
  intro wbar
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  have hsum_zero : ∑ i : Fin (n + 1), (w i - wbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [wbar]
    rw [smul_smul, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ hn, one_smul, sub_self]
  have hterm (i : Fin (n + 1)) : ⟪w i - ϑ, S⁻¹.toEuclideanLin (w i - ϑ)⟫ =
      ⟪w i - wbar, S⁻¹.toEuclideanLin (w i - wbar)⟫ +
        2 * ⟪w i - wbar, S⁻¹.toEuclideanLin (wbar - ϑ)⟫ +
          ⟪wbar - ϑ, S⁻¹.toEuclideanLin (wbar - ϑ)⟫ := by
    have hsplit : w i - ϑ = (w i - wbar) + (wbar - ϑ) := by module
    rw [hsplit, map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_inv_comm hS (wbar - ϑ) (w i - wbar)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, hsum_zero, inner_zero_left, mul_zero, add_zero,
    Nat.cast_add, Nat.cast_one]

private lemma relativeLikelihood_gaussianLoc {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (n : ℕ) (w : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    let wbar : EuclideanSpace ℝ (Fin d) := ((n + 1 : ℝ)⁻¹) • ∑ i : Fin (n + 1), w i
    relativeLikelihood
        (fun ϑ : (univ : Set (EuclideanSpace ℝ (Fin d))) ↦
          sampleDensity (gaussianLocDensity S) (n + 1) ϑ.1)
        w ⟨θ, trivial⟩ =
      Real.exp (-((n + 1 : ℝ) / 2) * mahalanobisForm S (wbar - θ)) := by
  intro wbar
  let C : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC_pos : 0 < C := by have := hS.det_pos; positivity
  have hsd (ϑ : EuclideanSpace ℝ (Fin d)) :
      sampleDensity (gaussianLocDensity S) (n + 1) ϑ w =
        C ^ (n + 1) * Real.exp (-(1 / 2) *
          (∑ i : Fin (n + 1), ⟪w i - wbar, S⁻¹.toEuclideanLin (w i - wbar)⟫) -
          ((n + 1 : ℝ) / 2) * mahalanobisForm S (wbar - ϑ)) := by
    rw [sampleDensity_def]
    simp_rw [gaussianLocDensity_def, multivariateGaussianPDFReal_def]
    change (∏ i : Fin (n + 1), C * Real.exp (-⟪w i - ϑ, S⁻¹.toEuclideanLin (w i - ϑ)⟫ / 2)) = _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    have hsum_neg : (∑ i : Fin (n + 1), -⟪w i - ϑ, S⁻¹.toEuclideanLin (w i - ϑ)⟫ / 2) =
        -(∑ i : Fin (n + 1), ⟪w i - ϑ, S⁻¹.toEuclideanLin (w i - ϑ)⟫) / 2 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [hsum_neg, sum_inner_inv_sub_eq_sampleMean hS n w ϑ, mahalanobisForm_def]
    ring
  have hsd_wbar : sampleDensity (gaussianLocDensity S) (n + 1) wbar w =
      C ^ (n + 1) * Real.exp (-(1 / 2) *
        ∑ i : Fin (n + 1), ⟪w i - wbar, S⁻¹.toEuclideanLin (w i - wbar)⟫) := by
    simpa [sub_self, mahalanobisForm_zero] using hsd wbar
  have hsup : sSup (Set.range fun ϑ : (univ : Set (EuclideanSpace ℝ (Fin d))) ↦
      sampleDensity (gaussianLocDensity S) (n + 1) ϑ.1 w) =
      sampleDensity (gaussianLocDensity S) (n + 1) wbar w := by
    have hn_nn : (0 : ℝ) ≤ (n + 1 : ℝ) / 2 := by positivity
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨⟨wbar, trivial⟩, rfl⟩⟩ ?_
      rintro _ ⟨ϑ, rfl⟩
      dsimp only
      rw [hsd ϑ.1, hsd_wbar]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hC_pos.le _)
      nlinarith [mahalanobisForm_nonneg hS (wbar - ϑ.1), hn_nn]
    · refine le_csSup ⟨sampleDensity (gaussianLocDensity S) (n + 1) wbar w, ?_⟩
        ⟨⟨wbar, trivial⟩, rfl⟩
      rintro _ ⟨ϑ, rfl⟩
      dsimp only
      rw [hsd ϑ.1, hsd_wbar]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hC_pos.le _)
      nlinarith [mahalanobisForm_nonneg hS (wbar - ϑ.1), hn_nn]
  rw [relativeLikelihood_def]
  dsimp only
  rw [hsup, hsd θ, hsd_wbar, mul_div_mul_left _ _ (pow_ne_zero _ hC_pos.ne'),
    ← Real.exp_sub]
  congr 1; ring

private lemma map_sampleMean_sub_iidLaw {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef)
    (n : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    (iidLaw (gaussianLocMeasure S) (n + 1) θ).map
        (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦
          ((n + 1 : ℝ)⁻¹) • (∑ i : Fin (n + 1), w i) - θ) =
      multivariateGaussian 0 (((n + 1 : ℝ)⁻¹) • S) := by
  let _ : IsProbabilityMeasure (gaussianLocMeasure S θ) := by
    rw [gaussianLocMeasure_def]; infer_instance
  let T : (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ ((n + 1 : ℝ)⁻¹) • (∑ i : Fin (n + 1), w i) - θ
  have hT_meas : Measurable T := by dsimp [T]; fun_prop
  have hn' : (1 + (n : ℝ)) ≠ 0 := by positivity
  have hSₙ : (((n + 1 : ℝ)⁻¹) • S).PosSemidef := hS.posSemidef.smul (by positivity)
  have _ : IsProbabilityMeasure ((iidLaw (gaussianLocMeasure S) (n + 1) θ).map T) :=
    ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin d)) (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hT_meas.aemeasurable (by fun_prop),
    charFun_multivariateGaussian hSₙ, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hfn (w : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
      cexp (↑⟪T w, t⟫ * I) =
        cexp (-↑⟪t, θ⟫ * I) * ∏ i : Fin (n + 1), cexp (↑⟪w i, ((n + 1 : ℝ)⁻¹) • t⟫ * I) := by
    have hinner : ⟪T w, t⟫ = -⟪t, θ⟫ + ∑ i : Fin (n + 1), ⟪w i, ((n + 1 : ℝ)⁻¹) • t⟫ := by
      dsimp [T]
      rw [inner_sub_left, real_inner_smul_left, sum_inner, Finset.mul_sum, real_inner_comm t θ]
      simp_rw [real_inner_smul_right]
      ring
    rw [hinner, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_sum, add_mul,
      Complex.exp_add, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hfn, integral_const_mul, iidLaw_def]
  rw [integral_fintype_prod_eq_prod (f := fun _ x ↦ cexp (↑⟪x, ((n + 1 : ℝ)⁻¹) • t⟫ * I))]
  have hfactor : ∏ _i : Fin (n + 1),
        ∫ x : EuclideanSpace ℝ (Fin d), cexp (↑⟪x, ((n + 1 : ℝ)⁻¹) • t⟫ * I)
          ∂(gaussianLocMeasure S θ) =
      (charFun (multivariateGaussian θ S) (((n + 1 : ℝ)⁻¹) • t)) ^ (n + 1) := by
    simp_rw [gaussianLocMeasure_def, ← charFun_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hfactor, charFun_multivariateGaussian hS.posSemidef, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hquad : (((n + 1 : ℝ)⁻¹) • t).ofLp ⬝ᵥ S *ᵥ (((n + 1 : ℝ)⁻¹) • t).ofLp =
      ((n + 1 : ℝ)⁻¹) ^ 2 * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) := by
    rw [show (((n + 1 : ℝ)⁻¹) • t).ofLp = ((n + 1 : ℝ)⁻¹) • t.ofLp from rfl,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hquad2 : t.ofLp ⬝ᵥ (((n + 1 : ℝ)⁻¹) • S) *ᵥ t.ofLp =
      (n + 1 : ℝ)⁻¹ * (t.ofLp ⬝ᵥ S *ᵥ t.ofLp) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hre : (↑(n + 1) : ℂ) * (↑⟪((n + 1 : ℝ)⁻¹) • t, θ⟫ * I) + -↑⟪t, θ⟫ * I = 0 := by
    rw [real_inner_smul_left, Complex.ofReal_mul]
    have hc : (↑(n + 1) : ℂ) * ↑((n + 1 : ℝ)⁻¹) = 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    calc
      (↑(n + 1) : ℂ) * (↑((n + 1 : ℝ)⁻¹) * ↑⟪t, θ⟫ * I) + -↑⟪t, θ⟫ * I
          = ((↑(n + 1) : ℂ) * ↑((n + 1 : ℝ)⁻¹)) * (↑⟪t, θ⟫ * I) + -↑⟪t, θ⟫ * I := by ring
      _ = 1 * (↑⟪t, θ⟫ * I) + -↑⟪t, θ⟫ * I := by rw [hc]
      _ = 0 := by ring
  have him : (↑(n + 1) : ℂ) *
        (↑((((n + 1 : ℝ)⁻¹) • t).ofLp ⬝ᵥ S *ᵥ (((n + 1 : ℝ)⁻¹) • t).ofLp) / 2) =
      ↑(t.ofLp ⬝ᵥ (((n + 1 : ℝ)⁻¹) • S) *ᵥ t.ofLp) / 2 := by
    rw [hquad, hquad2, Complex.ofReal_mul, Complex.ofReal_mul]
    have hc : (↑(n + 1) : ℂ) * ↑(((n + 1 : ℝ)⁻¹) ^ 2) = ↑((n + 1 : ℝ)⁻¹) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1
      push_cast
      rw [sq, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    calc
      (↑(n + 1) : ℂ) * (↑(((n + 1 : ℝ)⁻¹) ^ 2) * ↑(t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / 2)
          = ((↑(n + 1) : ℂ) * ↑(((n + 1 : ℝ)⁻¹) ^ 2)) * ↑(t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / 2 := by ring
      _ = ↑((n + 1 : ℝ)⁻¹) * ↑(t.ofLp ⬝ᵥ S *ᵥ t.ofLp) / 2 := by rw [hc]
  linear_combination hre - him

/-- **Finite-sample exact Gaussian IM contour identity**: for any `n : ℕ`, positive-definite
covariance `S`, sample `z : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`, and parameter `θ`, the
`(n + 1)`-observation possibilistic IM contour of the Gaussian location model equals the Gaussian
possibility contour centered at the sample mean `z̄` with covariance `(n + 1)⁻¹ • S`. -/
theorem gaussianLoc_possibilisticIMContour_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) (n : ℕ) (z : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    possibilisticIMContourOnTT univ (gaussianLocMeasure S) (gaussianLocDensity S) (n + 1) z θ =
      gaussianIMContour (((n + 1 : ℝ)⁻¹) • ∑ i : Fin (n + 1), z i) (((n + 1 : ℝ)⁻¹) • S) θ := by
  let zbar : EuclideanSpace ℝ (Fin d) := ((n + 1 : ℝ)⁻¹) • ∑ i : Fin (n + 1), z i
  let Sₙ : Matrix (Fin d) (Fin d) ℝ := ((n + 1 : ℝ)⁻¹) • S
  have hn_pos : (0 : ℝ) < n + 1 := by positivity
  have hSₙ : Sₙ.PosDef := hS.smul (inv_pos.mpr hn_pos)
  have hSₙ_inv : Sₙ⁻¹ = (n + 1 : ℝ) • S⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    dsimp [Sₙ]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne')]
  have hmah_Sₙ (x : EuclideanSpace ℝ (Fin d)) :
      mahalanobisForm Sₙ x = (n + 1 : ℝ) * mahalanobisForm S x := by
    have hlin : Sₙ⁻¹.toEuclideanLin x = (n + 1 : ℝ) • S⁻¹.toEuclideanLin x := by
      rw [hSₙ_inv, map_smul]; rfl
    rw [mahalanobisForm_def, mahalanobisForm_def, hlin, real_inner_smul_right]
  have hmeas_mah : Measurable (mahalanobisForm S) := by
    rw [funext (mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
  have hT_meas : Measurable (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦
      ((n + 1 : ℝ)⁻¹) • ∑ i : Fin (n + 1), w i - θ) := by fun_prop
  have h_lhs :
      possibilisticIMContourOnTT univ (gaussianLocMeasure S) (gaussianLocDensity S) (n + 1) z θ =
        (multivariateGaussian 0 Sₙ).real
          {u : EuclideanSpace ℝ (Fin d) | mahalanobisForm S (zbar - θ) ≤ mahalanobisForm S u} := by
    rw [possibilisticIMContourOnTT_of_mem _ _ _ _ (mem_univ θ), possibilisticIMContour_def]
    have hset : {w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) |
          relativeLikelihood
            (fun ϑ : (univ : Set (EuclideanSpace ℝ (Fin d))) ↦
              sampleDensity (gaussianLocDensity S) (n + 1) ϑ.1) w ⟨θ, trivial⟩ ≤
          relativeLikelihood
            (fun ϑ : (univ : Set (EuclideanSpace ℝ (Fin d))) ↦
              sampleDensity (gaussianLocDensity S) (n + 1) ϑ.1) z ⟨θ, trivial⟩} =
        (fun w : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦
            ((n + 1 : ℝ)⁻¹) • ∑ i : Fin (n + 1), w i - θ) ⁻¹'
          {u : EuclideanSpace ℝ (Fin d) | mahalanobisForm S (zbar - θ) ≤ mahalanobisForm S u} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      rw [relativeLikelihood_gaussianLoc hS n w θ, relativeLikelihood_gaussianLoc hS n z θ,
        Real.exp_le_exp]
      dsimp only [zbar]
      constructor <;> intro h <;> nlinarith
    rw [hset, ← map_measureReal_apply hT_meas (measurableSet_le measurable_const hmeas_mah),
      map_sampleMean_sub_iidLaw hS n θ]
  have h_rhs :
      gaussianIMContour zbar Sₙ θ =
        (multivariateGaussian 0 Sₙ).real
          {u : EuclideanSpace ℝ (Fin d) | mahalanobisForm S (zbar - θ) ≤ mahalanobisForm S u} := by
    rw [gaussianIMContour_def]
    have hC_pos :
        0 < (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Sₙ.det ^ (-(1 : ℝ) / 2) := by
      have := hSₙ.det_pos; positivity
    have hset : {w : EuclideanSpace ℝ (Fin d) |
          multivariateGaussianPDFReal zbar Sₙ w ≤ multivariateGaussianPDFReal zbar Sₙ θ} =
        (fun w : EuclideanSpace ℝ (Fin d) ↦ w - zbar) ⁻¹'
          {u : EuclideanSpace ℝ (Fin d) | mahalanobisForm S (zbar - θ) ≤ mahalanobisForm S u} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, multivariateGaussianPDFReal_def]
      rw [mul_le_mul_iff_right₀ hC_pos, Real.exp_le_exp]
      change -mahalanobisForm Sₙ (w - zbar) / 2 ≤ -mahalanobisForm Sₙ (θ - zbar) / 2 ↔
        mahalanobisForm S (zbar - θ) ≤ mahalanobisForm S (w - zbar)
      rw [hmah_Sₙ, hmah_Sₙ, show θ - zbar = -(zbar - θ) by abel, mahalanobisForm_neg]
      constructor <;> intro h <;> nlinarith
    have hshift : (multivariateGaussian zbar Sₙ).map (fun w : EuclideanSpace ℝ (Fin d) ↦ w - zbar) =
        multivariateGaussian 0 Sₙ := by
      simpa [sub_eq_add_neg] using
        map_affine_multivariateGaussian zbar hSₙ.posSemidef (1 : Matrix (Fin d) (Fin d) ℝ) (-zbar)
    rw [hset, ← map_measureReal_apply (by fun_prop) (measurableSet_le measurable_const hmeas_mah),
      hshift]
  exact h_lhs.trans h_rhs.symm

end GaussianLocFiniteSample

end Papers.arxiv_2507_09007
