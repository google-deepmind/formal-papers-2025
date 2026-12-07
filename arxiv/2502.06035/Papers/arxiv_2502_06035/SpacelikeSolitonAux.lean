module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Yang, "Geometric flows and
   space-periodic solitons on the light-cone", arXiv:2502.06035v1,
   https://arxiv.org/abs/2502.06035, DOI: https://doi.org/10.1016/j.jde.2026.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06035.SpacelikeSolitons
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Remark 4.18 and Hyperbolic Boost Iteration for Space-Like Light-Cone Solitons

This module develops the explicit `cosh` / `legendrePi` / `jacobiAm` representation before the
first curvature zero (Remark 4.18) and the `n`-cycle hyperbolic boost iteration on `LC*`, serving
as the foundation for `Papers.arxiv_2502_06035.SpacelikeSolitonBounds` (Proposition 4.19 and
Corollary 4.20).

## Main declarations

* `Papers.arxiv_2502_06035.spacelikeFirstZero`: first positive curvature zero `s₁` of a
  `μ < 0` space-like soliton profile.
* `Papers.arxiv_2502_06035.spacelikeSoliton_remark413`: Remark 4.18, establishing the three
  equivalent `cosh` representations (arc-length integral, cubic `x`-integral, and incomplete
  elliptic integral of the third kind `legendrePi`) on `[0, s₁)`.
* `Papers.arxiv_2502_06035.spacelike_rot_iterate`,
  `Papers.arxiv_2502_06035.spacelike_soliton_iterate_polar`,
  `Papers.arxiv_2502_06035.spacelike_soliton_unbounded_and_inf_zero_of_rot`: `n`-cycle
  hyperbolic boost iteration and general unboundedness / infimum-zero mechanism.

## Source correspondence

* `cfc250204.tex` (`arXiv:2502.06035v1`): Section 4.3, lines
  1210–1245 (Remark 4.18 and the boost iteration step of Proposition 4.19 `prop-b-space`).
-/

public section

namespace Papers.arxiv_2502_06035

open Filter Matrix MeasureTheory Real Set TauCeti.Real
open scoped Interval Topology

/-! ### 1. Remark 4.18: explicit `cosh` / `legendrePi` / `jacobiAm` representation on `[0, s₁)` -/

/-- First positive zero `s₁ = (2 / √(x₃ - x₁)) F(arcsin √(-x₁ / (x₂ - x₁)), k)` of the
`μ < 0` space-like soliton curvature profile. -/
noncomputable def spacelikeFirstZero (lam μ : ℝ) : ℝ :=
  let x₁ := cubicRoot1 lam μ
  let x₂ := cubicRoot2 lam μ
  let x₃ := cubicRoot3 lam μ
  2 / √(x₃ - x₁) *
    legendreF (arcsin √(-x₁ / (x₂ - x₁))) √((x₂ - x₁) / (x₃ - x₁))

theorem spacelikeFirstZero_def (lam μ : ℝ) :
    spacelikeFirstZero lam μ =
      2 / √(cubicRoot3 lam μ - cubicRoot1 lam μ) *
        legendreF (arcsin √(-cubicRoot1 lam μ / (cubicRoot2 lam μ - cubicRoot1 lam μ)))
          √((cubicRoot2 lam μ - cubicRoot1 lam μ) / (cubicRoot3 lam μ - cubicRoot1 lam μ)) := by
  rfl

@[simp, grind =] theorem spacelikeFirstZero_apply (lam μ : ℝ) :
    spacelikeFirstZero lam μ =
      2 / √(cubicRoot3 lam μ - cubicRoot1 lam μ) *
        legendreF (arcsin √(-cubicRoot1 lam μ / (cubicRoot2 lam μ - cubicRoot1 lam μ)))
          √((cubicRoot2 lam μ - cubicRoot1 lam μ) / (cubicRoot3 lam μ - cubicRoot1 lam μ)) := by
  rfl

/-- Bounds and amplitude properties on `[0, spacelikeFirstZero lam μ)` for `μ < 0`. -/
theorem spacelike_first_zero_props {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    let r₁ := cubicRoot1 lam μ
    let r₂ := cubicRoot2 lam μ
    let r₃ := cubicRoot3 lam μ
    let m := √((r₂ - r₁) / (r₃ - r₁))
    let freq := √(r₃ - r₁) / 2
    let amp := arcsin √(-r₁ / (r₂ - r₁))
    let z₁ := spacelikeFirstZero lam μ
    0 < amp ∧ amp < π / 2 ∧ sin amp = √(-r₁ / (r₂ - r₁)) ∧
      0 < z₁ ∧ z₁ < solitonPeriod r₁ r₂ r₃ / 2 ∧
      (∀ s ∈ Ico 0 z₁, 0 ≤ jacobiAm m (freq * s) ∧ jacobiAm m (freq * s) < amp ∧
        jacobiSolitonCurvature r₁ r₂ r₃ s < 0 ∧
        (r₂ - r₁) / (-r₁) * sin (jacobiAm m (freq * s)) ^ 2 < 1) := by
  intro x₁ x₂ x₃ k α φ₁ s₁
  have hx1_neg : x₁ < 0 := cubicRoot1_neg hroots
  have hx2_pos : 0 < x₂ := cubicRoot2_pos_of_mu_neg hroots hμ
  have h12 : x₁ < x₂ := cubicRoot1_lt_cubicRoot2 hroots
  have h23 : x₂ < x₃ := cubicRoot2_lt_cubicRoot3 hroots
  have hk2 : k ^ 2 < 1 := solitonModulus_sq_lt_one h12 h23
  have hr_pos : 0 < -x₁ / (x₂ - x₁) := div_pos (neg_pos.mpr hx1_neg) (sub_pos.mpr h12)
  have hr_lt1 : -x₁ / (x₂ - x₁) < 1 := (div_lt_one (sub_pos.mpr h12)).mpr (by linarith)
  have hsq_pos : 0 < √(-x₁ / (x₂ - x₁)) := sqrt_pos.mpr hr_pos
  have hsq_lt1 : √(-x₁ / (x₂ - x₁)) < 1 := by
    rw [sqrt_lt' one_pos]; simpa using hr_lt1
  have hφ1_pos : 0 < φ₁ := arcsin_pos.mpr hsq_pos
  have hφ1_lt : φ₁ < π / 2 := arcsin_lt_pi_div_two.mpr hsq_lt1
  have hsin_φ1 : sin φ₁ = √(-x₁ / (x₂ - x₁)) :=
    sin_arcsin (by linarith) hsq_lt1.le
  have hrt_pos : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  have hF_pos : 0 < legendreF φ₁ k := legendreF_pos hk2 hφ1_pos
  have hs1_pos : 0 < s₁ := by
    change 0 < spacelikeFirstZero lam μ
    rw [spacelikeFirstZero_apply]; exact mul_pos (div_pos two_pos hrt_pos) hF_pos
  have hF_lt_K : legendreF φ₁ k < legendreK k := by
    rw [legendreK_def]
    exact strictMono_legendreF hk2 hφ1_lt
  have hs1_lt : s₁ < solitonPeriod x₁ x₂ x₃ / 2 := by
    change spacelikeFirstZero lam μ < solitonPeriod x₁ x₂ x₃ / 2
    rw [spacelikeFirstZero_apply, solitonPeriod_apply]
    have hmul : 2 / √(x₃ - x₁) * legendreF φ₁ k < 2 / √(x₃ - x₁) * legendreK k :=
      mul_lt_mul_of_pos_left hF_lt_K (div_pos two_pos hrt_pos)
    have hhalf : 4 / √(x₃ - x₁) * legendreK k / 2 = 2 / √(x₃ - x₁) * legendreK k := by ring
    linarith
  refine ⟨hφ1_pos, hφ1_lt, hsin_φ1, hs1_pos, hs1_lt, fun s hs ↦ ?_⟩
  have hα_pos : 0 < α := half_pos hrt_pos
  have hαs1 : α * s₁ = legendreF φ₁ k := by
    change α * spacelikeFirstZero lam μ = legendreF φ₁ k
    rw [spacelikeFirstZero_apply]
    have hmul : (√(x₃ - x₁) / 2) * (2 / √(x₃ - x₁)) = 1 := by
      field_simp [hrt_pos.ne']
    rw [← mul_assoc, hmul, one_mul]
  have hαs_nonneg : 0 ≤ α * s := mul_nonneg hα_pos.le hs.1
  have hαs_lt : α * s < legendreF φ₁ k := by
    rw [← hαs1]; exact mul_lt_mul_of_pos_left hs.2 hα_pos
  have ham_mono : StrictMono (jacobiAm k) := strictMono_jacobiAm k
  have ham0 : jacobiAm k 0 = 0 := jacobiAm_zero k
  have ham_nonneg : 0 ≤ jacobiAm k (α * s) := by
    rw [← ham0]; exact ham_mono.monotone hαs_nonneg
  have ham_lt : jacobiAm k (α * s) < φ₁ := by
    rw [← jacobiAm_legendreF hk2 φ₁]; exact ham_mono hαs_lt
  have hsin_lt : sin (jacobiAm k (α * s)) < sin φ₁ :=
    sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hφ1_lt.le ham_lt
  have hsin_nonneg : 0 ≤ sin (jacobiAm k (α * s)) :=
    sin_nonneg_of_nonneg_of_le_pi ham_nonneg (by linarith [pi_pos])
  have hsin_sq_lt : sin (jacobiAm k (α * s)) ^ 2 < -x₁ / (x₂ - x₁) := by
    have h1 : sin (jacobiAm k (α * s)) ^ 2 < sin φ₁ ^ 2 := by nlinarith
    rwa [hsin_φ1, sq_sqrt hr_pos.le] at h1
  have hkg_neg : jacobiSolitonCurvature x₁ x₂ x₃ s < 0 := by
    rw [jacobiSolitonCurvature_apply, jacobiSn_def]
    have hmul : (x₂ - x₁) * sin (jacobiAm k (α * s)) ^ 2 < -x₁ := by
      have := (lt_div_iff₀ (sub_pos.mpr h12)).mp hsin_sq_lt
      linarith
    linarith
  have hα2_lt : (x₂ - x₁) / (-x₁) * sin (jacobiAm k (α * s)) ^ 2 < 1 := by
    have hmul : (x₂ - x₁) * sin (jacobiAm k (α * s)) ^ 2 < -x₁ := by
      have := (lt_div_iff₀ (sub_pos.mpr h12)).mp hsin_sq_lt
      linarith
    rw [div_mul_eq_mul_div, div_lt_one (neg_pos.mpr hx1_neg)]
    exact hmul
  exact ⟨ham_nonneg, ham_lt, hkg_neg, hα2_lt⟩

private lemma spacelikeSoliton_cosh_eq {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) {s : ℝ}
    (hs : s ∈ Ico 0 (spacelikeFirstZero lam μ)) :
    let kg := jacobiSolitonCurvature (cubicRoot1 lam μ) (cubicRoot2 lam μ) (cubicRoot3 lam μ)
    spacelikeSolitonPsi lam μ s =
      cosh (∫ t in (0 : ℝ)..s, √(-μ) / kg t) * (-kg s / √(-μ)) := by
  intro kg
  set ψ := spacelikeSolitonPsi lam μ
  set θ := spacelikeSolitonTheta lam μ
  set s₁ := spacelikeFirstZero lam μ
  have hprops := spacelike_first_zero_props hμ hroots
  have hkg_neg_on : ∀ t ∈ Ico 0 s₁, kg t < 0 := fun t ht ↦ (hprops.2.2.2.2.2 t ht).2.2.1
  have hrt_pos : 0 < √(-μ) := sqrt_pos.mpr (neg_pos.mpr hμ)
  have hsin_pos_on : ∀ t ∈ Icc 0 s, 0 < sin (θ t) := fun t ht ↦ by
    have hkg_t : kg t < 0 := hkg_neg_on t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩
    have hmul := spacelikeSolitonPsi_mul_sin_theta hμ hroots t
    have hψ_t : 0 < ψ t := spacelikeSolitonPsi_pos hμ hroots t
    have hpos : 0 < -kg t / √(-μ) := div_pos (neg_pos.mpr hkg_t) hrt_pos
    nlinarith
  have hθ_mono : StrictMono θ :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [(hasDerivAt_spacelikeSolitonTheta hμ hroots t).deriv]
      exact inv_pos.mpr (spacelikeSolitonPsi_pos hμ hroots t)
  have hθ_cont : Continuous θ := (contDiff_spacelikeSolitonTheta hμ hroots).continuous
  have hθ0 : θ 0 = π / 2 := spacelikeSolitonTheta_zero lam μ
  have hθ_range : ∀ t ∈ Icc 0 s, θ t ∈ Ioo 0 π := fun t ht ↦ by
    have hge : π / 2 ≤ θ t := by
      rw [← hθ0]; exact hθ_mono.monotone ht.1
    refine ⟨by linarith [pi_pos], ?_⟩
    by_contra hnot; push Not at hnot
    have hmem : π ∈ Icc (θ 0) (θ t) := ⟨by rw [hθ0]; linarith [pi_pos], hnot⟩
    obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc ht.1 hθ_cont.continuousOn hmem
    have hsu := hsin_pos_on u ⟨hu.1, le_trans hu.2 ht.2⟩
    rw [hu_eq, sin_pi] at hsu
    exact lt_irrefl 0 hsu
  let F : ℝ → ℝ := fun t ↦ log (sin (θ t / 2)) - log (cos (θ t / 2))
  have hF_deriv : ∀ t ∈ Icc 0 s, HasDerivAt F (-(√(-μ) / kg t)) t := fun t ht ↦ by
    have hθt := hθ_range t ht
    have hsin2 : 0 < sin (θ t / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθt.1])
      (by linarith [hθt.2, pi_pos])
    have hcos2 : 0 < cos (θ t / 2) := cos_pos_of_mem_Ioo
      ⟨by linarith [hθt.1, pi_pos], by linarith [hθt.2]⟩
    have hθd : HasDerivAt θ ((ψ t)⁻¹) t := hasDerivAt_spacelikeSolitonTheta hμ hroots t
    have hhalf : HasDerivAt (fun x ↦ θ x / 2) ((ψ t)⁻¹ / 2) t := hθd.div_const 2
    have hd1 : HasDerivAt (fun x ↦ log (sin (θ x / 2)))
        (cos (θ t / 2) * ((ψ t)⁻¹ / 2) / sin (θ t / 2)) t := by
      have h1 : HasDerivAt (fun x ↦ sin (θ x / 2)) (cos (θ t / 2) * ((ψ t)⁻¹ / 2)) t :=
        hhalf.sin
      exact h1.log hsin2.ne'
    have hd2 : HasDerivAt (fun x ↦ log (cos (θ x / 2)))
        (-(sin (θ t / 2)) * ((ψ t)⁻¹ / 2) / cos (θ t / 2)) t := by
      have h2 : HasDerivAt (fun x ↦ cos (θ x / 2)) (-(sin (θ t / 2)) * ((ψ t)⁻¹ / 2)) t :=
        hhalf.cos
      exact h2.log hcos2.ne'
    refine (hd1.sub hd2).congr_deriv ?_
    have hψne : ψ t ≠ 0 := (spacelikeSolitonPsi_pos hμ hroots t).ne'
    have hkg_ne : kg t ≠ 0 := (hkg_neg_on t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩).ne
    have htrig : sin (θ t / 2) ^ 2 + cos (θ t / 2) ^ 2 = 1 := sin_sq_add_cos_sq (θ t / 2)
    have h2sin : sin (θ t) = 2 * sin (θ t / 2) * cos (θ t / 2) := by
      have := sin_two_mul (θ t / 2); rwa [show 2 * (θ t / 2) = θ t by ring] at this
    have hmul : ψ t * sin (θ t) = -kg t / √(-μ) :=
      spacelikeSolitonPsi_mul_sin_theta hμ hroots t
    have hψsin : ψ t * (2 * sin (θ t / 2) * cos (θ t / 2)) = -kg t / √(-μ) := by
      rw [← h2sin]; exact hmul
    have hkey : ψ t * (2 * sin (θ t / 2) * cos (θ t / 2)) * √(-μ) = -kg t := by
      rw [hψsin, div_mul_cancel₀ _ hrt_pos.ne']
    have hnum_eq : cos (θ t / 2) * ((ψ t)⁻¹ / 2) * cos (θ t / 2) -
        -(sin (θ t / 2)) * ((ψ t)⁻¹ / 2) * sin (θ t / 2) =
        -(√(-μ) / kg t) * (sin (θ t / 2) * cos (θ t / 2)) := by
      have hψ_prod : ψ t * (2 * sin (θ t / 2) * cos (θ t / 2)) * √(-μ) *
          (cos (θ t / 2) * ((ψ t)⁻¹ / 2) * cos (θ t / 2) -
            -(sin (θ t / 2)) * ((ψ t)⁻¹ / 2) * sin (θ t / 2)) =
          ψ t * (2 * sin (θ t / 2) * cos (θ t / 2)) * √(-μ) *
          (-(√(-μ) / kg t) * (sin (θ t / 2) * cos (θ t / 2))) := by
        calc ψ t * (2 * sin (θ t / 2) * cos (θ t / 2)) * √(-μ) *
              (cos (θ t / 2) * ((ψ t)⁻¹ / 2) * cos (θ t / 2) -
                -(sin (θ t / 2)) * ((ψ t)⁻¹ / 2) * sin (θ t / 2))
            = (ψ t * (ψ t)⁻¹) * √(-μ) * sin (θ t / 2) * cos (θ t / 2) *
                (sin (θ t / 2) ^ 2 + cos (θ t / 2) ^ 2) := by ring
          _ = √(-μ) * sin (θ t / 2) * cos (θ t / 2) := by
              rw [mul_inv_cancel₀ hψne, htrig, one_mul, mul_one]
          _ = -kg t * (-(√(-μ) / kg t) * (sin (θ t / 2) * cos (θ t / 2))) := by
              field_simp [hkg_ne]
          _ = ψ t * (2 * sin (θ t / 2) * cos (θ t / 2)) * √(-μ) *
                (-(√(-μ) / kg t) * (sin (θ t / 2) * cos (θ t / 2))) := by rw [hkey]
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hψne (by positivity)) hrt_pos.ne') hψ_prod
    have hdiv_eq : cos (θ t / 2) * ((ψ t)⁻¹ / 2) / sin (θ t / 2) -
        -(sin (θ t / 2)) * ((ψ t)⁻¹ / 2) / cos (θ t / 2) =
        (cos (θ t / 2) * ((ψ t)⁻¹ / 2) * cos (θ t / 2) -
          -(sin (θ t / 2)) * ((ψ t)⁻¹ / 2) * sin (θ t / 2)) /
          (sin (θ t / 2) * cos (θ t / 2)) := by
      field_simp [hsin2.ne', hcos2.ne']
    rw [hdiv_eq, hnum_eq, mul_div_cancel_right₀ _ (mul_ne_zero hsin2.ne' hcos2.ne')]
  have hkg_cont : Continuous kg :=
    (contDiff_jacobiSolitonCurvature cubicRoot_sum (cubicRoot1_lt_cubicRoot2 hroots)
      (cubicRoot2_lt_cubicRoot3 hroots)).continuous
  have hint_cont : ContinuousOn (fun t ↦ -(√(-μ) / kg t)) (uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    refine (continuousOn_const.div hkg_cont.continuousOn ?_).neg
    rintro t ⟨ht1, ht2⟩
    exact (hkg_neg_on t ⟨ht1, lt_of_le_of_lt ht2 hs.2⟩).ne
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hF_deriv t (by rwa [uIcc_of_le hs.1] at ht))
    (hint_cont.intervalIntegrable)
  have hF0 : F 0 = 0 := by
    simp only [F, θ, spacelikeSolitonTheta_zero]
    rw [show π / 2 / 2 = π / 4 by ring, sin_pi_div_four, cos_pi_div_four, sub_self]
  have hFs : F s = -(∫ t in (0 : ℝ)..s, √(-μ) / kg t) := by
    rw [intervalIntegral.integral_neg] at hFTC; linarith [hF0]
  have hθs := hθ_range s ⟨hs.1, le_refl s⟩
  have hsin2 : 0 < sin (θ s / 2) := sin_pos_of_pos_of_lt_pi (by linarith [hθs.1])
    (by linarith [hθs.2, pi_pos])
  have hcos2 : 0 < cos (θ s / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [hθs.1, pi_pos], by linarith [hθs.2]⟩
  have hcosh_F : cosh (F s) = (sin (θ s))⁻¹ := by
    rw [cosh_eq]
    have he1 : exp (F s) = sin (θ s / 2) / cos (θ s / 2) := by
      simp only [F, exp_sub, exp_log hsin2, exp_log hcos2]
    have he2 : exp (-F s) = cos (θ s / 2) / sin (θ s / 2) := by
      rw [exp_neg, he1, inv_div]
    rw [he1, he2]
    have h2sin : sin (θ s) = 2 * sin (θ s / 2) * cos (θ s / 2) := by
      have := sin_two_mul (θ s / 2); rwa [show 2 * (θ s / 2) = θ s by ring] at this
    rw [h2sin]
    have htrig := sin_sq_add_cos_sq (θ s / 2)
    field_simp [hsin2.ne', hcos2.ne']; linarith
  have hcosh_int : cosh (∫ t in (0 : ℝ)..s, √(-μ) / kg t) = (sin (θ s))⁻¹ := by
    rw [← cosh_neg, ← hFs, hcosh_F]
  have hmul : ψ s * sin (θ s) = -kg s / √(-μ) :=
    spacelikeSolitonPsi_mul_sin_theta hμ hroots s
  have hsin_ne : sin (θ s) ≠ 0 := (hsin_pos_on s ⟨hs.1, le_refl s⟩).ne'
  change ψ s = _
  rw [hcosh_int, ← hmul]
  field_simp [hsin_ne]

private lemma spacelikeSoliton_integral_eq_legendrePi {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) {s : ℝ}
    (hs : s ∈ Ico 0 (spacelikeFirstZero lam μ)) :
    let u₁ := cubicRoot1 lam μ
    let u₂ := cubicRoot2 lam μ
    let u₃ := cubicRoot3 lam μ
    let m := √((u₂ - u₁) / (u₃ - u₁))
    let freq := √(u₃ - u₁) / 2
    let n := (u₂ - u₁) / (-u₁)
    let curv := jacobiSolitonCurvature u₁ u₂ u₃
    ∫ t in (0 : ℝ)..s, √(-μ) / curv t =
      2 * √(-μ) / (u₁ * √(u₃ - u₁)) * legendrePi (jacobiAm m (freq * s)) m n := by
  intro x₁ x₂ x₃ k α α2 kg
  have hx1_neg : x₁ < 0 := cubicRoot1_neg hroots
  have h12 : x₁ < x₂ := cubicRoot1_lt_cubicRoot2 hroots
  have h23 : x₂ < x₃ := cubicRoot2_lt_cubicRoot3 hroots
  have hk2 : k ^ 2 < 1 := solitonModulus_sq_lt_one h12 h23
  have hrt_pos : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  have hprops := spacelike_first_zero_props hμ hroots
  set φ₁ := arcsin √(-x₁ / (x₂ - x₁))
  set s₁ := spacelikeFirstZero lam μ
  let P : ℝ → ℝ := fun t ↦ 2 * √(-μ) / (x₁ * √(x₃ - x₁)) * legendrePi (jacobiAm k (α * t)) k α2
  have hpi_cont : ContinuousOn
      (fun θ ↦ (1 - α2 * sin θ ^ 2)⁻¹ * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ))
      (Ioo (-φ₁) φ₁) := by
    have hdenom1 : ∀ θ ∈ Ioo (-φ₁) φ₁, 1 - α2 * sin θ ^ 2 ≠ 0 := fun θ hθ ↦ by
      have habs : |sin θ| < sin φ₁ := by
        rw [abs_lt]
        have h1 : sin θ < sin φ₁ :=
          sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hprops.2.1, hθ.1]) hprops.2.1.le hθ.2
        have h2 : -sin φ₁ < sin θ := by
          rw [← sin_neg]
          exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hprops.2.1])
            (by linarith [hprops.2.1, hθ.2]) hθ.1
        exact ⟨h2, h1⟩
      have hsq : sin θ ^ 2 < -x₁ / (x₂ - x₁) := by
        have h1 : sin θ ^ 2 < sin φ₁ ^ 2 := by nlinarith [abs_nonneg (sin θ), sq_abs (sin θ)]
        rwa [hprops.2.2.1, sq_sqrt (div_pos (neg_pos.mpr hx1_neg) (sub_pos.mpr h12)).le] at h1
      have hmul : α2 * sin θ ^ 2 < 1 := by
        dsimp only [α2]; rw [div_mul_eq_mul_div, div_lt_one (neg_pos.mpr hx1_neg)]
        have := (lt_div_iff₀ (sub_pos.mpr h12)).mp hsq; linarith
      linarith
    have hdenom2 : ∀ θ : ℝ, 0 < 1 - k ^ 2 * sin θ ^ 2 := fun θ ↦ by
      have hsin1 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
      have hk_nn : 0 ≤ k ^ 2 := sq_nonneg k
      nlinarith
    have hc1 : ContinuousOn (fun θ ↦ (1 - α2 * sin θ ^ 2)⁻¹) (Ioo (-φ₁) φ₁) :=
      (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).continuousOn.inv₀ hdenom1
    have hc2 : Continuous (fun θ ↦ (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) :=
      (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).rpow_const
        fun θ ↦ Or.inl (hdenom2 θ).ne'
    exact hc1.mul hc2.continuousOn
  have hP_deriv : ∀ t ∈ Icc 0 s, HasDerivAt P (√(-μ) / kg t) t := fun t ht ↦ by
    have ht' : t ∈ Ico 0 s₁ := ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩
    have hpt := hprops.2.2.2.2.2 t ht'
    set φ := jacobiAm k (α * t)
    have hφ_mem : φ ∈ Ioo (-φ₁) φ₁ := ⟨by linarith [hprops.1, hpt.1], hpt.2.1⟩
    have hsub : uIcc 0 φ ⊆ Ioo (-φ₁) φ₁ := by
      rw [uIcc_of_le hpt.1]
      exact fun x hx ↦ ⟨by linarith [hprops.1, hx.1], lt_of_le_of_lt hx.2 hpt.2.1⟩
    have hpi_d : HasDerivAt (fun x ↦ legendrePi x k α2)
        ((1 - α2 * sin φ ^ 2)⁻¹ * (1 - k ^ 2 * sin φ ^ 2) ^ (-1 / 2 : ℝ)) φ := by
      have hdef : (fun x ↦ legendrePi x k α2) = fun x ↦
          ∫ θ in (0 : ℝ)..x, (1 - α2 * sin θ ^ 2)⁻¹ * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
        funext fun x ↦ legendrePi_def x k α2
      rw [hdef]
      exact intervalIntegral.integral_hasDerivAt_right
        ((hpi_cont.mono hsub).intervalIntegrable)
        (hpi_cont.stronglyMeasurableAtFilter isOpen_Ioo φ hφ_mem)
        (hpi_cont.continuousAt (isOpen_Ioo.mem_nhds hφ_mem))
    have ham_d : HasDerivAt (fun x ↦ jacobiAm k (α * x)) (jacobiDn k (α * t) * α) t := by
      have h1 := hasDerivAt_jacobiAm hk2 (α * t)
      have h2 : HasDerivAt (fun x ↦ α * x) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      exact h1.comp t h2
    have hcomp := (hpi_d.comp t ham_d).const_mul (2 * √(-μ) / (x₁ * √(x₃ - x₁)))
    refine hcomp.congr_deriv ?_
    have hdn_pos : 0 < 1 - k ^ 2 * sin φ ^ 2 := by
      have hsin1 : sin φ ^ 2 ≤ 1 := sin_sq_le_one φ
      nlinarith [sq_nonneg k]
    have hdn_eq : jacobiDn k (α * t) = √(1 - k ^ 2 * sin φ ^ 2) := by
      rw [jacobiDn_def, jacobiSn_def]
    have hrpow : (1 - k ^ 2 * sin φ ^ 2) ^ (-1 / 2 : ℝ) * √(1 - k ^ 2 * sin φ ^ 2) = 1 := by
      rw [sqrt_eq_rpow, ← rpow_add hdn_pos]
      norm_num
    have hkg_eq : kg t = x₁ * (1 - α2 * sin φ ^ 2) := by
      change jacobiSolitonCurvature x₁ x₂ x₃ t = x₁ * (1 - α2 * sin φ ^ 2)
      rw [jacobiSolitonCurvature_apply, jacobiSn_def]
      dsimp only [α2, φ, k, α]; field_simp [hx1_neg.ne]; ring
    have h1α2_ne : 1 - α2 * sin φ ^ 2 ≠ 0 := by
      have hlt1 : α2 * sin φ ^ 2 < 1 := hpt.2.2.2
      linarith
    rw [hdn_eq, hkg_eq]
    dsimp only [α]
    have hcalc : (1 - α2 * sin φ ^ 2)⁻¹ * (1 - k ^ 2 * sin φ ^ 2) ^ (-1 / 2 : ℝ) *
        (√(1 - k ^ 2 * sin φ ^ 2) * (√(x₃ - x₁) / 2)) =
        (1 - α2 * sin φ ^ 2)⁻¹ * (√(x₃ - x₁) / 2) := by
      calc (1 - α2 * sin φ ^ 2)⁻¹ * (1 - k ^ 2 * sin φ ^ 2) ^ (-1 / 2 : ℝ) *
            (√(1 - k ^ 2 * sin φ ^ 2) * (√(x₃ - x₁) / 2))
          = (1 - α2 * sin φ ^ 2)⁻¹ *
            ((1 - k ^ 2 * sin φ ^ 2) ^ (-1 / 2 : ℝ) * √(1 - k ^ 2 * sin φ ^ 2)) *
            (√(x₃ - x₁) / 2) := by ring
        _ = (1 - α2 * sin φ ^ 2)⁻¹ * (√(x₃ - x₁) / 2) := by rw [hrpow, mul_one]
    rw [hcalc]
    field_simp [hx1_neg.ne, hrt_pos.ne', h1α2_ne]
  have hkg_cont : Continuous kg :=
    (contDiff_jacobiSolitonCurvature cubicRoot_sum h12 h23).continuous
  have hint_cont : ContinuousOn (fun t ↦ √(-μ) / kg t) (uIcc 0 s) := by
    rw [uIcc_of_le hs.1]
    exact continuousOn_const.div hkg_cont.continuousOn fun t ht ↦
      (hprops.2.2.2.2.2 t ⟨ht.1, lt_of_le_of_lt ht.2 hs.2⟩).2.2.1.ne
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hP_deriv t (by rwa [uIcc_of_le hs.1] at ht)) hint_cont.intervalIntegrable
  have hP0 : P 0 = 0 := by
    simp only [P, mul_zero, jacobiAm_zero, legendrePi_zero, mul_zero]
  rw [hFTC, hP0, sub_zero]

private lemma spacelikeSoliton_xint_eq_legendrePi {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) {s : ℝ}
    (hs : s ∈ Ico 0 (spacelikeFirstZero lam μ)) :
    let v₁ := cubicRoot1 lam μ
    let v₂ := cubicRoot2 lam μ
    let v₃ := cubicRoot3 lam μ
    let m := √((v₂ - v₁) / (v₃ - v₁))
    let freq := √(v₃ - v₁) / 2
    let n := (v₂ - v₁) / (-v₁)
    let curv := jacobiSolitonCurvature v₁ v₂ v₃
    √(-μ) * ∫ x in v₁..curv s, (x * √(x ^ 3 - lam * x - μ))⁻¹ =
      2 * √(-μ) / (v₁ * √(v₃ - v₁)) * legendrePi (jacobiAm m (freq * s)) m n := by
  intro x₁ x₂ x₃ k α α2 kg
  have hx1_neg : x₁ < 0 := cubicRoot1_neg hroots
  have h12 : x₁ < x₂ := cubicRoot1_lt_cubicRoot2 hroots
  have h23 : x₂ < x₃ := cubicRoot2_lt_cubicRoot3 hroots
  have hrt_pos : 0 < √(x₃ - x₁) := sqrt_pos.mpr (by linarith)
  have hprops := spacelike_first_zero_props hμ hroots
  have hpt := hprops.2.2.2.2.2 s hs
  set φ := jacobiAm k (α * s)
  rcases eq_or_lt_of_le hpt.1 with hφ0 | hφ_pos
  · have hkg_x1 : kg s = x₁ := by
      change jacobiSolitonCurvature x₁ x₂ x₃ s = x₁
      rw [jacobiSolitonCurvature_apply, jacobiSn_def]
      change x₁ + (x₂ - x₁) * sin φ ^ 2 = x₁
      rw [← hφ0, sin_zero]; ring
    rw [hkg_x1, intervalIntegral.integral_same, mul_zero, ← hφ0, legendrePi_zero, mul_zero]
  · let f : ℝ → ℝ := fun θ ↦ x₁ + (x₂ - x₁) * sin θ ^ 2
    let f' : ℝ → ℝ := fun θ ↦ 2 * (x₂ - x₁) * sin θ * cos θ
    have hf_d : ∀ θ : ℝ, HasDerivAt f (f' θ) θ := fun θ ↦ by
      have h := ((hasDerivAt_sin θ).pow 2).const_mul (x₂ - x₁)
      exact (h.const_add x₁).congr_deriv (by dsimp only [f']; ring)
    have hf'_pos : ∀ θ ∈ Ioo 0 φ, 0 < f' θ := fun θ hθ ↦ by
      have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1
        (lt_trans hθ.2 (lt_trans hpt.2.1 (by linarith [hprops.2.1, pi_pos])))
      have hcos : 0 < cos θ := cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, pi_pos], lt_trans hθ.2 (lt_trans hpt.2.1 hprops.2.1)⟩
      dsimp only [f']; positivity
    have hf_cont : Continuous f :=
      continuous_const.add (continuous_const.mul (continuous_sin.pow 2))
    have hf_mono : StrictMonoOn f (Icc 0 φ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 φ) hf_cont.continuousOn fun θ hθ ↦ by
        rw [interior_Icc] at hθ; rw [(hf_d θ).deriv]; exact hf'_pos θ hθ
    have hf0 : f 0 = x₁ := by simp only [f, sin_zero]; ring
    have hfφ : f φ = kg s := by
      change f φ = jacobiSolitonCurvature x₁ x₂ x₃ s
      rw [jacobiSolitonCurvature_apply, jacobiSn_def]
    have himg : f '' Ioo 0 φ = Ioo x₁ (kg s) := by
      ext y; constructor
      · rintro ⟨θ, hθ, rfl⟩
        exact ⟨hf0 ▸ hf_mono ⟨le_refl 0, hφ_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1,
          hfφ ▸ hf_mono ⟨hθ.1.le, hθ.2.le⟩ ⟨hφ_pos.le, le_refl φ⟩ hθ.2⟩
      · intro hy
        have hmem : y ∈ Icc (f 0) (f φ) := ⟨by rw [hf0]; exact hy.1.le, by rw [hfφ]; exact hy.2.le⟩
        obtain ⟨θ, hθ, rfl⟩ := intermediate_value_Icc hφ_pos.le hf_cont.continuousOn hmem
        refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
        · exact lt_of_le_of_ne hθ.1 (fun h ↦ by subst h; rw [hf0] at hy; exact lt_irrefl _ hy.1)
        · exact lt_of_le_of_ne hθ.2 (fun h ↦ by subst h; rw [hfφ] at hy; exact lt_irrefl _ hy.2)
    have hx1_le : x₁ ≤ kg s := (jacobiSolitonCurvature_mem_Icc h12 s).1
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ ↦ (hf_d θ).hasDerivWithinAt)
      (hf_mono.injOn.mono Ioo_subset_Icc_self)
      (fun x ↦ (x * √(x ^ 3 - lam * x - μ))⁻¹)
    rw [himg] at hcov
    have hL : ∫ x in x₁..kg s, (x * √(x ^ 3 - lam * x - μ))⁻¹ =
        ∫ x in Ioo x₁ (kg s), (x * √(x ^ 3 - lam * x - μ))⁻¹ := by
      rw [intervalIntegral.integral_of_le hx1_le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hR : legendrePi φ k α2 =
        ∫ θ in Ioo 0 φ, (1 - α2 * sin θ ^ 2)⁻¹ * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
      rw [legendrePi_def, intervalIntegral.integral_of_le hφ_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ θ in Ioo 0 φ, |f' θ| • (f θ * √(f θ ^ 3 - lam * f θ - μ))⁻¹ =
        ∫ θ in Ioo 0 φ, (2 / (x₁ * √(x₃ - x₁))) *
          ((1 - α2 * sin θ ^ 2)⁻¹ * (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1
        (lt_trans hθ.2 (lt_trans hpt.2.1 (by linarith [hprops.2.1, pi_pos])))
      have hcos : 0 < cos θ := cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, pi_pos], lt_trans hθ.2 (lt_trans hpt.2.1 hprops.2.1)⟩
      have hdn_pos : 0 < 1 - k ^ 2 * sin θ ^ 2 := by
        have h1 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
        have hk2 := solitonModulus_sq_lt_one h12 h23
        nlinarith [sq_nonneg k]
      have hfac : f θ ^ 3 - lam * f θ - μ =
          ((x₂ - x₁) * sin θ * cos θ * √(x₃ - x₁) * √(1 - k ^ 2 * sin θ ^ 2)) ^ 2 := by
        rw [cubic_factor hroots (f θ)]
        have h1 : f θ - x₁ = (x₂ - x₁) * sin θ ^ 2 := by dsimp only [f]; ring
        have h2 : f θ - x₂ = -((x₂ - x₁) * cos θ ^ 2) := by
          dsimp only [f]; linear_combination (x₂ - x₁) * sin_sq_add_cos_sq θ
        have h3 : f θ - x₃ = -((x₃ - x₁) * (1 - k ^ 2 * sin θ ^ 2)) := by
          dsimp only [f, k]
          rw [sq_sqrt (div_nonneg (sub_nonneg.mpr h12.le) (sub_nonneg.mpr (by linarith)))]
          field_simp [(by linarith : x₃ - x₁ ≠ 0)]; ring
        rw [h1, h2, h3]
        have hsq3 : √(x₃ - x₁) ^ 2 = x₃ - x₁ := sq_sqrt (by linarith)
        have hsqd : √(1 - k ^ 2 * sin θ ^ 2) ^ 2 = 1 - k ^ 2 * sin θ ^ 2 := sq_sqrt hdn_pos.le
        calc (x₂ - x₁) * sin θ ^ 2 * -((x₂ - x₁) * cos θ ^ 2) *
              -((x₃ - x₁) * (1 - k ^ 2 * sin θ ^ 2))
            = (x₂ - x₁) ^ 2 * sin θ ^ 2 * cos θ ^ 2 * (√(x₃ - x₁) ^ 2) *
              (√(1 - k ^ 2 * sin θ ^ 2) ^ 2) := by rw [hsq3, hsqd]; ring
          _ = ((x₂ - x₁) * sin θ * cos θ * √(x₃ - x₁) * √(1 - k ^ 2 * sin θ ^ 2)) ^ 2 := by ring
      have hsqrt_eq : √(f θ ^ 3 - lam * f θ - μ) =
          (x₂ - x₁) * sin θ * cos θ * √(x₃ - x₁) * √(1 - k ^ 2 * sin θ ^ 2) := by
        rw [hfac, sqrt_sq (by positivity)]
      have hf_eq : f θ = x₁ * (1 - α2 * sin θ ^ 2) := by
        dsimp only [f, α2]; field_simp [hx1_neg.ne]; ring
      have h1α2_pos : 0 < 1 - α2 * sin θ ^ 2 := by
        have hsin_lt : sin θ < sin φ :=
          sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hθ.1, pi_pos])
            (le_trans hpt.2.1.le hprops.2.1.le) hθ.2
        have hα2_pos : 0 < α2 := div_pos (sub_pos.mpr h12) (neg_pos.mpr hx1_neg)
        have hmul_lt : α2 * sin θ ^ 2 < α2 * sin φ ^ 2 :=
          mul_lt_mul_of_pos_left (by nlinarith) hα2_pos
        have hφ_lt1 : α2 * sin φ ^ 2 < 1 := hpt.2.2.2
        linarith [hmul_lt, hφ_lt1]
      have hrpow_eq : (1 - k ^ 2 * sin θ ^ 2) ^ (-1 / 2 : ℝ) = (√(1 - k ^ 2 * sin θ ^ 2))⁻¹ := by
        rw [sqrt_eq_rpow, ← rpow_neg hdn_pos.le]; congr 1; norm_num
      rw [smul_eq_mul, abs_of_pos (hf'_pos θ hθ), hsqrt_eq, hf_eq, hrpow_eq]
      dsimp only [f']
      have hsd_ne : √(1 - k ^ 2 * sin θ ^ 2) ≠ 0 := (sqrt_pos.mpr hdn_pos).ne'
      have hx21_ne : x₂ - x₁ ≠ 0 := (sub_pos.mpr h12).ne'
      field_simp [hx1_neg.ne, h1α2_pos.ne', hx21_ne, hsin.ne', hcos.ne', hrt_pos.ne', hsd_ne]
    rw [hL, hcov, hcongr, MeasureTheory.integral_const_mul, hR]
    ring

/-- Remark 4.18 (`cfc250204.tex`, lines 1220–1231): for `μ < 0` and `HasThreeRealCubicRoots lam μ`,
the canonical radial profile `ψ = spacelikeSolitonPsi lam μ` solves the second-order radial soliton
ODE with `ψ(0) = -x₁ / √(-μ)` and `ψ'(0) = 0`, satisfies the global implicit identity
`ψ(s) sin (∫₀ˢ (ψ t)⁻¹ dt + π / 2) = -k_g(s) / √(-μ)`, and on `[0, s₁)` before the first positive
zero `s₁ = spacelikeFirstZero lam μ` of `k_g`, satisfies all three explicit `cosh`
representations (the arc-length integral, the cubic `x`-integral, and the incomplete elliptic
integral of the third kind `legendrePi` evaluated at `jacobiAm k (α s)`). -/
theorem spacelikeSoliton_remark413 {lam μ : ℝ} (hμ : μ < 0)
    (hroots : HasThreeRealCubicRoots lam μ) :
    let x₁ := cubicRoot1 lam μ
    let x₂ := cubicRoot2 lam μ
    let x₃ := cubicRoot3 lam μ
    let k := √((x₂ - x₁) / (x₃ - x₁))
    let α := √(x₃ - x₁) / 2
    let α2 := (x₂ - x₁) / (-x₁)
    let s₁ := spacelikeFirstZero lam μ
    let kg := jacobiSolitonCurvature x₁ x₂ x₃
    let ψ := spacelikeSolitonPsi lam μ
    0 < s₁ ∧ s₁ < solitonPeriod x₁ x₂ x₃ / 2 ∧
      SatisfiesSolitonPsiODE kg ψ ∧
      ψ 0 = -x₁ / √(-μ) ∧ deriv ψ 0 = 0 ∧
      (∀ s : ℝ, ψ s * sin ((∫ t in (0 : ℝ)..s, (ψ t)⁻¹) + π / 2) = -kg s / √(-μ)) ∧
      (∀ s ∈ Ico 0 s₁,
        ψ s = cosh (∫ t in (0 : ℝ)..s, √(-μ) / kg t) * (-kg s / √(-μ)) ∧
        ψ s = cosh (√(-μ) * ∫ x in x₁..kg s, (x * √(x ^ 3 - lam * x - μ))⁻¹) *
          (-kg s / √(-μ)) ∧
        ψ s = -(1 / √(-μ)) *
          cosh (2 * √(-μ) / (x₁ * √(x₃ - x₁)) * legendrePi (jacobiAm k (α * s)) k α2) *
          kg s) := by
  intro x₁ x₂ x₃ k α α2 s₁ kg ψ
  have hprops := spacelike_first_zero_props hμ hroots
  refine ⟨hprops.2.2.2.1, hprops.2.2.2.2.1,
    satisfiesSolitonPsiODE_spacelikeSolitonPsi hμ hroots,
    spacelikeSolitonPsi_zero hμ hroots, deriv_spacelikeSolitonPsi_zero hμ hroots,
    fun s ↦ ?_, fun s hs ↦ ?_⟩
  · have h := spacelikeSolitonPsi_mul_sin_theta hμ hroots s
    change spacelikeSolitonPsi lam μ s *
        sin ((∫ t in (0 : ℝ)..s, (spacelikeSolitonPsi lam μ t)⁻¹) + π / 2) =
      -jacobiSolitonCurvature x₁ x₂ x₃ s / √(-μ)
    rw [spacelikeSolitonTheta_apply, add_comm] at h
    exact h
  · have h1 := spacelikeSoliton_cosh_eq hμ hroots hs
    have h2 := spacelikeSoliton_integral_eq_legendrePi hμ hroots hs
    have h3 := spacelikeSoliton_xint_eq_legendrePi hμ hroots hs
    refine ⟨h1, ?_, ?_⟩
    · change spacelikeSolitonPsi lam μ s =
        cosh (√(-μ) * ∫ x in x₁..kg s, (x * √(x ^ 3 - lam * x - μ))⁻¹) * (-kg s / √(-μ))
      rw [h1, h2, h3]
    · change spacelikeSolitonPsi lam μ s =
        -(1 / √(-μ)) *
          cosh (2 * √(-μ) / (x₁ * √(x₃ - x₁)) * legendrePi (jacobiAm k (α * s)) k α2) * kg s
      rw [h1, h2]; ring

/-! ### 2. Hyperbolic boost iteration and general unboundedness / infimum-zero mechanism -/

/-- Iterated hyperbolic boost periodicity over `n` cycles: if
`r(s + T) = spacelikeRotMatrix w *ᵥ r s` for all `s`, then
`r(s + n * T) = spacelikeRotMatrix (n * w) *ᵥ r s` for all `n : ℕ` and `s : ℝ`. -/
theorem spacelike_rot_iterate {r : ℝ → Fin 3 → ℝ} {T w : ℝ}
    (hrot : ∀ s, r (s + T) = (spacelikeRotMatrix w).mulVec (r s)) (n : ℕ) (s : ℝ) :
    r (s + (n : ℝ) * T) = (spacelikeRotMatrix ((n : ℝ) * w)).mulVec (r s) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, spacelikeRotMatrix_zero, Matrix.one_mulVec]
  | succ k ih =>
    rw [show s + ((k + 1 : ℕ) : ℝ) * T = (s + (k : ℝ) * T) + T by push_cast; ring,
      hrot, ih, spacelikeRotMatrix_mulVec_mulVec]
    congr 2; push_cast; ring

/-- Polar-coordinate transformation after `n` cycles of a `z`-axis hyperbolic boost:
`ψ(s + nT) = (cosh(nw) + sinh(nw) cos θ(s)) ψ(s)`,
`ψ(s + nT) cos θ(s + nT) = (sinh(nw) + cosh(nw) cos θ(s)) ψ(s)`, and
`ψ(s + nT) sin θ(s + nT) = sin θ(s) ψ(s)`. -/
theorem spacelike_soliton_iterate_polar {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ} {T w : ℝ}
    (hLift : HasPolarLift r ψ θ)
    (hrot : ∀ s, r (s + T) = (spacelikeRotMatrix w).mulVec (r s)) (n : ℕ) (s : ℝ) :
    ψ (s + (n : ℝ) * T) = (cosh ((n : ℝ) * w) + sinh ((n : ℝ) * w) * cos (θ s)) * ψ s ∧
      ψ (s + (n : ℝ) * T) * cos (θ (s + (n : ℝ) * T)) =
        (sinh ((n : ℝ) * w) + cosh ((n : ℝ) * w) * cos (θ s)) * ψ s ∧
      ψ (s + (n : ℝ) * T) * sin (θ (s + (n : ℝ) * T)) = sin (θ s) * ψ s := by
  have hit := spacelike_rot_iterate hrot n s
  have h0 := congrFun hit 0
  have h1 := congrFun hit 1
  have h2 := congrFun hit 2
  rw [hLift.eq_polar, hLift.eq_polar, spacelikeRotMatrix_mulVec] at h0 h1 h2
  simp only [lightConePolar_zero, lightConePolar_one, lightConePolar_two,
    vec3_zero, vec3_one, vec3_two] at h0 h1 h2
  refine ⟨by linarith, by linarith, by linarith⟩

/-- General Proposition 4.19 mechanism: if `r` has polar lift `(ψ, θ)`, satisfies hyperbolic boost
periodicity `r(s + T) = spacelikeRotMatrix w *ᵥ r s` with `w ≠ 0`, and attains both `cos θ = -1`
and `cos θ = 1`, then `ψ` is unbounded above and its infimum is `0`. -/
theorem spacelike_soliton_unbounded_and_inf_zero_of_rot {r : ℝ → Fin 3 → ℝ} {ψ θ : ℝ → ℝ}
    {T w : ℝ} (hLift : HasPolarLift r ψ θ) (hw : w ≠ 0)
    (hrot : ∀ s, r (s + T) = (spacelikeRotMatrix w).mulVec (r s))
    (hneg : ∃ s₁, cos (θ s₁) = -1) (hpos : ∃ s₂, cos (θ s₂) = 1) :
    ¬ BddAbove (Set.range ψ) ∧ IsGLB (Set.range ψ) 0 ∧ sInf (Set.range ψ) = 0 := by
  obtain ⟨s₁, hs₁⟩ := hneg
  obtain ⟨s₂, hs₂⟩ := hpos
  have hψ_exp_neg : ∀ n : ℕ, ψ (s₁ + (n : ℝ) * T) = exp (-((n : ℝ) * w)) * ψ s₁ := fun n ↦ by
    have h := (spacelike_soliton_iterate_polar hLift hrot n s₁).1
    rw [hs₁] at h; rw [h, cosh_eq, sinh_eq]; ring
  have hψ_exp_pos : ∀ n : ℕ, ψ (s₂ + (n : ℝ) * T) = exp ((n : ℝ) * w) * ψ s₂ := fun n ↦ by
    have h := (spacelike_soliton_iterate_polar hLift hrot n s₂).1
    rw [hs₂] at h; rw [h, cosh_eq, sinh_eq]; ring
  have h_unbdd : ∀ M : ℝ, ∃ s : ℝ, M < ψ s := fun M ↦ by
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · have htend : Tendsto (fun n : ℕ ↦ exp (-((n : ℝ) * w)) * ψ s₁) atTop atTop := by
        have h1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) * w)) atTop atTop := by
          have : (fun n : ℕ ↦ -((n : ℝ) * w)) = fun n : ℕ ↦ (n : ℝ) * (-w) := by ext n; ring
          rw [this]
          exact tendsto_natCast_atTop_atTop.atTop_mul_const (neg_pos.mpr hw_neg)
        exact (tendsto_exp_atTop.comp h1).atTop_mul_const (hLift.ψ_pos s₁)
      obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (M + 1)).exists
      exact ⟨s₁ + (n : ℝ) * T, by rw [hψ_exp_neg n]; linarith⟩
    · have htend : Tendsto (fun n : ℕ ↦ exp ((n : ℝ) * w) * ψ s₂) atTop atTop := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * w) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hw_pos
        exact (tendsto_exp_atTop.comp h1).atTop_mul_const (hLift.ψ_pos s₂)
      obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (M + 1)).exists
      exact ⟨s₂ + (n : ℝ) * T, by rw [hψ_exp_pos n]; linarith⟩
  have h_small : ∀ ε > 0, ∃ s : ℝ, ψ s < ε := fun ε hε ↦ by
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · have htend : Tendsto (fun n : ℕ ↦ exp ((n : ℝ) * w) * ψ s₂) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * w) atTop atBot :=
          tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hw_neg
        simpa using (tendsto_exp_atBot.comp h1).mul_const (ψ s₂)
      obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 ε hε).exists
      exact ⟨s₂ + (n : ℝ) * T, by rw [hψ_exp_pos n]; exact hn⟩
    · have htend : Tendsto (fun n : ℕ ↦ exp (-((n : ℝ) * w)) * ψ s₁) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ -((n : ℝ) * w)) atTop atBot := by
          have : (fun n : ℕ ↦ -((n : ℝ) * w)) = fun n : ℕ ↦ (n : ℝ) * (-w) := by ext n; ring
          rw [this]
          exact tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (neg_lt_zero.mpr hw_pos)
        simpa using (tendsto_exp_atBot.comp h1).mul_const (ψ s₁)
      obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).2 ε hε).exists
      exact ⟨s₁ + (n : ℝ) * T, by rw [hψ_exp_neg n]; exact hn⟩
  have hnotbdd : ¬ BddAbove (Set.range ψ) := by
    rintro ⟨M, hM⟩
    obtain ⟨s, hs⟩ := h_unbdd M
    exact not_lt_of_ge (hM ⟨s, rfl⟩) hs
  have hglb : IsGLB (Set.range ψ) 0 := by
    refine ⟨fun _ hx ↦ by rcases hx with ⟨s, rfl⟩; exact (hLift.ψ_pos s).le, fun b hb ↦ ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨s, hs⟩ := h_small b hnot
    exact not_lt_of_ge (hb ⟨s, rfl⟩) hs
  exact ⟨hnotbdd, hglb, hglb.csInf_eq (Set.range_nonempty ψ)⟩

end Papers.arxiv_2502_06035
