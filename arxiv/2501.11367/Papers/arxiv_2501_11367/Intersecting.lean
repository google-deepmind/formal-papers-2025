module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Sha Wu,
   "Spectrality of a measure consisting of two line segments", arXiv:2501.11367,
   https://arxiv.org/abs/2501.11367, DOI: https://doi.org/10.1007/s00041-025-10212-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11367.ZeroSet

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Non-Spectrality for Intersecting Two-Segment Measures (`-1 / 2 < t < 0`)

Formalization of Section 3 and Theorem 1.1
of M. N. Kolountzakis and S. Wu, *Spectrality of a measure consisting of two line segments*
(`arXiv:2501.11367`), proving that for every `t ∈ (-1 / 2, 0)` (when the horizontal and vertical
unit segments `[t, t + 1] × {0}` and `{0} × [t, t + 1]` intersect off their midpoints), the
two-segment probability measure `twoSegmentMeasure t` is not spectral.

## Main declarations

* `antiDiagPeriodVec`, `antiDiagPeriodVec_def`, `antiDiagPeriodVec_apply_zero`,
  `antiDiagPeriodVec_apply_one`, `inner_antiDiagPeriodVec_right`, `inner_antiDiagPeriodVec_left`,
  `vertEmbed_add_antiDiagPeriodVec`: the anti-diagonal period vector `T = (2t + 1, -(2t + 1))`
  mapping `(0, 2t + 1)` to `(2t + 1, 0)`.
* `expChar_add_antiDiagPeriodVec_eq`: invariance of `expChar l` under translation by
  `antiDiagPeriodVec t` whenever `l 1 - l 0 ∈ (2t + 1)⁻¹ ℤ`.
* `summable_div_one_add_sq_fst_of_isSpectralPair`: absolute summability of `l ↦ C / (1 + (l 0)^2)`
  over any spectrum `Λ` of `twoSegmentMeasure t`, deduced from multiplicity `1` and the uniform
  unit-interval density bound (`ncard_fst_inter_Icc_le_four`).
* `not_isSpectralPair_twoSegmentMeasure_of_Ioo` and
  `not_isSpectralMeasure_twoSegmentMeasure_of_Ioo` (Theorem 1.1): non-spectrality of
  `twoSegmentMeasure t` for all `t ∈ (-1 / 2, 0)`.

## Source correspondence

* `sticks.tex`:
  * Section 1.2 (`\label{th:intersecting}`, lines 286–288):
    `not_isSpectralPair_twoSegmentMeasure_of_Ioo`, `not_isSpectralMeasure_twoSegmentMeasure_of_Ioo`.
  * Section 3 (`\label{s:intersecting}`, `\eqref{diff}`–`\eqref{expansion}`, lines 377–414):
    `antiDiagPeriodVec`, `expChar_add_antiDiagPeriodVec_eq`,
    `summable_div_one_add_sq_fst_of_isSpectralPair`,
    `not_isSpectralPair_twoSegmentMeasure_of_Ioo`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_11367

/-! ### 1. Periodicity along the anti-diagonal translation `T = (2t + 1, -(2t + 1))` -/

section AntiDiagPeriod

/-- The anti-diagonal translation vector `T = (2 * t + 1, -(2 * t + 1))` in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def antiDiagPeriodVec (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * t + 1, -(2 * t + 1)]

/-- Definitional unfolding of `antiDiagPeriodVec`. -/
theorem antiDiagPeriodVec_def (t : ℝ) :
    antiDiagPeriodVec t = WithLp.toLp 2 ![2 * t + 1, -(2 * t + 1)] := rfl

@[simp, grind =]
theorem antiDiagPeriodVec_apply_zero (t : ℝ) : antiDiagPeriodVec t 0 = 2 * t + 1 := rfl

@[simp, grind =]
theorem antiDiagPeriodVec_apply_one (t : ℝ) : antiDiagPeriodVec t 1 = -(2 * t + 1) := rfl

@[simp, grind =]
theorem inner_antiDiagPeriodVec_right (l : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ⟪l, antiDiagPeriodVec t⟫_ℝ = (l 0 - l 1) * (2 * t + 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

@[simp, grind =]
theorem inner_antiDiagPeriodVec_left (t : ℝ) (l : EuclideanSpace ℝ (Fin 2)) :
    ⟪antiDiagPeriodVec t, l⟫_ℝ = (l 0 - l 1) * (2 * t + 1) := by
  rw [real_inner_comm, inner_antiDiagPeriodVec_right]

/-- Translating `(0, 2 * t + 1)` by `antiDiagPeriodVec t` yields `(2 * t + 1, 0)`. -/
theorem vertEmbed_add_antiDiagPeriodVec (t : ℝ) :
    vertEmbed (2 * t + 1) + antiDiagPeriodVec t = horizEmbed (2 * t + 1) := by
  ext i
  fin_cases i <;> simp

/-- Every exponential character `expChar l` with `l 1 - l 0 = k / (2 * t + 1)` (`k : ℤ`) is
periodic with period `antiDiagPeriodVec t`. -/
theorem expChar_add_antiDiagPeriodVec_eq {t : ℝ} (ht : t ≠ -1 / 2)
    {l : EuclideanSpace ℝ (Fin 2)} {k : ℤ} (hk : l 1 - l 0 = (k : ℝ) / (2 * t + 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    expChar l (x + antiDiagPeriodVec t) = expChar l x := by
  have ht0 : 2 * t + 1 ≠ 0 := by
    intro h
    apply ht
    linarith
  have hmul : (l 1 - l 0) * (2 * t + 1) = (k : ℝ) := (eq_div_iff ht0).mp hk
  have hinner : (l 0 - l 1) * (2 * t + 1) = -(k : ℝ) := by linarith
  rw [expChar_add_right, expChar_def l (antiDiagPeriodVec t),
    inner_antiDiagPeriodVec_right, hinner]
  have harg :
      -(2 * Real.pi * Complex.I) * ((-(k : ℝ) : ℝ) : ℂ) =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
    have h1 : Real.cos (((2 * k : ℤ) : ℝ) * Real.pi) = (-1 : ℝ) ^ (2 * k) :=
      Real.cos_int_mul_pi (2 * k)
    have h2 : (-1 : ℝ) ^ (2 * k) = 1 := (even_two_mul k).neg_one_zpow
    have heq : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [heq, h1, h2]
  have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
    have h1 : Real.sin (((2 * k : ℤ) : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi (2 * k)
    have heq : 2 * Real.pi * (k : ℝ) = ((2 * k : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [heq, h1]
  simp [hcos, hsin]

end AntiDiagPeriod

/-! ### 2. Smooth bump function and `O((1 + ξ^2)⁻¹)` Fourier decay -/

section BumpDecay

private lemma intervalIntegral_exp_mul_ibp {a b ξ : ℝ} (hξ : ξ ≠ 0)
    {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hdg : Continuous (deriv g))
    (hga : g a = 0) (hgb : g b = 0) :
    ∫ s in a..b, (g s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ))) =
      -((-(2 * Real.pi * Complex.I) * (ξ : ℂ))⁻¹) *
        ∫ s in a..b,
          ((deriv g s : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ))) := by
  let c : ℂ := -(2 * Real.pi * Complex.I) * (ξ : ℂ)
  have hc : c ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.mpr ?_) (Complex.ofReal_ne_zero.mpr hξ)
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let u : ℝ → ℂ := fun s ↦ (g s : ℂ)
  let u' : ℝ → ℂ := fun s ↦ ((deriv g s : ℝ) : ℂ)
  let v : ℝ → ℂ := fun s ↦ Complex.exp (c * (s : ℂ)) / c
  let v' : ℝ → ℂ := fun s ↦ Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))
  have hu : ∀ s ∈ Set.uIcc a b, HasDerivAt u (u' s) s := fun s _ ↦ by
    simpa [u, u'] using (hg s).hasDerivAt.ofReal_comp
  have hv : ∀ s ∈ Set.uIcc a b, HasDerivAt v (v' s) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul c
    have hexp : HasDerivAt v (Complex.exp (c * (s : ℂ))) s := by
      simpa [v, mul_div_cancel_right₀ _ hc] using (hlin.cexp).div_const c
    refine hexp.congr_deriv ?_
    dsimp [v', c]
    congr 1
    ring
  have hu'_int : IntervalIntegrable u' volume a b :=
    (Complex.continuous_ofReal.comp hdg).intervalIntegrable a b
  have hv'_int : IntervalIntegrable v' volume a b :=
    (Continuous.intervalIntegrable (by fun_prop) a b)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
  have hub : u b = 0 := by simp [u, hgb]
  have hua : u a = 0 := by simp [u, hga]
  rw [hub, hua] at hibp
  have hint_eq :
      (∫ s in a..b, u' s * v s) =
        c⁻¹ * ∫ s in a..b, ((deriv g s : ℝ) : ℂ) * v' s := by
    have hfun : (fun s ↦ u' s * v s) =
        fun s ↦ c⁻¹ * (((deriv g s : ℝ) : ℂ) * v' s) := by
      ext s
      dsimp [u', v, v', c]
      rw [div_eq_mul_inv]
      have hexp_eq :
          Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (ξ : ℂ) * (s : ℂ)) =
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((ξ : ℂ) * (s : ℂ))) := by
        congr 1
        ring
      rw [hexp_eq]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  change (∫ s in a..b, u s * v' s) = -c⁻¹ * ∫ s in a..b, ((deriv g s : ℝ) : ℂ) * v' s
  rw [hibp, hint_eq]
  ring

private lemma norm_integral_exp_mul_le_of_contDiff_two {t : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφ_t : φ t = 0) (hφ_t1 : φ (t + 1) = 0)
    (hdφ_t : deriv φ t = 0) (hdφ_t1 : deriv φ (t + 1) = 0) :
    ∃ C > 0, ∀ ξ : ℝ,
      ‖∫ s in t..(t + 1),
        (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ ≤
        C / (1 + ξ ^ 2) := by
  have ht_le : t ≤ t + 1 := by linarith
  have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hdφ_diff : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hddφ_cont : Continuous (deriv (deriv φ)) :=
    (hφ.deriv' : ContDiff ℝ 1 (deriv φ)).continuous_deriv_one
  let M₀ : ℝ := ∫ s in t..(t + 1), |φ s|
  let M₂ : ℝ := ∫ s in t..(t + 1), |deriv (deriv φ) s|
  have hM₀_nn : 0 ≤ M₀ :=
    intervalIntegral.integral_nonneg ht_le fun s _ ↦ abs_nonneg _
  have hM₂_nn : 0 ≤ M₂ :=
    intervalIntegral.integral_nonneg ht_le fun s _ ↦ abs_nonneg _
  have hexp_norm : ∀ (ξ s : ℝ),
      ‖Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ = 1 := fun ξ s ↦ by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * ((ξ : ℂ) * (s : ℂ)) =
        ((-(2 * Real.pi * (ξ * s)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hbound0 : ∀ ξ : ℝ,
      ‖∫ s in t..(t + 1),
        (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ ≤ M₀ := by
    intro ξ
    calc
      ‖∫ s in t..(t + 1),
          (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖
        ≤ ∫ s in t..(t + 1),
            ‖(φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht_le
      _ = M₀ := by
          dsimp [M₀]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hbound2 : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖∫ s in t..(t + 1),
        (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ ≤
        (M₂ / (2 * Real.pi) ^ 2) / ξ ^ 2 := by
    intro ξ hξ
    let c : ℂ := -(2 * Real.pi * Complex.I) * (ξ : ℂ)
    have hstep1 := intervalIntegral_exp_mul_ibp hξ (hφ.differentiable (by norm_num))
      hdφ_cont hφ_t hφ_t1
    have hstep2 := intervalIntegral_exp_mul_ibp hξ hdφ_diff hddφ_cont hdφ_t hdφ_t1
    have hcomb :
        (∫ s in t..(t + 1),
          (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))) =
          (c⁻¹ * c⁻¹) *
            ∫ s in t..(t + 1),
              ((deriv (deriv φ) s : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ))) := by
      dsimp [c]
      rw [hstep1, hstep2]
      ring
    have hc_norm : ‖c‖ = 2 * Real.pi * |ξ| := by
      dsimp [c]
      rw [norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    have hc_sq : ‖c⁻¹ * c⁻¹‖ = ((2 * Real.pi) ^ 2 * ξ ^ 2)⁻¹ := by
      rw [norm_mul, norm_inv, hc_norm, ← sq, inv_pow, mul_pow, sq_abs]
    have htail :
        ‖∫ s in t..(t + 1),
          ((deriv (deriv φ) s : ℝ) : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ ≤ M₂ := by
      calc
        ‖∫ s in t..(t + 1),
            ((deriv (deriv φ) s : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖
          ≤ ∫ s in t..(t + 1),
              ‖((deriv (deriv φ) s : ℝ) : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht_le
        _ = M₂ := by
            dsimp [M₂]
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            rw [norm_mul, hexp_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hcomb, norm_mul, hc_sq]
    calc
      ((2 * Real.pi) ^ 2 * ξ ^ 2)⁻¹ *
          ‖∫ s in t..(t + 1),
            ((deriv (deriv φ) s : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖
        ≤ ((2 * Real.pi) ^ 2 * ξ ^ 2)⁻¹ * M₂ :=
          mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr (by positivity))
      _ = (M₂ / (2 * Real.pi) ^ 2) / ξ ^ 2 := by ring
  let C : ℝ := max 1 (2 * M₀ + 2 * (M₂ / (2 * Real.pi) ^ 2))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_ge : 2 * M₀ + 2 * (M₂ / (2 * Real.pi) ^ 2) ≤ C := le_max_right _ _
  have hM₂_div_nn : 0 ≤ M₂ / (2 * Real.pi) ^ 2 := div_nonneg hM₂_nn (by positivity)
  refine ⟨C, hC_pos, fun ξ ↦ ?_⟩
  have hden_pos : 0 < 1 + ξ ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  by_cases hξ1 : |ξ| ≤ 1
  · have hsq1 : ξ ^ 2 ≤ 1 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
    have h1 : 1 + ξ ^ 2 ≤ 2 := by linarith
    calc
      ‖∫ s in t..(t + 1),
          (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ *
          (1 + ξ ^ 2)
        ≤ M₀ * 2 :=
          mul_le_mul (hbound0 ξ) h1 hden_pos.le hM₀_nn
      _ ≤ C := by linarith
  · push Not at hξ1
    have hξ0 : ξ ≠ 0 := abs_pos.mp (lt_trans zero_lt_one hξ1)
    have hsq1 : 1 ≤ ξ ^ 2 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
    have h1 : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2 := by linarith
    calc
      ‖∫ s in t..(t + 1),
          (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ *
          (1 + ξ ^ 2)
        ≤ ((M₂ / (2 * Real.pi) ^ 2) / ξ ^ 2) * (2 * ξ ^ 2) :=
          mul_le_mul (hbound2 ξ hξ0) h1 hden_pos.le (div_nonneg hM₂_div_nn (sq_nonneg ξ))
      _ = 2 * (M₂ / (2 * Real.pi) ^ 2) := by
          field_simp [hξ0]
      _ ≤ C := by linarith

private lemma exists_bump_Ioo_decay {t : ℝ} (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) 0) :
    ∃ (φ : ℝ → ℝ) (C : ℝ),
      Continuous φ ∧
      (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) ∧
      φ (2 * t + 1) = 1 ∧
      (∀ s ∉ Set.Ioo 0 (t + 1), φ s = 0) ∧
      0 < C ∧
      ∀ ξ : ℝ,
        ‖∫ s in t..(t + 1),
          (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (s : ℂ)))‖ ≤
          C / (1 + ξ ^ 2) := by
  have hc_pos : 0 < 2 * t + 1 := by linarith [ht.1]
  have hnt_pos : 0 < -t := by linarith [ht.2]
  let rOut : ℝ := (1 / 2 : ℝ) * min (2 * t + 1) (-t)
  have hrOut_pos : 0 < rOut := mul_pos (by norm_num) (lt_min hc_pos hnt_pos)
  let b : ContDiffBump (2 * t + 1) :=
    { rIn := rOut / 2
      rOut := rOut
      rIn_pos := half_pos hrOut_pos
      rIn_lt_rOut := half_lt_self hrOut_pos }
  let φ : ℝ → ℝ := b
  have hφ_supp : ∀ s ∉ Set.Ioo 0 (t + 1), φ s = 0 := by
    intro s hs
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq]
    rcases le_or_gt s 0 with hs0 | hs0
    · have hr1 : rOut ≤ (1 / 2 : ℝ) * (2 * t + 1) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      have habs : |s - (2 * t + 1)| = (2 * t + 1) - s :=
        abs_of_nonpos (by linarith) |>.trans (by ring)
      rw [habs]
      linarith
    · have hs1 : t + 1 ≤ s := by
        by_contra hlt
        exact hs ⟨hs0, lt_of_not_ge hlt⟩
      have hr2 : rOut ≤ (1 / 2 : ℝ) * (-t) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      have habs : |s - (2 * t + 1)| = s - (2 * t + 1) :=
        abs_of_nonneg (by linarith [ht.2])
      rw [habs]
      linarith [ht.2]
  have hderiv_zero_of_dist : ∀ x : ℝ, rOut < dist x (2 * t + 1) → deriv φ x = 0 := by
    intro x hx
    have hopen : IsOpen {s : ℝ | rOut < dist s (2 * t + 1)} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hev : φ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hx] with s hs
      exact b.zero_of_le_dist (le_of_lt hs)
    rw [hev.deriv_eq, deriv_const]
  have hφ_t : φ t = 0 := hφ_supp t fun h ↦ by linarith [h.1, ht.2]
  have hφ_t1 : φ (t + 1) = 0 := hφ_supp (t + 1) fun h ↦ lt_irrefl _ h.2
  have hdφ_t : deriv φ t = 0 := by
    refine hderiv_zero_of_dist t ?_
    rw [Real.dist_eq]
    have hr1 : rOut ≤ (1 / 2 : ℝ) * (2 * t + 1) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    have habs : |t - (2 * t + 1)| = t + 1 :=
      abs_of_nonpos (by linarith) |>.trans (by ring)
    rw [habs]
    linarith [ht.1]
  have hdφ_t1 : deriv φ (t + 1) = 0 := by
    refine hderiv_zero_of_dist (t + 1) ?_
    rw [Real.dist_eq]
    have hr2 : rOut ≤ (1 / 2 : ℝ) * (-t) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    have habs : |(t + 1) - (2 * t + 1)| = -t :=
      abs_of_nonneg (by linarith [ht.2]) |>.trans (by ring)
    rw [habs]
    linarith [ht.2]
  obtain ⟨C, hC_pos, hC⟩ :=
    norm_integral_exp_mul_le_of_contDiff_two b.contDiff hφ_t hφ_t1 hdφ_t hdφ_t1
  refine ⟨φ, C, b.continuous, fun x ↦ ⟨b.nonneg, b.le_one⟩, ?_, hφ_supp, hC_pos, hC⟩
  exact b.one_of_mem_closedBall (by simp [b, (half_pos hrOut_pos).le])

end BumpDecay

/-! ### 3. Summability of `O((1 + λ₁^2)⁻¹)` over any spectrum of `twoSegmentMeasure t` -/

section SpectralDecaySummability

/-- For any spectrum `Λ` of `twoSegmentMeasure t` and `C ≥ 0`, the series
`∑' l : Λ, C / (1 + (l.1 0) ^ 2)` converges. -/
theorem summable_div_one_add_sq_fst_of_isSpectralPair {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    {C : ℝ} (hC : 0 ≤ C) :
    Summable (fun l : Λ ↦ C / (1 + (l.1 0) ^ 2)) := by
  let Λ₁ : Set ℝ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  let e : Λ ≃ Λ₁ :=
    Equiv.Set.imageOfInjOn (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) Λ
      (injOn_fst_of_isSpectralPair_twoSegmentMeasure hΛ)
  refine (e.summable_iff (f := fun x : Λ₁ ↦ C / (1 + x.1 ^ 2))).mpr ?_
  have hsum_Z : Summable (fun n : ℤ ↦ (12 * C) / (1 + (n : ℝ) ^ 2)) := by
    have hzero_summ : Summable (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦
        ite_eq_right_iff.mpr fun hn0 ↦ absurd hn0 (by simpa using hn)
    have hpow : Summable (fun n : ℤ ↦ (1 / (n : ℝ) ^ 2) + if n = 0 then (1 : ℝ) else 0) :=
      (Real.summable_one_div_int_pow.mpr one_lt_two).add hzero_summ
    have h1 : Summable (fun n : ℤ ↦ 1 / (1 + (n : ℝ) ^ 2)) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hpow
      by_cases hn : n = 0
      · subst hn
        simp
      · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn)
        have hle1 : 1 / (1 + (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one hpos (by linarith)
        simpa [hn] using hle1
    simpa [div_eq_mul_inv] using h1.mul_left (12 * C)
  refine summable_of_sum_le (c := ∑' n : ℤ, (12 * C) / (1 + (n : ℝ) ^ 2))
    (fun _ ↦ by positivity) fun F ↦ ?_
  let S : Finset ℤ := F.image (fun x : Λ₁ ↦ ⌊x.1⌋)
  have hpart :
      ∑ x ∈ F, C / (1 + x.1 ^ 2) =
        ∑ n ∈ S, ∑ x ∈ F with ⌊x.1⌋ = n, C / (1 + x.1 ^ 2) :=
    (Finset.sum_fiberwise_of_maps_to
      (fun x hx ↦ Finset.mem_image_of_mem _ hx) _).symm
  rw [hpart]
  have hfiber : ∀ n ∈ S,
      (∑ x ∈ F with ⌊x.1⌋ = n, C / (1 + x.1 ^ 2)) ≤ (12 * C) / (1 + (n : ℝ) ^ 2) := by
    intro n _
    let Fn : Finset Λ₁ := {x ∈ F | ⌊x.1⌋ = n}
    have hFn_mem : ∀ x ∈ Fn, x.1 ∈ Λ₁ ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
      intro x hx
      have hfl : ⌊x.1⌋ = n := (Finset.mem_filter.mp hx).2
      refine ⟨x.2, ?_, ?_⟩
      · rw [← hfl]
        exact Int.floor_le x.1
      · rw [← hfl]
        exact (Int.lt_floor_add_one x.1).le
    have hFn_card : Fn.card ≤ 4 := by
      have hsub : Subtype.val '' (Fn : Set Λ₁) ⊆ Λ₁ ∩ Set.Icc (n : ℝ) ((n : ℝ) + 1) := by
        rintro _ ⟨x, hx, rfl⟩
        exact hFn_mem x (Finset.mem_coe.mp hx)
      have hfin := finite_inter_Icc_fst_of_isSpectralPair hΛ (n : ℝ)
      have hnc : (Subtype.val '' (Fn : Set Λ₁)).ncard ≤ 4 :=
        (Set.ncard_le_ncard hsub hfin).trans (ncard_fst_inter_Icc_le_four hΛ (n : ℝ))
      rwa [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset] at hnc
    have hterm_le : ∀ x ∈ Fn, C / (1 + x.1 ^ 2) ≤ (3 * C) / (1 + (n : ℝ) ^ 2) := by
      intro x hx
      have hxI := (hFn_mem x hx).2
      have hdiff_sq : (x.1 - (n : ℝ)) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ x.1 - (n : ℝ) := sub_nonneg.mpr hxI.1
        have h1 : x.1 - (n : ℝ) ≤ 1 := by linarith [hxI.2]
        nlinarith
      have hnsq : (n : ℝ) ^ 2 ≤ 2 * x.1 ^ 2 + 2 := by
        nlinarith [sq_nonneg (2 * x.1 - (n : ℝ))]
      have hden : 1 + (n : ℝ) ^ 2 ≤ 3 * (1 + x.1 ^ 2) := by nlinarith [sq_nonneg x.1]
      calc
        C / (1 + x.1 ^ 2) = (3 * C) / (3 * (1 + x.1 ^ 2)) := by field_simp
        _ ≤ (3 * C) / (1 + (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    calc
      (∑ x ∈ Fn, C / (1 + x.1 ^ 2))
        ≤ ∑ _x ∈ Fn, (3 * C) / (1 + (n : ℝ) ^ 2) := Finset.sum_le_sum hterm_le
      _ = (Fn.card : ℝ) * ((3 * C) / (1 + (n : ℝ) ^ 2)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ((3 * C) / (1 + (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hFn_card) (by positivity)
      _ = (12 * C) / (1 + (n : ℝ) ^ 2) := by ring
  exact (Finset.sum_le_sum hfiber).trans (hsum_Z.sum_le_tsum S fun _ _ ↦ by positivity)

end SpectralDecaySummability

/-! ### 4. Non-spectrality of `twoSegmentMeasure t` for `t ∈ (-1 / 2, 0)` (Theorem 1.1) -/

section MainTheorem

/-- **Theorem 1.1** (`\label{th:intersecting}`, spectrum form): for `t ∈ (-1 / 2, 0)`,
`twoSegmentMeasure t` admits no spectrum `Λ`. -/
theorem not_isSpectralPair_twoSegmentMeasure_of_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) 0) (Λ : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ IsSpectralPair (twoSegmentMeasure t) Λ := by
  intro hΛ
  have ht_ne : t ≠ -1 / 2 := by linarith [ht.1]
  obtain ⟨l₀, _, hΛ₀, h0⟩ := exists_isSpectralPair_zero_mem hΛ
  let Λ₀ := (· + (-l₀)) '' Λ
  let ρ := twoSegmentMeasure t
  obtain ⟨φ, C, hφ_cont, hφ_bounds, hφ_one, hφ_supp, hC_pos, hC_decay⟩ :=
    exists_bump_Ioo_decay ht
  have hφ_zero : φ 0 = 0 := hφ_supp 0 fun h ↦ lt_irrefl _ h.1
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ (φ (p 0) : ℂ)
  have hf_cont : Continuous f :=
    Complex.continuous_ofReal.comp
      (hφ_cont.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0))
  have hf_mem : MemLp f 2 ρ :=
    MemLp.of_bound hf_cont.aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      dsimp only [f]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hφ_bounds (p 0)).1]
      exact (hφ_bounds (p 0)).2)
  let fLp : Lp ℂ 2 ρ := hf_mem.toLp f
  let c : Λ₀ → ℂ := fun l ↦ ⟪expCharLp ρ l.1, fLp⟫_ℂ
  let u : Λ₀ → ℝ := fun l ↦ (C / 2) / (1 + (l.1 0) ^ 2)
  have hu_nn : ∀ l : Λ₀, 0 ≤ u l := fun _ ↦ by positivity
  have hc_bound : ∀ l : Λ₀, ‖c l‖ ≤ u l := fun l ↦ by
    have hinner :
        c l =
          (1 / 2 : ℂ) *
            ∫ s in t..(t + 1),
              (φ s : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I) * ((-(l.1 0) : ℝ) * (s : ℂ))) := by
      dsimp only [c]
      rw [L2.inner_def]
      have hae :
          (fun p ↦ ⟪(expCharLp ρ l.1 : EuclideanSpace ℝ (Fin 2) → ℂ) p,
            (fLp : EuclideanSpace ℝ (Fin 2) → ℂ) p⟫_ℂ) =ᵐ[ρ]
            fun p ↦ expChar (-l.1) p * f p := by
        filter_upwards [expCharLp_ae_eq ρ l.1, hf_mem.coeFn_toLp] with p hp1 hp2
        rw [hp1, hp2, RCLike.inner_apply, mul_comm, ← Complex.star_def, star_expChar]
      rw [integral_congr_ae hae]
      have hhoriz :
          (fun s ↦ expChar (-l.1) (horizEmbed s) * f (horizEmbed s)) =
            fun s : ℝ ↦
              (φ s : ℂ) *
                Complex.exp (-(2 * Real.pi * Complex.I) * ((-(l.1 0) : ℝ) * (s : ℂ))) := by
        ext s
        simp only [f, horizEmbed_apply_zero, expChar_horizEmbed, PiLp.neg_apply, mul_comm]
      have hint :
          IntervalIntegrable
            (fun s ↦ expChar (-l.1) (horizEmbed s) * f (horizEmbed s)) volume t (t + 1) := by
        rw [hhoriz]
        exact (Continuous.intervalIntegrable (by fun_prop) t (t + 1))
      rw [integral_horiz_twoSegmentMeasure t hint (fun y _ _ ↦ by simp [f, hφ_zero]), hhoriz,
        Complex.real_smul]
      norm_num
    rw [hinner, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    have hdec := hC_decay (-(l.1 0))
    rw [neg_sq] at hdec
    calc
      (1 / 2 : ℝ) *
          ‖∫ s in t..(t + 1),
            (φ s : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I) * ((-(l.1 0) : ℝ) * (s : ℂ)))‖
        ≤ (1 / 2 : ℝ) * (C / (1 + (l.1 0) ^ 2)) :=
          mul_le_mul_of_nonneg_left hdec (by norm_num)
      _ = u l := by dsimp [u]; ring
  have hu_summ : Summable u :=
    summable_div_one_add_sq_fst_of_isSpectralPair hΛ₀ (by positivity)
  have hg_summ : ∀ p : EuclideanSpace ℝ (Fin 2),
      Summable (fun l : Λ₀ ↦ c l * expChar l.1 p) := fun p ↦
    Summable.of_norm_bounded hu_summ fun l ↦ by
      rw [norm_mul, norm_expChar, mul_one]
      exact hc_bound l
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ ∑' l : Λ₀, c l * expChar l.1 p
  have hg_cont : Continuous g :=
    continuous_tsum (fun l ↦ continuous_const.mul (continuous_expChar l.1)) hu_summ fun l p ↦ by
      rw [norm_mul, norm_expChar, mul_one]
      exact hc_bound l
  have hg_period : ∀ p : EuclideanSpace ℝ (Fin 2), g (p + antiDiagPeriodVec t) = g p := by
    intro p
    dsimp only [g]
    refine tsum_congr fun l ↦ ?_
    obtain ⟨k, hk⟩ := sub_eq_div_of_isSpectralPair_twoSegmentMeasure ht_ne hΛ₀ h0 l.1 l.2
    rw [expChar_add_antiDiagPeriodVec_eq ht_ne hk]
  have hg_mem : MemLp g 2 ρ :=
    MemLp.of_bound hg_cont.aestronglyMeasurable (∑' l : Λ₀, u l) (ae_of_all _ fun p ↦ by
      calc
        ‖g p‖ ≤ ∑' l : Λ₀, ‖c l * expChar l.1 p‖ :=
          norm_tsum_le_tsum_norm (hg_summ p).norm
        _ ≤ ∑' l : Λ₀, u l :=
          Summable.tsum_le_tsum (fun l ↦ by rw [norm_mul, norm_expChar, mul_one]; exact hc_bound l)
            (hg_summ p).norm hu_summ)
  let gLp : Lp ℂ 2 ρ := hg_mem.toLp g
  have hcoe_sum : ∀ s : Finset Λ₀,
      ((∑ l ∈ s, c l • expCharLp ρ l.1 : Lp ℂ 2 ρ) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[ρ]
        fun p ↦ ∑ l ∈ s, c l * expChar l.1 p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact Lp.coeFn_zero ℂ 2 ρ
    | @insert a s' ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f := c a • expCharLp ρ a.1)
          (g := ∑ l ∈ s', c l • expCharLp ρ l.1),
        Lp.coeFn_smul (c := c a) (f := expCharLp ρ a.1),
        expCharLp_ae_eq ρ a.1, ih] with p hadd hsmul hexp hs'
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hexp, smul_eq_mul, hs']
  have hsum_gLp : HasSum (fun l : Λ₀ ↦ c l • expCharLp ρ l.1) gLp := by
    rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
    let R : Finset Λ₀ → ℝ := fun s ↦ (∑' l : Λ₀, u l) - ∑ l ∈ s, u l
    have hR_tendsto : Tendsto R atTop (𝓝 0) := by
      simpa [R] using (tendsto_const_nhds (x := ∑' l : Λ₀, u l)).sub hu_summ.hasSum
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) hR_tendsto
    have hR_nn : 0 ≤ R s := sub_nonneg.mpr (hu_summ.sum_le_tsum s fun _ _ ↦ hu_nn _)
    have hae_sub :
        ∀ᵐ p ∂ρ, ‖((∑ l ∈ s, c l • expCharLp ρ l.1) - gLp : Lp ℂ 2 ρ) p‖ ≤ R s := by
      filter_upwards [Lp.coeFn_sub (f := ∑ l ∈ s, c l • expCharLp ρ l.1) (g := gLp),
        hcoe_sum s, hg_mem.coeFn_toLp] with p hsub hs_eq hg_eq
      rw [hsub, Pi.sub_apply, hs_eq, hg_eq]
      have hdecomp :
          (∑ l ∈ s, c l * expChar l.1 p) - g p =
            -(∑' l : {l : Λ₀ // l ∉ s}, c l.1 * expChar l.1.1 p) := by
        have h1 :
            (∑ l ∈ s, c l * expChar l.1 p) +
              (∑' l : {l : Λ₀ // l ∉ s}, c l.1 * expChar l.1.1 p) = g p :=
          (hg_summ p).sum_add_tsum_compl (s := s)
        linear_combination h1
      rw [hdecomp, norm_neg]
      calc
        ‖∑' l : {l : Λ₀ // l ∉ s}, c l.1 * expChar l.1.1 p‖
          ≤ ∑' l : {l : Λ₀ // l ∉ s}, ‖c l.1 * expChar l.1.1 p‖ :=
            norm_tsum_le_tsum_norm ((hg_summ p).norm.subtype (· ∉ s))
        _ ≤ ∑' l : {l : Λ₀ // l ∉ s}, u l.1 :=
            Summable.tsum_le_tsum
              (fun l ↦ by rw [norm_mul, norm_expChar, mul_one]; exact hc_bound l.1)
              ((hg_summ p).norm.subtype (· ∉ s)) (hu_summ.subtype (· ∉ s))
        _ = R s := by
            dsimp [R]
            exact eq_sub_of_add_eq' (hu_summ.sum_add_tsum_compl (s := s))
    have hle := Lp.norm_le_of_ae_bound hR_nn hae_sub
    have huniv : (measureUnivNNReal ρ : ℝ) = 1 := by simp [ρ, measureUnivNNReal]
    rw [huniv, Real.one_rpow, one_mul] at hle
    exact hle
  obtain ⟨b, hb⟩ := (isSpectralPair_iff_exists_hilbertBasis ρ Λ₀).mp hΛ₀
  have hsum_fLp : HasSum (fun l : Λ₀ ↦ c l • expCharLp ρ l.1) fLp := by
    have hrepr := b.hasSum_repr fLp
    refine hrepr.congr_fun fun l ↦ ?_
    rw [b.repr_apply_apply, hb l]
  have hfLp_eq_gLp : fLp = gLp := hsum_fLp.unique hsum_gLp
  have hae_fg : f =ᵐ[ρ] g := by
    have hcoe_eq :
        (fLp : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[ρ]
          (gLp : EuclideanSpace ℝ (Fin 2) → ℂ) := by
      rw [hfLp_eq_gLp]
    exact (hf_mem.coeFn_toLp.symm.trans hcoe_eq).trans hg_mem.coeFn_toLp
  have hsupp_eq : ρ.support ⊆ {p : EuclideanSpace ℝ (Fin 2) | f p = g p} :=
    Measure.support_subset_of_isClosed (isClosed_eq hf_cont hg_cont) hae_fg
  have hmem_Icc : 2 * t + 1 ∈ Set.Icc t (t + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hhoriz_eq : f (horizEmbed (2 * t + 1)) = g (horizEmbed (2 * t + 1)) :=
    hsupp_eq (horizEmbed_mem_support_twoSegmentMeasure hmem_Icc)
  have hvert_eq : f (vertEmbed (2 * t + 1)) = g (vertEmbed (2 * t + 1)) :=
    hsupp_eq (vertEmbed_mem_support_twoSegmentMeasure hmem_Icc)
  have hf_horiz : f (horizEmbed (2 * t + 1)) = 1 := by
    simp [f, hφ_one]
  have hf_vert : f (vertEmbed (2 * t + 1)) = 0 := by
    simp [f, hφ_zero]
  have hg_vert_horiz : g (vertEmbed (2 * t + 1)) = g (horizEmbed (2 * t + 1)) := by
    rw [← vertEmbed_add_antiDiagPeriodVec t, hg_period]
  have hcontra : (1 : ℂ) = 0 := by
    calc
      (1 : ℂ) = f (horizEmbed (2 * t + 1)) := hf_horiz.symm
      _ = g (horizEmbed (2 * t + 1)) := hhoriz_eq
      _ = g (vertEmbed (2 * t + 1)) := hg_vert_horiz.symm
      _ = f (vertEmbed (2 * t + 1)) := hvert_eq.symm
      _ = 0 := hf_vert
  exact one_ne_zero hcontra

/-- **Theorem 1.1** (`\label{th:intersecting}`, spectral measure form): for `t ∈ (-1 / 2, 0)`,
`twoSegmentMeasure t` is not a spectral measure. -/
theorem not_isSpectralMeasure_twoSegmentMeasure_of_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (-(1 / 2 : ℝ)) 0) :
    ¬ IsSpectralMeasure (twoSegmentMeasure t) := by
  rw [isSpectralMeasure_iff]
  rintro ⟨Λ, hΛ⟩
  exact not_isSpectralPair_twoSegmentMeasure_of_Ioo ht Λ hΛ

end MainTheorem

end Papers.arxiv_2501_11367
