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

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Spectral-Gap Annihilator and Real-Line Analytic Continuation Tools

Analytic tools supporting the periodicity proof for spectra of `twoSegmentMeasure t` from
M. N. Kolountzakis and S. Wu, *Spectrality of a measure consisting of two line segments*
(`arXiv:2501.11367`):

1. **Tent-function Fourier transform**: `fourier_unitSinc_sq_of_mem_Icc` proves that the Fourier
   transform of `v ↦ (unitSinc v) ^ 2` equals `1 - ξ` on `[0, 1]`.
2. **Spectral-gap annihilator**: `tsum_fourier_fst_eq_zero_of_contDiff3` deduces from the
   Level-2 tiling `two_eq_tsum_unitSinc_sq_fst` that every `C^3` function `ψ : ℝ → ℂ` supported in
   `(0, 1)` satisfies `∑' l₁ ∈ Λ₁, ∫ ξ in 0..1, ψ ξ * exp (2πi ξ (w - l₁)) = 0` for all `w : ℝ`.
3. **Du Bois-Reymond lemma and Morera-type gluing across `ℝ`**: `duBoisReymond_Icc` shows a
   continuous function orthogonal to all `ψ''` on `(0, 1)` is affine on `[0, 1]`, and
   `differentiableOn_rect_of_glue_real` glues holomorphic functions across `ℝ` on rectangles.

## Main declarations

* `fourier_unitSinc_sq_of_mem_Icc`
* `tsum_fourier_fst_eq_zero_of_contDiff3`
* `duBoisReymond_Icc`
* `differentiableOn_rect_of_glue_real`

## Source correspondence

* `sticks.tex`:
  * Section 4, Lemma `\label{l:periodic}` (`\eqref{2-tiling}`, lines 631–649): spectral-gap
    annihilator `tsum_fourier_fst_eq_zero_of_contDiff3`, `fourier_unitSinc_sq_of_mem_Icc`,
    `duBoisReymond_Icc`, and `differentiableOn_rect_of_glue_real`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform

namespace Papers.arxiv_2501_11367

/-! ### 1. Tent-function Fourier transform of `unitSinc ^ 2` -/

section TentFourier

private def tentFun (ξ : ℝ) : ℂ :=
  ((max 0 (1 - |ξ|) : ℝ) : ℂ)

private lemma continuous_tentFun : Continuous tentFun := by
  unfold tentFun
  fun_prop

private lemma integrable_tentFun : Integrable tentFun volume := by
  have hcs : HasCompactSupport tentFun := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun ξ hξ ↦ ?_
    rw [Function.mem_support] at hξ
    by_contra hmem
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    have habs : 1 ≤ |ξ| := by
      rcases hmem with hlt | hgt
      · linarith [neg_le_abs ξ]
      · linarith [le_abs_self ξ]
    exact hξ (by simp [tentFun, max_eq_left (by linarith : 1 - |ξ| ≤ 0)])
  exact continuous_tentFun.integrable_of_hasCompactSupport hcs

private lemma fourierInv_tentFun (v : ℝ) :
    𝓕⁻ tentFun v = (unitSinc v ^ 2 : ℂ) := by
  rw [Real.fourierInv_eq']
  have hvanish : ∀ ξ ∉ Set.Ioc (-1 : ℝ) 1,
      Complex.exp ((↑(2 * Real.pi * inner ℝ ξ v) : ℂ) * Complex.I) • tentFun ξ = 0 := by
    intro ξ hξ
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hξ
    have habs : 1 ≤ |ξ| := by
      rcases hξ with hle | hgt
      · exact le_trans (by linarith) (neg_le_abs ξ)
      · exact le_trans (by linarith) (le_abs_self ξ)
    simp [tentFun, max_eq_left (by linarith : 1 - |ξ| ≤ 0)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hcont_integrand : Continuous (fun ξ : ℝ ↦
      Complex.exp ((↑(2 * Real.pi * inner ℝ ξ v) : ℂ) * Complex.I) • tentFun ξ) :=
    (Continuous.cexp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul
      continuous_const)).smul continuous_tentFun
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_integrand.intervalIntegrable (-1) 0)
    (hcont_integrand.intervalIntegrable 0 1)]
  have hleft :
      ∫ ξ in (-1 : ℝ)..0,
        Complex.exp ((↑(2 * Real.pi * inner ℝ ξ v) : ℂ) * Complex.I) • tentFun ξ =
      ∫ ξ in (-1 : ℝ)..0,
        ((1 + ξ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have h1 : (-1 : ℝ) ≤ ξ := hx.1
    have habs : |ξ| = -ξ := abs_of_nonpos hx.2
    have hmax : max (0 : ℝ) (1 - |ξ|) = 1 + ξ := by
      rw [habs, sub_neg_eq_add]
      exact max_eq_right (by linarith)
    simp only [tentFun, hmax, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have hright :
      ∫ ξ in (0 : ℝ)..1,
        Complex.exp ((↑(2 * Real.pi * inner ℝ ξ v) : ℂ) * Complex.I) • tentFun ξ =
      ∫ ξ in (0 : ℝ)..1,
        ((1 - ξ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (ξ : ℂ)) := by
    refine intervalIntegral.integral_congr fun ξ hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have h2 : ξ ≤ 1 := hx.2
    have habs : |ξ| = ξ := abs_of_nonneg hx.1
    have hmax : max (0 : ℝ) (1 - |ξ|) = 1 - ξ := by
      rw [habs]
      exact max_eq_right (by linarith)
    simp only [tentFun, hmax, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  rw [hleft, hright]
  by_cases hv : v = 0
  · subst hv
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    have hL : ∫ ξ in (-1 : ℝ)..0, ((1 + ξ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      have hint_eq : (∫ ξ in (-1 : ℝ)..0, ((1 + ξ : ℝ) : ℂ)) =
          ∫ ξ in (-1 : ℝ)..0, (1 + (ξ : ℂ)) :=
        intervalIntegral.integral_congr fun ξ _ ↦ by push_cast; rfl
      rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ (x : ℂ) + (x : ℂ) ^ 2 / 2)
        (fun ξ _ ↦ by
          have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
          have hx2 := (hx.fun_pow 2).div_const 2
          exact (hx.fun_add hx2).congr_deriv (by norm_num))
        (Continuous.intervalIntegrable (by fun_prop) (-1) 0)]
      norm_num
    have hR : ∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      have hint_eq : (∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ)) =
          ∫ ξ in (0 : ℝ)..1, (1 - (ξ : ℂ)) :=
        intervalIntegral.integral_congr fun ξ _ ↦ by push_cast; rfl
      rw [hint_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ (x : ℂ) - (x : ℂ) ^ 2 / 2)
        (fun ξ _ ↦ by
          have hx : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 ξ := Complex.ofRealCLM.hasDerivAt
          have hx2 := (hx.fun_pow 2).div_const 2
          exact (hx.fun_sub hx2).congr_deriv (by norm_num))
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    rw [hL, hR]
    norm_num
  · let c : ℂ := 2 * Real.pi * Complex.I * (v : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr hv
    have hexp_deriv : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (c * x) / c)
        (Complex.exp (c * ξ)) ξ := fun ξ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (hlin.cexp).div_const c
    have hL : ∫ ξ in (-1 : ℝ)..0, ((1 + ξ : ℝ) : ℂ) * Complex.exp (c * ξ) =
        1 / c - (1 - Complex.exp (-c)) / c ^ 2 := by
      have hu : ∀ ξ ∈ Set.uIcc (-1 : ℝ) 0, HasDerivAt (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ)) 1 ξ := by
        intro ξ _
        have hd : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 ξ := by
          simpa using (hasDerivAt_id ξ).const_add 1
        simpa using hd.ofReal_comp
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun ξ _ ↦ hexp_deriv ξ)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 0)
        (Continuous.intervalIntegrable (by fun_prop) (-1) 0)]
      have hint_exp : ∫ ξ in (-1 : ℝ)..0, (1 : ℂ) * (Complex.exp (c * ξ) / c) =
          (1 - Complex.exp (-c)) / c ^ 2 := by
        simp only [one_mul]
        rw [intervalIntegral.integral_div,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hexp_deriv ξ)
            (Continuous.intervalIntegrable (by fun_prop) (-1) 0)]
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg,
          Complex.ofReal_one, mul_neg, mul_one]
        field_simp [hc]
      rw [hint_exp]
      simp only [Complex.ofReal_zero, add_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero,
        one_mul, Complex.ofReal_neg, add_neg_cancel, zero_mul, sub_zero]
    have hR : ∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) * Complex.exp (c * ξ) =
        -(1 / c) + (Complex.exp c - 1) / c ^ 2 := by
      have hu : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1) ξ := by
        intro ξ _
        have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ξ := by
          simpa using (hasDerivAt_id ξ).const_sub 1
        simpa using hd.ofReal_comp
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun ξ _ ↦ hexp_deriv ξ)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      have hint_exp : ∫ ξ in (0 : ℝ)..1, (-1 : ℂ) * (Complex.exp (c * ξ) / c) =
          -((Complex.exp c - 1) / c ^ 2) := by
        simp only [neg_one_mul]
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_div,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hexp_deriv ξ)
            (Continuous.intervalIntegrable (by fun_prop) 0 1)]
        simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
        field_simp [hc]
      rw [hint_exp]
      simp only [Complex.ofReal_one, sub_self, Complex.ofReal_zero, zero_mul, sub_zero,
        one_mul, mul_zero, Complex.exp_zero]
      ring
    change (∫ ξ in (-1 : ℝ)..0, ((1 + ξ : ℝ) : ℂ) * Complex.exp (c * ξ)) +
        (∫ ξ in (0 : ℝ)..1, ((1 - ξ : ℝ) : ℂ) * Complex.exp (c * ξ)) =
      (unitSinc v ^ 2 : ℂ)
    rw [hL, hR]
    have hnum : (1 / c - (1 - Complex.exp (-c)) / c ^ 2) +
        (-(1 / c) + (Complex.exp c - 1) / c ^ 2) =
        (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by ring
    rw [hnum]
    have hexp_cos : Complex.exp c + Complex.exp (-c) - 2 =
        ((2 * Real.cos (2 * Real.pi * v) - 2 : ℝ) : ℂ) := by
      have hc1 : c = ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      have hc2 : -c = ((-(2 * Real.pi * v) : ℝ) : ℂ) * Complex.I := by
        dsimp [c]; push_cast; ring
      rw [hc2, hc1, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast
      ring
    have hden : c ^ 2 = ((-((2 * Real.pi * v) ^ 2) : ℝ) : ℂ) := by
      dsimp [c]
      calc (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ)) ^ 2
          = (2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
        _ = (2 * (Real.pi : ℂ) * (v : ℂ)) ^ 2 * (-1) := by rw [Complex.I_sq]
        _ = ((-((2 * Real.pi * v) ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hexp_cos, hden, ← Complex.ofReal_div]
    have hcos_sin : 2 * Real.cos (2 * Real.pi * v) - 2 =
        -4 * Real.sin (Real.pi * v) ^ 2 := by
      have h := Real.cos_two_mul' (Real.pi * v)
      rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h
      linarith [Real.sin_sq_add_cos_sq (Real.pi * v)]
    rw [hcos_sin, unitSinc_of_ne_zero hv]
    have hpi_v : Real.pi * v ≠ 0 := mul_ne_zero Real.pi_ne_zero hv
    field_simp [hpi_v]
    push_cast
    ring

/-- The Fourier transform of `v ↦ (unitSinc v) ^ 2` equals `1 - ξ` for `ξ ∈ [0, 1]`. -/
theorem fourier_unitSinc_sq_of_mem_Icc {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    ∫ v : ℝ, (unitSinc v ^ 2 : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (v : ℂ))) =
      ((1 - ξ : ℝ) : ℂ) := by
  have hint_sinc : Integrable (fun v : ℝ ↦ (unitSinc v ^ 2 : ℂ)) volume := by
    have h := Complex.ofRealCLM.integrable_comp integrable_unitSinc_sq
    simpa using h
  have hint_inv : Integrable (𝓕⁻ tentFun) volume := by
    have heq : 𝓕⁻ tentFun = fun v : ℝ ↦ (unitSinc v ^ 2 : ℂ) := funext fourierInv_tentFun
    rwa [heq]
  have hint_f : Integrable (𝓕 tentFun) volume := by
    have hneg := hint_inv.comp_neg
    have heq : (fun v : ℝ ↦ 𝓕⁻ tentFun (-v)) = 𝓕 tentFun := by
      ext v
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rwa [heq] at hneg
  have hinv := continuous_tentFun.fourier_fourierInv_eq integrable_tentFun hint_f
  have heq_f : 𝓕 (fun v : ℝ ↦ (unitSinc v ^ 2 : ℂ)) = tentFun := by
    have heq : (fun v : ℝ ↦ (unitSinc v ^ 2 : ℂ)) = 𝓕⁻ tentFun :=
      (funext fourierInv_tentFun).symm
    rwa [heq]
  have hval := congrFun heq_f ξ
  rw [Real.fourier_real_eq_integral_exp_smul] at hval
  have hcongr : (∫ v : ℝ, Complex.exp ((↑(-2 * Real.pi * v * ξ) : ℂ) * Complex.I) •
      (unitSinc v ^ 2 : ℂ)) =
      ∫ v : ℝ, (unitSinc v ^ 2 : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (v : ℂ))) := by
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  rw [hcongr] at hval
  rw [hval, tentFun, abs_of_nonneg hξ.1, max_eq_right (by linarith [hξ.2])]

end TentFourier

/-! ### 2. Spectral-gap annihilator from Level-2 tiling -/

section SpectralGapAnnihilator

private def gapQuotient (ψ : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  if ξ ∈ Set.Ioo (0 : ℝ) 1 then ψ ξ / ((1 - ξ : ℝ) : ℂ) else 0

private lemma contDiff_iteratedDeriv_three {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) :
    Continuous ψ ∧ Continuous (deriv ψ) ∧ Continuous (deriv (deriv ψ)) ∧
      Continuous (deriv (deriv (deriv ψ))) := by
  have h0 : Continuous ψ := hψ.continuous
  have h1 : ContDiff ℝ 2 (deriv ψ) := by
    simpa using ((contDiff_succ_iff_deriv (n := 2)).mp hψ).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv ψ)) := by
    simpa using ((contDiff_succ_iff_deriv (n := 1)).mp h1).2.2
  have h3 : ContDiff ℝ 0 (deriv (deriv (deriv ψ))) := by
    simpa using ((contDiff_succ_iff_deriv (n := 0)).mp h2).2.2
  exact ⟨h0, h1.continuous, h2.continuous, h3.continuous⟩

private lemma deriv_eq_zero_of_eqOn_Iic {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    {a : ℝ} (hzero : ∀ x ≤ a, f x = 0) : deriv f a = 0 := by
  have h1 : HasDerivWithinAt f (deriv f a) (Set.Iic a) a := (hf a).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Set.Iic a) a :=
    (hasDerivWithinAt_const a (Set.Iic a) (0 : ℂ)).congr (fun x hx ↦ hzero x hx) (hzero a le_rfl)
  exact (uniqueDiffWithinAt_Iic a).eq_deriv (Set.Iic a) h1 h2

private lemma deriv_eq_zero_of_eqOn_Ici {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    {a : ℝ} (hzero : ∀ x ≥ a, f x = 0) : deriv f a = 0 := by
  have h1 : HasDerivWithinAt f (deriv f a) (Set.Ici a) a := (hf a).hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f 0 (Set.Ici a) a :=
    (hasDerivWithinAt_const a (Set.Ici a) (0 : ℂ)).congr (fun x hx ↦ hzero x hx) (hzero a le_rfl)
  exact (uniqueDiffWithinAt_Ici a).eq_deriv (Set.Ici a) h1 h2

private lemma hasDerivAt_one_sub_ofReal (ξ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ)) (-1) ξ := by
  have hd : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) ξ := by
    simpa using (hasDerivAt_id ξ).const_sub 1
  simpa using hd.ofReal_comp

private lemma hasDerivAt_one_of_bound {f : ℝ → ℂ} (hf1 : f 1 = 0)
    (hb : ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Set.Ioo (1 - δ) 1, ‖f t‖ ≤ ε * (1 - t))
    (hge1 : ∀ x ≥ 1, f x = 0) : HasDerivAt f 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hbt⟩ := hb (ε / 2) (by positivity)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (1 : ℝ) hδ)] with t ht
  have hdist : -δ < t - 1 ∧ t - 1 < δ := by simpa [Real.dist_eq, abs_lt] using ht
  rw [slope, vsub_eq_sub, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs, hf1, sub_zero]
  rcases le_or_gt 1 t with hge | hlt
  · rw [hge1 t hge, norm_zero, mul_zero]; exact hε
  · have h1t : 0 < 1 - t := by linarith
    have habs : |t - 1| = 1 - t := by rw [abs_of_neg (by linarith)]; ring
    have hb0 := hbt t ⟨by linarith, hlt⟩
    rw [habs, inv_mul_lt_iff₀ h1t]
    nlinarith

private lemma gapQuotient_twice_deriv {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    (hsupp : ∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) :
    ∃ η₁ η₂ : ℝ → ℂ,
      (∀ ξ : ℝ, HasDerivAt (gapQuotient ψ) (η₁ ξ) ξ) ∧
      (∀ ξ : ℝ, HasDerivAt η₁ (η₂ ξ) ξ) ∧
      Continuous η₂ ∧
      gapQuotient ψ 0 = 0 ∧ gapQuotient ψ 1 = 0 ∧
      η₁ 0 = 0 ∧ η₁ 1 = 0 ∧
      (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, gapQuotient ψ ξ = 0) := by
  obtain ⟨_, _, _, hc3⟩ := contDiff_iteratedDeriv_three hψ
  have hd0 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hd1 : Differentiable ℝ (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := 2)).mp hψ).2.2.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv (deriv ψ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp
      ((contDiff_succ_iff_deriv (n := 2)).mp hψ).2.2).2.2.differentiable (by decide)
  have hψ_le0 : ∀ x ≤ (0 : ℝ), ψ x = 0 := fun x hx ↦ hsupp x (fun h ↦ by linarith [h.1])
  have hψ_ge1 : ∀ x ≥ (1 : ℝ), ψ x = 0 := fun x hx ↦ hsupp x (fun h ↦ by linarith [h.2])
  have hd1_le0 : ∀ x ≤ (0 : ℝ), deriv ψ x = 0 := fun x hx ↦
    deriv_eq_zero_of_eqOn_Iic hd0 fun y hy ↦ hψ_le0 y (hy.trans hx)
  have hd1_ge1 : ∀ x ≥ (1 : ℝ), deriv ψ x = 0 := fun x hx ↦
    deriv_eq_zero_of_eqOn_Ici hd0 fun y hy ↦ hψ_ge1 y (hx.trans hy)
  have hd2_le0 : ∀ x ≤ (0 : ℝ), deriv (deriv ψ) x = 0 := fun x hx ↦
    deriv_eq_zero_of_eqOn_Iic hd1 fun y hy ↦ hd1_le0 y (hy.trans hx)
  have hd2_ge1 : ∀ x ≥ (1 : ℝ), deriv (deriv ψ) x = 0 := fun x hx ↦
    deriv_eq_zero_of_eqOn_Ici hd1 fun y hy ↦ hd1_ge1 y (hx.trans hy)
  have hd3_1 : deriv (deriv (deriv ψ)) 1 = 0 :=
    deriv_eq_zero_of_eqOn_Ici hd2 fun y hy ↦ hd2_ge1 y hy
  let η₁ : ℝ → ℂ := fun ξ ↦
    if ξ ∈ Set.Ioo (0 : ℝ) 1 then
      (deriv ψ ξ * ((1 - ξ : ℝ) : ℂ) + ψ ξ) / ((1 - ξ : ℝ) : ℂ) ^ 2
    else 0
  let η₂ : ℝ → ℂ := fun ξ ↦
    if ξ ∈ Set.Ioo (0 : ℝ) 1 then
      (deriv (deriv ψ) ξ * ((1 - ξ : ℝ) : ℂ) ^ 2 +
        2 * deriv ψ ξ * ((1 - ξ : ℝ) : ℂ) + 2 * ψ ξ) / ((1 - ξ : ℝ) : ℂ) ^ 3
    else 0
  have hIio0 : ∀ x < (1 : ℝ), gapQuotient ψ x = ψ x / ((1 - x : ℝ) : ℂ) := fun x hx1 ↦ by
    by_cases hx0 : 0 < x
    · simp [gapQuotient, hx0, hx1]
    · simp [gapQuotient, hx0, hψ_le0 x (le_of_not_gt hx0)]
  have hIio1 : ∀ x < (1 : ℝ),
      η₁ x = (deriv ψ x * ((1 - x : ℝ) : ℂ) + ψ x) / ((1 - x : ℝ) : ℂ) ^ 2 := fun x hx1 ↦ by
    by_cases hx0 : 0 < x
    · simp [η₁, hx0, hx1]
    · simp [η₁, hx0, hψ_le0 x (le_of_not_gt hx0), hd1_le0 x (le_of_not_gt hx0)]
  have hIio2 : ∀ x < (1 : ℝ),
      η₂ x = (deriv (deriv ψ) x * ((1 - x : ℝ) : ℂ) ^ 2 +
        2 * deriv ψ x * ((1 - x : ℝ) : ℂ) + 2 * ψ x) / ((1 - x : ℝ) : ℂ) ^ 3 := fun x hx1 ↦ by
    by_cases hx0 : 0 < x
    · simp [η₂, hx0, hx1]
    · simp [η₂, hx0, hψ_le0 x (le_of_not_gt hx0), hd1_le0 x (le_of_not_gt hx0),
        hd2_le0 x (le_of_not_gt hx0)]
  have hvanish_near_one : ∀ ε > 0, ∃ δ > 0, ∀ ξ ∈ Set.Ioo (1 - δ) 1,
      ‖gapQuotient ψ ξ‖ ≤ ε * (1 - ξ) ^ 2 ∧
      ‖η₁ ξ‖ ≤ 2 * ε * (1 - ξ) ∧
      ‖η₂ ξ‖ ≤ 5 * ε := by
    intro ε hε
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp (hc3.continuousAt (x := 1)) ε hε
    refine ⟨min δ' (1 / 2), lt_min hδ' (by norm_num), fun ξ hξ ↦ ?_⟩
    have hξ0 : 0 < ξ := by linarith [hξ.1, min_le_right δ' (1 / 2 : ℝ)]
    have hξ1 : ξ < 1 := hξ.2
    have hξ_mem : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ0, hξ1⟩
    have hd3_bound : ∀ t ∈ Set.Icc ξ 1, ‖deriv (deriv (deriv ψ)) t‖ ≤ ε := fun t ht ↦ by
      have hdist : dist t 1 < δ' := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
        linarith [ht.1, hξ.1, min_le_left δ' (1 / 2 : ℝ)]
      have hb := hball hdist
      rw [hd3_1, dist_zero_right] at hb
      exact hb.le
    have hd2_bound : ∀ t ∈ Set.Icc ξ 1, ‖deriv (deriv ψ) t‖ ≤ ε * (1 - t) := fun t ht ↦ by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv (deriv ψ)) (f' := deriv (deriv (deriv ψ))) (s := Set.Icc t 1) (C := ε)
        (fun y _ ↦ (hd2 y).hasDerivAt.hasDerivWithinAt)
        (fun y hy ↦ hd3_bound y ⟨ht.1.trans hy.1, hy.2⟩)
        (convex_Icc t 1) (Set.left_mem_Icc.mpr ht.2) (Set.right_mem_Icc.mpr ht.2)
      rw [hd2_ge1 1 le_rfl, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2])] at hm
      exact hm
    have hd1_bound : ∀ t ∈ Set.Icc ξ 1, ‖deriv ψ t‖ ≤ ε * (1 - t) ^ 2 := fun t ht ↦ by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := deriv ψ) (f' := deriv (deriv ψ)) (s := Set.Icc t 1) (C := ε * (1 - t))
        (fun y _ ↦ (hd1 y).hasDerivAt.hasDerivWithinAt)
        (fun y hy ↦ (hd2_bound y ⟨ht.1.trans hy.1, hy.2⟩).trans
          (mul_le_mul_of_nonneg_left (by linarith [hy.1]) hε.le))
        (convex_Icc t 1) (Set.left_mem_Icc.mpr ht.2) (Set.right_mem_Icc.mpr ht.2)
      rw [hd1_ge1 1 le_rfl, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2])] at hm
      linarith [show ε * (1 - t) * (1 - t) = ε * (1 - t) ^ 2 by ring]
    have hψ_bound : ‖ψ ξ‖ ≤ ε * (1 - ξ) ^ 3 := by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (f' := deriv ψ) (s := Set.Icc ξ 1) (C := ε * (1 - ξ) ^ 2)
        (fun y _ ↦ (hd0 y).hasDerivAt.hasDerivWithinAt)
        (fun y hy ↦ (hd1_bound y hy).trans
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith [hy.2]) (by linarith [hy.1]) 2) hε.le))
        (convex_Icc ξ 1) (Set.left_mem_Icc.mpr hξ1.le) (Set.right_mem_Icc.mpr hξ1.le)
      rw [hψ_ge1 1 le_rfl, zero_sub, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hm
      linarith [show ε * (1 - ξ) ^ 2 * (1 - ξ) = ε * (1 - ξ) ^ 3 by ring]
    have h1ξ : 0 < 1 - ξ := by linarith
    have hnorm_den : ‖((1 - ξ : ℝ) : ℂ)‖ = 1 - ξ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1ξ]
    have hb0 : ‖gapQuotient ψ ξ‖ ≤ ε * (1 - ξ) ^ 2 := by
      simp only [gapQuotient, hξ_mem, ↓reduceIte, norm_div, hnorm_den]
      rw [div_le_iff₀ h1ξ]
      linarith [hψ_bound, show ε * (1 - ξ) ^ 2 * (1 - ξ) = ε * (1 - ξ) ^ 3 by ring]
    have hb1 : ‖η₁ ξ‖ ≤ 2 * ε * (1 - ξ) := by
      simp only [η₁, hξ_mem, ↓reduceIte, norm_div, norm_pow, hnorm_den]
      rw [div_le_iff₀ (sq_pos_of_pos h1ξ)]
      have hnum : ‖deriv ψ ξ * ((1 - ξ : ℝ) : ℂ) + ψ ξ‖ ≤ 2 * ε * (1 - ξ) ^ 3 := by
        calc ‖deriv ψ ξ * ((1 - ξ : ℝ) : ℂ) + ψ ξ‖
            ≤ ‖deriv ψ ξ‖ * ‖((1 - ξ : ℝ) : ℂ)‖ + ‖ψ ξ‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
          _ ≤ (ε * (1 - ξ) ^ 2) * (1 - ξ) + ε * (1 - ξ) ^ 3 := by
              rw [hnorm_den]
              exact add_le_add
                (mul_le_mul_of_nonneg_right (hd1_bound ξ (Set.left_mem_Icc.mpr hξ1.le)) h1ξ.le)
                hψ_bound
          _ = 2 * ε * (1 - ξ) ^ 3 := by ring
      linarith [show 2 * ε * (1 - ξ) * (1 - ξ) ^ 2 = 2 * ε * (1 - ξ) ^ 3 by ring]
    have hb2 : ‖η₂ ξ‖ ≤ 5 * ε := by
      simp only [η₂, hξ_mem, ↓reduceIte, norm_div, norm_pow, hnorm_den]
      rw [div_le_iff₀ (pow_pos h1ξ 3)]
      calc ‖deriv (deriv ψ) ξ * ((1 - ξ : ℝ) : ℂ) ^ 2 +
            2 * deriv ψ ξ * ((1 - ξ : ℝ) : ℂ) + 2 * ψ ξ‖
          ≤ ‖deriv (deriv ψ) ξ * ((1 - ξ : ℝ) : ℂ) ^ 2 +
              2 * deriv ψ ξ * ((1 - ξ : ℝ) : ℂ)‖ + ‖2 * ψ ξ‖ := norm_add_le _ _
        _ ≤ (‖deriv (deriv ψ) ξ‖ * ‖((1 - ξ : ℝ) : ℂ)‖ ^ 2 +
              ‖(2 : ℂ)‖ * ‖deriv ψ ξ‖ * ‖((1 - ξ : ℝ) : ℂ)‖) +
              ‖(2 : ℂ)‖ * ‖ψ ξ‖ := by
            refine add_le_add ?_ (norm_mul_le _ _)
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, norm_pow]
            · rw [norm_mul, norm_mul]
        _ ≤ (ε * (1 - ξ)) * (1 - ξ) ^ 2 + 2 * (ε * (1 - ξ) ^ 2) * (1 - ξ) +
              2 * (ε * (1 - ξ) ^ 3) := by
            rw [hnorm_den, show ‖(2 : ℂ)‖ = 2 by norm_num]
            have h2 := hd2_bound ξ (Set.left_mem_Icc.mpr hξ1.le)
            have h1 := hd1_bound ξ (Set.left_mem_Icc.mpr hξ1.le)
            nlinarith [sq_nonneg (1 - ξ)]
        _ = 5 * ε * (1 - ξ) ^ 3 := by ring
    exact ⟨hb0, hb1, hb2⟩
  have hderiv0 : ∀ ξ : ℝ, HasDerivAt (gapQuotient ψ) (η₁ ξ) ξ := by
    intro ξ
    rcases lt_trichotomy ξ 1 with hlt1 | rfl | hgt1
    · have hne : ((1 - ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hev : gapQuotient ψ =ᶠ[𝓝 ξ] fun x : ℝ ↦ ψ x / ((1 - x : ℝ) : ℂ) := by
        filter_upwards [Iio_mem_nhds hlt1] with x hx using hIio0 x hx
      have hq :=
        ((hd0 ξ).hasDerivAt.div (hasDerivAt_one_sub_ofReal ξ) hne).congr_of_eventuallyEq hev
      refine hq.congr_deriv ?_
      rw [hIio1 ξ hlt1]
      ring
    · have hη1 : η₁ 1 = 0 := by simp [η₁]
      rw [hη1]
      refine hasDerivAt_one_of_bound (by simp [gapQuotient]) (fun ε hε ↦ ?_)
        (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ by linarith [h.2, hx])
      obtain ⟨δ, hδ, hb⟩ := hvanish_near_one ε hε
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun t ht ↦ ?_⟩
      have h1t : 0 < 1 - t := by linarith [ht.2]
      have h1t_le : 1 - t ≤ 1 := by linarith [ht.1, min_le_right δ 1]
      have hsq_le : (1 - t) ^ 2 ≤ 1 - t := by nlinarith
      have hb0 := (hb t ⟨by linarith [ht.1, min_le_left δ 1], ht.2⟩).1
      exact hb0.trans (mul_le_mul_of_nonneg_left hsq_le hε.le)
    · have hev : gapQuotient ψ =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        have hx1 : 1 < x := hx
        exact ite_eq_right_iff.mpr fun h ↦ by linarith [h.2, hx1]
      have hη1 : η₁ ξ = 0 := ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]
      rw [hη1]
      exact (hasDerivAt_const ξ (0 : ℂ)).congr_of_eventuallyEq hev
  have hderiv1 : ∀ ξ : ℝ, HasDerivAt η₁ (η₂ ξ) ξ := by
    intro ξ
    rcases lt_trichotomy ξ 1 with hlt1 | rfl | hgt1
    · have hne : ((1 - ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hne2 : ((1 - ξ : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have hev : η₁ =ᶠ[𝓝 ξ] fun x : ℝ ↦
          (deriv ψ x * ((1 - x : ℝ) : ℂ) + ψ x) / ((1 - x : ℝ) : ℂ) ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt1] with x hx using hIio1 x hx
      have hnum : HasDerivAt (fun x : ℝ ↦ deriv ψ x * ((1 - x : ℝ) : ℂ) + ψ x)
          (deriv (deriv ψ) ξ * ((1 - ξ : ℝ) : ℂ) + deriv ψ ξ * (-1) + deriv ψ ξ) ξ :=
        ((hd1 ξ).hasDerivAt.mul (hasDerivAt_one_sub_ofReal ξ)).add (hd0 ξ).hasDerivAt
      have hden : HasDerivAt (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ 2)
          (2 * ((1 - ξ : ℝ) : ℂ) ^ 1 * (-1)) ξ :=
        (hasDerivAt_one_sub_ofReal ξ).pow 2
      have hq := (hnum.div hden hne2).congr_of_eventuallyEq hev
      refine hq.congr_deriv ?_
      rw [hIio2 ξ hlt1]
      field_simp [hne]
      ring
    · have hη2 : η₂ 1 = 0 := by simp [η₂]
      rw [hη2]
      refine hasDerivAt_one_of_bound (by simp [η₁]) (fun ε hε ↦ ?_)
        (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ by linarith [h.2, hx])
      obtain ⟨δ, hδ, hb⟩ := hvanish_near_one (ε / 2) (by positivity)
      exact ⟨δ, hδ, fun t ht ↦ by linarith [(hb t ht).2.1]⟩
    · have hev : η₁ =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        have hx1 : 1 < x := hx
        exact ite_eq_right_iff.mpr fun h ↦ by linarith [h.2, hx1]
      have hη2 : η₂ ξ = 0 := ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]
      rw [hη2]
      exact (hasDerivAt_const ξ (0 : ℂ)).congr_of_eventuallyEq hev
  have hc_η2 : Continuous η₂ := by
    rw [continuous_iff_continuousAt]
    intro ξ
    rcases lt_trichotomy ξ 1 with hlt1 | rfl | hgt1
    · have hev : η₂ =ᶠ[𝓝 ξ] fun x : ℝ ↦
          (deriv (deriv ψ) x * ((1 - x : ℝ) : ℂ) ^ 2 +
            2 * deriv ψ x * ((1 - x : ℝ) : ℂ) + 2 * ψ x) / ((1 - x : ℝ) : ℂ) ^ 3 := by
        filter_upwards [Iio_mem_nhds hlt1] with x hx using hIio2 x hx
      refine ContinuousAt.congr ?_ hev.symm
      have hne : ((1 - ξ : ℝ) : ℂ) ^ 3 ≠ 0 :=
        pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (by linarith))
      have hd0c : Continuous ψ := hd0.continuous
      have hd1c : Continuous (deriv ψ) := hd1.continuous
      have hd2c : Continuous (deriv (deriv ψ)) := hd2.continuous
      fun_prop (disch := assumption)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hb⟩ := hvanish_near_one (ε / 6) (by positivity)
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at ht
      have hη2_1 : η₂ 1 = 0 := by simp [η₂]
      rw [hη2_1, dist_zero_right]
      rcases le_or_gt 1 t with hge | hlt
      · have hgt : η₂ t = 0 := ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]
        simp [hgt, hε]
      · have hb2 := (hb t ⟨by linarith [ht.1], hlt⟩).2.2
        linarith
    · have hev : η₂ =ᶠ[𝓝 ξ] fun _ ↦ (0 : ℂ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        have hx1 : 1 < x := hx
        exact ite_eq_right_iff.mpr fun h ↦ by linarith [h.2, hx1]
      exact continuousAt_const.congr hev.symm
  refine ⟨η₁, η₂, hderiv0, hderiv1, hc_η2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gapQuotient]
  · simp [gapQuotient]
  · simp [η₁]
  · simp [η₁]
  · intro ξ hξ
    simp [gapQuotient, hξ]

private lemma integral_fourierInv_gapQuotient_eq_zero {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ)
    (hsupp : ∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) :
    let g : ℝ → ℂ := fun u ↦ ∫ ξ in (0 : ℝ)..1,
      gapQuotient ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (u : ℂ)))
    Integrable g volume ∧ (∫ u : ℝ, g u) = 0 := by
  intro g
  obtain ⟨η₁, η₂, hd0, hd1, hc2, h0_0, h0_1, h1_0, h1_1, hsupp_η⟩ :=
    gapQuotient_twice_deriv hψ hsupp
  have hc0 : Continuous (gapQuotient ψ) :=
    Differentiable.continuous fun ξ ↦ (hd0 ξ).differentiableAt
  have hint_η : Integrable (gapQuotient ψ) volume := by
    refine hc0.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun ξ hξ ↦ ?_)
    rw [Function.mem_support] at hξ
    by_contra hmem
    exact hξ (hsupp_η ξ fun h ↦ hmem ⟨h.1.le, h.2.le⟩)
  have hg_eq_inv : g = 𝓕⁻ (gapQuotient ψ) := by
    ext u
    rw [Real.fourierInv_eq']
    have hvanish : ∀ ξ ∉ Set.Ioc (0 : ℝ) 1,
        Complex.exp ((↑(2 * Real.pi * inner ℝ ξ u) : ℂ) * Complex.I) • gapQuotient ψ ξ = 0 := by
      intro ξ hξ
      have hnot : ξ ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ hξ ⟨h.1, h.2.le⟩
      simp [hsupp_η ξ hnot]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish,
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    have hinner : inner ℝ ξ u = ξ * u := RCLike.inner_apply ξ u |>.trans (mul_comm _ _)
    rw [hinner]
    push_cast
    ring
  let M₀ : ℝ := ∫ ξ in (0 : ℝ)..1, ‖gapQuotient ψ ξ‖
  let M₂ : ℝ := ∫ ξ in (0 : ℝ)..1, ‖η₂ ξ‖
  have hM₀_nn : 0 ≤ M₀ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hM₂_nn : 0 ≤ M₂ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _
  have hg_bound0 : ∀ u : ℝ, ‖g u‖ ≤ M₀ := fun u ↦ by
    dsimp [g, M₀]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioc
      fun ξ _ ↦ ?_)
    · exact (Continuous.integrableOn_Ioc (by fun_prop))
    · exact (Continuous.integrableOn_Ioc (by fun_prop))
    · rw [norm_mul, show 2 * Real.pi * Complex.I * ((ξ : ℂ) * (u : ℂ)) =
        ((2 * Real.pi * (ξ * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hg_bound2 : ∀ {u : ℝ}, u ≠ 0 → ‖g u‖ ≤ M₂ / (4 * Real.pi ^ 2 * u ^ 2) := by
    intro u hu
    let c : ℂ := 2 * Real.pi * Complex.I * (u : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr hu
    have hexp_d : ∀ ξ : ℝ, HasDerivAt (fun x : ℝ ↦ Complex.exp (c * x) / c)
        (Complex.exp (c * ξ)) ξ := fun ξ ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c ξ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (hlin.cexp).div_const c
    have hibp_exp : ∀ (f f' : ℝ → ℂ), (∀ ξ : ℝ, HasDerivAt f (f' ξ) ξ) → Continuous f' →
        f 0 = 0 → f 1 = 0 →
        (∫ ξ in (0 : ℝ)..1, f ξ * Complex.exp (c * ξ)) =
          -(1 / c) * ∫ ξ in (0 : ℝ)..1, f' ξ * Complex.exp (c * ξ) := by
      intro f f' hfd hf'c hf0 hf1
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun ξ _ ↦ hfd ξ) (fun ξ _ ↦ hexp_d ξ)
        (hf'c.intervalIntegrable 0 1) (Continuous.intervalIntegrable (by fun_prop) 0 1),
        hf0, hf1, zero_mul, zero_mul, sub_self, zero_sub]
      have hdiv : (∫ ξ in (0 : ℝ)..1, f' ξ * (Complex.exp (c * ξ) / c)) =
          (∫ ξ in (0 : ℝ)..1, f' ξ * Complex.exp (c * ξ)) / c := by
        have hrew : (fun ξ : ℝ ↦ f' ξ * (Complex.exp (c * ξ) / c)) =
            fun ξ : ℝ ↦ (f' ξ * Complex.exp (c * ξ)) / c := by ext ξ; ring
        rw [hrew, intervalIntegral.integral_div]
      rw [hdiv]
      ring
    have hibp1 : g u = -(1 / c) * ∫ ξ in (0 : ℝ)..1, η₁ ξ * Complex.exp (c * ξ) := by
      have hgu : g u = ∫ ξ in (0 : ℝ)..1, gapQuotient ψ ξ * Complex.exp (c * ξ) := by
        refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
        congr 2; dsimp [c]; ring
      rw [hgu]
      exact hibp_exp (gapQuotient ψ) η₁ hd0
        (Differentiable.continuous fun ξ ↦ (hd1 ξ).differentiableAt) h0_0 h0_1
    have hibp2 : (∫ ξ in (0 : ℝ)..1, η₁ ξ * Complex.exp (c * ξ)) =
        -(1 / c) * ∫ ξ in (0 : ℝ)..1, η₂ ξ * Complex.exp (c * ξ) :=
      hibp_exp η₁ η₂ hd1 hc2 h1_0 h1_1
    rw [hibp1, hibp2]
    have hnorm_c : ‖c‖ = 2 * Real.pi * |u| := by
      dsimp [c]
      rw [norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    have hint_le : ‖∫ ξ in (0 : ℝ)..1, η₂ ξ * Complex.exp (c * ξ)‖ ≤ M₂ := by
      dsimp [M₂]
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ ?_ measurableSet_Ioc
        fun ξ _ ↦ ?_)
      · exact Continuous.integrableOn_Ioc (by fun_prop)
      · exact Continuous.integrableOn_Ioc (by fun_prop)
      · rw [norm_mul, show c * (ξ : ℂ) = ((2 * Real.pi * (u * ξ) : ℝ) : ℂ) * Complex.I by
          dsimp [c]; push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [norm_mul, norm_mul, norm_neg, norm_div, norm_one, hnorm_c]
    have hden_eq : (2 * Real.pi * |u|) * (2 * Real.pi * |u|) = 4 * Real.pi ^ 2 * u ^ 2 := by
      rw [show (2 * Real.pi * |u|) * (2 * Real.pi * |u|) = 4 * Real.pi ^ 2 * |u| ^ 2 by ring,
        sq_abs]
    calc 1 / (2 * Real.pi * |u|) * (1 / (2 * Real.pi * |u|) *
            ‖∫ ξ in (0 : ℝ)..1, η₂ ξ * Complex.exp (c * ξ)‖)
        = ‖∫ ξ in (0 : ℝ)..1, η₂ ξ * Complex.exp (c * ξ)‖ / (4 * Real.pi ^ 2 * u ^ 2) := by
          rw [← hden_eq]; ring
      _ ≤ M₂ / (4 * Real.pi ^ 2 * u ^ 2) :=
          div_le_div_of_nonneg_right hint_le (by positivity)
  let C : ℝ := 2 * M₀ + M₂ / (2 * Real.pi ^ 2)
  have hC_nn : 0 ≤ C := by positivity
  have hg_dom : ∀ u : ℝ, ‖g u‖ ≤ C * (1 + u ^ 2)⁻¹ := fun u ↦ by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases hu1 : |u| ≤ 1
    · have hsq : u ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg u]
      have h1 := hg_bound0 u
      have h2 : M₀ * (1 + u ^ 2) ≤ C := by
        dsimp [C]
        nlinarith [show 0 ≤ M₂ / (2 * Real.pi ^ 2) by positivity]
      nlinarith [norm_nonneg (g u)]
    · push Not at hu1
      have hu0 : u ≠ 0 := abs_pos.mp (by linarith)
      have hsq : 1 ≤ u ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg u]
      have h1 := hg_bound2 hu0
      have h2 : (M₂ / (4 * Real.pi ^ 2 * u ^ 2)) * (1 + u ^ 2) ≤ M₂ / (2 * Real.pi ^ 2) := by
        have hrew : (M₂ / (4 * Real.pi ^ 2 * u ^ 2)) * (1 + u ^ 2) =
            (M₂ / (4 * Real.pi ^ 2)) * ((1 + u ^ 2) / u ^ 2) := by
          field_simp [Real.pi_ne_zero, hu0]
        rw [hrew]
        have hfrac : (1 + u ^ 2) / u ^ 2 ≤ 2 := by
          rw [div_le_iff₀ (sq_pos_of_ne_zero hu0)]
          linarith
        have h3 : (M₂ / (4 * Real.pi ^ 2)) * ((1 + u ^ 2) / u ^ 2) ≤
            (M₂ / (4 * Real.pi ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
        linarith [show (M₂ / (4 * Real.pi ^ 2)) * 2 = M₂ / (2 * Real.pi ^ 2) by ring]
      have h3 : M₂ / (2 * Real.pi ^ 2) ≤ C := by
        dsimp [C]; linarith
      nlinarith [norm_nonneg (g u)]
  have hg_cont : Continuous g := by
    rw [hg_eq_inv]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by fun_prop) hint_η
  have hg_int : Integrable g volume :=
    (integrable_inv_one_add_sq.const_mul C).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ hg_dom)
  refine ⟨hg_int, ?_⟩
  have hinv_int : Integrable (𝓕⁻ (gapQuotient ψ)) volume := by
    rwa [← hg_eq_inv]
  have hf_int : Integrable (𝓕 (gapQuotient ψ)) volume := by
    have hneg := hinv_int.comp_neg
    have heq : (fun u : ℝ ↦ 𝓕⁻ (gapQuotient ψ) (-u)) = 𝓕 (gapQuotient ψ) := by
      ext u
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rwa [heq] at hneg
  have hfour := congrFun (hc0.fourier_fourierInv_eq hint_η hf_int) 0
  rw [← hg_eq_inv, Real.fourier_real_eq_integral_exp_smul] at hfour
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, h0_0] at hfour
  exact hfour

/-- For any spectrum `Λ` of `twoSegmentMeasure t` and `C^3` function `ψ : ℝ → ℂ` supported in
`(0, 1)`, the Fourier-transform sum `∑' l₁ ∈ Λ₁, ∫ ξ in 0..1, ψ ξ * exp (2πi ξ (w - l₁))`
is summable and equals `0` for every `w : ℝ`. -/
theorem tsum_fourier_fst_eq_zero_of_contDiff3 {t : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin 2))} (hΛ : IsSpectralPair (twoSegmentMeasure t) Λ)
    {ψ : ℝ → ℂ} (hψ : ContDiff ℝ 3 ψ) (hsupp : ∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0)
    (w : ℝ) :
    Summable (fun l₁ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ ↦
        ∫ ξ in (0 : ℝ)..1,
          ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((w - l₁.1 : ℝ) : ℂ)))) ∧
      (∑' l₁ : (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ,
        ∫ ξ in (0 : ℝ)..1,
          ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((w - l₁.1 : ℝ) : ℂ)))) = 0 := by
  let Λ₁ := (fun l : EuclideanSpace ℝ (Fin 2) ↦ l 0) '' Λ
  have hΛ₁_cnt : Countable Λ₁ := by
    have hcnt : Λ.Countable := hΛ.countable
    exact (hcnt.image _).to_subtype
  obtain ⟨hg_int, hg_zero⟩ := integral_fourierInv_gapQuotient_eq_zero hψ hsupp
  let g : ℝ → ℂ := fun u ↦ ∫ ξ in (0 : ℝ)..1,
    gapQuotient ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (u : ℂ)))
  let F : Λ₁ → ℝ → ℂ := fun l₁ u ↦ g u * ((unitSinc (w - u - l₁.1) ^ 2 : ℝ) : ℂ)
  have hF_meas : ∀ l₁ : Λ₁, AEStronglyMeasurable (F l₁) volume := fun l₁ ↦
    (hg_int.aestronglyMeasurable).mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hF_int : ∀ l₁ : Λ₁, Integrable (F l₁) volume := fun l₁ ↦ by
    refine hg_int.norm.mono' (hF_meas l₁) (ae_of_all _ fun u ↦ ?_)
    dsimp [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : unitSinc (w - u - l₁.1) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_unitSinc_le_one (w - u - l₁.1), abs_nonneg (unitSinc (w - u - l₁.1))]
    nlinarith [norm_nonneg (g u)]
  have hF_lint : (∑' l₁ : Λ₁, ∫⁻ u : ℝ, ‖F l₁ u‖ₑ) ≠ ⊤ := by
    rw [← lintegral_tsum fun l₁ ↦ (hF_meas l₁).eNorm]
    have hpt : (fun u : ℝ ↦ ∑' l₁ : Λ₁, ‖F l₁ u‖ₑ) =
        fun u : ℝ ↦ ‖g u‖ₑ * ENNReal.ofReal 2 := by
      ext u
      have hterm : ∀ l₁ : Λ₁,
          ‖F l₁ u‖ₑ = ‖g u‖ₑ * ENNReal.ofReal (unitSinc (w - u - l₁.1) ^ 2) := fun l₁ ↦ by
        dsimp [F]
        rw [eNorm_mul, ← ofReal_norm ((unitSinc (w - u - l₁.1) ^ 2 : ℝ) : ℂ),
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left]
      congr 1
      obtain ⟨hsum, htsum⟩ := two_eq_tsum_unitSinc_sq_fst hΛ (w - u)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum, htsum]
    rw [hpt, lintegral_mul_const'' _ hg_int.aestronglyMeasurable.eNorm]
    exact ENNReal.mul_ne_top hg_int.2.ne ENNReal.ofReal_ne_top
  have htsum_eq_zero : (∑' l₁ : Λ₁, ∫ u : ℝ, F l₁ u) = 0 := by
    rw [← MeasureTheory.integral_tsum hF_meas hF_lint]
    have hpt : (fun u : ℝ ↦ ∑' l₁ : Λ₁, F l₁ u) = fun u : ℝ ↦ (2 : ℂ) * g u := by
      ext u
      dsimp [F]
      rw [tsum_mul_left]
      obtain ⟨hsum, htsum⟩ := two_eq_tsum_unitSinc_sq_fst hΛ (w - u)
      have hsumC : HasSum (fun l₁ : Λ₁ ↦ ((unitSinc (w - u - l₁.1) ^ 2 : ℝ) : ℂ)) (2 : ℂ) := by
        have h := Complex.ofRealCLM.hasSum hsum.hasSum
        simpa [htsum] using h
      rw [hsumC.tsum_eq, mul_comm]
    rw [hpt, integral_const_mul, hg_zero, mul_zero]
  have hF_eval : ∀ l₁ : Λ₁, (∫ u : ℝ, F l₁ u) =
      ∫ ξ in (0 : ℝ)..1,
        ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((w - l₁.1 : ℝ) : ℂ))) := by
    intro l₁
    dsimp [F, g]
    have hrew : (∫ u : ℝ, (∫ ξ in (0 : ℝ)..1,
        gapQuotient ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (u : ℂ)))) *
        ((unitSinc (w - u - l₁.1) ^ 2 : ℝ) : ℂ)) =
        ∫ u : ℝ, ∫ ξ in Set.Ioc (0 : ℝ) 1,
          gapQuotient ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (u : ℂ))) *
            ((unitSinc (w - u - l₁.1) ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_mul_const]
    rw [hrew]
    have hη_cont : Continuous (gapQuotient ψ) :=
      Differentiable.continuous fun ξ ↦
        (gapQuotient_twice_deriv hψ hsupp).choose_spec.choose_spec.1 ξ |>.differentiableAt
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hη_cont.continuousOn
    have hint_prod : Integrable
        (Function.uncurry fun (u : ℝ) (ξ : ℝ) ↦
          gapQuotient ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (u : ℂ))) *
            ((unitSinc (w - u - l₁.1) ^ 2 : ℝ) : ℂ))
        (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      have hdom_int : Integrable
          (Function.uncurry fun (u : ℝ) (_ : ℝ) ↦ max B 0 * unitSinc (w - u - l₁.1) ^ 2)
          (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have h1 : Integrable (fun u : ℝ ↦ max B 0 * unitSinc (w - u - l₁.1) ^ 2) volume := by
          have hs : Integrable (fun u : ℝ ↦ unitSinc (u - (w - l₁.1)) ^ 2) volume :=
            integrable_unitSinc_sq.comp_sub_right (w - l₁.1)
          have heq : (fun u : ℝ ↦ max B 0 * unitSinc (w - u - l₁.1) ^ 2) =
              fun u : ℝ ↦ max B 0 * unitSinc (u - (w - l₁.1)) ^ 2 := by
            ext u
            rw [show w - u - l₁.1 = -(u - (w - l₁.1)) by ring, unitSinc_neg]
          rw [heq]
          exact hs.const_mul _
        have h2 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          integrableOn_const (hs := (Real.volume_Ioc.trans_lt ENNReal.ofReal_lt_top).ne)
        exact (h1.mul_prod h2).congr (ae_of_all _ fun ⟨u, ξ⟩ ↦ by simp)
      refine hdom_int.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict,
        ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)]
      refine ae_of_all _ fun ⟨u, ξ⟩ ⟨_, hξ⟩ ↦ ?_
      dsimp only [Function.uncurry_apply_pair]
      rw [norm_mul, norm_mul, show 2 * Real.pi * Complex.I * ((ξ : ℂ) * (u : ℂ)) =
        ((2 * Real.pi * (ξ * u) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg _)]
      have hBξ := hB ξ ⟨hξ.1.le, hξ.2⟩
      exact mul_le_mul_of_nonneg_right (hBξ.trans (le_max_left B 0)) (sq_nonneg _)
    rw [MeasureTheory.integral_integral_swap hint_prod, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
    have hpull : (∫ u : ℝ, gapQuotient ψ ξ *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (u : ℂ))) *
        ((unitSinc (w - u - l₁.1) ^ 2 : ℝ) : ℂ)) =
        gapQuotient ψ ξ * Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * ((w - l₁.1 : ℝ) : ℂ))) *
          ∫ u : ℝ, (unitSinc (w - u - l₁.1) ^ 2 : ℂ) *
            Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * ((w - u - l₁.1 : ℝ) : ℂ))) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [mul_assoc (gapQuotient ψ ξ), mul_assoc (gapQuotient ψ ξ)]
      congr 1
      rw [mul_comm (Complex.exp _), mul_left_comm (Complex.exp _), ← Complex.exp_add,
        Complex.ofReal_pow]
      congr 1
      congr 1
      push_cast
      ring
    rw [hpull]
    have hshift : (∫ u : ℝ, (unitSinc (w - u - l₁.1) ^ 2 : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * ((w - u - l₁.1 : ℝ) : ℂ)))) =
        ∫ v : ℝ, (unitSinc v ^ 2 : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (v : ℂ))) := by
      have hsub := MeasureTheory.integral_sub_left_eq_self
        (fun v : ℝ ↦ (unitSinc v ^ 2 : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I) * ((ξ : ℂ) * (v : ℂ))))
        volume (w - l₁.1)
      refine Eq.trans ?_ hsub
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      simp only [sub_right_comm]
    rw [hshift, fourier_unitSinc_sq_of_mem_Icc ⟨hξ.1.le, hξ.2⟩]
    rcases eq_or_lt_of_le hξ.2 with rfl | hlt1
    · simp [gapQuotient, hsupp 1 (by simp)]
    · have h1ξ : ((1 - ξ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hmem_oo : ξ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hξ.1, hlt1⟩
      simp only [gapQuotient, hmem_oo, ↓reduceIte]
      field_simp [h1ξ]
  have hsum_all : Summable fun l₁ : Λ₁ ↦ ∫ u : ℝ, F l₁ u := by
    have hnorm_sum : Summable fun l₁ : Λ₁ ↦ ∫ u : ℝ, ‖F l₁ u‖ := by
      refine (ENNReal.summable_toReal hF_lint).congr fun l₁ ↦ ?_
      simp_rw [← ofReal_norm]
      rw [← ofReal_integral_eq_lintegral_ofReal (hF_int l₁).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact Summable.of_norm_bounded hnorm_sum fun l₁ ↦ norm_integral_le_integral_norm _
  simp_rw [hF_eval] at hsum_all htsum_eq_zero
  exact ⟨hsum_all, htsum_eq_zero⟩

end SpectralGapAnnihilator

/-! ### 3. Du Bois-Reymond lemma and Morera gluing across `ℝ` -/

section AnalyticContinuation

private def stdBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma contDiff_stdBumpC : ContDiff ℝ 3 (fun ξ : ℝ ↦ ((stdBump ξ : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp stdBump.contDiff

private lemma stdBump_eq_zero_of_nmem_Ioo {ξ : ℝ} (hξ : ξ ∉ Set.Ioo (0 : ℝ) 1) :
    stdBump ξ = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hξ
  have hdist : stdBump.rOut ≤ dist ξ (1 / 2 : ℝ) := by
    dsimp [stdBump]; rw [Real.dist_eq]
    rcases hξ with hle | hge
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  exact stdBump.zero_of_le_dist hdist

private lemma integral_stdBump_pos : 0 < ∫ ξ in (0 : ℝ)..1, stdBump ξ := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hle : (∫ ξ in Set.Ioc (1 / 4 : ℝ) (3 / 4), stdBump ξ) ≤
      ∫ ξ in Set.Ioc (0 : ℝ) 1, stdBump ξ :=
    setIntegral_mono_set stdBump.continuous.integrableOn_Ioc
      (ae_of_all _ fun _ ↦ stdBump.nonneg)
      (ae_of_all _ fun _ h ↦ Set.Ioc_subset_Ioc (by norm_num) (by norm_num) h)
  have hmid : ∫ ξ in Set.Ioc (1 / 4 : ℝ) (3 / 4), stdBump ξ = 1 / 2 := by
    have hcongr : Set.EqOn (fun ξ : ℝ ↦ stdBump ξ) (fun _ : ℝ ↦ (1 : ℝ))
        (Set.Ioc (1 / 4 : ℝ) (3 / 4)) := fun ξ hξ ↦ by
      refine stdBump.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [stdBump]
      exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, Real.volume_real_Ioc]
    norm_num
  linarith

/-- Du Bois-Reymond lemma on `[0, 1]`: a continuous function `h : ℝ → ℂ` orthogonal to `ψ''` for
all `C^3` test functions `ψ` supported in `(0, 1)` is affine on `[0, 1]`. -/
theorem duBoisReymond_Icc {h : ℝ → ℂ} (hc : Continuous h)
    (horth : ∀ ψ : ℝ → ℂ, ContDiff ℝ 3 ψ → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ψ ξ = 0) →
      ∫ ξ in (0 : ℝ)..1, deriv (deriv ψ) ξ * h ξ = 0) :
    ∃ a b : ℂ, ∀ ξ ∈ Set.Icc (0 : ℝ) 1, h ξ = a * (ξ : ℂ) + b := by
  let φ : ℝ → ℂ := fun ξ ↦
    (((∫ t in (0 : ℝ)..1, stdBump t)⁻¹ : ℝ) : ℂ) * ((stdBump ξ : ℝ) : ℂ)
  have hφ_cd : ContDiff ℝ 3 φ := contDiff_const.mul contDiff_stdBumpC
  have hφ_supp : ∀ ξ ∉ Set.Ioo (0 : ℝ) 1, φ ξ = 0 := fun ξ hξ ↦ by
    simp [φ, stdBump_eq_zero_of_nmem_Ioo hξ]
  have hφ_int : ∫ ξ in (0 : ℝ)..1, φ ξ = 1 := by
    dsimp [φ]
    rw [intervalIntegral.integral_const_mul,
      show (∫ ξ in (0 : ℝ)..1, ((stdBump ξ : ℝ) : ℂ)) =
        ((∫ ξ in (0 : ℝ)..1, stdBump ξ : ℝ) : ℂ) from intervalIntegral.integral_ofReal,
      ← Complex.ofReal_mul, inv_mul_cancel₀ integral_stdBump_pos.ne', Complex.ofReal_one]
  have hprim : ∀ ζ : ℝ → ℂ, ContDiff ℝ 3 ζ → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ζ ξ = 0) →
      ∃ F : ℝ → ℂ, ContDiff ℝ 3 F ∧ (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, F ξ = 0) ∧
        deriv F = fun ξ : ℝ ↦ ζ ξ - (∫ s in (0 : ℝ)..1, ζ s) * φ ξ := by
    intro ζ hζ hζ_supp
    let α : ℂ := ∫ s in (0 : ℝ)..1, ζ s
    let F : ℝ → ℂ := fun ξ ↦ ∫ t in (0 : ℝ)..ξ, (ζ t - α * φ t)
    have hint_sub : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ ζ t - α * φ t) volume a b :=
      fun a b ↦ (hζ.continuous.sub (continuous_const.mul hφ_cd.continuous)).intervalIntegrable a b
    have hF_deriv : ∀ ξ : ℝ, HasDerivAt F (ζ ξ - α * φ ξ) ξ := fun ξ ↦
      intervalIntegral.integral_hasDerivAt_right (hint_sub 0 ξ)
        ((hζ.continuous.sub (continuous_const.mul hφ_cd.continuous)).stronglyMeasurableAtFilter _ _)
        ((hζ.continuous.sub (continuous_const.mul hφ_cd.continuous)).continuousAt)
    have hd_eq : deriv F = fun ξ : ℝ ↦ ζ ξ - α * φ ξ := funext fun ξ ↦ (hF_deriv ξ).deriv
    refine ⟨F, ?_, ?_, hd_eq⟩
    · rw [show (3 : WithTop ℕ∞) = ((2 : ℕ∞) + 1 : WithTop ℕ∞) by norm_num, contDiff_succ_iff_deriv]
      refine ⟨fun ξ ↦ (hF_deriv ξ).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
      rw [hd_eq]; exact (hζ.sub (contDiff_const.mul hφ_cd)).of_le (by norm_num)
    · intro ξ hξ
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hξ
      rcases hξ with hle | hge
      · dsimp [F]; rw [intervalIntegral.integral_of_ge hle]
        have hcongr : Set.EqOn (fun t : ℝ ↦ ζ t - α * φ t) (fun _ ↦ 0) (Set.Ioc ξ 0) :=
          fun t ht ↦ by
            have ht0 : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ by linarith [h.1, ht.2]
            simp [hζ_supp t ht0, hφ_supp t ht0]
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_zero, neg_zero]
      · dsimp [F]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub 0 1) (hint_sub 1 ξ)]
        have h01 : ∫ t in (0 : ℝ)..1, (ζ t - α * φ t) = 0 := by
          rw [intervalIntegral.integral_sub (f := ζ) (g := fun t : ℝ ↦ α * φ t)
            (hζ.continuous.intervalIntegrable 0 1)
            ((continuous_const.mul hφ_cd.continuous).intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, hφ_int]
          dsimp [α]; ring
        have h1ξ : ∫ t in (1 : ℝ)..ξ, (ζ t - α * φ t) = 0 := by
          rw [intervalIntegral.integral_of_le hge]
          have hcongr : Set.EqOn (fun t : ℝ ↦ ζ t - α * φ t) (fun _ ↦ 0) (Set.Ioc 1 ξ) :=
            fun t ht ↦ by
              have ht1 : t ∉ Set.Ioo (0 : ℝ) 1 := fun h ↦ by linarith [h.2, ht.1]
              simp [hζ_supp t ht1, hφ_supp t ht1]
          rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_zero]
        rw [h01, h1ξ, add_zero]
  let c₁ : ℂ := ∫ ξ in (0 : ℝ)..1, deriv φ ξ * h ξ
  have horth1 : ∀ η : ℝ → ℂ, ContDiff ℝ 3 η → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, η ξ = 0) →
      ∫ ξ in (0 : ℝ)..1, deriv η ξ * (h ξ + c₁ * (ξ : ℂ)) = 0 := by
    intro η hη hη_supp
    obtain ⟨ψ, hψ_cd, hψ_supp, hψ_d1⟩ := hprim η hη hη_supp
    let α : ℂ := ∫ s in (0 : ℝ)..1, η s
    have hd2_eq : deriv (deriv ψ) = fun ξ : ℝ ↦ deriv η ξ - α * deriv φ ξ := by
      ext ξ; rw [hψ_d1]
      exact (((hη.differentiable (by decide)) ξ).hasDerivAt.sub
        (((hφ_cd.differentiable (by decide)) ξ).hasDerivAt.const_mul α)).deriv
    have h0 := horth ψ hψ_cd hψ_supp
    rw [hd2_eq] at h0
    have hdη_c : Continuous (deriv η) := ((contDiff_succ_iff_deriv (n := 2)).mp hη).2.2.continuous
    have hdφ_c : Continuous (deriv φ) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hφ_cd).2.2.continuous
    rw [show (fun ξ : ℝ ↦ (deriv η ξ - α * deriv φ ξ) * h ξ) =
          fun ξ : ℝ ↦ deriv η ξ * h ξ - α * (deriv φ ξ * h ξ) by ext ξ; ring,
        intervalIntegral.integral_sub (f := fun ξ : ℝ ↦ deriv η ξ * h ξ)
          (g := fun ξ : ℝ ↦ α * (deriv φ ξ * h ξ))
          ((hdη_c.mul hc).intervalIntegrable 0 1)
          ((continuous_const.mul (hdφ_c.mul hc)).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul] at h0
    have hibp_η : ∫ ξ in (0 : ℝ)..1, deriv η ξ * (c₁ * (ξ : ℂ)) = -(c₁ * α) := by
      have hu : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ c₁ * (x : ℂ)) c₁ ξ := fun ξ _ ↦ by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul c₁
      rw [intervalIntegral.integral_congr fun ξ _ ↦ mul_comm _ _,
        intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
          (fun ξ _ ↦ ((hη.differentiable (by decide)) ξ).hasDerivAt)
          (continuous_const.intervalIntegrable 0 1) (hdη_c.intervalIntegrable 0 1),
        hη_supp 0 (by simp), hη_supp 1 (by simp), mul_zero, mul_zero, sub_self, zero_sub,
        intervalIntegral.integral_const_mul]
    have hadd_int : (∫ ξ in (0 : ℝ)..1, deriv η ξ * (h ξ + c₁ * (ξ : ℂ))) =
        (∫ ξ in (0 : ℝ)..1, deriv η ξ * h ξ) +
          (∫ ξ in (0 : ℝ)..1, deriv η ξ * (c₁ * (ξ : ℂ))) := by
      rw [show (fun ξ : ℝ ↦ deriv η ξ * (h ξ + c₁ * (ξ : ℂ))) =
            fun ξ : ℝ ↦ deriv η ξ * h ξ + deriv η ξ * (c₁ * (ξ : ℂ)) by ext ξ; ring]
      exact intervalIntegral.integral_add (f := fun ξ : ℝ ↦ deriv η ξ * h ξ)
        (g := fun ξ : ℝ ↦ deriv η ξ * (c₁ * (ξ : ℂ)))
        ((hdη_c.mul hc).intervalIntegrable 0 1)
        ((hdη_c.mul (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1)
    rw [hadd_int, hibp_η]
    dsimp [c₁, α] at h0 ⊢; linear_combination h0
  let r₁ : ℝ → ℂ := fun ξ ↦ h ξ + c₁ * (ξ : ℂ)
  let c₂ : ℂ := ∫ ξ in (0 : ℝ)..1, φ ξ * r₁ ξ
  have horth2 : ∀ ζ : ℝ → ℂ, ContDiff ℝ 3 ζ → (∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ζ ξ = 0) →
      ∫ ξ in (0 : ℝ)..1, ζ ξ * (r₁ ξ - c₂) = 0 := by
    intro ζ hζ hζ_supp
    obtain ⟨η, hη_cd, hη_supp, hη_d1⟩ := hprim ζ hζ hζ_supp
    let β : ℂ := ∫ s in (0 : ℝ)..1, ζ s
    have h0 := horth1 η hη_cd hη_supp
    rw [hη_d1] at h0
    have hr₁_cont : Continuous r₁ := hc.add (continuous_const.mul Complex.continuous_ofReal)
    rw [show (fun ξ : ℝ ↦ (ζ ξ - β * φ ξ) * r₁ ξ) =
          fun ξ : ℝ ↦ ζ ξ * r₁ ξ - β * (φ ξ * r₁ ξ) by ext ξ; ring,
        intervalIntegral.integral_sub (f := fun ξ : ℝ ↦ ζ ξ * r₁ ξ)
          (g := fun ξ : ℝ ↦ β * (φ ξ * r₁ ξ))
          ((hζ.continuous.mul hr₁_cont).intervalIntegrable 0 1)
          ((continuous_const.mul (hφ_cd.continuous.mul hr₁_cont)).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul] at h0
    rw [show (fun ξ : ℝ ↦ ζ ξ * (r₁ ξ - c₂)) = fun ξ : ℝ ↦ ζ ξ * r₁ ξ - c₂ * ζ ξ by ext ξ; ring,
        intervalIntegral.integral_sub (f := fun ξ : ℝ ↦ ζ ξ * r₁ ξ) (g := fun ξ : ℝ ↦ c₂ * ζ ξ)
          ((hζ.continuous.mul hr₁_cont).intervalIntegrable 0 1)
          ((continuous_const.mul hζ.continuous).intervalIntegrable 0 1),
        intervalIntegral.integral_const_mul]
    dsimp [β, c₂] at h0 ⊢; linear_combination h0
  let r₂ : ℝ → ℂ := fun ξ ↦ r₁ ξ - c₂
  have hr₂_cont : Continuous r₂ :=
    (hc.add (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const
  have hr₂_Ioo : ∀ ξ₀ ∈ Set.Ioo (0 : ℝ) 1, r₂ ξ₀ = 0 := by
    intro ξ₀ hξ₀
    by_contra hne
    have hpos : 0 < ‖r₂ ξ₀‖ := norm_pos_iff.mpr hne
    obtain ⟨δ', hδ', hball⟩ := Metric.continuousAt_iff.mp (hr₂_cont.continuousAt (x := ξ₀))
      (‖r₂ ξ₀‖ / 2) (by positivity)
    let δ : ℝ := min δ' (min ξ₀ (1 - ξ₀))
    have hδ : 0 < δ := lt_min hδ' (lt_min hξ₀.1 (by linarith [hξ₀.2]))
    let b : ContDiffBump ξ₀ := ⟨δ / 2, δ, by positivity, by linarith⟩
    let ζ : ℝ → ℂ := fun ξ ↦ ((b ξ : ℝ) : ℂ)
    have hζ_supp : ∀ ξ ∉ Set.Ioo (0 : ℝ) 1, ζ ξ = 0 := fun ξ hξ ↦ by
      have hdist : b.rOut ≤ dist ξ ξ₀ := by
        dsimp [b]; rw [Real.dist_eq]
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hξ
        rcases hξ with hle | hge
        · rw [abs_of_nonpos (by linarith [hξ₀.1])]
          have : δ ≤ ξ₀ := (min_le_right _ _).trans (min_le_left _ _); linarith
        · rw [abs_of_nonneg (by linarith [hξ₀.2])]
          have : δ ≤ 1 - ξ₀ := (min_le_right _ _).trans (min_le_right _ _); linarith
      simp [ζ, b.zero_of_le_dist hdist]
    have h0 := horth2 ζ (Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 3))) hζ_supp
    have hζ_cont : Continuous ζ := Complex.continuous_ofReal.comp b.continuous
    have h_approx : ‖(∫ ξ in (0 : ℝ)..1, ζ ξ * r₂ ξ) -
        (∫ ξ in (0 : ℝ)..1, ζ ξ * r₂ ξ₀)‖ ≤
        (‖r₂ ξ₀‖ / 2) * ∫ ξ in (0 : ℝ)..1, b ξ := by
      rw [← intervalIntegral.integral_sub (f := fun ξ ↦ ζ ξ * r₂ ξ) (g := fun ξ ↦ ζ ξ * r₂ ξ₀)
        ((hζ_cont.mul hr₂_cont).intervalIntegrable 0 1)
        ((hζ_cont.mul continuous_const).intervalIntegrable 0 1),
        intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (((hζ_cont.mul hr₂_cont).sub (hζ_cont.mul continuous_const)).norm.integrableOn_Ioc)
        ((continuous_const.mul b.continuous).integrableOn_Ioc) measurableSet_Ioc fun ξ _ ↦ ?_)
      rw [show ζ ξ * r₂ ξ - ζ ξ * r₂ ξ₀ = ((b ξ : ℝ) : ℂ) * (r₂ ξ - r₂ ξ₀) by dsimp [ζ]; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.nonneg (x := ξ))]
      by_cases hmem : ξ ∈ Metric.ball ξ₀ δ
      · have hb_le := (hball (lt_of_lt_of_le hmem (min_le_left _ _))).le
        rw [dist_eq_norm] at hb_le; rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hb_le (b.nonneg (x := ξ))
      · rw [Metric.mem_ball, not_lt] at hmem; simp [b.zero_of_le_dist hmem]
    have hb_int_pos : 0 < ∫ ξ in (0 : ℝ)..1, b ξ := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hsub : Set.Ioc (ξ₀ - δ / 2) (ξ₀ + δ / 2) ⊆ Set.Ioc (0 : ℝ) 1 := by
        have h1 : δ ≤ ξ₀ := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : δ ≤ 1 - ξ₀ := (min_le_right _ _).trans (min_le_right _ _)
        exact Set.Ioc_subset_Ioc (by linarith) (by linarith)
      have hle : (∫ ξ in Set.Ioc (ξ₀ - δ / 2) (ξ₀ + δ / 2), b ξ) ≤
          ∫ ξ in Set.Ioc (0 : ℝ) 1, b ξ :=
        setIntegral_mono_set b.continuous.integrableOn_Ioc
          (ae_of_all _ fun _ ↦ b.nonneg) (ae_of_all _ fun _ h ↦ hsub h)
      have hmid : ∫ ξ in Set.Ioc (ξ₀ - δ / 2) (ξ₀ + δ / 2), b ξ = δ := by
        have hcongr : Set.EqOn (fun ξ : ℝ ↦ b ξ) (fun _ : ℝ ↦ (1 : ℝ))
            (Set.Ioc (ξ₀ - δ / 2) (ξ₀ + δ / 2)) := fun ξ hξ ↦ by
          refine b.one_of_mem_closedBall ?_
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [b]
          exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, Real.volume_real_Ioc]
        simp only [smul_eq_mul, mul_one]; rw [max_eq_left (by linarith)]; ring
      linarith
    have hmain : ‖∫ ξ in (0 : ℝ)..1, ζ ξ * r₂ ξ₀‖ = ‖r₂ ξ₀‖ * ∫ ξ in (0 : ℝ)..1, b ξ := by
      rw [intervalIntegral.integral_mul_const, norm_mul, mul_comm]
      congr 1
      rw [show (∫ ξ in (0 : ℝ)..1, ζ ξ) = ((∫ ξ in (0 : ℝ)..1, b ξ : ℝ) : ℂ) from
        intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hb_int_pos]
    rw [h0, zero_sub, norm_neg, hmain] at h_approx
    nlinarith
  have hr₂_Icc : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, r₂ ξ = 0 := by
    have heq : Set.EqOn r₂ 0 (closure (Set.Ioo (0 : ℝ) 1)) :=
      Set.EqOn.closure hr₂_Ioo hr₂_cont continuous_const
    rwa [closure_Ioo zero_ne_one] at heq
  refine ⟨-c₁, c₂, fun ξ hξ ↦ ?_⟩
  have h := hr₂_Icc ξ hξ; dsimp [r₂, r₁] at h; linear_combination h

/-- Morera gluing across the real axis: a function continuous on `[a, b] × [c, d]` (`c < 0 < d`)
and complex differentiable off `{z | z.im = 0}` is complex differentiable on `(a, b) × (c, d)`. -/
theorem differentiableOn_rect_of_glue_real {Φ : ℂ → ℂ} {a b c d : ℝ}
    (hc0 : c < 0) (hd0 : 0 < d)
    (hcont : ContinuousOn Φ (Set.Icc a b ×ℂ Set.Icc c d))
    (hdiff : ∀ z ∈ Set.Ioo a b ×ℂ Set.Ioo c d, z.im ≠ 0 → DifferentiableAt ℂ Φ z) :
    DifferentiableOn ℂ Φ (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  let U : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d
  have hU_open : IsOpen U := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU_sub : U ⊆ Set.Icc a b ×ℂ Set.Icc c d :=
    fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩
  have hrect_zero : ∀ (x₁ x₂ y₁ y₂ : ℝ),
      x₁ ∈ Set.Icc a b → x₂ ∈ Set.Icc a b → y₁ ∈ Set.Icc c d → y₂ ∈ Set.Icc c d →
      (∫ x in x₁..x₂, Φ ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
        (∫ x in x₁..x₂, Φ ((x : ℂ) + (y₂ : ℂ) * Complex.I)) +
        Complex.I • (∫ y in y₁..y₂, Φ ((x₂ : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y in y₁..y₂, Φ ((x₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    suffices hord : ∀ (x₁ x₂ y₁ y₂ : ℝ),
        a ≤ x₁ → x₁ ≤ x₂ → x₂ ≤ b → c ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ d →
        (∫ x in x₁..x₂, Φ ((x : ℂ) + (y₁ : ℂ) * Complex.I)) -
          (∫ x in x₁..x₂, Φ ((x : ℂ) + (y₂ : ℂ) * Complex.I)) +
          Complex.I • (∫ y in y₁..y₂, Φ ((x₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in y₁..y₂, Φ ((x₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 by
      intro x₁ x₂ y₁ y₂ hx₁ hx₂ hy₁ hy₂
      rcases le_total x₁ x₂ with hx12 | hx21 <;> rcases le_total y₁ y₂ with hy12 | hy21
      · exact hord x₁ x₂ y₁ y₂ hx₁.1 hx12 hx₂.2 hy₁.1 hy12 hy₂.2
      · have h := hord x₁ x₂ y₂ y₁ hx₁.1 hx12 hx₂.2 hy₂.1 hy21 hy₁.2
        rw [intervalIntegral.integral_symm y₁ y₂, intervalIntegral.integral_symm y₁ y₂] at h
        simp only [smul_neg] at h; linear_combination -h
      · have h := hord x₂ x₁ y₁ y₂ hx₂.1 hx21 hx₁.2 hy₁.1 hy12 hy₂.2
        rw [intervalIntegral.integral_symm x₁ x₂, intervalIntegral.integral_symm x₁ x₂] at h
        linear_combination -h
      · have h := hord x₂ x₁ y₂ y₁ hx₂.1 hx21 hx₁.2 hy₂.1 hy21 hy₁.2
        rw [intervalIntegral.integral_symm x₁ x₂, intervalIntegral.integral_symm x₁ x₂,
          intervalIntegral.integral_symm y₁ y₂, intervalIntegral.integral_symm y₁ y₂] at h
        simp only [smul_neg] at h; linear_combination h
    intro x₁ x₂ y₁ y₂ hax₁ hx12 hx₂b hcy₁ hy12 hy₂d
    have hhalf : ∀ (u₁ u₂ : ℝ), c ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ d → (0 ≤ u₁ ∨ u₂ ≤ 0) →
        (∫ x in x₁..x₂, Φ ((x : ℂ) + (u₁ : ℂ) * Complex.I)) -
          (∫ x in x₁..x₂, Φ ((x : ℂ) + (u₂ : ℂ) * Complex.I)) +
          Complex.I • (∫ y in u₁..u₂, Φ ((x₂ : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I • (∫ y in u₁..u₂, Φ ((x₁ : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
      intro u₁ u₂ hcu₁ hu12 hu₂d hside
      let z : ℂ := (x₁ : ℂ) + (u₁ : ℂ) * Complex.I
      let w : ℂ := (x₂ : ℂ) + (u₂ : ℂ) * Complex.I
      have hsub_rect : Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im ⊆ Set.Icc a b ×ℂ Set.Icc c d := by
        intro p hp
        simp only [z, w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.add_im, Complex.mul_im, zero_add, Complex.mem_reProdIm,
          Set.uIcc_of_le hx12, Set.uIcc_of_le hu12, Set.mem_Icc] at hp ⊢
        exact ⟨⟨hax₁.trans hp.1.1, hp.1.2.trans hx₂b⟩, ⟨hcu₁.trans hp.2.1, hp.2.2.trans hu₂d⟩⟩
      have h0 := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn Φ z w
        (hcont.mono hsub_rect) fun p hp ↦ by
          simp only [z, w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
            Complex.add_im, Complex.mul_im, zero_add, min_eq_left hx12, max_eq_right hx12,
            min_eq_left hu12, max_eq_right hu12, Complex.mem_reProdIm, Set.mem_Ioo] at hp
          have hpU : p ∈ Set.Ioo a b ×ℂ Set.Ioo c d :=
            ⟨⟨lt_of_le_of_lt hax₁ hp.1.1, lt_of_lt_of_le hp.1.2 hx₂b⟩,
             ⟨lt_of_le_of_lt hcu₁ hp.2.1, lt_of_lt_of_le hp.2.2 hu₂d⟩⟩
          have hp_im : p.im ≠ 0 := by rcases hside with h0u | hu0 <;> linarith [hp.2.1, hp.2.2]
          exact (hdiff p hpU hp_im).differentiableWithinAt
      simpa [z, w] using h0
    by_cases h01 : 0 ≤ y₁
    · exact hhalf y₁ y₂ hcy₁ hy12 hy₂d (Or.inl h01)
    · by_cases h20 : y₂ ≤ 0
      · exact hhalf y₁ y₂ hcy₁ hy12 hy₂d (Or.inr h20)
      · push Not at h01 h20
        have hb1 := hhalf y₁ 0 hcy₁ h01.le hd0.le (Or.inr le_rfl)
        have hb2 := hhalf 0 y₂ hc0.le h20.le hy₂d (Or.inl le_rfl)
        have hsplit : ∀ x : ℝ, a ≤ x → x ≤ b →
            (∫ y in y₁..0, Φ ((x : ℂ) + (y : ℂ) * Complex.I)) +
              (∫ y in 0..y₂, Φ ((x : ℂ) + (y : ℂ) * Complex.I)) =
              ∫ y in y₁..y₂, Φ ((x : ℂ) + (y : ℂ) * Complex.I) := by
          intro x hax hxb
          have hint : IntervalIntegrable (fun y : ℝ ↦ Φ ((x : ℂ) + (y : ℂ) * Complex.I))
              volume y₁ y₂ :=
            (hcont.comp (by fun_prop) fun y hy ↦ by
              rw [Set.uIcc_of_le hy12] at hy
              simp only [Complex.mem_reProdIm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
                Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
                sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
              exact ⟨⟨hax, hxb⟩, ⟨hcy₁.trans hy.1, hy.2.trans hy₂d⟩⟩).intervalIntegrable
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint.mono_set fun y hy ↦ by
              rw [Set.uIcc_of_le h01.le] at hy; rw [Set.uIcc_of_le hy12]
              exact ⟨hy.1, hy.2.trans h20.le⟩)
            (hint.mono_set fun y hy ↦ by
              rw [Set.uIcc_of_le h20.le] at hy; rw [Set.uIcc_of_le hy12]
              exact ⟨h01.le.trans hy.1, hy.2⟩)
        rw [← hsplit x₁ hax₁ (hx12.trans hx₂b), ← hsplit x₂ (hax₁.trans hx12) hx₂b,
          smul_add, smul_add]
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at hb1 hb2
        linear_combination hb1 + hb2
  refine (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU_open).mp
    ⟨fun z w hzw ↦ ?_, hcont.mono hU_sub⟩
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  have hz_mem : z ∈ U := hzw ⟨Set.left_mem_uIcc, Set.left_mem_uIcc⟩
  have hw_mem : w ∈ U := hzw ⟨Set.right_mem_uIcc, Set.right_mem_uIcc⟩
  exact hrect_zero z.re w.re z.im w.im (hU_sub hz_mem).1 (hU_sub hw_mem).1
    (hU_sub hz_mem).2 (hU_sub hw_mem).2

end AnalyticContinuation

end Papers.arxiv_2501_11367
