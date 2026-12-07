module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   regulation in a periodic environment: insights from a simple model", arXiv:2502.06267 (v2),
   https://arxiv.org/abs/2502.06267v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2502_06267.ExplicitFormula

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.EReal.Operations
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Positive-Regime Effort Density and Threshold Effort $\bar\eta_m$

This module defines the explicit positive-regime effort rate $\hat\eta(t)$,
the differentiability locus of $\ln(c / w)$, and the extended-real and real threshold efforts
$\bar\eta_m$ for Gavish and Katriel, *"Optimal regulation in a periodic
environment: insights from a simple model"* (`arXiv:2502.06267v2`, §§3.2 and 4.6) under standard
Lean axioms.

## Main declarations

- `hatEta`, `hatEta_periodic`, `hatEta_intervalIntegrable`, `integral_hatEta_period`: explicit
  positive-regime effort rate $\hat\eta(t)$, its periodicity, integrability, and period mean.
- `thresholdQuotient`, `logRatioDiffSet`, `etaBarThreshold`, `etaBarThresholdReal`: extended-real
  and real threshold effort $\bar\eta_m$ guarded over differentiability
  points of $\ln(c / w)$, with `BddAbove` under `ContDiff ℝ 1`.
- `hatEta_pos_on_logRatioDiffSet_of_gt_etaBarThreshold`,
  `hatEta_ae_pos_of_pos_on_logRatioDiffSet`,
  `exists_mem_logRatioDiffSet_hatEta_neg_of_lt_etaBarThreshold`: positivity above $\bar\eta_m$ and
  negativity witnesses below $\bar\eta_m$.

## Source correspondence

- `PeriodicControl_preprint.tex`, §3.2:
  `hatEta`, `thresholdQuotient`, `logRatioDiffSet`, `etaBarThreshold`, `etaBarThresholdReal`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### Positive-regime effort density $\hat\eta$ and threshold $\bar\eta_m$ -/

/-- Explicit positive-regime effort rate $\hat\eta(t)$ for full active support. -/
def hatEta (T δ ηBar : ℝ) (c w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
      Real.sqrt (w t * c t) -
    (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t - δ

lemma hatEta_def (T δ ηBar : ℝ) (c w : ℝ → ℝ) :
    hatEta T δ ηBar c w = fun t ↦
      ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
          Real.sqrt (w t * c t) -
        (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t - δ := by rfl

@[simp]
lemma hatEta_apply (T δ ηBar : ℝ) (c w : ℝ → ℝ) (t : ℝ) :
    hatEta T δ ηBar c w t =
      ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
          Real.sqrt (w t * c t) -
        (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t - δ := by rfl

lemma IsRegularData.integral_sqrt_pos {T : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) : 0 < ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s) :=
  intervalIntegral.integral_pos hr.period_pos
    (Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)).continuousOn
    (fun _ _ ↦ Real.sqrt_nonneg _)
    ⟨0, ⟨le_rfl, hr.period_pos.le⟩, Real.sqrt_pos.mpr (mul_pos (hr.w_pos 0) (hr.c_pos 0))⟩

lemma IsRegularData.log_costRatio_periodic {T : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) : Periodic (fun s ↦ Real.log (c s / w s)) T := fun s ↦ by
  simp only [hr.c_periodic s, hr.w_periodic s]

lemma IsRegularData.deriv_log_costRatio_intervalIntegrable {T : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (a b : ℝ) :
    IntervalIntegrable (deriv (fun s ↦ Real.log (c s / w s))) volume a b :=
  hr.log_costRatio_periodic.deriv.intervalIntegrable₀ hr.period_pos.ne'
    (hr.ac_log_costRatio 0 T).intervalIntegrable_deriv a b

/-- Periodicity of `hatEta` under `IsRegularData`. -/
lemma hatEta_periodic {T : ℝ} (δ ηBar : ℝ) {c w : ℝ → ℝ} (hr : IsRegularData T c w) :
    Periodic (hatEta T δ ηBar c w) T := fun t ↦ by
  simp only [hatEta_apply, hr.w_periodic t, hr.c_periodic t, hr.log_costRatio_periodic.deriv t]

/-- Interval integrability of `hatEta` on every closed interval under `IsRegularData`. -/
lemma hatEta_intervalIntegrable {T : ℝ} (δ ηBar : ℝ) {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (a b : ℝ) :
    IntervalIntegrable (hatEta T δ ηBar c w) volume a b :=
  ((((Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)).intervalIntegrable a
    b).const_mul _).sub ((hr.deriv_log_costRatio_intervalIntegrable a b).const_mul
    (1 / 2 : ℝ))).sub intervalIntegrable_const

/-- The integral of `hatEta` over one full period `[0, T]` equals `T * ηBar`. -/
theorem integral_hatEta_period {T : ℝ} (δ ηBar : ℝ) {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) :
    ∫ t in (0 : ℝ)..T, hatEta T δ ηBar c w t = T * ηBar := by
  have hT := hr.period_pos; have hI := hr.integral_sqrt_pos
  have h1 : IntervalIntegrable (fun t ↦
      ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
        Real.sqrt (w t * c t)) volume 0 T :=
    ((Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)).intervalIntegrable 0
      T).const_mul _
  have h2 := (hr.deriv_log_costRatio_intervalIntegrable 0 T).const_mul (1 / 2 : ℝ)
  rw [hatEta_def, intervalIntegral.integral_sub (h1.sub h2) intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hr.integral_deriv_log_costRatio_period_eq_zero,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hT.ne', hI.ne']; ring

/-- Quotient inside the threshold supremum defining $\bar\eta_m$. -/
def thresholdQuotient (δ : ℝ) (c w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.sqrt (w t * c t)) * (δ + (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t)

lemma thresholdQuotient_def (δ : ℝ) (c w : ℝ → ℝ) :
    thresholdQuotient δ c w = fun t ↦
      (1 / Real.sqrt (w t * c t)) *
        (δ + (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t) := by rfl

@[simp]
lemma thresholdQuotient_apply (δ : ℝ) (c w : ℝ → ℝ) (t : ℝ) :
    thresholdQuotient δ c w t =
      (1 / Real.sqrt (w t * c t)) *
        (δ + (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t) := by rfl

/-- Differentiability locus of $\ln(c / w)$ within one half-open period $[0, T)$. -/
def logRatioDiffSet (T : ℝ) (c w : ℝ → ℝ) : Set ℝ :=
  {t ∈ Ico 0 T | DifferentiableAt ℝ (fun s ↦ Real.log (c s / w s)) t}

lemma logRatioDiffSet_def (T : ℝ) (c w : ℝ → ℝ) :
    logRatioDiffSet T c w =
      {t ∈ Ico 0 T | DifferentiableAt ℝ (fun s ↦ Real.log (c s / w s)) t} := by rfl

@[simp]
lemma mem_logRatioDiffSet_iff (T : ℝ) (c w : ℝ → ℝ) (t : ℝ) :
    t ∈ logRatioDiffSet T c w ↔
      t ∈ Ico 0 T ∧ DifferentiableAt ℝ (fun s ↦ Real.log (c s / w s)) t := Iff.rfl

/-- Under `IsRegularData`, `logRatioDiffSet T c w` is nonempty. -/
lemma IsRegularData.logRatioDiffSet_nonempty {T : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) : (logRatioDiffSet T c w).Nonempty := by
  obtain ⟨S, hS_count, hS_c, hS_w⟩ := hr.exists_countable_diff
  by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
  have hsub : Ico 0 T ⊆ S := fun t ht ↦ by
    by_contra htS
    have hdiff : DifferentiableAt ℝ (fun s ↦ Real.log (c s / w s)) t :=
      ((hS_c t htS).div (hS_w t htS) (hr.w_pos t).ne').log
        (div_pos (hr.c_pos t) (hr.w_pos t)).ne'
    have hmem : t ∈ logRatioDiffSet T c w := ⟨ht, hdiff⟩
    rwa [hemp] at hmem
  have hvol0 := measure_mono_null hsub (hS_count.measure_zero volume)
  rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_eq_zero] at hvol0; linarith [hr.period_pos]

/-- When `c` and `w` are everywhere differentiable and strictly positive, `logRatioDiffSet`
equals `[0, T)`. -/
lemma logRatioDiffSet_eq_Ico_of_differentiable (T : ℝ) {c w : ℝ → ℝ}
    (hc : Differentiable ℝ c) (hw : Differentiable ℝ w)
    (hc_pos : ∀ t, 0 < c t) (hw_pos : ∀ t, 0 < w t) :
    logRatioDiffSet T c w = Ico 0 T := by
  ext t; simp only [mem_logRatioDiffSet_iff, and_iff_left_iff_imp]
  exact fun _ ↦ ((hc t).div (hw t) (hw_pos t).ne').log (div_pos (hc_pos t) (hw_pos t)).ne'

/-- Extended-real effort threshold $\bar\eta_m$, taking the supremum over
`logRatioDiffSet T c w`. -/
def etaBarThreshold (T δ : ℝ) (c w : ℝ → ℝ) : EReal :=
  (((1 / T) * ∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t) : ℝ) : EReal) *
      sSup ((fun t ↦ ((thresholdQuotient δ c w t : ℝ) : EReal)) '' logRatioDiffSet T c w) -
    (δ : EReal)

lemma etaBarThreshold_def (T δ : ℝ) (c w : ℝ → ℝ) :
    etaBarThreshold T δ c w =
      (((1 / T) * ∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t) : ℝ) : EReal) *
          sSup ((fun t ↦ ((thresholdQuotient δ c w t : ℝ) : EReal)) '' logRatioDiffSet T c w) -
        (δ : EReal) := by rfl

/-- Under `IsRegularData`, `etaBarThreshold` is never `⊥`. -/
lemma etaBarThreshold_ne_bot {T : ℝ} (δ : ℝ) {c w : ℝ → ℝ} (hr : IsRegularData T c w) :
    etaBarThreshold T δ c w ≠ ⊥ := by
  obtain ⟨t₀, ht₀⟩ := hr.logRatioDiffSet_nonempty
  have hS_ne : sSup ((fun t ↦ ((thresholdQuotient δ c w t : ℝ) : EReal)) ''
      logRatioDiffSet T c w) ≠ ⊥ :=
    ne_bot_of_gt ((EReal.bot_lt_coe _).trans_le (le_sSup ⟨t₀, ht₀, rfl⟩))
  have havg : 0 < (1 / T) * ∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t) :=
    mul_pos (one_div_pos.mpr hr.period_pos) hr.integral_sqrt_pos
  rw [etaBarThreshold_def, sub_eq_add_neg, EReal.add_ne_bot_iff]
  exact ⟨EReal.mul_ne_bot _ _ |>.mpr ⟨Or.inl (EReal.coe_ne_bot _), Or.inr hS_ne,
    Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.mpr havg.le)⟩,
    by simp [← EReal.coe_neg]⟩

/-- Real-valued threshold $\bar\eta_m$ when `thresholdQuotient δ c w '' logRatioDiffSet T c w` is
bounded above. -/
def etaBarThresholdReal (T δ : ℝ) (c w : ℝ → ℝ) : ℝ :=
  ((1 / T) * ∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)) *
      sSup (thresholdQuotient δ c w '' logRatioDiffSet T c w) - δ

lemma etaBarThresholdReal_def (T δ : ℝ) (c w : ℝ → ℝ) :
    etaBarThresholdReal T δ c w =
      ((1 / T) * ∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)) *
          sSup (thresholdQuotient δ c w '' logRatioDiffSet T c w) - δ := by rfl

/-- When `thresholdQuotient δ c w '' logRatioDiffSet T c w` is bounded above, `etaBarThreshold`
coincides with the coercion of `etaBarThresholdReal`. -/
lemma etaBarThreshold_eq_coe {T : ℝ} (δ : ℝ) {c w : ℝ → ℝ} (hr : IsRegularData T c w)
    (hbdd : BddAbove (thresholdQuotient δ c w '' logRatioDiffSet T c w)) :
    etaBarThreshold T δ c w = (etaBarThresholdReal T δ c w : EReal) := by
  let S : Set ℝ := thresholdQuotient δ c w '' logRatioDiffSet T c w
  obtain ⟨t₀, ht₀⟩ := hr.logRatioDiffSet_nonempty
  have hS_ne : S.Nonempty := ⟨thresholdQuotient δ c w t₀, mem_image_of_mem _ ht₀⟩
  have hsup_eq : sSup ((fun t ↦ ((thresholdQuotient δ c w t : ℝ) : EReal)) ''
      logRatioDiffSet T c w) = ((sSup S : ℝ) : EReal) := by
    have himg : (fun t ↦ ((thresholdQuotient δ c w t : ℝ) : EReal)) '' logRatioDiffSet T c w =
        Real.toEReal '' S := by ext y; simp only [S, mem_image, exists_exists_and_eq_and]
    rw [himg]
    have hSE_bot : sSup (Real.toEReal '' S) ≠ ⊥ := ne_bot_of_gt
      ((EReal.bot_lt_coe _).trans_le (le_sSup (mem_image_of_mem _ hS_ne.some_mem)))
    have hSE_top : sSup (Real.toEReal '' S) ≠ ⊤ := by
      obtain ⟨B, hB⟩ := hbdd
      exact ne_top_of_le_ne_top (EReal.coe_ne_top B)
        (sSup_le fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ EReal.coe_le_coe_iff.mpr (hB hx))
    lift sSup (Real.toEReal '' S) to ℝ using ⟨hSE_top, hSE_bot⟩ with r hr_eq
    rw [show r = sSup S from le_antisymm
      (by rw [← EReal.coe_le_coe_iff, hr_eq]
          exact sSup_le fun _ ⟨x, hx, hxe⟩ ↦ hxe ▸ EReal.coe_le_coe_iff.mpr (le_csSup hbdd hx))
      (csSup_le hS_ne fun x hx ↦
        EReal.coe_le_coe_iff.mp (hr_eq ▸ le_sSup (mem_image_of_mem _ hx)))]
  rw [etaBarThreshold_def, hsup_eq, etaBarThresholdReal_def, EReal.coe_sub, EReal.coe_mul]; rfl

/-- When `c` and `w` are continuously differentiable, `thresholdQuotient δ c w` is continuous
and bounded above on `logRatioDiffSet T c w`. -/
lemma bddAbove_thresholdQuotient_of_contDiff {T : ℝ} (δ : ℝ) {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hc : ContDiff ℝ 1 c) (hw : ContDiff ℝ 1 w) :
    BddAbove (thresholdQuotient δ c w '' logRatioDiffSet T c w) := by
  have hderiv_cont := ((hc.div hw fun s ↦ (hr.w_pos s).ne').log fun s ↦
    (div_pos (hr.c_pos s) (hr.w_pos s)).ne').continuous_deriv le_rfl
  have hsqrt_cont : Continuous (fun t ↦ 1 / Real.sqrt (w t * c t)) :=
    continuous_const.div (Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c))
      fun t ↦ (Real.sqrt_pos.mpr (mul_pos (hr.w_pos t) (hr.c_pos t))).ne'
  have hcont : Continuous (thresholdQuotient δ c w) := by
    rw [thresholdQuotient_def]
    exact hsqrt_cont.mul (continuous_const.add (continuous_const.mul hderiv_cont))
  exact (isCompact_Icc.image hcont).bddAbove.mono
    (image_mono fun _ ht ↦ Ico_subset_Icc_self ht.1)

/-- Under everywhere differentiability and positivity of `c, w`, `etaBarThresholdReal` reduces
to the supremum over `[0, T)`. -/
lemma etaBarThresholdReal_eq_sSup_Ico (T δ : ℝ) {c w : ℝ → ℝ}
    (hc : Differentiable ℝ c) (hw : Differentiable ℝ w)
    (hc_pos : ∀ t, 0 < c t) (hw_pos : ∀ t, 0 < w t) :
    etaBarThresholdReal T δ c w =
      ((1 / T) * ∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)) *
          sSup (thresholdQuotient δ c w '' Ico 0 T) - δ := by
  rw [etaBarThresholdReal_def, logRatioDiffSet_eq_Ico_of_differentiable T hc hw hc_pos hw_pos]

private lemma hatEta_eq_sqrt_mul_sub_thresholdQuotient {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (t : ℝ) :
    hatEta T δ ηBar c w t = Real.sqrt (w t * c t) *
      ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) -
        thresholdQuotient δ c w t) := by
  have hwc := Real.sqrt_pos.mpr (mul_pos (hr.w_pos t) (hr.c_pos t))
  rw [hatEta_apply, thresholdQuotient_apply]; field_simp [hwc.ne']; ring

/-- Above `etaBarThreshold`, `hatEta` is strictly positive on every point of `logRatioDiffSet`. -/
lemma hatEta_pos_on_logRatioDiffSet_of_gt_etaBarThreshold {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hgt : etaBarThreshold T δ c w < (ηBar : EReal)) :
    ∀ t ∈ logRatioDiffSet T c w, 0 < hatEta T δ ηBar c w t := fun t ht ↦ by
  have hI_avg : 0 < (1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s) :=
    mul_pos (one_div_pos.mpr hr.period_pos) hr.integral_sqrt_pos
  have hle_mul := mul_le_mul_of_nonneg_left
    (le_sSup (mem_image_of_mem (fun s ↦ ((thresholdQuotient δ c w s : ℝ) : EReal)) ht))
    (EReal.coe_nonneg.mpr hI_avg.le)
  have hle_thr : ((((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) *
        thresholdQuotient δ c w t - δ : ℝ) : EReal) ≤ etaBarThreshold T δ c w := by
    rw [etaBarThreshold_def, EReal.coe_sub, EReal.coe_mul]; exact EReal.sub_le_sub hle_mul le_rfl
  have hlt_real := EReal.coe_lt_coe_iff.mp (hle_thr.trans_lt hgt)
  rw [hatEta_eq_sqrt_mul_sub_thresholdQuotient hr t]
  refine mul_pos (Real.sqrt_pos.mpr (mul_pos (hr.w_pos t) (hr.c_pos t))) ?_
  rw [sub_pos, lt_div_iff₀ hI_avg]; linarith

/-- Positivity of `hatEta` on `logRatioDiffSet` propagates almost everywhere on `ℝ` by
periodicity. -/
lemma hatEta_ae_pos_of_pos_on_logRatioDiffSet {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w)
    (hpos : ∀ t ∈ logRatioDiffSet T c w, 0 < hatEta T δ ηBar c w t) :
    ∀ᵐ t ∂volume, 0 < hatEta T δ ηBar c w t := by
  obtain ⟨S, hS_count, hS_c, hS_w⟩ := hr.exists_countable_diff
  filter_upwards [hS_count.ae_notMem volume] with t htS
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hr.period_pos t 0
  have hdiff_t : DifferentiableAt ℝ (fun s ↦ Real.log (c s / w s)) t :=
    ((hS_c t htS).div (hS_w t htS) (hr.w_pos t).ne').log
      (div_pos (hr.c_pos t) (hr.w_pos t)).ne'
  have hcomp_d : DifferentiableAt ℝ
      (fun s ↦ Real.log (c (s - (k : ℝ) * T) / w (s - (k : ℝ) * T))) (t + (k : ℝ) * T) :=
    (by simpa only [add_sub_cancel_right] using hdiff_t :
      DifferentiableAt ℝ (fun s ↦ Real.log (c s / w s)) (t + (k : ℝ) * T - (k : ℝ) * T)).comp
      (t + (k : ℝ) * T) (differentiableAt_id.sub_const ((k : ℝ) * T))
  have hdiff_shift : DifferentiableAt ℝ (fun s ↦ Real.log (c s / w s)) (t + (k : ℝ) * T) :=
    hcomp_d.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simpa [sub_eq_add_neg, zsmul_eq_mul] using (hr.log_costRatio_periodic.zsmul (-k) s).symm)
  rw [← (by simpa [zsmul_eq_mul] using (hatEta_periodic δ ηBar hr).zsmul k t :
    hatEta T δ ηBar c w (t + (k : ℝ) * T) = hatEta T δ ηBar c w t)]
  exact hpos (t + (k : ℝ) * T) ⟨by simpa [zsmul_eq_mul] using hk.1, hdiff_shift⟩

/-- Below `etaBarThreshold`, there exists a point in `logRatioDiffSet` where `hatEta < 0`. -/
lemma exists_mem_logRatioDiffSet_hatEta_neg_of_lt_etaBarThreshold {T δ ηBar : ℝ}
    {c w : ℝ → ℝ} (hr : IsRegularData T c w) (hlt : (ηBar : EReal) < etaBarThreshold T δ c w) :
    ∃ t₀ ∈ logRatioDiffSet T c w, hatEta T δ ηBar c w t₀ < 0 := by
  have hI_avg : 0 < (1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s) :=
    mul_pos (one_div_pos.mpr hr.period_pos) hr.integral_sqrt_pos
  let S_E := sSup ((fun t ↦ ((thresholdQuotient δ c w t : ℝ) : EReal)) '' logRatioDiffSet T c w)
  have hlt2 : ((ηBar + δ : ℝ) : EReal) <
      (((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s) : ℝ) : EReal) * S_E := by
    rw [EReal.coe_add]
    exact (EReal.lt_sub_iff_add_lt (Or.inl (EReal.coe_ne_bot δ))
      (Or.inl (EReal.coe_ne_top δ))).mp hlt
  have hlt3 : (((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) : ℝ) : EReal) <
      S_E := by
    cases hS : S_E with
    | bot => rw [hS, EReal.coe_mul_bot_of_pos hI_avg] at hlt2; exact absurd hlt2 not_lt_bot
    | top => exact EReal.coe_lt_top _
    | coe s =>
      rw [hS, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hlt2
      rw [EReal.coe_lt_coe_iff, div_lt_iff₀ hI_avg]; linarith
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hy⟩ := lt_sSup_iff.mp hlt3
  refine ⟨t₀, ht₀, ?_⟩; rw [hatEta_eq_sqrt_mul_sub_thresholdQuotient hr t₀]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (mul_pos (hr.w_pos t₀) (hr.c_pos t₀)))
    (sub_neg.mpr (EReal.coe_lt_coe_iff.mp hy))

end Papers.arxiv_2502_06267
