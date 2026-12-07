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
public import Papers.arxiv_2502_06267.PositiveThreshold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Positive Optimizer Characterization

This module formalizes the necessary and sufficient conditions for an everywhere-positive optimal
effort profile and the main threshold theorem
`\label{th:pos}` for Gavish and Katriel, *"Optimal regulation in a periodic environment: insights
from a simple model"* (`arXiv:2502.06267v2`, §§3.2 and 4.6) under standard Lean axioms.

## Main declarations

- `optControl_eq_of_activeSupport_eq_univ`: reduction of `mainLambda`, `etaOpt`, `optControl`,
  `stateOp`, and `costFunctional` when $\Omega(\alpha_{\mathrm{opt}}) = \mathbb{R}$.
- `optControl_deriv_ae_eq_hatEta_of_ae_pos`: necessity of $\eta_{\mathrm{opt}} = \hat\eta$
  when $\alpha_{\mathrm{opt}}'(t) > 0$ a.e..
- `hatAlpha`, `firstOrderH_hatAlpha_eq_zero`, `firstOrderPsi_hatAlpha_eq_zero`,
  `optControl_eq_hatAlpha_of_hatEta_ae_nonneg`, `optControl_deriv_ae_eq_hatEta_of_hatEta_ae_pos`:
  analytical sufficiency when $\hat\eta \ge 0$ a.e..
- `optControl_of_gt_etaBarThreshold`, `optControl_of_gt_etaBarThresholdReal`,
  `activeSupport_measure_pos`, `activeSupport_ne_univ_of_lt_etaBarThreshold`,
  `optControl_of_lt_etaBarThreshold`: positive-optimizer theorem and the
  holiday complement below threshold.

## Source correspondence

- `PeriodicControl_preprint.tex`, §3.2 (`\label{th:pos}`, `\label{eq:in1}`–`\label{eq:optval}`):
  `optControl_of_gt_etaBarThreshold`, `optControl_of_gt_etaBarThresholdReal`,
  `activeSupport_measure_pos`, `activeSupport_ne_univ_of_lt_etaBarThreshold`,
  `optControl_of_lt_etaBarThreshold`.
- `PeriodicControl_preprint.tex`, §4.6:
  `optControl_deriv_ae_eq_hatEta_of_ae_pos`, `hatAlpha`, `firstOrderH_hatAlpha_eq_zero`,
  `firstOrderPsi_hatAlpha_eq_zero`, `optControl_eq_hatAlpha_of_hatEta_ae_nonneg`,
  `optControl_deriv_ae_eq_hatEta_of_hatEta_ae_pos`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### Necessary and sufficient conditions for an everywhere-positive optimizer -/

private abbrev PositiveRegimeForm (T δ ηBar : ℝ) (c w : ℝ → ℝ)
    (α_opt : PeriodicStieltjes T) : Prop :=
  (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s) ∧
    (∀ t : ℝ, stateOp T δ ηBar c α_opt t =
      (1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) *
        Real.sqrt (c t / w t)) ∧
    costFunctional T δ ηBar c w α_opt =
      (1 / (ηBar + δ)) * (1 / T) * (∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) ^ 2

private lemma positiveRegimeCore_of_activeSupport_eq_univ {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (huniv : (optControl T δ ηBar c w hr.toIsExistenceData hδ hη).activeSupport = univ) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    mainLambda T δ ηBar c w hr hδ hη =
        (1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) ∧
      etaOpt T δ ηBar c w hr hδ hη = hatEta T δ ηBar c w ∧
      deriv α_opt =ᵐ[volume] hatEta T δ ηBar c w ∧
      PositiveRegimeForm T δ ηBar c w α_opt := by
  have hT := hr.period_pos; have hI := hr.integral_sqrt_pos
  have hηδ : 0 < ηBar + δ := add_pos hη hδ
  let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
  have hlam : mainLambda T δ ηBar c w hr hδ hη =
      (1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) := by
    rw [mainLambda_def]; dsimp only
    rw [huniv, univ_inter, univ_inter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hT.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le,
      hr.integral_deriv_log_costRatio_period_eq_zero, mul_zero, add_zero]
    field_simp [hT.ne', hηδ.ne']
  have h_inv : 1 / ((1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) =
      (ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) := by
    field_simp [hT.ne', hηδ.ne', hI.ne']
  have heta : etaOpt T δ ηBar c w hr hδ hη = hatEta T δ ηBar c w := by
    ext t; rw [etaOpt_apply, huniv, indicator_univ, etaStar_apply, hlam, hatEta_apply, h_inv]
  obtain ⟨_, h_int, h_ae, h_st⟩ := optControl_continuous_characterization hr hδ hη
  have hS : ∀ t : ℝ, stateOp T δ ηBar c α_opt t =
      (1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) *
        Real.sqrt (c t / w t) := fun t ↦ by rw [h_st t (huniv ▸ mem_univ t), hlam]
  have hcost : costFunctional T δ ηBar c w α_opt =
      (1 / (ηBar + δ)) * (1 / T) * (∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) ^ 2 := by
    rw [costFunctional_def]; simp_rw [hS]
    have hprod : ∀ t : ℝ, w t * (((1 / (ηBar + δ)) *
          ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) * Real.sqrt (c t / w t)) =
        ((1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
          Real.sqrt (w t * c t) := fun t ↦ by
      have hw_pos := hr.w_pos t; have hc_pos := hr.c_pos t
      have hsq : (w t * Real.sqrt (c t / w t)) ^ 2 = (Real.sqrt (w t * c t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_pos hc_pos hw_pos).le,
          Real.sq_sqrt (mul_pos hw_pos hc_pos).le]; field_simp [hw_pos.ne']
      linear_combination ((1 / (ηBar + δ)) *
        ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
        ((sq_eq_sq₀ (mul_nonneg hw_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hsq)
    simp_rw [hprod, intervalIntegral.integral_const_mul]; ring
  exact ⟨hlam, heta, by simpa only [heta] using h_ae,
    fun t ↦ by simpa only [heta] using h_int t, hS, hcost⟩

/-- When the active support of `optControl` equals `univ`, the multiplier `mainLambda`, active
density `etaOpt`, effort profile `optControl`, state `stateOp`, and cost `costFunctional` all
reduce to their explicit positive-regime closed forms. -/
theorem optControl_eq_of_activeSupport_eq_univ {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (huniv : (optControl T δ ηBar c w hr.toIsExistenceData hδ hη).activeSupport = univ) :
    (let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    mainLambda T δ ηBar c w hr hδ hη =
        (1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) ∧
      etaOpt T δ ηBar c w hr hδ hη = hatEta T δ ηBar c w ∧
      deriv α_opt =ᵐ[volume] hatEta T δ ηBar c w ∧
      (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s) ∧
      (∀ t : ℝ, stateOp T δ ηBar c α_opt t =
        (1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) *
          Real.sqrt (c t / w t)) ∧
      costFunctional T δ ηBar c w α_opt =
        (1 / (ηBar + δ)) * (1 / T) * (∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) ^ 2) :=
  positiveRegimeCore_of_activeSupport_eq_univ hr hδ hη huniv

/-- Necessary condition: under `IsRegularData`, if `deriv α_opt > 0` almost
everywhere, then `α_opt.activeSupport = univ`, `deriv α_opt =ᵐ hatEta`, and `α_opt` is the
integral of `hatEta`. -/
theorem optControl_deriv_ae_eq_hatEta_of_ae_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hpos : ∀ᵐ t ∂volume,
      0 < deriv (optControl T δ ηBar c w hr.toIsExistenceData hδ hη) t) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    α_opt.activeSupport = univ ∧
      deriv α_opt =ᵐ[volume] hatEta T δ ηBar c w ∧
      (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s) := by
  let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
  have huniv : α_opt.activeSupport = univ := eq_univ_iff_forall.mpr fun t ↦ by
    by_contra ht_not
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp α_opt.isClosed_activeSupport.isOpen_compl t ht_not
    have hvol_pos : 0 < volume (Metric.ball t ε) := by
      rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by linarith)
    exact hvol_pos.ne' (measure_mono_null (fun s hs ↦ by
      have h0 := (α_opt.hasDerivAt_zero_of_notMem_activeSupport (hball hs)).deriv
      change ¬0 < deriv α_opt s; linarith) (ae_iff.mp hpos))
  obtain ⟨_, _, h_ae, h_int, _⟩ := positiveRegimeCore_of_activeSupport_eq_univ hr hδ hη huniv
  exact ⟨huniv, h_ae, h_int⟩

/-- Candidate positive cumulative effort profile $\hat\alpha(t) = \int_0^t \hat\eta(s)\,ds$
when $\hat\eta \ge 0$ a.e. -/
def hatAlpha (T δ ηBar : ℝ) (c w : ℝ → ℝ) (hr : IsRegularData T c w)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) : PeriodicStieltjes T :=
  PeriodicStieltjes.effortFromDensity hr.period_pos (hatEta T δ ηBar c w)
    (hatEta_periodic δ ηBar hr) hnn (hatEta_intervalIntegrable δ ηBar hr 0 T)

lemma hatAlpha_def (T δ ηBar : ℝ) (c w : ℝ → ℝ) (hr : IsRegularData T c w)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) :
    hatAlpha T δ ηBar c w hr hnn =
      PeriodicStieltjes.effortFromDensity hr.period_pos (hatEta T δ ηBar c w)
        (hatEta_periodic δ ηBar hr) hnn (hatEta_intervalIntegrable δ ηBar hr 0 T) := by rfl

@[simp]
lemma hatAlpha_apply (T δ ηBar : ℝ) (c w : ℝ → ℝ) (hr : IsRegularData T c w)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) (t : ℝ) :
    hatAlpha T δ ηBar c w hr hnn t = ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s :=
  PeriodicStieltjes.effortFromDensity_apply hr.period_pos (hatEta T δ ηBar c w)
    (hatEta_periodic δ ηBar hr) hnn (hatEta_intervalIntegrable δ ηBar hr 0 T) t

lemma hatAlpha_apply_period (T δ ηBar : ℝ) (c w : ℝ → ℝ) (hr : IsRegularData T c w)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) :
    hatAlpha T δ ηBar c w hr hnn T = T * ηBar := by
  rw [hatAlpha_apply, integral_hatEta_period δ ηBar hr]

private lemma log_costRatio_sub_eq {T : ℝ} {c w : ℝ → ℝ} (hr : IsRegularData T c w) (t : ℝ) :
    -(1 / 2 : ℝ) * (Real.log (c t / w t) - Real.log (c 0 / w 0)) =
      (1 / 2 : ℝ) * Real.log ((c 0 * w t) / (w 0 * c t)) := by
  have hdiv : (c 0 / w 0) / (c t / w t) = (c 0 * w t) / (w 0 * c t) := by
    field_simp [(hr.w_pos 0).ne', (hr.c_pos t).ne', (hr.w_pos t).ne']
  rw [show -(1 / 2 : ℝ) * (Real.log (c t / w t) - Real.log (c 0 / w 0)) =
      (1 / 2 : ℝ) * (Real.log (c 0 / w 0) - Real.log (c t / w t)) by ring,
    ← Real.log_div (div_pos (hr.c_pos 0) (hr.w_pos 0)).ne'
      (div_pos (hr.c_pos t) (hr.w_pos t)).ne', hdiv]

private lemma integral_hatEta_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s =
      ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
          (∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)) +
        (1 / 2 : ℝ) * Real.log ((c 0 * w t) / (w 0 * c t)) - δ * t := by
  have h1 : IntervalIntegrable (fun s ↦
      ((ηBar + δ) / ((1 / T) * ∫ r in (0 : ℝ)..T, Real.sqrt (w r * c r))) *
        Real.sqrt (w s * c s)) volume 0 t :=
    ((Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)).intervalIntegrable 0
      t).const_mul _
  have h2 := (hr.deriv_log_costRatio_intervalIntegrable 0 t).const_mul (1 / 2 : ℝ)
  rw [hatEta_def, intervalIntegral.integral_sub (h1.sub h2) intervalIntegrable_const,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, (hr.ac_log_costRatio 0 t).integral_deriv_eq_sub,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t δ]
  linarith [log_costRatio_sub_eq hr t]

/-- Explicit closed form for `hatAlpha t` integrating the logarithmic derivative by absolute
continuity of $\ln(c / w)$. -/
theorem hatAlpha_apply_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ} (hr : IsRegularData T c w)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) (t : ℝ) :
    hatAlpha T δ ηBar c w hr hnn t =
      ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
          (∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)) +
        (1 / 2 : ℝ) * Real.log ((c 0 * w t) / (w 0 * c t)) - δ * t := by
  rw [hatAlpha_apply, integral_hatEta_eq hr t]

private lemma exp_half_log_eq_sqrt {x : ℝ} (hx : 0 < x) :
    Real.exp ((1 / 2 : ℝ) * Real.log x) = Real.sqrt x :=
  (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg x)).mp <| by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * ((1 / 2 : ℝ) * Real.log x) = Real.log x by ring,
      Real.exp_log hx, Real.sq_sqrt hx.le]

private lemma mul_sqrt_ratio_eq {a b u v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    u * Real.sqrt ((a * v) / (b * u)) = Real.sqrt (a / b) * Real.sqrt (v * u) :=
  (sq_eq_sq₀ (mul_nonneg hu.le (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp <| by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (div_pos ha hb).le,
      Real.sq_sqrt (mul_pos hv hu).le]; field_simp [hb.ne', hu.ne']

private lemma hatAlpha_exp_terms {T δ ηBar : ℝ} {c w : ℝ → ℝ} (hr : IsRegularData T c w)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) (r : ℝ) :
    let F : ℝ → ℝ := fun x ↦
      ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
        ∫ s in (0 : ℝ)..x, Real.sqrt (w s * c s)
    Real.exp (hatAlpha T δ ηBar c w hr hnn r + δ * r) =
        Real.sqrt ((c 0 * w r) / (w 0 * c r)) * Real.exp (F r) ∧
      Real.exp (-(hatAlpha T δ ηBar c w hr hnn r) - δ * r) =
        Real.sqrt ((w 0 * c r) / (c 0 * w r)) * Real.exp (-F r) ∧
      c r * Real.exp (hatAlpha T δ ηBar c w hr hnn r + δ * r) =
        Real.sqrt (c 0 / w 0) * (Real.sqrt (w r * c r) * Real.exp (F r)) ∧
      w r * Real.exp (-(hatAlpha T δ ηBar c w hr hnn r) - δ * r) =
        Real.sqrt (w 0 / c 0) * (Real.sqrt (w r * c r) * Real.exp (-F r)) := by
  intro F
  have hp1 : 0 < (c 0 * w r) / (w 0 * c r) :=
    div_pos (mul_pos (hr.c_pos 0) (hr.w_pos r)) (mul_pos (hr.w_pos 0) (hr.c_pos r))
  have hp2 : 0 < (w 0 * c r) / (c 0 * w r) :=
    div_pos (mul_pos (hr.w_pos 0) (hr.c_pos r)) (mul_pos (hr.c_pos 0) (hr.w_pos r))
  have hep : Real.exp (hatAlpha T δ ηBar c w hr hnn r + δ * r) =
      Real.sqrt ((c 0 * w r) / (w 0 * c r)) * Real.exp (F r) := by
    rw [show hatAlpha T δ ηBar c w hr hnn r + δ * r =
        F r + (1 / 2 : ℝ) * Real.log ((c 0 * w r) / (w 0 * c r)) from by
        dsimp only [F]; rw [hatAlpha_apply_eq hr hnn r]; ring,
      Real.exp_add, exp_half_log_eq_sqrt hp1]; ring
  have hen : Real.exp (-(hatAlpha T δ ηBar c w hr hnn r) - δ * r) =
      Real.sqrt ((w 0 * c r) / (c 0 * w r)) * Real.exp (-F r) := by
    have hln : -((1 / 2 : ℝ) * Real.log ((c 0 * w r) / (w 0 * c r))) =
        (1 / 2 : ℝ) * Real.log ((w 0 * c r) / (c 0 * w r)) := by
      rw [show -((1 / 2 : ℝ) * Real.log ((c 0 * w r) / (w 0 * c r))) =
          (1 / 2 : ℝ) * (-Real.log ((c 0 * w r) / (w 0 * c r))) by ring, ← Real.log_inv, inv_div]
    rw [show -(hatAlpha T δ ηBar c w hr hnn r) - δ * r =
        -F r + -((1 / 2 : ℝ) * Real.log ((c 0 * w r) / (w 0 * c r))) from by
        dsimp only [F]; rw [hatAlpha_apply_eq hr hnn r]; ring,
      hln, Real.exp_add, exp_half_log_eq_sqrt hp2]; ring
  refine ⟨hep, hen, ?_, ?_⟩
  · rw [hep, ← mul_assoc, mul_sqrt_ratio_eq (hr.c_pos 0) (hr.w_pos 0) (hr.c_pos r) (hr.w_pos r)]
    ring
  · rw [hen, ← mul_assoc, mul_sqrt_ratio_eq (hr.w_pos 0) (hr.c_pos 0) (hr.w_pos r) (hr.c_pos r),
      mul_comm (c r) (w r)]; ring

private lemma hasDerivAt_hatAlpha_F {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (r : ℝ) :
    let K := (ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))
    HasDerivAt (fun x ↦ K * ∫ s in (0 : ℝ)..x, Real.sqrt (w s * c s))
      (K * Real.sqrt (w r * c r)) r :=
  let hc := Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)
  (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt).const_mul _

/-- Explicit FTC evaluation of $\int_0^t c(r) e^{\hat\alpha(r) + \delta r}\,dr$. -/
theorem integral_c_exp_hatAlpha_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, c r * Real.exp (hatAlpha T δ ηBar c w hr hnn r + δ * r) =
      ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        Real.sqrt (c 0 / w 0) *
        (Real.exp (((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
          ∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)) - 1) := by
  have hT := hr.period_pos; have hI := hr.integral_sqrt_pos
  have hηδ : 0 < ηBar + δ := add_pos hη hδ
  let K := (ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))
  have hK_ne : K ≠ 0 := (div_pos hηδ (mul_pos (one_div_pos.mpr hT) hI)).ne'
  let F : ℝ → ℝ := fun r ↦ K * ∫ s in (0 : ℝ)..r, Real.sqrt (w s * c s)
  have hG : ∀ r ∈ uIcc 0 t, HasDerivAt (fun x ↦ (1 / K) * Real.sqrt (c 0 / w 0) * Real.exp (F x))
      (c r * Real.exp (hatAlpha T δ ηBar c w hr hnn r + δ * r)) r := fun r _ ↦ by
    refine (((hasDerivAt_hatAlpha_F hr r).exp.const_mul
      ((1 / K) * Real.sqrt (c 0 / w 0)))).congr_deriv ?_
    rw [(hatAlpha_exp_terms hr hnn r).2.2.1]; dsimp only [F, K]; field_simp [hK_ne]
  have hK_inv : 1 / K = ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) := by
    dsimp only [K]; field_simp [hT.ne', hI.ne', hηδ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (intervalIntegrable_mul_exp_of_monotone δ
    (hr.toIsExistenceData.c_intervalIntegrable 0 t) (hatAlpha T δ ηBar c w hr hnn).mono)]
  simp only [F, intervalIntegral.integral_same, mul_zero, Real.exp_zero]
  rw [hK_inv]; ring

/-- Explicit FTC evaluation of $\int_0^t w(r) e^{-\hat\alpha(r) - \delta r}\,dr$. -/
theorem integral_w_exp_neg_hatAlpha_eq {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, w r * Real.exp (-(hatAlpha T δ ηBar c w hr hnn r) - δ * r) =
      ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        Real.sqrt (w 0 / c 0) *
        (1 - Real.exp (-(((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
          ∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)))) := by
  have hT := hr.period_pos; have hI := hr.integral_sqrt_pos
  have hηδ : 0 < ηBar + δ := add_pos hη hδ
  let K := (ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))
  have hK_ne : K ≠ 0 := (div_pos hηδ (mul_pos (one_div_pos.mpr hT) hI)).ne'
  let F : ℝ → ℝ := fun r ↦ K * ∫ s in (0 : ℝ)..r, Real.sqrt (w s * c s)
  have hH : ∀ r ∈ uIcc 0 t,
      HasDerivAt (fun x ↦ -((1 / K) * Real.sqrt (w 0 / c 0) * Real.exp (-F x)))
        (w r * Real.exp (-(hatAlpha T δ ηBar c w hr hnn r) - δ * r)) r := fun r _ ↦ by
    refine ((((hasDerivAt_hatAlpha_F hr r).neg.exp.const_mul
      ((1 / K) * Real.sqrt (w 0 / c 0)))).neg).congr_deriv ?_
    rw [(hatAlpha_exp_terms hr hnn r).2.2.2]
    change -((1 / K) * Real.sqrt (w 0 / c 0) *
      (Real.exp (-F r) * -(K * Real.sqrt (w r * c r)))) = _
    calc _ = ((1 / K) * K) *
          (Real.sqrt (w 0 / c 0) * (Real.sqrt (w r * c r) * Real.exp (-F r))) := by ring
      _ = _ := by rw [one_div_mul_cancel hK_ne, one_mul]
  have hK_inv : 1 / K = ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) := by
    dsimp only [K]; field_simp [hT.ne', hI.ne', hηδ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH
    (intervalIntegrable_mul_exp_neg_of_monotone δ (hr.toIsExistenceData.w_intervalIntegrable 0 t)
      (hatAlpha T δ ηBar c w hr hnn).mono)]
  simp only [F, intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero]
  rw [hK_inv]; ring

/-- Vanishing of the first-order switching function $h[\hat\alpha]$ everywhere on $\mathbb{R}$. -/
theorem firstOrderH_hatAlpha_eq_zero {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) (t : ℝ) :
    firstOrderH T δ ηBar c w (hatAlpha T δ ηBar c w hr hnn) t = 0 := by
  have hT := hr.period_pos; have hI := hr.integral_sqrt_pos; let α := hatAlpha T δ ηBar c w hr hnn
  let K := (ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))
  let F : ℝ → ℝ := fun r ↦ K * ∫ s in (0 : ℝ)..r, Real.sqrt (w s * c s)
  have hFT : F T = (ηBar + δ) * T := by dsimp only [F, K]; field_simp [hT.ne', hI.ne']
  let E : ℝ := Real.exp (-(ηBar + δ) * T)
  have hE_mul : E * Real.exp (F T) = 1 := by
    rw [hFT, ← Real.exp_add, show -(ηBar + δ) * T + (ηBar + δ) * T = 0 by ring, Real.exp_zero]
  have hE_div : 1 - E ≠ 0 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  have hE_neg : Real.exp (-F T) = E := by
    rw [hFT, show -((ηBar + δ) * T) = -(ηBar + δ) * T by ring]
  have hce := fun a b ↦ intervalIntegrable_mul_exp_of_monotone δ
    (hr.toIsExistenceData.c_intervalIntegrable a b) α.mono
  have hwe := fun a b ↦ intervalIntegrable_mul_exp_neg_of_monotone δ
    (hr.toIsExistenceData.w_intervalIntegrable a b) α.mono
  have hfwd : forwardStateInt T δ ηBar c α t =
      ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        Real.sqrt (c 0 / w 0) * (1 - E) * Real.exp (F t) := by
    rw [forwardStateInt_def, (intervalIntegral.integral_interval_sub_left (hce 0 T) (hce 0 t)).symm,
      integral_c_exp_hatAlpha_eq hr hδ hη hnn t, integral_c_exp_hatAlpha_eq hr hδ hη hnn T]
    change _ * (Real.exp (F t) - 1) +
      E * (_ * (Real.exp (F T) - 1) - _ * (Real.exp (F t) - 1)) = _
    linear_combination (((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
      Real.sqrt (c 0 / w 0)) * hE_mul
  have hbwd : backwardAdjointInt T δ ηBar w α t =
      ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        Real.sqrt (w 0 / c 0) * (1 - E) * Real.exp (-F t) := by
    rw [backwardAdjointInt_def,
      (intervalIntegral.integral_interval_sub_left (hwe 0 T) (hwe 0 t)).symm,
      integral_w_exp_neg_hatAlpha_eq hr hδ hη hnn t,
      integral_w_exp_neg_hatAlpha_eq hr hδ hη hnn T]
    change E * (_ * (1 - Real.exp (-F t))) +
      (_ * (1 - Real.exp (-F T)) - _ * (1 - Real.exp (-F t))) = _
    rw [hE_neg]; ring
  obtain ⟨hexp_pos, hexp_neg, _⟩ := hatAlpha_exp_terms hr hnn t
  have hF_cancel : Real.exp (-F t) * Real.exp (F t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsqrt_id : ∀ {a b u v : ℝ}, 0 < a → 0 < b → 0 < u → 0 < v →
      u * Real.sqrt ((a * v) / (b * u)) * Real.sqrt (b / a) = Real.sqrt (v * u) :=
    fun {a b u v} ha hb hu hv ↦ by
      rw [mul_sqrt_ratio_eq ha hb hu hv]
      have hmul : Real.sqrt (a / b) * Real.sqrt (b / a) = 1 := by
        rw [← Real.sqrt_mul (div_pos ha hb).le, div_mul_div_cancel₀ hb.ne', div_self ha.ne',
          Real.sqrt_one]
      linear_combination Real.sqrt (v * u) * hmul
  have hsqrt1 : w t * Real.sqrt ((w 0 * c t) / (c 0 * w t)) * Real.sqrt (c 0 / w 0) =
      Real.sqrt (w t * c t) := by
    simpa only [mul_comm (c t) (w t)] using
      hsqrt_id (hr.w_pos 0) (hr.c_pos 0) (hr.w_pos t) (hr.c_pos t)
  have hsqrt2 : c t * Real.sqrt ((c 0 * w t) / (w 0 * c t)) * Real.sqrt (w 0 / c 0) =
      Real.sqrt (w t * c t) := by
    simpa only [mul_comm (c t) (w t)] using
      hsqrt_id (hr.c_pos 0) (hr.w_pos 0) (hr.c_pos t) (hr.w_pos t)
  rw [firstOrderH_def, hfwd, hbwd, hexp_neg, hexp_pos]
  change w t * (Real.sqrt ((w 0 * c t) / (c 0 * w t)) * Real.exp (-F t)) / (1 - E) *
      (((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        Real.sqrt (c 0 / w 0) * (1 - E) * Real.exp (F t)) -
    c t * (Real.sqrt ((c 0 * w t) / (w 0 * c t)) * Real.exp (F t)) / (1 - E) *
      (((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        Real.sqrt (w 0 / c 0) * (1 - E) * Real.exp (-F t)) = 0
  have hterm : ∀ {X : ℝ}, X = Real.sqrt (w t * c t) →
      ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        ((1 - E) / (1 - E)) * (Real.exp (-F t) * Real.exp (F t)) * X =
      ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        Real.sqrt (w t * c t) := fun hX ↦ by
    rw [div_self hE_div, hF_cancel, hX, mul_one, mul_one]
  calc _ = ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        ((1 - E) / (1 - E)) * (Real.exp (-F t) * Real.exp (F t)) *
        (w t * Real.sqrt ((w 0 * c t) / (c 0 * w t)) * Real.sqrt (c 0 / w 0)) -
      ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) / (ηBar + δ) *
        ((1 - E) / (1 - E)) * (Real.exp (-F t) * Real.exp (F t)) *
        (c t * Real.sqrt ((c 0 * w t) / (w 0 * c t)) * Real.sqrt (w 0 / c 0)) := by ring
    _ = 0 := by rw [hterm hsqrt1, hterm hsqrt2, sub_self]

/-- Vanishing of the first-order potential $\psi[\hat\alpha]$ everywhere on $\mathbb{R}$. -/
theorem firstOrderPsi_hatAlpha_eq_zero {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) (t : ℝ) :
    firstOrderPsi T δ ηBar c w (hatAlpha T δ ηBar c w hr hnn) t = 0 := by
  rw [firstOrderPsi_def]
  simp only [firstOrderH_hatAlpha_eq_zero hr hδ hη hnn, intervalIntegral.integral_zero, neg_zero]

/-- When $\hat\eta \ge 0$ a.e., `hatAlpha` coincides with the unique optimizer `optControl`. -/
theorem optControl_eq_hatAlpha_of_hatEta_ae_nonneg {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hnn : ∀ᵐ t ∂volume, 0 ≤ hatEta T δ ηBar c w t) :
    optControl T δ ηBar c w hr.toIsExistenceData hδ hη = hatAlpha T δ ηBar c w hr hnn := by
  let α := hatAlpha T δ ηBar c w hr hnn
  have hmax0 : firstOrderPsiMax T δ ηBar c w α = 0 := by
    rw [firstOrderPsiMax_def]
    rw [show firstOrderPsi T δ ηBar c w α '' Icc 0 T = {0} from by
      ext y; simp only [mem_image, mem_Icc, mem_singleton_iff]
      exact ⟨by rintro ⟨t, _, rfl⟩; exact firstOrderPsi_hatAlpha_eq_zero hr hδ hη hnn t,
        fun hy ↦ ⟨0, ⟨le_rfl, hr.period_pos.le⟩,
          (firstOrderPsi_hatAlpha_eq_zero hr hδ hη hnn 0).trans hy.symm⟩⟩, csSup_singleton]
  exact (optControl_unique hr.toIsExistenceData hδ hη
    ((isOptimal_iff_activeSupport_subset_argmax hr.toIsExistenceData hδ hη
      (hatAlpha_apply_period T δ ηBar c w hr hnn)).mpr fun t _ ↦ by
        rw [firstOrderPsi_hatAlpha_eq_zero hr hδ hη hnn t, hmax0])).symm

/-- Sufficient condition: if `hatEta > 0` almost everywhere, then
`optControl.activeSupport = univ`, `deriv optControl =ᵐ hatEta`, and `optControl` equals the
integral of `hatEta`. -/
theorem optControl_deriv_ae_eq_hatEta_of_hatEta_ae_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hpos : ∀ᵐ t ∂volume, 0 < hatEta T δ ηBar c w t) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    α_opt.activeSupport = univ ∧
      deriv α_opt =ᵐ[volume] hatEta T δ ηBar c w ∧
      (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s) := by
  have heq := optControl_eq_hatAlpha_of_hatEta_ae_nonneg hr hδ hη (hpos.mono fun _ ht ↦ ht.le)
  let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
  have h_int : ∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s := fun t ↦ by
    change optControl T δ ηBar c w hr.toIsExistenceData hδ hη t = _; rw [heq, hatAlpha_apply]
  have hloc : LocallyIntegrable (hatEta T δ ηBar c w) volume := fun x ↦
    ⟨Ioc (x - 1) (x + 1), mem_nhds_iff.mpr ⟨Ioo (x - 1) (x + 1), Ioo_subset_Ioc_self,
      isOpen_Ioo, ⟨by linarith, by linarith⟩⟩,
      (hatEta_intervalIntegrable δ ηBar hr (x - 1) (x + 1)).1⟩
  have hae : deriv α_opt =ᵐ[volume] hatEta T δ ηBar c w := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
    exact ((ht 0).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (h_int s : (α_opt : ℝ → ℝ) s = _))).deriv
  exact optControl_deriv_ae_eq_hatEta_of_ae_pos hr hδ hη
    (by filter_upwards [hpos, hae] with t p e; rwa [e])

/-! ### Main positive-optimizer theorem and holiday complement -/

private lemma positiveRegimeSpec_of_gt_etaBarThreshold {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hgt : etaBarThreshold T δ c w < (ηBar : EReal)) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    (∀ t ∈ logRatioDiffSet T c w, 0 < hatEta T δ ηBar c w t) ∧
      (∀ᵐ t ∂volume, 0 < hatEta T δ ηBar c w t) ∧
      α_opt.activeSupport = univ ∧
      PositiveRegimeForm T δ ηBar c w α_opt := by
  have hpos_set := hatEta_pos_on_logRatioDiffSet_of_gt_etaBarThreshold hr hgt
  have hpos_ae := hatEta_ae_pos_of_pos_on_logRatioDiffSet hr hpos_set
  obtain ⟨huniv, _⟩ := optControl_deriv_ae_eq_hatEta_of_hatEta_ae_pos hr hδ hη hpos_ae
  obtain ⟨_, _, _, hform⟩ := positiveRegimeCore_of_activeSupport_eq_univ hr hδ hη huniv
  exact ⟨hpos_set, hpos_ae, huniv, hform⟩

/-- Positive-optimizer theorem (`\label{th:pos}`, part (i)): when
$\bar\eta > \bar\eta_m$ in `EReal`, $\hat\eta > 0$ on `logRatioDiffSet` and a.e.,
$\Omega(\alpha_{\mathrm{opt}}) = \mathbb{R}$, and $\alpha_{\mathrm{opt}}$,
$\mathcal{S}[\alpha_{\mathrm{opt}}]$, and $\Phi[\alpha_{\mathrm{opt}}]$ admit their explicit
closed forms. -/
theorem optControl_of_gt_etaBarThreshold {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hgt : etaBarThreshold T δ c w < (ηBar : EReal)) :
    (let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    (∀ t ∈ logRatioDiffSet T c w, 0 < hatEta T δ ηBar c w t) ∧
      (∀ᵐ t ∂volume, 0 < hatEta T δ ηBar c w t) ∧
      α_opt.activeSupport = univ ∧
      (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s) ∧
      (∀ t : ℝ, stateOp T δ ηBar c α_opt t =
        (1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) *
          Real.sqrt (c t / w t)) ∧
      costFunctional T δ ηBar c w α_opt =
        (1 / (ηBar + δ)) * (1 / T) * (∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) ^ 2) :=
  positiveRegimeSpec_of_gt_etaBarThreshold hr hδ hη hgt

/-- Real-threshold form of `optControl_of_gt_etaBarThreshold` under `BddAbove`. -/
theorem optControl_of_gt_etaBarThresholdReal {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hbdd : BddAbove (thresholdQuotient δ c w '' logRatioDiffSet T c w))
    (hgt : etaBarThresholdReal T δ c w < ηBar) :
    (let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    (∀ t ∈ logRatioDiffSet T c w, 0 < hatEta T δ ηBar c w t) ∧
      (∀ᵐ t ∂volume, 0 < hatEta T δ ηBar c w t) ∧
      α_opt.activeSupport = univ ∧
      (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta T δ ηBar c w s) ∧
      (∀ t : ℝ, stateOp T δ ηBar c α_opt t =
        (1 / (ηBar + δ)) * ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) *
          Real.sqrt (c t / w t)) ∧
      costFunctional T δ ηBar c w α_opt =
        (1 / (ηBar + δ)) * (1 / T) * (∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) ^ 2) :=
  positiveRegimeSpec_of_gt_etaBarThreshold hr hδ hη
    ((etaBarThreshold_eq_coe δ hr hbdd).symm ▸ EReal.coe_lt_coe hgt)

/-- Unconditional positivity of Lebesgue measure of the active support under `IsRegularData`
for every positive mean effort $\bar\eta > 0$. -/
theorem activeSupport_measure_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    0 < volume α_opt.activeSupport ∧ 0 < volume (α_opt.activeSupport ∩ Ico 0 T) := by
  let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
  have h_ac := (optControl_ac_of_isRegularData hr hδ hη 0 T).1
  have h_pos_Ico : 0 < volume (α_opt.activeSupport ∩ Ico 0 T) := by
    by_contra hle
    have hIoc0 : volume (α_opt.activeSupport ∩ Ioc 0 T) = 0 :=
      (measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl
        (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm))).trans (nonpos_iff_eq_zero.mp (not_lt.mp hle))
    have hae_not : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), t ∉ α_opt.activeSupport := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioc]
      simpa [not_not, inter_comm] using hIoc0
    have h_int : ∫ t in (0 : ℝ)..T, deriv α_opt t = 0 := by
      rw [intervalIntegral.integral_of_le hr.period_pos.le,
        integral_congr_ae (hae_not.mono fun t ht ↦
          (α_opt.hasDerivAt_zero_of_notMem_activeSupport ht).deriv), integral_zero]
    rw [h_ac.integral_deriv_eq_sub, optControl_apply_period hr.toIsExistenceData hδ hη,
      α_opt.apply_zero, sub_zero] at h_int
    linarith [mul_pos hr.period_pos hη]
  exact ⟨h_pos_Ico.trans_le (measure_mono inter_subset_left), h_pos_Ico⟩

private lemma monotone_deriv_nonneg {f : ℝ → ℝ} (hf : Monotone f) (t : ℝ) : 0 ≤ deriv f t := by
  by_cases hd : DifferentiableAt ℝ f t
  · refine ge_of_tendsto hd.hasDerivAt.tendsto_slope
      (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hf hlt.le)) (sub_nonpos.mpr hlt.le)
    · exact div_nonneg (sub_nonneg.mpr (hf hgt.le)) (sub_nonneg.mpr hgt.le)
  · rw [deriv_zero_of_not_differentiableAt hd]

/-- Below-threshold holiday complement: when $\bar\eta < \bar\eta_m$, the active support
$\Omega(\alpha_{\mathrm{opt}})$ is a proper closed subset of $\mathbb{R}$ and its complement
has strictly positive Lebesgue measure on $\mathbb{R}$ and on $[0, T)$. -/
theorem activeSupport_ne_univ_of_lt_etaBarThreshold {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hlt : (ηBar : EReal) < etaBarThreshold T δ c w) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    α_opt.activeSupport ≠ univ ∧
      0 < volume (univ \ α_opt.activeSupport) ∧
      0 < volume (Ico 0 T \ α_opt.activeSupport) := by
  let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
  obtain ⟨t₀, ht₀_diff, ht₀_neg⟩ :=
    exists_mem_logRatioDiffSet_hatEta_neg_of_lt_etaBarThreshold hr hlt
  have hne : α_opt.activeSupport ≠ univ := fun huniv ↦ by
    obtain ⟨_, _, _, h_int, _⟩ := optControl_eq_of_activeSupport_eq_univ hr hδ hη huniv
    have hsqrt_c := Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)
    have hd1 : HasDerivAt (fun t ↦
        ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
          ∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)) _ t₀ :=
      (intervalIntegral.integral_hasDerivAt_right (hsqrt_c.intervalIntegrable 0 t₀)
        (hsqrt_c.stronglyMeasurableAtFilter volume (𝓝 t₀)) hsqrt_c.continuousAt).const_mul _
    have hd2 : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * Real.log ((c 0 * w t) / (w 0 * c t)))
        (-(1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t₀) t₀ := by
      rw [show (fun t ↦ (1 / 2 : ℝ) * Real.log ((c 0 * w t) / (w 0 * c t))) =
          fun t ↦ -(1 / 2 : ℝ) * (Real.log (c t / w t) - Real.log (c 0 / w 0)) from
          funext fun t ↦ (log_costRatio_sub_eq hr t).symm]
      exact (((mem_logRatioDiffSet_iff T c w t₀).mp ht₀_diff).2.hasDerivAt.sub_const _).const_mul _
    have hfun_eq : (α_opt : ℝ → ℝ) = fun t ↦
        ((ηBar + δ) / ((1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))) *
            (∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)) +
          (1 / 2 : ℝ) * Real.log ((c 0 * w t) / (w 0 * c t)) - δ * t :=
      funext fun t ↦ (h_int t).trans (integral_hatEta_eq hr t)
    have hd_all : HasDerivAt α_opt (hatEta T δ ηBar c w t₀) t₀ := by
      rw [hfun_eq]
      exact ((hd1.add hd2).sub (by simpa using (hasDerivAt_id t₀).const_mul δ)).congr_deriv
        (by simp [hatEta_apply]; ring)
    linarith [monotone_deriv_nonneg α_opt.mono t₀, hd_all.deriv]
  have hopen : IsOpen (univ \ α_opt.activeSupport) := by
    rw [show univ \ α_opt.activeSupport = α_opt.activeSupportᶜ from by ext; simp]
    exact α_opt.isClosed_activeSupport.isOpen_compl
  have hvol_u : 0 < volume (univ \ α_opt.activeSupport) :=
    hopen.measure_pos volume (nonempty_iff_ne_empty.mpr fun hemp ↦
      hne (eq_univ_iff_forall.mpr fun t ↦ by
        by_contra ht; exact (hemp ▸ ⟨mem_univ t, ht⟩ : t ∈ (∅ : Set ℝ))))
  refine ⟨hne, hvol_u, ?_⟩; by_contra hle
  have hzero := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hsub : univ \ α_opt.activeSupport ⊆
      ⋃ k : ℤ, (fun s ↦ s + (k : ℝ) * T) ⁻¹' (Ico 0 T \ α_opt.activeSupport) := fun s hs ↦ by
    obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hr.period_pos s 0
    exact mem_iUnion.mpr ⟨k, ⟨by simpa [zsmul_eq_mul] using hk.1,
      fun hmem ↦ hs.2 ((α_opt.add_zsmul_period_mem_activeSupport_iff s k).mp hmem)⟩⟩
  exact hvol_u.ne' (measure_mono_null hsub (measure_iUnion_null fun k ↦ by
    rw [measure_preimage_add_right volume ((k : ℝ) * T), hzero]))

/-- Positive-optimizer theorem (`\label{th:pos}`, part (ii) with holiday complement): when
$\bar\eta < \bar\eta_m$, both the active support and its holiday complement have strictly
positive Lebesgue measure on $\mathbb{R}$ and on $[0, T)$. -/
theorem optControl_of_lt_etaBarThreshold {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hlt : (ηBar : EReal) < etaBarThreshold T δ c w) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    0 < volume α_opt.activeSupport ∧
      0 < volume (α_opt.activeSupport ∩ Ico 0 T) ∧
      α_opt.activeSupport ≠ univ ∧
      0 < volume (univ \ α_opt.activeSupport) ∧
      0 < volume (Ico 0 T \ α_opt.activeSupport) :=
  ⟨(activeSupport_measure_pos hr hδ hη).1, (activeSupport_measure_pos hr hδ hη).2,
    activeSupport_ne_univ_of_lt_etaBarThreshold hr hδ hη hlt⟩

end Papers.arxiv_2502_06267
