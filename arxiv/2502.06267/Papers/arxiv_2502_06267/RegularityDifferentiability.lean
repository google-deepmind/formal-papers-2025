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

public import Papers.arxiv_2502_06267.RegularityContinuity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Differentiability and Absolute Continuity of the Optimal Effort Profile

This module formalizes the differentiability and absolute continuity regularity theory of the
optimal cumulative effort profile $\alpha_{\mathrm{opt}}$ and optimal state
$\mathcal{S}[\alpha_{\mathrm{opt}}]$ for Gavish and Katriel, *"Optimal regulation in a periodic
environment: insights from a simple model"* (`arXiv:2502.06267v2`, Subsections 4.3 and 4.4) under
standard Lean axioms.

## Main declarations

- `hasDerivAt_forwardStateInt`, `hasDerivAt_backwardAdjointInt`, `regAuxRhoDeriv`,
  `regAuxRhoDeriv_def`, `hasDerivAt_regAuxRho`, `deriv_regAuxRho`: differentiability and explicit
  derivative formula for the auxiliary function $\rho[\alpha](t)$.
- `optControl_hasDerivWithinAt_Ici`, `optControl_hasDerivWithinAt_Iic`,
  `optControl_hasDerivAt_of_two_sided_limit`, `optControl_differentiableAt_of_two_sided_limit`:
  one-sided and two-sided differentiability of $\alpha_{\mathrm{opt}}$ at active support points
  with $\alpha_{\mathrm{opt}}'(t) = \rho'(t)$.
- `ac_of_continuousOn_hasDerivAt_off_countable`: real-analysis absolute continuity criterion
  from continuity, differentiability outside a countable set, and $L^1$ derivative.
- `nonRightLimitPoints`, `nonLeftLimitPoints`, `countable_nonRightLimitPoints`,
  `countable_nonLeftLimitPoints`: countability of points failing to be one-sided limit points.
- `optControl_differentiable_off_countable`, `optControl_ac_on_subinterval`,
  `optControl_differentiable_off_countable_of_isRegularData`, `optControl_ac_of_isRegularData`:
  differentiability outside a countable set and absolute continuity of $\alpha_{\mathrm{opt}}$ and
  $\mathcal{S}[\alpha_{\mathrm{opt}}]$.

## Source correspondence

- `PeriodicControl_preprint.tex`, §4.3, §4.4:
  `hasDerivAt_forwardStateInt`, `hasDerivAt_backwardAdjointInt`, `regAuxRhoDeriv`,
  `hasDerivAt_regAuxRho`, `deriv_regAuxRho`.
- `PeriodicControl_preprint.tex`, §4.3, Lemma `\label{lemma:diff}`:
  `optControl_hasDerivWithinAt_Ici`, `optControl_hasDerivWithinAt_Iic`,
  `optControl_hasDerivAt_of_two_sided_limit`, `optControl_differentiableAt_of_two_sided_limit`.
- `PeriodicControl_preprint.tex`, §4.4, Lemma `\label{lemma:j}`:
  `ac_of_continuousOn_hasDerivAt_off_countable`.
- `PeriodicControl_preprint.tex`, §4.4, Lemma `\label{lemma:top}`:
  `nonRightLimitPoints`, `nonLeftLimitPoints`, `countable_nonRightLimitPoints`,
  `countable_nonLeftLimitPoints`.
- `PeriodicControl_preprint.tex`, §4.4, Lemma `\label{lemma:diff2}`:
  `optControl_differentiable_off_countable`, `optControl_ac_on_subinterval`,
  `optControl_ac_of_isRegularData`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal Interval

namespace Papers.arxiv_2502_06267

/-! ### Differentiability and derivative formula for `regAuxRho` -/

private lemma c_exp_int {T : ℝ} (δ : ℝ) {c w : ℝ → ℝ} (h : IsExistenceData T c w)
    (α : PeriodicStieltjes T) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b :=
  intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b) α.mono

private lemma w_exp_int {T : ℝ} (δ : ℝ) {c w : ℝ → ℝ} (h : IsExistenceData T c w)
    (α : PeriodicStieltjes T) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ w r * Real.exp (-(α r) - δ * r)) volume a b :=
  intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b) α.mono

private lemma stronglyMeasurableAtFilter_of_intervalIntegrable {g : ℝ → ℝ}
    (hg : ∀ a b, IntervalIntegrable g volume a b) (t : ℝ) :
    StronglyMeasurableAtFilter g (𝓝 t) volume :=
  ⟨Ioc (t - 1) (t + 1), Ioc_mem_nhds (by linarith) (by linarith), by
    simpa [uIoc_of_le (by linarith : t - 1 ≤ t + 1)] using
      (hg (t - 1) (t + 1)).1.aestronglyMeasurable⟩

private lemma forwardStateInt_eq_primitive {T δ ηBar : ℝ} {c α : ℝ → ℝ}
    (hce : ∀ a b, IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b)
    (t : ℝ) :
    forwardStateInt T δ ηBar c α t =
      (1 - Real.exp (-(ηBar + δ) * T)) *
          (∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) +
        Real.exp (-(ηBar + δ) * T) * ∫ r in (0 : ℝ)..T, c r * Real.exp (α r + δ * r) := by
  rw [forwardStateInt_def]
  have hs := (intervalIntegral.integral_interval_sub_left (hce 0 T) (hce 0 t)).symm
  change (∫ r in (0 : ℝ)..t, _) + Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, _ = _
  rw [hs]; ring

private lemma backwardAdjointInt_eq_primitive {T δ ηBar : ℝ} {w α : ℝ → ℝ}
    (hwe : ∀ a b, IntervalIntegrable (fun r ↦ w r * Real.exp (-(α r) - δ * r)) volume a b)
    (t : ℝ) :
    backwardAdjointInt T δ ηBar w α t =
      -(1 - Real.exp (-(ηBar + δ) * T)) *
          (∫ r in (0 : ℝ)..t, w r * Real.exp (-(α r) - δ * r)) +
        ∫ r in (0 : ℝ)..T, w r * Real.exp (-(α r) - δ * r) := by
  rw [backwardAdjointInt_def]
  have hs := (intervalIntegral.integral_interval_sub_left (hwe 0 T) (hwe 0 t)).symm
  change Real.exp (-(ηBar + δ) * T) * (∫ r in (0 : ℝ)..t, _) + ∫ r in t..T, _ = _
  rw [hs]; ring

/-- Derivative of `forwardStateInt` at any point `t` where `c` and `α` are continuous. -/
theorem hasDerivAt_forwardStateInt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t : ℝ}
    (hc : ContinuousAt c t) (hα : ContinuousAt α t) :
    HasDerivAt (forwardStateInt T δ ηBar c α)
      ((1 - Real.exp (-(ηBar + δ) * T)) * (c t * Real.exp (α t + δ * t))) t := by
  let g : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  have hg_int := c_exp_int δ h α
  have hg_cont : ContinuousAt g t :=
    hc.mul (Real.continuous_exp.continuousAt.comp
      (hα.add (continuous_const.mul continuous_id).continuousAt))
  have hI := intervalIntegral.integral_hasDerivAt_right (hg_int 0 t)
    (stronglyMeasurableAtFilter_of_intervalIntegrable hg_int t) hg_cont
  rw [funext (forwardStateInt_eq_primitive hg_int)]
  exact (hI.const_mul (1 - Real.exp (-(ηBar + δ) * T))).add_const _

/-- Derivative of `backwardAdjointInt` at any point `t` where `w` and `α` are continuous. -/
theorem hasDerivAt_backwardAdjointInt {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (α : PeriodicStieltjes T) {t : ℝ}
    (hw : ContinuousAt w t) (hα : ContinuousAt α t) :
    HasDerivAt (backwardAdjointInt T δ ηBar w α)
      (-(1 - Real.exp (-(ηBar + δ) * T)) * (w t * Real.exp (-(α t) - δ * t))) t := by
  let g : ℝ → ℝ := fun r ↦ w r * Real.exp (-(α r) - δ * r)
  have hg_int := w_exp_int δ h α
  have hg_cont : ContinuousAt g t :=
    hw.mul (Real.continuous_exp.continuousAt.comp
      (hα.neg.sub (continuous_const.mul continuous_id).continuousAt))
  have hI := intervalIntegral.integral_hasDerivAt_right (hg_int 0 t)
    (stronglyMeasurableAtFilter_of_intervalIntegrable hg_int t) hg_cont
  rw [funext (backwardAdjointInt_eq_primitive hg_int)]
  exact (hI.const_mul (-(1 - Real.exp (-(ηBar + δ) * T)))).add_const _

/-- Explicit derivative expression for the auxiliary regularity function `regAuxRho`. -/
def regAuxRhoDeriv (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (deriv w t / w t - deriv c t / c t) +
    (1 / 2 : ℝ) * (1 - Real.exp (-(ηBar + δ) * T)) *
      (c t * Real.exp (α t + δ * t) / forwardStateInt T δ ηBar c α t +
        w t * Real.exp (-(α t) - δ * t) / backwardAdjointInt T δ ηBar w α t) -
    δ

lemma regAuxRhoDeriv_def (T δ ηBar : ℝ) (c w α : ℝ → ℝ) (t : ℝ) :
    regAuxRhoDeriv T δ ηBar c w α t =
      (1 / 2 : ℝ) * (deriv w t / w t - deriv c t / c t) +
        (1 / 2 : ℝ) * (1 - Real.exp (-(ηBar + δ) * T)) *
          (c t * Real.exp (α t + δ * t) / forwardStateInt T δ ηBar c α t +
            w t * Real.exp (-(α t) - δ * t) / backwardAdjointInt T δ ηBar w α t) -
        δ := by rfl

/-- Differentiability and explicit derivative formula for `regAuxRho` at any point `t` where
`c, w` are differentiable and strictly positive and `α` is continuous. -/
theorem hasDerivAt_regAuxRho {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) {t : ℝ}
    (hc_diff : DifferentiableAt ℝ c t) (hw_diff : DifferentiableAt ℝ w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) (hα_cont : ContinuousAt α t) :
    HasDerivAt (regAuxRho T δ ηBar c w α) (regAuxRhoDeriv T δ ηBar c w α t) t := by
  have hA_pos := forwardStateInt_pos h hδ hη α hα t
  have hB_pos := backwardAdjointInt_pos (δ := δ) h α hα t
  have hwc_d : HasDerivAt (fun s ↦ w s / c s)
      ((deriv w t * c t - w t * deriv c t) / c t ^ 2) t :=
    hw_diff.hasDerivAt.div hc_diff.hasDerivAt hc_pos.ne'
  have hA_d := hasDerivAt_forwardStateInt (δ := δ) (ηBar := ηBar) h α hc_diff.continuousAt hα_cont
  have hB_d := hasDerivAt_backwardAdjointInt (δ := δ) (ηBar := ηBar) h α hw_diff.continuousAt
    hα_cont
  have hAB_d := hA_d.div hB_d hB_pos.ne'
  have hratio_d := hwc_d.mul hAB_d
  have hratio_pos : 0 < (w t / c t) *
      (forwardStateInt T δ ηBar c α t / backwardAdjointInt T δ ηBar w α t) :=
    mul_pos (div_pos hw_pos hc_pos) (div_pos hA_pos hB_pos)
  have hlog_d := hratio_d.log hratio_pos.ne'
  have hlin_d : HasDerivAt (fun s ↦ δ * s) δ t := by
    simpa using (hasDerivAt_id t).const_mul δ
  have hfull := (hlog_d.const_mul (1 / 2 : ℝ)).sub hlin_d
  have hfun : ((fun y ↦ (1 / 2 : ℝ) * Real.log (((fun s ↦ w s / c s) *
      (forwardStateInt T δ ηBar c α / backwardAdjointInt T δ ηBar w α)) y)) -
      fun s ↦ δ * s) = regAuxRho T δ ηBar c w α :=
    funext fun s ↦ (regAuxRho_def T δ ηBar c w α s).symm
  rw [hfun] at hfull
  refine hfull.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [regAuxRhoDeriv_def]
  field_simp [hc_pos.ne', hw_pos.ne', hA_pos.ne', hB_pos.ne']
  ring

/-- Derivative equality `deriv (regAuxRho T δ ηBar c w α) t = regAuxRhoDeriv T δ ηBar c w α t`
at any point `t` where `c, w` are differentiable and positive and `α` is continuous. -/
theorem deriv_regAuxRho {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) {t : ℝ}
    (hc_diff : DifferentiableAt ℝ c t) (hw_diff : DifferentiableAt ℝ w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) (hα_cont : ContinuousAt α t) :
    deriv (regAuxRho T δ ηBar c w α) t = regAuxRhoDeriv T δ ηBar c w α t :=
  (hasDerivAt_regAuxRho h hδ hη α hα hc_diff hw_diff hc_pos hw_pos hα_cont).deriv

/-! ### One-sided and two-sided differentiability of `optControl` -/

private lemma activeSupport_gap_interval {T : ℝ} (α : PeriodicStieltjes T) {a b s : ℝ}
    (ha : a ∈ α.activeSupport) (hb : b ∈ α.activeSupport) (has : a < s) (hsb : s < b)
    (hs : s ∉ α.activeSupport) :
    let s₁ := sSup (α.activeSupport ∩ Iic s)
    let s₂ := sInf (α.activeSupport ∩ Ici s)
    a ≤ s₁ ∧ s₁ < s ∧ s < s₂ ∧ s₂ ≤ b ∧
      s₁ ∈ α.activeSupport ∧ s₂ ∈ α.activeSupport ∧
      α s = α s₁ ∧ (ContinuousAt α s₂ → α s₂ = α s₁) := by
  let S₁ : Set ℝ := α.activeSupport ∩ Iic s
  let S₂ : Set ℝ := α.activeSupport ∩ Ici s
  let s₁ : ℝ := sSup S₁
  let s₂ : ℝ := sInf S₂
  have hS₁_closed : IsClosed S₁ := α.isClosed_activeSupport.inter isClosed_Iic
  have hS₂_closed : IsClosed S₂ := α.isClosed_activeSupport.inter isClosed_Ici
  have hS₁_ne : S₁.Nonempty := ⟨a, ha, has.le⟩
  have hS₂_ne : S₂.Nonempty := ⟨b, hb, hsb.le⟩
  have hS₁_bdd : BddAbove S₁ := ⟨s, fun _ hx ↦ hx.2⟩
  have hS₂_bdd : BddBelow S₂ := ⟨s, fun _ hx ↦ hx.2⟩
  have hs₁_mem : s₁ ∈ S₁ := hS₁_closed.closure_eq ▸ csSup_mem_closure hS₁_ne hS₁_bdd
  have hs₂_mem : s₂ ∈ S₂ := hS₂_closed.closure_eq ▸ csInf_mem_closure hS₂_ne hS₂_bdd
  have has₁ : a ≤ s₁ := le_csSup hS₁_bdd ⟨ha, has.le⟩
  have hs₁_lt : s₁ < s := lt_of_le_of_ne hs₁_mem.2 fun hEq ↦ hs (hEq ▸ hs₁_mem.1)
  have hs_lt₂ : s < s₂ := lt_of_le_of_ne hs₂_mem.2 fun hEq ↦ hs (hEq.symm ▸ hs₂_mem.1)
  have hs₂b : s₂ ≤ b := csInf_le hS₂_bdd ⟨hb, hsb.le⟩
  have hsub : Ioo s₁ s₂ ⊆ α.activeSupportᶜ := fun y hy hy_supp ↦ by
    rcases le_or_gt y s with hys | hsy
    · exact hy.1.not_ge (le_csSup hS₁_bdd ⟨hy_supp, hys⟩)
    · exact hy.2.not_ge (csInf_le hS₂_bdd ⟨hy_supp, hsy.le⟩)
  have hconst := α.eqOn_Ico_of_Ioo_subset_compl_activeSupport hsub
  have hα_s : α s = α s₁ := hconst ⟨hs₁_lt.le, hs_lt₂⟩
  refine ⟨has₁, hs₁_lt, hs_lt₂, hs₂b, hs₁_mem.1, hs₂_mem.1, hα_s, fun hcont ↦ ?_⟩
  have hlim₁ : Tendsto α (𝓝[<] s₂) (𝓝 (α s₁)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_iff.mpr
      (mem_of_superset (Ioo_mem_nhds (hs₁_lt.trans hs_lt₂) (lt_add_one s₂))
        fun y hy hys₂ ↦ (hconst ⟨hy.1.le, hys₂⟩).symm))
  have hlim₂ : Tendsto α (𝓝[<] s₂) (𝓝 (α s₂)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim₂ hlim₁

private lemma optControl_eq_regAuxRho_on_nhds {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (hc_diff : DifferentiableAt ℝ c t) (hw_diff : DifferentiableAt ℝ w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t) {S : Set ℝ}
    (hc_on : ContinuousOn c S) (hw_on : ContinuousOn w S)
    (hS_nhds : ∀ s ∈ S, s ≠ t → S ∈ 𝓝 s) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    ∃ r > 0, ∀ s ∈ α_opt.activeSupport ∩ (S ∩ Metric.ball t r),
      ContinuousAt α_opt s ∧ α_opt s = regAuxRho T δ ηBar c w α_opt s := by
  obtain ⟨r₁, hr₁, hball_c⟩ :=
    Metric.eventually_nhds_iff.mp (hc_diff.continuousAt.eventually (Ioi_mem_nhds hc_pos))
  obtain ⟨r₂, hr₂, hball_w⟩ :=
    Metric.eventually_nhds_iff.mp (hw_diff.continuousAt.eventually (Ioi_mem_nhds hw_pos))
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun s ⟨hs_supp, hsS, hs_ball⟩ ↦ ?_⟩
  rw [Metric.mem_ball, lt_min_iff] at hs_ball
  have hcs_pos : 0 < c s := hball_c hs_ball.1
  have hws_pos : 0 < w s := hball_w hs_ball.2
  have hcs_cont : ContinuousAt c s := by
    by_cases hst : s = t
    · exact hst ▸ hc_diff.continuousAt
    · exact hc_on.continuousAt (hS_nhds s hsS hst)
  have hws_cont : ContinuousAt w s := by
    by_cases hst : s = t
    · exact hst ▸ hw_diff.continuousAt
    · exact hw_on.continuousAt (hS_nhds s hsS hst)
  exact ⟨optControl_continuousAt_of_mem_activeSupport h hδ hη hs_supp hcs_cont hws_cont
      hcs_pos hws_pos,
    optControl_eq_regAuxRho h hδ hη hs_supp hcs_cont hws_cont hcs_pos hws_pos⟩

/-- Right-hand differentiability of `optControl` with derivative `ρ'(t)` at an active support
point `t ∈ Ω(α_opt)` that is a right limit point of `Ω(α_opt)`, when `c, w` are differentiable
and positive at `t` and continuous on `[t, t + δ₀)`. -/
theorem optControl_hasDerivWithinAt_Ici {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht_supp : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_diff : DifferentiableAt ℝ c t) (hw_diff : DifferentiableAt ℝ w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t)
    (hcont_right : ∃ δ₀ > 0, ContinuousOn c (Ico t (t + δ₀)) ∧ ContinuousOn w (Ico t (t + δ₀)))
    (ht_right : t ∈ closure ((optControl T δ ηBar c w h hδ hη).activeSupport ∩ Ioi t)) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    HasDerivWithinAt α_opt (deriv (regAuxRho T δ ηBar c w α_opt) t) (Ici t) t := by
  let α_opt := optControl T δ ηBar c w h hδ hη
  let ρ := regAuxRho T δ ηBar c w α_opt
  let d := deriv ρ t
  obtain ⟨δ₀, hδ₀, hc_on, hw_on⟩ := hcont_right
  obtain ⟨r, hr, hρ_ball⟩ := optControl_eq_regAuxRho_on_nhds h hδ hη hc_diff hw_diff hc_pos hw_pos
    hc_on hw_on fun s hs hne ↦ Ico_mem_nhds (lt_of_le_of_ne hs.1 hne.symm) hs.2
  let δ₁ := min δ₀ r
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hr
  have hρ_on : ∀ s ∈ α_opt.activeSupport ∩ Ico t (t + δ₁),
      ContinuousAt α_opt s ∧ α_opt s = ρ s := fun s ⟨hs_supp, hts, hs_lt⟩ ↦ by
    refine hρ_ball s ⟨hs_supp, ⟨hts, by linarith [min_le_left δ₀ r]⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
    linarith [min_le_right δ₀ r]
  have ht_cont := (hρ_on t ⟨ht_supp, le_rfl, lt_add_of_pos_right t hδ₁⟩).1
  have ht_eq := (hρ_on t ⟨ht_supp, le_rfl, lt_add_of_pos_right t hδ₁⟩).2
  have hρ_deriv : HasDerivAt ρ d t :=
    (hasDerivAt_regAuxRho h hδ hη α_opt (optControl_apply_period h hδ hη)
      hc_diff hw_diff hc_pos hw_pos ht_cont).differentiableAt.hasDerivAt
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t),
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₃', hδ₃', hslope_ρ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hρ_deriv) ε hε
  let δ₃ := min δ₁ δ₃'
  have hδ₃ : 0 < δ₃ := lt_min hδ₁ hδ₃'
  obtain ⟨tR, htR_Ioo, htR_supp, htR_gt⟩ :=
    mem_closure_iff.mp ht_right (Ioo (t - δ₃) (t + δ₃)) isOpen_Ioo ⟨by linarith, by linarith⟩
  let δ₂ := tR - t
  have hδ₂_pos : 0 < δ₂ := sub_pos.mpr htR_gt
  have hδ₂_lt : δ₂ < δ₃ := by dsimp only [δ₂]; linarith [htR_Ioo.2]
  have htR_eq : t + δ₂ = tR := by dsimp only [δ₂]; ring
  have h_supp : ∀ u ∈ Ioc t (t + δ₂) ∩ α_opt.activeSupport, dist (slope α_opt t u) d < ε := by
    intro u ⟨⟨htu, hu_le⟩, hu_supp⟩
    have hu_lt₁ : u < t + δ₁ := hu_le.trans_lt (by linarith [min_le_left δ₁ δ₃'])
    have hu_eq := (hρ_on u ⟨hu_supp, htu.le, hu_lt₁⟩).2
    have hu_dist : dist u t < δ₃' := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htu)]
      linarith [min_le_right δ₁ δ₃']
    have h_sl : slope α_opt t u = slope ρ t u := by
      simp only [slope_def_field]; dsimp only [α_opt]; rw [hu_eq, ht_eq]
    rw [h_sl]
    exact hslope_ρ htu.ne' hu_dist
  refine ⟨δ₂, hδ₂_pos, fun s hs hs_dist ↦ ?_⟩
  have hs_lt : s < t + δ₂ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.out)] at hs_dist; linarith
  by_cases hs_supp : s ∈ α_opt.activeSupport
  · exact h_supp s ⟨⟨hs.out, hs_lt.le⟩, hs_supp⟩
  · obtain ⟨x, hx_Ioo, hx_supp, hx_gt⟩ := mem_closure_iff.mp ht_right
      (Ioo (t - (s - t)) s) isOpen_Ioo ⟨by linarith [hs.out], hs.out⟩
    have htR_supp' : t + δ₂ ∈ α_opt.activeSupport := htR_eq ▸ htR_supp
    let s₁ := sSup (α_opt.activeSupport ∩ Iic s)
    let s₂ := sInf (α_opt.activeSupport ∩ Ici s)
    obtain ⟨hxs₁, hs₁_lt, hs_lt₂, hs₂_le, hs₁_supp, hs₂_supp, hα_s, hα_s₂⟩ :=
      activeSupport_gap_interval α_opt hx_supp htR_supp' hx_Ioo.2 hs_lt hs_supp
    have hts₁ : t < s₁ := hx_gt.trans_le hxs₁
    have hs₂_lt₁ : s₂ < t + δ₁ := hs₂_le.trans_lt (by linarith [min_le_left δ₁ δ₃'])
    have hs₂_cont := (hρ_on s₂ ⟨hs₂_supp, (hs.out.trans hs_lt₂).le, hs₂_lt₁⟩).1
    have hα_s₂_eq := hα_s₂ hs₂_cont
    have h1 := h_supp s₁ ⟨⟨hts₁, (hs₁_lt.trans hs_lt).le⟩, hs₁_supp⟩
    have h2 := h_supp s₂ ⟨⟨hs.out.trans hs_lt₂, hs₂_le⟩, hs₂_supp⟩
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    have h_diff_nn : 0 ≤ α_opt s₁ - α_opt t := sub_nonneg.mpr (α_opt.mono hts₁.le)
    have h_up : slope α_opt t s ≤ slope α_opt t s₁ := by
      rw [slope_def_field, slope_def_field, hα_s]
      exact div_le_div_of_nonneg_left h_diff_nn (sub_pos.mpr hts₁) (sub_le_sub_right hs₁_lt.le t)
    have h_lo : slope α_opt t s₂ ≤ slope α_opt t s := by
      rw [slope_def_field, slope_def_field, hα_s, hα_s₂_eq]
      exact div_le_div_of_nonneg_left h_diff_nn (sub_pos.mpr hs.out)
        (sub_le_sub_right hs_lt₂.le t)
    exact ⟨by linarith [h2.1], by linarith [h1.2]⟩

/-- Left-hand differentiability of `optControl` with derivative `ρ'(t)` at an active support
point `t ∈ Ω(α_opt)` that is a left limit point of `Ω(α_opt)`, when `c, w` are differentiable and
positive at `t` and continuous on `(t - δ₀, t]`. -/
theorem optControl_hasDerivWithinAt_Iic {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht_supp : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_diff : DifferentiableAt ℝ c t) (hw_diff : DifferentiableAt ℝ w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t)
    (hcont_left : ∃ δ₀ > 0, ContinuousOn c (Ioc (t - δ₀) t) ∧ ContinuousOn w (Ioc (t - δ₀) t))
    (ht_left : t ∈ closure ((optControl T δ ηBar c w h hδ hη).activeSupport ∩ Iio t)) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    HasDerivWithinAt α_opt (deriv (regAuxRho T δ ηBar c w α_opt) t) (Iic t) t := by
  let α_opt := optControl T δ ηBar c w h hδ hη
  let ρ := regAuxRho T δ ηBar c w α_opt
  let d := deriv ρ t
  obtain ⟨δ₀, hδ₀, hc_on, hw_on⟩ := hcont_left
  obtain ⟨r, hr, hρ_ball⟩ := optControl_eq_regAuxRho_on_nhds h hδ hη hc_diff hw_diff hc_pos hw_pos
    hc_on hw_on fun s hs hne ↦ Ioc_mem_nhds hs.1 (lt_of_le_of_ne hs.2 hne)
  let δ₁ := min δ₀ r
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hr
  have hρ_on : ∀ s ∈ α_opt.activeSupport ∩ Ioc (t - δ₁) t,
      ContinuousAt α_opt s ∧ α_opt s = ρ s := fun s ⟨hs_supp, hs_gt, hst⟩ ↦ by
    refine hρ_ball s ⟨hs_supp, ⟨by linarith [min_le_left δ₀ r], hst⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)]
    linarith [min_le_right δ₀ r]
  have ht_cont := (hρ_on t ⟨ht_supp, sub_lt_self t hδ₁, le_rfl⟩).1
  have ht_eq := (hρ_on t ⟨ht_supp, sub_lt_self t hδ₁, le_rfl⟩).2
  have hρ_deriv : HasDerivAt ρ d t :=
    (hasDerivAt_regAuxRho h hδ hη α_opt (optControl_apply_period h hδ hη)
      hc_diff hw_diff hc_pos hw_pos ht_cont).differentiableAt.hasDerivAt
  rw [← hasDerivWithinAt_Iio_iff_Iic, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t),
    Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₃', hδ₃', hslope_ρ⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hρ_deriv) ε hε
  let δ₃ := min δ₁ δ₃'
  have hδ₃ : 0 < δ₃ := lt_min hδ₁ hδ₃'
  obtain ⟨tL, htL_Ioo, htL_supp, htL_lt⟩ :=
    mem_closure_iff.mp ht_left (Ioo (t - δ₃) (t + δ₃)) isOpen_Ioo ⟨by linarith, by linarith⟩
  let δ₂ := t - tL
  have hδ₂_pos : 0 < δ₂ := sub_pos.mpr htL_lt
  have hδ₂_lt : δ₂ < δ₃ := by dsimp only [δ₂]; linarith [htL_Ioo.1]
  have htL_eq : t - δ₂ = tL := by dsimp only [δ₂]; ring
  have h_supp : ∀ u ∈ Ico (t - δ₂) t ∩ α_opt.activeSupport, dist (slope α_opt t u) d < ε := by
    intro u ⟨⟨hu_ge, hut⟩, hu_supp⟩
    have hu_gt₁ : t - δ₁ < u := by linarith [min_le_left δ₁ δ₃']
    have hu_eq := (hρ_on u ⟨hu_supp, hu_gt₁, hut.le⟩).2
    have hu_dist' : dist u t < δ₃' := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hut)]
      linarith [min_le_right δ₁ δ₃']
    have h_sl : slope α_opt t u = slope ρ t u := by
      simp only [slope_def_field]; dsimp only [α_opt]; rw [hu_eq, ht_eq]
    rw [h_sl]
    exact hslope_ρ hut.ne hu_dist'
  refine ⟨δ₂, hδ₂_pos, fun s hs hs_dist ↦ ?_⟩
  have hs_gt : t - δ₂ < s := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.out)] at hs_dist; linarith
  by_cases hs_supp : s ∈ α_opt.activeSupport
  · exact h_supp s ⟨⟨hs_gt.le, hs.out⟩, hs_supp⟩
  · obtain ⟨x, hx_Ioo, hx_supp, hx_lt⟩ := mem_closure_iff.mp ht_left
      (Ioo s (t + (t - s))) isOpen_Ioo ⟨hs.out, by linarith [hs.out]⟩
    have htL_supp' : t - δ₂ ∈ α_opt.activeSupport := htL_eq ▸ htL_supp
    let s₁ := sSup (α_opt.activeSupport ∩ Iic s)
    let s₂ := sInf (α_opt.activeSupport ∩ Ici s)
    obtain ⟨hs₁_ge, hs₁_lt, hs_lt₂, hs₂_le, hs₁_supp, hs₂_supp, hα_s, hα_s₂⟩ :=
      activeSupport_gap_interval α_opt htL_supp' hx_supp hs_gt hx_Ioo.1 hs_supp
    have hs₂_lt : s₂ < t := hs₂_le.trans_lt hx_lt
    have hs₂_gt₁ : t - δ₁ < s₂ := by
      have := min_le_left δ₁ δ₃'; linarith [hs_gt.trans hs_lt₂]
    have hs₂_cont := (hρ_on s₂ ⟨hs₂_supp, hs₂_gt₁, hs₂_lt.le⟩).1
    have hα_s₂_eq := hα_s₂ hs₂_cont
    have h1 := h_supp s₁ ⟨⟨hs₁_ge, hs₁_lt.trans hs.out⟩, hs₁_supp⟩
    have h2 := h_supp s₂ ⟨⟨(hs_gt.trans hs_lt₂).le, hs₂_lt⟩, hs₂_supp⟩
    rw [Real.dist_eq, abs_lt] at h1 h2 ⊢
    have h_diff_nn : 0 ≤ α_opt t - α_opt s₁ :=
      sub_nonneg.mpr (α_opt.mono (hs₁_lt.trans hs.out).le)
    have h_slope_eq : ∀ u v : ℝ, (u - α_opt t) / (v - t) = (α_opt t - u) / (t - v) :=
      fun u v ↦ by rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have h_lo : slope α_opt t s₁ ≤ slope α_opt t s := by
      rw [slope_def_field, slope_def_field, hα_s, h_slope_eq, h_slope_eq]
      exact div_le_div_of_nonneg_left h_diff_nn (sub_pos.mpr hs.out) (sub_le_sub_left hs₁_lt.le t)
    have h_up : slope α_opt t s ≤ slope α_opt t s₂ := by
      rw [slope_def_field, slope_def_field, hα_s, hα_s₂_eq, h_slope_eq, h_slope_eq]
      exact div_le_div_of_nonneg_left h_diff_nn (sub_pos.mpr hs₂_lt)
        (sub_le_sub_left hs_lt₂.le t)
    exact ⟨by linarith [h1.1], by linarith [h2.2]⟩

/-- Two-sided differentiability of `optControl` with derivative `ρ'(t)` at an active support point
`t ∈ Ω(α_opt)` that is a two-sided limit point of `Ω(α_opt)`, when `c, w` are differentiable and
positive at `t` and continuous on a neighborhood of `t`. -/
theorem optControl_hasDerivAt_of_two_sided_limit {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht_supp : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_diff : DifferentiableAt ℝ c t) (hw_diff : DifferentiableAt ℝ w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t)
    (hcont_right : ∃ δ₀ > 0, ContinuousOn c (Ico t (t + δ₀)) ∧ ContinuousOn w (Ico t (t + δ₀)))
    (ht_right : t ∈ closure ((optControl T δ ηBar c w h hδ hη).activeSupport ∩ Ioi t))
    (hcont_left : ∃ δ₀ > 0, ContinuousOn c (Ioc (t - δ₀) t) ∧ ContinuousOn w (Ioc (t - δ₀) t))
    (ht_left : t ∈ closure ((optControl T δ ηBar c w h hδ hη).activeSupport ∩ Iio t)) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    HasDerivAt α_opt (deriv (regAuxRho T δ ηBar c w α_opt) t) t := by
  have hR := optControl_hasDerivWithinAt_Ici h hδ hη ht_supp hc_diff hw_diff hc_pos hw_pos
    hcont_right ht_right
  have hL := optControl_hasDerivWithinAt_Iic h hδ hη ht_supp hc_diff hw_diff hc_pos hw_pos
    hcont_left ht_left
  exact hasDerivWithinAt_univ.mp (Iic_union_Ici (a := t) ▸ hL.union hR)

/-- Pointwise differentiability of `optControl` under two-sided active-support limit and data
regularity hypotheses. -/
theorem optControl_differentiableAt_of_two_sided_limit {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) {t : ℝ}
    (ht_supp : t ∈ (optControl T δ ηBar c w h hδ hη).activeSupport)
    (hc_diff : DifferentiableAt ℝ c t) (hw_diff : DifferentiableAt ℝ w t)
    (hc_pos : 0 < c t) (hw_pos : 0 < w t)
    (hcont_right : ∃ δ₀ > 0, ContinuousOn c (Ico t (t + δ₀)) ∧ ContinuousOn w (Ico t (t + δ₀)))
    (ht_right : t ∈ closure ((optControl T δ ηBar c w h hδ hη).activeSupport ∩ Ioi t))
    (hcont_left : ∃ δ₀ > 0, ContinuousOn c (Ioc (t - δ₀) t) ∧ ContinuousOn w (Ioc (t - δ₀) t))
    (ht_left : t ∈ closure ((optControl T δ ηBar c w h hδ hη).activeSupport ∩ Iio t)) :
    DifferentiableAt ℝ (optControl T δ ηBar c w h hδ hη) t :=
  (optControl_hasDerivAt_of_two_sided_limit h hδ hη ht_supp hc_diff hw_diff hc_pos hw_pos
    hcont_right ht_right hcont_left ht_left).differentiableAt

/-! ### Absolute continuity criterion and countability of one-sided non-limit points -/

/-- A function continuous on `[a, b]`, differentiable outside a countable set, and having an
integrable derivative on `[a, b]` is absolutely continuous on `[a, b]`. -/
theorem ac_of_continuousOn_hasDerivAt_off_countable {F : ℝ → ℝ} {a b : ℝ} {E : Set ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn F (Icc a b)) (hE : E.Countable)
    (hdiff : ∀ t ∈ Ioo a b \ E, DifferentiableAt ℝ F t)
    (hint : IntervalIntegrable (deriv F) volume a b) :
    AbsolutelyContinuousOnInterval F a b :=
  (hcont.mono (uIcc_of_le hab).le).absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hE
    (fun t ht ↦ (hdiff t (by rwa [min_eq_left hab, max_eq_right hab] at ht)).hasDerivAt) hint

/-- The set of points in `C` that fail to be right limit points of `C`. -/
def nonRightLimitPoints (C : Set ℝ) : Set ℝ := {t ∈ C | t ∉ closure (C ∩ Ioi t)}

lemma nonRightLimitPoints_def (C : Set ℝ) :
    nonRightLimitPoints C = {t ∈ C | t ∉ closure (C ∩ Ioi t)} := by rfl

@[simp]
lemma mem_nonRightLimitPoints_iff (C : Set ℝ) (t : ℝ) :
    t ∈ nonRightLimitPoints C ↔ t ∈ C ∧ t ∉ closure (C ∩ Ioi t) := by rfl

/-- The set of points in `C` that fail to be left limit points of `C`. -/
def nonLeftLimitPoints (C : Set ℝ) : Set ℝ := {t ∈ C | t ∉ closure (C ∩ Iio t)}

lemma nonLeftLimitPoints_def (C : Set ℝ) :
    nonLeftLimitPoints C = {t ∈ C | t ∉ closure (C ∩ Iio t)} := by rfl

@[simp]
lemma mem_nonLeftLimitPoints_iff (C : Set ℝ) (t : ℝ) :
    t ∈ nonLeftLimitPoints C ↔ t ∈ C ∧ t ∉ closure (C ∩ Iio t) := by rfl

/-- Any subset `C ⊆ ℝ` has at most countably many points that are not right limit points of
`C`. -/
theorem countable_nonRightLimitPoints (C : Set ℝ) : (nonRightLimitPoints C).Countable := by
  let R : Set ℝ := nonRightLimitPoints C
  have hrat : ∀ x : R, ∃ q : ℚ, x.1 < (q : ℝ) ∧ Ioo x.1 (q : ℝ) ∩ C = ∅ := fun x ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x.1 x.2.2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x.1 hε)
    refine ⟨q, hq1, eq_empty_iff_forall_notMem.mpr fun y ⟨hy_Ioo, hy_C⟩ ↦ hball ?_
      (subset_closure ⟨hy_C, hy_Ioo.1⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2, hq2]⟩
  choose f hf_gt hf_disj using hrat
  have hinj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with hxy_lt | hyx_lt
    · have hy_in : y.1 ∈ Ioo x.1 (f x : ℝ) ∩ C := ⟨⟨hxy_lt, hxy ▸ hf_gt y⟩, y.2.1⟩
      rw [hf_disj x] at hy_in; exact hy_in
    · have hx_in : x.1 ∈ Ioo y.1 (f y : ℝ) ∩ C := ⟨⟨hyx_lt, hxy.symm ▸ hf_gt x⟩, x.2.1⟩
      rw [hf_disj y] at hx_in; exact hx_in
  exact Set.countable_coe_iff.mp hinj.countable

/-- Any subset `C ⊆ ℝ` has at most countably many points that are not left limit points of
`C`. -/
theorem countable_nonLeftLimitPoints (C : Set ℝ) : (nonLeftLimitPoints C).Countable := by
  let R : Set ℝ := nonLeftLimitPoints C
  have hrat : ∀ x : R, ∃ q : ℚ, (q : ℝ) < x.1 ∧ Ioo (q : ℝ) x.1 ∩ C = ∅ := fun x ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x.1 x.2.2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self x.1 hε)
    refine ⟨q, hq2, eq_empty_iff_forall_notMem.mpr fun y ⟨hy_Ioo, hy_C⟩ ↦ hball ?_
      (subset_closure ⟨hy_C, hy_Ioo.2⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy_Ioo.1, hq1], by linarith [hy_Ioo.2]⟩
  choose f hf_lt hf_disj using hrat
  have hinj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h ↦ hne (Subtype.ext h)) with hxy_lt | hyx_lt
    · have hx_in : x.1 ∈ Ioo (f y : ℝ) y.1 ∩ C := ⟨⟨hxy.symm ▸ hf_lt x, hxy_lt⟩, x.2.1⟩
      rw [hf_disj y] at hx_in; exact hx_in
    · have hy_in : y.1 ∈ Ioo (f x : ℝ) x.1 ∩ C := ⟨⟨hxy ▸ hf_lt y, hyx_lt⟩, y.2.1⟩
      rw [hf_disj x] at hy_in; exact hy_in
  exact Set.countable_coe_iff.mp hinj.countable

/-! ### Differentiability off a countable set and absolute continuity on subintervals -/

private lemma stateOp_ac_of_ac {T δ ηBar : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w)
    (α : PeriodicStieltjes T) {a b : ℝ} (hα_ac : AbsolutelyContinuousOnInterval α a b) :
    AbsolutelyContinuousOnInterval (stateOp T δ ηBar c α) a b := by
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-(α t) - δ * t)) a b :=
    (hα_ac.neg.sub ((contDiff_const.mul
      contDiff_id).contDiffOn).absolutelyContinuousOnInterval).comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  let g : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  have hg_int := c_exp_int δ h α
  have hg_prim : AbsolutelyContinuousOnInterval (fun t ↦ ∫ r in (0 : ℝ)..t, g r) a b := by
    let m := min 0 (min a b); let M := max 0 (max a b)
    have hsub : uIcc a b ⊆ uIcc m M := uIcc_subset_uIcc_iff_le.mpr
      ⟨le_trans (min_le_left _ _) (min_le_right _ _),
       le_trans (le_max_right _ _) (le_max_right _ _)⟩
    have h0 : (0 : ℝ) ∈ uIcc m M := by
      rw [uIcc_of_le (le_trans (min_le_left _ _) (le_max_left _ _))]
      exact ⟨min_le_left _ _, le_max_left _ _⟩
    exact ((hg_int m M).absolutelyContinuousOnInterval_intervalIntegral' h0).mono hsub
  have hfwd_ac : AbsolutelyContinuousOnInterval (forwardStateInt T δ ηBar c α) a b :=
    ((hg_prim.const_smul (1 - Real.exp (-(ηBar + δ) * T))).add
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval).congr fun t _ ↦
      (forwardStateInt_eq_primitive hg_int t).symm
  refine ((hexp_ac.const_smul (1 - Real.exp (-(ηBar + δ) * T))⁻¹).fun_mul hfwd_ac).congr
    fun t _ ↦ ?_
  rw [stateOp_eq_forwardStateInt]; dsimp only; ring

/-- On any open set `U` where `c, w` are continuous, strictly positive, and differentiable outside
a countable set `S`, `α_opt` is differentiable outside a countable set `E` with derivative
`ρ'(t)` on `U ∩ Ω(α_opt) \ E` and `0` on `U \ (Ω(α_opt) ∪ E)`. -/
theorem optControl_differentiable_off_countable {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {U : Set ℝ} (hU : IsOpen U) (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t)
    {S : Set ℝ} (hS : S.Countable)
    (hc_diff : ∀ t ∈ U \ S, DifferentiableAt ℝ c t)
    (hw_diff : ∀ t ∈ U \ S, DifferentiableAt ℝ w t) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∈ U \ E,
      HasDerivAt α_opt
        (α_opt.activeSupport.indicator (deriv (regAuxRho T δ ηBar c w α_opt)) t) t ∧
      DifferentiableAt ℝ α_opt t ∧
      deriv α_opt t =
        α_opt.activeSupport.indicator (deriv (regAuxRho T δ ηBar c w α_opt)) t := by
  let α_opt := optControl T δ ηBar c w h hδ hη
  let E : Set ℝ :=
    S ∪ nonRightLimitPoints α_opt.activeSupport ∪ nonLeftLimitPoints α_opt.activeSupport
  refine ⟨E, (hS.union (countable_nonRightLimitPoints _)).union
    (countable_nonLeftLimitPoints _), fun t ⟨htU, htE⟩ ↦ ?_⟩
  have htS : t ∉ S := fun hm ↦ htE (Or.inl (Or.inl hm))
  have htNR : t ∉ nonRightLimitPoints α_opt.activeSupport := fun hm ↦ htE (Or.inl (Or.inr hm))
  have htNL : t ∉ nonLeftLimitPoints α_opt.activeSupport := fun hm ↦ htE (Or.inr hm)
  have h_has : HasDerivAt α_opt
      (α_opt.activeSupport.indicator (deriv (regAuxRho T δ ηBar c w α_opt)) t) t := by
    by_cases ht_supp : t ∈ α_opt.activeSupport
    · rw [indicator_of_mem ht_supp]
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hU t htU
      have hsub_R : Ico t (t + δ₀) ⊆ U := fun s hs ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsub_L : Ioc (t - δ₀) t ⊆ U := fun s hs ↦ hball <| by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have ht_right : t ∈ closure (α_opt.activeSupport ∩ Ioi t) := by
        by_contra hnot; exact htNR ⟨ht_supp, hnot⟩
      have ht_left : t ∈ closure (α_opt.activeSupport ∩ Iio t) := by
        by_contra hnot; exact htNL ⟨ht_supp, hnot⟩
      exact optControl_hasDerivAt_of_two_sided_limit h hδ hη ht_supp
        (hc_diff t ⟨htU, htS⟩) (hw_diff t ⟨htU, htS⟩) (hc_pos t htU) (hw_pos t htU)
        ⟨δ₀, hδ₀, hc_cont.mono hsub_R, hw_cont.mono hsub_R⟩ ht_right
        ⟨δ₀, hδ₀, hc_cont.mono hsub_L, hw_cont.mono hsub_L⟩ ht_left
    · rw [indicator_of_notMem ht_supp]
      exact α_opt.hasDerivAt_zero_of_notMem_activeSupport ht_supp
  exact ⟨h_has, h_has.differentiableAt, h_has.deriv⟩

/-- Under the hypotheses of `optControl_differentiable_off_countable`, if `c` and `w` are also
absolutely continuous on a closed interval `[a, b] ⊆ U`, then both `α_opt` and the optimal state
`S[α_opt]` are absolutely continuous on `[a, b]`. -/
theorem optControl_ac_on_subinterval {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsExistenceData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    {U : Set ℝ} (hU : IsOpen U) (hc_cont : ContinuousOn c U) (hw_cont : ContinuousOn w U)
    (hc_pos : ∀ t ∈ U, 0 < c t) (hw_pos : ∀ t ∈ U, 0 < w t)
    {S : Set ℝ} (hS : S.Countable)
    (hc_diff : ∀ t ∈ U \ S, DifferentiableAt ℝ c t)
    (hw_diff : ∀ t ∈ U \ S, DifferentiableAt ℝ w t)
    {a b : ℝ} (hab : a ≤ b) (hsub : Icc a b ⊆ U)
    (hc_ac : AbsolutelyContinuousOnInterval c a b)
    (hw_ac : AbsolutelyContinuousOnInterval w a b) :
    let α_opt := optControl T δ ηBar c w h hδ hη
    AbsolutelyContinuousOnInterval α_opt a b ∧
      AbsolutelyContinuousOnInterval (stateOp T δ ηBar c α_opt) a b := by
  let α_opt := optControl T δ ηBar c w h hδ hη
  have hα := optControl_apply_period h hδ hη
  obtain ⟨E, hE_count, hE_diff⟩ :=
    optControl_differentiable_off_countable h hδ hη hU hc_cont hw_cont hc_pos hw_pos hS hc_diff
      hw_diff
  have hcont_both := optControl_continuousOn_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos
  have hα_cont_Icc : ContinuousOn α_opt (Icc a b) := hcont_both.1.mono hsub
  have hc_cont_Icc : ContinuousOn c (Icc a b) := hc_cont.mono hsub
  have hw_cont_Icc : ContinuousOn w (Icc a b) := hw_cont.mono hsub
  have hA_cont : Continuous (forwardStateInt T δ ηBar c α_opt) :=
    forwardStateInt_continuous (c_exp_int δ h α_opt)
  have hB_cont : Continuous (backwardAdjointInt T δ ηBar w α_opt) :=
    backwardAdjointInt_continuous (w_exp_int δ h α_opt)
  let g₁ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (deriv w t / w t - deriv c t / c t)
  let g₂ : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * (1 - Real.exp (-(ηBar + δ) * T)) *
      (c t * Real.exp (α_opt t + δ * t) / forwardStateInt T δ ηBar c α_opt t +
        w t * Real.exp (-(α_opt t) - δ * t) / backwardAdjointInt T δ ηBar w α_opt t) -
      δ
  have hg₁_int : IntervalIntegrable g₁ volume a b := by
    have hw_inv : ContinuousOn (fun t ↦ (w t)⁻¹) (uIcc a b) :=
      (uIcc_of_le hab ▸ hw_cont_Icc).inv₀ fun t ht ↦ (hw_pos t (hsub (uIcc_of_le hab ▸ ht))).ne'
    have hc_inv : ContinuousOn (fun t ↦ (c t)⁻¹) (uIcc a b) :=
      (uIcc_of_le hab ▸ hc_cont_Icc).inv₀ fun t ht ↦ (hc_pos t (hsub (uIcc_of_le hab ▸ ht))).ne'
    have hwc_int : IntervalIntegrable (fun t ↦ deriv w t / w t) volume a b :=
      (hw_ac.intervalIntegrable_deriv.mul_continuousOn hw_inv).congr fun t _ ↦
        (div_eq_mul_inv (deriv w t) (w t)).symm
    have hcc_int : IntervalIntegrable (fun t ↦ deriv c t / c t) volume a b :=
      (hc_ac.intervalIntegrable_deriv.mul_continuousOn hc_inv).congr fun t _ ↦
        (div_eq_mul_inv (deriv c t) (c t)).symm
    exact (hwc_int.sub hcc_int).const_mul (1 / 2 : ℝ)
  have hg₂_int : IntervalIntegrable g₂ volume a b := by
    have hA_ne : ∀ t ∈ Icc a b, forwardStateInt T δ ηBar c α_opt t ≠ 0 :=
      fun t _ ↦ (forwardStateInt_pos h hδ hη α_opt hα t).ne'
    have hB_ne : ∀ t ∈ Icc a b, backwardAdjointInt T δ ηBar w α_opt t ≠ 0 :=
      fun t _ ↦ (backwardAdjointInt_pos (δ := δ) h α_opt hα t).ne'
    have hlin_cont : ContinuousOn (fun t ↦ δ * t) (Icc a b) :=
      (continuous_const.mul continuous_id).continuousOn
    have hexp1 : ContinuousOn (fun t ↦ c t * Real.exp (α_opt t + δ * t) /
        forwardStateInt T δ ηBar c α_opt t) (Icc a b) :=
      (hc_cont_Icc.mul (Real.continuous_exp.comp_continuousOn (hα_cont_Icc.add hlin_cont))).div
        hA_cont.continuousOn hA_ne
    have hexp2 : ContinuousOn (fun t ↦ w t * Real.exp (-(α_opt t) - δ * t) /
        backwardAdjointInt T δ ηBar w α_opt t) (Icc a b) :=
      (hw_cont_Icc.mul
          (Real.continuous_exp.comp_continuousOn (hα_cont_Icc.neg.sub hlin_cont))).div
        hB_cont.continuousOn hB_ne
    have hg₂_cont : ContinuousOn g₂ (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact (continuousOn_const.mul (hexp1.add hexp2)).sub continuousOn_const
    exact hg₂_cont.intervalIntegrable
  have hrhoDeriv_int : IntervalIntegrable (regAuxRhoDeriv T δ ηBar c w α_opt) volume a b :=
    (hg₁_int.add hg₂_int).congr fun t _ ↦ by
      rw [regAuxRhoDeriv_def]; dsimp only [g₁, g₂]; ring
  have h_deriv_int : IntervalIntegrable (deriv α_opt) volume a b := by
    rw [intervalIntegrable_iff] at hrhoDeriv_int ⊢
    refine MeasureTheory.Integrable.mono hrhoDeriv_int
      (measurable_deriv α_opt).aestronglyMeasurable ?_
    have hES_ae : ∀ᵐ t ∂(volume.restrict (uIoc a b)), t ∉ E ∪ S :=
      ae_restrict_of_ae ((hE_count.union hS).ae_notMem volume)
    filter_upwards [hES_ae, ae_restrict_mem measurableSet_uIoc] with t htES ht_uIoc
    have htE : t ∉ E := fun hm ↦ htES (Or.inl hm)
    have htS : t ∉ S := fun hm ↦ htES (Or.inr hm)
    rw [uIoc_of_le hab] at ht_uIoc
    have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self ht_uIoc
    have htU : t ∈ U := hsub ht_Icc
    obtain ⟨_, _, h_eq⟩ := hE_diff t ⟨htU, htE⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h_eq]
    by_cases ht_supp : t ∈ α_opt.activeSupport
    · rw [indicator_of_mem ht_supp,
        deriv_regAuxRho h hδ hη α_opt hα (hc_diff t ⟨htU, htS⟩) (hw_diff t ⟨htU, htS⟩)
          (hc_pos t htU) (hw_pos t htU)
          (optControl_continuousAt_of_isOpen h hδ hη hU hc_cont hw_cont hc_pos hw_pos htU)]
    · rw [indicator_of_notMem ht_supp, abs_zero]
      exact abs_nonneg _
  have hα_ac : AbsolutelyContinuousOnInterval α_opt a b :=
    ac_of_continuousOn_hasDerivAt_off_countable hab hα_cont_Icc hE_count
      (fun t ht ↦ (hE_diff t ⟨hsub (Ioo_subset_Icc_self ht.1), ht.2⟩).2.1) h_deriv_int
  exact ⟨hα_ac, stateOp_ac_of_ac h α_opt hα_ac⟩

/-- Under `IsRegularData`, `optControl` is differentiable outside a countable set with derivative
`ρ'(t)` on `Ω(α_opt) \ E` and `0` outside `Ω(α_opt) ∪ E`. -/
theorem optControl_differentiable_off_countable_of_isRegularData {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let α_opt := optControl T δ ηBar c w h.toIsExistenceData hδ hη
    ∃ E : Set ℝ, E.Countable ∧ ∀ t ∉ E,
      HasDerivAt α_opt
        (α_opt.activeSupport.indicator (deriv (regAuxRho T δ ηBar c w α_opt)) t) t ∧
      DifferentiableAt ℝ α_opt t ∧
      deriv α_opt t =
        α_opt.activeSupport.indicator (deriv (regAuxRho T δ ηBar c w α_opt)) t := by
  obtain ⟨S, hS_count, hS_c, hS_w⟩ := h.exists_countable_diff
  obtain ⟨E, hE_count, hE_diff⟩ := optControl_differentiable_off_countable h.toIsExistenceData
    hδ hη isOpen_univ h.continuous_c.continuousOn h.continuous_w.continuousOn
    (fun t _ ↦ h.c_pos t) (fun t _ ↦ h.w_pos t) hS_count
    (fun t ht ↦ hS_c t ht.2) (fun t ht ↦ hS_w t ht.2)
  exact ⟨E, hE_count, fun t htE ↦ hE_diff t ⟨mem_univ t, htE⟩⟩

/-- Under `IsRegularData`, both `optControl` and the optimal state `S[α_opt]` are absolutely
continuous on every compact interval `[a, b]`. -/
theorem optControl_ac_of_isRegularData {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (h : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) (a b : ℝ) :
    let α_opt := optControl T δ ηBar c w h.toIsExistenceData hδ hη
    AbsolutelyContinuousOnInterval α_opt a b ∧
      AbsolutelyContinuousOnInterval (stateOp T δ ηBar c α_opt) a b := by
  obtain ⟨S, hS_count, hS_c, hS_w⟩ := h.exists_countable_diff
  rcases le_total a b with hab | hba
  · exact optControl_ac_on_subinterval h.toIsExistenceData hδ hη isOpen_univ
      h.continuous_c.continuousOn h.continuous_w.continuousOn
      (fun t _ ↦ h.c_pos t) (fun t _ ↦ h.w_pos t) hS_count
      (fun t ht ↦ hS_c t ht.2) (fun t ht ↦ hS_w t ht.2)
      hab (subset_univ _) (h.c_ac_on a b) (h.w_ac_on a b)
  · obtain ⟨hα, hS⟩ := optControl_ac_on_subinterval h.toIsExistenceData hδ hη isOpen_univ
      h.continuous_c.continuousOn h.continuous_w.continuousOn
      (fun t _ ↦ h.c_pos t) (fun t _ ↦ h.w_pos t) hS_count
      (fun t ht ↦ hS_c t ht.2) (fun t ht ↦ hS_w t ht.2)
      hba (subset_univ _) (h.c_ac_on b a) (h.w_ac_on b a)
    exact ⟨hα.symm, hS.symm⟩

end Papers.arxiv_2502_06267
