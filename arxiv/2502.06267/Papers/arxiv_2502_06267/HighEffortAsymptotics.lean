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

public import Papers.arxiv_2502_06267.PositiveThreshold

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# High-Effort Uniform Asymptotic Limit ($\bar\eta \to \infty$)

This module proves the unconditional uniform convergence proposition in Section 3.3 of Gavish and
Katriel, *"Optimal regulation in a periodic environment: insights from a simple model"*
(`arXiv:2502.06267v2`) under standard Lean axioms, establishing an explicit $O(1 / \bar\eta)$
uniform error bound on $\mathbb{R}$ for $\alpha_{\mathrm{opt}, \bar\eta}(t) / (T \bar\eta)$.

## Main declarations

- `tendstoUniformly_optControl_div_high_effort_bound`: explicit $O(1 / \bar\eta)$ uniform
  approximation bound for $\alpha_{\mathrm{opt}, \bar\eta}(t) / (T \bar\eta)$.
- `tendstoUniformly_optControl_div_high_effort`: uniform convergence on $\mathbb{R}$ of
  $\alpha_{\mathrm{opt}, \bar\eta}(t) / (T \bar\eta)$ to
  $\int_0^t \sqrt{w(s)c(s)}\,ds / \int_0^T \sqrt{w(s)c(s)}\,ds$ as $\bar\eta \to \infty$.

## Source correspondence

- `PeriodicControl_preprint.tex`, §3.3 (Proposition, lines 695–700):
  `tendstoUniformly_optControl_div_high_effort_bound`,
  `tendstoUniformly_optControl_div_high_effort`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal

namespace Papers.arxiv_2502_06267

/-! ### Unconditional high-effort uniform limit $\bar\eta \to \infty$ (§3.3 Proposition) -/

private lemma IsRegularData.exists_uniform_bounds {T : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) :
    ∃ m_c > 0, ∃ M_c > 0, ∃ m_w > 0, ∃ M_w > 0,
      ∀ t : ℝ, m_c ≤ c t ∧ c t ≤ M_c ∧ m_w ≤ w t ∧ w t ≤ M_w := by
  obtain ⟨m_c, hm_c, M_c, hM_c, m_w, hm_w, M_w, hM_w, hbd⟩ :=
    hr.toIsPiecewiseRegularData.exists_bounds
  exact ⟨m_c, hm_c, M_c, hM_c, m_w, hm_w, M_w, hM_w,
    fun t ↦ hbd t (by rw [hr.jumpDiscontinuitySet_empty]; exact notMem_empty t)⟩

private def constEffort {T : ℝ} (hT : 0 < T) {ηBar : ℝ} (hη : 0 < ηBar) :
    PeriodicStieltjes T :=
  PeriodicStieltjes.effortFromDensity hT (fun _ ↦ ηBar) (fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ hη.le) intervalIntegrable_const

private lemma constEffort_apply {T : ℝ} (hT : 0 < T) {ηBar : ℝ} (hη : 0 < ηBar) (r : ℝ) :
    constEffort hT hη r = ηBar * r := by
  dsimp only [constEffort]
  rw [PeriodicStieltjes.effortFromDensity_apply hT (fun _ ↦ ηBar) (fun _ ↦ rfl)
    (Eventually.of_forall fun _ ↦ hη.le) intervalIntegrable_const r,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

private lemma stateOp_constEffort_le {T δ ηBar M_c : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hη : 0 < ηBar) {c : ℝ → ℝ} (hc_le : ∀ t, c t ≤ M_c)
    (hc_int : IntervalIntegrable c volume 0 T) (hc_per : Periodic c T) :
    ∀ t ∈ Icc 0 T, stateOp T δ ηBar c (constEffort hT hη) t ≤ M_c / (ηBar + δ) := fun t ht ↦ by
  let α₀ := constEffort hT hη; have hηδ : 0 < ηBar + δ := add_pos hη hδ
  let E : ℝ := Real.exp (-(ηBar + δ) * T)
  have hden : 0 < 1 - E := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hα₀_eq : ∀ r : ℝ, α₀ r + δ * r = (ηBar + δ) * r := fun r ↦ by
    change constEffort hT hη r + δ * r = _; rw [constEffort_apply]; ring
  have hexp_int : ∀ a b : ℝ, ∫ r in a..b, Real.exp ((ηBar + δ) * r) =
      (Real.exp ((ηBar + δ) * b) - Real.exp ((ηBar + δ) * a)) / (ηBar + δ) := fun a b ↦ by
    have hd : ∀ r ∈ uIcc a b, HasDerivAt (fun x ↦ Real.exp ((ηBar + δ) * x) / (ηBar + δ))
        (Real.exp ((ηBar + δ) * r)) r := fun r _ ↦
      (((hasDerivAt_id r).const_mul (ηBar + δ)).exp.div_const (ηBar + δ)).congr_deriv
        (by simp [mul_one]; field_simp [hηδ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
    ring
  have hce := intervalIntegrable_mul_exp_of_monotone δ
    (hc_per.intervalIntegrable₀ hT.ne' hc_int 0 T) α₀.mono
  have he_int : ∀ a b : ℝ, IntervalIntegrable (fun r ↦ M_c * Real.exp ((ηBar + δ) * r))
      volume a b := fun a b ↦ ((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).intervalIntegrable a b).const_mul M_c
  have hi1 : ∫ r in (0 : ℝ)..t, c r * Real.exp (α₀ r + δ * r) ≤
      M_c * ((Real.exp ((ηBar + δ) * t) - 1) / (ηBar + δ)) :=
    (intervalIntegral.integral_mono_on ht.1
      (hce.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le]))) (he_int 0 t)
      fun r _ ↦ by
        rw [hα₀_eq r]
        exact mul_le_mul_of_nonneg_right (hc_le r) (Real.exp_pos _).le).trans_eq
      (by rw [intervalIntegral.integral_const_mul, hexp_int 0 t, mul_zero, Real.exp_zero])
  have hi2 : ∫ r in t..T, c r * Real.exp (α₀ r + δ * r) ≤
      M_c * ((Real.exp ((ηBar + δ) * T) - Real.exp ((ηBar + δ) * t)) / (ηBar + δ)) :=
    (intervalIntegral.integral_mono_on ht.2
      (hce.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT.le]) right_mem_uIcc)) (he_int t T)
      fun r _ ↦ by
        rw [hα₀_eq r]
        exact mul_le_mul_of_nonneg_right (hc_le r) (Real.exp_pos _).le).trans_eq
      (by rw [intervalIntegral.integral_const_mul, hexp_int t T])
  have hc1 : Real.exp (-(ηBar + δ) * t) * Real.exp ((ηBar + δ) * t) = 1 := by
    rw [← Real.exp_add, show -(ηBar + δ) * t + (ηBar + δ) * t = 0 by ring, Real.exp_zero]
  have hc2 : E * Real.exp ((ηBar + δ) * T) = 1 := by
    rw [← Real.exp_add, show -(ηBar + δ) * T + (ηBar + δ) * T = 0 by ring, Real.exp_zero]
  have hmul : Real.exp (-(ηBar + δ) * t) * ((Real.exp ((ηBar + δ) * t) - 1) +
      E * (Real.exp ((ηBar + δ) * T) - Real.exp ((ηBar + δ) * t))) = 1 - E := by
    calc _ = (1 - E) * (Real.exp (-(ηBar + δ) * t) * Real.exp ((ηBar + δ) * t)) -
          Real.exp (-(ηBar + δ) * t) +
          Real.exp (-(ηBar + δ) * t) * (E * Real.exp ((ηBar + δ) * T)) := by ring
      _ = 1 - E := by rw [hc1, hc2]; ring
  have hαt : -(α₀ t) - δ * t = -(ηBar + δ) * t := by linarith [hα₀_eq t]
  rw [stateOp_def]
  change Real.exp (-(α₀ t) - δ * t) / (1 - E) *
      ((∫ r in (0 : ℝ)..t, c r * Real.exp (α₀ r + δ * r)) +
        E * ∫ r in t..T, c r * Real.exp (α₀ r + δ * r)) ≤ M_c / (ηBar + δ)
  rw [hαt]
  refine (mul_le_mul_of_nonneg_left (add_le_add hi1 (mul_le_mul_of_nonneg_left hi2
    (Real.exp_pos _).le)) (div_nonneg (Real.exp_pos _).le hden.le)).trans_eq ?_
  calc _ = (M_c / (ηBar + δ)) / (1 - E) * (Real.exp (-(ηBar + δ) * t) *
        ((Real.exp ((ηBar + δ) * t) - 1) +
          E * (Real.exp ((ηBar + δ) * T) - Real.exp ((ηBar + δ) * t)))) := by ring
    _ = M_c / (ηBar + δ) := by rw [hmul, div_mul_cancel₀ _ hden.ne']

private lemma integral_stateOp_optControl_le {T δ ηBar M_c m_w : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hm_w : 0 < m_w) (hc_le : ∀ t, c t ≤ M_c) (hw_ge : ∀ t, m_w ≤ w t) :
    ∫ t in (0 : ℝ)..T,
        stateOp T δ ηBar c (optControl T δ ηBar c w hr.toIsExistenceData hδ hη) t ≤
      (M_c * (∫ t in (0 : ℝ)..T, w t) / m_w) / (ηBar + δ) := by
  have hT := hr.period_pos; have hex := hr.toIsExistenceData
  let α_opt := optControl T δ ηBar c w hex hδ hη; let α₀ := constEffort hT hη
  have hα₀T : α₀ T = T * ηBar := by
    change constEffort hT hη T = _; rw [constEffort_apply, mul_comm]
  have hcost_le :=
    ((isOptimal_iff T δ ηBar c w α_opt).mp (optControl_isOptimal hex hδ hη)).2 α₀ hα₀T
  have hS₀_le := stateOp_constEffort_le hT hδ hη hc_le hex.c_integrable hr.c_periodic
  have hcost₀_le :
      costFunctional T δ ηBar c w α₀ ≤ (M_c / (ηBar + δ)) * ∫ t in (0 : ℝ)..T, w t := by
    rw [costFunctional_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hT.le (mul_stateOp_intervalIntegrable hT hδ hη
      hr.c_periodic hex.c_integrable hex.c_ae_nonneg hex.w_integrable α₀ hα₀T)
      (hex.w_integrable.const_mul _) fun t ht ↦ ?_
    rw [mul_comm (M_c / (ηBar + δ))]
    exact mul_le_mul_of_nonneg_left (hS₀_le t ht) (hr.w_pos t).le
  have hm_w_le : m_w * ∫ t in (0 : ℝ)..T, stateOp T δ ηBar c α_opt t ≤
      costFunctional T δ ηBar c w α_opt := by
    rw [costFunctional_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT.le
      (((optControl_ac_of_isRegularData hr hδ hη 0 T).2.continuousOn.intervalIntegrable).const_mul
        m_w) (mul_stateOp_intervalIntegrable hT hδ hη hr.c_periodic hex.c_integrable
        hex.c_ae_nonneg hex.w_integrable α_opt (optControl_apply_period hex hδ hη))
      fun t ht ↦ mul_le_mul_of_nonneg_right (hw_ge t)
        (stateOp_nonneg hT hδ hη hex.c_ae_nonneg ht)
  have htot := hm_w_le.trans (hcost_le.trans hcost₀_le); have hηδ : 0 < ηBar + δ := add_pos hη hδ
  rw [le_div_iff₀ hηδ, le_div_iff₀ hm_w]
  calc (∫ t in (0 : ℝ)..T, stateOp T δ ηBar c α_opt t) * (ηBar + δ) * m_w
      = (m_w * ∫ t in (0 : ℝ)..T, stateOp T δ ηBar c α_opt t) * (ηBar + δ) := by ring
    _ ≤ (M_c / (ηBar + δ) * ∫ t in (0 : ℝ)..T, w t) * (ηBar + δ) :=
        mul_le_mul_of_nonneg_right htot hηδ.le
    _ = M_c * (∫ t in (0 : ℝ)..T, w t) := by
        rw [mul_comm (M_c / (ηBar + δ)), mul_assoc, div_mul_cancel₀ _ hηδ.ne', mul_comm]

private lemma high_effort_resource_identity {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    let S_opt := stateOp T δ ηBar c α_opt; let Ω := α_opt.activeSupport
    let lam := mainLambda T δ ηBar c w hr hδ hη
    let L : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t + δ
    ∫ t in Ioc 0 T \ Ω, c t =
      δ * (∫ t in (0 : ℝ)..T, S_opt t) -
        lam * ∫ t in Ω ∩ Ioc 0 T, Real.sqrt (c t / w t) * L t := by
  intro α_opt S_opt Ω lam L
  have hT := hr.period_pos; have hex := hr.toIsExistenceData
  have hlam_pos := mainLambda_pos hr hδ hη
  obtain ⟨hα_ac, hS_ac⟩ := optControl_ac_of_isRegularData hr hδ hη 0 T
  have hS_per := stateOp_periodic_of_periodicStieltjes (δ := δ) hT hr.c_periodic hex.c_integrable
    α_opt (optControl_apply_period hex hδ hη)
  obtain ⟨_, _, h_ae, h_st⟩ := optControl_continuous_characterization hr hδ hη
  have heta_int : IntervalIntegrable (etaOpt T δ ηBar c w hr hδ hη) volume 0 T :=
    hα_ac.intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae h_ae)
  obtain ⟨_, _, hae_ode, _⟩ := optControl_stateOp_hasDerivAt_ae_on_subinterval
    hr.toIsPiecewiseRegularData hδ hη hT.le
    (by rw [hr.jumpDiscontinuitySet_empty, compl_empty]; exact subset_univ _)
  have hIoc_ae : ∀ᵐ t, t ∈ uIoc 0 T →
      HasDerivAt S_opt (c t - (etaOpt T δ ηBar c w hr hδ hη t + δ) * S_opt t) t := by
    rw [uIoc_of_le hT.le]
    filter_upwards [hae_ode, h_ae, compl_mem_ae_iff.mpr (measure_singleton T)] with
      t ht_ode ht_eta htT ht_Ioc
    rw [← ht_eta]; exact ht_ode ⟨ht_Ioc.1, lt_of_le_of_ne ht_Ioc.2 htT⟩
  have hres := resource_extraction_identity hex.c_integrable heta_int hS_per hS_ac hIoc_ae
  have hΩ_meas : MeasurableSet Ω := α_opt.isClosed_activeSupport.measurableSet
  have hL_int : IntervalIntegrable L volume 0 T :=
    ((hr.deriv_log_costRatio_intervalIntegrable 0 T).const_mul (1 / 2)).add intervalIntegrable_const
  have h_pt : ∀ t : ℝ, c t - etaOpt T δ ηBar c w hr hδ hη t * S_opt t =
      Ω.indicator (fun s ↦ lam * Real.sqrt (c s / w s) * L s) t + Ωᶜ.indicator c t := fun t ↦ by
    by_cases ht : t ∈ Ω
    · have hS_t := h_st t ht
      dsimp only [S_opt]
      rw [indicator_of_mem ht, indicator_of_notMem (not_not.mpr ht), add_zero,
        etaOpt_of_mem T δ ηBar c w hr hδ hη ht, hS_t, etaStar_apply]
      have hwc_eq : Real.sqrt (w t * c t) * Real.sqrt (c t / w t) = c t :=
        (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (hr.c_pos t).le).mp <| by
          rw [mul_pow, Real.sq_sqrt (mul_pos (hr.w_pos t) (hr.c_pos t)).le,
            Real.sq_sqrt (div_pos (hr.c_pos t) (hr.w_pos t)).le]; field_simp [(hr.w_pos t).ne']
      have h_alg : ((1 / lam) * Real.sqrt (w t * c t) -
            (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t - δ) *
          (lam * Real.sqrt (c t / w t)) = (Real.sqrt (w t * c t) * Real.sqrt (c t / w t)) *
          (lam / lam) - lam * Real.sqrt (c t / w t) * L t := by dsimp only [L]; ring
      rw [h_alg, div_self hlam_pos.ne', mul_one, hwc_eq]; ring
    · rw [indicator_of_notMem ht, indicator_of_mem ht, zero_add,
        etaOpt_of_notMem T δ ηBar c w hr hδ hη ht, zero_mul, sub_zero]
  have hr_cont : Continuous (fun s ↦ lam * Real.sqrt (c s / w s)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (hr.continuous_c.div hr.continuous_w
      fun s ↦ (hr.w_pos s).ne'))
  have h1_int : IntegrableOn (Ω.indicator (fun s ↦ lam * Real.sqrt (c s / w s) * L s))
      (Ioc 0 T) volume :=
    (show IntegrableOn (fun s ↦ (lam * Real.sqrt (c s / w s)) * L s) (Ioc 0 T) volume by
      simpa only [uIoc_of_le hT.le] using
        (hL_int.continuousOn_mul hr_cont.continuousOn).1).indicator hΩ_meas
  have h2_int : IntegrableOn (Ωᶜ.indicator c) (Ioc 0 T) volume :=
    (show IntegrableOn c (Ioc 0 T) volume by
      simpa only [uIoc_of_le hT.le] using hex.c_integrable.1).indicator hΩ_meas.compl
  have h_sub_int : ∫ t in (0 : ℝ)..T, (c t - etaOpt T δ ηBar c w hr hδ hη t * S_opt t) =
      δ * ∫ t in (0 : ℝ)..T, S_opt t := by
    rw [intervalIntegral.integral_sub hex.c_integrable
      (heta_int.mul_continuousOn hS_ac.continuousOn), hres]; ring
  have hsdiff : Ioc 0 T ∩ Ωᶜ = Ioc 0 T \ Ω := by ext; simp [Set.sdiff_eq]
  rw [intervalIntegral.integral_of_le hT.le, integral_congr_ae (ae_of_all _ h_pt),
    integral_add h1_int h2_int, setIntegral_indicator hΩ_meas,
    setIntegral_indicator hΩ_meas.compl, inter_comm (Ioc 0 T) Ω, hsdiff] at h_sub_int
  have hmul_c : ∫ t in Ω ∩ Ioc 0 T, lam * Real.sqrt (c t / w t) * L t =
      lam * ∫ t in Ω ∩ Ioc 0 T, Real.sqrt (c t / w t) * L t := by
    simp_rw [mul_assoc]; exact MeasureTheory.integral_const_mul lam _
  rw [hmul_c] at h_sub_int; linarith

private lemma sqrt_wc_integrableOn_Ioc {T : ℝ} {c w : ℝ → ℝ} (hr : IsRegularData T c w) (u : ℝ) :
    IntegrableOn (fun s ↦ Real.sqrt (w s * c s)) (Ioc 0 u) volume :=
  (Real.continuous_sqrt.comp (hr.continuous_w.mul
    hr.continuous_c)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma integral_sqrt_diff_le {T : ℝ} {c w : ℝ → ℝ} (hr : IsRegularData T c w)
    {Ω : Set ℝ} (hΩ : MeasurableSet Ω) {M_sqrt : ℝ}
    (hsqrt_le : ∀ s : ℝ, Real.sqrt (w s * c s) ≤ M_sqrt) {u : ℝ} (hu : u ∈ Icc 0 T) :
    0 ≤ (∫ s in (0 : ℝ)..u, Real.sqrt (w s * c s)) -
        (∫ s in Ω ∩ Ioc 0 u, Real.sqrt (w s * c s)) ∧
      (∫ s in (0 : ℝ)..u, Real.sqrt (w s * c s)) -
          (∫ s in Ω ∩ Ioc 0 u, Real.sqrt (w s * c s)) ≤
        M_sqrt * (volume (Ioc 0 T \ Ω)).toReal := by
  have hT := hr.period_pos
  have hsub_eq : (∫ s in (0 : ℝ)..u, Real.sqrt (w s * c s)) -
      (∫ s in Ω ∩ Ioc 0 u, Real.sqrt (w s * c s)) =
      ∫ s in Ioc 0 u \ Ω, Real.sqrt (w s * c s) := by
    rw [intervalIntegral.integral_of_le hu.1,
      ← integral_inter_add_sdiff hΩ (sqrt_wc_integrableOn_Ioc hr u), inter_comm (Ioc 0 u) Ω]; ring
  have hdiff_lt : volume (Ioc 0 T \ Ω) < ∞ :=
    (measure_mono sdiff_subset).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hsqrt_T : IntegrableOn (fun s ↦ Real.sqrt (w s * c s)) (Ioc 0 T \ Ω) volume :=
    (sqrt_wc_integrableOn_Ioc hr T).mono_set sdiff_subset
  have hconst : M_sqrt * (volume (Ioc 0 T \ Ω)).toReal = ∫ _ in Ioc 0 T \ Ω, M_sqrt := by
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
  refine ⟨hsub_eq ▸ setIntegral_nonneg (measurableSet_Ioc.diff hΩ) fun _ _ ↦ Real.sqrt_nonneg _,
    hsub_eq ▸ (setIntegral_mono_set hsqrt_T (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
      (Eventually.of_forall fun _ hx ↦
        sdiff_subset_sdiff_left (Ioc_subset_Ioc_right hu.2) hx)).trans ?_⟩
  rw [hconst]
  exact setIntegral_mono hsqrt_T (integrableOn_const hdiff_lt.ne) hsqrt_le

private lemma high_effort_explicit_rate {T δ : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) :
    let I := ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)
    ∃ C > 0, ∃ M₀ > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), M₀ ≤ ηBar → ∀ t : ℝ,
      |optControl T δ ηBar c w hr.toIsExistenceData hδ hη t / (T * ηBar) -
        (∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)) / I| ≤ C / ηBar := by
  intro I
  have hT := hr.period_pos; have hex := hr.toIsExistenceData; have hI_pos := hr.integral_sqrt_pos
  obtain ⟨m_c, hm_c, M_c, hM_c, m_w, hm_w, M_w, hM_w, hbd⟩ := hr.exists_uniform_bounds
  let L : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * deriv (fun s ↦ Real.log (c s / w s)) t + δ
  have hD_int := hr.deriv_log_costRatio_intervalIntegrable 0 T
  have hL_int : IntervalIntegrable L volume 0 T :=
    (hD_int.const_mul (1 / 2)).add intervalIntegrable_const
  let C_D := (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, |deriv (fun s ↦ Real.log (c s / w s)) t|
  let C_L := ∫ t in (0 : ℝ)..T, |L t|; let W_tot := ∫ t in (0 : ℝ)..T, w t
  let M_ratio := Real.sqrt (M_c / m_w); let M_sqrt := Real.sqrt (M_w * M_c)
  have hCD_nn : 0 ≤ C_D := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _)
  have hCL_nn : 0 ≤ C_L := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _
  have hW_pos := hex.integral_w_pos
  have hMr_nn : 0 ≤ M_ratio := Real.sqrt_nonneg _; have hMs_nn : 0 ≤ M_sqrt := Real.sqrt_nonneg _
  let K₁ := M_c * W_tot / m_w; let C_vol := (δ * K₁ + (2 * I / T) * M_ratio * C_L) / m_c
  let C₂ := M_sqrt * C_vol + (2 * (δ * T + C_D) * I) / T
  let C_unif := (2 / I) * M_sqrt * C_vol + (2 / I) * C₂ + C_L / T + 1
  have hC_pos : 0 < C_unif := by
    have h1 : 0 ≤ (2 / I) * M_sqrt * C_vol := by positivity
    have h2 : 0 ≤ (2 / I) * C₂ := by positivity
    have h3 : 0 ≤ C_L / T := div_nonneg hCL_nn hT.le; linarith
  let M₀ := max (2 * (C_D + 1) / T) (2 * (C₂ + 1) / I)
  refine ⟨C_unif, hC_pos, M₀, lt_of_lt_of_le (div_pos (by positivity) hT) (le_max_left _ _),
    fun ηBar hη hM₀ t ↦ ?_⟩
  have hCD_bound : 2 * (C_D + 1) ≤ T * ηBar := by
    have hle := (le_max_left (2 * (C_D + 1) / T) (2 * (C₂ + 1) / I)).trans hM₀
    rwa [div_le_iff₀ hT, mul_comm ηBar T] at hle
  have hC2_bound : C₂ / ηBar ≤ I / 2 := by
    have hmul := (div_le_iff₀ hI_pos).mp
      ((le_max_right (2 * (C_D + 1) / T) (2 * (C₂ + 1) / I)).trans hM₀)
    rw [div_le_iff₀ hη]; linarith
  let α_opt := optControl T δ ηBar c w hex hδ hη; let S_opt := stateOp T δ ηBar c α_opt
  let Ω := α_opt.activeSupport; let lam := mainLambda T δ ηBar c w hr hδ hη
  have hΩ_meas : MeasurableSet Ω := α_opt.isClosed_activeSupport.measurableSet
  have hIoc_eq_Icc : (Ω ∩ Ioc 0 T : Set ℝ) =ᵐ[volume] Ω ∩ Icc 0 T :=
    EventuallyEqSet.inter EventuallyEqSet.rfl Ioc_ae_eq_Icc
  let N_lam := ∫ s in Ω ∩ Icc 0 T, Real.sqrt (w s * c s)
  let D_lam := T * ηBar + δ * (volume (Ω ∩ Ico 0 T)).toReal +
    (1 / 2 : ℝ) * ∫ s in Ω ∩ Icc 0 T, deriv (fun r ↦ Real.log (c r / w r)) s
  have hlam_eq : lam = N_lam / D_lam := mainLambda_def T δ ηBar c w hr hδ hη
  have hD_abs :
      |(1 / 2 : ℝ) * ∫ s in Ω ∩ Icc 0 T, deriv (fun r ↦ Real.log (c r / w r)) s| ≤ C_D := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((MeasureTheory.norm_integral_le_integral_norm
      (fun r ↦ deriv (fun s ↦ Real.log (c s / w s)) r)).trans ?_) (by positivity)
    rw [← setIntegral_congr_set hIoc_eq_Icc, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_set (by simpa [uIoc_of_le hT.le] using (intervalIntegrable_iff.mp
      hD_int.abs)) (ae_of_all _ fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.2)
  have hD_lo : (1 / 2 : ℝ) * (T * ηBar) ≤ D_lam := by
    have h1 := neg_le_of_abs_le hD_abs
    have h2 : 0 ≤ δ * (volume (Ω ∩ Ico 0 T)).toReal := mul_nonneg hδ.le ENNReal.toReal_nonneg
    dsimp only [D_lam]; linarith
  have hD_pos : 0 < D_lam := lt_of_lt_of_le (by positivity) hD_lo
  have hN_le : N_lam ≤ I := by
    dsimp only [N_lam, I]
    rw [← setIntegral_congr_set hIoc_eq_Icc, intervalIntegral.integral_of_le hT.le]
    exact setIntegral_mono_set (sqrt_wc_integrableOn_Ioc hr T)
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.2)
  have hlam_ub : lam ≤ 2 * I / (T * ηBar) := by
    rw [hlam_eq, div_le_div_iff₀ hD_pos (mul_pos hT hη)]
    calc N_lam * (T * ηBar) ≤ I * (T * ηBar) := mul_le_mul_of_nonneg_right hN_le (mul_pos hT hη).le
      _ = (2 * I) * ((1 / 2 : ℝ) * (T * ηBar)) := by ring
      _ ≤ (2 * I) * D_lam := mul_le_mul_of_nonneg_left hD_lo (by positivity)
  have hres := high_effort_resource_identity hr hδ hη; dsimp only at hres
  have hS_le := integral_stateOp_optControl_le hr hδ hη hm_w (fun s ↦ (hbd s).2.1)
    (fun s ↦ (hbd s).2.2.1)
  have hL_abs_int : IntegrableOn (fun s ↦ |L s|) (Ioc 0 T) volume := by
    simpa only [uIoc_of_le hT.le, Real.norm_eq_abs] using intervalIntegrable_iff.mp hL_int.abs
  have hL_term : |∫ s in Ω ∩ Ioc 0 T, Real.sqrt (c s / w s) * L s| ≤ M_ratio * C_L := by
    have hr_cont : Continuous (fun s ↦ Real.sqrt (c s / w s)) :=
      Real.continuous_sqrt.comp (hr.continuous_c.div hr.continuous_w fun s ↦ (hr.w_pos s).ne')
    have h_int1 : IntegrableOn (fun s ↦ |Real.sqrt (c s / w s) * L s|) (Ω ∩ Ioc 0 T) volume :=
      (by simpa only [uIoc_of_le hT.le, Real.norm_eq_abs, mul_comm (L _)] using
        intervalIntegrable_iff.mp (hL_int.continuousOn_mul hr_cont.continuousOn).abs :
        IntegrableOn (fun s ↦ |Real.sqrt (c s / w s) * L s|) (Ioc 0 T) volume).mono_set
        inter_subset_right
    have h_abs_le := setIntegral_mono h_int1
      ((hL_abs_int.mono_set inter_subset_right).const_mul M_ratio) fun s ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (div_le_div₀ hM_c.le (hbd s).2.1 hm_w (hbd s).2.2.1)) (abs_nonneg _)
    have h_set_le : ∫ s in Ω ∩ Ioc 0 T, M_ratio * |L s| ≤ M_ratio * C_L := by
      rw [MeasureTheory.integral_const_mul]; refine mul_le_mul_of_nonneg_left ?_ hMr_nn
      dsimp only [C_L]; rw [intervalIntegral.integral_of_le hT.le]
      exact setIntegral_mono_set hL_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ hx ↦ hx.2)
    exact (MeasureTheory.norm_integral_le_integral_norm
      (fun s ↦ Real.sqrt (c s / w s) * L s)).trans (h_abs_le.trans h_set_le)
  have hS_term : δ * (∫ s in (0 : ℝ)..T, S_opt s) ≤ δ * K₁ / ηBar :=
    (mul_le_mul_of_nonneg_left (hS_le.trans (div_le_div_of_nonneg_left (by positivity) hη
      (by linarith))) hδ.le).trans_eq (by ring)
  have hlamL_term : -(lam * ∫ s in Ω ∩ Ioc 0 T, Real.sqrt (c s / w s) * L s) ≤
      ((2 * I / T) * M_ratio * C_L) / ηBar := by
    have hlam_pos := mainLambda_pos hr hδ hη
    have habs : |lam * ∫ s in Ω ∩ Ioc 0 T, Real.sqrt (c s / w s) * L s| ≤ lam * (M_ratio * C_L) :=
      by rw [abs_mul, abs_of_pos hlam_pos]; exact mul_le_mul_of_nonneg_left hL_term hlam_pos.le
    exact ((neg_le_abs _).trans habs).trans
      ((mul_le_mul_of_nonneg_right hlam_ub (mul_nonneg hMr_nn hCL_nn)).trans_eq (by ring))
  have hc_int_diff :
      ∫ s in Ioc 0 T \ Ω, c s ≤ (δ * K₁ + (2 * I / T) * M_ratio * C_L) / ηBar := by
    change ∫ t in Ioc 0 T \ Ω, c t ≤ _; rw [hres]
    exact (add_le_add hS_term hlamL_term).trans_eq (by ring)
  have hvol_diff : (volume (Ioc 0 T \ Ω)).toReal ≤ C_vol / ηBar := by
    have hdiff_lt : volume (Ioc 0 T \ Ω) < ∞ :=
      (measure_mono sdiff_subset).trans_lt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    have hconst : m_c * (volume (Ioc 0 T \ Ω)).toReal = ∫ _ in Ioc 0 T \ Ω, m_c := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
    have hm_le : m_c * (volume (Ioc 0 T \ Ω)).toReal ≤ ∫ s in Ioc 0 T \ Ω, c s := by
      rw [hconst]
      exact setIntegral_mono (integrableOn_const hdiff_lt.ne)
        ((show IntegrableOn c (Ioc 0 T) volume by
          simpa only [uIoc_of_le hT.le] using hex.c_integrable.1).mono_set sdiff_subset)
        fun s ↦ (hbd s).1
    exact ((le_div_iff₀ hm_c).mpr (by linarith)).trans
      ((div_le_div_of_nonneg_right hc_int_diff hm_c.le).trans_eq (by dsimp only [C_vol]; ring))
  have hsqrt_le : ∀ s : ℝ, Real.sqrt (w s * c s) ≤ M_sqrt := fun s ↦
    Real.sqrt_le_sqrt (mul_le_mul (hbd s).2.2.2 (hbd s).2.1 (hr.c_pos s).le (by positivity))
  have hI_sub_N : 0 ≤ I - N_lam ∧ I - N_lam ≤ M_sqrt * C_vol / ηBar := by
    have h := integral_sqrt_diff_le hr hΩ_meas hsqrt_le ⟨hT.le, le_rfl⟩
    rw [setIntegral_congr_set hIoc_eq_Icc] at h
    exact ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_left hvol_diff hMs_nn).trans_eq (by ring))⟩
  have hD_err : |D_lam - T * ηBar| ≤ δ * T + C_D := by
    have hvol_le : (volume (Ω ∩ Ico 0 T)).toReal ≤ T := by
      have h := ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)
        (measure_mono (inter_subset_right : Ω ∩ Ico 0 T ⊆ Ico 0 T))
      rwa [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hT.le] at h
    rw [show D_lam - T * ηBar = δ * (volume (Ω ∩ Ico 0 T)).toReal +
        (1 / 2 : ℝ) * ∫ s in Ω ∩ Icc 0 T, deriv (fun r ↦ Real.log (c r / w r)) s by
      dsimp only [D_lam]; ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ hD_abs)
    rw [abs_of_nonneg (mul_nonneg hδ.le ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_left hvol_le hδ.le
  have hlam_rate : |T * ηBar * lam - I| ≤ C₂ / ηBar := by
    have h1 : |N_lam - I| ≤ M_sqrt * C_vol / ηBar := by
      rw [abs_sub_comm, abs_of_nonneg hI_sub_N.1]; exact hI_sub_N.2
    have hN_nn : 0 ≤ N_lam :=
      setIntegral_nonneg (hΩ_meas.inter measurableSet_Icc) fun _ _ ↦ Real.sqrt_nonneg _
    have h2 : |N_lam * ((T * ηBar - D_lam) / D_lam)| ≤ ((2 * (δ * T + C_D) * I) / T) / ηBar := by
      rw [abs_mul, abs_of_nonneg hN_nn, abs_div, abs_of_pos hD_pos, abs_sub_comm]
      calc N_lam * (|D_lam - T * ηBar| / D_lam)
          ≤ I * ((δ * T + C_D) / ((1 / 2 : ℝ) * (T * ηBar))) :=
            mul_le_mul hN_le (div_le_div₀ (by positivity) hD_err (by positivity) hD_lo)
              (div_nonneg (abs_nonneg _) hD_pos.le) hI_pos.le
        _ = ((2 * (δ * T + C_D) * I) / T) / ηBar := by field_simp [hT.ne', hη.ne']
    rw [show T * ηBar * lam - I = (N_lam - I) + N_lam * ((T * ηBar - D_lam) / D_lam) from by
      rw [hlam_eq]; field_simp [hD_pos.ne']; ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [C₂]; ring))
  have hlam_lo : I / 2 ≤ T * ηBar * lam := by linarith [neg_le_of_abs_le hlam_rate, hC2_bound]
  have hlam_inv_err : |1 / (T * ηBar * lam) - 1 / I| ≤ (2 / I) * C₂ / ηBar / I := by
    have hlam_pos := mainLambda_pos hr hδ hη
    have hlam_ne : lam ≠ 0 := hlam_pos.ne'; have hI_ne : I ≠ 0 := hI_pos.ne'
    rw [show 1 / (T * ηBar * lam) - 1 / I = (I - T * ηBar * lam) / (T * ηBar * lam * I) by
        field_simp,
      abs_div, abs_sub_comm, abs_of_pos (mul_pos (mul_pos (mul_pos hT hη) hlam_pos) hI_pos)]
    calc |T * ηBar * lam - I| / (T * ηBar * lam * I)
        ≤ (C₂ / ηBar) / ((I / 2) * I) := div_le_div₀ (by positivity) hlam_rate (by positivity)
          (mul_le_mul_of_nonneg_right hlam_lo hI_pos.le)
      _ = (2 / I) * C₂ / ηBar / I := by field_simp [hI_pos.ne', hη.ne']
  have hIcc_bound : ∀ u ∈ Icc 0 T,
      |α_opt u / (T * ηBar) - (∫ s in (0 : ℝ)..u, Real.sqrt (w s * c s)) / I| ≤
        C_unif / ηBar := fun u hu ↦ by
    obtain ⟨_, h_int, _, _⟩ := optControl_continuous_characterization hr hδ hη
    have h_split_u : α_opt u = (1 / lam) * (∫ s in Ω ∩ Ioc 0 u, Real.sqrt (w s * c s)) -
        ∫ s in Ω ∩ Ioc 0 u, L s := by
      have h_eq_ind : ∀ s : ℝ, etaOpt T δ ηBar c w hr hδ hη s =
          Ω.indicator (fun r ↦ (1 / lam) * Real.sqrt (w r * c r) - L r) s := fun s ↦ by
        by_cases hs : s ∈ Ω
        · rw [indicator_of_mem hs, etaOpt_of_mem T δ ηBar c w hr hδ hη hs, etaStar_apply]
          dsimp only [L]; ring
        · rw [indicator_of_notMem hs, etaOpt_of_notMem T δ ηBar c w hr hδ hη hs]
      rw [h_int u, intervalIntegral.integral_of_le hu.1,
        integral_congr_ae (ae_of_all _ h_eq_ind), setIntegral_indicator hΩ_meas,
        inter_comm (Ioc 0 u) Ω, integral_sub
          (((sqrt_wc_integrableOn_Ioc hr u).mono_set inter_subset_right).const_mul (1 / lam))
          ((by simpa only [uIoc_of_le hT.le] using hL_int.1 :
            IntegrableOn L (Ioc 0 T) volume).mono_set
            (inter_subset_right.trans (Ioc_subset_Ioc_right hu.2))),
        MeasureTheory.integral_const_mul]
    let I_u := ∫ s in (0 : ℝ)..u, Real.sqrt (w s * c s)
    let N_u := ∫ s in Ω ∩ Ioc 0 u, Real.sqrt (w s * c s)
    have hI_u_nn : 0 ≤ I_u := intervalIntegral.integral_nonneg hu.1 fun _ _ ↦ Real.sqrt_nonneg _
    have hI_u_le : I_u ≤ I := intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
      ((Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)).intervalIntegrable 0 T)
    have hNu_err : |N_u - I_u| ≤ M_sqrt * C_vol / ηBar := by
      have h := integral_sqrt_diff_le hr hΩ_meas hsqrt_le hu
      rw [abs_sub_comm, abs_of_nonneg h.1]
      exact h.2.trans ((mul_le_mul_of_nonneg_left hvol_diff hMs_nn).trans_eq (by ring))
    have hL_u : |∫ s in Ω ∩ Ioc 0 u, L s| ≤ C_L := by
      refine (MeasureTheory.norm_integral_le_integral_norm L).trans ?_
      dsimp only [C_L]; rw [intervalIntegral.integral_of_le hT.le]
      exact setIntegral_mono_set hL_abs_int (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun _ hx ↦ ⟨hx.2.1, hx.2.2.trans hu.2⟩)
    have h_alg_u : α_opt u / (T * ηBar) - I_u / I =
        (N_u - I_u) / (T * ηBar * lam) + I_u * (1 / (T * ηBar * lam) - 1 / I) -
          (∫ s in Ω ∩ Ioc 0 u, L s) / (T * ηBar) := by
      rw [h_split_u]; dsimp only [N_u]
      have hTη_ne := (mul_pos hT hη).ne'; have hlam_ne := (mainLambda_pos hr hδ hη).ne'
      field_simp [hTη_ne, hlam_ne, hI_pos.ne']; ring
    have ht1 : |(N_u - I_u) / (T * ηBar * lam)| ≤ ((2 / I) * M_sqrt * C_vol) / ηBar := by
      rw [abs_div, abs_of_pos (mul_pos (mul_pos hT hη) (mainLambda_pos hr hδ hη))]
      calc |N_u - I_u| / (T * ηBar * lam)
          ≤ (M_sqrt * C_vol / ηBar) / (I / 2) :=
            div_le_div₀ (by positivity) hNu_err (by positivity) hlam_lo
        _ = ((2 / I) * M_sqrt * C_vol) / ηBar := by field_simp [hI_pos.ne', hη.ne']
    have ht2 : |I_u * (1 / (T * ηBar * lam) - 1 / I)| ≤ ((2 / I) * C₂) / ηBar := by
      rw [abs_mul, abs_of_nonneg hI_u_nn]
      calc I_u * |1 / (T * ηBar * lam) - 1 / I|
          ≤ I * ((2 / I) * C₂ / ηBar / I) :=
            mul_le_mul hI_u_le hlam_inv_err (abs_nonneg _) hI_pos.le
        _ = ((2 / I) * C₂) / ηBar := by field_simp [hI_pos.ne', hη.ne']
    have ht3 : |(∫ s in Ω ∩ Ioc 0 u, L s) / (T * ηBar)| ≤ (C_L / T) / ηBar := by
      rw [abs_div, abs_of_pos (mul_pos hT hη)]
      exact (div_le_div_of_nonneg_right hL_u (mul_pos hT hη).le).trans_eq (by ring)
    rw [h_alg_u]
    refine ((abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans ?_)
    rw [show ((2 / I) * M_sqrt * C_vol) / ηBar + ((2 / I) * C₂) / ηBar + (C_L / T) / ηBar =
        ((2 / I) * M_sqrt * C_vol + (2 / I) * C₂ + C_L / T) / ηBar by ring]
    exact div_le_div_of_nonneg_right (by dsimp only [C_unif]; linarith) hη.le
  let err : ℝ → ℝ := fun x ↦
    α_opt x / (T * ηBar) - (∫ s in (0 : ℝ)..x, Real.sqrt (w s * c s)) / I
  have herr_per : Periodic err T := fun x ↦ by
    have hsqrt_per : Periodic (fun s ↦ Real.sqrt (w s * c s)) T := fun s ↦ by
      simp only [hr.w_periodic s, hr.c_periodic s]
    have hI_add := by
      simpa only [zero_add] using hsqrt_per.intervalIntegral_add_eq_add 0 x fun a b ↦
        (Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)).intervalIntegrable a b
    dsimp only [err]
    rw [α_opt.add_period, optControl_apply_period hr.toIsExistenceData hδ hη, hI_add,
      show (∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)) = I from rfl]
    have hTη_ne : T * ηBar ≠ 0 := (mul_pos hT hη).ne'; have hI_ne : I ≠ 0 := hI_pos.ne'
    field_simp; ring
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  change |err t| ≤ C_unif / ηBar
  rw [show err t = err (t + (k : ℝ) * T) from by
    simpa [zsmul_eq_mul] using (herr_per.zsmul k t).symm]
  exact hIcc_bound (t + (k : ℝ) * T)
    ⟨by simpa [zsmul_eq_mul] using hk.1.1, by simpa [zsmul_eq_mul] using hk.1.2.le⟩

/-- Explicit uniform convergence rate for $\alpha_{\mathrm{opt}, \bar\eta}(t) / (T\bar\eta)$
as $\bar\eta \to \infty$ (unconditional under `IsRegularData`). -/
theorem tendstoUniformly_optControl_div_high_effort_bound {T δ : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) :
    ∀ ε > 0, ∃ M > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), M ≤ ηBar → ∀ t : ℝ,
      |optControl T δ ηBar c w hr.toIsExistenceData hδ hη t / (T * ηBar) -
        (∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)) /
          (∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s))| < ε := by
  obtain ⟨C, _, M₀, hM₀, hrate⟩ := high_effort_explicit_rate hr hδ
  intro ε hε
  refine ⟨max M₀ (2 * C / ε), lt_of_lt_of_le hM₀ (le_max_left _ _), fun ηBar hη hM t ↦ ?_⟩
  have hmul : 2 * C ≤ ηBar * ε := (div_le_iff₀ hε).mp ((le_max_right M₀ (2 * C / ε)).trans hM)
  exact (hrate ηBar hη ((le_max_left M₀ (2 * C / ε)).trans hM) t).trans_lt
    ((div_lt_iff₀ hη).mpr (by linarith))

/-- Uniform convergence $\alpha_{\mathrm{opt}, \bar\eta}(t) / (T\bar\eta) \to
\int_0^t \sqrt{w(s)c(s)}\,ds / \int_0^T \sqrt{w(s)c(s)}\,ds$ as $\bar\eta \to \infty$
(unconditional under `IsRegularData`). -/
theorem tendstoUniformly_optControl_div_high_effort {T δ : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) :
    TendstoUniformly
      (fun (ηBar : {x : ℝ // 0 < x}) (t : ℝ) ↦
        optControl T δ ηBar.1 c w hr.toIsExistenceData hδ ηBar.2 t / (T * ηBar.1))
      (fun t ↦ (∫ s in (0 : ℝ)..t, Real.sqrt (w s * c s)) /
        (∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s)))
      atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  obtain ⟨M, hM, hbd⟩ := tendstoUniformly_optControl_div_high_effort_bound hr hδ ε hε
  rw [eventually_atTop]
  exact ⟨⟨M, hM⟩, fun ηBar hle t ↦ by
    rw [Real.dist_eq, abs_sub_comm]; exact hbd ηBar.1 ηBar.2 hle t⟩

end Papers.arxiv_2502_06267
