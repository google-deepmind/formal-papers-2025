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

public import Papers.arxiv_2502_06267.PositiveOptimizer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cauchy–Schwarz Cost Comparison and Cosine Benchmark Instantiation

This module formalizes the Cauchy–Schwarz comparison for the positive-regime optimal value
`\label{eq:optval}`, the constant-data optimality theorem, a counterexample showing that constant
cost ratio $c / w$ alone does not force constant optimal effort, and the `cosineInflow` positive
optimizer instantiation for Gavish and Katriel, *"Optimal regulation in a periodic environment:
insights from a simple model"* (`arXiv:2502.06267v2`, §3.2) under standard Lean axioms.

## Main declarations

- `posOptimizer_cost_le_cauchySchwarz`, `posOptimizer_cost_eq_cauchySchwarz_iff`: Cauchy–Schwarz
  upper bound and equality characterization (`c / w` constant).
- `optControl_eq_linear_of_const_data`: sharp constant-control theorem when both `c / w` and `w`
  are constant.
- `counterexample_const_costRatio_nonconst_optControl`: counterexample on `c = w = cosineInflow`
  refuting the remark that `c / w = const` implies constant $\eta_{\mathrm{opt}} = \bar\eta$.
- `cosineInflow_etaBarThreshold_bddAbove`, `cosineInflow_etaBarThresholdReal_lt`,
  `cosineInflow_posOptimizer_of_gt_threshold`, `cosineInflow_posOptimizer_at_300`: joint
  non-vacuity and concrete positive-regime instantiation on `cosineInflow`.

## Source correspondence

- `PeriodicControl_preprint.tex`, §3.2 (lines 660–683):
  `posOptimizer_cost_le_cauchySchwarz`, `posOptimizer_cost_eq_cauchySchwarz_iff`,
  `optControl_eq_linear_of_const_data`, `cosineInflow_posOptimizer_at_300`.

## Formalization Notes

In `PeriodicControl_preprint.tex` (§3.2, line 677), after noting that equality in the
Cauchy–Schwarz comparison holds iff $c(t)/w(t)$ is constant, the preprint states that in this
case $\eta_{\mathrm{opt}} = \bar\eta$ is constant. That conclusion requires $w$ (and hence $c$)
to be constant (`optControl_eq_linear_of_const_data`): for $c = w = \mathrm{cosineInflow}$,
$c(t)/w(t) \equiv 1$ everywhere, yet $\alpha_{\mathrm{opt}}$ has holidays for $\bar\eta = 1$ and
is nonlinear for $\bar\eta = 20$ (`counterexample_const_costRatio_nonconst_optControl`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal

namespace Papers.arxiv_2502_06267

/-! ### Cauchy–Schwarz comparison, constant-data theorem, and counterexample -/

private lemma integral_cauchySchwarz_identity {T : ℝ} {c w : ℝ → ℝ} (hr : IsRegularData T c w) :
    let W := ∫ t in (0 : ℝ)..T, w t; let M := ∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)
    let C := ∫ t in (0 : ℝ)..T, c t; let lam := M / W
    ∫ t in (0 : ℝ)..T, (Real.sqrt (c t) - lam * Real.sqrt (w t)) ^ 2 = (W * C - M ^ 2) / W := by
  intro W M C lam
  have hW_pos : 0 < W := hr.toIsExistenceData.integral_w_pos
  have hm_int : IntervalIntegrable (fun t ↦ Real.sqrt (w t * c t)) volume 0 T :=
    (Real.continuous_sqrt.comp (hr.continuous_w.mul hr.continuous_c)).intervalIntegrable 0 T
  have hsq : (fun t ↦ (Real.sqrt (c t) - lam * Real.sqrt (w t)) ^ 2) =
      fun t ↦ (c t - (2 * lam) * Real.sqrt (w t * c t)) + lam ^ 2 * w t := funext fun t ↦ by
    have hwc : Real.sqrt (c t) * Real.sqrt (w t) = Real.sqrt (w t * c t) := by
      rw [← Real.sqrt_mul (hr.c_pos t).le, mul_comm]
    rw [sub_sq, Real.sq_sqrt (hr.c_pos t).le, mul_pow, Real.sq_sqrt (hr.w_pos t).le]
    linear_combination -2 * lam * hwc
  rw [hsq, intervalIntegral.integral_add
      (hr.toIsExistenceData.c_integrable.sub (hm_int.const_mul _))
      (hr.toIsExistenceData.w_integrable.const_mul _),
    intervalIntegral.integral_sub hr.toIsExistenceData.c_integrable (hm_int.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change C - 2 * lam * M + lam ^ 2 * W = (W * C - M ^ 2) / W
  dsimp only [lam]; field_simp [hW_pos.ne']; ring

/-- Cauchy–Schwarz upper bound for the positive-regime optimal cost value. -/
theorem posOptimizer_cost_le_cauchySchwarz {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    (1 / (ηBar + δ)) * (1 / T) * (∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)) ^ 2 ≤
      (1 / (ηBar + δ)) * (1 / T) * (∫ t in (0 : ℝ)..T, w t) * (∫ t in (0 : ℝ)..T, c t) := by
  have hW_pos := hr.toIsExistenceData.integral_w_pos
  have hnn : 0 ≤ ((∫ t in (0 : ℝ)..T, w t) * (∫ t in (0 : ℝ)..T, c t) -
      (∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)) ^ 2) / ∫ t in (0 : ℝ)..T, w t := by
    have hid := integral_cauchySchwarz_identity hr; dsimp only at hid; rw [← hid]
    exact intervalIntegral.integral_nonneg hr.period_pos.le fun _ _ ↦ sq_nonneg _
  rw [div_nonneg_iff] at hnn
  have hdiff : 0 ≤ (∫ t in (0 : ℝ)..T, w t) * (∫ t in (0 : ℝ)..T, c t) -
      (∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)) ^ 2 := by
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact h1; linarith]
  have hηδ : 0 < ηBar + δ := add_pos hη hδ; have hT := hr.period_pos
  rw [mul_assoc ((1 / (ηBar + δ)) * (1 / T))]
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp hdiff) (by positivity)

/-- Equality holds in the Cauchy–Schwarz comparison if and only if $c / w$ is constant on
$\mathbb{R}$. -/
theorem posOptimizer_cost_eq_cauchySchwarz_iff {T δ ηBar : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar) :
    (1 / (ηBar + δ)) * (1 / T) * (∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)) ^ 2 =
        (1 / (ηBar + δ)) * (1 / T) * (∫ t in (0 : ℝ)..T, w t) * (∫ t in (0 : ℝ)..T, c t) ↔
      ∃ k : ℝ, ∀ t : ℝ, c t / w t = k := by
  have hT := hr.period_pos; have hηδ : 0 < ηBar + δ := add_pos hη hδ
  have hpref : 0 < (1 / (ηBar + δ)) * (1 / T) := by positivity
  have hW_pos := hr.toIsExistenceData.integral_w_pos
  let W := ∫ t in (0 : ℝ)..T, w t; let M := ∫ t in (0 : ℝ)..T, Real.sqrt (w t * c t)
  let C := ∫ t in (0 : ℝ)..T, c t
  constructor
  · intro heq
    have hM2 : M ^ 2 = W * C := mul_left_cancel₀ hpref.ne' (by simpa only [mul_assoc] using heq)
    let f : ℝ → ℝ := fun t ↦ (Real.sqrt (c t) - (M / W) * Real.sqrt (w t)) ^ 2
    have hf_cont : Continuous f := ((Real.continuous_sqrt.comp hr.continuous_c).sub
      (continuous_const.mul (Real.continuous_sqrt.comp hr.continuous_w))).pow 2
    have hf_int0 : ∫ t in (0 : ℝ)..T, f t = 0 := by
      have hid := integral_cauchySchwarz_identity hr; dsimp only at hid
      change ∫ t in (0 : ℝ)..T, f t = (W * C - M ^ 2) / W at hid
      rw [hid, hM2, sub_self, zero_div]
    have hae0 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
      hT.le (ae_of_all _ fun _ ↦ sq_nonneg _) (hf_cont.intervalIntegrable 0 T)).mp hf_int0
    have hEq_Ioc : EqOn f 0 (Ioc 0 T) := Measure.eqOn_of_ae_eq hae0 hf_cont.continuousOn
      continuousOn_const (by rw [interior_Ioc, closure_Ioo hT.ne]; exact Ioc_subset_Icc_self)
    have hf_eq0 : ∀ t ∈ Icc 0 T, f t = 0 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · have hne : (𝓝[Ioc 0 T] 0).NeBot := by
          rw [mem_closure_iff_nhdsWithin_neBot.symm, closure_Ioc hT.ne]; exact ⟨le_rfl, hT.le⟩
        exact tendsto_nhds_unique ((hf_cont.continuousWithinAt (s := Icc 0 T)).tendsto.mono_left
          (nhdsWithin_mono 0 Ioc_subset_Icc_self)) (tendsto_const_nhds.congr'
            (eventually_nhdsWithin_of_forall fun s hs ↦ (hEq_Ioc hs).symm))
      · exact hEq_Ioc ⟨ht0, ht.2⟩
    refine ⟨(M / W) ^ 2, fun t ↦ ?_⟩
    obtain ⟨m, hm⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
    have hf_m := sq_eq_zero_iff.mp (hf_eq0 (t + (m : ℝ) * T)
      ⟨by simpa [zsmul_eq_mul] using hm.1.1, by simpa [zsmul_eq_mul] using hm.1.2.le⟩)
    have hper : c (t + (m : ℝ) * T) / w (t + (m : ℝ) * T) = c t / w t := by
      simpa [zsmul_eq_mul] using (hr.c_periodic.div hr.w_periodic).zsmul m t
    have hsq : Real.sqrt (c (t + (m : ℝ) * T)) ^ 2 =
        ((M / W) * Real.sqrt (w (t + (m : ℝ) * T))) ^ 2 := by rw [sub_eq_zero.mp hf_m]
    rw [Real.sq_sqrt (hr.c_pos _).le, mul_pow, Real.sq_sqrt (hr.w_pos _).le] at hsq
    rw [← hper, hsq, mul_div_cancel_right₀ _ (hr.w_pos _).ne']
  · rintro ⟨k, hk⟩
    have hk_pos : 0 < k := hk 0 ▸ div_pos (hr.c_pos 0) (hr.w_pos 0)
    have hc_eq : ∀ t : ℝ, c t = k * w t := fun t ↦ by
      rw [← hk t, div_mul_cancel₀ _ (hr.w_pos t).ne']
    have hC_eq : C = k * W := by
      dsimp only [C, W]; simp_rw [hc_eq, intervalIntegral.integral_const_mul]
    have hM_eq : M = Real.sqrt k * W := by
      dsimp only [M, W]
      simp_rw [fun t ↦ show Real.sqrt (w t * c t) = Real.sqrt k * w t by
        rw [hc_eq t, show w t * (k * w t) = k * (w t) ^ 2 by ring, Real.sqrt_mul hk_pos.le,
          Real.sqrt_sq (hr.w_pos t).le], intervalIntegral.integral_const_mul]
    have hM2 : M ^ 2 = W * C := by rw [hM_eq, hC_eq, mul_pow, Real.sq_sqrt hk_pos.le]; ring
    change (1 / (ηBar + δ)) * (1 / T) * M ^ 2 = (1 / (ηBar + δ)) * (1 / T) * W * C
    rw [mul_assoc ((1 / (ηBar + δ)) * (1 / T)), hM2]

/-- Sharp repaired constant-control theorem: when $c / w = k$ and $w = w_0$ are both constant
(equivalently both $c$ and $w$ are constant), $\bar\eta_m = 0$, $\hat\eta \equiv \bar\eta$, and
$\alpha_{\mathrm{opt}}(t) = \bar\eta t$ for every $\bar\eta > 0$. -/
theorem optControl_eq_linear_of_const_data {T δ ηBar k w₀ : ℝ} {c w : ℝ → ℝ}
    (hr : IsRegularData T c w) (hδ : 0 < δ) (hη : 0 < ηBar)
    (hconst_ratio : ∀ t : ℝ, c t / w t = k) (hconst_w : ∀ t : ℝ, w t = w₀) :
    let α_opt := optControl T δ ηBar c w hr.toIsExistenceData hδ hη
    etaBarThreshold T δ c w = (0 : EReal) ∧
      hatEta T δ ηBar c w = (fun _ ↦ ηBar) ∧
      (∀ t : ℝ, α_opt t = ηBar * t) := by
  have hT := hr.period_pos; have hw₀_pos : 0 < w₀ := hconst_w 0 ▸ hr.w_pos 0
  have hk_pos : 0 < k := hconst_ratio 0 ▸ div_pos (hr.c_pos 0) (hr.w_pos 0)
  have hc_const : ∀ t : ℝ, c t = k * w₀ := fun t ↦ by
    rw [← hconst_w t, ← hconst_ratio t, div_mul_cancel₀ _ (hr.w_pos t).ne']
  have hsqrt_const : ∀ t : ℝ, Real.sqrt (w t * c t) = Real.sqrt (w₀ * (k * w₀)) := fun t ↦ by
    rw [hconst_w t, hc_const t]
  have hsqrt_pos : 0 < Real.sqrt (w₀ * (k * w₀)) := by positivity
  have hderiv_zero : ∀ t : ℝ, deriv (fun s ↦ Real.log (c s / w s)) t = 0 := fun t ↦ by
    rw [show (fun s ↦ Real.log (c s / w s)) = fun _ ↦ Real.log k from funext fun s ↦ by
      rw [hconst_ratio s], deriv_const]
  have hI_avg : (1 / T) * ∫ s in (0 : ℝ)..T, Real.sqrt (w s * c s) =
      Real.sqrt (w₀ * (k * w₀)) := by
    simp_rw [hsqrt_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hT.ne']
  have hthr_const : ∀ t : ℝ, thresholdQuotient δ c w t = δ / Real.sqrt (w₀ * (k * w₀)) := fun t ↦ by
    rw [thresholdQuotient_apply, hsqrt_const t, hderiv_zero t, mul_zero, add_zero]; ring
  have himg : thresholdQuotient δ c w '' logRatioDiffSet T c w =
      {δ / Real.sqrt (w₀ * (k * w₀))} := by
    rw [logRatioDiffSet_eq_Ico_of_differentiable T (funext hc_const ▸ differentiable_const _)
      (funext hconst_w ▸ differentiable_const _) hr.c_pos hr.w_pos]
    ext y; simp only [mem_image, mem_singleton_iff]
    exact ⟨by rintro ⟨t, _, rfl⟩; exact hthr_const t,
      fun hy ↦ ⟨0, ⟨le_rfl, hT⟩, (hthr_const 0).trans hy.symm⟩⟩
  have hthr_zero : etaBarThreshold T δ c w = (0 : EReal) := by
    rw [etaBarThreshold_eq_coe δ hr (bddAbove_thresholdQuotient_of_contDiff δ hr
        (funext hc_const ▸ contDiff_const) (funext hconst_w ▸ contDiff_const)),
      etaBarThresholdReal_def, hI_avg, himg, csSup_singleton,
      show Real.sqrt (w₀ * (k * w₀)) * (δ / Real.sqrt (w₀ * (k * w₀))) - δ = 0 from by
        field_simp [hsqrt_pos.ne']; ring, EReal.coe_zero]
  have hhat : hatEta T δ ηBar c w = fun _ ↦ ηBar := funext fun t ↦ by
    rw [hatEta_apply, hI_avg, hsqrt_const t, hderiv_zero t, mul_zero, sub_zero]
    field_simp [hsqrt_pos.ne']; ring
  obtain ⟨_, _, _, h_int, _⟩ := optControl_of_gt_etaBarThreshold hr hδ hη
    (hthr_zero.symm ▸ EReal.coe_pos.mpr hη)
  exact ⟨hthr_zero, hhat, fun t ↦ by
    rw [h_int t, hhat, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]⟩

private lemma cosineInflow_hasDerivAt (t : ℝ) :
    HasDerivAt cosineInflow ((9 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hall := (hasDerivAt_const t (1 : ℝ)).fun_sub
    (((Real.hasDerivAt_cos _).comp t hlin).const_mul (9 / 10 : ℝ))
  dsimp only [Function.comp_apply] at hall
  rw [show (fun s : ℝ ↦ 1 - (9 / 10 : ℝ) * Real.cos (2 * Real.pi * s)) = cosineInflow from
    funext fun s ↦ (cosineInflow_apply s).symm] at hall
  exact hall.congr_deriv (by ring)

private lemma integral_cos_two_pi_eq (b : ℝ) :
    ∫ s in (0 : ℝ)..b, Real.cos (2 * Real.pi * s) =
      Real.sin (2 * Real.pi * b) / (2 * Real.pi) := by
  have hsin_d : ∀ s : ℝ, HasDerivAt (fun x ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi))
      (Real.cos (2 * Real.pi * s)) s := fun s ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    exact (((Real.hasDerivAt_sin _).comp s hlin).div_const (2 * Real.pi)).congr_deriv
      (by field_simp [Real.two_pi_pos.ne'])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hsin_d r)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b)]
  simp [mul_zero, Real.sin_zero]

/-- Counterexample on genuine `IsRegularData` carriers `c = w = cosineInflow`: `c / w = 1`
everywhere, yet `hatEta` is negative near `0` for `ηBar = 1`, `activeSupport ≠ univ` for
`ηBar = 1`, and `optControl ... (1 / 4) ≠ 20 * (1 / 4)` for `ηBar = 20`. -/
theorem counterexample_const_costRatio_nonconst_optControl :
    ∃ (T δ : ℝ) (c w : ℝ → ℝ) (hr : IsRegularData T c w) (hδ : 0 < δ),
      (∀ t : ℝ, c t / w t = 1) ∧
      hatEta T δ 1 c w 0 < 0 ∧
      (optControl T δ 1 c w hr.toIsExistenceData hδ zero_lt_one).activeSupport ≠ univ ∧
      (∃ t : ℝ,
        optControl T δ 20 c w hr.toIsExistenceData hδ (by norm_num) t ≠ 20 * t) := by
  have hc_diff : Differentiable ℝ cosineInflow := contDiff_cosineInflow.differentiable one_ne_zero
  have hr : IsRegularData 1 cosineInflow cosineInflow :=
    (isRegularData_iff 1 cosineInflow cosineInflow).mpr ⟨zero_lt_one, cosineInflow_periodic,
      cosineInflow_periodic, contDiff_cosineInflow.contDiffOn.absolutelyContinuousOnInterval,
      contDiff_cosineInflow.contDiffOn.absolutelyContinuousOnInterval,
      ⟨∅, countable_empty, fun _ _ ↦ hc_diff.differentiableAt,
        fun _ _ ↦ hc_diff.differentiableAt⟩, cosineInflow_pos, cosineInflow_pos⟩
  have hratio : ∀ t : ℝ, cosineInflow t / cosineInflow t = 1 :=
    fun t ↦ div_self (cosineInflow_pos t).ne'
  have hlog : ∀ t : ℝ, deriv (fun s ↦ Real.log (cosineInflow s / cosineInflow s)) t = 0 :=
    fun t ↦ by simp_rw [hratio]; exact deriv_const t (Real.log 1)
  have hsqrt : ∀ t : ℝ, Real.sqrt (cosineInflow t * cosineInflow t) = cosineInflow t :=
    fun t ↦ Real.sqrt_mul_self (cosineInflow_pos t).le
  have hcos_int : ∀ b : ℝ, IntervalIntegrable (fun s ↦ Real.cos (2 * Real.pi * s)) volume 0 b :=
    fun b ↦ (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 b
  have hI : ∫ s in (0 : ℝ)..1, Real.sqrt (cosineInflow s * cosineInflow s) = 1 := by
    simp_rw [hsqrt, show cosineInflow = fun s ↦ 1 - (9 / 10 : ℝ) * Real.cos (2 * Real.pi * s) from
      funext cosineInflow_apply]
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((hcos_int 1).const_mul _),
      intervalIntegral.integral_const_mul, integral_cos_two_pi_eq 1, mul_one, Real.sin_two_pi,
      zero_div, mul_zero, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      mul_one]
  have hhat_eq : ∀ ηBar t : ℝ, hatEta 1 1 ηBar cosineInflow cosineInflow t =
      (ηBar + 1) * cosineInflow t - 1 := fun ηBar t ↦ by
    rw [hatEta_apply, hI, hsqrt t, hlog t]; ring
  have hhat0 : hatEta 1 1 1 cosineInflow cosineInflow 0 < 0 := by
    rw [hhat_eq 1 0, cosineInflow_apply, mul_zero, Real.cos_zero]; norm_num
  have h0_diff : 0 ∈ logRatioDiffSet 1 cosineInflow cosineInflow := by
    rw [logRatioDiffSet_eq_Ico_of_differentiable 1 hc_diff hc_diff
      cosineInflow_pos cosineInflow_pos]; exact ⟨le_rfl, zero_lt_one⟩
  have hlt1 : (1 : EReal) < etaBarThreshold 1 1 cosineInflow cosineInflow := by
    have hthr_ge : (((1 / 1) * ∫ s in (0 : ℝ)..1, Real.sqrt (cosineInflow s * cosineInflow s) :
        ℝ) : EReal) * ((thresholdQuotient 1 cosineInflow cosineInflow 0 : ℝ) : EReal) -
        (1 : EReal) ≤ etaBarThreshold 1 1 cosineInflow cosineInflow := by
      rw [etaBarThreshold_def]
      exact EReal.sub_le_sub (mul_le_mul_of_nonneg_left (le_sSup (mem_image_of_mem _ h0_diff))
        (EReal.coe_nonneg.mpr (mul_nonneg (by positivity) hr.integral_sqrt_pos.le))) le_rfl
    have hval0 : ((1 / 1 : ℝ) * ∫ s in (0 : ℝ)..1, Real.sqrt (cosineInflow s * cosineInflow s)) *
        thresholdQuotient 1 cosineInflow cosineInflow 0 - 1 = 9 := by
      rw [hI, thresholdQuotient_apply, hsqrt 0, hlog 0, cosineInflow_apply, mul_zero,
        Real.cos_zero]; norm_num
    have hlt_e : ((1 : ℝ) : EReal) <
        (((1 / 1 : ℝ) * ∫ s in (0 : ℝ)..1, Real.sqrt (cosineInflow s * cosineInflow s)) *
          thresholdQuotient 1 cosineInflow cosineInflow 0 - 1 : ℝ) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    rw [EReal.coe_sub, EReal.coe_mul, EReal.coe_one] at hlt_e; exact hlt_e.trans_le hthr_ge
  obtain ⟨hne1, _, _⟩ :=
    activeSupport_ne_univ_of_lt_etaBarThreshold hr zero_lt_one zero_lt_one hlt1
  obtain ⟨_, _, h_int20⟩ := optControl_deriv_ae_eq_hatEta_of_hatEta_ae_pos hr zero_lt_one
    (by norm_num : (0 : ℝ) < 20) (Eventually.of_forall fun t ↦ by
      rw [hhat_eq 20 t]; linarith [cosineInflow_ge_one_tenth t])
  have hne20 : optControl 1 1 20 cosineInflow cosineInflow hr.toIsExistenceData
      zero_lt_one (by norm_num) (1 / 4) ≠ 20 * (1 / 4) := by
    rw [h_int20 (1 / 4), show (fun s ↦ hatEta 1 1 20 cosineInflow cosineInflow s) =
        fun s ↦ 21 * (1 - (9 / 10 : ℝ) * Real.cos (2 * Real.pi * s)) - 1 from funext fun s ↦ by
      rw [hhat_eq 20 s, cosineInflow_apply]; ring,
      intervalIntegral.integral_sub
        ((intervalIntegrable_const.sub ((hcos_int _).const_mul _)).const_mul 21)
        intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const ((hcos_int _).const_mul _),
      intervalIntegral.integral_const_mul, integral_cos_two_pi_eq (1 / 4),
      show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    have hpi : 0 < 21 * ((9 / 10 : ℝ) * (1 / (2 * Real.pi))) := by positivity
    linarith
  exact ⟨1, 1, cosineInflow, cosineInflow, hr, zero_lt_one, hratio, hhat0, hne1, ⟨1 / 4, hne20⟩⟩

/-! ### Benchmark instantiation on `cosineInflow` -/

/-- Threshold quotient for `cosineInflow` with unit weight is bounded above on
`logRatioDiffSet`. -/
theorem cosineInflow_etaBarThreshold_bddAbove (δ : ℝ) :
    BddAbove
      (thresholdQuotient δ cosineInflow (fun _ ↦ 1) ''
        logRatioDiffSet 1 cosineInflow (fun _ ↦ 1)) :=
  bddAbove_thresholdQuotient_of_contDiff δ cosineInflow_isRegularData
    contDiff_cosineInflow contDiff_const

/-- Upper bound `etaBarThresholdReal 1 1 cosineInflow (fun _ ↦ 1) < 300`, witnessing joint
non-vacuity of the positive-optimizer regime on `cosineInflow`. -/
theorem cosineInflow_etaBarThresholdReal_lt :
    etaBarThresholdReal 1 1 cosineInflow (fun _ ↦ 1) < 300 := by
  have hlog_d : ∀ t : ℝ, deriv (fun s ↦ Real.log (cosineInflow s / 1)) t =
      ((9 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * t)) / cosineInflow t := fun t ↦ by
    simpa only [div_one] using ((cosineInflow_hasDerivAt t).log (cosineInflow_pos t).ne').deriv
  have hthr_le : ∀ t : ℝ, thresholdQuotient 1 cosineInflow (fun _ ↦ 1) t ≤ 148 := fun t ↦ by
    rw [thresholdQuotient_apply, one_mul, hlog_d t]
    have hc_lo := cosineInflow_ge_one_tenth t; have hc_pos := cosineInflow_pos t
    have hsqrt_le : 1 / Real.sqrt (cosineInflow t) ≤ 4 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hc_pos)]
      have hsq : (1 : ℝ) ≤ (4 * Real.sqrt (cosineInflow t)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc_pos.le]; nlinarith
      nlinarith [sq_nonneg (4 * Real.sqrt (cosineInflow t) - 1),
        Real.sqrt_nonneg (cosineInflow t)]
    have hnum_le : 1 + (1 / 2 : ℝ) *
        (((9 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * t)) / cosineInflow t) ≤ 37 := by
      have hsin_le := Real.sin_le_one (2 * Real.pi * t); have hpi_le := Real.pi_lt_four
      have hderiv_le : (9 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * t) ≤ 36 / 5 := by
        nlinarith [Real.pi_pos]
      have hquot_le : ((9 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * t)) /
          cosineInflow t ≤ 72 := by rw [div_le_iff₀ hc_pos]; linarith
      linarith
    calc (1 / Real.sqrt (cosineInflow t)) * (1 + (1 / 2 : ℝ) *
            (((9 / 5 : ℝ) * Real.pi * Real.sin (2 * Real.pi * t)) / cosineInflow t))
        ≤ (1 / Real.sqrt (cosineInflow t)) * 37 :=
          mul_le_mul_of_nonneg_left hnum_le (by positivity)
      _ ≤ 4 * 37 := by linarith
      _ = 148 := by norm_num
  have hsup_le : sSup (thresholdQuotient 1 cosineInflow (fun _ ↦ 1) ''
      logRatioDiffSet 1 cosineInflow (fun _ ↦ 1)) ≤ 148 :=
    csSup_le (let ⟨t₀, ht₀⟩ := cosineInflow_isRegularData.logRatioDiffSet_nonempty
      ⟨_, mem_image_of_mem _ ht₀⟩) (by rintro _ ⟨t, _, rfl⟩; exact hthr_le t)
  have hI_le : (1 / 1 : ℝ) * ∫ t in (0 : ℝ)..1, Real.sqrt (1 * cosineInflow t) ≤ 2 := by
    rw [one_div_one, one_mul]
    refine (intervalIntegral.integral_mono_on zero_le_one
      ((Real.continuous_sqrt.comp (continuous_const.mul
        (contDiff_cosineInflow (n := 1)).continuous)).intervalIntegrable 0 1)
      intervalIntegrable_const fun t _ ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul])
    change Real.sqrt (1 * cosineInflow t) ≤ 2
    rw [one_mul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.sqrt_le_sqrt ?_; rw [cosineInflow_apply]
    linarith [Real.neg_one_le_cos (2 * Real.pi * t)]
  have hsup_nn : 0 ≤ sSup (thresholdQuotient 1 cosineInflow (fun _ ↦ 1) ''
      logRatioDiffSet 1 cosineInflow (fun _ ↦ 1)) := by
    have h0_mem : (0 : ℝ) ∈ logRatioDiffSet 1 cosineInflow (fun _ ↦ 1) := by
      rw [logRatioDiffSet_eq_Ico_of_differentiable 1
        (contDiff_cosineInflow.differentiable one_ne_zero) (differentiable_const (1 : ℝ))
        cosineInflow_pos (fun _ ↦ zero_lt_one)]; exact ⟨le_rfl, zero_lt_one⟩
    have hq0 : 0 ≤ thresholdQuotient 1 cosineInflow (fun _ ↦ 1) 0 := by
      rw [thresholdQuotient_apply, one_mul, hlog_d 0, mul_zero, Real.sin_zero, mul_zero, zero_div,
        mul_zero, add_zero]; positivity
    exact hq0.trans
      (le_csSup (cosineInflow_etaBarThreshold_bddAbove 1) (mem_image_of_mem _ h0_mem))
  rw [etaBarThresholdReal_def]
  linarith [mul_le_mul hI_le hsup_le hsup_nn (by norm_num)]

/-- Positive-optimizer instantiation on `cosineInflow` above `etaBarThresholdReal`. -/
theorem cosineInflow_posOptimizer_of_gt_threshold {δ ηBar : ℝ} (hδ : 0 < δ) (hη : 0 < ηBar)
    (hgt : etaBarThresholdReal 1 δ cosineInflow (fun _ ↦ 1) < ηBar) :
    let hr := cosineInflow_isRegularData
    let α_opt := optControl 1 δ ηBar cosineInflow (fun _ ↦ 1) hr.toIsExistenceData hδ hη
    α_opt.activeSupport = univ ∧
      (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta 1 δ ηBar cosineInflow (fun _ ↦ 1) s) ∧
      (∀ t : ℝ, stateOp 1 δ ηBar cosineInflow α_opt t =
        (1 / (ηBar + δ)) * (∫ s in (0 : ℝ)..1, Real.sqrt (cosineInflow s)) *
          Real.sqrt (cosineInflow t)) ∧
      costFunctional 1 δ ηBar cosineInflow (fun _ ↦ 1) α_opt =
        (1 / (ηBar + δ)) * (∫ s in (0 : ℝ)..1, Real.sqrt (cosineInflow s)) ^ 2 := by
  let hr := cosineInflow_isRegularData
  obtain ⟨_, _, huniv, h_int, hS, hcost⟩ :=
    optControl_of_gt_etaBarThresholdReal hr hδ hη (cosineInflow_etaBarThreshold_bddAbove δ) hgt
  exact ⟨huniv, h_int, fun t ↦ by simpa only [one_div_one, one_mul, div_one] using hS t,
    by simpa only [one_div_one, one_mul, mul_one] using hcost⟩

/-- Concrete positive-optimizer witness on `cosineInflow` for `δ = 1` and `ηBar = 300`. -/
theorem cosineInflow_posOptimizer_at_300 :
    let hr := cosineInflow_isRegularData
    let α_opt := optControl 1 1 300 cosineInflow (fun _ ↦ 1)
      hr.toIsExistenceData zero_lt_one (by norm_num)
    α_opt.activeSupport = univ ∧
      (∀ t : ℝ, α_opt t = ∫ s in (0 : ℝ)..t, hatEta 1 1 300 cosineInflow (fun _ ↦ 1) s) ∧
      (∀ t : ℝ, stateOp 1 1 300 cosineInflow α_opt t =
        (1 / 301) * (∫ s in (0 : ℝ)..1, Real.sqrt (cosineInflow s)) *
          Real.sqrt (cosineInflow t)) := by
  obtain ⟨huniv, h_int, hS, _⟩ := cosineInflow_posOptimizer_of_gt_threshold zero_lt_one
    (by norm_num : (0 : ℝ) < 300) cosineInflow_etaBarThresholdReal_lt
  exact ⟨huniv, h_int, fun t ↦ by simpa only [show (300 : ℝ) + 1 = 301 by norm_num] using hS t⟩

end Papers.arxiv_2502_06267
