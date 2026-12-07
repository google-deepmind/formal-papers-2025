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

public import Papers.arxiv_2502_06267.FirstOrder
public import Papers.arxiv_2502_06267.BenchmarkExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightLim

/-!
# Purely Atomic Optimal Control for Single-Downward-Jump Inflow Profiles

Small-budget purely atomic optimality criterion for periodic inflows with a single downward jump
from Gavish and Katriel (`arXiv:2502.06267v2`, §§3.4 and 4.3), under standard Lean axioms.

## Main declarations
- `singleAtomThresholdRatio`, `singleAtomThresholdLog`, `firstOrderPsi_atomAt_period_eq`,
  `firstOrderPsi_atomAt_period_neg_iff`: potential $\psi[\alpha_0]$ and log budget threshold.
- `exists_mem_Ioo_weighted_exp_avg_eq`, `weighted_exp_avg_lt`,
  `exists_uniform_pos_singleAtomThresholdLog`, `isOptimal_atomAt_period_of_small_etaBar`:
  weighted mean-value bounds, uniform threshold positivity, and terminal-atom optimality.
- `rightLim_lt_leftLim_of_strictMonoOn`, `optControl_eq_atomAt_of_small_etaBar`,
  `optControl_eq_atomAt_of_unique_jump`, `sawtoothDownInflow_pure_atom_for_small_etaBar`:
  sharp repaired single-jump proposition, unique-jump corollary, and `sawtoothDownInflow` atom.
- `propSdCounterInflow`, `propSdCounterInflow_isPiecewiseRegularData`,
  `counterexample_prop_sd_for_all_etaBar`, `counterexample_prop_sd_missing_boundary_cond`:
  piecewise-regular $1$-periodic counterexample when $t^* < T$ and $c(T^-) \le c(0^+)$ is omitted.

## Source correspondence
- `PeriodicControl_preprint.tex`, §3.4:
  `optControl_eq_atomAt_of_small_etaBar`, `optControl_eq_atomAt_of_unique_jump`,
  `sawtoothDownInflow_pure_atom_for_small_etaBar`.
- `PeriodicControl_preprint.tex`, §4.3 (`\label{eq:cx}`–`\label{eq:cx3}`):
  `singleAtomThresholdRatio`, `singleAtomThresholdLog`, `firstOrderPsi_atomAt_period_eq`,
  `firstOrderPsi_atomAt_period_neg_iff`, `exists_mem_Ioo_weighted_exp_avg_eq`,
  `weighted_exp_avg_lt`, `exists_uniform_pos_singleAtomThresholdLog`,
  `isOptimal_atomAt_period_of_small_etaBar`.

## Formalization Notes
1. **Period-boundary compatibility when $t^* < T$**: Translating $t^* \in (0, T)$ to $T$ via
   $\tilde c(s) = c(s + t^*)$ places $T \equiv 0 \pmod T$ at $s_0 = T - t^*$, where strict
   monotonicity across $s_0$ requires $c(T^-) \le c(0^+)$ (automatic when $t^*$ is the unique
   jump in $(0, T]$); otherwise `propSdCounterInflow` disproves pure-atom optimality at
   $t^* = 1/2$ for all $\bar\eta > 0$ (`counterexample_prop_sd_missing_boundary_cond`).
2. **Uniform positive lower bound on `\label{eq:cx}`**: Boundary-limit estimates at $0^+$ and
   $T^-$ plus interior compactness (`exists_uniform_pos_singleAtomThresholdLog`) give a uniform
   budget threshold $\eta_0 > 0$ independent of $t \in (0, T)$.
-/

public section
noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology

namespace Papers.arxiv_2502_06267

/-! ### Terminal single-atom profile, potential formula, and threshold ratio -/

private lemma ae_ne (a : ℝ) : ∀ᵐ r : ℝ, r ≠ a := by rw [ae_iff]; simp
private lemma integral_exp_mul_const {δ : ℝ} (hδ : δ ≠ 0) (a b : ℝ) :
    ∫ r in a..b, Real.exp (δ * r) = (Real.exp (δ * b) - Real.exp (δ * a)) / δ := by
  have hd : ∀ r ∈ uIcc a b, HasDerivAt (fun x ↦ Real.exp (δ * x) / δ) (Real.exp (δ * r)) r :=
    fun r _ ↦ (((hasDerivAt_id r).const_mul δ).exp.div_const δ).congr_deriv
      (by simp [mul_one]; field_simp [hδ])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b)]
  ring

/-- Translating `PeriodicStieltjes.atomAt` at $t^* \in (0, T]$ by $t^*$ gives the atom at $T$. -/
lemma PeriodicStieltjes.atomAt_shift_self {T : ℝ} (hT : 0 < T) (tStar : ℝ)
    (ht : tStar ∈ Ioc 0 T) (m : ℝ) (hm : 0 ≤ m) :
    (PeriodicStieltjes.atomAt hT tStar ht m hm).shift tStar =
      PeriodicStieltjes.atomAt hT T (⟨hT, le_rfl⟩ : T ∈ Ioc 0 T) m hm := by
  have htT : T ∈ Ioc 0 T := ⟨hT, le_rfl⟩; refine PeriodicStieltjes.ext_apply fun t ↦ ?_
  refine ((PeriodicStieltjes.shift_apply _ tStar t).trans ?_).trans
    (PeriodicStieltjes.atomAt_apply hT T htT m hm t).symm
  rw [PeriodicStieltjes.atomAt_apply, PeriodicStieltjes.atomAt_apply,
    show (t + tStar - tStar) / T = t / T by ring, show (tStar - tStar) / T = 0 by ring,
    show (t - T) / T = t / T - 1 by field_simp [hT.ne'],
    show (-T) / T = -1 by field_simp [hT.ne'], Int.floor_zero, Int.floor_sub_one]
  have hfl_neg : (⌊(-1 : ℝ)⌋ : ℝ) = -1 := by norm_num
  push_cast; rw [hfl_neg]; ring

/-- Piecewise step-function form of `PeriodicStieltjes.atomAt` on $[0, T]$. -/
lemma PeriodicStieltjes.atomAt_eq_ite_of_mem_Icc {T : ℝ} (hT : 0 < T) (tStar : ℝ)
    (ht : tStar ∈ Ioc 0 T) (m : ℝ) (hm : 0 ≤ m) {t : ℝ} (ht_mem : t ∈ Icc 0 T) :
    PeriodicStieltjes.atomAt hT tStar ht m hm t = if t < tStar then 0 else m := by
  split_ifs with hlt
  · exact PeriodicStieltjes.atomAt_apply_Ico hT tStar ht m hm ⟨ht_mem.1, hlt⟩
  · exact PeriodicStieltjes.atomAt_apply_Icc hT tStar ht m hm ⟨not_lt.mp hlt, ht_mem.2⟩
private lemma PeriodicStieltjes.eq_of_eqOn_Icc {T : ℝ} (hT : 0 < T) {α β : PeriodicStieltjes T}
    (hT_eq : α T = β T) (hIcc : EqOn α β (Icc 0 T)) : α = β :=
  PeriodicStieltjes.ext_apply fun t ↦ by
    obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
    have heq := hIcc ⟨by simpa using hk.1.1, (by simpa using hk.1.2 : t + (k : ℝ) * T < T).le⟩
    rw [α.add_zsmul_period, β.add_zsmul_period, hT_eq] at heq; linarith

/-- Exponentially weighted tail-to-prefix integral ratio on $(0, T)$. -/
def singleAtomThresholdRatio (T δ : ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((Real.exp (δ * t) - 1) * ∫ r in t..T, c r * Real.exp (δ * r)) /
    ((Real.exp (δ * T) - Real.exp (δ * t)) * ∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r))
lemma singleAtomThresholdRatio_def (T δ : ℝ) (c : ℝ → ℝ) :
    singleAtomThresholdRatio T δ c = fun t ↦
      ((Real.exp (δ * t) - 1) * ∫ r in t..T, c r * Real.exp (δ * r)) /
        ((Real.exp (δ * T) - Real.exp (δ * t)) *
          ∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) := by rfl
@[simp] lemma singleAtomThresholdRatio_apply (T δ : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    singleAtomThresholdRatio T δ c t =
      ((Real.exp (δ * t) - 1) * ∫ r in t..T, c r * Real.exp (δ * r)) /
        ((Real.exp (δ * T) - Real.exp (δ * t)) *
          ∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) := by rfl

/-- Logarithmic effort-budget threshold $\tfrac{1}{T}\ln R(t)$ on $(0, T)$. -/
def singleAtomThresholdLog (T δ : ℝ) (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (singleAtomThresholdRatio T δ c t) / T
lemma singleAtomThresholdLog_def (T δ : ℝ) (c : ℝ → ℝ) :
    singleAtomThresholdLog T δ c =
      fun t ↦ Real.log (singleAtomThresholdRatio T δ c t) / T := by rfl
@[simp] lemma singleAtomThresholdLog_apply (T δ : ℝ) (c : ℝ → ℝ) (t : ℝ) :
    singleAtomThresholdLog T δ c t = Real.log (singleAtomThresholdRatio T δ c t) / T := by rfl

/-- Explicit formula for $\psi[\alpha_0](t)$ on $[0, T]$ at the terminal atom $\alpha_0$. -/
theorem firstOrderPsi_atomAt_period_eq {T δ ηBar : ℝ} {c : ℝ → ℝ}
    (h : IsExistenceData T c (fun _ ↦ 1)) (hδ : 0 < δ) (hη : 0 ≤ ηBar)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let α₀ := PeriodicStieltjes.atomAt h.period_pos T ⟨h.period_pos, le_rfl⟩
      (T * ηBar) (mul_nonneg h.period_pos.le hη)
    firstOrderPsi T δ ηBar c (fun _ ↦ 1) α₀ t =
      (1 - Real.exp (-(ηBar + δ) * T))⁻¹ * δ⁻¹ *
        ((Real.exp (-(δ * t)) - Real.exp (-(δ * T))) *
            (∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) -
          Real.exp (-(ηBar + δ) * T) * (1 - Real.exp (-(δ * t))) *
            (∫ r in t..T, c r * Real.exp (δ * r))) := by
  intro α₀; have hT := h.period_pos
  have hα_zero : ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → u ≤ v →
      (∫ r in u..v, c r * Real.exp (α₀ r + δ * r)) = ∫ r in u..v, c r * Real.exp (δ * r) ∧
      (∫ r in u..v, (1 : ℝ) * Real.exp (-(α₀ r) - δ * r)) =
        (Real.exp (-(δ * u)) - Real.exp (-(δ * v))) / δ := fun u v hu hv huv ↦ by
    have hm : ∀ r, r ≠ T → r ∈ uIoc u v → α₀ r = 0 := fun r hrT hr ↦ by
      rw [uIoc_of_le huv] at hr
      exact PeriodicStieltjes.atomAt_apply_Ico hT T ⟨hT, le_rfl⟩ (T * ηBar)
        (mul_nonneg hT.le hη) ⟨hu.1.trans hr.1.le, lt_of_le_of_ne (hr.2.trans hv.2) hrT⟩
    refine ⟨intervalIntegral.integral_congr_ae ((ae_ne T).mono fun r hrT hr ↦ by
        rw [hm r hrT hr]; simp),
      (intervalIntegral.integral_congr_ae ((ae_ne T).mono fun r hrT hr ↦ by
        rw [hm r hrT hr, neg_zero, zero_sub, one_mul, ← neg_mul])).trans ?_⟩
    rw [integral_exp_mul_const (neg_ne_zero.mpr hδ.ne') u v]; simp only [neg_mul, div_neg]; ring
  obtain ⟨hc1, hw1⟩ := hα_zero 0 t ⟨le_rfl, hT.le⟩ ht ht.1
  obtain ⟨hc2, hw2⟩ := hα_zero t T ht ⟨hT.le, le_rfl⟩ ht.2
  have hpos : 0 < (ηBar + δ) * T := mul_pos (add_pos_of_nonneg_of_pos hη hδ) hT
  have hinv_rel : (Real.exp ((ηBar + δ) * T) - 1)⁻¹ =
      Real.exp (-(ηBar + δ) * T) * (1 - Real.exp (-(ηBar + δ) * T))⁻¹ := by
    have hne1 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hpos).ne'
    have hne2 := sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(ηBar + δ) * T < 0)).ne'
    have hexp := Real.exp_ne_zero ((ηBar + δ) * T); rw [neg_mul, Real.exp_neg]; field_simp
  rw [firstOrderPsi_eq h α₀ t, hc1, hw1, hc2, hw2, hinv_rel]
  simp only [mul_zero, neg_zero, Real.exp_zero, div_eq_mul_inv]; ring

/-- Factored exponential form of $\psi[\alpha_0](t)$ on $[0, T]$. -/
lemma firstOrderPsi_atomAt_period_eq_exp_factor {T δ ηBar : ℝ} {c : ℝ → ℝ}
    (h : IsExistenceData T c (fun _ ↦ 1)) (hδ : 0 < δ) (hη : 0 ≤ ηBar)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let α₀ := PeriodicStieltjes.atomAt h.period_pos T ⟨h.period_pos, le_rfl⟩
      (T * ηBar) (mul_nonneg h.period_pos.le hη)
    firstOrderPsi T δ ηBar c (fun _ ↦ 1) α₀ t =
      (1 - Real.exp (-(ηBar + δ) * T))⁻¹ * δ⁻¹ * Real.exp (-(δ * (T + t))) *
        ((Real.exp (δ * T) - Real.exp (δ * t)) * (∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) -
          Real.exp (-(ηBar * T)) * (Real.exp (δ * t) - 1) *
            (∫ r in t..T, c r * Real.exp (δ * r))) := by
  intro α₀; rw [firstOrderPsi_atomAt_period_eq h hδ hη ht]
  have he1 : Real.exp (-(δ * (T + t))) * Real.exp (δ * T) = Real.exp (-(δ * t)) :=
    (Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring))
  have he2 : Real.exp (-(δ * (T + t))) * Real.exp (δ * t) = Real.exp (-(δ * T)) :=
    (Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring))
  have he3 : Real.exp (-(δ * (T + t))) * Real.exp (-(ηBar * T)) * Real.exp (δ * t) =
      Real.exp (-(ηBar + δ) * T) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he4 : Real.exp (-(δ * (T + t))) * Real.exp (-(ηBar * T)) =
      Real.exp (-(ηBar + δ) * T) * Real.exp (-(δ * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination (1 - Real.exp (-(ηBar + δ) * T))⁻¹ * δ⁻¹ *
    ((∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) * (he2 - he1) +
      (∫ r in t..T, c r * Real.exp (δ * r)) * (he3 - he4))

/-- Strict negativity $\psi[\alpha_0](t) < 0$ on $(0, T)$ holds iff $\bar\eta < \ln R(t) / T$. -/
theorem firstOrderPsi_atomAt_period_neg_iff {T δ ηBar : ℝ} {c : ℝ → ℝ}
    (h : IsExistenceData T c (fun _ ↦ 1)) (hδ : 0 < δ) (hη : 0 ≤ ηBar) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (hI₁ : 0 < ∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r))
    (hI₂ : 0 < ∫ r in t..T, c r * Real.exp (δ * r)) :
    let α₀ := PeriodicStieltjes.atomAt h.period_pos T ⟨h.period_pos, le_rfl⟩
      (T * ηBar) (mul_nonneg h.period_pos.le hη)
    firstOrderPsi T δ ηBar c (fun _ ↦ 1) α₀ t < 0 ↔ ηBar < singleAtomThresholdLog T δ c t := by
  intro α₀; have hT := h.period_pos
  have hpos_arg : 0 < (ηBar + δ) * T := mul_pos (add_pos_of_nonneg_of_pos hη hδ) hT
  have hden_pos := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(ηBar + δ) * T < 0))
  have hpref_pos : 0 < (1 - Real.exp (-(ηBar + δ) * T))⁻¹ * δ⁻¹ * Real.exp (-(δ * (T + t))) :=
    mul_pos (mul_pos (inv_pos.mpr hden_pos) (inv_pos.mpr hδ)) (Real.exp_pos _)
  have he_t1 : 0 < Real.exp (δ * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hδ ht.1))
  have hdenR_pos :=
    mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht.2 hδ))) hI₁
  have hR_pos : 0 < singleAtomThresholdRatio T δ c t := div_pos (mul_pos he_t1 hI₂) hdenR_pos
  have hcancel : Real.exp (ηBar * T) * Real.exp (-(ηBar * T)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [firstOrderPsi_atomAt_period_eq_exp_factor h hδ hη (Ioo_subset_Icc_self ht),
    mul_neg_iff, or_iff_left (fun hp ↦ absurd hp.1 (not_lt_of_gt hpref_pos)), sub_neg,
    singleAtomThresholdLog_apply, lt_div_iff₀ hT, Real.lt_log_iff_exp_lt hR_pos,
    singleAtomThresholdRatio_apply, lt_div_iff₀ hdenR_pos]
  refine ⟨fun hbr ↦ ?_, fun hlt ↦ ⟨hpref_pos, ?_⟩⟩
  · linarith [mul_lt_mul_of_pos_left hbr.2 (Real.exp_pos (ηBar * T)),
      show Real.exp (ηBar * T) * (Real.exp (-(ηBar * T)) * (Real.exp (δ * t) - 1) *
        ∫ r in t..T, c r * Real.exp (δ * r)) =
        (Real.exp (δ * t) - 1) * ∫ r in t..T, c r * Real.exp (δ * r) by
          linear_combination ((Real.exp (δ * t) - 1) * ∫ r in t..T, c r * Real.exp (δ * r)) *
            hcancel]
  · linarith [mul_lt_mul_of_pos_left hlt (Real.exp_pos (-(ηBar * T))),
      show Real.exp (-(ηBar * T)) * (Real.exp (ηBar * T) *
        ((Real.exp (δ * T) - Real.exp (δ * t)) * ∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r))) =
        (Real.exp (δ * T) - Real.exp (δ * t)) * ∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r) by
          linear_combination ((Real.exp (δ * T) - Real.exp (δ * t)) *
            ∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) * hcancel]

/-! ### Exponentially weighted mean-value bounds and uniform threshold positivity -/

private lemma integral_mono_Ioo {u v : ℝ} (huv : u ≤ v) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume u v) (hg : IntervalIntegrable g volume u v)
    (hle : ∀ r ∈ Ioo u v, f r ≤ g r) : ∫ r in u..v, f r ≤ ∫ r in u..v, g r := by
  rcases eq_or_lt_of_le huv with rfl | _
  · simp
  · refine intervalIntegral.integral_mono_ae_restrict huv hf hg ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne u, ae_ne v] with r hru hrv hr
    exact hle r ⟨lt_of_le_of_ne hr.1 (Ne.symm hru), lt_of_le_of_ne hr.2 hrv⟩
private lemma gt_of_strictMonoOn_tendsto_right {a b cL : ℝ} {c : ℝ → ℝ}
    (hmono : StrictMonoOn c (Ioo a b)) (hL : Tendsto c (𝓝[>] a) (𝓝 cL))
    {x : ℝ} (hx : x ∈ Ioo a b) : cL < c x := by
  have hm : (a + x) / 2 ∈ Ioo a b := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  exact (le_of_tendsto hL <| Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith [hx.1]))
    fun _ hs ↦ (hmono ⟨hs.1, hs.2.trans hm.2⟩ hm hs.2).le).trans_lt
      (hmono hm hx (by linarith [hx.1]))
private lemma lt_of_strictMonoOn_tendsto_left {a b cR : ℝ} {c : ℝ → ℝ}
    (hmono : StrictMonoOn c (Ioo a b)) (hR : Tendsto c (𝓝[<] b) (𝓝 cR))
    {x : ℝ} (hx : x ∈ Ioo a b) : c x < cR := by
  have hm : (x + b) / 2 ∈ Ioo a b := ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩
  exact (hmono hx hm (by linarith [hx.2])).trans_le (ge_of_tendsto hR <|
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith [hx.2]))
      fun _ hs ↦ (hmono hm ⟨hm.1.trans hs.1, hs.2⟩ hs.1).le)
private lemma c_mul_exp_intervalIntegrable {δ a b : ℝ} {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume a b) :
    IntervalIntegrable (fun r ↦ c r * Real.exp (δ * r)) volume a b := by
  simpa only [zero_add] using intervalIntegrable_mul_exp_of_monotone (f := c)
    (α := fun _ ↦ (0 : ℝ)) δ hc (fun _ _ _ ↦ le_rfl)
private lemma integral_c_exp_le_const {δ u v K : ℝ} (hδ : 0 < δ) (huv : u ≤ v) {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume u v) (hle : ∀ r ∈ Ioo u v, c r ≤ K) :
    ∫ r in u..v, c r * Real.exp (δ * r) ≤ K * ((Real.exp (δ * v) - Real.exp (δ * u)) / δ) := by
  rw [← integral_exp_mul_const hδ.ne' u v, ← intervalIntegral.integral_const_mul]
  exact integral_mono_Ioo huv (c_mul_exp_intervalIntegrable hc)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable
      u v).const_mul K) fun r hr ↦ mul_le_mul_of_nonneg_right (hle r hr) (Real.exp_pos _).le
private lemma const_le_integral_c_exp {δ u v K : ℝ} (hδ : 0 < δ) (huv : u ≤ v) {c : ℝ → ℝ}
    (hc : IntervalIntegrable c volume u v) (hge : ∀ r ∈ Ioo u v, K ≤ c r) :
    K * ((Real.exp (δ * v) - Real.exp (δ * u)) / δ) ≤ ∫ r in u..v, c r * Real.exp (δ * r) := by
  rw [← integral_exp_mul_const hδ.ne' u v, ← intervalIntegral.integral_const_mul]
  exact integral_mono_Ioo huv (((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).intervalIntegrable u v).const_mul K)
    (c_mul_exp_intervalIntegrable hc)
    fun r hr ↦ mul_le_mul_of_nonneg_right (hge r hr) (Real.exp_pos _).le
private lemma integral_c_exp_strict_bounds {δ a b cL cR : ℝ} (hδ : 0 < δ) (hab : a < b)
    {c : ℝ → ℝ} (hc_int : IntervalIntegrable c volume a b) (hmono : StrictMonoOn c (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, cL < c r) (hR : ∀ r ∈ Ioo a b, c r < cR) :
    cL * ((Real.exp (δ * b) - Real.exp (δ * a)) / δ) < ∫ r in a..b, c r * Real.exp (δ * r) ∧
      ∫ r in a..b, c r * Real.exp (δ * r) < cR * ((Real.exp (δ * b) - Real.exp (δ * a)) / δ) := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hm_u : (a + b) / 2 ∈ uIcc a b := by rw [uIcc_of_le hab.le]; exact ⟨hm.1.le, hm.2.le⟩
  have hc1 := hc_int.mono_set (uIcc_subset_uIcc left_mem_uIcc hm_u)
  have hc2 := hc_int.mono_set (uIcc_subset_uIcc hm_u right_mem_uIcc)
  let E₁ := (Real.exp (δ * ((a + b) / 2)) - Real.exp (δ * a)) / δ
  let E₂ := (Real.exp (δ * b) - Real.exp (δ * ((a + b) / 2))) / δ
  have hE₁ := div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hm.1 hδ))) hδ
  have hE₂ := div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hm.2 hδ))) hδ
  have hlow1 := const_le_integral_c_exp hδ hm.1.le hc1 fun r hr ↦
    (hL r ⟨hr.1, hr.2.trans hm.2⟩).le
  have hlow2 := const_le_integral_c_exp hδ hm.2.le hc2 fun _ hr ↦
    (hmono hm ⟨hm.1.trans hr.1, hr.2⟩ hr.1).le
  have hhigh1 := integral_c_exp_le_const hδ hm.1.le hc1 fun _ hr ↦
    (hmono ⟨hr.1, hr.2.trans hm.2⟩ hm hr.2).le
  have hhigh2 := integral_c_exp_le_const hδ hm.2.le hc2 fun r hr ↦
    (hR r ⟨hm.1.trans hr.1, hr.2⟩).le
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (c_mul_exp_intervalIntegrable hc1) (c_mul_exp_intervalIntegrable hc2),
    show (Real.exp (δ * b) - Real.exp (δ * a)) / δ = E₁ + E₂ by dsimp [E₁, E₂]; ring,
    mul_add, mul_add]
  exact ⟨by linarith [mul_lt_mul_of_pos_right (hL _ hm) hE₂],
    by linarith [mul_lt_mul_of_pos_right (hR _ hm) hE₁]⟩
private lemma integral_c_exp_pos_of_pos_on {δ u v c₀ : ℝ} (hδ : 0 < δ) (huv : u < v)
    (hc₀ : 0 < c₀) {c : ℝ → ℝ} (hc : IntervalIntegrable c volume u v)
    (hge : ∀ r ∈ Ioo u v, c₀ ≤ c r) : 0 < ∫ r in u..v, c r * Real.exp (δ * r) :=
  (mul_pos hc₀ (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left huv hδ)))
    hδ)).trans_le (const_le_integral_c_exp hδ huv.le hc hge)

/-- Exponentially weighted integral mean-value identity on $(a, b)$. -/
theorem exists_mem_Ioo_weighted_exp_avg_eq {δ a b cL cR : ℝ} (hδ : 0 < δ) (hab : a < b)
    {c : ℝ → ℝ} (hc_int : IntervalIntegrable c volume a b) (hcont : ContinuousOn c (Ioo a b))
    (hmono : StrictMonoOn c (Ioo a b)) (hL : Tendsto c (𝓝[>] a) (𝓝 cL))
    (hR : Tendsto c (𝓝[<] b) (𝓝 cR)) :
    ∃ ξ ∈ Ioo a b,
      (∫ r in a..b, c r * Real.exp (δ * r)) / (∫ r in a..b, Real.exp (δ * r)) = c ξ := by
  have hexp_eq := integral_exp_mul_const hδ.ne' a b
  have hexp_pos := div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hδ))) hδ
  obtain ⟨hlow, hhigh⟩ := integral_c_exp_strict_bounds hδ hab hc_int hmono
    (fun _ hr ↦ gt_of_strictMonoOn_tendsto_right hmono hL hr)
    (fun _ hr ↦ lt_of_strictMonoOn_tendsto_left hmono hR hr)
  let A := (∫ r in a..b, c r * Real.exp (δ * r)) / (∫ r in a..b, Real.exp (δ * r))
  have hA_gt : cL < A := by dsimp [A]; rw [hexp_eq, lt_div_iff₀ hexp_pos]; exact hlow
  have hA_lt : A < cR := by dsimp [A]; rw [hexp_eq, div_lt_iff₀ hexp_pos]; exact hhigh
  obtain ⟨x₁, hx₁_lt, hx₁_mem⟩ :=
    ((hL.eventually (Iio_mem_nhds hA_gt)).and (Ioo_mem_nhdsGT hab)).exists
  obtain ⟨x₂, hx₂_gt, hx₂_mem⟩ :=
    ((hR.eventually (Ioi_mem_nhds hA_lt)).and (Ioo_mem_nhdsLT hx₁_mem.2)).exists
  have hsub : Icc x₁ x₂ ⊆ Ioo a b := fun _ hx ↦ ⟨hx₁_mem.1.trans_le hx.1, hx.2.trans_lt hx₂_mem.2⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    intermediate_value_Icc hx₂_mem.1.le (hcont.mono hsub) ⟨hx₁_lt.le, hx₂_gt.le⟩
  exact ⟨ξ, hsub hξ_mem, hξ_eq.symm⟩

/-- Strict comparison between prefix and tail exponentially weighted averages on $(0, T)$. -/
theorem weighted_exp_avg_lt {T δ c₀ cT : ℝ} (hδ : 0 < δ) {c : ℝ → ℝ}
    (hc_int : IntervalIntegrable c volume 0 T) (hmono : StrictMonoOn c (Ioo 0 T))
    (hc₀ : Tendsto c (𝓝[>] 0) (𝓝 c₀)) (hcT : Tendsto c (𝓝[<] T) (𝓝 cT))
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)) / (Real.exp (δ * t) - 1) <
      (∫ r in t..T, c r * Real.exp (δ * r)) / (Real.exp (δ * T) - Real.exp (δ * t)) := by
  have ht_u : t ∈ uIcc 0 T := by rw [uIcc_of_le (ht.1.trans ht.2).le]; exact ⟨ht.1.le, ht.2.le⟩
  have hb1 := (integral_c_exp_strict_bounds hδ ht.1
    (hc_int.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_u))
    (hmono.mono (Ioo_subset_Ioo_right ht.2.le))
    (fun _ hr ↦ gt_of_strictMonoOn_tendsto_right hmono hc₀ ⟨hr.1, hr.2.trans ht.2⟩)
    (fun _ hr ↦ hmono ⟨hr.1, hr.2.trans ht.2⟩ ht hr.2)).2
  have hb2 := (integral_c_exp_strict_bounds hδ ht.2
    (hc_int.mono_set (uIcc_subset_uIcc ht_u right_mem_uIcc))
    (hmono.mono (Ioo_subset_Ioo_left ht.1.le)) (fun _ hr ↦ hmono ht ⟨ht.1.trans hr.1, hr.2⟩ hr.1)
    (fun _ hr ↦ lt_of_strictMonoOn_tendsto_left hmono hcT ⟨ht.1.trans hr.1, hr.2⟩)).1
  simp only [mul_zero, Real.exp_zero, ← mul_div_assoc] at hb1 hb2
  have he1 : 0 < Real.exp (δ * t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hδ ht.1))
  have he2 := sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht.2 hδ))
  exact ((div_lt_div_iff₀ he1 hδ).mpr ((lt_div_iff₀ hδ).mp hb1)).trans
    ((div_lt_div_iff₀ hδ he2).mpr ((div_lt_iff₀ hδ).mp hb2))
private lemma ratio_ge_of_cross_bounds {A B I₁ I₂ p q δ : ℝ}
    (hδ : 0 < δ) (hB : 0 < B) (hI₁ : 0 < I₁) (hp : 0 < p) (hq : 0 < q)
    (h1 : δ * I₁ ≤ q * A) (h2 : p * B ≤ δ * I₂) : p / q ≤ (A * I₂) / (B * I₁) := by
  rw [div_le_div_iff₀ hq (mul_pos hB hI₁)]
  have hm := mul_le_mul h2 h1 (mul_nonneg hδ.le hI₁.le) ((mul_nonneg hp.le hB.le).trans h2)
  exact le_of_mul_le_mul_left
    (by linear_combination hm : δ * (p * (B * I₁)) ≤ δ * (A * I₂ * q)) hδ

/-- Uniform positive lower bound on `singleAtomThresholdLog` across all $t \in (0, T)$. -/
theorem exists_uniform_pos_singleAtomThresholdLog {T δ c₀ cT : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {c : ℝ → ℝ} (hc_per : Periodic c T) (hc_int : IntervalIntegrable c volume 0 T)
    (hmono : StrictMonoOn c (Ioo 0 T)) (hc₀_pos : 0 < c₀) (hc₀ : Tendsto c (𝓝[>] 0) (𝓝 c₀))
    (hcT_pos : 0 < cT) (hcT : Tendsto c (𝓝[<] T) (𝓝 cT)) :
    ∃ η₀ > 0, ∀ t ∈ Ioo 0 T, η₀ ≤ singleAtomThresholdLog T δ c t := by
  have hc_all := hc_per.intervalIntegrable₀ hT.ne' hc_int
  have hce_all := fun u v ↦ c_mul_exp_intervalIntegrable (δ := δ) (hc_all u v)
  have hcL_all := fun r (hr : r ∈ Ioo 0 T) ↦ gt_of_strictMonoOn_tendsto_right hmono hc₀ hr
  have hcR_all := fun r (hr : r ∈ Ioo 0 T) ↦ lt_of_strictMonoOn_tendsto_left hmono hcT hr
  have heT_pos : 0 < Real.exp (δ * T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hδ hT))
  obtain ⟨hM_gt, hM_lt⟩ := integral_c_exp_strict_bounds hδ hT hc_int hmono hcL_all hcR_all
  simp only [mul_zero, Real.exp_zero, ← mul_div_assoc] at hM_gt hM_lt
  let M := δ * (∫ r in (0 : ℝ)..T, c r * Real.exp (δ * r)) / (Real.exp (δ * T) - 1)
  have hM_gt' : c₀ < M := by
    dsimp [M]; rw [lt_div_iff₀ heT_pos]; linarith [(div_lt_iff₀ hδ).mp hM_gt]
  have hM_lt' : M < cT := by
    dsimp [M]; rw [div_lt_iff₀ heT_pos]; linarith [(lt_div_iff₀ hδ).mp hM_lt]
  have hM_pos : 0 < M := hc₀_pos.trans hM_gt'
  let m₁ := (c₀ + 2 * M) / 3; let m₂ := (2 * c₀ + M) / 3
  let n₁ := (2 * M + cT) / 3; let n₂ := (M + 2 * cT) / 3
  let I₁ : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, c r * Real.exp (δ * r)
  let I₂ : ℝ → ℝ := fun t ↦ ∫ r in t..T, c r * Real.exp (δ * r)
  have hI₁_cont : Continuous I₁ := intervalIntegral.continuous_primitive hce_all 0
  have hI₂_cont : Continuous I₂ := (continuous_const.sub hI₁_cont).congr fun t ↦
    intervalIntegral.integral_interval_sub_left (hce_all 0 T) (hce_all 0 t)
  have hI₁_pos : ∀ t ∈ Ioo 0 T, 0 < I₁ t := fun t ht ↦
    integral_c_exp_pos_of_pos_on hδ ht.1 hc₀_pos (hc_all 0 t)
      (fun r hr ↦ (hcL_all r ⟨hr.1, hr.2.trans ht.2⟩).le)
  have hexp_cont : Continuous (fun t ↦ Real.exp (δ * t)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hAR0 : ContinuousAt (fun t ↦ δ * I₂ t / (Real.exp (δ * T) - Real.exp (δ * t))) 0 :=
    (continuous_const.mul hI₂_cont).continuousAt.div (continuous_const.sub hexp_cont).continuousAt
      (by simp only [mul_zero, Real.exp_zero, ne_eq]; exact heT_pos.ne')
  have hALT : ContinuousAt (fun t ↦ δ * I₁ t / (Real.exp (δ * t) - 1)) T :=
    (continuous_const.mul hI₁_cont).continuousAt.div
      (hexp_cont.sub continuous_const).continuousAt heT_pos.ne'
  have hm₁_lt : m₁ < (fun t ↦ δ * I₂ t / (Real.exp (δ * T) - Real.exp (δ * t))) 0 := by
    simp only [I₂, mul_zero, Real.exp_zero]; change m₁ < M; dsimp [m₁]; linarith
  have hn₁_gt : (fun t ↦ δ * I₁ t / (Real.exp (δ * t) - 1)) T < n₁ := by
    change M < n₁; dsimp [n₁]; linarith
  have hsubT : Tendsto (fun s : ℝ ↦ T - s) (𝓝[>] 0) (𝓝[<] T) := by
    have hcont0 : ContinuousAt (fun s : ℝ ↦ T - s) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using hcont0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ hs ↦ sub_lt_self T hs⟩
  obtain ⟨u₁, hu₁_pos, hu₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
    (hc₀.eventually (Iio_mem_nhds (by dsimp [m₂]; linarith : c₀ < m₂))).and
      ((hAR0.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hm₁_lt))
  obtain ⟨u₂, hu₂_pos, hu₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp <|
    ((hcT.comp hsubT).eventually (Ioi_mem_nhds (by dsimp [n₂]; linarith : n₂ < cT))).and
      (((hALT.mono_left nhdsWithin_le_nhds).comp hsubT).eventually (Iio_mem_nhds hn₁_gt))
  let tL := min (u₁ / 2) (T / 3); let eR := min (u₂ / 2) (T / 3); let tR := T - eR
  have htL_pos : 0 < tL := lt_min (half_pos hu₁_pos) (by positivity)
  have heR_pos : 0 < eR := lt_min (half_pos hu₂_pos) (by positivity)
  have htLR : tL < tR := by
    dsimp [tL, tR, eR]
    linarith [min_le_right (u₁ / 2) (T / 3), min_le_right (u₂ / 2) (T / 3), hT]
  have hR_left : ∀ t ∈ Ioc 0 tL, m₁ / m₂ ≤ singleAtomThresholdRatio T δ c t := fun t ht ↦ by
    have ht_Ioo : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_lt (htLR.trans (by dsimp [tR]; linarith))⟩
    have ht_u₁ : t < u₁ := ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hu₁_pos))
    have hI₁_ub := integral_c_exp_le_const hδ ht.1.le (hc_all 0 t) fun r hr ↦
      (hu₁ ⟨hr.1, hr.2.trans ht_u₁⟩).1.le
    simp only [mul_zero, Real.exp_zero, ← mul_div_assoc] at hI₁_ub
    have he2 := sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht_Ioo.2 hδ))
    rw [singleAtomThresholdRatio_apply]
    exact ratio_ge_of_cross_bounds hδ he2 (hI₁_pos t ht_Ioo) (by dsimp [m₁]; positivity)
      (by dsimp [m₂]; positivity) (by linarith [(le_div_iff₀ hδ).mp hI₁_ub])
      ((lt_div_iff₀ he2).mp (hu₁ ⟨ht.1, ht_u₁⟩).2).le
  have hR_right : ∀ t ∈ Ico tR T, n₂ / n₁ ≤ singleAtomThresholdRatio T δ c t := fun t ht ↦ by
    have ht_Ioo : t ∈ Ioo 0 T := ⟨htL_pos.trans_le (htLR.le.trans ht.1), ht.2⟩
    have hsub_u₂ : T - t < u₂ := by
      have hm := (min_le_left _ (T / 3)).trans_lt (half_lt_self hu₂_pos)
      dsimp [tR, eR] at ht; linarith [ht.1]
    have hI₂_lb := const_le_integral_c_exp hδ ht.2.le (hc_all t T) fun r hr ↦ by
      have h := (hu₂ ⟨sub_pos.mpr hr.2, by linarith [hr.1]⟩).1
      simpa only [Function.comp_apply, sub_sub_cancel] using h.le
    rw [← mul_div_assoc] at hI₂_lb
    have he1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hδ ht_Ioo.1))
    have he2 := sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht.2 hδ))
    have ht_bd := (hu₂ ⟨sub_pos.mpr ht.2, hsub_u₂⟩).2
    simp only [Function.comp_apply, sub_sub_cancel] at ht_bd
    rw [singleAtomThresholdRatio_apply]
    exact ratio_ge_of_cross_bounds hδ he2 (hI₁_pos t ht_Ioo) (by dsimp [n₂]; positivity)
      (by dsimp [n₁]; positivity) ((div_lt_iff₀ he1).mp ht_bd).le
      (by linarith [(div_le_iff₀ hδ).mp hI₂_lb])
  have hR_cont : ContinuousOn (singleAtomThresholdRatio T δ c) (Icc tL tR) := by
    rw [singleAtomThresholdRatio_def]
    refine ((hexp_cont.sub continuous_const).mul hI₂_cont).continuousOn.div
      ((continuous_const.sub hexp_cont).mul hI₁_cont).continuousOn fun t ht ↦ ?_
    have ht_Ioo : t ∈ Ioo 0 T := ⟨htL_pos.trans_le ht.1, by dsimp [tR] at ht; linarith [ht.2]⟩
    exact (mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht_Ioo.2 hδ)))
      (hI₁_pos t ht_Ioo)).ne'
  obtain ⟨tMin, htMin_mem, htMin_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr htLR.le) hR_cont
  have htMin_Ioo : tMin ∈ Ioo 0 T :=
    ⟨htL_pos.trans_le htMin_mem.1, by dsimp [tR] at htMin_mem; linarith [htMin_mem.2]⟩
  have hR_tMin_gt1 : 1 < singleAtomThresholdRatio T δ c tMin := by
    have havg := weighted_exp_avg_lt hδ hc_int hmono hc₀ hcT htMin_Ioo
    have he1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hδ htMin_Ioo.1))
    have he2 := sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left htMin_Ioo.2 hδ))
    rw [div_lt_div_iff₀ he1 he2] at havg
    rw [singleAtomThresholdRatio_apply, one_lt_div (mul_pos he2 (hI₁_pos tMin htMin_Ioo))]
    nlinarith [havg]
  let rStar := min (min (m₁ / m₂) (n₂ / n₁)) (singleAtomThresholdRatio T δ c tMin)
  have hrStar_gt1 : 1 < rStar := lt_min
    (lt_min ((one_lt_div (by dsimp [m₂]; positivity)).mpr (by dsimp [m₁, m₂]; linarith))
      ((one_lt_div (by dsimp [n₁]; positivity)).mpr (by dsimp [n₁, n₂]; linarith))) hR_tMin_gt1
  refine ⟨Real.log rStar / T, div_pos (Real.log_pos hrStar_gt1) hT, fun t ht ↦ ?_⟩
  have hr_le : rStar ≤ singleAtomThresholdRatio T δ c t := by
    by_cases h1 : t ≤ tL
    · exact (le_trans (min_le_left _ _) (min_le_left _ _)).trans (hR_left t ⟨ht.1, h1⟩)
    · by_cases h2 : tR ≤ t
      · exact (le_trans (min_le_left _ _) (min_le_right _ _)).trans (hR_right t ⟨h2, ht.2⟩)
      · exact (min_le_right _ _).trans (htMin_min ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩)
  rw [singleAtomThresholdLog_apply]
  exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans hrStar_gt1) hr_le) hT.le

/-- Terminal periodic atom optimality for strictly increasing $c$ and small $\bar\eta > 0$. -/
theorem isOptimal_atomAt_period_of_small_etaBar {T δ c₀ cT : ℝ} {c : ℝ → ℝ}
    (h : IsExistenceData T c (fun _ ↦ 1)) (hδ : 0 < δ) (hmono : StrictMonoOn c (Ioo 0 T))
    (hc₀_pos : 0 < c₀) (hc₀ : Tendsto c (𝓝[>] 0) (𝓝 c₀))
    (hcT_pos : 0 < cT) (hcT : Tendsto c (𝓝[<] T) (𝓝 cT)) :
    ∃ η₀ > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), ηBar < η₀ →
      IsOptimal T δ ηBar c (fun _ ↦ 1)
        (PeriodicStieltjes.atomAt h.period_pos T ⟨h.period_pos, le_rfl⟩
          (T * ηBar) (mul_pos h.period_pos hη).le) := by
  have hT := h.period_pos
  have hcL_all := fun r (hr : r ∈ Ioo 0 T) ↦ gt_of_strictMonoOn_tendsto_right hmono hc₀ hr
  obtain ⟨η₀, hη₀_pos, hη₀_le⟩ := exists_uniform_pos_singleAtomThresholdLog hT hδ
    h.c_periodic h.c_integrable hmono hc₀_pos hc₀ hcT_pos hcT
  refine ⟨η₀, hη₀_pos, fun ηBar hη hη_lt ↦ ?_⟩
  let α₀ := PeriodicStieltjes.atomAt hT T ⟨hT, le_rfl⟩ (T * ηBar) (mul_pos hT hη).le
  have hα₀_T : α₀ T = T * ηBar :=
    PeriodicStieltjes.atomAt_apply_period hT T ⟨hT, le_rfl⟩ (T * ηBar) (mul_pos hT hη).le
  have hpsi_le : ∀ t ∈ Icc 0 T, firstOrderPsi T δ ηBar c (fun _ ↦ 1) α₀ t ≤ 0 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · rcases eq_or_lt_of_le ht.2 with rfl | htT
      · rw [firstOrderPsi_period h α₀]
      · exact ((firstOrderPsi_atomAt_period_neg_iff h hδ hη.le ⟨ht0, htT⟩
          (integral_c_exp_pos_of_pos_on hδ ht0 hc₀_pos (h.c_intervalIntegrable 0 t)
            fun r hr ↦ (hcL_all r ⟨hr.1, hr.2.trans htT⟩).le)
          (integral_c_exp_pos_of_pos_on hδ htT hc₀_pos (h.c_intervalIntegrable t T)
            fun r hr ↦ (hcL_all r ⟨ht0.trans hr.1, hr.2⟩).le)).mpr
          (hη_lt.trans_le (hη₀_le t ⟨ht0, htT⟩))).le
  have hmax_zero : firstOrderPsiMax T δ ηBar c (fun _ ↦ 1) α₀ = 0 := le_antisymm
    (by rw [firstOrderPsiMax_def]
        exact csSup_le ((nonempty_Icc.mpr hT.le).image _) fun _ ⟨t, ht, hyt⟩ ↦ hyt ▸ hpsi_le t ht)
    (by simpa only [firstOrderPsi_zero] using
          firstOrderPsi_le_max_of_mem_Icc (δ := δ) (ηBar := ηBar) h α₀ ⟨le_rfl, hT.le⟩)
  rw [isOptimal_iff_activeSupport_subset_argmax h hδ hη hα₀_T]; intro t ht_supp
  obtain ⟨k, rfl⟩ := PeriodicStieltjes.activeSupport_atomAt_subset hT T ⟨hT, le_rfl⟩
    (T * ηBar) (mul_pos hT hη).le ht_supp
  have hper := (firstOrderPsi_periodic (δ := δ) h α₀ hα₀_T).zsmul k T
  simp only [zsmul_eq_mul] at hper; rw [hper, firstOrderPsi_period h α₀, hmax_zero]

/-! ### Sharp repaired single-jump proposition and `sawtoothDownInflow` application -/

private lemma isOptimal_congr_ae_c {T δ ηBar : ℝ} {c₁ c₂ w : ℝ → ℝ}
    (hc : c₁ =ᵐ[volume] c₂) (α : PeriodicStieltjes T) :
    IsOptimal T δ ηBar c₁ w α ↔ IsOptimal T δ ηBar c₂ w α := by
  have hstate : ∀ β : PeriodicStieltjes T, ∀ t : ℝ,
      stateOp T δ ηBar c₁ β t = stateOp T δ ηBar c₂ β t := fun β t ↦ by
    have hi : ∀ a b, ∫ r in a..b, c₁ r * Real.exp (β r + δ * r) =
        ∫ r in a..b, c₂ r * Real.exp (β r + δ * r) := fun a b ↦
      intervalIntegral.integral_congr_ae (hc.mono fun r hr _ ↦ by rw [hr])
    rw [stateOp_def, stateOp_def, hi 0 t, hi t T]
  have hcost : ∀ β : PeriodicStieltjes T,
      costFunctional T δ ηBar c₁ w β = costFunctional T δ ηBar c₂ w β := fun β ↦ by
    rw [costFunctional_def, costFunctional_def]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [hstate β t]
  simp only [isOptimal_iff, hcost]
private lemma isExistenceData_congr_ae_shift {T : ℝ} {c cTilde : ℝ → ℝ}
    (h : IsExistenceData T c (fun _ ↦ 1)) (tStar : ℝ)
    (hcTilde_per : Periodic cTilde T) (hcTilde_ae : cTilde =ᵐ[volume] fun s ↦ c (s + tStar)) :
    IsExistenceData T cTilde (fun _ ↦ 1) := by
  have hcShift_int : IntervalIntegrable (fun s ↦ c (s + tStar)) volume 0 T := by
    simpa [zero_add] using (h.c_intervalIntegrable tStar (T + tStar)).comp_add_right tStar
  have hcShift_nn := (quasiMeasurePreserving_add_right volume tStar).ae h.c_ae_nonneg
  refine (isExistenceData_iff T cTilde (fun _ ↦ 1)).mpr
    ⟨h.period_pos, hcTilde_per, fun _ ↦ rfl,
      hcShift_int.congr_ae (ae_restrict_of_ae hcTilde_ae.symm), intervalIntegrable_const,
      by filter_upwards [hcTilde_ae, hcShift_nn] with _ hs1 hs2; linarith,
      Eventually.of_forall (fun _ ↦ zero_le_one), fun hzero ↦ ?_,
      fun hw0 ↦ let ⟨_, ht⟩ := hw0.exists; one_ne_zero ht,
      Or.inr (Eventually.of_forall fun _ ↦ zero_lt_one)⟩
  have hae0 : (fun s ↦ c (s + tStar)) =ᵐ[volume] (fun _ ↦ (0 : ℝ)) := hcTilde_ae.symm.trans hzero
  have hint0 : ∫ s in (0 : ℝ)..T, c (s + tStar) = 0 :=
    (intervalIntegral.integral_congr_ae (hae0.mono fun _ hr _ ↦ hr)).trans
      intervalIntegral.integral_zero
  rw [intervalIntegral.integral_comp_add_right c tStar, zero_add, add_comm T tStar,
    h.c_periodic.intervalIntegral_add_eq tStar 0, zero_add] at hint0
  exact absurd hint0 h.integral_c_pos.ne'
private lemma tendsto_add_nhdsGT (a d : ℝ) :
    Tendsto (fun s : ℝ ↦ s + d) (𝓝[>] a) (𝓝[>] (a + d)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_add_const d).continuousAt.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hs ↦ by simp only [mem_Ioi] at hs ⊢; linarith⟩
private lemma tendsto_add_nhdsLT (a d : ℝ) :
    Tendsto (fun s : ℝ ↦ s + d) (𝓝[<] a) (𝓝[<] (a + d)) :=
  tendsto_nhdsWithin_iff.mpr ⟨(continuous_add_const d).continuousAt.mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hs ↦ by simp only [mem_Iio] at hs ⊢; linarith⟩
private lemma rightLim_period_eq_zero {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) :
    rightLim c T = rightLim c 0 := by
  have hsub := tendsto_add_nhdsGT T (-T); rw [add_neg_cancel] at hsub
  exact rightLim_eq_of_tendsto <| ((h.tendsto_c_right 0).1.comp hsub).congr fun s ↦ by
    simpa [sub_eq_add_neg] using (h.c_periodic (s - T)).symm
private def seamShiftedInflow (T tStar : ℝ) (c : ℝ → ℝ) (s : ℝ) : ℝ :=
  if Int.fract ((s - (T - tStar)) / T) = 0 then (leftLim c T + rightLim c 0) / 2
  else c (s + tStar)
private lemma seamShiftedInflow_periodic {T tStar : ℝ} (hT : 0 < T) {c : ℝ → ℝ}
    (hc_per : Periodic c T) : Periodic (seamShiftedInflow T tStar c) T := fun s ↦ by
  have hf : (s + T - (T - tStar)) / T = (s - (T - tStar)) / T + 1 := by field_simp [hT.ne']; ring
  simp only [seamShiftedInflow, hf, Int.fract_add_one,
    show s + T + tStar = (s + tStar) + T by ring, hc_per (s + tStar)]
private lemma seamShiftedInflow_ae_eq {T tStar : ℝ} (hT : 0 < T) (c : ℝ → ℝ) :
    seamShiftedInflow T tStar c =ᵐ[volume] fun s ↦ c (s + tStar) := by
  have hae : ∀ᵐ s : ℝ, s ∉ Set.range (fun k : ℤ ↦ (T - tStar) + (k : ℝ) * T) := by
    rw [ae_iff, show {s | ¬ s ∉ Set.range (fun k : ℤ ↦ (T - tStar) + (k : ℝ) * T)} =
      Set.range (fun k : ℤ ↦ (T - tStar) + (k : ℝ) * T) by ext; simp]
    exact (Set.countable_range _).measure_zero volume
  filter_upwards [hae] with s hs
  refine ite_eq_right_iff.mpr fun hfr ↦ absurd ⟨⌊(s - (T - tStar)) / T⌋, ?_⟩ hs
  have hfl := Int.fract_add_floor ((s - (T - tStar)) / T); rw [hfr, zero_add] at hfl
  linarith [(div_eq_iff hT.ne').mp hfl.symm]
private lemma seamShiftedInflow_of_mem_Ioo_ne {T tStar : ℝ} (htStar : tStar ∈ Ioo 0 T)
    (c : ℝ → ℝ) {s : ℝ} (hs : s ∈ Ioo 0 T) (hne : s ≠ T - tStar) :
    seamShiftedInflow T tStar c s = c (s + tStar) := by
  have hT : 0 < T := htStar.1.trans htStar.2
  refine ite_eq_right_iff.mpr fun hfr ↦ False.elim (hne ?_)
  have hfl := Int.fract_add_floor ((s - (T - tStar)) / T); rw [hfr, zero_add] at hfl
  let k : ℤ := ⌊(s - (T - tStar)) / T⌋; have hk_eq : (k : ℝ) = (s - (T - tStar)) / T := hfl
  have h1 : (-1 : ℤ) < k := by
    exact_mod_cast (show (-1 : ℝ) < k by rw [hk_eq, lt_div_iff₀ hT]; linarith [hs.1, htStar.1])
  have h2 : k < (1 : ℤ) := by
    exact_mod_cast (show (k : ℝ) < 1 by rw [hk_eq, div_lt_iff₀ hT]; linarith [hs.2, htStar.2])
  rw [(by omega : k = 0), Int.cast_zero] at hk_eq; linarith [(div_eq_iff hT.ne').mp hk_eq.symm]

/-- Strict monotonicity of $c$ on $(0, t^*)$ and $(t^*, T)$ with $t^* = T \vee c(T^-) \le c(0^+)$
entails a strict downward jump $c(t^*+) < c(t^*-)$ at $t^* \in (0, T]$. -/
theorem rightLim_lt_leftLim_of_strictMonoOn {T : ℝ} {c : ℝ → ℝ}
    (h : IsPiecewiseRegularData T c (fun _ ↦ 1)) {tStar : ℝ} (htStar : tStar ∈ Ioc 0 T)
    (hmono_left : StrictMonoOn c (Ioo 0 tStar)) (hmono_right : StrictMonoOn c (Ioo tStar T))
    (hbd : tStar = T ∨ leftLim c T ≤ rightLim c 0) : rightLim c tStar < leftLim c tStar := by
  rcases eq_or_lt_of_le htStar.2 with htStar_eq | hlt
  · rw [htStar_eq, rightLim_period_eq_zero h]; rw [htStar_eq] at hmono_left
    have hx : T / 2 ∈ Ioo 0 T := ⟨half_pos h.period_pos, half_lt_self h.period_pos⟩
    exact (gt_of_strictMonoOn_tendsto_right hmono_left (h.tendsto_c_right 0).1 hx).trans
      (lt_of_strictMonoOn_tendsto_left hmono_left (h.tendsto_c_left T).1 hx)
  · have hx1 : tStar / 2 ∈ Ioo 0 tStar := ⟨half_pos htStar.1, half_lt_self htStar.1⟩
    have hx2 : (tStar + T) / 2 ∈ Ioo tStar T := ⟨by linarith, by linarith⟩
    exact (((gt_of_strictMonoOn_tendsto_right hmono_right (h.tendsto_c_right tStar).1 hx2).trans
      (lt_of_strictMonoOn_tendsto_left hmono_right (h.tendsto_c_left T).1 hx2)).trans_le
      (hbd.resolve_left hlt.ne)).trans
      ((gt_of_strictMonoOn_tendsto_right hmono_left (h.tendsto_c_right 0).1 hx1).trans
      (lt_of_strictMonoOn_tendsto_left hmono_left (h.tendsto_c_left tStar).1 hx1))

/-- Pure-atom optimality for a periodic inflow with a single downward jump at $t^* \in (0, T]$
and period-boundary compatibility $t^* = T \vee c(T^-) \le c(0^+)$. -/
theorem optControl_eq_atomAt_of_small_etaBar {T δ : ℝ} {c : ℝ → ℝ}
    (h : IsPiecewiseRegularData T c (fun _ ↦ 1)) (hδ : 0 < δ)
    {tStar : ℝ} (htStar_mem : tStar ∈ Ioc 0 T) (hmono_left : StrictMonoOn c (Ioo 0 tStar))
    (hmono_right : StrictMonoOn c (Ioo tStar T)) (hjump : rightLim c tStar < leftLim c tStar)
    (htStar_bd : tStar = T ∨ leftLim c T ≤ rightLim c 0) :
    ∃ η₀ > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), ηBar < η₀ →
      optControl T δ ηBar c (fun _ ↦ 1) h.toIsExistenceData hδ hη =
        PeriodicStieltjes.atomAt h.period_pos tStar htStar_mem
          (T * ηBar) (mul_pos h.period_pos hη).le ∧
      (∀ t ∈ Icc 0 T,
        optControl T δ ηBar c (fun _ ↦ 1) h.toIsExistenceData hδ hη t =
          if t < tStar then 0 else ηBar * T) ∧
      (optControl T δ ηBar c (fun _ ↦ 1) h.toIsExistenceData hδ hη).activeSupport =
        {t : ℝ | ∃ k : ℤ, t = tStar + k * T} := by
  have hT := h.period_pos
  have hcL_pos : 0 < leftLim c tStar := (h.tendsto_c_right tStar).2.trans hjump
  have hsuff : ∃ η₀ > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), ηBar < η₀ →
      IsOptimal T δ ηBar c (fun _ ↦ 1)
        (PeriodicStieltjes.atomAt hT tStar htStar_mem (T * ηBar) (mul_pos hT hη).le) := by
    rcases eq_or_lt_of_le htStar_mem.2 with htStar_eq | hlt
    · subst htStar_eq
      exact isOptimal_atomAt_period_of_small_etaBar h.toIsExistenceData hδ hmono_left
        (h.tendsto_c_right 0).2 (h.tendsto_c_right 0).1 hcL_pos (h.tendsto_c_left tStar).1
    · have hbd_le : leftLim c T ≤ rightLim c 0 := htStar_bd.resolve_left hlt.ne
      have htStar_Ioo : tStar ∈ Ioo 0 T := ⟨htStar_mem.1, hlt⟩
      have hs₀_Ioo : T - tStar ∈ Ioo 0 T := ⟨by linarith, by linarith [htStar_mem.1]⟩
      let cTilde := seamShiftedInflow T tStar c
      have hcTilde_ae := seamShiftedInflow_ae_eq (tStar := tStar) hT c
      have hcTilde_ex := isExistenceData_congr_ae_shift h.toIsExistenceData tStar
        (seamShiftedInflow_periodic hT h.c_periodic) hcTilde_ae
      have hleft_br : ∀ s ∈ Ioo 0 (T - tStar),
          cTilde s = c (s + tStar) ∧ cTilde s < (leftLim c T + rightLim c 0) / 2 := fun s hs ↦ by
        have heq := seamShiftedInflow_of_mem_Ioo_ne htStar_Ioo c
          ⟨hs.1, hs.2.trans hs₀_Ioo.2⟩ hs.2.ne
        have hlt_T := lt_of_strictMonoOn_tendsto_left hmono_right (h.tendsto_c_left T).1
          (x := s + tStar) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact ⟨heq, by change seamShiftedInflow T tStar c s < _; rw [heq]; linarith⟩
      have hright_br : ∀ s ∈ Ioo (T - tStar) T,
          cTilde s = c (s + tStar - T) ∧ (leftLim c T + rightLim c 0) / 2 < cTilde s :=
        fun s hs ↦ by
          have heq := seamShiftedInflow_of_mem_Ioo_ne htStar_Ioo c
            ⟨hs₀_Ioo.1.trans hs.1, hs.2⟩ hs.1.ne'
          have hper_s := h.c_periodic (s + tStar - T); rw [sub_add_cancel] at hper_s
          have hgt_0 := gt_of_strictMonoOn_tendsto_right hmono_left (h.tendsto_c_right 0).1
            (x := s + tStar - T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact ⟨heq.trans hper_s,
            by change _ < seamShiftedInflow T tStar c s; rw [heq, hper_s]; linarith⟩
      have hcTilde_s₀ : cTilde (T - tStar) = (leftLim c T + rightLim c 0) / 2 := by
        simp [cTilde, seamShiftedInflow]
      have hcTilde_mono : StrictMonoOn cTilde (Ioo 0 T) := fun x hx y hy hxy ↦ by
        rcases lt_trichotomy y (T - tStar) with hy_lt | rfl | hy_gt
        · rw [(hleft_br x ⟨hx.1, hxy.trans hy_lt⟩).1, (hleft_br y ⟨hy.1, hy_lt⟩).1]
          exact hmono_right ⟨by linarith [hx.1], by linarith⟩
            ⟨by linarith [hy.1], by linarith⟩ (by linarith)
        · rw [hcTilde_s₀]; exact (hleft_br x ⟨hx.1, hxy⟩).2
        · rcases lt_trichotomy x (T - tStar) with hx_lt | rfl | hx_gt
          · exact (hleft_br x ⟨hx.1, hx_lt⟩).2.trans (hright_br y ⟨hy_gt, hy.2⟩).2
          · rw [hcTilde_s₀]; exact (hright_br y ⟨hy_gt, hy.2⟩).2
          · rw [(hright_br x ⟨hx_gt, hx.2⟩).1, (hright_br y ⟨hy_gt, hy.2⟩).1]
            exact hmono_left ⟨by linarith, by linarith [hx.2]⟩
              ⟨by linarith, by linarith [hy.2]⟩ (by linarith)
      have hcTilde_0 : Tendsto cTilde (𝓝[>] 0) (𝓝 (rightLim c tStar)) := by
        have hmap := tendsto_add_nhdsGT 0 tStar; rw [zero_add] at hmap
        exact ((h.tendsto_c_right tStar).1.comp hmap).congr'
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hs₀_Ioo.1) fun s hs ↦
            (hleft_br s hs).1.symm)
      have hcTilde_T : Tendsto cTilde (𝓝[<] T) (𝓝 (leftLim c tStar)) := by
        have hmap := tendsto_add_nhdsLT T (tStar - T); rw [add_sub_cancel] at hmap
        exact ((h.tendsto_c_left tStar).1.comp hmap).congr'
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hs₀_Ioo.2) fun s hs ↦
            by simpa [add_sub_assoc] using (hright_br s hs).1.symm)
      obtain ⟨η₀, hη₀_pos, hopt_tilde⟩ := isOptimal_atomAt_period_of_small_etaBar hcTilde_ex hδ
        hcTilde_mono (h.tendsto_c_right tStar).2 hcTilde_0 hcL_pos hcTilde_T
      refine ⟨η₀, hη₀_pos, fun ηBar hη hη_lt ↦ ?_⟩
      have hopt1 := (isOptimal_congr_ae_c hcTilde_ae
        (PeriodicStieltjes.atomAt hT T ⟨hT, le_rfl⟩ (T * ηBar) (mul_pos hT hη).le)).mp
        (hopt_tilde ηBar hη hη_lt)
      rw [← PeriodicStieltjes.atomAt_shift_self hT tStar htStar_mem
        (T * ηBar) (mul_pos hT hη).le] at hopt1
      exact (isOptimal_shift_iff hT h.c_periodic (fun _ ↦ rfl) h.toIsExistenceData.c_integrable
        (PeriodicStieltjes.atomAt hT tStar htStar_mem (T * ηBar) (mul_pos hT hη).le)
        tStar).mp hopt1
  obtain ⟨η₀, hη₀_pos, hopt⟩ := hsuff; refine ⟨η₀, hη₀_pos, fun ηBar hη hη_lt ↦ ?_⟩
  have heq : optControl T δ ηBar c (fun _ ↦ 1) h.toIsExistenceData hδ hη =
      PeriodicStieltjes.atomAt hT tStar htStar_mem (T * ηBar) (mul_pos hT hη).le :=
    (optControl_unique h.toIsExistenceData hδ hη (hopt ηBar hη hη_lt)).symm
  exact ⟨heq, fun t ht ↦ by
      rw [heq, PeriodicStieltjes.atomAt_eq_ite_of_mem_Icc hT tStar htStar_mem
        (T * ηBar) (mul_pos hT hη).le ht, mul_comm T ηBar],
    heq ▸ PeriodicStieltjes.activeSupport_atomAt hT tStar htStar_mem
      (mul_pos hT hη).le (mul_pos hT hη)⟩

/-- Pure-atom optimality when $t^*$ is the unique jump discontinuity of $c$ in $(0, T]$, in which
case $c(t^*+) < c(t^*-)$ and $t^* = T \vee c(T^-) = c(0^+)$ hold automatically. -/
theorem optControl_eq_atomAt_of_unique_jump {T δ : ℝ} {c : ℝ → ℝ}
    (h : IsPiecewiseRegularData T c (fun _ ↦ 1)) (hδ : 0 < δ)
    {tStar : ℝ} (htStar_mem : tStar ∈ Ioc 0 T) (hmono_left : StrictMonoOn c (Ioo 0 tStar))
    (hmono_right : StrictMonoOn c (Ioo tStar T))
    (huniq : jumpDiscontinuitySet c (fun _ ↦ 1) ∩ Ioc 0 T = {tStar}) :
    (tStar = T ∨ leftLim c T = rightLim c 0) ∧
      ∃ η₀ > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), ηBar < η₀ →
        optControl T δ ηBar c (fun _ ↦ 1) h.toIsExistenceData hδ hη =
          PeriodicStieltjes.atomAt h.period_pos tStar htStar_mem
            (T * ηBar) (mul_pos h.period_pos hη).le ∧
        (∀ t ∈ Icc 0 T,
          optControl T δ ηBar c (fun _ ↦ 1) h.toIsExistenceData hδ hη t =
            if t < tStar then 0 else ηBar * T) ∧
        (optControl T δ ηBar c (fun _ ↦ 1) h.toIsExistenceData hδ hη).activeSupport =
          {t : ℝ | ∃ k : ℤ, t = tStar + k * T} := by
  have hbd_eq : tStar = T ∨ leftLim c T = rightLim c 0 := by
    rcases eq_or_lt_of_le htStar_mem.2 with htStar_eq | hlt
    · exact Or.inl htStar_eq
    · right
      have hnotD : T ∉ jumpDiscontinuitySet c (fun _ ↦ 1) := fun hTD ↦
        hlt.ne (mem_singleton_iff.mp (huniq ▸ ⟨hTD, h.period_pos, le_rfl⟩)).symm
      rw [mem_jumpDiscontinuitySet_iff, show costRatio c (fun _ ↦ 1) = c from
        funext fun x ↦ by rw [costRatio_def, div_one], not_not] at hnotD
      exact hnotD.symm.trans (rightLim_period_eq_zero h)
  have hbd_le : tStar = T ∨ leftLim c T ≤ rightLim c 0 := hbd_eq.imp id le_of_eq
  exact ⟨hbd_eq, optControl_eq_atomAt_of_small_etaBar h hδ htStar_mem hmono_left hmono_right
    (rightLim_lt_leftLim_of_strictMonoOn h htStar_mem hmono_left hmono_right hbd_le) hbd_le⟩

/-- Pure-atom optimality for `sawtoothDownInflow` at $\tfrac{1}{2} + \mathbb{Z}$. -/
theorem sawtoothDownInflow_pure_atom_for_small_etaBar {δ : ℝ} (hδ : 0 < δ) :
    ∃ η₀ > 0, ∀ (ηBar : ℝ) (hη : 0 < ηBar), ηBar < η₀ →
      optControl 1 δ ηBar sawtoothDownInflow (fun _ ↦ 1)
          sawtoothDownInflow_isExistenceData hδ hη =
        PeriodicStieltjes.atomAt zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
          (1 * ηBar) (mul_pos zero_lt_one hη).le ∧
      (∀ t ∈ Icc 0 1,
        optControl 1 δ ηBar sawtoothDownInflow (fun _ ↦ 1)
            sawtoothDownInflow_isExistenceData hδ hη t =
          if t < (1 / 2 : ℝ) then 0 else ηBar) ∧
      (optControl 1 δ ηBar sawtoothDownInflow (fun _ ↦ 1)
          sawtoothDownInflow_isExistenceData hδ hη).activeSupport =
        {t : ℝ | ∃ k : ℤ, t = (1 / 2 : ℝ) + k} := by
  have huniq : jumpDiscontinuitySet sawtoothDownInflow (fun _ ↦ 1) ∩ Ioc 0 1 = {1 / 2} := by
    rw [jumpDiscontinuitySet_sawtoothDownInflow]; ext t
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_singleton_iff]
    refine ⟨fun ⟨⟨k, hk⟩, ht0, ht1⟩ ↦ ?_, fun ht ↦ ⟨⟨0, by simp [ht]⟩, by rw [ht]; norm_num⟩⟩
    have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [ht0, hk] : (-1 : ℝ) < k)
    have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [ht1, hk] : (k : ℝ) < 1)
    rw [hk, (by omega : k = 0)]; simp
  obtain ⟨_, η₀, hη₀_pos, hres⟩ := optControl_eq_atomAt_of_unique_jump
    sawtoothDownInflow_isPiecewiseRegularData hδ (tStar := 1 / 2) ⟨by norm_num, by norm_num⟩
    sawtoothDownInflow_strictMonoOn_left sawtoothDownInflow_strictMonoOn_right huniq
  exact ⟨η₀, hη₀_pos, fun ηBar hη hη_lt ↦ let ⟨heq, hite, hsupp⟩ := hres ηBar hη hη_lt
    ⟨heq, fun t ht ↦ by simpa only [mul_one] using hite t ht,
      by simpa only [mul_one] using hsupp⟩⟩

/-! ### Counterexample when period-boundary compatibility $c(T^-) \le c(0^+)$ is omitted -/

/-- Piecewise-affine $1$-periodic inflow equal to $1 + s$ on $s = \{t\} \in [0, \tfrac{1}{2})$
and $\tfrac{5}{4} + 20(s - \tfrac{1}{2})$ on $s = \{t\} \in [\tfrac{1}{2}, 1)$. -/
def propSdCounterInflow (t : ℝ) : ℝ :=
  let s := Int.fract t; if s < (1 / 2 : ℝ) then 1 + s else (5 / 4 : ℝ) + 20 * (s - 1 / 2)
lemma propSdCounterInflow_def : propSdCounterInflow = fun t ↦
    let s := Int.fract t
    if s < (1 / 2 : ℝ) then 1 + s else (5 / 4 : ℝ) + 20 * (s - 1 / 2) := by rfl
@[simp] lemma propSdCounterInflow_apply (t : ℝ) : propSdCounterInflow t =
    if Int.fract t < (1 / 2 : ℝ) then 1 + Int.fract t
    else (5 / 4 : ℝ) + 20 * (Int.fract t - 1 / 2) := by rfl
lemma propSdCounterInflow_periodic : Periodic propSdCounterInflow 1 := fun t ↦ by
  simp only [propSdCounterInflow_apply, Int.fract_add_one]
lemma propSdCounterInflow_of_mem_Ico_left {t : ℝ} (ht : t ∈ Ico (0 : ℝ) (1 / 2)) :
    propSdCounterInflow t = 1 + t := by
  rw [propSdCounterInflow_apply, Int.fract_eq_self.mpr ⟨ht.1, ht.2.trans (by norm_num)⟩,
    ite_eq_left_iff.mpr (fun h ↦ absurd ht.2 h)]
lemma propSdCounterInflow_of_mem_Ico_right {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    propSdCounterInflow t = (5 / 4 : ℝ) + 20 * (t - 1 / 2) := by
  rw [propSdCounterInflow_apply, Int.fract_eq_self.mpr ⟨le_trans (by norm_num) ht.1, ht.2⟩,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr ht.1))]
private lemma propSdCounterInflow_bounds (t : ℝ) :
    1 ≤ propSdCounterInflow t ∧ propSdCounterInflow t ≤ 45 / 4 := by
  have hs0 := Int.fract_nonneg t; have hs1 := Int.fract_lt_one t
  simp only [propSdCounterInflow_apply]; split_ifs <;> constructor <;> linarith
private def counterCellSlope (m : ℤ) : ℝ := if m % 2 = 0 then 1 else 20
private def counterCellIntercept (m : ℤ) : ℝ :=
  if m % 2 = 0 then 1 - (m / 2 : ℤ) else -(35 / 4 : ℝ) - 20 * (m / 2 : ℤ)
private lemma mem_half_cell (t : ℝ) : t ∈ Ico ((⌊2 * t⌋ : ℝ) / 2) (((⌊2 * t⌋ : ℝ) + 1) / 2) :=
  ⟨by linarith [Int.floor_le (2 * t)], by linarith [Int.lt_floor_add_one (2 * t)]⟩
private lemma propSdCounterInflow_cell_eq (m : ℤ) {t : ℝ}
    (ht : t ∈ Ico ((m : ℝ) / 2) (((m : ℝ) + 1) / 2)) :
    propSdCounterInflow t = counterCellSlope m * t + counterCellIntercept m := by
  let k : ℤ := m / 2; have hk_div : m / 2 = k := rfl
  have h1 : (k : ℝ) ≤ (m : ℝ) / 2 := by
    have : 2 * k ≤ m := by omega
    have h : (2 * k : ℝ) ≤ m := by exact_mod_cast this
    linarith
  have h2 : ((m : ℝ) + 1) / 2 ≤ (k : ℝ) + 1 := by
    have : m + 1 ≤ 2 * k + 2 := by omega
    have h : (m : ℝ) + 1 ≤ 2 * (k : ℝ) + 2 := by exact_mod_cast this
    linarith
  have hfl : ⌊t⌋ = k := Int.floor_eq_iff.mpr ⟨h1.trans ht.1, ht.2.trans_le h2⟩
  have hfr : Int.fract t = t - k := by have h := Int.fract_add_floor t; rw [hfl] at h; linarith
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
  · have hm_eq : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show m = 2 * k by omega)
    rw [propSdCounterInflow_apply,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith [ht.2] : Int.fract t < 1 / 2) h), hfr]
    simp only [counterCellSlope, counterCellIntercept, hm0, hk_div, ↓reduceIte]; ring
  · have hm_eq : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (show m = 2 * k + 1 by omega)
    have hne : m % 2 ≠ 0 := by omega
    rw [propSdCounterInflow_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr (by linarith [ht.1]))), hfr]
    simp only [counterCellSlope, counterCellIntercept, hne, hk_div, ↓reduceIte]; ring
private lemma counterCell_grid_vals (m : ℤ) :
    counterCellSlope m * ((m : ℝ) / 2) + counterCellIntercept m =
        (if m % 2 = 0 then (1 : ℝ) else (5 / 4 : ℝ)) ∧
      counterCellSlope (m - 1) * ((m : ℝ) / 2) + counterCellIntercept (m - 1) =
        (if m % 2 = 0 then (45 / 4 : ℝ) else (3 / 2 : ℝ)) := by
  let k : ℤ := m / 2; have hk_div : m / 2 = k := rfl
  rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with hm0 | hm1
  · have hk : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show m = 2 * k by omega)
    have hm1 : (m - 1) % 2 ≠ 0 ∧ (m - 1) / 2 = k - 1 := by omega
    simp only [counterCellSlope, counterCellIntercept, hm0, hm1.1, hm1.2, hk_div, ↓reduceIte]
    rw [hk]; constructor <;> (push_cast; ring)
  · have hk : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast (show m = 2 * k + 1 by omega)
    have hm1 : m % 2 ≠ 0 ∧ (m - 1) % 2 = 0 ∧ (m - 1) / 2 = k := by omega
    simp only [counterCellSlope, counterCellIntercept, hm1.1, hm1.2.1, hm1.2.2, hk_div,
      ↓reduceIte]; rw [hk]; constructor <;> ring
private lemma propSdCounterInflow_tendsto_right (t : ℝ) :
    Tendsto propSdCounterInflow (𝓝[>] t) (𝓝 (propSdCounterInflow t)) := by
  have hm := mem_half_cell t; rw [propSdCounterInflow_cell_eq ⌊2 * t⌋ hm]
  exact ((((continuous_const.mul continuous_id).add
    continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT hm.2) fun s hs ↦
      (propSdCounterInflow_cell_eq ⌊2 * t⌋ ⟨hm.1.trans hs.1.le, hs.2⟩).symm)
private lemma propSdCounterInflow_tendsto_left_grid (m : ℤ) :
    Tendsto propSdCounterInflow (𝓝[<] ((m : ℝ) / 2))
      (𝓝 (if m % 2 = 0 then (45 / 4 : ℝ) else (3 / 2 : ℝ))) := by
  have hlt : (((m - 1 : ℤ) : ℝ) / 2) < (m : ℝ) / 2 := by push_cast; linarith
  rw [← (counterCell_grid_vals m).2]
  exact ((((continuous_const.mul continuous_id).add
    continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hlt) fun s hs ↦
      (propSdCounterInflow_cell_eq (m - 1)
        ⟨hs.1.le, by convert hs.2 using 1; push_cast; ring⟩).symm)
private lemma propSdCounterInflow_off_grid {t : ℝ}
    (ht : t ∉ Set.range (fun m : ℤ ↦ (m : ℝ) / 2)) :
    Tendsto propSdCounterInflow (𝓝[<] t) (𝓝 (propSdCounterInflow t)) ∧
      DifferentiableAt ℝ propSdCounterInflow t := by
  have hm := mem_half_cell t
  have hd : DifferentiableAt ℝ propSdCounterInflow t :=
    ((differentiableAt_id.const_mul (counterCellSlope ⌊2 * t⌋)).add
      (differentiableAt_const (counterCellIntercept ⌊2 * t⌋))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhds (lt_of_le_of_ne hm.1 (fun h ↦ ht ⟨⌊2 * t⌋, h⟩)) hm.2)
        fun s hs ↦ propSdCounterInflow_cell_eq ⌊2 * t⌋ ⟨hs.1.le, hs.2⟩)
  exact ⟨hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hd⟩
private lemma jumpDiscontinuitySet_propSdCounterInflow :
    jumpDiscontinuitySet propSdCounterInflow (fun _ ↦ 1) =
      Set.range (fun m : ℤ ↦ (m : ℝ) / 2) := by
  ext t; rw [mem_jumpDiscontinuitySet_iff,
    show costRatio propSdCounterInflow (fun _ ↦ 1) = propSdCounterInflow from
      funext fun x ↦ by rw [costRatio_def, div_one]]
  by_cases ht : t ∈ Set.range (fun m : ℤ ↦ (m : ℝ) / 2)
  · refine ⟨fun _ ↦ ht, fun _ ↦ ?_⟩; rcases ht with ⟨m, rfl⟩
    rw [rightLim_eq_of_tendsto (propSdCounterInflow_tendsto_right ((m : ℝ) / 2)),
      leftLim_eq_of_tendsto (propSdCounterInflow_tendsto_left_grid m),
      propSdCounterInflow_cell_eq m ⟨le_rfl, by linarith⟩, (counterCell_grid_vals m).1]
    split_ifs <;> norm_num
  · rw [rightLim_eq_of_tendsto (propSdCounterInflow_tendsto_right t),
      leftLim_eq_of_tendsto (propSdCounterInflow_off_grid ht).1]
    exact ⟨fun hne ↦ absurd rfl hne, fun hm ↦ absurd hm ht⟩

/-- `propSdCounterInflow` with unit weight satisfies `IsPiecewiseRegularData`. -/
theorem propSdCounterInflow_isPiecewiseRegularData :
    IsPiecewiseRegularData 1 propSdCounterInflow (fun _ ↦ 1) := by
  have hfl_meas : Measurable (fun t : ℝ ↦ ⌊2 * t⌋) :=
    Int.measurable_floor.comp (measurable_const.mul measurable_id)
  have hc_meas : Measurable propSdCounterInflow := by
    rw [show propSdCounterInflow = fun t ↦
        counterCellSlope ⌊2 * t⌋ * t + counterCellIntercept ⌊2 * t⌋ from
      funext fun t ↦ propSdCounterInflow_cell_eq ⌊2 * t⌋ (mem_half_cell t)]
    exact (((measurable_of_countable counterCellSlope).comp hfl_meas).mul measurable_id).add
      ((measurable_of_countable counterCellIntercept).comp hfl_meas)
  have hc_pos : ∀ t, 0 < propSdCounterInflow t :=
    fun t ↦ zero_lt_one.trans_le (propSdCounterInflow_bounds t).1
  have hc_int : IntervalIntegrable propSdCounterInflow volume 0 1 := by
    rw [intervalIntegrable_iff, IntegrableOn]
    simpa only [one_mul] using
      (intervalIntegrable_iff.mp (intervalIntegrable_const (c := (1 : ℝ)))).mul_bdd
        hc_meas.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hc_pos t).le]; exact (propSdCounterInflow_bounds t).2)
  have hex := (isExistenceData_iff 1 propSdCounterInflow (fun _ ↦ 1)).mpr
    ⟨zero_lt_one, propSdCounterInflow_periodic, fun _ ↦ rfl, hc_int, intervalIntegrable_const,
      Eventually.of_forall (fun t ↦ (hc_pos t).le), Eventually.of_forall (fun _ ↦ zero_le_one),
      fun hc0 ↦ let ⟨t, ht⟩ := hc0.exists; (hc_pos t).ne' ht,
      fun hw0 ↦ let ⟨_, ht⟩ := hw0.exists; one_ne_zero ht, Or.inl (Eventually.of_forall hc_pos)⟩
  have hfin : (jumpDiscontinuitySet propSdCounterInflow (fun _ ↦ 1) ∩ Ico 0 1).Finite := by
    rw [jumpDiscontinuitySet_propSdCounterInflow]
    refine ({0, (1 / 2 : ℝ)} : Set ℝ).toFinite.subset fun t ⟨⟨m, hm⟩, ht0, ht1⟩ ↦ ?_
    have hm0 : 0 ≤ m := by exact_mod_cast (by linarith [ht0, hm] : (0 : ℝ) ≤ m)
    have hm2 : m < 2 := by exact_mod_cast (by linarith [ht1, hm] : (m : ℝ) < 2)
    rw [← hm]; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp
  refine (isPiecewiseRegularData_iff 1 propSdCounterInflow (fun _ ↦ 1)).mpr
    ⟨hex, fun t ↦ ⟨⟨propSdCounterInflow t, hc_pos t, propSdCounterInflow_tendsto_right t⟩, ?_,
      ⟨1, zero_lt_one, tendsto_const_nhds⟩, ⟨1, zero_lt_one, tendsto_const_nhds⟩⟩,
      hfin, ⟨∅, countable_empty, fun a b hab hsub ↦ ?_⟩⟩
  · by_cases ht : t ∈ Set.range (fun m : ℤ ↦ (m : ℝ) / 2)
    · rcases ht with ⟨m, rfl⟩
      exact ⟨if m % 2 = 0 then (45 / 4 : ℝ) else (3 / 2 : ℝ), by split_ifs <;> norm_num,
        propSdCounterInflow_tendsto_left_grid m⟩
    · exact ⟨propSdCounterInflow t, hc_pos t, (propSdCounterInflow_off_grid ht).1⟩
  · rw [jumpDiscontinuitySet_propSdCounterInflow] at hsub; have hm := mem_half_cell a
    have hb_lt : b < ((⌊2 * a⌋ : ℝ) + 1) / 2 := by
      by_contra hge; push Not at hge; exact hsub ⟨hm.2.le, hge⟩ ⟨⌊2 * a⌋ + 1, by push_cast; ring⟩
    exact ⟨(((contDiff_const.mul contDiff_id).add
        contDiff_const).contDiffOn.absolutelyContinuousOnInterval).congr fun x hx ↦ by
          rw [uIcc_of_le hab] at hx
          exact (propSdCounterInflow_cell_eq ⌊2 * a⌋ ⟨hm.1.trans hx.1, hx.2.trans_lt hb_lt⟩).symm,
      contDiff_const.contDiffOn.absolutelyContinuousOnInterval,
      fun t ⟨ht_mem, _⟩ ↦ ⟨(propSdCounterInflow_off_grid (hsub ht_mem)).2,
        differentiableAt_const 1⟩⟩

theorem propSdCounterInflow_isExistenceData : IsExistenceData 1 propSdCounterInflow (fun _ ↦ 1) :=
  propSdCounterInflow_isPiecewiseRegularData.toIsExistenceData
lemma propSdCounterInflow_strictMonoOn_left :
    StrictMonoOn propSdCounterInflow (Ioo (0 : ℝ) (1 / 2)) := fun _ hx _ hy hxy ↦ by
  rw [propSdCounterInflow_of_mem_Ico_left ⟨hx.1.le, hx.2⟩,
    propSdCounterInflow_of_mem_Ico_left ⟨hy.1.le, hy.2⟩]; linarith
lemma propSdCounterInflow_strictMonoOn_right :
    StrictMonoOn propSdCounterInflow (Ioo (1 / 2 : ℝ) 1) := fun _ hx _ hy hxy ↦ by
  rw [propSdCounterInflow_of_mem_Ico_right ⟨hx.1.le, hx.2⟩,
    propSdCounterInflow_of_mem_Ico_right ⟨hy.1.le, hy.2⟩]; linarith
lemma propSdCounterInflow_rightLim_lt_leftLim_half :
    rightLim propSdCounterInflow (1 / 2) < leftLim propSdCounterInflow (1 / 2) := by
  have h1 : ((1 : ℤ) : ℝ) / 2 = (1 / 2 : ℝ) := by norm_num
  rw [rightLim_eq_of_tendsto (propSdCounterInflow_tendsto_right (1 / 2)),
    leftLim_eq_of_tendsto (h1 ▸ propSdCounterInflow_tendsto_left_grid 1),
    propSdCounterInflow_of_mem_Ico_right ⟨le_rfl, by norm_num⟩]; norm_num
lemma jumpDiscontinuitySet_propSdCounterInflow_inter_Ioo :
    jumpDiscontinuitySet propSdCounterInflow (fun _ ↦ 1) ∩ Ioo 0 1 = {1 / 2} := by
  rw [jumpDiscontinuitySet_propSdCounterInflow]; ext t
  simp only [mem_inter_iff, mem_range, mem_Ioo, mem_singleton_iff]
  refine ⟨fun ⟨⟨m, hm⟩, ht0, ht1⟩ ↦ ?_,
    fun ht ↦ ⟨⟨1, by rw [ht]; norm_num⟩, by rw [ht]; norm_num⟩⟩
  have hm0 : 0 < m := by exact_mod_cast (by linarith [ht0, hm] : (0 : ℝ) < m)
  have hm2 : m < 2 := by exact_mod_cast (by linarith [ht1, hm] : (m : ℝ) < 2)
  rw [← hm, (by omega : m = 1)]; norm_num
lemma propSdCounterInflow_boundary_jump :
    rightLim propSdCounterInflow 0 < leftLim propSdCounterInflow 1 := by
  have h2 : ((2 : ℤ) : ℝ) / 2 = (1 : ℝ) := by norm_num
  rw [rightLim_eq_of_tendsto (propSdCounterInflow_tendsto_right 0),
    leftLim_eq_of_tendsto (h2 ▸ propSdCounterInflow_tendsto_left_grid 2),
    propSdCounterInflow_of_mem_Ico_left ⟨le_rfl, by norm_num⟩]; norm_num
private lemma integral_affine_mul_exp (a b u v : ℝ) :
    ∫ r in u..v, (a + b * r) * Real.exp r =
      (a - b + b * v) * Real.exp v - (a - b + b * u) * Real.exp u := by
  have hd : ∀ r ∈ uIcc u v,
      HasDerivAt (fun x ↦ (a - b + b * x) * Real.exp x) ((a + b * r) * Real.exp r) r :=
    fun r _ ↦ ((((hasDerivAt_id r).const_mul b).const_add (a - b)).fun_mul
      (Real.hasDerivAt_exp r)).congr_deriv (by simp [mul_one]; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.add (continuous_const.mul continuous_id)).mul
      Real.continuous_exp).intervalIntegrable u v)

/-- Suboptimality of the pure periodic atom at $\tfrac{1}{2}$ for all $\bar\eta > 0$. -/
theorem counterexample_prop_sd_for_all_etaBar {ηBar : ℝ} (hη : 0 < ηBar) :
    optControl 1 1 ηBar propSdCounterInflow (fun _ ↦ 1)
        propSdCounterInflow_isPiecewiseRegularData.toIsExistenceData zero_lt_one hη ≠
      PeriodicStieltjes.atomAt zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
        (ηBar * 1) (mul_nonneg hη.le zero_le_one) ∧
    ∃ t ∈ Icc (0 : ℝ) 1,
      optControl 1 1 ηBar propSdCounterInflow (fun _ ↦ 1)
          propSdCounterInflow_isPiecewiseRegularData.toIsExistenceData zero_lt_one hη t ≠
        if t < (1 / 2 : ℝ) then 0 else ηBar * 1 := by
  let αHalf := PeriodicStieltjes.atomAt zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
    (1 * ηBar) (mul_pos zero_lt_one hη).le
  have hnot_opt : ¬ IsOptimal 1 1 ηBar propSdCounterInflow (fun _ ↦ 1) αHalf := fun hopt ↦ by
    let cShift : ℝ → ℝ := fun r ↦ propSdCounterInflow (r + 1 / 2)
    have hcShift_ex := isExistenceData_congr_ae_shift propSdCounterInflow_isExistenceData (1 / 2)
      (fun s ↦ by rw [show s + 1 + 1 / 2 = (s + 1 / 2) + 1 by ring, propSdCounterInflow_periodic])
      Filter.EventuallyEq.rfl
    let α₀ := PeriodicStieltjes.atomAt hcShift_ex.period_pos 1 ⟨hcShift_ex.period_pos, le_rfl⟩
      (1 * ηBar) (mul_nonneg hcShift_ex.period_pos.le hη.le)
    have hopt0 : IsOptimal 1 1 ηBar cShift (fun _ ↦ 1) α₀ := by
      have hsh := (isOptimal_shift_iff zero_lt_one propSdCounterInflow_periodic (fun _ ↦ rfl)
        propSdCounterInflow_isExistenceData.c_integrable αHalf (1 / 2)).mpr hopt
      rwa [PeriodicStieltjes.atomAt_shift_self zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
        (1 * ηBar) (mul_pos zero_lt_one hη).le] at hsh
    have h0_supp := (PeriodicStieltjes.mem_activeSupport_atomAt_iff hcShift_ex.period_pos 1
      ⟨hcShift_ex.period_pos, le_rfl⟩ (mul_nonneg hcShift_ex.period_pos.le hη.le)
      (mul_pos zero_lt_one hη) 0).mpr ⟨-1, by norm_num⟩
    have hm : firstOrderPsi 1 1 ηBar cShift (fun _ ↦ 1) α₀ (1 / 2) ≤
        firstOrderPsi 1 1 ηBar cShift (fun _ ↦ 1) α₀ 0 :=
      isMaxOn_univ_firstOrderPsi_of_isOptimal hcShift_ex zero_lt_one hη hopt0 h0_supp
        (mem_univ (1 / 2 : ℝ))
    rw [firstOrderPsi_zero] at hm
    have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
      rw [← Real.exp_add]; norm_num
    have hc1 : ∫ r in (0 : ℝ)..(1 / 2), cShift r * Real.exp (1 * r) =
        ∫ r in (0 : ℝ)..(1 / 2), ((5 / 4 : ℝ) + 20 * r) * Real.exp r :=
      intervalIntegral.integral_congr_ae ((ae_ne (1 / 2)).mono fun r hrne hr ↦ by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hr
        have hval := propSdCounterInflow_of_mem_Ico_right (t := r + 1 / 2)
          ⟨by linarith [hr.1], by linarith [lt_of_le_of_ne hr.2 hrne]⟩
        simp only [cShift, hval, one_mul]; ring)
    have hI₁ : ∫ r in (0 : ℝ)..(1 / 2), cShift r * Real.exp (1 * r) =
        (75 / 4 : ℝ) - (35 / 4 : ℝ) * Real.exp (1 / 2) := by
      rw [hc1, integral_affine_mul_exp (5 / 4) 20 0 (1 / 2), Real.exp_zero]; ring
    have hc2 : ∫ r in (1 / 2 : ℝ)..1, cShift r * Real.exp (1 * r) =
        ∫ r in (1 / 2 : ℝ)..1, ((1 / 2 : ℝ) + 1 * r) * Real.exp r :=
      intervalIntegral.integral_congr_ae ((ae_ne 1).mono fun r hrne hr ↦ by
        rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr
        have hper := propSdCounterInflow_periodic (r - 1 / 2)
        rw [show r - 1 / 2 + 1 = r + 1 / 2 by ring] at hper
        have hval := propSdCounterInflow_of_mem_Ico_left (t := r - 1 / 2)
          ⟨by linarith [hr.1], by linarith [lt_of_le_of_ne hr.2 hrne]⟩
        simp only [cShift, hper, hval, one_mul]; ring)
    have hI₂ : ∫ r in (1 / 2 : ℝ)..1, cShift r * Real.exp (1 * r) =
        (1 / 2 : ℝ) * (Real.exp (1 / 2) * Real.exp (1 / 2)) := by
      rw [hc2, integral_affine_mul_exp (1 / 2) 1 (1 / 2) 1, hexp1]; ring
    have hu_lt2 : Real.exp (1 / 2) < 2 := by
      have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
      have hcancel : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 * Real.exp (1 / 2))]
    have hpref_pos : 0 < (1 - Real.exp (-(ηBar + 1) * 1))⁻¹ * (1 : ℝ)⁻¹ *
        Real.exp (-(1 * (1 + (1 / 2 : ℝ)))) :=
      mul_pos (mul_pos (inv_pos.mpr (sub_pos.mpr
        (Real.exp_lt_one_iff.mpr (by linarith : -(ηBar + 1) * 1 < 0))))
        (inv_pos.mpr zero_lt_one)) (Real.exp_pos _)
    have hbr_pos : 0 < (Real.exp (1 * 1) - Real.exp (1 * (1 / 2))) *
          (∫ r in (0 : ℝ)..(1 / 2), cShift r * Real.exp (1 * r)) -
        Real.exp (-(ηBar * 1)) * (Real.exp (1 * (1 / 2)) - 1) *
          (∫ r in (1 / 2 : ℝ)..1, cShift r * Real.exp (1 * r)) := by
      rw [hI₁, hI₂, one_mul, one_mul, hexp1]; let u := Real.exp (1 / 2)
      have hu_pos : 0 < u := Real.exp_pos (1 / 2)
      have hu_gt1 : 1 < u := Real.one_lt_exp_iff.mpr (by norm_num)
      have heta_lt1 : Real.exp (-(ηBar * 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      change 0 < (u * u - u) * ((75 / 4 : ℝ) - (35 / 4 : ℝ) * u) -
        Real.exp (-(ηBar * 1)) * (u - 1) * ((1 / 2 : ℝ) * (u * u))
      rw [show (u * u - u) * ((75 / 4 : ℝ) - (35 / 4 : ℝ) * u) -
          Real.exp (-(ηBar * 1)) * (u - 1) * ((1 / 2 : ℝ) * (u * u)) =
          (u - 1) * (u / 4 * (75 - 37 * u) +
            (1 - Real.exp (-(ηBar * 1))) * ((1 / 2 : ℝ) * (u * u))) by ring]
      exact mul_pos (by linarith) (add_pos (mul_pos (by positivity) (by dsimp [u] at *; linarith))
        (mul_pos (by linarith) (by positivity)))
    have hpsi := firstOrderPsi_atomAt_period_eq_exp_factor hcShift_ex zero_lt_one hη.le
      (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    linarith [show 0 < firstOrderPsi 1 1 ηBar cShift (fun _ ↦ 1) α₀ (1 / 2) from
      hpsi.symm ▸ mul_pos hpref_pos hbr_pos]
  have heq_atoms : PeriodicStieltjes.atomAt zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
      (ηBar * 1) (mul_nonneg hη.le zero_le_one) = αHalf := by
    simp only [αHalf, mul_comm ηBar 1]
  have hne : optControl 1 1 ηBar propSdCounterInflow (fun _ ↦ 1)
      propSdCounterInflow_isPiecewiseRegularData.toIsExistenceData zero_lt_one hη ≠ αHalf :=
    fun heq ↦ hnot_opt (heq ▸ optControl_isOptimal
      propSdCounterInflow_isPiecewiseRegularData.toIsExistenceData zero_lt_one hη)
  refine ⟨fun heq ↦ hne (heq.trans heq_atoms), ?_⟩
  by_contra hforall; push Not at hforall
  refine hne (PeriodicStieltjes.eq_of_eqOn_Icc zero_lt_one
    ((optControl_apply_period propSdCounterInflow_isPiecewiseRegularData.toIsExistenceData
      zero_lt_one hη).trans (PeriodicStieltjes.atomAt_apply_period zero_lt_one (1 / 2)
      ⟨by norm_num, by norm_num⟩ (1 * ηBar) (mul_pos zero_lt_one hη).le).symm) fun t ht ↦ ?_)
  exact (hforall t ht).trans ((PeriodicStieltjes.atomAt_eq_ite_of_mem_Icc zero_lt_one (1 / 2)
    ⟨by norm_num, by norm_num⟩ (1 * ηBar) (mul_pos zero_lt_one hη).le ht).trans
    (by split_ifs <;> ring)).symm

/-- Counterexample showing $c(T^-) \le c(0^+)$ cannot be omitted when $t^* < T$. -/
theorem counterexample_prop_sd_missing_boundary_cond :
    IsPiecewiseRegularData 1 propSdCounterInflow (fun _ ↦ 1) ∧
    StrictMonoOn propSdCounterInflow (Ioo (0 : ℝ) (1 / 2)) ∧
    StrictMonoOn propSdCounterInflow (Ioo (1 / 2 : ℝ) 1) ∧
    rightLim propSdCounterInflow (1 / 2) < leftLim propSdCounterInflow (1 / 2) ∧
    jumpDiscontinuitySet propSdCounterInflow (fun _ ↦ 1) ∩ Ioo 0 1 = {1 / 2} ∧
    rightLim propSdCounterInflow 0 < leftLim propSdCounterInflow 1 ∧
    ∀ (ηBar : ℝ) (hη : 0 < ηBar),
      optControl 1 1 ηBar propSdCounterInflow (fun _ ↦ 1)
          propSdCounterInflow_isPiecewiseRegularData.toIsExistenceData zero_lt_one hη ≠
        PeriodicStieltjes.atomAt zero_lt_one (1 / 2) ⟨by norm_num, by norm_num⟩
          (ηBar * 1) (mul_nonneg hη.le zero_le_one) :=
  ⟨propSdCounterInflow_isPiecewiseRegularData, propSdCounterInflow_strictMonoOn_left,
    propSdCounterInflow_strictMonoOn_right, propSdCounterInflow_rightLim_lt_leftLim_half,
    jumpDiscontinuitySet_propSdCounterInflow_inter_Ioo, propSdCounterInflow_boundary_jump,
    fun _ hη ↦ (counterexample_prop_sd_for_all_etaBar hη).1⟩

end Papers.arxiv_2502_06267
