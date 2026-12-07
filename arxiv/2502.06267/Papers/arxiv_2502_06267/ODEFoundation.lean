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

public import Papers.arxiv_2502_06267.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# ODE Foundations, Shifts, Atoms, and Piecewise-Regular Data Helpers

This module develops the ODE theory and auxiliary `PeriodicStieltjes` and data-regularity lemmas
for the periodic optimal regulation problem of Gavish and Katriel under standard Lean axioms:

- Positivity, periodicity, continuity, and Green's kernel identities for `forwardStateInt`,
  `backwardAdjointInt`, and `stateOp`.
- Explicit integral solution, absolute continuity, a.e. ODE verification, periodic uniqueness,
  exponential stability, Cesaro convergence, and resource extraction identity.
- Uniqueness of `PeriodicStieltjes` modulo a.e. equality, translation invariance (`shift`),
  periodic Dirac atoms (`atomAt`), `IsPiecewiseRegularData` and `IsRegularData` topological and
  boundedness properties, countability of isolated points, and a.e. equality of derivatives.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function intervalIntegral
open scoped Topology ENNReal

namespace Papers.arxiv_2502_06267

/-! ### Forward state and backward adjoint integral helpers -/

private lemma add_zsmul_eq_exp_mul {T a : ℝ} {F : ℝ → ℝ}
    (hstep : ∀ t, F (t + T) = Real.exp a * F t) (t : ℝ) (k : ℤ) :
    F (t + k * T) = Real.exp (k * a) * F t := by
  have hsub : ∀ u : ℝ, F (u - T) = Real.exp (-a) * F u := fun u ↦ by
    have h := hstep (u - T); rw [sub_add_cancel] at h
    rw [h, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢; rw [show t + ((k : ℝ) + 1) * T = (t + (k : ℝ) * T) + T by ring,
      hstep, ih, show ((k : ℝ) + 1) * a = a + k * a by ring, Real.exp_add, mul_assoc]
  | pred k ih =>
    push_cast at ih ⊢; rw [show t + (-(k : ℝ) - 1) * T = (t + (-(k : ℝ)) * T) - T by ring,
      hsub, ih, show (-(k : ℝ) - 1) * a = -a + -(k : ℝ) * a by ring, Real.exp_add, mul_assoc]

lemma forwardStateInt_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w)
    (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    0 < forwardStateInt T δ ηBar c α t := by
  have hT := h.period_pos; let g : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  have hce : ∀ a b, IntervalIntegrable g volume a b := fun a b ↦
    intervalIntegrable_mul_exp_of_monotone δ (h.c_intervalIntegrable a b) α.mono
  have hpos_Icc : ∀ u ∈ Icc 0 T, 0 < forwardStateInt T δ ηBar c α u := fun u hu ↦ by
    have hc_le : ∫ r in (0 : ℝ)..T, c r ≤ ∫ r in (0 : ℝ)..T, g r := by
      refine intervalIntegral.integral_mono_ae_restrict hT.le (h.c_intervalIntegrable 0 T)
        (hce 0 T) ?_; rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h.c_ae_nonneg] with r hr hm
      have hx : 1 ≤ Real.exp (α r + δ * r) := Real.one_le_exp_iff.mpr
        (add_nonneg (α.nonneg_of_nonneg hm.1) (mul_nonneg hδ.le hm.1))
      simpa [g] using mul_le_mul_of_nonneg_left hx hr
    have h1_nn : 0 ≤ ∫ r in (0 : ℝ)..u, g r := intervalIntegral.integral_nonneg_of_ae hu.1
      (h.c_ae_nonneg.mono fun r hr ↦ mul_nonneg hr (Real.exp_pos _).le)
    have he_le : Real.exp (-(ηBar + δ) * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have htot := mul_pos (Real.exp_pos (-(ηBar + δ) * T)) (h.integral_c_pos.trans_le hc_le)
    rw [forwardStateInt_def]; refine htot.trans_le ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hce 0 u) (hce u T), mul_add]
    exact add_le_add (by simpa [one_mul] using mul_le_mul_of_nonneg_right he_le h1_nn) le_rfl
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  have hpk := hpos_Icc (t + k * T) ⟨by simpa using hk.1.1, by simpa using hk.1.2.le⟩
  rw [add_zsmul_eq_exp_mul (forwardStateInt_add_period h.c_periodic
    (fun u ↦ by rw [α.add_period, hα]) hce) t k] at hpk
  exact pos_of_mul_pos_right hpk (Real.exp_pos _).le

lemma backwardAdjointInt_add_period {T δ ηBar : ℝ} {w α : ℝ → ℝ}
    (hw_per : Periodic w T) (hα_per : ∀ t, α (t + T) = α t + T * ηBar)
    (hwe_int : ∀ a b, IntervalIntegrable (fun r ↦ w r * Real.exp (-(α r) - δ * r)) volume a b)
    (t : ℝ) :
    backwardAdjointInt T δ ηBar w α (t + T) =
      Real.exp (-(ηBar + δ) * T) * backwardAdjointInt T δ ηBar w α t := by
  let g : ℝ → ℝ := fun r ↦ w r * Real.exp (-(α r) - δ * r)
  have hg_shift : ∀ r, g (r + T) = Real.exp (-(ηBar + δ) * T) * g r := fun r ↦ by
    simp only [g, hw_per r, hα_per r]
    rw [show -(α r + T * ηBar) - δ * (r + T) = (-(α r) - δ * r) + -(ηBar + δ) * T by ring,
      Real.exp_add]; ring
  have hcomp : ∫ r in T..t + T, g r = Real.exp (-(ηBar + δ) * T) * ∫ r in (0 : ℝ)..t, g r := by
    have hc : ∫ r in (0 : ℝ)..t, g (r + T) = ∫ r in T..t + T, g r := by
      simp [zero_add, intervalIntegral.integral_comp_add_right]
    rw [← hc]; simp_rw [hg_shift, intervalIntegral.integral_const_mul]
  have h1 : ∫ r in (0 : ℝ)..t + T, g r =
      (∫ r in (0 : ℝ)..T, g r) + Real.exp (-(ηBar + δ) * T) * ∫ r in (0 : ℝ)..t, g r := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hwe_int 0 T) (hwe_int T (t + T)),
      hcomp]
  have h2 : ∫ r in t + T..T, g r = -Real.exp (-(ηBar + δ) * T) * ∫ r in (0 : ℝ)..t, g r := by
    rw [intervalIntegral.integral_symm T (t + T), hcomp]; ring
  have hsp := (intervalIntegral.integral_add_adjacent_intervals (hwe_int 0 t) (hwe_int t T)).symm
  rw [backwardAdjointInt_def, backwardAdjointInt_def]; dsimp only [g] at h1 h2 hsp
  rw [h1, h2, hsp]; ring

lemma backwardAdjointInt_continuous {T δ ηBar : ℝ} {w α : ℝ → ℝ}
    (hwe : ∀ a b, IntervalIntegrable (fun r ↦ w r * Real.exp (-(α r) - δ * r)) volume a b) :
    Continuous (backwardAdjointInt T δ ηBar w α) := by
  have h1 := intervalIntegral.continuous_primitive hwe 0
  have h2 : Continuous (fun t ↦ ∫ r in t..T, w r * Real.exp (-(α r) - δ * r)) :=
    (continuous_const.sub h1).congr fun t ↦
      intervalIntegral.integral_interval_sub_left (hwe 0 T) (hwe 0 t)
  rw [show backwardAdjointInt T δ ηBar w α = fun t ↦
      Real.exp (-(ηBar + δ) * T) * (∫ r in (0 : ℝ)..t, w r * Real.exp (-(α r) - δ * r)) +
        ∫ r in t..T, w r * Real.exp (-(α r) - δ * r) from
    funext fun t ↦ backwardAdjointInt_def T δ ηBar w α t]
  exact (continuous_const.mul h1).add h2

lemma backwardAdjointInt_pos {T δ ηBar : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    0 < backwardAdjointInt T δ ηBar w α t := by
  have hT := h.period_pos; let g : ℝ → ℝ := fun r ↦ w r * Real.exp (-(α r) - δ * r)
  have hwe : ∀ a b, IntervalIntegrable g volume a b := fun a b ↦
    intervalIntegrable_mul_exp_neg_of_monotone δ (h.w_intervalIntegrable a b) α.mono
  have hpos_Icc : ∀ u ∈ Icc 0 T, 0 < backwardAdjointInt T δ ηBar w α u := fun u hu ↦ by
    let m₀ := Real.exp (-T * ηBar - |δ| * T)
    have hw_le : m₀ * ∫ r in (0 : ℝ)..T, w r ≤ ∫ r in (0 : ℝ)..T, g r := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_ae_restrict hT.le
        ((h.w_intervalIntegrable 0 T).const_mul m₀) (hwe 0 T) ?_
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [h.w_ae_nonneg] with r hr hm
      have hα_le : α r ≤ T * ηBar := (α.apply_le_of_le_period hm.2).trans_eq hα
      have habs : δ * r ≤ |δ| * T := (le_abs_self (δ * r)).trans <| by
        rw [abs_mul, abs_of_nonneg hm.1]; exact mul_le_mul_of_nonneg_left hm.2 (abs_nonneg δ)
      simpa [g, mul_comm m₀] using
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hr
    have h1_nn : 0 ≤ ∫ r in (0 : ℝ)..u, g r := intervalIntegral.integral_nonneg_of_ae hu.1
      (h.w_ae_nonneg.mono fun r hr ↦ mul_nonneg hr (Real.exp_pos _).le)
    have h2_nn : 0 ≤ ∫ r in u..T, g r := intervalIntegral.integral_nonneg_of_ae hu.2
      (h.w_ae_nonneg.mono fun r hr ↦ mul_nonneg hr (Real.exp_pos _).le)
    have htot := mul_pos (lt_min (Real.exp_pos (-(ηBar + δ) * T)) one_pos)
      ((mul_pos (Real.exp_pos _) h.integral_w_pos).trans_le hw_le)
    rw [backwardAdjointInt_def]; refine htot.trans_le ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hwe 0 u) (hwe u T), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) h1_nn)
      (by simpa [one_mul] using
        mul_le_mul_of_nonneg_right (min_le_right (Real.exp (-(ηBar + δ) * T)) 1) h2_nn)
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  have hpk := hpos_Icc (t + k * T) ⟨by simpa using hk.1.1, by simpa using hk.1.2.le⟩
  rw [add_zsmul_eq_exp_mul (backwardAdjointInt_add_period h.w_periodic
    (fun u ↦ by rw [α.add_period, hα]) hwe) t k] at hpk
  exact pos_of_mul_pos_right hpk (Real.exp_pos _).le

lemma forwardStateInt_eq_kernel_integral {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hη : 0 < ηBar)
    {c α : ℝ → ℝ} (hce : IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    forwardStateInt T δ ηBar c α t =
      (1 - Real.exp (-(ηBar + δ) * T)) *
        ∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar t r * (c r * Real.exp (α r + δ * r)) := by
  have hden : 1 - Real.exp (-(ηBar + δ) * T) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  have hs := stateOp_eq_kernel_integral hT hδ hη hce ht
  rw [stateOp_eq_forwardStateInt, div_mul_eq_mul_div, div_eq_iff hden, mul_assoc] at hs
  exact (mul_left_cancel₀ (Real.exp_ne_zero _) hs).trans (mul_comm _ _)

lemma backwardAdjointInt_eq_kernel_integral {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hη : 0 < ηBar) {w α : ℝ → ℝ}
    (hwe : IntervalIntegrable (fun r ↦ w r * Real.exp (-(α r) - δ * r)) volume 0 T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    backwardAdjointInt T δ ηBar w α t =
      (1 - Real.exp (-(ηBar + δ) * T)) *
        ∫ r in (0 : ℝ)..T, periodicKernel T δ ηBar r t * (w r * Real.exp (-(α r) - δ * r)) := by
  let g : ℝ → ℝ := fun r ↦ w r * Real.exp (-(α r) - δ * r)
  have hden : 1 - Real.exp (-(ηBar + δ) * T) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  have hratio : (1 - Real.exp (-(ηBar + δ) * T)) * (Real.exp ((ηBar + δ) * T) - 1)⁻¹ =
      Real.exp (-(ηBar + δ) * T) := by
    rw [neg_mul, Real.exp_neg]; have hpos := Real.exp_ne_zero ((ηBar + δ) * T)
    have hne1 : Real.exp ((ηBar + δ) * T) - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by nlinarith)).ne'
    field_simp
  have hsub0 := hwe.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le]))
  have hsubT := hwe.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hT.le]) right_mem_uIcc)
  have hk0 : IntervalIntegrable (fun r ↦ periodicKernel T δ ηBar r t * g r) volume 0 t :=
    (hsub0.const_mul (Real.exp ((ηBar + δ) * T) - 1)⁻¹).congr_ae <| by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact ae_of_all _ fun r hr ↦ by rw [uIoc_of_le ht.1] at hr; rw [periodicKernel_of_le hr.2]
  have hkT : IntervalIntegrable (fun r ↦ periodicKernel T δ ηBar r t * g r) volume t T :=
    (hsubT.const_mul (1 - Real.exp (-(ηBar + δ) * T))⁻¹).congr_ae <| by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact ae_of_all _ fun r hr ↦ by rw [uIoc_of_le ht.2] at hr; rw [periodicKernel_of_lt hr.1]
  have hk0_eq : ∫ r in (0 : ℝ)..t, periodicKernel T δ ηBar r t * g r =
      (Real.exp ((ηBar + δ) * T) - 1)⁻¹ * ∫ r in (0 : ℝ)..t, g r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le ht.1] at hr; rw [periodicKernel_of_le hr.2]
  have hkT_eq : ∫ r in t..T, periodicKernel T δ ηBar r t * g r =
      (1 - Real.exp (-(ηBar + δ) * T))⁻¹ * ∫ r in t..T, g r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [uIoc_of_le ht.2] at hr; rw [periodicKernel_of_lt hr.1]
  rw [backwardAdjointInt_def, ← intervalIntegral.integral_add_adjacent_intervals hk0 hkT,
    hk0_eq, hkT_eq, mul_add, ← mul_assoc, ← mul_assoc, hratio, mul_inv_cancel₀ hden, one_mul]

lemma stateOp_pos_all {T δ ηBar : ℝ} {c w : ℝ → ℝ} (h : IsExistenceData T c w)
    (hδ : 0 < δ) (hη : 0 < ηBar) (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t : ℝ) :
    0 < stateOp T δ ηBar c α t := by
  have hT := h.period_pos
  have hden : 0 < 1 - Real.exp (-(ηBar + δ) * T) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  rw [stateOp_eq_forwardStateInt]
  exact mul_pos (div_pos (Real.exp_pos _) hden) (forwardStateInt_pos h hδ hη α hα t)

/-! ### ODE theory for effort densities and periodic/asymptotic solutions -/

private lemma locallyIntegrable_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : ∀ a b, IntervalIntegrable f volume a b) : LocallyIntegrable f volume := fun x ↦
  ⟨Ioc (x - 1) (x + 1), mem_nhds_iff.mpr ⟨Ioo (x - 1) (x + 1), Ioo_subset_Ioc_self,
    isOpen_Ioo, ⟨by linarith, by linarith⟩⟩, (hf (x - 1) (x + 1)).1⟩

private lemma intervalIntegral_ac_sub {f : ℝ → ℝ}
    (hf : ∀ u v, IntervalIntegrable f volume u v) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, f s) a b := by
  let m := min 0 (min a b); let M := max 0 (max a b)
  have hsub : uIcc a b ⊆ uIcc m M := uIcc_subset_uIcc_iff_le.mpr
    ⟨le_trans (min_le_left _ _) (min_le_right _ _),
     le_trans (le_max_right _ _) (le_max_right _ _)⟩
  have h0 : (0 : ℝ) ∈ uIcc m M := by
    rw [uIcc_of_le (le_trans (min_le_left _ _) (le_max_left _ _))]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  exact ((hf m M).absolutelyContinuousOnInterval_intervalIntegral' h0).mono hsub

private lemma forwardStateInt_eq_primitive {T δ ηBar : ℝ} {c α : ℝ → ℝ}
    (hce : ∀ a b, IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume a b)
    (t : ℝ) :
    forwardStateInt T δ ηBar c α t = (1 - Real.exp (-(ηBar + δ) * T)) *
      (∫ r in (0 : ℝ)..t, c r * Real.exp (α r + δ * r)) +
      Real.exp (-(ηBar + δ) * T) * ∫ r in (0 : ℝ)..T, c r * Real.exp (α r + δ * r) := by
  rw [forwardStateInt_def]
  have hs := (intervalIntegral.integral_interval_sub_left (hce 0 T) (hce 0 t)).symm
  change (∫ r in (0 : ℝ)..t, _) + Real.exp (-(ηBar + δ) * T) * ∫ r in t..T, _ = _
  rw [hs]; ring

lemma stateOp_effortFromDensity_eq {T δ ηBar : ℝ} (hT : 0 < T)
    {c η : ℝ → ℝ} (hper : Periodic η T) (hnn : ∀ᵐ t, 0 ≤ η t)
    (hint : IntervalIntegrable η volume 0 T)
    (hηBar : ηBar = (∫ s in (0 : ℝ)..T, η s) / T) (t : ℝ) :
    stateOp T δ ηBar c (PeriodicStieltjes.effortFromDensity hT η hper hnn hint) t =
      (1 - Real.exp (-∫ s in (0 : ℝ)..T, (η s + δ)))⁻¹ *
        ((∫ r in (0 : ℝ)..t, c r * Real.exp (-∫ s in r..t, (η s + δ))) +
          Real.exp (-∫ s in (0 : ℝ)..T, (η s + δ)) *
            ∫ r in t..T, c r * Real.exp (-∫ s in r..t, (η s + δ))) := by
  let α := PeriodicStieltjes.effortFromDensity hT η hper hnn hint
  have hη_all := hper.intervalIntegrable₀ hT.ne' hint
  have hT_eq : (ηBar + δ) * T = ∫ s in (0 : ℝ)..T, (η s + δ) := by
    rw [intervalIntegral.integral_add hint intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, hηBar, add_mul,
      div_mul_cancel₀ _ hT.ne']; ring
  have hrt_eq : ∀ r : ℝ, -(α t) - δ * t + (α r + δ * r) = -∫ s in r..t, (η s + δ) := fun r ↦ by
    have hsub := intervalIntegral.integral_interval_sub_left (hη_all 0 t) (hη_all 0 r)
    rw [intervalIntegral.integral_add (hη_all r t) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [α, PeriodicStieltjes.effortFromDensity_apply]; linarith
  have hmul : ∀ u v : ℝ, Real.exp (-(α t) - δ * t) * ∫ r in u..v, c r * Real.exp (α r + δ * r) =
      ∫ r in u..v, c r * Real.exp (-∫ s in r..t, (η s + δ)) := fun u v ↦ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by
      rw [mul_left_comm, ← Real.exp_add, hrt_eq r]
  rw [stateOp_def, show -(ηBar + δ) * T = -((ηBar + δ) * T) by ring, hT_eq, div_eq_inv_mul,
    mul_assoc (1 - Real.exp (-∫ s in (0 : ℝ)..T, (η s + δ)))⁻¹, mul_add,
    mul_left_comm (Real.exp (-(α t) - δ * t)), hmul 0 t, hmul t T]

lemma stateOp_effortFromDensity_ac {T δ ηBar : ℝ} (hT : 0 < T)
    {c η : ℝ → ℝ} (hc_per : Periodic c T) (hc_int : IntervalIntegrable c volume 0 T)
    (hη_per : Periodic η T) (hη_nn : ∀ᵐ t, 0 ≤ η t)
    (hη_int : IntervalIntegrable η volume 0 T) (a b : ℝ) :
    AbsolutelyContinuousOnInterval
      (stateOp T δ ηBar c
        (PeriodicStieltjes.effortFromDensity hT η hη_per hη_nn hη_int)) a b := by
  let α := PeriodicStieltjes.effortFromDensity hT η hη_per hη_nn hη_int
  have hα_ac : AbsolutelyContinuousOnInterval α a b :=
    (intervalIntegral_ac_sub (hη_per.intervalIntegrable₀ hT.ne' hη_int) a b).congr
      fun t _ ↦ by simp [α]
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (-(α t) - δ * t)) a b :=
    (hα_ac.neg.sub ((contDiff_const.mul
      contDiff_id).contDiffOn).absolutelyContinuousOnInterval).comp_of_contDiffAt
      (fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hce : ∀ u v, IntervalIntegrable (fun r ↦ c r * Real.exp (α r + δ * r)) volume u v :=
    fun u v ↦ intervalIntegrable_mul_exp_of_monotone δ
      (hc_per.intervalIntegrable₀ hT.ne' hc_int u v) α.mono
  have hfwd_ac : AbsolutelyContinuousOnInterval (forwardStateInt T δ ηBar c α) a b :=
    (((intervalIntegral_ac_sub hce a b).const_smul (1 - Real.exp (-(ηBar + δ) * T))).add
      (contDiff_const.contDiffOn.absolutelyContinuousOnInterval)).congr fun t _ ↦
        (forwardStateInt_eq_primitive hce t).symm
  refine ((hexp_ac.const_smul (1 - Real.exp (-(ηBar + δ) * T))⁻¹).fun_mul hfwd_ac).congr
    fun t _ ↦ ?_
  rw [stateOp_eq_forwardStateInt]; dsimp; ring

lemma stateOp_effortFromDensity_hasDerivAt_ae {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hη : 0 ≤ ηBar) {c η : ℝ → ℝ} (hc_per : Periodic c T)
    (hc_int : IntervalIntegrable c volume 0 T) (hη_per : Periodic η T)
    (hη_nn : ∀ᵐ t, 0 ≤ η t) (hη_int : IntervalIntegrable η volume 0 T) :
    ∀ᵐ t, HasDerivAt
      (stateOp T δ ηBar c (PeriodicStieltjes.effortFromDensity hT η hη_per hη_nn hη_int))
      (c t - (η t + δ) * stateOp T δ ηBar c
        (PeriodicStieltjes.effortFromDensity hT η hη_per hη_nn hη_int) t) t := by
  let α := PeriodicStieltjes.effortFromDensity hT η hη_per hη_nn hη_int
  let g : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  have hce : ∀ u v, IntervalIntegrable g volume u v := fun u v ↦
    intervalIntegrable_mul_exp_of_monotone δ (hc_per.intervalIntegrable₀ hT.ne' hc_int u v) α.mono
  have hden_ne : 1 - Real.exp (-(ηBar + δ) * T) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by nlinarith)).ne'
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (locallyIntegrable_of_intervalIntegrable (hη_per.intervalIntegrable₀ hT.ne' hη_int)),
    LocallyIntegrable.ae_hasDerivAt_integral (locallyIntegrable_of_intervalIntegrable hce)]
    with t hηt hgt
  have hα_d : HasDerivAt α (η t) t :=
    (hηt 0).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [α])
  have hfwd_d : HasDerivAt (forwardStateInt T δ ηBar c α)
      ((1 - Real.exp (-(ηBar + δ) * T)) * g t) t := by
    rw [show forwardStateInt T δ ηBar c α = _ from funext (forwardStateInt_eq_primitive hce)]
    simpa using ((hgt 0).const_mul (1 - Real.exp (-(ηBar + δ) * T))).add_const
      (Real.exp (-(ηBar + δ) * T) * ∫ r in (0 : ℝ)..T, g r)
  have hlin : HasDerivAt (fun x ↦ -(α x) - δ * x) (-(η t + δ)) t :=
    (hα_d.fun_neg.fun_sub ((hasDerivAt_id t).const_mul δ)).congr_deriv (by ring)
  have hexp_d : HasDerivAt (fun x ↦ Real.exp (-(α x) - δ * x) /
      (1 - Real.exp (-(ηBar + δ) * T)))
      ((-(η t + δ) * Real.exp (-(α t) - δ * t)) / (1 - Real.exp (-(ηBar + δ) * T))) t :=
    (hlin.exp.div_const _).congr_deriv (by ring)
  have hprod := hexp_d.fun_mul hfwd_d
  rw [← funext fun x ↦ stateOp_eq_forwardStateInt T δ ηBar c α x] at hprod
  convert hprod using 1
  have hexp_cancel : Real.exp (-(α t) - δ * t) * Real.exp (α t + δ * t) = 1 := by
    rw [← Real.exp_add, show -(α t) - δ * t + (α t + δ * t) = 0 by ring, Real.exp_zero]
  rw [stateOp_eq_forwardStateInt]; dsimp only [g]
  calc c t - (η t + δ) * (Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          forwardStateInt T δ ηBar c α t)
      = -(η t + δ) * Real.exp (-(α t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
          forwardStateInt T δ ηBar c α t +
          ((1 - Real.exp (-(ηBar + δ) * T)) / (1 - Real.exp (-(ηBar + δ) * T))) *
            (Real.exp (-(α t) - δ * t) * Real.exp (α t + δ * t)) * c t := by
        rw [div_self hden_ne, hexp_cancel]; ring
    _ = _ := by ring

/-- Uniqueness of $T$-periodic absolutely continuous solutions to the linear state ODE. -/
theorem ode_periodic_unique {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) {c η S₁ S₂ : ℝ → ℝ}
    (hη_nn : ∀ᵐ t, 0 ≤ η t) (hS₁_per : Periodic S₁ T) (hS₂_per : Periodic S₂ T)
    (hS₁_ac : AbsolutelyContinuousOnInterval S₁ 0 T)
    (hS₂_ac : AbsolutelyContinuousOnInterval S₂ 0 T)
    (hS₁_ode : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt S₁ (c t - (η t + δ) * S₁ t) t)
    (hS₂_ode : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt S₂ (c t - (η t + δ) * S₂ t) t) :
    ∀ t : ℝ, S₁ t = S₂ t := by
  let D : ℝ → ℝ := fun t ↦ S₁ t - S₂ t
  have hD_per : Periodic D T := hS₁_per.sub hS₂_per
  have hD2_ac : AbsolutelyContinuousOnInterval (fun t ↦ (D t) ^ 2) 0 T :=
    (hS₁_ac.sub hS₂_ac).comp_of_contDiffAt (fun _ _ ↦ (contDiff_id.pow 2).contDiffAt)
  have hD2_deriv : ∀ᵐ t, t ∈ uIoc 0 T →
      HasDerivAt (fun t ↦ (D t) ^ 2) (-2 * (η t + δ) * (D t) ^ 2) t := by
    filter_upwards [hS₁_ode, hS₂_ode] with t ht1 ht2 hm
    have hD_t : HasDerivAt D (-(η t + δ) * D t) t :=
      ((ht1 hm).fun_sub (ht2 hm)).congr_deriv (by simp only [D]; ring)
    exact (hD_t.fun_pow 2).congr_deriv (by ring)
  have hint_deriv : IntervalIntegrable (fun t ↦ 2 * (η t + δ) * (D t) ^ 2) volume 0 T :=
    (hD2_ac.intervalIntegrable_of_ae_hasDerivAt hD2_deriv).neg.congr_ae
      (ae_of_all _ fun t ↦ by change -(-2 * (η t + δ) * (D t) ^ 2) = _; ring)
  have hFTC := hD2_ac.integral_eq_sub_of_ae_hasDerivAt hD2_deriv
  rw [show D T = D 0 by simpa using hD_per 0, sub_self] at hFTC
  have hneg_zero : ∫ t in (0 : ℝ)..T, (2 * (η t + δ) * (D t) ^ 2) = 0 := by
    rw [show (fun t ↦ 2 * (η t + δ) * (D t) ^ 2) = fun t ↦ -(-2 * (η t + δ) * (D t) ^ 2) from
      funext fun _ ↦ by ring, intervalIntegral.integral_neg, hFTC, neg_zero]
  have hD2_cont : ContinuousOn (fun t ↦ (D t) ^ 2) (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using hD2_ac.continuousOn
  have hD2_int : IntervalIntegrable (fun t ↦ (D t) ^ 2) volume 0 T := by
    rw [← uIcc_of_le hT.le] at hD2_cont; exact hD2_cont.intervalIntegrable
  have hlow : 2 * δ * ∫ t in (0 : ℝ)..T, (D t) ^ 2 ≤ 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.integral_mono_ae_restrict hT.le (hD2_int.const_mul (2 * δ))
      hint_deriv ?_).trans_eq hneg_zero
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hη_nn] with t ht _; have := sq_nonneg (D t); nlinarith
  have hD2_nn : 0 ≤ ∫ t in (0 : ℝ)..T, (D t) ^ 2 :=
    intervalIntegral.integral_nonneg (μ := volume) hT.le fun t _ ↦ sq_nonneg _
  have hae_zero : (fun r ↦ (D r) ^ 2) =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (ae_of_all _ fun _ ↦ sq_nonneg _) hD2_int).mp (by nlinarith)
  have hD_zero_Icc : ∀ t ∈ Icc 0 T, D t = 0 := fun t ht ↦ by
    by_contra hne
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
      (hD2_cont.continuousWithinAt ht).eventually (Ioi_mem_nhds (sq_pos_iff.mpr hne))
    let I := Ioo (max 0 (t - ε)) (min T (t + ε))
    have hlt : max 0 (t - ε) < min T (t + ε) :=
      max_lt (lt_min hT (by linarith [ht.1, hε])) (lt_min (by linarith [ht.2, hε]) (by linarith))
    have hI_sub : I ⊆ Ioc 0 T := fun s hs ↦
      ⟨lt_of_le_of_lt (le_max_left _ _) hs.1, hs.2.le.trans (min_le_left _ _)⟩
    have hI_null : (volume.restrict (Ioc 0 T)) I = 0 :=
      measure_mono_null (fun s hs ↦ (hball (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (t - ε), hs.1],
          by linarith [min_le_right T (t + ε), hs.2]⟩) (Ioc_subset_Icc_self (hI_sub hs))).ne')
        (ae_iff.mp hae_zero)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hI_sub, Real.volume_Ioo,
      ENNReal.ofReal_eq_zero] at hI_null
    linarith
  intro t; obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  have h0 := hD_zero_Icc (t + k * T) ⟨by simpa using hk.1.1, by simpa using hk.1.2.le⟩
  have hDk : D (t + k * T) = D t := by simpa [zsmul_eq_mul] using hD_per.zsmul k t
  exact sub_eq_zero.mp (hDk.symm.trans h0)

lemma periodic_ac_on_all {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hper : Periodic f T)
    (hac : AbsolutelyContinuousOnInterval f 0 T) (a b : ℝ) :
    AbsolutelyContinuousOnInterval f a b := by
  let g : ℝ → ℝ := deriv f
  have hg_int := hper.deriv.intervalIntegrable₀ hT.ne' hac.intervalIntegrable_deriv
  let F : ℝ → ℝ := fun t ↦ f 0 + ∫ s in (0 : ℝ)..t, g s
  have hFT : ∫ s in (0 : ℝ)..T, g s = 0 := by
    have hsub := hac.integral_deriv_eq_sub
    rwa [show f T = f 0 by simpa using hper 0, sub_self] at hsub
  have hF_per : Periodic F T := fun t ↦ by
    simp only [F]
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 t) (hg_int t (t + T))
    rw [hper.deriv.intervalIntegral_add_eq t 0, zero_add, hFT, add_zero] at hsp; rw [hsp]
  have hF_eq : ∀ t, F t = f t := fun t ↦ by
    obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
    have hFk : F (t + k * T) = F t := by simpa [zsmul_eq_mul] using hF_per.zsmul k t
    have hfk : f (t + k * T) = f t := by simpa [zsmul_eq_mul] using hper.zsmul k t
    rw [← hFk, ← hfk]
    have hsub : uIcc 0 (t + k * T) ⊆ uIcc 0 T := by
      rw [uIcc_of_le (by simpa using hk.1.1), uIcc_of_le hT.le]
      exact Icc_subset_Icc_right (by simpa using hk.1.2.le)
    have hft := (hac.mono hsub).integral_deriv_eq_sub
    simp only [F]; change f 0 + ∫ s in (0 : ℝ)..t + k * T, deriv f s = f (t + k * T); linarith
  exact ((contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
    (intervalIntegral_ac_sub hg_int a b)).congr fun t _ ↦ hF_eq t

lemma continuous_of_periodic_ac {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hper : Periodic f T)
    (hac : AbsolutelyContinuousOnInterval f 0 T) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t ↦ by
    have hcon : ContinuousOn f (Icc (t - 1) (t + 1)) := by
      simpa [uIcc_of_le (by linarith : t - 1 ≤ t + 1)] using
        (periodic_ac_on_all hT hper hac (t - 1) (t + 1)).continuousOn
    exact hcon.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

lemma periodic_hasDerivAt_ae_of_uIoc {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf_per : Periodic f T) (hg_per : Periodic g T)
    (h : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt f (g t) t) :
    ∀ᵐ t, HasDerivAt f (g t) t := by
  let E : Set ℝ := {t : ℝ | ¬ (t ∈ Ioc 0 T → HasDerivAt f (g t) t)}
  have hE : volume E = 0 := by
    rw [← ae_iff]; filter_upwards [h] with t ht hm; exact ht (by rwa [uIoc_of_le hT.le])
  have hUnion : ∀ᵐ t, t ∉ ⋃ k : ℤ, (fun t ↦ t + k * T) ⁻¹' E := by
    rw [ae_iff, show {t : ℝ | ¬ t ∉ ⋃ k : ℤ, (fun t ↦ t + k * T) ⁻¹' E} =
      ⋃ k : ℤ, (fun t ↦ t + k * T) ⁻¹' E from by ext; simp]
    exact measure_iUnion_null fun k : ℤ ↦ by rw [measure_preimage_add_right, hE]
  filter_upwards [hUnion] with t ht; obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ioc hT t 0
  have hd := not_not.mp (fun he ↦ ht (mem_iUnion.mpr ⟨k, he⟩)) (by simpa using hk.1)
  have hcomp : HasDerivAt (fun s ↦ f (s + k * T)) (g (t + k * T)) t := by
    simpa [Function.comp_def] using hd.comp t ((hasDerivAt_id t).add_const (k * T))
  rwa [show (fun s ↦ f (s + k * T)) = f from funext fun s ↦ by
      simpa [zsmul_eq_mul] using hf_per.zsmul k s,
    show g (t + k * T) = g t by simpa [zsmul_eq_mul] using hg_per.zsmul k t] at hcomp

/-- Exponential asymptotic stability of any solution on $[0, \infty)$ toward a solution `S`. -/
theorem ode_asymptotic_stability {δ : ℝ} (hδ : 0 < δ) {c η S S_tilde : ℝ → ℝ}
    (hη_nn : ∀ᵐ t, 0 ≤ η t)
    (hS_ac : ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval S 0 b)
    (hS_ode : ∀ᵐ t, 0 ≤ t → HasDerivAt S (c t - (η t + δ) * S t) t)
    (hStilde_ac : ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval S_tilde 0 b)
    (hStilde_ode : ∀ᵐ t, 0 ≤ t → HasDerivAt S_tilde (c t - (η t + δ) * S_tilde t) t) :
    Tendsto (fun t ↦ S_tilde t - S t) atTop (𝓝 0) := by
  let D : ℝ → ℝ := fun t ↦ S_tilde t - S t
  have hbound : ∀ t : ℝ, 0 ≤ t → |D t| ≤ |D 0| * Real.exp (-δ * t) := fun t ht ↦ by
    let g : ℝ → ℝ := fun u ↦ Real.exp (2 * δ * u) * (D u) ^ 2
    have hD2_ac : AbsolutelyContinuousOnInterval (fun u ↦ (D u) ^ 2) 0 t :=
      ((hStilde_ac t ht).sub (hS_ac t ht)).comp_of_contDiffAt
        (fun _ _ ↦ (contDiff_id.pow 2).contDiffAt)
    have hexp_ac : AbsolutelyContinuousOnInterval (fun u ↦ Real.exp (2 * δ * u)) 0 t :=
      (((contDiff_const.mul contDiff_id).exp).contDiffOn).absolutelyContinuousOnInterval
    have hg_deriv : ∀ᵐ u, u ∈ uIoc 0 t →
        HasDerivAt g (-2 * η u * Real.exp (2 * δ * u) * (D u) ^ 2) u := by
      filter_upwards [hS_ode, hStilde_ode] with u huS huT hm
      rw [uIoc_of_le ht] at hm
      have hDu : HasDerivAt D (-(η u + δ) * D u) u :=
        ((huT hm.1.le).fun_sub (huS hm.1.le)).congr_deriv (by simp only [D]; ring)
      have hlin : HasDerivAt (fun x ↦ 2 * δ * x) (2 * δ) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * δ)
      have hexpu : HasDerivAt (fun x ↦ Real.exp (2 * δ * x)) (2 * δ * Real.exp (2 * δ * u)) u :=
        hlin.exp.congr_deriv (by ring)
      exact (hexpu.fun_mul (by simpa using hDu.fun_pow 2)).congr_deriv (by ring)
    have hFTC := (hexp_ac.fun_mul hD2_ac).integral_eq_sub_of_ae_hasDerivAt hg_deriv
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, (2 * η u * Real.exp (2 * δ * u) * (D u) ^ 2) :=
      intervalIntegral.integral_nonneg_of_ae ht (hη_nn.mono fun u hu ↦ by positivity)
    have hneg : ∫ u in (0 : ℝ)..t, (2 * η u * Real.exp (2 * δ * u) * (D u) ^ 2) =
        -∫ u in (0 : ℝ)..t, (-2 * η u * Real.exp (2 * δ * u) * (D u) ^ 2) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext; ring
    have hgt_le : Real.exp (2 * δ * t) * (D t) ^ 2 ≤ (D 0) ^ 2 := by
      have hg0 : g 0 = (D 0) ^ 2 := by simp [g]
      have hgt : g t = Real.exp (2 * δ * t) * (D t) ^ 2 := rfl; linarith
    have hsq_le : (D t) ^ 2 ≤ (|D 0| * Real.exp (-δ * t)) ^ 2 := by
      calc (D t) ^ 2 = (Real.exp (2 * δ * t))⁻¹ * (Real.exp (2 * δ * t) * (D t) ^ 2) := by
            rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
        _ ≤ Real.exp (-2 * δ * t) * (D 0) ^ 2 := by
            rw [show (Real.exp (2 * δ * t))⁻¹ = Real.exp (-2 * δ * t) by
              rw [← Real.exp_neg]; ring_nf]
            exact mul_le_mul_of_nonneg_left hgt_le (Real.exp_pos _).le
        _ = (|D 0| * Real.exp (-δ * t)) ^ 2 := by
            rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; ring_nf
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
      using Real.sqrt_le_sqrt hsq_le
  have hlim : Tendsto (fun t ↦ |D 0| * Real.exp (-δ * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -δ * t) atTop atBot :=
      (tendsto_id.atTop_mul_const_of_neg (by linarith : -δ < 0)).congr fun t ↦ mul_comm t (-δ)
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hneg)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs, D] using hbound t ht

private lemma tendsto_cesaro_periodic {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_per : Periodic f T) (hf_int : IntervalIntegrable f volume 0 T) :
    Tendsto (fun t ↦ (∫ τ in (0 : ℝ)..t, f τ) / t) atTop
      (𝓝 ((∫ τ in (0 : ℝ)..T, f τ) / T)) := by
  have hf_all := hf_per.intervalIntegrable₀ hT.ne' hf_int
  let I := ∫ τ in (0 : ℝ)..T, f τ; let C := ∫ τ in (0 : ℝ)..T, |f τ|
  have hper_abs : Periodic (fun τ ↦ |f τ|) T := fun τ ↦ by dsimp only; rw [hf_per τ]
  have hbound : ∀ t : ℝ, 0 < t → |(∫ τ in (0 : ℝ)..t, f τ) / t - I / T| ≤ (|I| + C) / t := by
    intro t ht; let n : ℕ := ⌊t / T⌋₊
    have hn_le : (n : ℝ) * T ≤ t := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht.le hT.le))
    have ht_lt : t < ((n : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
    have hnat : ∫ τ in (0 : ℝ)..((n : ℝ) * T), f τ = (n : ℝ) * I := by
      simpa [zero_add, zsmul_eq_mul, nsmul_eq_mul, I] using
        hf_per.intervalIntegral_add_zsmul_eq (n : ℤ) 0 hf_all
    have hsplit : ∫ τ in (0 : ℝ)..t, f τ = (n : ℝ) * I + ∫ τ in ((n : ℝ) * T)..t, f τ := by
      rw [← hnat]; exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_all 0 ((n : ℝ) * T)) (hf_all ((n : ℝ) * T) t)).symm
    have hrem : |∫ τ in ((n : ℝ) * T)..t, f τ| ≤ C := by
      have h1 : |∫ τ in ((n : ℝ) * T)..t, f τ| ≤ ∫ τ in ((n : ℝ) * T)..t, |f τ| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := f) hn_le
      have h2 : ∫ τ in ((n : ℝ) * T)..t, |f τ| ≤
          ∫ τ in ((n : ℝ) * T)..((n : ℝ) * T + T), |f τ| :=
        intervalIntegral.integral_mono_interval le_rfl hn_le (by linarith)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hper_abs.intervalIntegrable₀ hT.ne' hf_int.abs _ _)
      have h3 : ∫ τ in ((n : ℝ) * T)..((n : ℝ) * T + T), |f τ| = C := by
        simpa [zero_add] using hper_abs.intervalIntegral_add_eq ((n : ℝ) * T) 0
      exact h1.trans (h2.trans_eq h3)
    have hdiff_eq : (∫ τ in (0 : ℝ)..t, f τ) / t - I / T =
        ((n : ℝ) * T - t) / (t * T) * I + (∫ τ in ((n : ℝ) * T)..t, f τ) / t := by
      rw [hsplit]; field_simp [ht.ne', hT.ne']; ring
    have h1_bd : |((n : ℝ) * T - t) / (t * T) * I| ≤ |I| / t := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos ht hT)]
      have hnt : |(n : ℝ) * T - t| ≤ T := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(n : ℝ) * T - t| / (t * T) * |I|
          ≤ T / (t * T) * |I| := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hnt (mul_pos ht hT).le) (abs_nonneg I)
        _ = |I| / t := by field_simp [ht.ne', hT.ne']
    rw [hdiff_eq]
    calc _ ≤ |((n : ℝ) * T - t) / (t * T) * I| + |(∫ τ in ((n : ℝ) * T)..t, f τ) / t| :=
          abs_add_le _ _
      _ ≤ |I| / t + C / t := by
          gcongr; rw [abs_div, abs_of_pos ht]; exact div_le_div_of_nonneg_right hrem ht.le
      _ = (|I| + C) / t := (add_div _ _ _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  change Tendsto (fun t ↦ ‖(∫ τ in (0 : ℝ)..t, f τ) / t - I / T‖) atTop (𝓝 0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := |I| + C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs, id_eq] using hbound t ht

/-- Cesaro average convergence of the weighted cost along any forward solution to the ODE. -/
theorem ode_cesaro_average {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) {c η w S S_tilde : ℝ → ℝ}
    (hc_per : Periodic c T) (hη_per : Periodic η T) (hw_per : Periodic w T)
    (hw_int : IntervalIntegrable w volume 0 T) (hη_nn : ∀ᵐ t, 0 ≤ η t)
    (hS_per : Periodic S T) (hS_ac : AbsolutelyContinuousOnInterval S 0 T)
    (hS_ode : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt S (c t - (η t + δ) * S t) t)
    (hStilde_ac : ∀ b : ℝ, 0 ≤ b → AbsolutelyContinuousOnInterval S_tilde 0 b)
    (hStilde_ode : ∀ᵐ t, 0 ≤ t → HasDerivAt S_tilde (c t - (η t + δ) * S_tilde t) t) :
    Tendsto (fun t ↦ (∫ τ in (0 : ℝ)..t, w τ * S_tilde τ) / t) atTop
      (𝓝 ((∫ τ in (0 : ℝ)..T, w τ * S τ) / T)) := by
  have hS_ac_all := periodic_ac_on_all hT hS_per hS_ac
  have hS_cont := continuous_of_periodic_ac hT hS_per hS_ac
  have hS_ode_all := periodic_hasDerivAt_ae_of_uIoc hT hS_per
    (fun t ↦ by rw [hc_per t, hη_per t, hS_per t]) hS_ode
  have hdiff_zero := ode_asymptotic_stability hδ hη_nn (fun b _ ↦ hS_ac_all 0 b)
    (hS_ode_all.mono fun t ht _ ↦ ht) hStilde_ac hStilde_ode
  have hmain_lim := tendsto_cesaro_periodic hT (hw_per.mul hS_per)
    (hw_int.mul_continuousOn hS_cont.continuousOn)
  have hw_all := hw_per.intervalIntegrable₀ hT.ne' hw_int
  have hrem_zero : Tendsto (fun t ↦ (∫ τ in (0 : ℝ)..t, w τ * (S_tilde τ - S τ)) / t) atTop
      (𝓝 0) := by
    have hlim_abs := tendsto_cesaro_periodic hT (fun τ ↦ by rw [hw_per τ]) hw_int.abs
    let W := (∫ τ in (0 : ℝ)..T, |w τ|) / T + 1
    have hW_pos : 0 < W := add_pos_of_nonneg_of_pos (div_nonneg
      (intervalIntegral.integral_nonneg (μ := volume) (f := fun τ ↦ |w τ|) hT.le
        fun _ _ ↦ abs_nonneg _) hT.le) zero_lt_one
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hlim_abs.eventually (Iic_mem_nhds (by linarith : _ < W)))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff_zero (ε / (2 * W))
      (div_pos hε (by positivity))
    let t₀ := max N₂ 1; have ht₀_pos : 0 < t₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
    let C₀ := ∫ τ in (0 : ℝ)..t₀, |w τ * (S_tilde τ - S τ)|
    obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, ∀ t ≥ N₃, C₀ / t < ε / 2 :=
      ⟨max 1 (2 * (C₀ + 1) / ε), fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) ht)
        have hmul : 2 * (C₀ + 1) ≤ t * ε := (div_le_iff₀ hε).mp (le_trans (le_max_right _ _) ht)
        rw [div_lt_iff₀ ht_pos]; linarith⟩
    refine ⟨max (max N₁ t₀) N₃, fun t ht ↦ ?_⟩
    have ht1 := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
    have htt₀ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht)
    have ht3 := le_trans (le_max_right _ _) ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos htt₀
    have hcont_diff : ContinuousOn (fun τ ↦ S_tilde τ - S τ) (uIcc 0 t) :=
      (hStilde_ac t ht_pos.le).continuousOn.sub (hS_ac_all 0 t).continuousOn
    have hint_diff := (hw_all 0 t).mul_continuousOn hcont_diff
    have hsub0 : uIcc 0 t₀ ⊆ uIcc 0 t := uIcc_subset_uIcc left_mem_uIcc
      (by rw [uIcc_of_le ht_pos.le]; exact ⟨ht₀_pos.le, htt₀⟩)
    have hsub1 : uIcc t₀ t ⊆ uIcc 0 t := uIcc_subset_uIcc
      (by rw [uIcc_of_le ht_pos.le]; exact ⟨ht₀_pos.le, htt₀⟩) right_mem_uIcc
    have habs_le : |∫ τ in (0 : ℝ)..t, w τ * (S_tilde τ - S τ)| ≤
        C₀ + (ε / (2 * W)) * ∫ τ in (0 : ℝ)..t, |w τ| := by
      have h1 : |∫ τ in (0 : ℝ)..t, w τ * (S_tilde τ - S τ)| ≤
          ∫ τ in (0 : ℝ)..t, |w τ * (S_tilde τ - S τ)| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := fun τ ↦ w τ * (S_tilde τ - S τ)) ht_pos.le
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_diff.mono_set hsub0).abs (hint_diff.mono_set hsub1).abs).symm
      have h3 : ∫ τ in t₀..t, |w τ * (S_tilde τ - S τ)| ≤
          (ε / (2 * W)) * ∫ τ in t₀..t, |w τ| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_ae_restrict htt₀ (hint_diff.mono_set hsub1).abs
          ((hw_all t₀ t).abs.const_mul _) ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        refine ae_of_all _ fun τ hτ ↦ ?_; rw [abs_mul, mul_comm (ε / (2 * W))]
        have hτ_le := hN₂ τ (le_trans (le_max_left _ _) hτ.1)
        rw [Real.dist_eq, sub_zero] at hτ_le
        exact mul_le_mul_of_nonneg_left hτ_le.le (abs_nonneg _)
      have h4 := intervalIntegral.integral_mono_interval ht₀_pos.le htt₀ le_rfl
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (hw_all 0 t).abs
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ε / (2 * W)); linarith
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ht_pos]
    calc _ ≤ (C₀ + (ε / (2 * W)) * ∫ τ in (0 : ℝ)..t, |w τ|) / t :=
          div_le_div_of_nonneg_right habs_le ht_pos.le
      _ = C₀ / t + (ε / (2 * W)) * ((∫ τ in (0 : ℝ)..t, |w τ|) / t) := by ring
      _ < ε / 2 + (ε / (2 * W)) * W :=
          add_lt_add_of_lt_of_le (hN₃ t ht3)
            (mul_le_mul_of_nonneg_left (hN₁ t ht1) (by positivity))
      _ = ε := by field_simp [hW_pos.ne']; ring
  have hsum := hmain_lim.add hrem_zero; rw [add_zero] at hsum; refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hdiff_cont : ContinuousOn (fun τ ↦ S_tilde τ - S τ) (uIcc 0 t) :=
    (hStilde_ac t ht.le).continuousOn.sub hS_cont.continuousOn
  have hint_sum : (∫ τ in (0 : ℝ)..t, (w * S) τ) +
        ∫ τ in (0 : ℝ)..t, w τ * (S_tilde τ - S τ) =
      ∫ τ in (0 : ℝ)..t, w τ * S_tilde τ := by
    change (∫ τ in (0 : ℝ)..t, w τ * S τ) + ∫ τ in (0 : ℝ)..t, w τ * (S_tilde τ - S τ) = _
    rw [← intervalIntegral.integral_add ((hw_all 0 t).mul_continuousOn hS_cont.continuousOn)
      ((hw_all 0 t).mul_continuousOn hdiff_cont)]
    congr 1; ext τ; ring
  rw [← add_div, hint_sum]

/-- Resource extraction identity $\int_0^T \eta S = \int_0^T c - \delta \int_0^T S$. -/
theorem resource_extraction_identity {T δ : ℝ} {c η S : ℝ → ℝ}
    (hc_int : IntervalIntegrable c volume 0 T) (hη_int : IntervalIntegrable η volume 0 T)
    (hS_per : Periodic S T) (hS_ac : AbsolutelyContinuousOnInterval S 0 T)
    (hS_ode : ∀ᵐ t, t ∈ uIoc 0 T → HasDerivAt S (c t - (η t + δ) * S t) t) :
    ∫ t in (0 : ℝ)..T, η t * S t =
      (∫ t in (0 : ℝ)..T, c t) - δ * ∫ t in (0 : ℝ)..T, S t := by
  have hFTC := hS_ac.integral_eq_sub_of_ae_hasDerivAt hS_ode
  rw [show S T = S 0 by simpa using hS_per 0, sub_self] at hFTC
  have hS_cont := hS_ac.continuousOn; have hηS_int := hη_int.mul_continuousOn hS_cont
  have hδS_int := (hS_cont.intervalIntegrable (μ := volume)).const_mul δ
  rw [show (fun t ↦ c t - (η t + δ) * S t) = fun t ↦ c t - (η t * S t + δ * S t) from
      funext fun _ ↦ by ring,
    intervalIntegral.integral_sub hc_int (hηS_int.add hδS_int),
    intervalIntegral.integral_add hηS_int hδS_int, intervalIntegral.integral_const_mul] at hFTC
  linarith

lemma resource_extraction_identity_stateOp {T δ ηBar : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    {c η : ℝ → ℝ} (hc_per : Periodic c T) (hc_int : IntervalIntegrable c volume 0 T)
    (hη_per : Periodic η T) (hη_nn : ∀ᵐ t, 0 ≤ η t)
    (hη_int : IntervalIntegrable η volume 0 T)
    (hηBar : ηBar = (∫ s in (0 : ℝ)..T, η s) / T) :
    let α := PeriodicStieltjes.effortFromDensity hT η hη_per hη_nn hη_int
    ∫ t in (0 : ℝ)..T, η t * stateOp T δ ηBar c α t =
      (∫ t in (0 : ℝ)..T, c t) - δ * ∫ t in (0 : ℝ)..T, stateOp T δ ηBar c α t := by
  let α := PeriodicStieltjes.effortFromDensity hT η hη_per hη_nn hη_int
  have hη_nn_bar : 0 ≤ ηBar :=
    hηBar ▸ div_nonneg (intervalIntegral.integral_nonneg_of_ae hT.le hη_nn) hT.le
  have hαT : α T = T * ηBar := by
    simp only [α, PeriodicStieltjes.effortFromDensity_apply, hηBar]; field_simp [hT.ne']
  exact resource_extraction_identity hc_int hη_int
    (stateOp_periodic_of_periodicStieltjes hT hc_per hc_int α hαT)
    (stateOp_effortFromDensity_ac hT hc_per hc_int hη_per hη_nn hη_int 0 T)
    ((stateOp_effortFromDensity_hasDerivAt_ae hT hδ hη_nn_bar hc_per hc_int
      hη_per hη_nn hη_int).mono fun t ht _ ↦ ht)

/-! ### `PeriodicStieltjes` uniqueness, shifts, and periodic atoms -/

namespace PeriodicStieltjes

lemma eq_of_ae_eq {T : ℝ} {α β : PeriodicStieltjes T} (h : (α : ℝ → ℝ) =ᵐ[volume] β) :
    α = β := by
  refine ext_apply fun t ↦ ?_
  have hs : ∀ n : ℕ, ∃ s ∈ Ioo t (t + 1 / ((n : ℝ) + 1)), α s = β s := fun n ↦ by
    by_contra! hne
    have h0 := measure_mono_null (fun s hs ↦ hne s hs) (ae_iff.mp h)
    rw [Real.volume_Ioo, add_sub_cancel_left, ENNReal.ofReal_eq_zero] at h0
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  choose s hs_mem hs_eq using hs
  have hs_tend : Tendsto s atTop (𝓝[Ici t] t) := tendsto_nhdsWithin_iff.mpr
    ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hs_mem n).1)]
      exact (by linarith [(hs_mem n).2] : s n - t < 1 / ((n : ℝ) + 1)).trans
        ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hN),
      Eventually.of_forall fun n ↦ (hs_mem n).1.le⟩
  exact tendsto_nhds_unique ((α.right_continuous t).tendsto.comp hs_tend)
    (((β.right_continuous t).tendsto.comp hs_tend).congr fun n ↦ (hs_eq n).symm)

/-- Translate a cumulative effort profile by a time offset $t_0 \in \mathbb{R}$. -/
def shift {T : ℝ} (α : PeriodicStieltjes T) (t₀ : ℝ) : PeriodicStieltjes T where
  toStieltjes :=
    { toFun := fun t ↦ α (t + t₀) - α t₀
      mono' := fun _ _ hab ↦ sub_le_sub_right (α.mono (add_le_add hab le_rfl)) (α t₀)
      right_continuous' := fun t ↦
        (ContinuousWithinAt.comp (g := α) (f := fun s ↦ s + t₀) (s := Ici t) (x := t)
          (α.right_continuous (t + t₀)) (continuous_add_const t₀).continuousWithinAt
          fun _ hs ↦ by simp only [mem_Ici] at hs ⊢; linarith).sub continuousWithinAt_const }
  apply_zero' := by simp
  add_period' := fun t ↦ by
    change α (t + T + t₀) - α t₀ = (α (t + t₀) - α t₀) + (α (T + t₀) - α t₀)
    rw [show t + T + t₀ = (t + t₀) + T by ring, α.add_period, add_comm T t₀, α.add_period]; ring

@[simp]
lemma shift_apply {T : ℝ} (α : PeriodicStieltjes T) (t₀ t : ℝ) :
    α.shift t₀ t = α (t + t₀) - α t₀ := by rfl

lemma shift_apply_period {T : ℝ} (α : PeriodicStieltjes T) (t₀ : ℝ) :
    α.shift t₀ T = α T := by
  simp only [shift_apply]; rw [add_comm T t₀, α.add_period, add_sub_cancel_left]

@[simp]
lemma shift_zero {T : ℝ} (α : PeriodicStieltjes T) : α.shift 0 = α := by ext t; simp

lemma shift_shift {T : ℝ} (α : PeriodicStieltjes T) (t₀ t₁ : ℝ) :
    (α.shift t₀).shift t₁ = α.shift (t₀ + t₁) := by
  ext t; simp only [shift_apply]
  rw [show t + t₁ + t₀ = t + (t₀ + t₁) by ring, add_comm t₁ t₀]; ring

@[simp]
lemma mem_activeSupport_shift_iff {T : ℝ} (α : PeriodicStieltjes T) (t₀ t : ℝ) :
    t ∈ (α.shift t₀).activeSupport ↔ t + t₀ ∈ α.activeSupport := by
  simp only [mem_activeSupport_iff, shift_apply]
  simp_rw [show ∀ ε : ℝ, (α (t + ε + t₀) - α t₀) - (α (t - ε + t₀) - α t₀) =
    α ((t + t₀) + ε) - α ((t + t₀) - ε) from fun ε ↦ by
      rw [show t + ε + t₀ = (t + t₀) + ε by ring, show t - ε + t₀ = (t + t₀) - ε by ring]; ring]

lemma activeSupport_shift {T : ℝ} (α : PeriodicStieltjes T) (t₀ : ℝ) :
    (α.shift t₀).activeSupport = (fun t ↦ t + t₀) ⁻¹' α.activeSupport := by
  ext t; exact mem_activeSupport_shift_iff α t₀ t

end PeriodicStieltjes

lemma stateOp_shift {T δ ηBar : ℝ} (hT : 0 < T) {c : ℝ → ℝ} (hc_per : Periodic c T)
    (hc_int : IntervalIntegrable c volume 0 T) (α : PeriodicStieltjes T) (hα : α T = T * ηBar)
    (t₀ t : ℝ) :
    stateOp T δ ηBar (fun s ↦ c (s + t₀)) (α.shift t₀) t = stateOp T δ ηBar c α (t + t₀) := by
  let g : ℝ → ℝ := fun r ↦ c r * Real.exp (α r + δ * r)
  have hg_int := fun a b ↦
    intervalIntegrable_mul_exp_of_monotone δ (hc_per.intervalIntegrable₀ hT.ne' hc_int a b) α.mono
  have hg_shift : ∀ r, g (r + T) = Real.exp ((ηBar + δ) * T) * g r := fun r ↦ by
    simp only [g, hc_per r, α.add_period, hα]
    rw [show α r + T * ηBar + δ * (r + T) = (α r + δ * r) + (ηBar + δ) * T by ring,
      Real.exp_add]; ring
  have hpiece : ∀ u v : ℝ, (∫ r in u..v, c (r + t₀) * Real.exp (α.shift t₀ r + δ * r)) =
      Real.exp (-(α t₀) - δ * t₀) * ∫ w in u + t₀..v + t₀, g w := fun u v ↦ by
    rw [← intervalIntegral.integral_comp_add_right g t₀, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    simp only [PeriodicStieltjes.shift_apply, g]
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hper_piece : Real.exp (-(ηBar + δ) * T) * ∫ u in T..T + t₀, g u =
      ∫ u in (0 : ℝ)..t₀, g u := by
    have hsub : ∫ u in (0 : ℝ)..t₀, g (u + T) = ∫ u in T..T + t₀, g u := by
      simp [zero_add, add_comm t₀ T, intervalIntegral.integral_comp_add_right]
    rw [← hsub]; simp_rw [hg_shift]; rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      ← Real.exp_add, show -(ηBar + δ) * T + (ηBar + δ) * T = 0 by ring, Real.exp_zero, one_mul]
  have hf1 :=
    (intervalIntegral.integral_add_adjacent_intervals (hg_int 0 t₀) (hg_int t₀ (t + t₀))).symm
  have hf2 : ∫ u in t + t₀..T, g u = (∫ u in t + t₀..T + t₀, g u) - ∫ u in T..T + t₀, g u := by
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hg_int (t + t₀) T) (hg_int T (T + t₀))]
  have hfwd_eq : (∫ u in t₀..t + t₀, g u) +
        Real.exp (-(ηBar + δ) * T) * ∫ u in t + t₀..T + t₀, g u =
      (∫ u in (0 : ℝ)..t + t₀, g u) + Real.exp (-(ηBar + δ) * T) * ∫ u in t + t₀..T, g u := by
    rw [hf1, hf2, mul_sub, hper_piece]; ring
  have hleft := hpiece 0 t; rw [zero_add] at hleft
  have hexp_t : Real.exp (-(α.shift t₀ t) - δ * t) * Real.exp (-(α t₀) - δ * t₀) =
      Real.exp (-(α (t + t₀)) - δ * (t + t₀)) := by
    rw [PeriodicStieltjes.shift_apply, ← Real.exp_add]; congr 1; ring
  rw [stateOp_def, stateOp_def, hleft, hpiece t T]
  calc Real.exp (-(α.shift t₀ t) - δ * t) / (1 - Real.exp (-(ηBar + δ) * T)) *
        (Real.exp (-(α t₀) - δ * t₀) * (∫ u in t₀..t + t₀, g u) +
          Real.exp (-(ηBar + δ) * T) *
            (Real.exp (-(α t₀) - δ * t₀) * ∫ u in t + t₀..T + t₀, g u))
      = (Real.exp (-(α.shift t₀ t) - δ * t) * Real.exp (-(α t₀) - δ * t₀)) /
          (1 - Real.exp (-(ηBar + δ) * T)) *
          ((∫ u in t₀..t + t₀, g u) +
            Real.exp (-(ηBar + δ) * T) * ∫ u in t + t₀..T + t₀, g u) := by ring
    _ = _ := by rw [hexp_t, hfwd_eq]

lemma costFunctional_shift {T δ ηBar : ℝ} (hT : 0 < T) {c w : ℝ → ℝ}
    (hc_per : Periodic c T) (hw_per : Periodic w T) (hc_int : IntervalIntegrable c volume 0 T)
    (α : PeriodicStieltjes T) (hα : α T = T * ηBar) (t₀ : ℝ) :
    costFunctional T δ ηBar (fun t ↦ c (t + t₀)) (fun t ↦ w (t + t₀)) (α.shift t₀) =
      costFunctional T δ ηBar c w α := by
  rw [costFunctional_def, costFunctional_def]
  have hcongr : ∫ t in (0 : ℝ)..T, w (t + t₀) *
        stateOp T δ ηBar (fun s ↦ c (s + t₀)) (α.shift t₀) t =
      ∫ t in (0 : ℝ)..T, w (t + t₀) * stateOp T δ ηBar c α (t + t₀) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [stateOp_shift hT hc_per hc_int α hα t₀ t]
  have hper_int := (hw_per.mul (stateOp_periodic_of_periodicStieltjes (δ := δ) hT hc_per hc_int
    α hα)).intervalIntegral_add_eq t₀ 0
  dsimp only [Pi.mul_apply] at hper_int
  have hcomp := intervalIntegral.integral_comp_add_right
    (fun u ↦ w u * stateOp T δ ηBar c α u) t₀ (a := 0) (b := T)
  rw [hcongr, hcomp, zero_add, add_comm T t₀, hper_int, zero_add]

lemma isOptimal_shift_iff {T δ ηBar : ℝ} (hT : 0 < T) {c w : ℝ → ℝ}
    (hc_per : Periodic c T) (hw_per : Periodic w T) (hc_int : IntervalIntegrable c volume 0 T)
    (α : PeriodicStieltjes T) (t₀ : ℝ) :
    IsOptimal T δ ηBar (fun t ↦ c (t + t₀)) (fun t ↦ w (t + t₀)) (α.shift t₀) ↔
      IsOptimal T δ ηBar c w α := by
  simp only [isOptimal_iff, PeriodicStieltjes.shift_apply_period]
  refine ⟨fun ⟨hα, hmin⟩ ↦ ⟨hα, fun α' hα' ↦ ?_⟩, fun ⟨hα, hmin⟩ ↦ ⟨hα, fun β hβ ↦ ?_⟩⟩
  · have hc := hmin (α'.shift t₀) (by rw [PeriodicStieltjes.shift_apply_period]; exact hα')
    rwa [costFunctional_shift (δ := δ) hT hc_per hw_per hc_int α hα t₀,
      costFunctional_shift (δ := δ) hT hc_per hw_per hc_int α' hα' t₀] at hc
  · let α' := β.shift (-t₀)
    have hα' : α' T = T * ηBar := by rwa [PeriodicStieltjes.shift_apply_period]
    have hc := hmin α' hα'
    have hcs1 := costFunctional_shift (δ := δ) hT hc_per hw_per hc_int α hα t₀
    have hcs2 := costFunctional_shift (δ := δ) hT hc_per hw_per hc_int α' hα' t₀
    rw [show α'.shift t₀ = β by simp [α', PeriodicStieltjes.shift_shift]] at hcs2; linarith

namespace PeriodicStieltjes

/-- A periodic cumulative effort profile concentrated at $t^* + k T$ ($k \in \mathbb{Z}$) with
jump mass $m \ge 0$, normalized by $\alpha(0) = 0$. -/
def atomAt {T : ℝ} (hT : 0 < T) (tStar : ℝ) (_ht : tStar ∈ Ioc 0 T) (m : ℝ) (hm : 0 ≤ m) :
    PeriodicStieltjes T where
  toStieltjes :=
    { toFun := fun t ↦ m * ((⌊(t - tStar) / T⌋ : ℝ) - (⌊(-tStar) / T⌋ : ℝ))
      mono' := fun _ _ hab ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right (Int.cast_le.mpr
        (Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hab tStar) hT.le))) _) hm
      right_continuous' := fun t ↦ by
        let n : ℤ := ⌊(t - tStar) / T⌋
        have hlt : t < tStar + ((n : ℝ) + 1) * T := by
          linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((t - tStar) / T))]
        have hconst : ∀ s ∈ Ico t (tStar + ((n : ℝ) + 1) * T),
            m * ((⌊(s - tStar) / T⌋ : ℝ) - (⌊(-tStar) / T⌋ : ℝ)) =
              m * ((n : ℝ) - (⌊(-tStar) / T⌋ : ℝ)) := fun s hs ↦ by
          have hfl : ⌊(s - tStar) / T⌋ = n := Int.floor_eq_iff.mpr
            ⟨by rw [le_div_iff₀ hT]
                linarith [(le_div_iff₀ hT).mp (Int.floor_le ((t - tStar) / T)), hs.1],
             by rw [div_lt_iff₀ hT]; linarith [hs.2]⟩
          rw [hfl]
        refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_
          (hconst t ⟨le_rfl, hlt⟩)
        filter_upwards [Ico_mem_nhdsGE hlt] with s hs; exact hconst s hs }
  apply_zero' := by simp
  add_period' := fun t ↦ by
    have h1 : (t + T - tStar) / T = (t - tStar) / T + 1 := by field_simp [hT.ne']; ring
    have h2 : (T - tStar) / T = (-tStar) / T + 1 := by field_simp [hT.ne']; ring
    change m * ((⌊(t + T - tStar) / T⌋ : ℝ) - (⌊(-tStar) / T⌋ : ℝ)) =
      m * ((⌊(t - tStar) / T⌋ : ℝ) - (⌊(-tStar) / T⌋ : ℝ)) +
        m * ((⌊(T - tStar) / T⌋ : ℝ) - (⌊(-tStar) / T⌋ : ℝ))
    rw [h1, h2, Int.floor_add_one, Int.floor_add_one]; push_cast; ring

@[simp]
lemma atomAt_apply {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T) (m : ℝ) (hm : 0 ≤ m)
    (t : ℝ) :
    atomAt hT tStar ht m hm t = m * ((⌊(t - tStar) / T⌋ : ℝ) - (⌊(-tStar) / T⌋ : ℝ)) := by rfl

private lemma floor_neg_div_of_mem_Ioc {T tStar : ℝ} (hT : 0 < T) (ht : tStar ∈ Ioc 0 T) :
    ⌊(-tStar) / T⌋ = -1 := Int.floor_eq_iff.mpr
  ⟨by push_cast; rw [le_div_iff₀ hT]; linarith [ht.2],
   by push_cast; rw [div_lt_iff₀ hT]; linarith [ht.1]⟩

lemma atomAt_apply_Ico {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T) (m : ℝ)
    (hm : 0 ≤ m) {t : ℝ} (hmem : t ∈ Ico 0 tStar) : atomAt hT tStar ht m hm t = 0 := by
  have hfl : ⌊(t - tStar) / T⌋ = -1 := Int.floor_eq_iff.mpr
    ⟨by push_cast; rw [le_div_iff₀ hT]; linarith [hmem.1, ht.2],
     by push_cast; rw [div_lt_iff₀ hT]; linarith [hmem.2]⟩
  simp [hfl, floor_neg_div_of_mem_Ioc hT ht]

lemma atomAt_apply_Icc {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T) (m : ℝ)
    (hm : 0 ≤ m) {t : ℝ} (hmem : t ∈ Icc tStar T) : atomAt hT tStar ht m hm t = m := by
  have hfl : ⌊(t - tStar) / T⌋ = 0 := Int.floor_eq_iff.mpr
    ⟨by push_cast; exact div_nonneg (sub_nonneg.mpr hmem.1) hT.le,
     by push_cast; rw [div_lt_iff₀ hT]; linarith [hmem.2, ht.1]⟩
  simp [hfl, floor_neg_div_of_mem_Ioc hT ht]

lemma atomAt_apply_period {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T) (m : ℝ)
    (hm : 0 ≤ m) : atomAt hT tStar ht m hm T = m :=
  atomAt_apply_Icc hT tStar ht m hm ⟨ht.2, le_rfl⟩

lemma activeSupport_atomAt_subset {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T)
    (m : ℝ) (hm : 0 ≤ m) :
    (atomAt hT tStar ht m hm).activeSupport ⊆ {t : ℝ | ∃ k : ℤ, t = tStar + k * T} := by
  intro t ht_supp; by_contra hnot; let k : ℤ := ⌊(t - tStar) / T⌋
  have hne : (t - tStar) / T ≠ k := fun heq ↦ hnot ⟨k, by linarith [(div_eq_iff hT.ne').mp heq]⟩
  have hlt1 := (lt_div_iff₀ hT).mp (lt_of_le_of_ne (Int.floor_le _) hne.symm)
  have hlt2 := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one ((t - tStar) / T))
  let ε := min (t - tStar - k * T) ((k + 1) * T - (t - tStar)) / 2
  have hε_pos : 0 < ε := by positivity
  have hε1 : ε ≤ (t - tStar - k * T) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hε2 : ε ≤ ((k + 1) * T - (t - tStar)) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hfl_p : ⌊(t + ε - tStar) / T⌋ = k := Int.floor_eq_iff.mpr
    ⟨by rw [le_div_iff₀ hT]; linarith [hlt1, hε_pos],
     by rw [div_lt_iff₀ hT]; linarith [hlt2, hε2]⟩
  have hfl_m : ⌊(t - ε - tStar) / T⌋ = k := Int.floor_eq_iff.mpr
    ⟨by rw [le_div_iff₀ hT]; linarith [hlt1, hε1],
     by rw [div_lt_iff₀ hT]; linarith [hlt2, hε_pos]⟩
  have hmem := (mem_activeSupport_iff (atomAt hT tStar ht m hm) t).mp ht_supp ε hε_pos
  simp [hfl_p, hfl_m] at hmem

lemma mem_activeSupport_atomAt_iff {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T)
    {m : ℝ} (hm : 0 ≤ m) (hm_pos : 0 < m) (t : ℝ) :
    t ∈ (atomAt hT tStar ht m hm).activeSupport ↔ ∃ k : ℤ, t = tStar + k * T := by
  refine ⟨fun h ↦ activeSupport_atomAt_subset hT tStar ht m hm h, ?_⟩
  rintro ⟨k, rfl⟩; rw [mem_activeSupport_iff]; intro ε hε; simp only [atomAt_apply]
  have hfl_p : k ≤ ⌊(tStar + k * T + ε - tStar) / T⌋ := Int.le_floor.mpr
    (by rw [le_div_iff₀ hT]; linarith)
  have hfl_m : ⌊(tStar + k * T - ε - tStar) / T⌋ ≤ k - 1 := by
    have : ⌊(tStar + k * T - ε - tStar) / T⌋ < k := Int.floor_lt.mpr
      (by rw [div_lt_iff₀ hT]; linarith); omega
  have hgap : (1 : ℝ) ≤ (⌊(tStar + k * T + ε - tStar) / T⌋ : ℝ) -
      (⌊(tStar + k * T - ε - tStar) / T⌋ : ℝ) := by
    have hk1 : (k : ℝ) ≤ ⌊(tStar + k * T + ε - tStar) / T⌋ := Int.cast_le.mpr hfl_p
    have hk2 : (⌊(tStar + k * T - ε - tStar) / T⌋ : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast hfl_m
    linarith
  rw [show m * ((⌊(tStar + k * T + ε - tStar) / T⌋ : ℝ) - (⌊(-tStar) / T⌋ : ℝ)) -
      m * ((⌊(tStar + k * T - ε - tStar) / T⌋ : ℝ) - (⌊(-tStar) / T⌋ : ℝ)) =
    m * ((⌊(tStar + k * T + ε - tStar) / T⌋ : ℝ) -
      (⌊(tStar + k * T - ε - tStar) / T⌋ : ℝ)) by ring]
  exact lt_of_lt_of_le hm_pos (le_mul_of_one_le_right hm_pos.le hgap)

lemma activeSupport_atomAt {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T)
    {m : ℝ} (hm : 0 ≤ m) (hm_pos : 0 < m) :
    (atomAt hT tStar ht m hm).activeSupport = {t : ℝ | ∃ k : ℤ, t = tStar + k * T} := by
  ext t; exact mem_activeSupport_atomAt_iff hT tStar ht hm hm_pos t

lemma activeSupport_atomAt_zero {T : ℝ} (hT : 0 < T) (tStar : ℝ) (ht : tStar ∈ Ioc 0 T) :
    (atomAt hT tStar ht 0 le_rfl).activeSupport = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro t hm
  have h := (mem_activeSupport_iff (atomAt hT tStar ht 0 le_rfl) t).mp hm 1 zero_lt_one
  simp only [atomAt_apply, zero_mul, sub_self, lt_self_iff_false] at h

end PeriodicStieltjes

/-! ### `IsPiecewiseRegularData` and `IsRegularData` topological and boundedness helpers -/

namespace IsPiecewiseRegularData

lemma add_zsmul_period_mem_jumpDiscontinuitySet_iff {T : ℝ} {c w : ℝ → ℝ}
    (h : IsPiecewiseRegularData T c w) (t : ℝ) (k : ℤ) :
    t + k * T ∈ jumpDiscontinuitySet c w ↔ t ∈ jumpDiscontinuitySet c w := by
  have hsub : ∀ u : ℝ, u - T ∈ jumpDiscontinuitySet c w ↔ u ∈ jumpDiscontinuitySet c w := fun u ↦
    by simpa [sub_add_cancel] using (h.add_period_mem_jumpDiscontinuitySet_iff (u - T)).symm
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢; rw [show t + ((k : ℝ) + 1) * T = (t + (k : ℝ) * T) + T by ring,
      h.add_period_mem_jumpDiscontinuitySet_iff]; exact ih
  | pred k ih =>
    push_cast at ih ⊢
    rw [show t + (-(k : ℝ) - 1) * T = (t + (-(k : ℝ)) * T) - T by ring, hsub]; exact ih

lemma finite_jumpDiscontinuitySet_inter_Icc {T : ℝ} {c w : ℝ → ℝ}
    (h : IsPiecewiseRegularData T c w) (a b : ℝ) :
    (jumpDiscontinuitySet c w ∩ Icc a b).Finite := by
  have hT := h.period_pos; let K : Finset ℤ := Finset.Icc ⌈-b / T⌉ ⌊(T - a) / T⌋
  have hsub : jumpDiscontinuitySet c w ∩ Icc a b ⊆
      ⋃ k ∈ K, (fun y ↦ y - k * T) '' (jumpDiscontinuitySet c w ∩ Ico 0 T) := by
    intro x hx; obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT x 0
    have hmem_Ico : x + k * T ∈ Ico 0 T := by simpa using hk.1
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr
      ⟨Int.ceil_le.mpr (by rw [div_le_iff₀ hT]; linarith [hx.2.2, hmem_Ico.1]),
       Int.le_floor.mpr (by rw [le_div_iff₀ hT]; linarith [hx.2.1, hmem_Ico.2])⟩,
      x + k * T, ⟨(h.add_zsmul_period_mem_jumpDiscontinuitySet_iff x k).mpr hx.1, hmem_Ico⟩,
      by ring⟩
  exact (K.finite_toSet.biUnion fun _ _ ↦ h.finite_jumpDiscontinuitySet_inter_Ico.image _).subset
    hsub

lemma isClosed_jumpDiscontinuitySet {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) :
    IsClosed (jumpDiscontinuitySet c w) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro t ht
  refine ⟨Ioo (t - 1) (t + 1) \ (jumpDiscontinuitySet c w ∩ Icc (t - 1) (t + 1)),
    fun x hx hxD ↦ hx.2 ⟨hxD, hx.1.1.le, hx.1.2.le⟩,
    isOpen_Ioo.sdiff (h.finite_jumpDiscontinuitySet_inter_Icc (t - 1) (t + 1)).isClosed,
    ⟨⟨by linarith, by linarith⟩, fun hx ↦ ht hx.1⟩⟩

lemma isOpen_compl_jumpDiscontinuitySet {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) :
    IsOpen (jumpDiscontinuitySet c w)ᶜ := h.isClosed_jumpDiscontinuitySet.isOpen_compl

lemma countable_jumpDiscontinuitySet {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) :
    (jumpDiscontinuitySet c w).Countable := by
  have heq : jumpDiscontinuitySet c w = ⋃ n : ℕ, jumpDiscontinuitySet c w ∩ Icc (-(n : ℝ)) n := by
    ext t; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge |t|; ⟨n, ht, (abs_le.mp hn).1, (abs_le.mp hn).2⟩,
      fun ⟨_, ht, _⟩ ↦ ht⟩
  rw [heq]
  exact countable_iUnion fun n ↦ (h.finite_jumpDiscontinuitySet_inter_Icc (-(n : ℝ)) n).countable

lemma continuousAt_of_notMem {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w)
    {t : ℝ} (ht : t ∉ jumpDiscontinuitySet c w) : ContinuousAt c t ∧ ContinuousAt w t := by
  obtain ⟨ε, _, hball⟩ := Metric.isOpen_iff.mp h.isOpen_compl_jumpDiscontinuitySet t ht
  have hsub : Icc (t - ε / 2) (t + ε / 2) ⊆ (jumpDiscontinuitySet c w)ᶜ := fun x hx ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨_, _, _, S, _, hS⟩ := (isPiecewiseRegularData_iff T c w).mp h
  obtain ⟨hac_c, hac_w, _⟩ := hS (t - ε / 2) (t + ε / 2) (by linarith) hsub
  have hnhds : Icc (t - ε / 2) (t + ε / 2) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hu : uIcc (t - ε / 2) (t + ε / 2) = Icc (t - ε / 2) (t + ε / 2) :=
    uIcc_of_le (by linarith)
  exact ⟨(hu ▸ hac_c.continuousOn).continuousAt hnhds,
    (hu ▸ hac_w.continuousOn).continuousAt hnhds⟩

lemma pos_of_notMem {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w)
    {t : ℝ} (ht : t ∉ jumpDiscontinuitySet c w) : 0 < c t ∧ 0 < w t := by
  obtain ⟨hc, hw⟩ := h.continuousAt_of_notMem ht
  obtain ⟨hcR, hcR_pos⟩ := h.tendsto_c_right t; obtain ⟨hwR, hwR_pos⟩ := h.tendsto_w_right t
  exact ⟨(tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hcR) ▸ hcR_pos,
    (tendsto_nhds_unique (hw.tendsto.mono_left nhdsWithin_le_nhds) hwR) ▸ hwR_pos⟩

private lemma exists_bounds_of_periodic_limits {T : ℝ} (hT : 0 < T) {D : Set ℝ}
    (hD_per : ∀ (k : ℤ) (x : ℝ), x + k * T ∈ D ↔ x ∈ D) {f : ℝ → ℝ} (hf_per : Periodic f T)
    (hfR : ∀ x, Tendsto f (𝓝[>] x) (𝓝 (rightLim f x)) ∧ 0 < rightLim f x)
    (hfL : ∀ x, Tendsto f (𝓝[<] x) (𝓝 (leftLim f x)) ∧ 0 < leftLim f x)
    (hf_cont : ∀ x ∉ D, ContinuousAt f x) (hf_pos : ∀ x ∉ D, 0 < f x) :
    ∃ m > 0, ∃ M > 0, ∀ t ∉ D, m ≤ f t ∧ f t ≤ M := by
  have hloc : ∀ x ∈ Icc 0 T, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∃ m > 0, ∃ M > 0, ∀ y ∈ U \ D, m ≤ f y ∧ f y ≤ M := fun x _ ↦ by
    by_cases hxD : x ∈ D
    · obtain ⟨hfR_lim, hfR_pos⟩ := hfR x; obtain ⟨hfL_lim, hfL_pos⟩ := hfL x
      have hR_ev := hfR_lim.eventually
        (Ioo_mem_nhds (half_lt_self hfR_pos) (lt_two_mul_self hfR_pos))
      have hL_ev := hfL_lim.eventually
        (Ioo_mem_nhds (half_lt_self hfL_pos) (lt_two_mul_self hfL_pos))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hR_ev hL_ev
      obtain ⟨δ₁, hδ₁, hR_b⟩ := hR_ev; obtain ⟨δ₂, hδ₂, hL_b⟩ := hL_ev
      let δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
      refine ⟨Ioo (x - δ) (x + δ), isOpen_Ioo, ⟨by linarith, by linarith⟩,
        min (rightLim f x) (leftLim f x) / 2, by positivity,
        2 * max (rightLim f x) (leftLim f x), by positivity, fun y hy ↦ ?_⟩
      rcases lt_or_gt_of_ne (fun hxy : y = x ↦ hy.2 (hxy ▸ hxD)) with hy_lt | hy_gt
      · have hbd := hL_b (by rw [Real.dist_eq, abs_lt]; exact ⟨by
          linarith [hy.1.1, min_le_right δ₁ δ₂], by linarith [hy.1.2, min_le_right δ₁ δ₂]⟩) hy_lt
        exact ⟨le_trans (by linarith [min_le_right (rightLim f x) (leftLim f x)]) hbd.1.le,
          le_trans hbd.2.le (by linarith [le_max_right (rightLim f x) (leftLim f x)])⟩
      · have hbd := hR_b (by rw [Real.dist_eq, abs_lt]; exact ⟨by
          linarith [hy.1.1, min_le_left δ₁ δ₂], by linarith [hy.1.2, min_le_left δ₁ δ₂]⟩) hy_gt
        exact ⟨le_trans (by linarith [min_le_left (rightLim f x) (leftLim f x)]) hbd.1.le,
          le_trans hbd.2.le (by linarith [le_max_left (rightLim f x) (leftLim f x)])⟩
    · have hpos := hf_pos x hxD
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp <| (hf_cont x hxD).eventually
        (Ioo_mem_nhds (half_lt_self hpos) (lt_two_mul_self hpos))
      exact ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
        f x / 2, by positivity, 2 * f x, by positivity,
        fun y hy ↦ ⟨(hball hy.1).1.le, (hball hy.1).2.le⟩⟩
  choose U hU_open hU_mem m hm M hM hU_bd using fun x (hx : x ∈ Icc 0 T) ↦ hloc x hx
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover (fun x : Icc 0 T ↦ U x.1 x.2)
    (fun x ↦ hU_open x.1 x.2) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hU_mem x hx⟩
  have hs_ne : s.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hs (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Icc 0 T); simp [hemp] at this
  refine ⟨s.inf' hs_ne (fun x ↦ m x.1 x.2),
    (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hm x.1 x.2,
    s.sup' hs_ne (fun x ↦ M x.1 x.2),
    lt_of_lt_of_le (hM hs_ne.choose.1 hs_ne.choose.2)
      (Finset.le_sup' (fun x ↦ M x.1 x.2) hs_ne.choose_spec), fun t htD ↦ ?_⟩
  obtain ⟨k, hk⟩ := existsUnique_add_zsmul_mem_Ico hT t 0
  have hcov := hs (⟨by simpa using hk.1.1, by simpa using hk.1.2.le⟩ : t + k * T ∈ Icc 0 T)
  simp only [mem_iUnion, exists_prop] at hcov; obtain ⟨x, hx_s, htx⟩ := hcov
  have hbd := hU_bd x.1 x.2 (t + k * T) ⟨htx, fun hkt ↦ htD ((hD_per k t).mp hkt)⟩
  rw [show f (t + k * T) = f t by simpa [zsmul_eq_mul] using hf_per.zsmul k t] at hbd
  exact ⟨(Finset.inf'_le (fun x ↦ m x.1 x.2) hx_s).trans hbd.1,
    hbd.2.trans (Finset.le_sup' (fun x ↦ M x.1 x.2) hx_s)⟩

lemma exists_bounds {T : ℝ} {c w : ℝ → ℝ} (h : IsPiecewiseRegularData T c w) :
    ∃ m_c > 0, ∃ M_c > 0, ∃ m_w > 0, ∃ M_w > 0,
      ∀ t ∉ jumpDiscontinuitySet c w, m_c ≤ c t ∧ c t ≤ M_c ∧ m_w ≤ w t ∧ w t ≤ M_w := by
  have hD_per : ∀ (k : ℤ) (x : ℝ), x + k * T ∈ jumpDiscontinuitySet c w ↔
      x ∈ jumpDiscontinuitySet c w :=
    fun k x ↦ h.add_zsmul_period_mem_jumpDiscontinuitySet_iff x k
  obtain ⟨m_c, hm_c, M_c, hM_c, hc⟩ := exists_bounds_of_periodic_limits h.period_pos hD_per
    h.c_periodic h.tendsto_c_right h.tendsto_c_left
    (fun x hx ↦ (h.continuousAt_of_notMem hx).1) (fun x hx ↦ (h.pos_of_notMem hx).1)
  obtain ⟨m_w, hm_w, M_w, hM_w, hw⟩ := exists_bounds_of_periodic_limits h.period_pos hD_per
    h.w_periodic h.tendsto_w_right h.tendsto_w_left
    (fun x hx ↦ (h.continuousAt_of_notMem hx).2) (fun x hx ↦ (h.pos_of_notMem hx).2)
  exact ⟨m_c, hm_c, M_c, hM_c, m_w, hm_w, M_w, hM_w, fun t ht ↦
    ⟨(hc t ht).1, (hc t ht).2, (hw t ht).1, (hw t ht).2⟩⟩

end IsPiecewiseRegularData

namespace IsRegularData

lemma jumpDiscontinuitySet_empty {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) :
    jumpDiscontinuitySet c w = ∅ := by
  ext t; simp only [mem_jumpDiscontinuitySet_iff, mem_empty_iff_false, iff_false, not_not]
  have hcont : Continuous (costRatio c w) := by
    rw [show costRatio c w = fun x ↦ c x / w x from funext fun x ↦ costRatio_def c w x]
    exact h.continuous_c.div h.continuous_w (fun x ↦ (h.w_pos x).ne')
  rw [rightLim_eq_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
    leftLim_eq_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)]

lemma toIsPiecewiseRegularData {T : ℝ} {c w : ℝ → ℝ} (h : IsRegularData T c w) :
    IsPiecewiseRegularData T c w := by
  refine (isPiecewiseRegularData_iff T c w).mpr ⟨h.toIsExistenceData, ?_, ?_, ?_⟩
  · exact fun t ↦
      ⟨⟨c t, h.c_pos t, h.continuous_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
      ⟨c t, h.c_pos t, h.continuous_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
      ⟨w t, h.w_pos t, h.continuous_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩,
      ⟨w t, h.w_pos t, h.continuous_w.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  · rw [h.jumpDiscontinuitySet_empty, empty_inter]; exact finite_empty
  · obtain ⟨S, hS_count, hS_c, hS_w⟩ := h.exists_countable_diff
    exact ⟨S, hS_count, fun a b _ _ ↦ ⟨h.c_ac_on a b, h.w_ac_on a b, fun t ht ↦
      ⟨hS_c t ht.2, hS_w t ht.2⟩⟩⟩

end IsRegularData

/-! ### Topological and almost-everywhere differentiation helpers on `ℝ` -/

lemma countable_isolated_points (A : Set ℝ) : {x ∈ A | x ∉ closure (A \ {x})}.Countable := by
  let B : Set ℝ := {x ∈ A | x ∉ closure (A \ {x})}
  have hbox : ∀ x : B, ∃ pq : ℚ × ℚ, (pq.1 : ℝ) < x.1 ∧ (x.1 : ℝ) < pq.2 ∧
      Ioo (pq.1 : ℝ) (pq.2 : ℝ) ∩ (A \ {x.1}) = ∅ := fun x ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x.1 x.2.2
    obtain ⟨p, _, hp2⟩ := exists_rat_btwn (show x.1 - ε < x.1 by linarith)
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (show x.1 < x.1 + ε by linarith)
    refine ⟨(p, q), hp2, hq1, eq_empty_iff_forall_notMem.mpr fun y ⟨hy_Ioo, hy_A⟩ ↦ hball ?_
      (subset_closure hy_A)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy_Ioo.1], by linarith [hy_Ioo.2]⟩
  choose f hf1 hf2 hf_disj using hbox
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hx_mem : x.1 ∈ Ioo ((f y).1 : ℝ) ((f y).2 : ℝ) := by rw [← hxy]; exact ⟨hf1 x, hf2 x⟩
    by_contra hne
    have hx_in : x.1 ∈ Ioo ((f y).1 : ℝ) ((f y).2 : ℝ) ∩ (A \ {y.1}) :=
      ⟨hx_mem, x.2.1, fun h ↦ hne (Subtype.ext h)⟩
    rw [hf_disj y] at hx_in; exact hx_in
  exact Set.countable_coe_iff.mp hinj.countable

lemma ae_hasDerivAt_eq_of_ae_eqOn {A : Set ℝ} {f f' g g' : ℝ → ℝ}
    (hfg : ∀ᵐ x, x ∈ A → f x = g x) (hf : ∀ᵐ x, x ∈ A → HasDerivAt f (f' x) x)
    (hg : ∀ᵐ x, x ∈ A → HasDerivAt g (g' x) x) : ∀ᵐ x, x ∈ A → f' x = g' x := by
  let B : Set ℝ := {x ∈ A | f x = g x}
  filter_upwards [hfg, hf, hg, (countable_isolated_points B).ae_notMem volume] with
    x hfg_x hf_x hg_x hiso_x hxA
  have hx_cl : x ∈ closure (B \ {x}) := by by_contra hnot; exact hiso_x ⟨⟨hxA, hfg_x hxA⟩, hnot⟩
  have : (𝓝[B \ {x}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  have hsub_ne : B \ {x} ⊆ {x}ᶜ := fun _ hy ↦ hy.2
  have hslope_eq : slope f x =ᶠ[𝓝[B \ {x}] x] slope g x :=
    eventually_nhdsWithin_of_forall fun y hy ↦ by simp only [slope_def_field, hy.1.2, hfg_x hxA]
  exact tendsto_nhds_unique
    (((hf_x hxA).tendsto_slope.mono_left (nhdsWithin_mono x hsub_ne)).congr' hslope_eq)
    ((hg_x hxA).tendsto_slope.mono_left (nhdsWithin_mono x hsub_ne))

lemma ae_hasDerivAt_eq_of_eqOn {A : Set ℝ} {f f' g g' : ℝ → ℝ} (hfg : EqOn f g A)
    (hf : ∀ᵐ x, x ∈ A → HasDerivAt f (f' x) x) (hg : ∀ᵐ x, x ∈ A → HasDerivAt g (g' x) x) :
    ∀ᵐ x, x ∈ A → f' x = g' x :=
  ae_hasDerivAt_eq_of_ae_eqOn (Eventually.of_forall hfg) hf hg

end Papers.arxiv_2502_06267
