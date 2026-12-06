module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.HalfLineSpaces

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.LinearIntegralEquations
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Infinite-Horizon Pathologies, Halkin Examples, and Non-Variability

This module formalizes Section 3.1 (`3-1-Vorbereitungen.tex`) of Nico Tauchnitz's *Optimal control
problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms:

* The discounted investment example (`BeispielInvestmentUH`), whose optimal finite-horizon
  processes `(x^T_*, u^T_*)` have diverging objective value yet converge pointwise as `T → ∞` to
  the global minimizer `(e^t, 1)` of the infinite-horizon maximization objective.
* The general multiplier Pontryagin functions `generalPontryaginMin` and `generalPontryaginMax`
  with cost multiplier `lam₀` (`lam₀ = 1` normal, `lam₀ = 0` abnormal).
* Halkin's first example (`x' = u(1 - x)`, `x(0) = 0`, `u ≥ 0`), establishing separation of
  variables, monotonicity and limit existence, global optimality of processes with `x(t) → 1`, and
  failure of transversality `p(t) → 0` for `(1 - e^{-t}, 1)`.
* Halkin's second example (`x' = x + u`, `x(0) = 0`, `u ∈ [0, 1]`, `ρ ∈ (0, 1)`), proving that
  `(0, 0)` is the unique global maximizer (every non-identically-zero control yields `-∞`), solving
  the adjoint equation explicitly, and proving necessity of abnormality (`lam₀ = 0`).
* Simple needle variations `halfLineNeedle` and non-variability of `(0, 0)` for `x' = x + x^2 + u`,
  where every positive needle variation fails to admit a global continuous solution on `[0, ∞)`.

## Main declarations

* `investmentSwitchTime`, `investmentOptControl`, `investmentOptState`, `investmentObj`,
  `investmentSwitchTime_mem_Ioo`, `investment_admissible_state_eq`, `investmentOpt_admissible`,
  `investmentOpt_isGlobalMax`, `investmentOpt_obj_eq`, `investmentOpt_obj_tendsto_atTop`,
  `investmentOptState_tendsto`, `investmentOptControl_tendsto`, `investmentLimit_state_eq`,
  `investmentLimit_infinite_integral_eq_zero`, `investmentLimit_isGlobalMin_integrand`,
  `investmentLimit_isGlobalMin_integral`, `investmentLimit_isGlobalMin_lintegral`.
* `generalPontryaginMin`, `generalPontryaginMax` (with `_def`, `_apply`, `_one`, `_zero` lemmas).
* `halkin1State_solves`, `halkin1State_eq`, `halkin1State_monotoneOn`, `halkin1State_mem_Icc`,
  `halkin1State_exists_tendsto`, `halkin1Obj_eq_limit`, `halkin1_isGlobalMax_of_tendsto_one`,
  `halkin1_opt_isGlobalMax`, `halkin1Pontryagin`, `halkin1_max_condition_eq_neg_one`,
  `halkin1_not_tendsto_zero`.
* `halkin2State_eq`, `halkin2_zero_integral`, `halkin2_nonzero_tendsto_atBot`,
  `halkin2_zero_unique_globalMax`, `halkin2Adjoint_eq`, `halkin2Adjoint_tendsto_zero`,
  `halkin2_abnormal_of_max_condition`.
* `halfLineNeedle`, `halfLineNeedle_isLocallyPiecewiseContinuousHalfLine`, `blowUp_zero_solves`,
  `blowUp_no_global_solution_of_needle`.

## Source correspondence

* `3-1-Vorbereitungen.tex` (`BeispielInvestmentUH`, lines 15–34): `investmentSwitchTime`,
  `investmentOptControl`, `investmentOptState`, `investmentObj`, `investmentOpt_admissible`,
  `investmentOpt_isGlobalMax`, `investmentOpt_obj_eq`, `investmentOpt_obj_tendsto_atTop`,
  `investmentOptState_tendsto`, `investmentOptControl_tendsto`, `investmentLimit_state_eq`,
  `investmentLimit_infinite_integral_eq_zero`, `investmentLimit_isGlobalMin_integral`,
  `investmentLimit_isGlobalMin_lintegral`.
* `3-1-Vorbereitungen.tex` (lines 39–48, 89): `generalPontryaginMin`, `generalPontryaginMax`.
* `3-1-Vorbereitungen.tex` (Halkin Example 1, lines 55–74): `halkin1State_solves`,
  `halkin1State_eq`, `halkin1State_monotoneOn`, `halkin1State_mem_Icc`,
  `halkin1State_exists_tendsto`, `halkin1Obj_eq_limit`, `halkin1_isGlobalMax_of_tendsto_one`,
  `halkin1_opt_isGlobalMax`, `halkin1Pontryagin`, `halkin1_max_condition_eq_neg_one`,
  `halkin1_not_tendsto_zero`.
* `3-1-Vorbereitungen.tex` (Halkin Example 2, lines 76–104): `halkin2State_eq`,
  `halkin2_zero_integral`, `halkin2_nonzero_tendsto_atBot`, `halkin2_zero_unique_globalMax`,
  `halkin2Adjoint_eq`, `halkin2Adjoint_tendsto_zero`, `halkin2_abnormal_of_max_condition`.
* `3-1-Vorbereitungen.tex` (needle variation and blow-up, lines 109–122): `halfLineNeedle`,
  `blowUp_zero_solves`, `blowUp_no_global_solution_of_needle`.

## Formalization notes

Because Lean's Bochner integral on `ℝ` totalizes non-integrable functions to `0`,
`investmentLimit_isGlobalMin_integral` carries an explicit `IntegrableOn` hypothesis on the
competing discounted integrand, while `investmentLimit_isGlobalMin_lintegral` states the
unconditional `ENNReal` (`∫⁻`) lower bound.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2503_07134

/-! ### Auxiliary Calculus Helpers -/

private lemma intervalIntegral_deriv_eq_sub_pc1 {y : ℝ → ℝ} {a b u v : ℝ}
    (hy : TauCeti.IsPiecewiseC1On y a b) (hab : a ≤ b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ s in u..v, deriv y s = y v - y u := by
  wlog huv : u ≤ v generalizing u v
  · rw [intervalIntegral.integral_symm, this hv hu (le_of_not_ge huv), neg_sub]
  obtain ⟨p, _, hC1⟩ := hy.exists_breakpoints
  rw [uIcc_of_le hab] at hC1
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := p) (s := Icc a b)
    (Q := fun c d ↦ ∫ s in c..d, deriv y s = y d - y c)
    (fun c d hcd hsub hdisj ↦ ?_) (fun c m d hcm hmd hsub h1 h2 ↦ ?_) huv (Icc_subset_Icc hu.1 hv.2)
  · have hC1_cd := hC1 c d hsub hdisj
    have hdiff : ∀ s ∈ uIoo c d, DifferentiableAt ℝ y s := fun s hs ↦ by
      rw [uIoo_of_le hcd] at hs
      exact (hC1_cd.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2)
    have hint := hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr hcd))
      (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr hcd)))
    exact intervalIntegral.integral_deriv_eq_sub_uIoo (uIcc_of_le hcd ▸ hC1_cd.continuousOn)
      hdiff hint
  · have h1i := hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr (hcm.trans hmd)))
      (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩))
    have h2i := hy.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)
      (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr (hcm.trans hmd))))
    rw [← intervalIntegral.integral_add_adjacent_intervals h1i h2i, h1, h2]; ring

private lemma intervalIntegral_pwDeriv_eq_sub_pc1 {y : ℝ → ℝ} {a b u v : ℝ}
    (hy : TauCeti.IsPiecewiseC1On y a b) (hab : a ≤ b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ s in u..v, pwDeriv y b s = y v - y u := by
  rw [← intervalIntegral_deriv_eq_sub_pc1 hy hab hu hv]
  obtain ⟨S, _, hS⟩ := exists_finset_pwDeriv_eq_deriv hy hab
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ s ∂volume, s ∉ ((S : Set ℝ) ∪ {a, b}) := compl_mem_ae_iff.mpr (by
    simpa using (S.finite_toSet.union (Set.toFinite {a, b})).measure_zero volume)
  filter_upwards [hae] with s hs_not hs_mem
  have hs_Icc : s ∈ Icc a b :=
    (uIcc_of_le hab ▸ uIcc_subset_uIcc (uIcc_of_le hab ▸ hu) (uIcc_of_le hab ▸ hv))
      (uIoc_subset_uIcc hs_mem)
  exact (hS s ⟨⟨hs_Icc.1.lt_of_ne' (fun h ↦ hs_not (Or.inr (Or.inl h))),
    hs_Icc.2.lt_of_ne (fun h ↦ hs_not (Or.inr (Or.inr h)))⟩, fun h ↦ hs_not (Or.inl h)⟩).2

private lemma integral_exp_linear (a b c : ℝ) (hc : c ≠ 0) :
    ∫ t in a..b, Real.exp (c * t) = (Real.exp (c * b) - Real.exp (c * a)) / c := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ Real.exp (c * s) / c) (Real.exp (c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ c * s) c t := by simpa using (hasDerivAt_id t).const_mul c
    simpa [mul_div_cancel_right₀ _ hc] using h1.exp.div_const c
  have hint : IntervalIntegrable (fun t ↦ Real.exp (c * t)) volume a b :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma linearScalar_unique_on_Icc {a b : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : IsPiecewiseContinuousOn a 0 T) (hb : IsPiecewiseContinuousOn b 0 T)
    {x y : ℝ → ℝ} (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (hxeq : ∀ t ∈ Icc 0 T, x t = x 0 + ∫ s in (0 : ℝ)..t, (a s * x s + b s))
    (hyeq : ∀ t ∈ Icc 0 T, y t = x 0 + ∫ s in (0 : ℝ)..t, (a s * y s + b s)) :
    EqOn x y (Icc 0 T) := by
  let A : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ a s • ContinuousLinearMap.id ℝ ℝ
  have hA : IsPiecewiseContinuousOn A 0 T :=
    ha.smul (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
  obtain ⟨z, _, _, hz_uniq⟩ := existsUnique_continuousOn_linearIntegral hT hA hb
    (continuousOn_const (c := x 0)) (left_mem_Icc.mpr hT)
  have hxz : EqOn x z (Icc 0 T) := hz_uniq x hx fun t ht ↦ by
    have := hxeq t ht
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; linarith
  have hyz : EqOn y z (Icc 0 T) := hz_uniq y hy fun t ht ↦ by
    have := hyeq t ht
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; linarith
  exact fun t ht ↦ (hxz ht).trans (hyz ht).symm

private lemma scalar_exp_integral_solves {u : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hu : IsPiecewiseContinuousOn u 0 T) :
    ∀ t ∈ Icc 0 T, Real.exp (∫ s in (0 : ℝ)..t, u s) =
      1 + ∫ s in (0 : ℝ)..t, u s * Real.exp (∫ r in (0 : ℝ)..s, u r) := by
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u s
  have hU_pc1 : TauCeti.IsPiecewiseC1On U 0 T :=
    intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hu hT
  have hE_pc1 : TauCeti.IsPiecewiseC1On (Real.exp ∘ U) 0 T :=
    (Real.contDiff_exp.contDiffOn (s := univ)).comp_isPiecewiseC1On hU_pc1 (mapsTo_univ _ _)
  obtain ⟨S, hS⟩ := hU_pc1.exists_finset_differentiableAt
  rw [min_eq_left hT, max_eq_right hT] at hS
  obtain ⟨S₂, _, hS₂⟩ := exists_finset_pwDeriv_eq_deriv hU_pc1 hT
  intro t ht
  have hint_deriv := intervalIntegral_deriv_eq_sub_pc1 hE_pc1 hT (left_mem_Icc.mpr hT) ht
  have hE0 : (Real.exp ∘ U) 0 = 1 := by simp [U]
  have hcongr : ∫ s in (0 : ℝ)..t, deriv (Real.exp ∘ U) s =
      ∫ s in (0 : ℝ)..t, u s * Real.exp (U s) := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume, s ∉ ((S : Set ℝ) ∪ (S₂ : Set ℝ) ∪ {0, T}) := compl_mem_ae_iff.mpr (by
      simpa using ((S.finite_toSet.union S₂.finite_toSet).union
        (Set.toFinite {0, T})).measure_zero volume)
    filter_upwards [hae] with s hs_not hs_mem
    rw [uIoc_of_le ht.1] at hs_mem
    have hs_Ioo : s ∈ Ioo 0 T :=
      ⟨hs_mem.1, (hs_mem.2.trans ht.2).lt_of_ne fun h ↦ hs_not (Or.inr (Or.inr h))⟩
    have hU_diff : DifferentiableAt ℝ U s := hS s ⟨hs_Ioo, fun h ↦ hs_not (Or.inl (Or.inl h))⟩
    have hU_deriv : deriv U s = u s :=
      ((hS₂ s ⟨hs_Ioo, fun h ↦ hs_not (Or.inl (Or.inr h))⟩).2).symm.trans
        (pwDeriv_intervalIntegral_eq_of_mem_Ico hu hT (Ioo_subset_Ico_self hs_Ioo))
    have hcomp : HasDerivAt (Real.exp ∘ U) (Real.exp (U s) * u s) s :=
      ((hU_diff.hasDerivAt.congr_deriv hU_deriv).exp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    rw [hcomp.deriv, mul_comm]
  rw [hcongr, hE0] at hint_deriv; dsimp only [Function.comp_apply, U] at hint_deriv; linarith

private lemma halfLine_homog_state_eq {x u : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0)) (hu_loc : IsLocallyPiecewiseContinuousHalfLine u)
    (hx_dyn : ∀ t ≥ 0, x t = 1 + ∫ s in (0 : ℝ)..t, u s * x s) {t : ℝ} (ht : 0 ≤ t) :
    x t = Real.exp (∫ s in (0 : ℝ)..t, u s) := by
  obtain ⟨T, hTt, hu_pc⟩ := hu_loc.exists_isPiecewiseContinuousOn_gt ht
  have hT0 : 0 ≤ T := ht.trans hTt.le
  let y : ℝ → ℝ := fun s ↦ Real.exp (∫ r in (0 : ℝ)..s, u r)
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    have hU := (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hu_pc hT0).continuousOn
    rw [uIcc_of_le hT0] at hU; exact Real.continuous_exp.comp_continuousOn hU
  have hx0 : x 0 = 1 := by simpa using hx_dyn 0 le_rfl
  exact linearScalar_unique_on_Icc (b := fun _ ↦ (0 : ℝ)) hT0 hu_pc
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    (hx_cont.mono Icc_subset_Ici_self) hy_cont
    (fun s hs ↦ by simpa [hx0] using hx_dyn s hs.1)
    (fun s hs ↦ by simpa [hx0, y] using scalar_exp_integral_solves hT0 hu_pc s hs) ⟨ht, hTt.le⟩

/-! ### 1. Discounted Investment Example (`BeispielInvestmentUH`) -/

section InvestmentExample

/-- Switching time `τ_T = T + ln(1 - ρ) / ρ` for the finite-horizon discounted investment problem.
-/
noncomputable def investmentSwitchTime (ρ T : ℝ) : ℝ := T + Real.log (1 - ρ) / ρ

/-- Definitional unfolding of `investmentSwitchTime`. -/
lemma investmentSwitchTime_def (ρ T : ℝ) :
    investmentSwitchTime ρ T = T + Real.log (1 - ρ) / ρ := by rfl

/-- Evaluation of `investmentSwitchTime`. -/
@[simp, grind =]
lemma investmentSwitchTime_apply (ρ T : ℝ) :
    investmentSwitchTime ρ T = T + Real.log (1 - ρ) / ρ := by rfl

/-- Optimal control `u^T_*` (`1` on `[0, τ_T)` and `0` on `[τ_T, T]`). -/
noncomputable def investmentOptControl (ρ T t : ℝ) : ℝ :=
  if t < investmentSwitchTime ρ T then 1 else 0

/-- Definitional unfolding of `investmentOptControl`. -/
lemma investmentOptControl_def (ρ T : ℝ) :
    investmentOptControl ρ T = fun t ↦ if t < investmentSwitchTime ρ T then 1 else 0 := by
  ext t; rfl

/-- Pointwise evaluation of `investmentOptControl`. -/
@[simp, grind =]
lemma investmentOptControl_apply (ρ T t : ℝ) :
    investmentOptControl ρ T t = if t < investmentSwitchTime ρ T then 1 else 0 := by rfl

/-- Optimal state trajectory `x^T_*` (`e^t` on `[0, τ_T)` and `e^{τ_T}` on `[τ_T, T]`). -/
noncomputable def investmentOptState (ρ T t : ℝ) : ℝ :=
  if t < investmentSwitchTime ρ T then Real.exp t else Real.exp (investmentSwitchTime ρ T)

/-- Definitional unfolding of `investmentOptState`. -/
lemma investmentOptState_def (ρ T : ℝ) :
    investmentOptState ρ T = fun t ↦
      if t < investmentSwitchTime ρ T then Real.exp t else Real.exp (investmentSwitchTime ρ T) := by
  ext t; rfl

/-- Pointwise evaluation of `investmentOptState`. -/
@[simp, grind =]
lemma investmentOptState_apply (ρ T t : ℝ) :
    investmentOptState ρ T t =
      if t < investmentSwitchTime ρ T then Real.exp t else Real.exp (investmentSwitchTime ρ T) := by
  rfl

/-- Finite-horizon discounted investment objective `J_T(x, u) = ∫_0^T e^{-ρ t}(1 - u(t))x(t) dt`.
-/
noncomputable def investmentObj (ρ T : ℝ) (x u : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (1 - u t) * x t

/-- Definitional unfolding of `investmentObj`. -/
lemma investmentObj_def (ρ T : ℝ) (x u : ℝ → ℝ) :
    investmentObj ρ T x u = ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (1 - u t) * x t := by rfl

/-- Evaluation of `investmentObj`. -/
@[simp, grind =]
lemma investmentObj_apply (ρ T : ℝ) (x u : ℝ → ℝ) :
    investmentObj ρ T x u = ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (1 - u t) * x t := by rfl

/-- For `ρ ∈ (0, 1)` and `T > -ln(1 - ρ) / ρ`, the switching time satisfies `0 < τ_T < T`. -/
theorem investmentSwitchTime_mem_Ioo {ρ T : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hT : -Real.log (1 - ρ) / ρ < T) : investmentSwitchTime ρ T ∈ Ioo 0 T := by
  have hdiv_neg : Real.log (1 - ρ) / ρ < 0 :=
    div_neg_of_neg_of_pos (Real.log_neg (sub_pos.mpr hρ.2) (by linarith [hρ.1])) hρ.1
  rw [investmentSwitchTime_apply]
  exact ⟨by linarith [neg_div ρ (Real.log (1 - ρ))], by linarith⟩

/-- Any admissible finite-horizon investment state satisfies `x(t) = exp(∫_0^t u(s) ds)` on
`[0, T]`. -/
theorem investment_admissible_state_eq {T : ℝ} (hT : 0 ≤ T) {x u : ℝ → ℝ}
    (hx_pc1 : TauCeti.IsPiecewiseC1On x 0 T) (hu_pc : IsPiecewiseContinuousOn u 0 T)
    (hx0 : x 0 = 1) (hdyn : ∀ t ∈ Ico 0 T, pwDeriv x T t = u t * x t) :
    ∀ t ∈ Icc 0 T, x t = Real.exp (∫ s in (0 : ℝ)..t, u s) := by
  have hx_cont : ContinuousOn x (Icc 0 T) := uIcc_of_le hT ▸ hx_pc1.continuousOn
  have hx_int : ∀ t ∈ Icc 0 T, x t = 1 + ∫ s in (0 : ℝ)..t, (u s * x s + 0) := fun t ht ↦ by
    have hftc := intervalIntegral_pwDeriv_eq_sub_pc1 hx_pc1 hT (left_mem_Icc.mpr hT) ht
    have hcongr : ∫ s in (0 : ℝ)..t, pwDeriv x T s = ∫ s in (0 : ℝ)..t, (u s * x s + 0) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ T by simp [ae_iff, measure_singleton]] with s hsT hs
      rw [uIoc_of_le ht.1] at hs
      rw [hdyn s ⟨hs.1.le, (hs.2.trans ht.2).lt_of_ne hsT⟩, add_zero]
    rw [hcongr, hx0] at hftc; linarith
  let y : ℝ → ℝ := fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, u s)
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    have hU := (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hu_pc hT).continuousOn
    rw [uIcc_of_le hT] at hU; exact Real.continuous_exp.comp_continuousOn hU
  exact linearScalar_unique_on_Icc (b := fun _ ↦ (0 : ℝ)) hT hu_pc
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) hx_cont hy_cont
    (by simpa [hx0] using hx_int)
    (fun t ht ↦ by simpa [hx0, y] using scalar_exp_integral_solves hT hu_pc t ht)

/-- The process `(x^T_*, u^T_*)` is admissible for the finite-horizon discounted investment problem
when `ρ ∈ (0, 1)` and `T > -ln(1 - ρ) / ρ`. -/
theorem investmentOpt_admissible {ρ T : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hT : -Real.log (1 - ρ) / ρ < T) :
    TauCeti.IsPiecewiseC1On (investmentOptState ρ T) 0 T ∧
    IsPiecewiseContinuousOn (investmentOptControl ρ T) 0 T ∧
    investmentOptState ρ T 0 = 1 ∧
    (∀ t ∈ Icc 0 T, investmentOptControl ρ T t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Ico 0 T, pwDeriv (investmentOptState ρ T) T t =
      investmentOptControl ρ T t * investmentOptState ρ T t) := by
  let τ := investmentSwitchTime ρ T
  have hτ : τ ∈ Ioo 0 T := investmentSwitchTime_mem_Ioo hρ hT
  have hu_pc : IsPiecewiseContinuousOn (investmentOptControl ρ T) 0 T := by
    rw [investmentOptControl_def]
    exact (isPiecewiseContinuousOn_of_continuousOn (continuousOn_const (c := (1 : ℝ)))).piecewise_lt
      (isPiecewiseContinuousOn_of_continuousOn (continuousOn_const (c := (0 : ℝ)))) hτ
  have hx_pc1 : TauCeti.IsPiecewiseC1On (investmentOptState ρ T) 0 T := by
    have h1 : TauCeti.IsPiecewiseC1On Real.exp 0 τ :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn Real.contDiff_exp.contDiffOn
    have h2 : TauCeti.IsPiecewiseC1On (fun _ ↦ Real.exp τ) τ T :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
    refine (h1.if_le h2 hτ.1.le hτ.2.le rfl).congr fun t _ ↦ ?_
    dsimp only; rw [investmentOptState_apply]
    change (if t < τ then Real.exp t else Real.exp τ) = if t ≤ τ then Real.exp t else Real.exp τ
    rcases lt_trichotomy t τ with hlt | rfl | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim), ite_eq_left_iff.mpr (fun h ↦ (h hlt.le).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl τ h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hgt.not_gt h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hgt.not_ge h).elim)]
  refine ⟨hx_pc1, hu_pc, ?_, ?_, ?_⟩
  · rw [investmentOptState_apply, ite_eq_left_iff.mpr (fun h ↦ (h hτ.1).elim), Real.exp_zero]
  · intro t _; rw [investmentOptControl_apply]; split_ifs <;> simp
  · intro t ht
    rw [pwDeriv_of_lt ht.2, investmentOptControl_apply, investmentOptState_apply]
    change _ = (if t < τ then 1 else 0) * (if t < τ then Real.exp t else Real.exp τ)
    by_cases hlt : t < τ
    · simp only [hlt, ↓reduceIte, one_mul]
      refine ((Real.hasDerivAt_exp t).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_).derivWithin
        (uniqueDiffWithinAt_Ici t)
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        rw [investmentOptState_apply, ite_eq_left_iff.mpr (fun h ↦ (h (show s < τ from hs)).elim)]
      · rw [investmentOptState_apply, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
    · simp only [hlt, ↓reduceIte, zero_mul]
      refine ((hasDerivWithinAt_const t (Ici t) (Real.exp τ)).congr_of_eventuallyEq
        ?_ ?_).derivWithin (uniqueDiffWithinAt_Ici t)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rw [investmentOptState_apply,
          ite_eq_right_iff.mpr (fun h ↦ (not_lt.mpr ((not_lt.mp hlt).trans hs) h).elim)]
      · rw [investmentOptState_apply, ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim)]

/-- **Global optimality in `BeispielInvestmentUH`**: for `ρ ∈ (0, 1)` and `T > -ln(1 - ρ) / ρ`,
`(x^T_*, u^T_*)` globally maximizes `J_T(x, u)` over all admissible processes on `[0, T]`. -/
theorem investmentOpt_isGlobalMax {ρ T : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hT : -Real.log (1 - ρ) / ρ < T) {x u : ℝ → ℝ}
    (hx_pc1 : TauCeti.IsPiecewiseC1On x 0 T) (hu_pc : IsPiecewiseContinuousOn u 0 T)
    (hx0 : x 0 = 1) (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ Icc (0 : ℝ) 1)
    (hdyn : ∀ t ∈ Ico 0 T, pwDeriv x T t = u t * x t) :
    investmentObj ρ T x u ≤
      investmentObj ρ T (investmentOptState ρ T) (investmentOptControl ρ T) := by
  let τ := investmentSwitchTime ρ T
  have hτ : τ ∈ Ioo 0 T := investmentSwitchTime_mem_Ioo hρ hT
  have hT_pos : 0 < T := hτ.1.trans hτ.2
  have hρ_ne : ρ ≠ 0 := hρ.1.ne'
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hT_exp : Real.exp (-ρ * T) = (1 - ρ) * Real.exp (-ρ * τ) := by
    have hlog_eq : -ρ * τ = -ρ * T - Real.log (1 - ρ) := by
      dsimp only [τ]; rw [investmentSwitchTime_apply]; field_simp [hρ_ne]; ring
    have h1 : Real.exp (-ρ * τ) = Real.exp (-ρ * T) / (1 - ρ) := by
      rw [hlog_eq, Real.exp_sub, Real.exp_log h1ρ_pos]
    rw [h1, mul_div_cancel₀ _ h1ρ_pos.ne']
  have hopt_adm := investmentOpt_admissible hρ hT
  have hx_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ x t := fun t ht ↦ by
    rw [investment_admissible_state_eq hT_pos.le hx_pc1 hu_pc hx0 hdyn t ht]
    exact (Real.exp_pos _).le
  let p : ℝ → ℝ := fun t ↦
    if t ≤ τ then Real.exp (-ρ * τ) * Real.exp (τ - t)
    else (Real.exp (-ρ * t) - Real.exp (-ρ * T)) / ρ
  have hp_at_τ : (Real.exp (-ρ * τ) - Real.exp (-ρ * T)) / ρ = Real.exp (-ρ * τ) := by
    rw [hT_exp]; field_simp [hρ_ne]; ring
  have hp_pc1 : TauCeti.IsPiecewiseC1On p 0 T := by
    have h1 : TauCeti.IsPiecewiseC1On (fun t ↦ Real.exp (-ρ * τ) * Real.exp (τ - t)) 0 τ :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.sub contDiff_id))).contDiffOn
    have h2 : TauCeti.IsPiecewiseC1On (fun t ↦ (Real.exp (-ρ * t) - Real.exp (-ρ * T)) / ρ) τ T :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn
        (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
          contDiff_const).div_const ρ).contDiffOn
    exact h1.if_le h2 hτ.1.le hτ.2.le (by rw [sub_self, Real.exp_zero, mul_one, hp_at_τ])
  have hp_T : p T = 0 := by simp [p, hτ.2.not_ge]
  have hp_ge_exp : ∀ t ∈ Ioo 0 τ, Real.exp (-ρ * t) ≤ p t := fun t ht ↦ by
    simp only [p, ht.2.le, ↓reduceIte, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [ht.2, hρ.2])
  have hp_le_exp : ∀ t ∈ Ioo τ T, p t ≤ Real.exp (-ρ * t) := fun t ht ↦ by
    simp only [p, ht.1.not_ge, ↓reduceIte, div_le_iff₀ hρ.1]
    have hle : Real.exp (-ρ * t) ≤ Real.exp (-ρ * τ) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1, hρ.1])
    nlinarith [hT_exp, h1ρ_pos]
  let y : ℝ → ℝ := fun t ↦ x t - investmentOptState ρ T t
  have hy_pc1 : TauCeti.IsPiecewiseC1On y 0 T := hx_pc1.sub hopt_adm.1
  let py : ℝ → ℝ := fun t ↦ p t * y t
  have hpy_pc1 : TauCeti.IsPiecewiseC1On py 0 T := by
    obtain ⟨S₁, hS₁, hC₁⟩ := hp_pc1.exists_breakpoints
    obtain ⟨S₂, hS₂, hC₂⟩ := hy_pc1.exists_breakpoints
    refine TauCeti.IsPiecewiseC1On.of_breakpoints (hp_pc1.continuousOn.mul hy_pc1.continuousOn)
      (S₁ ∪ S₂) (by simpa using union_subset hS₁ hS₂) fun c d hcd hdisj ↦ ?_
    exact (hC₁ c d hcd (hdisj.mono_left (by simp))).mul (hC₂ c d hcd (hdisj.mono_left (by simp)))
  have hftc_py : ∫ t in (0 : ℝ)..T, deriv py t = 0 := by
    rw [intervalIntegral_deriv_eq_sub_pc1 hpy_pc1 hT_pos.le (left_mem_Icc.mpr hT_pos.le)
      (right_mem_Icc.mpr hT_pos.le)]
    dsimp only [py, y]; rw [hp_T, hx0, hopt_adm.2.2.1]; ring
  let f : ℝ → ℝ := fun t ↦ Real.exp (-ρ * t) * (1 - u t) * x t
  let fopt : ℝ → ℝ := fun t ↦
    Real.exp (-ρ * t) * (1 - investmentOptControl ρ T t) * investmentOptState ρ T t
  have hf_int : IntervalIntegrable f volume 0 T :=
    (((isPiecewiseContinuousOn_of_continuousOn
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)).smul
      ((isPiecewiseContinuousOn_of_continuousOn (continuousOn_const (c := (1 : ℝ)))).sub
        hu_pc)).smul
      (isPiecewiseContinuousOn_of_continuousOn
        (uIcc_of_le hT_pos.le ▸ hx_pc1.continuousOn))).intervalIntegrable hT_pos.le
  have hfopt_int : IntervalIntegrable fopt volume 0 T :=
    (((isPiecewiseContinuousOn_of_continuousOn
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)).smul
      ((isPiecewiseContinuousOn_of_continuousOn (continuousOn_const (c := (1 : ℝ)))).sub
        hopt_adm.2.1)).smul
      (isPiecewiseContinuousOn_of_continuousOn
        (uIcc_of_le hT_pos.le ▸ hopt_adm.1.continuousOn))).intervalIntegrable hT_pos.le
  have hpy_int : IntervalIntegrable (deriv py) volume 0 T := hpy_pc1.intervalIntegrable_deriv
  obtain ⟨Sx, _, hSx⟩ := exists_finset_pwDeriv_eq_deriv hx_pc1 hT_pos.le
  obtain ⟨Sopt, _, hSopt⟩ := exists_finset_pwDeriv_eq_deriv hopt_adm.1 hT_pos.le
  have hineq : ∀ᵐ t ∂volume, t ∈ Icc 0 T → f t - fopt t + deriv py t ≤ 0 := by
    have hae : ∀ᵐ t ∂volume, t ∉ ((Sx : Set ℝ) ∪ (Sopt : Set ℝ) ∪ {0, τ, T}) :=
      compl_mem_ae_iff.mpr (by
        simpa using ((Sx.finite_toSet.union Sopt.finite_toSet).union
          (Set.toFinite {0, τ, T})).measure_zero volume)
    filter_upwards [hae] with t ht_not ht_Icc
    have ht0 : 0 < t := ht_Icc.1.lt_of_ne' fun h ↦ ht_not (Or.inr (Or.inl h))
    have htT : t < T := ht_Icc.2.lt_of_ne fun h ↦ ht_not (Or.inr (Or.inr (Or.inr h)))
    have htτ : t ≠ τ := fun h ↦ ht_not (Or.inr (Or.inr (Or.inl h)))
    have hx_d := hSx t ⟨⟨ht0, htT⟩, fun h ↦ ht_not (Or.inl (Or.inl h))⟩
    have hopt_d := hSopt t ⟨⟨ht0, htT⟩, fun h ↦ ht_not (Or.inl (Or.inr h))⟩
    have hx_hd : HasDerivAt x (u t * x t) t :=
      hx_d.1.hasDerivAt.congr_deriv (hx_d.2.symm.trans (hdyn t ⟨ht0.le, htT⟩))
    have hopt_hd : HasDerivAt (investmentOptState ρ T)
        (investmentOptControl ρ T t * investmentOptState ρ T t) t :=
      hopt_d.1.hasDerivAt.congr_deriv (hopt_d.2.symm.trans (hopt_adm.2.2.2.2 t ⟨ht0.le, htT⟩))
    have hy_hd : HasDerivAt y
        (u t * x t - investmentOptControl ρ T t * investmentOptState ρ T t) t :=
      (hx_hd.sub hopt_hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    rcases lt_or_gt_of_ne htτ with hlt | hgt
    · have hp_hd : HasDerivAt p (-p t) t := by
        have hsub : HasDerivAt (fun s ↦ τ - s) (-1) t :=
          ((hasDerivAt_const t τ).sub (hasDerivAt_id t)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
        refine ((hsub.exp.const_mul (Real.exp (-ρ * τ))).congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Iio_mem_nhds hlt] with s hs; simp [p, hs.le]
        · dsimp only [p]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt.le).elim)]; ring
      have hpy_hd : HasDerivAt py ((-p t) * y t +
          p t * (u t * x t - investmentOptControl ρ T t * investmentOptState ρ T t)) t :=
        (hp_hd.mul hy_hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hpy_hd.deriv]
      have hu_opt : investmentOptControl ρ T t = 1 := by
        rw [investmentOptControl_apply, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]
      dsimp only [f, fopt, y]; rw [hu_opt]
      nlinarith [hp_ge_exp t ⟨ht0, hlt⟩,
        mul_nonneg (sub_nonneg.mpr (hu_mem t ht_Icc).2) (hx_nonneg t ht_Icc)]
    · have hp_hd : HasDerivAt p (-Real.exp (-ρ * t)) t := by
        have hmul : HasDerivAt (fun s ↦ -ρ * s) (-ρ) t := by
          simpa using (hasDerivAt_id t).const_mul (-ρ)
        have hbase : HasDerivAt (fun s ↦ (Real.exp (-ρ * s) - Real.exp (-ρ * T)) / ρ)
            ((Real.exp (-ρ * t) * (-ρ) - 0) / ρ) t :=
          (hmul.exp.sub (hasDerivAt_const t (Real.exp (-ρ * T)))).div_const ρ
        refine (hbase.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [p, hs.not_ge]
        · field_simp [hρ_ne]; ring
      have hpy_hd : HasDerivAt py ((-Real.exp (-ρ * t)) * y t +
          p t * (u t * x t - investmentOptControl ρ T t * investmentOptState ρ T t)) t :=
        (hp_hd.mul hy_hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [hpy_hd.deriv]
      have hu_opt : investmentOptControl ρ T t = 0 := by
        rw [investmentOptControl_apply, ite_eq_right_iff.mpr (fun h ↦ (h.not_gt hgt).elim)]
      dsimp only [f, fopt, y]; rw [hu_opt]
      nlinarith [hp_le_exp t ⟨hgt, htT⟩, mul_nonneg (hu_mem t ht_Icc).1 (hx_nonneg t ht_Icc)]
  have hmono := intervalIntegral.integral_mono_ae_restrict hT_pos.le
    ((hf_int.sub hfopt_int).add hpy_int) (intervalIntegrable_const (c := (0 : ℝ)))
    ((ae_restrict_iff' measurableSet_Icc).mpr hineq)
  rw [intervalIntegral.integral_add (hf_int.sub hfopt_int) hpy_int,
    intervalIntegral.integral_sub hf_int hfopt_int, hftc_py, add_zero,
    intervalIntegral.integral_zero] at hmono
  rw [investmentObj_apply, investmentObj_apply]; linarith

/-- Closed-form optimal value for `BeispielInvestmentUH`: `J_T(x^T_*, u^T_*) = e^{(1 - ρ) τ_T}`. -/
theorem investmentOpt_obj_eq {ρ T : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hT : -Real.log (1 - ρ) / ρ < T) :
    investmentObj ρ T (investmentOptState ρ T) (investmentOptControl ρ T) =
      Real.exp ((1 - ρ) * investmentSwitchTime ρ T) := by
  let τ := investmentSwitchTime ρ T
  have hτ : τ ∈ Ioo 0 T := investmentSwitchTime_mem_Ioo hρ hT
  have hρ_ne : ρ ≠ 0 := hρ.1.ne'
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ.2
  let g : ℝ → ℝ := fun t ↦
    Real.exp (-ρ * t) * (1 - investmentOptControl ρ T t) * investmentOptState ρ T t
  have hopt_adm := investmentOpt_admissible hρ hT
  have hg_int : IntervalIntegrable g volume 0 T :=
    (((isPiecewiseContinuousOn_of_continuousOn
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)).smul
      ((isPiecewiseContinuousOn_of_continuousOn (continuousOn_const (c := (1 : ℝ)))).sub
        hopt_adm.2.1)).smul
      (isPiecewiseContinuousOn_of_continuousOn
        (uIcc_of_le (hτ.1.trans hτ.2).le ▸ hopt_adm.1.continuousOn))).intervalIntegrable
      (hτ.1.trans hτ.2).le
  have hg1 := hg_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
    (mem_uIcc.mpr (.inl (Ioo_subset_Icc_self hτ))))
  have hg2 := hg_int.mono_set (uIcc_subset_uIcc
    (mem_uIcc.mpr (.inl (Ioo_subset_Icc_self hτ))) right_mem_uIcc)
  rw [investmentObj_apply, ← intervalIntegral.integral_add_adjacent_intervals hg1 hg2]
  have hint1 : ∫ t in (0 : ℝ)..τ, g t = 0 := by
    rw [show ∫ t in (0 : ℝ)..τ, g t = ∫ _ in (0 : ℝ)..τ, (0 : ℝ) from ?_,
      intervalIntegral.integral_zero]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ τ by simp [ae_iff, measure_singleton]] with t htτ ht
    rw [uIoc_of_le hτ.1.le] at ht
    dsimp only [g]
    rw [investmentOptControl_apply, ite_eq_left_iff.mpr (fun h ↦ (h (ht.2.lt_of_ne htτ)).elim)]
    ring
  have hint2 : ∫ t in τ..T, g t = Real.exp τ * ((Real.exp (-ρ * τ) - Real.exp (-ρ * T)) / ρ) := by
    have hcongr : ∫ t in τ..T, g t = ∫ t in τ..T, Real.exp τ * Real.exp (-ρ * t) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [uIoc_of_le hτ.2.le] at ht
      have hge : ¬ t < τ := not_lt.mpr ht.1.le
      dsimp only [g]; rw [investmentOptControl_apply, investmentOptState_apply,
        ite_eq_right_iff.mpr (fun h ↦ (hge h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hge h).elim)]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_exp_linear τ T (-ρ) (neg_ne_zero.mpr hρ_ne)]; ring
  rw [hint1, zero_add, hint2]
  have hlog_eq : -ρ * τ = -ρ * T - Real.log (1 - ρ) := by
    dsimp only [τ]; rw [investmentSwitchTime_apply]; field_simp [hρ_ne]; ring
  have hT_eq : Real.exp (-ρ * T) = (1 - ρ) * Real.exp (-ρ * τ) := by
    have h1 : Real.exp (-ρ * τ) = Real.exp (-ρ * T) / (1 - ρ) := by
      rw [hlog_eq, Real.exp_sub, Real.exp_log h1ρ_pos]
    rw [h1, mul_div_cancel₀ _ h1ρ_pos.ne']
  rw [hT_eq, show (Real.exp (-ρ * τ) - (1 - ρ) * Real.exp (-ρ * τ)) / ρ = Real.exp (-ρ * τ) by
    field_simp [hρ_ne]; ring, ← Real.exp_add]
  congr 1; ring

/-- The optimal finite-horizon value of `BeispielInvestmentUH` diverges to `+∞` as `T → ∞`. -/
theorem investmentOpt_obj_tendsto_atTop {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun T ↦ investmentObj ρ T (investmentOptState ρ T) (investmentOptControl ρ T))
      atTop atTop := by
  rw [tendsto_congr' (eventually_gt_atTop (-Real.log (1 - ρ) / ρ) |>.mono
    fun _ hT ↦ investmentOpt_obj_eq hρ hT)]
  exact Real.tendsto_exp_atTop.comp
    ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (sub_pos.mpr hρ.2))

/-- Pointwise convergence of the optimal finite-horizon state `x^T_*(t) → e^t` as `T → ∞`. -/
theorem investmentOptState_tendsto (ρ t : ℝ) :
    Tendsto (fun T ↦ investmentOptState ρ T t) atTop (𝓝 (Real.exp t)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (t - Real.log (1 - ρ) / ρ)] with T hT
  have hlt : t < investmentSwitchTime ρ T := by rw [investmentSwitchTime_apply]; linarith
  rw [investmentOptState_apply, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]

/-- Pointwise convergence of the optimal finite-horizon control `u^T_*(t) → 1` as `T → ∞`. -/
theorem investmentOptControl_tendsto (ρ t : ℝ) :
    Tendsto (fun T ↦ investmentOptControl ρ T t) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (t - Real.log (1 - ρ) / ρ)] with T hT
  have hlt : t < investmentSwitchTime ρ T := by rw [investmentSwitchTime_apply]; linarith
  rw [investmentOptControl_apply, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim)]

/-- The pointwise limit `(x_*(t) = e^t, u_*(t) = 1)` satisfies the half-line investment state
equation on `[0, ∞)`. -/
theorem investmentLimit_state_eq (t : ℝ) :
    Real.exp t = 1 + ∫ s in (0 : ℝ)..t, (1 : ℝ) * Real.exp s := by
  have h := integral_exp_linear 0 t 1 one_ne_zero
  simp only [one_mul, mul_zero, Real.exp_zero, div_one] at h ⊢; linarith

/-- The pointwise limit `(x_*(t) = e^t, u_*(t) = 1)` has infinite-horizon objective value `0`. -/
theorem investmentLimit_infinite_integral_eq_zero (ρ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (1 - (1 : ℝ)) * Real.exp t = 0 := by simp

/-- Pointwise nonnegativity of the discounted investment integrand for any admissible half-line
process `(x, u)` with `x ≥ 0` and `u ∈ [0, 1]`. -/
theorem investmentLimit_isGlobalMin_integrand (ρ : ℝ) {x u : ℝ → ℝ}
    (hx : ∀ t ≥ 0, 0 ≤ x t) (hu : ∀ t ≥ 0, u t ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.exp (-ρ * t) * (1 - u t) * x t :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hu t ht).2)) (hx t ht)

/-- **Global minimum property of the limit pair (integrable Bochner case)**: for every
admissible half-line process `(x, u)` solving `x(t) = 1 + ∫_0^t u(s) x(s) ds` with `u ∈ [0, 1]`
locally piecewise continuous on `[0, ∞)` whose discounted cost integrand is integrable on `(0, ∞)`,
the infinite-horizon objective is bounded below by the value `0` of `(e^t, 1)`. -/
theorem investmentLimit_isGlobalMin_integral (ρ : ℝ) {x u : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Ici 0)) (hu_loc : IsLocallyPiecewiseContinuousHalfLine u)
    (hx_dyn : ∀ t ≥ 0, x t = 1 + ∫ s in (0 : ℝ)..t, u s * x s)
    (hu_mem : ∀ t ≥ 0, u t ∈ Icc (0 : ℝ) 1)
    (_h_int : IntegrableOn (fun t ↦ Real.exp (-ρ * t) * (1 - u t) * x t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (1 - (1 : ℝ)) * Real.exp t ≤
      ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (1 - u t) * x t := by
  rw [investmentLimit_infinite_integral_eq_zero]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  refine investmentLimit_isGlobalMin_integrand ρ (fun s hs ↦ ?_) hu_mem ht.le
  rw [halfLine_homog_state_eq hx_cont hu_loc hx_dyn hs]; exact (Real.exp_pos _).le

/-- **Extended (`ENNReal`) global minimum property of the limit pair**: without any
integrability assumption on competing admissible half-line processes `(x, u)`, the Lebesgue
integral `∫⁻` of the nonnegative discounted integrand is bounded below by `0`. -/
theorem investmentLimit_isGlobalMin_lintegral (ρ : ℝ) {x u : ℝ → ℝ}
    (_hx_cont : ContinuousOn x (Ici 0)) (_hu_loc : IsLocallyPiecewiseContinuousHalfLine u)
    (_hx_dyn : ∀ t ≥ 0, x t = 1 + ∫ s in (0 : ℝ)..t, u s * x s)
    (_hu_mem : ∀ t ≥ 0, u t ∈ Icc (0 : ℝ) 1) :
    (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-ρ * t) * (1 - (1 : ℝ)) * Real.exp t)) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * t) * (1 - u t) * x t) := by
  simp

end InvestmentExample

/-! ### 2. General Multiplier Pontryagin Functions -/

section GeneralPontryagin

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- General multiplier Pontryagin function for minimization problems:
`H(t, x, u, p, λ₀) = ⟪p, φ(t, x, u)⟫_ℝ - λ₀ * f(t, x, u)`.
Setting `lam₀ = 1` recovers the normal case, and `lam₀ = 0` gives the abnormal case. -/
def generalPontryaginMin (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ)
    (t : ℝ) (x : E) (u : U) (p : E) (lam₀ : ℝ) : ℝ := ⟪p, φ t x u⟫_ℝ - lam₀ * f t x u

/-- Definitional unfolding of `generalPontryaginMin`. -/
lemma generalPontryaginMin_def (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ) :
    generalPontryaginMin φ f = fun t x u p lam₀ ↦ ⟪p, φ t x u⟫_ℝ - lam₀ * f t x u := by
  ext t x u p lam₀; rfl

/-- Pointwise evaluation of `generalPontryaginMin`. -/
@[simp, grind =]
lemma generalPontryaginMin_apply (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ)
    (t : ℝ) (x : E) (u : U) (p : E) (lam₀ : ℝ) :
    generalPontryaginMin φ f t x u p lam₀ = ⟪p, φ t x u⟫_ℝ - lam₀ * f t x u := by rfl

/-- Normal case (`λ₀ = 1`) of `generalPontryaginMin`. -/
lemma generalPontryaginMin_one (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ)
    (t : ℝ) (x : E) (u : U) (p : E) :
    generalPontryaginMin φ f t x u p 1 = ⟪p, φ t x u⟫_ℝ - f t x u := by
  simp [generalPontryaginMin_apply]

/-- Abnormal case (`λ₀ = 0`) of `generalPontryaginMin`. -/
lemma generalPontryaginMin_zero (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ)
    (t : ℝ) (x : E) (u : U) (p : E) :
    generalPontryaginMin φ f t x u p 0 = ⟪p, φ t x u⟫_ℝ := by simp [generalPontryaginMin_apply]

/-- General multiplier Pontryagin function for maximization problems:
`H(t, x, u, p, λ₀) = ⟪p, φ(t, x, u)⟫_ℝ + λ₀ * f(t, x, u)`.
Setting `lam₀ = 1` recovers the normal case, and `lam₀ = 0` gives the abnormal case. -/
def generalPontryaginMax (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ)
    (t : ℝ) (x : E) (u : U) (p : E) (lam₀ : ℝ) : ℝ := ⟪p, φ t x u⟫_ℝ + lam₀ * f t x u

/-- Definitional unfolding of `generalPontryaginMax`. -/
lemma generalPontryaginMax_def (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ) :
    generalPontryaginMax φ f = fun t x u p lam₀ ↦ ⟪p, φ t x u⟫_ℝ + lam₀ * f t x u := by
  ext t x u p lam₀; rfl

/-- Pointwise evaluation of `generalPontryaginMax`. -/
@[simp, grind =]
lemma generalPontryaginMax_apply (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ)
    (t : ℝ) (x : E) (u : U) (p : E) (lam₀ : ℝ) :
    generalPontryaginMax φ f t x u p lam₀ = ⟪p, φ t x u⟫_ℝ + lam₀ * f t x u := by rfl

/-- Normal case (`λ₀ = 1`) of `generalPontryaginMax`. -/
lemma generalPontryaginMax_one (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ)
    (t : ℝ) (x : E) (u : U) (p : E) :
    generalPontryaginMax φ f t x u p 1 = ⟪p, φ t x u⟫_ℝ + f t x u := by
  simp [generalPontryaginMax_apply]

/-- Abnormal case (`λ₀ = 0`) of `generalPontryaginMax`. -/
lemma generalPontryaginMax_zero (φ : ℝ → E → U → E) (f : ℝ → E → U → ℝ)
    (t : ℝ) (x : E) (u : U) (p : E) :
    generalPontryaginMax φ f t x u p 0 = ⟪p, φ t x u⟫_ℝ := by simp [generalPontryaginMax_apply]

end GeneralPontryagin

/-! ### 3. Halkin Example 1: Failure of Transversality at Infinity -/

section HalkinExample1

/-- Separation-of-variables solution for Halkin Example 1:
`x(t) = 1 - exp(-∫_0^t u(s) ds)` solves `x(t) = ∫_0^t u(s) (1 - x(s)) ds` for all `t ≥ 0`. -/
theorem halkin1State_solves {u : ℝ → ℝ} (hu : IsLocallyPiecewiseContinuousHalfLine u) :
    ∀ t ≥ 0, (1 - Real.exp (-(∫ s in (0 : ℝ)..t, u s))) =
      ∫ s in (0 : ℝ)..t, u s * (1 - (1 - Real.exp (-(∫ r in (0 : ℝ)..s, u r)))) := by
  intro t ht
  obtain ⟨T, hTt, hu_pc⟩ := hu.exists_isPiecewiseContinuousOn_gt ht
  have hsol := scalar_exp_integral_solves (ht.trans hTt.le) hu_pc.neg t ⟨ht, hTt.le⟩
  have hcongr1 : ∫ s in (0 : ℝ)..t, -u s = -(∫ s in (0 : ℝ)..t, u s) :=
    intervalIntegral.integral_neg
  have hcongr2 : ∫ s in (0 : ℝ)..t, (-u s) * Real.exp (∫ r in (0 : ℝ)..s, -u r) =
      -(∫ s in (0 : ℝ)..t, u s * Real.exp (-(∫ r in (0 : ℝ)..s, u r))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun s _ ↦ by simp [intervalIntegral.integral_neg]
  rw [hcongr1, hcongr2] at hsol
  rw [show ∫ s in (0 : ℝ)..t, u s * (1 - (1 - Real.exp (-(∫ r in (0 : ℝ)..s, u r)))) =
    ∫ s in (0 : ℝ)..t, u s * Real.exp (-(∫ r in (0 : ℝ)..s, u r)) from
    intervalIntegral.integral_congr fun _ _ ↦ by ring]
  linarith

/-- **Uniqueness and closed form for Halkin Example 1**: any continuous solution `x` on `[0, ∞)` of
`x(t) = ∫_0^t u(s)(1 - x(s)) ds` for locally piecewise-continuous `u` equals
`x(t) = 1 - exp(-∫_0^t u(s) ds)` on `[0, ∞)`. -/
theorem halkin1State_eq {x u : ℝ → ℝ} (hx : ContinuousOn x (Ici 0))
    (hu : IsLocallyPiecewiseContinuousHalfLine u)
    (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, u s * (1 - x s)) :
    ∀ t ≥ 0, x t = 1 - Real.exp (-(∫ s in (0 : ℝ)..t, u s)) := by
  intro t ht
  obtain ⟨T, hTt, hu_pc⟩ := hu.exists_isPiecewiseContinuousOn_gt ht
  have hT0 : 0 ≤ T := ht.trans hTt.le
  let y : ℝ → ℝ := fun s ↦ 1 - Real.exp (-(∫ r in (0 : ℝ)..s, u r))
  have hy_cont : ContinuousOn y (Icc 0 T) := by
    have hU := (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hu_pc hT0).continuousOn
    rw [uIcc_of_le hT0] at hU
    exact continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hU.neg)
  have hx0 : x 0 = 0 := by simpa using hdyn 0 le_rfl
  exact linearScalar_unique_on_Icc hT0 hu_pc.neg hu_pc (hx.mono Icc_subset_Ici_self) hy_cont
    (fun s hs ↦ by
      rw [hx0, zero_add, hdyn s hs.1]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring)
    (fun s hs ↦ by
      rw [hx0, zero_add, show y s = 1 - Real.exp (-(∫ r in (0 : ℝ)..s, u r)) from rfl,
        halkin1State_solves hu s hs.1]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [y]; ring) ⟨ht, hTt.le⟩

/-- Monotonicity of the Halkin Example 1 state trajectory on `[0, ∞)` when `u ≥ 0`. -/
theorem halkin1State_monotoneOn {x u : ℝ → ℝ} (hx : ContinuousOn x (Ici 0))
    (hu : IsLocallyPiecewiseContinuousHalfLine u) (hu_nn : ∀ t ≥ 0, 0 ≤ u t)
    (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, u s * (1 - x s)) : MonotoneOn x (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [halkin1State_eq hx hu hdyn t₁ ht₁, halkin1State_eq hx hu hdyn t₂ ht₂]
  have hint_le : ∫ s in (0 : ℝ)..t₁, u s ≤ ∫ s in (0 : ℝ)..t₂, u s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hu.intervalIntegrable le_rfl ht₁) (hu.intervalIntegrable ht₁ ht₂)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hle fun s hs ↦
      hu_nn s (ht₁.trans hs.1)]
  linarith [Real.exp_le_exp.mpr (neg_le_neg hint_le)]

/-- Range bound `x(t) ∈ [0, 1]` on `[0, ∞)` for Halkin Example 1. -/
theorem halkin1State_mem_Icc {x u : ℝ → ℝ} (hx : ContinuousOn x (Ici 0))
    (hu : IsLocallyPiecewiseContinuousHalfLine u) (hu_nn : ∀ t ≥ 0, 0 ≤ u t)
    (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, u s * (1 - x s)) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Icc (0 : ℝ) 1 := by
  rw [halkin1State_eq hx hu hdyn t ht]
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, u s :=
    intervalIntegral.integral_nonneg ht fun s hs ↦ hu_nn s hs.1
  exact ⟨by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hint_nn)],
    by linarith [Real.exp_pos (-(∫ s in (0 : ℝ)..t, u s))]⟩

/-- Every admissible state trajectory in Halkin Example 1 has a finite limit `L ∈ [0, 1]` as
`t → ∞`. -/
theorem halkin1State_exists_tendsto {x u : ℝ → ℝ} (hx : ContinuousOn x (Ici 0))
    (hu : IsLocallyPiecewiseContinuousHalfLine u) (hu_nn : ∀ t ≥ 0, 0 ≤ u t)
    (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, u s * (1 - x s)) :
    ∃ L ∈ Icc (0 : ℝ) 1, Tendsto x atTop (𝓝 L) := by
  have hbdd : BddAbove (x '' Ici 0) :=
    ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (halkin1State_mem_Icc hx hu hu_nn hdyn ht).2⟩
  let L : ℝ := ⨆ t : Ici (0 : ℝ), x t
  have htend : Tendsto x atTop (𝓝 L) :=
    TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici (halkin1State_monotoneOn hx hu hu_nn hdyn) hbdd
  exact ⟨L, ⟨ge_of_tendsto htend (eventually_ge_atTop 0 |>.mono fun _ ht ↦
      (halkin1State_mem_Icc hx hu hu_nn hdyn ht).1),
    le_of_tendsto htend (eventually_ge_atTop 0 |>.mono fun _ ht ↦
      (halkin1State_mem_Icc hx hu hu_nn hdyn ht).2)⟩, htend⟩

/-- In Halkin Example 1, the infinite-horizon objective equals the asymptotic limit `L` of `x(t)`
as `t → ∞`, and the integrand is Lebesgue-integrable on `(0, ∞)`. -/
theorem halkin1Obj_eq_limit {x u : ℝ → ℝ} {L : ℝ} (hx : ContinuousOn x (Ici 0))
    (hu : IsLocallyPiecewiseContinuousHalfLine u) (hu_nn : ∀ t ≥ 0, 0 ≤ u t)
    (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, u s * (1 - x s)) (hL : Tendsto x atTop (𝓝 L)) :
    IntegrableOn (fun t ↦ u t * (1 - x t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), u t * (1 - x t) = L := by
  let g : ℝ → ℝ := fun t ↦ u t * (1 - x t)
  have hg_loc : IsLocallyPiecewiseContinuousHalfLine g :=
    isLocallyPiecewiseContinuousHalfLine_iff_exists_gt.mpr fun T₀ hT₀ ↦ by
      obtain ⟨T, hT, hu_pc⟩ := hu.exists_isPiecewiseContinuousOn_gt hT₀
      exact ⟨T, hT, hu_pc.smul (isPiecewiseContinuousOn_of_continuousOn
        (continuousOn_const.sub (hx.mono Icc_subset_Ici_self)))⟩
  have hg_nn : ∀ t ≥ 0, 0 ≤ g t := fun t ht ↦
    mul_nonneg (hu_nn t ht) (sub_nonneg.mpr (halkin1State_mem_Icc hx hu hu_nn hdyn ht).2)
  have hg_int_Ioc : ∀ T : ℝ, IntegrableOn g (Ioc 0 T) := fun T ↦ by
    rcases le_or_gt 0 T with hT | hT
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
        (hg_loc.intervalIntegrable le_rfl hT)
    · rw [Ioc_eq_empty (not_lt.mpr hT.le)]; exact integrableOn_empty
  have hg_norm_tend : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, ‖g t‖) atTop (𝓝 L) := by
    refine hL.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ ?_)
    rw [hdyn T hT]; refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hT] at ht; exact (Real.norm_of_nonneg (hg_nn t ht.1)).symm
  have hg_int : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto L 0 hg_int_Ioc tendsto_id hg_norm_tend
  exact ⟨hg_int, tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hg_int tendsto_id)
    (hL.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦ hdyn T hT))⟩

/-- Every admissible process in Halkin Example 1 with `x(t) → 1` achieves the global maximum `1`.
-/
theorem halkin1_isGlobalMax_of_tendsto_one {xOpt uOpt x u : ℝ → ℝ}
    (hxOpt : ContinuousOn xOpt (Ici 0)) (huOpt : IsLocallyPiecewiseContinuousHalfLine uOpt)
    (huOpt_nn : ∀ t ≥ 0, 0 ≤ uOpt t)
    (hdynOpt : ∀ t ≥ 0, xOpt t = ∫ s in (0 : ℝ)..t, uOpt s * (1 - xOpt s))
    (hlimOpt : Tendsto xOpt atTop (𝓝 1))
    (hx : ContinuousOn x (Ici 0)) (hu : IsLocallyPiecewiseContinuousHalfLine u)
    (hu_nn : ∀ t ≥ 0, 0 ≤ u t) (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, u s * (1 - x s)) :
    ∫ t in Ioi (0 : ℝ), u t * (1 - x t) ≤ ∫ t in Ioi (0 : ℝ), uOpt t * (1 - xOpt t) := by
  obtain ⟨L, hL_mem, hL⟩ := halkin1State_exists_tendsto hx hu hu_nn hdyn
  rw [(halkin1Obj_eq_limit hx hu hu_nn hdyn hL).2,
    (halkin1Obj_eq_limit hxOpt huOpt huOpt_nn hdynOpt hlimOpt).2]
  exact hL_mem.2

/-- The concrete optimal pair `(x_*(t) = 1 - e^{-t}, u_*(t) = 1)` in Halkin Example 1 achieves the
global maximum `1`. -/
theorem halkin1_opt_isGlobalMax {x u : ℝ → ℝ}
    (hx : ContinuousOn x (Ici 0)) (hu : IsLocallyPiecewiseContinuousHalfLine u)
    (hu_nn : ∀ t ≥ 0, 0 ≤ u t) (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, u s * (1 - x s)) :
    ∫ t in Ioi (0 : ℝ), u t * (1 - x t) ≤
      ∫ t in Ioi (0 : ℝ), (1 : ℝ) * (1 - (1 - Real.exp (-t))) := by
  have hxOpt_cont : ContinuousOn (fun t ↦ 1 - Real.exp (-t)) (Ici 0) :=
    continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn
  have huOpt_loc : IsLocallyPiecewiseContinuousHalfLine (fun _ : ℝ ↦ (1 : ℝ)) :=
    isLocallyPiecewiseContinuousHalfLine_of_continuousOn continuousOn_const
  have hdynOpt : ∀ t ≥ 0, 1 - Real.exp (-t) =
      ∫ s in (0 : ℝ)..t, (1 : ℝ) * (1 - (1 - Real.exp (-s))) := fun t ht ↦ by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using halkin1State_solves huOpt_loc t ht
  have hlimOpt : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  exact halkin1_isGlobalMax_of_tendsto_one hxOpt_cont huOpt_loc (fun _ _ ↦ zero_le_one) hdynOpt
    hlimOpt hx hu hu_nn hdyn

/-- Normal Pontryagin function for Halkin Example 1: `H(t, x, u, p) = u (1 + p) (1 - x)`. -/
noncomputable def halkin1Pontryagin (t x u p : ℝ) : ℝ :=
  generalPontryaginMax (fun _ x u ↦ u * (1 - x)) (fun _ x u ↦ u * (1 - x)) t x u p 1

/-- Definitional unfolding of `halkin1Pontryagin`. -/
lemma halkin1Pontryagin_def :
    halkin1Pontryagin = fun _ x u p ↦ u * (1 + p) * (1 - x) := by
  ext t x u p
  change generalPontryaginMax (fun _ x u ↦ u * (1 - x)) (fun _ x u ↦ u * (1 - x)) t x u p 1 = _
  rw [generalPontryaginMax_one, Real.inner_apply]; ring

/-- Pointwise evaluation of `halkin1Pontryagin`. -/
@[simp, grind =]
lemma halkin1Pontryagin_apply (t x u p : ℝ) :
    halkin1Pontryagin t x u p = u * (1 + p) * (1 - x) := by rw [halkin1Pontryagin_def]

/-- **Pointwise forcing of `p(t) = -1` in Halkin Example 1**: at `x_*(t) = 1 - e^{-t}` and
`u_*(t) = 1`, the maximum condition over `u ∈ [0, ∞)` forces `p(t) = -1`. -/
theorem halkin1_max_condition_eq_neg_one {t p : ℝ}
    (hmax : ∀ u ≥ 0, halkin1Pontryagin t (1 - Real.exp (-t)) u p ≤
      halkin1Pontryagin t (1 - Real.exp (-t)) 1 p) : p = -1 := by
  have h0 := hmax 0 le_rfl; have h2 := hmax 2 (by norm_num)
  simp only [halkin1Pontryagin_apply, sub_sub_cancel, zero_mul, one_mul] at h0 h2
  nlinarith [Real.exp_pos (-t)]

/-- **Failure of transversality at infinity in Halkin Example 1**: if `p : ℝ → ℝ` satisfies the
maximum condition along `(x_*(t) = 1 - e^{-t}, u_*(t) = 1)` for almost every `t ≥ 0`, then
`p(t) = -1` a.e. on `[0, ∞)` and `p(t)` cannot converge to `0` as `t → ∞`. -/
theorem halkin1_not_tendsto_zero {p : ℝ → ℝ}
    (hmax : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), ∀ u ≥ 0,
      halkin1Pontryagin t (1 - Real.exp (-t)) u (p t) ≤
        halkin1Pontryagin t (1 - Real.exp (-t)) 1 (p t)) :
    (∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), p t = -1) ∧ ¬ Tendsto p atTop (𝓝 0) := by
  have hae : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), p t = -1 :=
    hmax.mono fun _ ht ↦ halkin1_max_condition_eq_neg_one ht
  refine ⟨hae, fun htend ↦ ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((htend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun t ht ↦ by simpa [Real.dist_eq] using ht)
  let N := max M 0
  have hsub : Ioo N (N + 1) ⊆ Ici (0 : ℝ) := fun _ ht ↦ (le_max_right M 0).trans ht.1.le
  have hmeas_pos : (0 : ENNReal) < (volume.restrict (Ici (0 : ℝ))) (Ioo N (N + 1)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hex : ∃ t ∈ Ioo N (N + 1), p t = -1 := by
    by_contra hno; push Not at hno
    exact hmeas_pos.ne' (measure_mono_null (fun t ht ↦ hno t ht) (ae_iff.mp hae))
  obtain ⟨t, ht_Ioo, hpt⟩ := hex
  have hlt := hM t ((le_max_left M 0).trans ht_Ioo.1.le); rw [hpt] at hlt; norm_num at hlt

end HalkinExample1

/-! ### 4. Halkin Example 2: Necessity of the Abnormal Case (`λ₀ = 0`) -/

section HalkinExample2

/-- **State representation for Halkin Example 2**: any continuous solution `x` on `[0, ∞)` of
`x(t) = ∫_0^t (x(s) + u(s)) ds` for locally piecewise-continuous `u` satisfies
`x(t) = e^t ∫_0^t u(s) e^{-s} ds` for all `t ≥ 0`. -/
theorem halkin2State_eq {x u : ℝ → ℝ} (hx : ContinuousOn x (Ici 0))
    (hu : IsLocallyPiecewiseContinuousHalfLine u)
    (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, (x s + u s)) :
    ∀ t ≥ 0, x t = Real.exp t * ∫ s in (0 : ℝ)..t, u s * Real.exp (-s) := by
  intro t ht
  obtain ⟨T, hTt, hu_pc⟩ := hu.exists_isPiecewiseContinuousOn_gt ht
  have hT0 : 0 ≤ T := ht.trans hTt.le
  let g : ℝ → ℝ := fun s ↦ u s * Real.exp (-s)
  have hg_pc : IsPiecewiseContinuousOn g 0 T :=
    hu_pc.smul (isPiecewiseContinuousOn_of_continuousOn
      (Real.continuous_exp.comp continuous_neg).continuousOn)
  let G : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, g r
  have hG_pc1 : TauCeti.IsPiecewiseC1On G 0 T :=
    intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hg_pc hT0
  let y : ℝ → ℝ := fun s ↦ Real.exp s * G s
  have hy_pc1 : TauCeti.IsPiecewiseC1On y 0 T := by
    obtain ⟨S, hS, hC1⟩ := hG_pc1.exists_breakpoints
    exact TauCeti.IsPiecewiseC1On.of_breakpoints
      (Real.continuous_exp.continuousOn.mul hG_pc1.continuousOn) S hS fun c d hcd hdisj ↦
      Real.contDiff_exp.contDiffOn.mul (hC1 c d hcd hdisj)
  have hy_cont : ContinuousOn y (Icc 0 T) := uIcc_of_le hT0 ▸ hy_pc1.continuousOn
  obtain ⟨S₁, _, hS₁⟩ := exists_finset_pwDeriv_eq_deriv hG_pc1 hT0
  have hy_solves : ∀ s ∈ Icc 0 T, y s = 0 + ∫ r in (0 : ℝ)..s, ((1 : ℝ) * y r + u r) := by
    intro s hs
    have hftc := intervalIntegral_deriv_eq_sub_pc1 hy_pc1 hT0 (left_mem_Icc.mpr hT0) hs
    have hy0 : y 0 = 0 := by simp [y, G]
    have hcongr : ∫ r in (0 : ℝ)..s, deriv y r = ∫ r in (0 : ℝ)..s, ((1 : ℝ) * y r + u r) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ r ∂volume, r ∉ ((S₁ : Set ℝ) ∪ {0, T}) := compl_mem_ae_iff.mpr (by
        simpa using (S₁.finite_toSet.union (Set.toFinite {0, T})).measure_zero volume)
      filter_upwards [hae] with r hr_not hr_mem
      rw [uIoc_of_le hs.1] at hr_mem
      have hr_Ioo : r ∈ Ioo 0 T := ⟨hr_mem.1, (hr_mem.2.trans hs.2).lt_of_ne
        fun h ↦ hr_not (Or.inr (Or.inr h))⟩
      have hG_d := hS₁ r ⟨hr_Ioo, fun h ↦ hr_not (Or.inl h)⟩
      have hG_val : deriv G r = u r * Real.exp (-r) :=
        hG_d.2.symm.trans (pwDeriv_intervalIntegral_eq_of_mem_Ico hg_pc hT0
          (Ioo_subset_Ico_self hr_Ioo))
      have hy_hd : HasDerivAt y (Real.exp r * G r + Real.exp r * (u r * Real.exp (-r))) r :=
        ((Real.hasDerivAt_exp r).mul (hG_d.1.hasDerivAt.congr_deriv hG_val)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      rw [hy_hd.deriv, one_mul]; dsimp only [y]
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rw [hcongr, hy0, sub_zero] at hftc; linarith
  have hx0 : x 0 = 0 := by simpa using hdyn 0 le_rfl
  exact linearScalar_unique_on_Icc (a := fun _ ↦ (1 : ℝ)) hT0
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) hu_pc
    (hx.mono Icc_subset_Ici_self) hy_cont
    (fun s hs ↦ by
      rw [hx0, zero_add, hdyn s hs.1]; exact intervalIntegral.integral_congr fun r _ ↦ by ring)
    (by simpa [hx0] using hy_solves) ⟨ht, hTt.le⟩

/-- The zero process `(x_*, u_*) = (0, 0)` has finite objective value `0` in Halkin Example 2. -/
theorem halkin2_zero_integral (ρ : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * ((0 : ℝ) - 0) = 0 := by simp

/-- **Divergence to `-∞` for non-identically-zero controls in Halkin Example 2**: for
`ρ ∈ (0, 1)` and any admissible process `(x, u)` with `u ∈ [0, 1]` locally piecewise continuous on
`[0, ∞)` and `u(t₀) ≠ 0` at some `t₀ ≥ 0`, the partial objective
`T ↦ ∫_0^T e^{-ρ t}(u(t) - x(t)) dt` diverges to `-∞` as `T → ∞`. -/
theorem halkin2_nonzero_tendsto_atBot {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {x u : ℝ → ℝ}
    (hx : ContinuousOn x (Ici 0)) (hu : IsLocallyPiecewiseContinuousHalfLine u)
    (hu_mem : ∀ t ≥ 0, u t ∈ Icc (0 : ℝ) 1)
    (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, (x s + u s))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hne : u t₀ ≠ 0) :
    Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (u t - x t)) atTop atBot := by
  have hu_pos : 0 < u t₀ := lt_of_le_of_ne (hu_mem t₀ ht₀).1 hne.symm
  have hev_pos : ∀ᶠ s in 𝓝[≥] t₀, u t₀ / 2 < u s :=
    (hu.1 t₀ ht₀).eventually (Ioi_mem_nhds (half_lt_self hu_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_pos
  let t₁ : ℝ := t₀ + δ / 2
  have ht₀₁ : t₀ < t₁ := by dsimp only [t₁]; linarith
  have ht₁_nn : 0 ≤ t₁ := ht₀.trans ht₀₁.le
  have hloc_g : IsLocallyPiecewiseContinuousHalfLine (fun s ↦ u s * Real.exp (-s)) :=
    isLocallyPiecewiseContinuousHalfLine_iff_exists_gt.mpr fun T₀ hT₀ ↦ by
      obtain ⟨T, hT, hu_pc⟩ := hu.exists_isPiecewiseContinuousOn_gt hT₀
      exact ⟨T, hT, hu_pc.smul (isPiecewiseContinuousOn_of_continuousOn
        (Real.continuous_exp.comp continuous_neg).continuousOn)⟩
  let c : ℝ := ∫ s in (0 : ℝ)..t₁, u s * Real.exp (-s)
  have hc_pos : 0 < c := by
    have h1 := hloc_g.intervalIntegrable le_rfl ht₀
    have h2 := hloc_g.intervalIntegrable ht₀ ht₁_nn
    have hsplit : c = (∫ s in (0 : ℝ)..t₀, u s * Real.exp (-s)) +
        ∫ s in t₀..t₁, u s * Real.exp (-s) :=
      (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
    have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..t₀, u s * Real.exp (-s) :=
      intervalIntegral.integral_nonneg ht₀ fun s hs ↦
        mul_nonneg (hu_mem s hs.1).1 (Real.exp_pos _).le
    have hlow : (u t₀ / 2 * Real.exp (-t₁)) * (t₁ - t₀) ≤ ∫ s in t₀..t₁, u s * Real.exp (-s) := by
      have hconst := intervalIntegral.integral_mono_on ht₀₁.le intervalIntegrable_const h2
        fun s hs ↦ by
          have hdist : dist s t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            dsimp only [t₁] at hs; linarith [hs.2]
          exact mul_le_mul (hδ hdist hs.1).le (Real.exp_le_exp.mpr (neg_le_neg hs.2))
            (Real.exp_pos _).le (hu_mem s (ht₀.trans hs.1)).1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hconst; linarith
    have hpos2 : 0 < (u t₀ / 2 * Real.exp (-t₁)) * (t₁ - t₀) :=
      mul_pos (mul_pos (half_pos hu_pos) (Real.exp_pos _)) (sub_pos.mpr ht₀₁)
    linarith
  have hx_ge : ∀ t ≥ t₁, c * Real.exp t ≤ x t := fun t ht ↦ by
    rw [halkin2State_eq hx hu hdyn t (ht₁_nn.trans ht)]
    have hge : c ≤ ∫ s in (0 : ℝ)..t, u s * Real.exp (-s) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hloc_g.intervalIntegrable le_rfl ht₁_nn)
        (hloc_g.intervalIntegrable ht₁_nn (ht₁_nn.trans ht))]
      have hnn : 0 ≤ ∫ s in t₁..t, u s * Real.exp (-s) :=
        intervalIntegral.integral_nonneg ht fun s hs ↦
          mul_nonneg (hu_mem s (ht₁_nn.trans hs.1)).1 (Real.exp_pos _).le
      dsimp only [c]; linarith
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hge (Real.exp_pos t).le
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hρ_pos : 0 < ρ := hρ.1
  let A : ℝ := ∫ t in (0 : ℝ)..t₁, Real.exp (-ρ * t) * (u t - x t)
  have hbound : ∀ T ≥ t₁,
      ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (u t - x t) ≤
        A + 1 / ρ - c * ((Real.exp ((1 - ρ) * T) - Real.exp ((1 - ρ) * t₁)) / (1 - ρ)) := by
    intro T hT
    have hloc_obj : IsLocallyPiecewiseContinuousHalfLine
        (fun t ↦ Real.exp (-ρ * t) * (u t - x t)) :=
      isLocallyPiecewiseContinuousHalfLine_iff_exists_gt.mpr fun T₀ hT₀ ↦ by
        obtain ⟨S, hS, hu_pc⟩ := hu.exists_isPiecewiseContinuousOn_gt hT₀
        exact ⟨S, hS, (isPiecewiseContinuousOn_of_continuousOn
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).smul
          (hu_pc.sub (isPiecewiseContinuousOn_of_continuousOn (hx.mono Icc_subset_Ici_self)))⟩
    have h1 := hloc_obj.intervalIntegrable le_rfl ht₁_nn
    have h2 := hloc_obj.intervalIntegrable ht₁_nn (ht₁_nn.trans hT)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hi1 : IntervalIntegrable (fun t ↦ Real.exp (-ρ * t)) volume t₁ T :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable t₁ T
    have hi2 : IntervalIntegrable (fun t ↦ c * Real.exp ((1 - ρ) * t)) volume t₁ T :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable t₁ T
    have hmono := intervalIntegral.integral_mono_on hT h2 (hi1.sub hi2) fun t ht ↦ by
      have hdiff : u t - x t ≤ 1 - c * Real.exp t := by
        linarith [(hu_mem t (ht₁_nn.trans ht.1)).2, hx_ge t ht.1]
      have hmul := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (-ρ * t)).le
      have hexp_eq : Real.exp (-ρ * t) * (1 - c * Real.exp t) =
          Real.exp (-ρ * t) - c * Real.exp ((1 - ρ) * t) := by
        rw [mul_sub, mul_one, mul_left_comm, ← Real.exp_add]; congr 3; ring
      exact hmul.trans_eq hexp_eq
    have heval : ∫ t in t₁..T, (Real.exp (-ρ * t) - c * Real.exp ((1 - ρ) * t)) =
        (Real.exp (-ρ * t₁) - Real.exp (-ρ * T)) / ρ -
          c * ((Real.exp ((1 - ρ) * T) - Real.exp ((1 - ρ) * t₁)) / (1 - ρ)) := by
      rw [intervalIntegral.integral_sub hi1 hi2,
        integral_exp_linear t₁ T (-ρ) (neg_ne_zero.mpr hρ_pos.ne'),
        intervalIntegral.integral_const_mul,
        integral_exp_linear t₁ T (1 - ρ) h1ρ.ne']
      ring
    have hpart1 : (Real.exp (-ρ * t₁) - Real.exp (-ρ * T)) / ρ ≤ 1 / ρ := by
      refine div_le_div_of_nonneg_right ?_ hρ_pos.le
      have h1e : Real.exp (-ρ * t₁) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      linarith [Real.exp_pos (-ρ * T)]
    linarith [hmono, heval, hpart1]
  have hrhs_bot : Tendsto
      (fun T ↦ A + 1 / ρ - c * ((Real.exp ((1 - ρ) * T) - Real.exp ((1 - ρ) * t₁)) / (1 - ρ)))
      atTop atBot := by
    have hexp_top : Tendsto (fun T ↦ Real.exp ((1 - ρ) * T)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop h1ρ)
    have hdiv_top : Tendsto
        (fun T ↦ c * ((Real.exp ((1 - ρ) * T) - Real.exp ((1 - ρ) * t₁)) / (1 - ρ)))
        atTop atTop :=
      ((hexp_top.atTop_add tendsto_const_nhds).atTop_div_const h1ρ).const_mul_atTop hc_pos
    simpa [sub_eq_add_neg] using
      tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp hdiv_top)
  exact tendsto_atBot_mono' atTop (eventually_ge_atTop t₁ |>.mono hbound) hrhs_bot

/-- **Unique global optimality of `(0, 0)` in Halkin Example 2**: `(0, 0)` is the unique admissible
process whose partial objective stays bounded below as `T → ∞` (its value is `0`, while every
other admissible process has partial objective diverging to `-∞`). -/
theorem halkin2_zero_unique_globalMax {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {x u : ℝ → ℝ}
    (hx : ContinuousOn x (Ici 0)) (hu : IsLocallyPiecewiseContinuousHalfLine u)
    (hu_mem : ∀ t ≥ 0, u t ∈ Icc (0 : ℝ) 1)
    (hdyn : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, (x s + u s))
    (hfin : ∃ M : ℝ, ∀ᶠ T in atTop, M ≤ ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * (u t - x t)) :
    (∀ t ≥ 0, u t = 0) ∧ (∀ t ≥ 0, x t = 0) := by
  have hu0 : ∀ t ≥ 0, u t = 0 := fun t ht ↦ by
    by_contra hne
    obtain ⟨M, hM⟩ := hfin
    obtain ⟨T, hT1, hT2⟩ :=
      (((halkin2_nonzero_tendsto_atBot hρ hx hu hu_mem hdyn ht hne).eventually
        (eventually_lt_atBot M)).and hM).exists
    linarith
  refine ⟨hu0, fun t ht ↦ ?_⟩
  rw [halkin2State_eq hx hu hdyn t ht]
  have hzero : ∫ s in (0 : ℝ)..t, u s * Real.exp (-s) = 0 := by
    have : ∫ s in (0 : ℝ)..t, u s * Real.exp (-s) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; simp [hu0 s hs.1]
    rw [this, intervalIntegral.integral_zero]
  rw [hzero, mul_zero]

/-- **Explicit adjoint solution for Halkin Example 2**: any continuous solution `p` on `[0, ∞)` of
`p(t) = p(0) + ∫_0^t (-p(s) + λ₀ e^{-ρ s}) ds` (`ρ ∈ (0, 1)`) equals
`p(t) = (p(0) - λ₀/(1 - ρ)) e^{-t} + (λ₀/(1 - ρ)) e^{-ρ t}`. -/
theorem halkin2Adjoint_eq {ρ lam₀ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Ici 0))
    (hadj : ∀ t ≥ 0, p t = p 0 + ∫ s in (0 : ℝ)..t, (-p s + lam₀ * Real.exp (-ρ * s))) :
    ∀ t ≥ 0,
      p t = (p 0 - lam₀ / (1 - ρ)) * Real.exp (-t) + (lam₀ / (1 - ρ)) * Real.exp (-ρ * t) := by
  have h1ρ_ne : 1 - ρ ≠ 0 := (sub_pos.mpr hρ.2).ne'
  let q : ℝ → ℝ := fun t ↦
    (p 0 - lam₀ / (1 - ρ)) * Real.exp (-t) + (lam₀ / (1 - ρ)) * Real.exp (-ρ * t)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (-q t + lam₀ * Real.exp (-ρ * t)) t := fun t ↦ by
    have h1 := (hasDerivAt_neg t).exp.const_mul (p 0 - lam₀ / (1 - ρ))
    have h2 : HasDerivAt (fun s ↦ (lam₀ / (1 - ρ)) * Real.exp (-ρ * s))
        ((lam₀ / (1 - ρ)) * (Real.exp (-ρ * t) * (-ρ))) t :=
      (show HasDerivAt (fun s ↦ -ρ * s) (-ρ) t by
        simpa using (hasDerivAt_id t).const_mul (-ρ)).exp.const_mul _
    refine (h1.add h2).congr_deriv ?_
    dsimp only [q]; field_simp [h1ρ_ne]; ring
  have hq_cont : Continuous q :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hq_solves : ∀ t ≥ 0,
      q t = p 0 + ∫ s in (0 : ℝ)..t, ((-1 : ℝ) * q s + lam₀ * Real.exp (-ρ * s)) := fun t _ ↦ by
    have hint : IntervalIntegrable (fun s ↦ -q s + lam₀ * Real.exp (-ρ * s)) volume 0 t :=
      (hq_cont.neg.add (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hq_deriv s) hint
    have hq0 : q 0 = p 0 := by simp [q]
    have hcongr : ∫ s in (0 : ℝ)..t, ((-1 : ℝ) * q s + lam₀ * Real.exp (-ρ * s)) =
        ∫ s in (0 : ℝ)..t, (-q s + lam₀ * Real.exp (-ρ * s)) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcongr, hftc, hq0]; ring
  intro t ht
  exact linearScalar_unique_on_Icc (a := fun _ ↦ (-1 : ℝ))
    (b := fun s ↦ lam₀ * Real.exp (-ρ * s)) ht
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
    (isPiecewiseContinuousOn_of_continuousOn
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).continuousOn))
    (hp.mono Icc_subset_Ici_self) hq_cont.continuousOn
    (fun s hs ↦ by
      rw [hadj s hs.1]; congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by ring)
    (fun s hs ↦ hq_solves s hs.1) (right_mem_Icc.mpr ht)

/-- Every adjoint trajectory in Halkin Example 2 satisfies the transversality condition
`p(t) → 0` as `t → ∞`. -/
theorem halkin2Adjoint_tendsto_zero {ρ lam₀ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Ici 0))
    (hadj : ∀ t ≥ 0, p t = p 0 + ∫ s in (0 : ℝ)..t, (-p s + lam₀ * Real.exp (-ρ * s))) :
    Tendsto p atTop (𝓝 0) := by
  rw [tendsto_congr' (eventually_ge_atTop (0 : ℝ) |>.mono (halkin2Adjoint_eq hρ hp hadj))]
  have h1 : Tendsto (fun t : ℝ ↦ (p 0 - lam₀ / (1 - ρ)) * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul _
  have h2 : Tendsto (fun t : ℝ ↦ (lam₀ / (1 - ρ)) * Real.exp (-ρ * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -ρ * t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hρ.1)).congr fun t ↦ by
        simp [neg_mul]
    simpa using (Real.tendsto_exp_atBot.comp hmul).const_mul _
  simpa using h1.add h2

/-- **Necessity of the abnormal case (`λ₀ = 0`) in Halkin Example 2**: if `lam₀ ≥ 0`, `p` solves
the adjoint equation on `[0, ∞)`, and `(p, lam₀)` satisfies the Pontryagin maximum condition at
`(x_*, u_*) = (0, 0)` for almost every `t ≥ 0`, then `lam₀ = 0`. -/
theorem halkin2_abnormal_of_max_condition {ρ lam₀ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hlam₀ : 0 ≤ lam₀) {p : ℝ → ℝ} (hp : ContinuousOn p (Ici 0))
    (hadj : ∀ t ≥ 0, p t = p 0 + ∫ s in (0 : ℝ)..t, (-p s + lam₀ * Real.exp (-ρ * s)))
    (hmax : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      ∀ u ∈ Icc (0 : ℝ) 1,
        generalPontryaginMax (fun _ x u ↦ x + u)
          (fun s x u ↦ Real.exp (-ρ * s) * (u - x)) t 0 u (p t) lam₀ ≤
        generalPontryaginMax (fun _ x u ↦ x + u)
          (fun s x u ↦ Real.exp (-ρ * s) * (u - x)) t 0 0 (p t) lam₀) :
    lam₀ = 0 := by
  by_contra hne
  have hpos : 0 < lam₀ := lt_of_le_of_ne hlam₀ (Ne.symm hne)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hcoef_pos : 0 < ((2 - ρ) / (1 - ρ)) * lam₀ :=
    mul_pos (div_pos (by linarith [hρ.2]) h1ρ) hpos
  let C₁ : ℝ := p 0 - lam₀ / (1 - ρ)
  let C₂ : ℝ := ((2 - ρ) / (1 - ρ)) * lam₀
  have hcoeff_eq : ∀ t ≥ 0,
      p t + lam₀ * Real.exp (-ρ * t) =
        Real.exp (-ρ * t) * (C₁ * Real.exp (-(1 - ρ) * t) + C₂) := fun t ht ↦ by
    rw [halkin2Adjoint_eq hρ hp hadj t ht]
    have hexp : Real.exp (-ρ * t) * Real.exp (-(1 - ρ) * t) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [C₁, C₂]
    calc (p 0 - lam₀ / (1 - ρ)) * Real.exp (-t) +
            lam₀ / (1 - ρ) * Real.exp (-ρ * t) + lam₀ * Real.exp (-ρ * t)
        = (p 0 - lam₀ / (1 - ρ)) * (Real.exp (-ρ * t) * Real.exp (-(1 - ρ) * t)) +
            ((2 - ρ) / (1 - ρ)) * lam₀ * Real.exp (-ρ * t) := by
          rw [hexp]; field_simp [h1ρ.ne']; ring
      _ = Real.exp (-ρ * t) *
            ((p 0 - lam₀ / (1 - ρ)) * Real.exp (-(1 - ρ) * t) +
              ((2 - ρ) / (1 - ρ)) * lam₀) := by ring
  have htend_bracket : Tendsto (fun t : ℝ ↦ C₁ * Real.exp (-(1 - ρ) * t) + C₂) atTop (𝓝 C₂) := by
    have hmul : Tendsto (fun t : ℝ ↦ -(1 - ρ) * t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop h1ρ)).congr fun t ↦ by
        dsimp only [Function.comp_apply, id_eq]; ring
    simpa using ((Real.tendsto_exp_atBot.comp hmul).const_mul C₁).add tendsto_const_nhds
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend_bracket.eventually (Ioi_mem_nhds hcoef_pos))
  let N := max M 0
  have hsub : Ioo N (N + 1) ⊆ Ici (0 : ℝ) := fun t ht ↦ (le_max_right M 0).trans ht.1.le
  have hmeas_pos : (0 : ENNReal) < (volume.restrict (Ici (0 : ℝ))) (Ioo N (N + 1)) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hex : ∃ t ∈ Ioo N (N + 1),
      ∀ u ∈ Icc (0 : ℝ) 1,
        generalPontryaginMax (fun _ x u ↦ x + u)
          (fun s x u ↦ Real.exp (-ρ * s) * (u - x)) t 0 u (p t) lam₀ ≤
        generalPontryaginMax (fun _ x u ↦ x + u)
          (fun s x u ↦ Real.exp (-ρ * s) * (u - x)) t 0 0 (p t) lam₀ := by
    by_contra hno; push Not at hno
    have hsub_null : Ioo N (N + 1) ⊆ {t | ¬ ∀ u ∈ Icc (0 : ℝ) 1,
        generalPontryaginMax (fun _ x u ↦ x + u)
          (fun s x u ↦ Real.exp (-ρ * s) * (u - x)) t 0 u (p t) lam₀ ≤
        generalPontryaginMax (fun _ x u ↦ x + u)
          (fun s x u ↦ Real.exp (-ρ * s) * (u - x)) t 0 0 (p t) lam₀} := fun t ht hfor ↦ by
      obtain ⟨u, hu, hlt⟩ := hno t ht; exact (hfor u hu).not_gt hlt
    exact hmeas_pos.ne' (measure_mono_null hsub_null (ae_iff.mp hmax))
  obtain ⟨t, ht_Ioo, ht_max⟩ := hex
  have h1 := ht_max 1 (right_mem_Icc.mpr zero_le_one)
  simp only [generalPontryaginMax_apply, zero_add, sub_zero, mul_one, mul_zero, add_zero,
    Real.inner_apply] at h1
  have hpos_t : 0 < p t + lam₀ * Real.exp (-ρ * t) := by
    rw [hcoeff_eq t (hsub ht_Ioo)]
    exact mul_pos (Real.exp_pos _) (hM t ((le_max_left M 0).trans ht_Ioo.1.le))
  linarith

end HalkinExample2

/-! ### 5. Simple Needle Variations and Blow-Up Non-Variability -/

section NeedleAndBlowUp

/-- Simple needle variation of a control `uRef` with value `v` on `[τ - λ, τ)`:
`halfLineNeedle uRef v τ lam t = if t ∈ [τ - λ, τ) then v else uRef t`. -/
noncomputable def halfLineNeedle {U : Type*} (uRef : ℝ → U) (v : U) (τ lam t : ℝ) : U :=
  if t ∈ Ico (τ - lam) τ then v else uRef t

/-- Definitional unfolding of `halfLineNeedle`. -/
lemma halfLineNeedle_def {U : Type*} (uRef : ℝ → U) (v : U) (τ lam : ℝ) :
    halfLineNeedle uRef v τ lam = fun t ↦ if t ∈ Ico (τ - lam) τ then v else uRef t := by
  ext t; rfl

/-- Pointwise evaluation of `halfLineNeedle`. -/
@[simp, grind =]
lemma halfLineNeedle_apply {U : Type*} (uRef : ℝ → U) (v : U) (τ lam t : ℝ) :
    halfLineNeedle uRef v τ lam t = if t ∈ Ico (τ - lam) τ then v else uRef t := by rfl

/-- A simple needle variation of a locally piecewise-continuous control on `[0, ∞)` remains
locally piecewise continuous on `[0, ∞)`. -/
theorem halfLineNeedle_isLocallyPiecewiseContinuousHalfLine {U : Type*} [TopologicalSpace U]
    {uRef : ℝ → U} (hu : IsLocallyPiecewiseContinuousHalfLine uRef) (v : U) (τ lam : ℝ) :
    IsLocallyPiecewiseContinuousHalfLine (halfLineNeedle uRef v τ lam) := by
  rw [halfLineNeedle_def]
  exact (isLocallyPiecewiseContinuousHalfLine_of_continuousOn continuousOn_const).piecewise_Ico hu

/-- The zero pair `(0, 0)` solves the blow-up dynamics `x'(t) = x(t) + x(t)^2 + u(t)`, `x(0) = 0`,
globally on `[0, ∞)`. -/
theorem blowUp_zero_solves (t : ℝ) :
    (0 : ℝ) = ∫ _ in (0 : ℝ)..t, ((0 : ℝ) + (0 : ℝ) ^ 2 + (0 : ℝ)) := by simp

private lemma blowUp_eq_zero_on_prefix {x : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hx : ContinuousOn x (Icc 0 a))
    (hdyn : ∀ t ∈ Icc 0 a, x t = ∫ s in (0 : ℝ)..t, (x s + (x s) ^ 2)) :
    ∀ t ∈ Icc 0 a, x t = 0 := by
  have hx0 : x 0 = 0 := by simpa using hdyn 0 (left_mem_Icc.mpr ha)
  exact linearScalar_unique_on_Icc (a := fun s ↦ 1 + x s) (b := fun _ ↦ (0 : ℝ)) ha
    (isPiecewiseContinuousOn_of_continuousOn (continuousOn_const.add hx))
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) hx continuousOn_const
    (fun t ht ↦ by
      rw [hx0, zero_add, hdyn t ht]; exact intervalIntegral.integral_congr fun s _ ↦ by ring)
    (fun _ _ ↦ by simp [hx0])

private lemma blowUp_nonneg_on_needle {x : ℝ → ℝ} {a b v : ℝ} (hab : a ≤ b) (hv : 0 < v)
    (hx : ContinuousOn x (Icc a b)) (hxa : x a = 0)
    (hdyn : ∀ t ∈ Icc a b, x t = ∫ s in a..t, (x s + (x s) ^ 2 + v)) :
    ∀ t ∈ Icc a b, 0 ≤ x t := by
  intro t ht
  by_contra hneg; push Not at hneg
  let S : Set ℝ := {s ∈ Icc a t | 0 ≤ x s}
  have hS_ne : S.Nonempty := ⟨a, ⟨left_mem_Icc.mpr ht.1, hxa.ge⟩⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t₀ : ℝ := sSup S
  have ht₀_ge : a ≤ t₀ := le_csSup hS_bdd ⟨left_mem_Icc.mpr ht.1, hxa.ge⟩
  have ht₀_le : t₀ ≤ t := csSup_le hS_ne fun _ hs ↦ hs.1.2
  have hS_closed : IsClosed S :=
    (hx.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t := ht₀_le.lt_of_ne fun heq ↦ hneg.not_ge (heq ▸ ht₀_mem.2)
  have hlt_zero : ∀ s ∈ Ioc t₀ t, x s < 0 := fun s hs ↦ by
    by_contra hge; push Not at hge
    linarith [le_csSup hS_bdd ⟨⟨ht₀_ge.trans hs.1.le, hs.2⟩, hge⟩, hs.1]
  have hxt₀ : x t₀ = 0 := by
    refine le_antisymm ?_ ht₀_mem.2
    have hlim' : Tendsto x (𝓝[Ioo t₀ t] t₀) (𝓝 (x t₀)) :=
      (hx t₀ ⟨ht₀_ge, ht₀_le.trans ht.2⟩).tendsto.mono_left
        (nhdsWithin_mono _ fun s hs ↦ ⟨ht₀_ge.trans hs.1.le, hs.2.le.trans ht.2⟩)
    have hne_flt : (𝓝[Ioo t₀ t] t₀).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht₀_lt]; exact nhdsGT_neBot_of_exists_gt ⟨t, ht₀_lt⟩
    exact le_of_tendsto hlim'
      (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_zero s ⟨hs.1, hs.2.le⟩).le)
  have hev_close : ∀ᶠ s in 𝓝[Icc a b] t₀, -(v / 2) < x s :=
    (hx t₀ ⟨ht₀_ge, ht₀_le.trans ht.2⟩).eventually (Ioi_mem_nhds (by rw [hxt₀]; linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_close
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_close
  let t₂ : ℝ := min t (t₀ + δ / 2)
  have ht₀₂ : t₀ < t₂ := lt_min ht₀_lt (by linarith)
  have ht₂_le : t₂ ≤ t := min_le_left _ _
  have h_int : IntervalIntegrable (fun s ↦ x s + (x s) ^ 2 + v) volume a b :=
    ((hx.add (hx.pow 2)).add continuousOn_const).intervalIntegrable_of_Icc hab
  have hsub_eq : x t₂ - x t₀ = ∫ s in t₀..t₂, (x s + (x s) ^ 2 + v) := by
    have h1 := h_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc.mpr (.inl ⟨ht₀_ge, ht₀_le.trans ht.2⟩)))
    have h2 := h_int.mono_set (uIcc_subset_uIcc
      (mem_uIcc.mpr (.inl ⟨ht₀_ge, ht₀_le.trans ht.2⟩))
      (mem_uIcc.mpr (.inl ⟨ht₀_ge.trans ht₀₂.le, ht₂_le.trans ht.2⟩)))
    rw [hdyn t₂ ⟨ht₀_ge.trans ht₀₂.le, ht₂_le.trans ht.2⟩,
      hdyn t₀ ⟨ht₀_ge, ht₀_le.trans ht.2⟩,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]; ring
  have hpos_int : (v / 2) * (t₂ - t₀) ≤ ∫ s in t₀..t₂, (x s + (x s) ^ 2 + v) := by
    have h2 := h_int.mono_set (uIcc_subset_uIcc
      (mem_uIcc.mpr (.inl ⟨ht₀_ge, ht₀_le.trans ht.2⟩))
      (mem_uIcc.mpr (.inl ⟨ht₀_ge.trans ht₀₂.le, ht₂_le.trans ht.2⟩)))
    have hm := intervalIntegral.integral_mono_on ht₀₂.le
      (intervalIntegrable_const (c := v / 2)) h2 fun s hs ↦ by
        have hs_ab : s ∈ Icc a b := ⟨ht₀_ge.trans hs.1, (hs.2.trans ht₂_le).trans ht.2⟩
        have hdist : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [min_le_right t (t₀ + δ / 2), hs.2]
        nlinarith [hδ hdist hs_ab, sq_nonneg (x s)]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
  have hprod : 0 < (v / 2) * (t₂ - t₀) := mul_pos (half_pos hv) (sub_pos.mpr ht₀₂)
  linarith [hxt₀, hsub_eq, hpos_int, hlt_zero t₂ ⟨ht₀₂, ht₂_le⟩]

/-- **Finite-time blow-up under positive needle variations**: for the dynamics
`x'(t) = x(t) + x(t)^2 + u(t)`, `x(0) = 0`, the reference pair `(0, 0)` is non-variable on `[0, ∞)`:
for every `v > 0`, `τ > 0`, and `lam ∈ (0, τ]`, there is no continuous global solution `x : ℝ → ℝ`
on `[0, ∞)` for the needle control `halfLineNeedle 0 v τ lam`. -/
theorem blowUp_no_global_solution_of_needle {v τ lam : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (hlam : lam ∈ Ioc 0 τ) :
    ¬ ∃ x : ℝ → ℝ, ContinuousOn x (Ici 0) ∧ ∀ t ≥ 0,
      x t = ∫ s in (0 : ℝ)..t, (x s + (x s) ^ 2 + halfLineNeedle (fun _ ↦ (0 : ℝ)) v τ lam s) := by
  rintro ⟨x, hx_cont, hdyn⟩
  set u : ℝ → ℝ := halfLineNeedle (fun _ ↦ (0 : ℝ)) v τ lam
  have ha_nn : 0 ≤ τ - lam := sub_nonneg.mpr hlam.2
  have ha_lt : τ - lam < τ := sub_lt_self τ hlam.1
  have hx_prefix : ∀ t ∈ Icc 0 (τ - lam), x t = 0 := by
    refine blowUp_eq_zero_on_prefix ha_nn (hx_cont.mono Icc_subset_Ici_self) fun t ht ↦ ?_
    rw [hdyn t ht.1]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ τ - lam by simp [ae_iff, measure_singleton]]
      with s hs_ne hs
    rw [uIoc_of_le ht.1] at hs
    simp [u, halfLineNeedle_apply, ((hs.2.trans ht.2).lt_of_ne hs_ne).not_ge]
  have hxa : x (τ - lam) = 0 := hx_prefix (τ - lam) (right_mem_Icc.mpr ha_nn)
  have hfg_loc : IsLocallyPiecewiseContinuousHalfLine (fun s ↦ x s + (x s) ^ 2 + u s) :=
    ((isLocallyPiecewiseContinuousHalfLine_of_continuousOn hx_cont).add
      (isLocallyPiecewiseContinuousHalfLine_of_continuousOn (hx_cont.pow 2))).add
      (halfLineNeedle_isLocallyPiecewiseContinuousHalfLine
        (isLocallyPiecewiseContinuousHalfLine_of_continuousOn continuousOn_const) v τ lam)
  have hdyn_needle : ∀ t ∈ Icc (τ - lam) τ, x t = ∫ s in (τ - lam)..t, (x s + (x s) ^ 2 + v) := by
    intro t ht
    have hsplit : x t - x (τ - lam) = ∫ s in (τ - lam)..t, (x s + (x s) ^ 2 + u s) := by
      rw [hdyn t (ha_nn.trans ht.1), hdyn (τ - lam) ha_nn,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hfg_loc.intervalIntegrable le_rfl ha_nn)
          (hfg_loc.intervalIntegrable ha_nn (ha_nn.trans ht.1))]; ring
    rw [hxa, sub_zero] at hsplit; rw [hsplit]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ τ by simp [ae_iff, measure_singleton]] with s hs_ne hs
    rw [uIoc_of_le ht.1] at hs
    simp [u, halfLineNeedle_apply, show s ∈ Ico (τ - lam) τ from
      ⟨hs.1.le, (hs.2.trans ht.2).lt_of_ne hs_ne⟩]
  have hx_nn_needle : ∀ t ∈ Icc (τ - lam) τ, 0 ≤ x t :=
    blowUp_nonneg_on_needle ha_lt.le hv
      (hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha_nn))) hxa hdyn_needle
  have hxτ_pos : 0 < x τ := by
    have h_int : IntervalIntegrable (fun s ↦ x s + (x s) ^ 2 + v) volume (τ - lam) τ :=
      (((hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha_nn))).add
        ((hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ha_nn))).pow 2)).add
        continuousOn_const).intervalIntegrable_of_Icc ha_lt.le
    have hle := intervalIntegral.integral_mono_on ha_lt.le (intervalIntegrable_const (c := v)) h_int
      fun s hs ↦ by nlinarith [hx_nn_needle s hs, sq_nonneg (x s)]
    rw [hdyn_needle τ (right_mem_Icc.mpr ha_lt.le)]
    have hval : ∫ _ in (τ - lam)..τ, v = v * lam := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith [mul_pos hv hlam.1]
  have hdyn_tail : ∀ t ≥ τ, x t = x τ + ∫ s in τ..t, (x s + (x s) ^ 2) := fun t ht ↦ by
    have hsplit : x t - x τ = ∫ s in τ..t, (x s + (x s) ^ 2 + u s) := by
      rw [hdyn t (hτ.le.trans ht), hdyn τ hτ.le,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hfg_loc.intervalIntegrable le_rfl hτ.le)
          (hfg_loc.intervalIntegrable hτ.le (hτ.le.trans ht))]; ring
    have hcongr : ∫ s in τ..t, (x s + (x s) ^ 2 + u s) = ∫ s in τ..t, (x s + (x s) ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hs
      rw [uIoc_of_le ht] at hs
      simp [u, halfLineNeedle_apply, show s ∉ Ico (τ - lam) τ from fun h ↦ h.2.not_gt hs.1]
    linarith
  have hx_deriv_Ioi : ∀ t > τ, HasDerivAt x (x t + (x t) ^ 2) t := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ x s + (x s) ^ 2
    have hg_cont : ContinuousOn g (Ici τ) :=
      (hx_cont.mono (Ici_subset_Ici.mpr hτ.le)).add
        ((hx_cont.mono (Ici_subset_Ici.mpr hτ.le)).pow 2)
    have hint : IntervalIntegrable g volume τ t :=
      (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le
    have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
      ⟨Ioi τ, Ioi_mem_nhds ht,
        (hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi⟩
    refine ((intervalIntegral.integral_hasDerivAt_right hint hmeas
      ((hg_cont t ht.le).continuousAt (Ici_mem_nhds ht))).const_add (x τ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs; exact hdyn_tail s hs.le
  let T_end : ℝ := τ + 1 / x τ
  have hTend_gt : τ < T_end := by dsimp only [T_end]; linarith [div_pos one_pos hxτ_pos]
  have hx_pos_tail : ∀ t ∈ Icc τ T_end, 0 < x t := by
    intro t ht; by_contra hnp; push Not at hnp
    let S : Set ℝ := {s ∈ Icc τ t | x s ≤ 0}
    have hS_ne : S.Nonempty := ⟨t, ⟨right_mem_Icc.mpr ht.1, hnp⟩⟩
    have hS_bdd : BddBelow S := ⟨τ, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_ge : τ ≤ t₁ := le_csInf hS_ne fun _ hs ↦ hs.1.1
    have ht₁_le : t₁ ≤ t := csInf_le hS_bdd ⟨right_mem_Icc.mpr ht.1, hnp⟩
    have hS_closed : IsClosed S :=
      (hx_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr hτ.le))).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_gt : τ < t₁ := ht₁_ge.lt_of_ne fun heq ↦ hxτ_pos.not_ge (heq ▸ ht₁_mem.2)
    have hx_pos_lt : ∀ s ∈ Ico τ t₁, 0 < x s := fun s hs ↦ by
      by_contra hle; push Not at hle
      linarith [csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_le⟩, hle⟩, hs.2]
    have hmono : MonotoneOn x (Icc τ t₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc τ t₁)
        (hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ.le))) ?_ ?_
      · rw [interior_Icc]
        exact fun s hs ↦ (hx_deriv_Ioi s hs.1).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro s hs; rw [(hx_deriv_Ioi s hs.1).deriv]
        have hpos_s := hx_pos_lt s ⟨hs.1.le, hs.2⟩; positivity
    linarith [hmono (left_mem_Icc.mpr ht₁_gt.le) (right_mem_Icc.mpr ht₁_gt.le) ht₁_gt.le,
      hxτ_pos, ht₁_mem.2]
  let w : ℝ → ℝ := fun t ↦ -(x t)⁻¹ - t
  have hw_cont : ContinuousOn w (Icc τ T_end) :=
    ((hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hτ.le))).inv₀
      (fun t ht ↦ (hx_pos_tail t ht).ne')).neg.sub continuousOn_id
  have hw_deriv : ∀ t ∈ Ioo τ T_end, HasDerivAt w (x t / (x t) ^ 2) t := fun t ht ↦ by
    have hxt_pos := hx_pos_tail t (Ioo_subset_Icc_self ht)
    refine (((hx_deriv_Ioi t ht.1).inv hxt_pos.ne').neg.sub (hasDerivAt_id t)).congr_deriv ?_
    field_simp [hxt_pos.ne']; ring
  have hw_mono : MonotoneOn w (Icc τ T_end) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc τ T_end) hw_cont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht ↦ (hw_deriv t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro t ht; rw [(hw_deriv t ht).deriv]
      exact div_nonneg (hx_pos_tail t (Ioo_subset_Icc_self ht)).le (sq_nonneg _)
  have hw_le : -(x τ)⁻¹ - τ ≤ -(x T_end)⁻¹ - T_end :=
    hw_mono (left_mem_Icc.mpr hTend_gt.le) (right_mem_Icc.mpr hTend_gt.le) hTend_gt.le
  have hinv_pos : 0 < (x T_end)⁻¹ := inv_pos.mpr (hx_pos_tail T_end (right_mem_Icc.mpr hTend_gt.le))
  have hT_eq : T_end = τ + (x τ)⁻¹ := by simp [T_end, one_div]
  linarith

end NeedleAndBlowUp

end Papers.arxiv_2503_07134
