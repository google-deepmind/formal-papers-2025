module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.LambertWBranches

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactly Solvable One-Compartment Decompression Stop Problem

Section 4.7 (`subsec:exact-stop`) of Benjamin Marsh, *The Algorithmic Geometry of Decompression
Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `exactRiskUpper`, `exactRiskKernel`, `exactRiskKernelDeriv`: full-exposure threshold
  $U = q + (M - q)e^{kL}$, integral downstream risk kernel $\Psi_L(x)$, and its three-branch
  derivative (`lem:exact-risk-kernel`).
* `exactRiskKernel_of_le`, `exactRiskKernel_of_mem_Ioo`, `exactRiskKernel_of_ge`,
  `exactRiskKernel_eq`, `hasDerivAt_exactRiskKernel`, `convexOn_exactRiskKernel`,
  `monotone_exactRiskKernel`, `strictMonoOn_exactRiskKernel`: closed-form branches, everywhere
  differentiability, convexity, monotonicity, and strict monotonicity above $M$ when $0 < L$
  (`lem:exact-risk-kernel`).
* `exactDwellCost`, `exactDwellBenefit`, `exactFullExposureState`, `exactPartialHitState`,
  `exactInteriorState`, `exactOptimalState`, `exactOptimalDwell`: scalarized dwell objective
  $J_\lambda(\tau)$, marginal benefit $H_\lambda(x)$, and closed-form optimal state and dwell
  (`thm:exact-one-compartment-dwell`).
* `convexOn_exactDwellCost`, `exactDwellCost_isMinOn_zero_iff`,
  `existsUnique_exactDwellBenefit_eq_one`, `exactInteriorState_mem_Ioo`,
  `exactDwellBenefit_exactInteriorState`, `isMinOn_exactOptimalDwell`,
  `exactOptimalDwell_unique`: convexity, boundary optimality characterization, unique interior
  stationarity root, and unique global optimality on $[0, \infty)$
  (`thm:exact-one-compartment-dwell`).
* `exactRiskCapState`, `exactRiskCapDwell`, `isLeast_exactRiskCapDwell`,
  `monotoneOn_exactOptimalDwell_lam`, `monotoneOn_exactOptimalDwell_len`,
  `antitoneOn_exactRiskCapDwell`: minimum dwell under a risk cap via `Real.lambertWNeg` and
  comparative statics in $\lambda$, $L$, and $\rho$ (`cor:exact-risk-cap-dwell`).

## Source correspondence

* `main.tex`: Section 4.7 (`lem:exact-risk-kernel`,
  `thm:exact-one-compartment-dwell`, `cor:exact-risk-cap-dwell`).

## Formalization notes

None in this module.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Exact Downstream Risk Kernel -/

/-- Full-exposure threshold $U := q + (M - q)e^{kL}$ separating partial ceiling hits from
persistent oversaturation across $[0, L]$. -/
@[expose] noncomputable def exactRiskUpper (k L q M : ℝ) : ℝ :=
  q + (M - q) * Real.exp (k * L)

/-- Definitional unfolding of `exactRiskUpper`. -/
theorem exactRiskUpper_def (k L q M : ℝ) :
    exactRiskUpper k L q M = q + (M - q) * Real.exp (k * L) := rfl

/-- Downstream one-compartment risk kernel
$\Psi_L(x) := \int_0^L \max\bigl(0, (q + (x - q)e^{-kt} - M) / M\bigr)\,dt$. -/
@[expose] noncomputable def exactRiskKernel (k L q M x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L, max 0 ((q + (x - q) * Real.exp (-k * t) - M) / M)

/-- Derivative $\Psi_L'(x)$ of the downstream risk kernel across its three analytic regimes. -/
@[expose] noncomputable def exactRiskKernelDeriv (k L q M x : ℝ) : ℝ :=
  if x ≤ M then 0
  else if x < exactRiskUpper k L q M then (x - M) / (k * M * (x - q))
  else (1 - Real.exp (-k * L)) / (k * M)

/-- Definitional unfolding of `exactRiskKernelDeriv`. -/
theorem exactRiskKernelDeriv_def (k L q M x : ℝ) :
    exactRiskKernelDeriv k L q M x =
      if x ≤ M then 0
      else if x < exactRiskUpper k L q M then (x - M) / (k * M * (x - q))
      else (1 - Real.exp (-k * L)) / (k * M) := rfl

/-- For $k > 0$, $L \ge 0$, and $q < M$, the full-exposure threshold satisfies $M \le U$. -/
theorem exactRiskUpper_ge {k L q M : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M) :
    M ≤ exactRiskUpper k L q M := by
  have hexp : 1 ≤ Real.exp (k * L) := Real.one_le_exp (mul_nonneg hk.le hL)
  have hsub : 0 < M - q := sub_pos.mpr hqM
  dsimp [exactRiskUpper]
  nlinarith

/-- For $k > 0$, $L > 0$, and $q < M$, the full-exposure threshold satisfies $M < U$. -/
theorem exactRiskUpper_gt {k L q M : ℝ} (hk : 0 < k) (hL : 0 < L) (hqM : q < M) :
    M < exactRiskUpper k L q M := by
  have hexp : 1 < Real.exp (k * L) := Real.one_lt_exp_iff.mpr (mul_pos hk hL)
  have hsub : 0 < M - q := sub_pos.mpr hqM
  dsimp [exactRiskUpper]
  nlinarith

private lemma hasDerivAt_riskAntideriv {k q M x : ℝ} (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ ((q - M) * s - (x - q) / k * Real.exp (-k * s)) / M)
      ((q + (x - q) * Real.exp (-k * t) - M) / M) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-k * s)) (Real.exp (-k * t) * (-k)) t := by
    convert (((hasDerivAt_id t).const_mul k).neg).exp using 1
    · ext s; simp [neg_mul]
    · simp [neg_mul]
  have hnum : HasDerivAt (fun s ↦ (q - M) * s - (x - q) / k * Real.exp (-k * s))
      ((q - M) * 1 - (x - q) / k * (Real.exp (-k * t) * (-k))) t :=
    ((hasDerivAt_id t).const_mul (q - M)).sub (hexp.const_mul ((x - q) / k))
  convert hnum.div_const M using 1
  field_simp [hk]
  ring

/-- Below the ceiling ($x \le M$), the downstream risk kernel vanishes identically. -/
theorem exactRiskKernel_of_le {k L q M x : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M)
    (hM : 0 < M) (hx : x ≤ M) : exactRiskKernel k L q M x = 0 := by
  rw [exactRiskKernel]
  have hcongr : EqOn (fun t ↦ max (0 : ℝ) ((q + (x - q) * Real.exp (-k * t) - M) / M))
      (fun _ ↦ 0) (uIcc 0 L) := by
    intro t ht
    rw [uIcc_of_le hL] at ht
    have hle : q + (x - q) * Real.exp (-k * t) - M ≤ 0 := by
      rcases le_or_gt x q with hxq | hxq
      · have hmul : (x - q) * Real.exp (-k * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxq) (Real.exp_pos _).le
        linarith
      · have hexp : Real.exp (-k * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
        nlinarith
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg hle hM.le)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]

/-- On the partial-hit branch $M < x < U$, the downstream risk kernel equals
$\bigl(x - M - (M - q)\log((x - q)/(M - q))\bigr) / (kM)$. -/
theorem exactRiskKernel_of_mem_Ioo {k L q M x : ℝ} (hk : 0 < k) (hqM : q < M) (hM : 0 < M)
    (hxM : M < x) (hxU : x < exactRiskUpper k L q M) :
    exactRiskKernel k L q M x =
      (x - M - (M - q) * Real.log ((x - q) / (M - q))) / (k * M) := by
  have hMq : 0 < M - q := sub_pos.mpr hqM
  have hxq : 0 < x - q := by linarith
  have hrat_gt : 1 < (x - q) / (M - q) := (one_lt_div hMq).mpr (by linarith)
  have hrat_pos : 0 < (x - q) / (M - q) := zero_lt_one.trans hrat_gt
  set h : ℝ := Real.log ((x - q) / (M - q)) / k
  have hh_pos : 0 < h := div_pos (Real.log_pos hrat_gt) hk
  have hh_lt : h < L := by
    have hlt_exp : (x - q) / (M - q) < Real.exp (k * L) := by
      rw [div_lt_iff₀ hMq]
      dsimp [exactRiskUpper] at hxU
      linarith
    have hlog_lt : Real.log ((x - q) / (M - q)) < k * L := by
      simpa [Real.log_exp] using Real.log_lt_log hrat_pos hlt_exp
    exact (div_lt_iff₀ hk).mpr (by linarith)
  have hkh : -k * h = -Real.log ((x - q) / (M - q)) := by
    dsimp [h]
    field_simp [hk.ne']
  have hexp_kh : Real.exp (-k * h) = (M - q) / (x - q) := by
    rw [hkh, Real.exp_neg, Real.exp_log hrat_pos, inv_div]
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun t ↦ max (0 : ℝ) ((q + (x - q) * Real.exp (-k * t) - M) / M)) volume a b := fun a b ↦
    (continuous_const.max (((continuous_const.add
      ((Real.continuous_exp.comp (continuous_id.const_mul (-k))).const_mul (x - q))).sub
      continuous_const).div_const M)).intervalIntegrable a b
  rw [exactRiskKernel, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 h) (hint h L)]
  have h1 : (∫ t in (0 : ℝ)..h, max 0 ((q + (x - q) * Real.exp (-k * t) - M) / M)) =
      (x - M - (M - q) * Real.log ((x - q) / (M - q))) / (k * M) := by
    have hcongr : EqOn (fun t ↦ max (0 : ℝ) ((q + (x - q) * Real.exp (-k * t) - M) / M))
        (fun t ↦ (q + (x - q) * Real.exp (-k * t) - M) / M) (uIcc 0 h) := by
      intro t ht
      rw [uIcc_of_le hh_pos.le] at ht
      have hexp_ge : Real.exp (-k * h) ≤ Real.exp (-k * t) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2])
      rw [hexp_kh] at hexp_ge
      have hmul : M - q ≤ (x - q) * Real.exp (-k * t) := by
        have := mul_le_mul_of_nonneg_left hexp_ge hxq.le
        rwa [mul_div_cancel₀ _ hxq.ne'] at this
      exact max_eq_right (div_nonneg (by linarith) hM.le)
    rw [intervalIntegral.integral_congr hcongr]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_riskAntideriv hk.ne' t)
      (((continuous_const.add ((Real.continuous_exp.comp
        (continuous_id.const_mul (-k))).const_mul (x - q))).sub continuous_const).div_const
        M |>.intervalIntegrable 0 h)
    rw [hftc, hexp_kh]
    simp only [mul_zero, Real.exp_zero]
    dsimp [h]
    field_simp [hk.ne', hM.ne', hxq.ne']
    ring
  have h2 : (∫ t in h..L, max 0 ((q + (x - q) * Real.exp (-k * t) - M) / M)) = 0 := by
    have hcongr : EqOn (fun t ↦ max (0 : ℝ) ((q + (x - q) * Real.exp (-k * t) - M) / M))
        (fun _ ↦ 0) (uIcc h L) := by
      intro t ht
      rw [uIcc_of_le hh_lt.le] at ht
      have hexp_le : Real.exp (-k * t) ≤ Real.exp (-k * h) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1])
      rw [hexp_kh] at hexp_le
      have hmul : (x - q) * Real.exp (-k * t) ≤ M - q := by
        have := mul_le_mul_of_nonneg_left hexp_le hxq.le
        rwa [mul_div_cancel₀ _ hxq.ne'] at this
      exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hM.le)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  rw [h1, h2, add_zero]

/-- On the full-exposure branch $x \ge U$, the downstream risk kernel equals
$(q - M)L / M + (x - q)(1 - e^{-kL}) / (kM)$. -/
theorem exactRiskKernel_of_ge {k L q M x : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M)
    (hM : 0 < M) (hxU : exactRiskUpper k L q M ≤ x) :
    exactRiskKernel k L q M x =
      (q - M) * L / M + (x - q) * (1 - Real.exp (-k * L)) / (k * M) := by
  have hU_ge : M ≤ exactRiskUpper k L q M := exactRiskUpper_ge hk hL hqM
  have hxq : 0 < x - q := by linarith
  have hcongr : EqOn (fun t ↦ max (0 : ℝ) ((q + (x - q) * Real.exp (-k * t) - M) / M))
      (fun t ↦ (q + (x - q) * Real.exp (-k * t) - M) / M) (uIcc 0 L) := by
    intro t ht
    rw [uIcc_of_le hL] at ht
    have hexp_ge : Real.exp (-k * L) ≤ Real.exp (-k * t) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hUx : (M - q) * Real.exp (k * L) ≤ x - q := by
      dsimp [exactRiskUpper] at hxU
      linarith
    have hprod : M - q ≤ (x - q) * Real.exp (-k * t) := by
      calc M - q = (M - q) * Real.exp (k * L) * Real.exp (-k * L) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
        _ ≤ (x - q) * Real.exp (-k * L) :=
            mul_le_mul_of_nonneg_right hUx (Real.exp_pos _).le
        _ ≤ (x - q) * Real.exp (-k * t) :=
            mul_le_mul_of_nonneg_left hexp_ge hxq.le
    exact max_eq_right (div_nonneg (by linarith) hM.le)
  rw [exactRiskKernel, intervalIntegral.integral_congr hcongr]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_riskAntideriv hk.ne' t)
    (((continuous_const.add ((Real.continuous_exp.comp
      (continuous_id.const_mul (-k))).const_mul (x - q))).sub continuous_const).div_const
      M |>.intervalIntegrable 0 L)
  rw [hftc]
  simp only [mul_zero, Real.exp_zero, neg_mul]
  field_simp [hk.ne', hM.ne']
  ring

/-- Three-branch closed-form characterization of $\Psi_L(x)$ across $\mathbb{R}$. -/
theorem exactRiskKernel_eq {k L q M x : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M)
    (hM : 0 < M) :
    exactRiskKernel k L q M x =
      if x ≤ M then 0
      else if x < exactRiskUpper k L q M then
        (x - M - (M - q) * Real.log ((x - q) / (M - q))) / (k * M)
      else (q - M) * L / M + (x - q) * (1 - Real.exp (-k * L)) / (k * M) := by
  split_ifs with hxM hxU
  · exact exactRiskKernel_of_le hk hL hqM hM hxM
  · exact exactRiskKernel_of_mem_Ioo hk hqM hM (not_le.mp hxM) hxU
  · exact exactRiskKernel_of_ge hk hL hqM hM (not_lt.mp hxU)

private lemma hasDerivAt_middle_formula {k q M x : ℝ} (hk : 0 < k) (hqM : q < M) (hM : 0 < M)
    (hxq : q < x) :
    HasDerivAt (fun y ↦ (y - M - (M - q) * Real.log ((y - q) / (M - q))) / (k * M))
      ((x - M) / (k * M * (x - q))) x := by
  have hMq : 0 < M - q := sub_pos.mpr hqM
  have hxq_pos : 0 < x - q := sub_pos.mpr hxq
  have hrat : HasDerivAt (fun y ↦ (y - q) / (M - q)) (1 / (M - q)) x :=
    ((hasDerivAt_id x).sub_const q).div_const (M - q)
  have hlog : HasDerivAt (fun y ↦ Real.log ((y - q) / (M - q)))
      ((1 / (M - q)) / ((x - q) / (M - q))) x :=
    hrat.log (div_pos hxq_pos hMq).ne'
  have hnum : HasDerivAt (fun y ↦ y - M - (M - q) * Real.log ((y - q) / (M - q)))
      (1 - (M - q) * ((1 / (M - q)) / ((x - q) / (M - q)))) x :=
    ((hasDerivAt_id x).sub_const M).sub (hlog.const_mul (M - q))
  convert hnum.div_const (k * M) using 1
  field_simp [hk.ne', hM.ne', hMq.ne', hxq_pos.ne']
  ring

private lemma exactRiskKernel_middle_eq_at_upper {k L q M : ℝ} (hk : 0 < k) (hqM : q < M)
    (hM : 0 < M) :
    (exactRiskUpper k L q M - M -
        (M - q) * Real.log ((exactRiskUpper k L q M - q) / (M - q))) / (k * M) =
      (q - M) * L / M +
        (exactRiskUpper k L q M - q) * (1 - Real.exp (-k * L)) / (k * M) := by
  have hMq : 0 < M - q := sub_pos.mpr hqM
  have hUsub : exactRiskUpper k L q M - q = (M - q) * Real.exp (k * L) := by
    dsimp [exactRiskUpper]; ring
  rw [hUsub, mul_div_cancel_left₀ _ hMq.ne', Real.log_exp]
  dsimp [exactRiskUpper]
  rw [neg_mul, Real.exp_neg]
  field_simp [hk.ne', hM.ne', (Real.exp_pos (k * L)).ne']
  ring

/-- Above $M$, the derivative $\Psi_L'(x)$ equals the minimum of the partial-hit and
full-exposure marginal slopes. -/
theorem exactRiskKernelDeriv_eq_min_of_gt {k L q M x : ℝ} (hk : 0 < k) (hqM : q < M)
    (hM : 0 < M) (hxM : M < x) :
    exactRiskKernelDeriv k L q M x =
      min ((x - M) / (k * M * (x - q))) ((1 - Real.exp (-k * L)) / (k * M)) := by
  have hxq : 0 < x - q := by linarith
  have hkM : 0 < k * M := mul_pos hk hM
  have hdiff : (1 - Real.exp (-k * L)) / (k * M) - (x - M) / (k * M * (x - q)) =
      ((M - q) - (x - q) * Real.exp (-k * L)) / (k * M * (x - q)) := by
    field_simp [hk.ne', hM.ne', hxq.ne']
    ring
  rw [exactRiskKernelDeriv, ite_eq_right (not_le.mpr hxM)]
  split_ifs with hxU
  · symm
    refine min_eq_left ?_
    have hlt : (x - q) * Real.exp (-k * L) < M - q := by
      dsimp [exactRiskUpper] at hxU
      calc (x - q) * Real.exp (-k * L) <
            (M - q) * Real.exp (k * L) * Real.exp (-k * L) :=
            mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
        _ = M - q := by rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
    have hpos : 0 ≤ (1 - Real.exp (-k * L)) / (k * M) - (x - M) / (k * M * (x - q)) := by
      rw [hdiff]
      exact div_nonneg (by linarith) (mul_pos hkM hxq).le
    linarith
  · symm
    refine min_eq_right ?_
    have hge : M - q ≤ (x - q) * Real.exp (-k * L) := by
      have hxU' : exactRiskUpper k L q M ≤ x := not_lt.mp hxU
      dsimp [exactRiskUpper] at hxU'
      calc M - q = (M - q) * Real.exp (k * L) * Real.exp (-k * L) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
        _ ≤ (x - q) * Real.exp (-k * L) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hneg : (1 - Real.exp (-k * L)) / (k * M) - (x - M) / (k * M * (x - q)) ≤ 0 := by
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (mul_pos hkM hxq).le
    linarith

/-- Everywhere differentiability of the downstream risk kernel $\Psi_L$ on $\mathbb{R}$ with
derivative `exactRiskKernelDeriv`. -/
theorem hasDerivAt_exactRiskKernel {k L q M : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M)
    (hM : 0 < M) (x : ℝ) :
    HasDerivAt (exactRiskKernel k L q M) (exactRiskKernelDeriv k L q M x) x := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hzero : exactRiskKernel k 0 q M = fun _ ↦ 0 := by
      ext y
      rw [exactRiskKernel, intervalIntegral.integral_same]
    have hdzero : exactRiskKernelDeriv k 0 q M x = 0 := by
      simp only [exactRiskKernelDeriv, exactRiskUpper, mul_zero, Real.exp_zero]
      split_ifs with hxM hxU
      · rfl
      · exfalso; linarith
      · simp
    rw [hzero, hdzero]
    exact hasDerivAt_const x 0
  · have hMU : M < exactRiskUpper k L q M := exactRiskUpper_gt hk hL_pos hqM
    have hMq : 0 < M - q := sub_pos.mpr hqM
    have hg3 : ∀ y, HasDerivAt
        (fun z ↦ (q - M) * L / M + (z - q) * (1 - Real.exp (-k * L)) / (k * M))
        ((1 - Real.exp (-k * L)) / (k * M)) y := fun y ↦ by
      have h1 : HasDerivAt (fun z ↦ (z - q) * ((1 - Real.exp (-k * L)) / (k * M)))
          (1 * ((1 - Real.exp (-k * L)) / (k * M))) y :=
        ((hasDerivAt_id y).sub_const q).mul_const _
      convert (h1.const_add ((q - M) * L / M)) using 1
      · ext z; ring
      · ring
    rcases lt_trichotomy x M with hxM | hxeq | hxM
    · have hd : exactRiskKernelDeriv k L q M x = 0 := ite_eq_left hxM.le
      rw [hd]
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hxM] with y hy
      exact exactRiskKernel_of_le hk hL_pos.le hqM hM hy.le
    · have hd : exactRiskKernelDeriv k L q M x = 0 := by
        rw [exactRiskKernelDeriv, ite_eq_left hxeq.le]
      rw [hd, hxeq, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := M)]
      refine HasDerivWithinAt.union ?_ ?_
      · refine (hasDerivAt_const M (0 : ℝ)).hasDerivWithinAt.congr
          (fun y hy ↦ exactRiskKernel_of_le hk hL_pos.le hqM hM hy)
          (exactRiskKernel_of_le hk hL_pos.le hqM hM le_rfl)
      · have hmid := (hasDerivAt_middle_formula hk hqM hM hqM).hasDerivWithinAt (s := Ici M)
        have hmid0 : (M - M) / (k * M * (M - q)) = 0 := by simp
        rw [hmid0] at hmid
        refine hmid.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Iio_mem_nhds hMU))] with y hy
          rcases eq_or_lt_of_le hy.1 with hyeq | hyM
          · rw [← hyeq, exactRiskKernel_of_le hk hL_pos.le hqM hM le_rfl, div_self hMq.ne',
              Real.log_one]
            simp
          · exact exactRiskKernel_of_mem_Ioo hk hqM hM hyM hy.2
        · simp [exactRiskKernel_of_le hk hL_pos.le hqM hM le_rfl]
    · set U := exactRiskUpper k L q M
      rcases lt_trichotomy x U with hxU | hxeq | hxU
      · have hd : exactRiskKernelDeriv k L q M x = (x - M) / (k * M * (x - q)) := by
          rw [exactRiskKernelDeriv, ite_eq_right (not_le.mpr hxM), ite_eq_left hxU]
        rw [hd]
        refine (hasDerivAt_middle_formula hk hqM hM (hqM.trans hxM)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hxM hxU] with y hy
        exact exactRiskKernel_of_mem_Ioo hk hqM hM hy.1 hy.2
      · have hd : exactRiskKernelDeriv k L q M x = (1 - Real.exp (-k * L)) / (k * M) := by
          rw [hxeq, exactRiskKernelDeriv, ite_eq_right (not_le.mpr hMU), ite_eq_right (lt_irrefl U)]
        have hslope_eq : (U - M) / (k * M * (U - q)) = (1 - Real.exp (-k * L)) / (k * M) := by
          have hUq : U - q = (M - q) * Real.exp (k * L) := by dsimp [U, exactRiskUpper]; ring
          have hUM : U - M = (M - q) * (Real.exp (k * L) - 1) := by
            dsimp [U, exactRiskUpper]; ring
          rw [hUq, hUM, neg_mul, Real.exp_neg]
          field_simp [hk.ne', hM.ne', hMq.ne', (Real.exp_pos (k * L)).ne']
        rw [hd, hxeq, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := U)]
        refine HasDerivWithinAt.union ?_ ?_
        · have hmid := (hasDerivAt_middle_formula hk hqM hM (hqM.trans hMU)).hasDerivWithinAt
            (s := Iic U)
          rw [hslope_eq] at hmid
          refine hmid.congr_of_eventuallyEq ?_ ?_
          · filter_upwards [Filter.inter_mem self_mem_nhdsWithin
              (nhdsWithin_le_nhds (Ioi_mem_nhds hMU))] with y hy
            rcases eq_or_lt_of_le hy.1 with hyeq | hyU
            · rw [hyeq, exactRiskKernel_of_ge hk hL_pos.le hqM hM le_rfl,
                exactRiskKernel_middle_eq_at_upper hk hqM hM]
            · exact exactRiskKernel_of_mem_Ioo hk hqM hM hy.2 hyU
          · rw [exactRiskKernel_of_ge hk hL_pos.le hqM hM le_rfl,
              exactRiskKernel_middle_eq_at_upper hk hqM hM]
        · refine (hg3 U).hasDerivWithinAt.congr
            (fun y hy ↦ exactRiskKernel_of_ge hk hL_pos.le hqM hM hy)
            (exactRiskKernel_of_ge hk hL_pos.le hqM hM le_rfl)
      · have hd : exactRiskKernelDeriv k L q M x =
            (1 - Real.exp (-k * L)) / (k * M) := by
          rw [exactRiskKernelDeriv, ite_eq_right (not_le.mpr hxM), ite_eq_right (not_lt.mpr hxU.le)]
        rw [hd]
        refine (hg3 x).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hxU] with y hy
        exact exactRiskKernel_of_ge hk hL_pos.le hqM hM hy.le

/-- Nonnegativity of the derivative $\Psi_L'(x)$. -/
theorem exactRiskKernelDeriv_nonneg {k L q M x : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M)
    (hM : 0 < M) : 0 ≤ exactRiskKernelDeriv k L q M x := by
  dsimp [exactRiskKernelDeriv]
  split_ifs with hxM hxU
  · exact le_rfl
  · have hxM' : M < x := not_le.mp hxM
    exact div_nonneg (by linarith) (mul_pos (mul_pos hk hM) (by linarith)).le
  · refine div_nonneg ?_ (mul_pos hk hM).le
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -k * L ≤ 0)]

/-- Strict positivity of $\Psi_L'(x)$ for $x > M$ when $L > 0$. -/
theorem exactRiskKernelDeriv_pos {k L q M x : ℝ} (hk : 0 < k) (hL : 0 < L) (hqM : q < M)
    (hM : 0 < M) (hxM : M < x) : 0 < exactRiskKernelDeriv k L q M x := by
  rw [exactRiskKernelDeriv_eq_min_of_gt hk hqM hM hxM, lt_min_iff]
  refine ⟨div_pos (by linarith) (mul_pos (mul_pos hk hM) (by linarith)), ?_⟩
  refine div_pos ?_ (mul_pos hk hM)
  linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -k * L < 0)]

/-- Monotonicity of the derivative $\Psi_L'$ on $\mathbb{R}$. -/
theorem monotone_exactRiskKernelDeriv {k L q M : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M)
    (hM : 0 < M) : Monotone (exactRiskKernelDeriv k L q M) := by
  intro x y hxy
  rcases le_or_gt x M with hxM | hxM
  · rw [exactRiskKernelDeriv, ite_eq_left hxM]
    exact exactRiskKernelDeriv_nonneg hk hL hqM hM
  · have hyM : M < y := hxM.trans_le hxy
    rw [exactRiskKernelDeriv_eq_min_of_gt hk hqM hM hxM,
      exactRiskKernelDeriv_eq_min_of_gt hk hqM hM hyM]
    refine min_le_min ?_ le_rfl
    have hxq : 0 < x - q := by linarith
    have hyq : 0 < y - q := by linarith
    have hdiff : (y - M) / (k * M * (y - q)) - (x - M) / (k * M * (x - q)) =
        (M - q) * (y - x) / (k * M * (x - q) * (y - q)) := by
      field_simp [hk.ne', hM.ne', hxq.ne', hyq.ne']
      ring
    have hnonneg : 0 ≤ (y - M) / (k * M * (y - q)) - (x - M) / (k * M * (x - q)) := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith))
        (mul_pos (mul_pos (mul_pos hk hM) hxq) hyq).le
    linarith

/-- Convexity of the downstream risk kernel $\Psi_L$ on $\mathbb{R}$. -/
theorem convexOn_exactRiskKernel {k L q M : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M)
    (hM : 0 < M) : ConvexOn ℝ Set.univ (exactRiskKernel k L q M) := by
  have hdiff : Differentiable ℝ (exactRiskKernel k L q M) := fun x ↦
    (hasDerivAt_exactRiskKernel hk hL hqM hM x).differentiableAt
  have hderiv : deriv (exactRiskKernel k L q M) = exactRiskKernelDeriv k L q M := by
    ext x
    exact (hasDerivAt_exactRiskKernel hk hL hqM hM x).deriv
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  rw [hderiv]
  exact (monotone_exactRiskKernelDeriv hk hL hqM hM).monotoneOn _

/-- Monotonicity of the downstream risk kernel $\Psi_L$ on $\mathbb{R}$. -/
theorem monotone_exactRiskKernel {k L q M : ℝ} (hk : 0 < k) (hL : 0 ≤ L) (hqM : q < M)
    (hM : 0 < M) : Monotone (exactRiskKernel k L q M) := by
  refine monotone_of_deriv_nonneg (fun x ↦
    (hasDerivAt_exactRiskKernel hk hL hqM hM x).differentiableAt) fun x ↦ ?_
  rw [(hasDerivAt_exactRiskKernel hk hL hqM hM x).deriv]
  exact exactRiskKernelDeriv_nonneg hk hL hqM hM

/-- Strict monotonicity of the downstream risk kernel $\Psi_L$ on $[M, \infty)$ when $L > 0$. -/
theorem strictMonoOn_exactRiskKernel {k L q M : ℝ} (hk : 0 < k) (hL : 0 < L) (hqM : q < M)
    (hM : 0 < M) : StrictMonoOn (exactRiskKernel k L q M) (Set.Ici M) := by
  have hdiff : Differentiable ℝ (exactRiskKernel k L q M) := fun x ↦
    (hasDerivAt_exactRiskKernel hk hL.le hqM hM x).differentiableAt
  refine strictMonoOn_of_deriv_pos (convex_Ici M) hdiff.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [(hasDerivAt_exactRiskKernel hk hL.le hqM hM x).deriv]
  exact exactRiskKernelDeriv_pos hk hL hqM hM hx

/-! ## Exact Optimal Dwell -/

/-- Scalarized upstream dwell cost
$J_\lambda(\tau) := \tau + \lambda \Psi_L\bigl(x_\infty + (x_0 - x_\infty)e^{-k\tau}\bigr)$. -/
@[expose] noncomputable def exactDwellCost (k L q M xInf x0 lam tau : ℝ) : ℝ :=
  tau + lam * exactRiskKernel k L q M (xInf + (x0 - xInf) * Real.exp (-k * tau))

/-- Marginal dwell benefit $H_\lambda(x) := \lambda k (x - x_\infty)\Psi_L'(x)$. -/
@[expose] noncomputable def exactDwellBenefit (k L q M xInf lam x : ℝ) : ℝ :=
  lam * k * (x - xInf) * exactRiskKernelDeriv k L q M x

/-- Stationary state $x_F := x_\infty + M / \bigl(\lambda (1 - e^{-kL})\bigr)$ on the
full-exposure branch. -/
@[expose] noncomputable def exactFullExposureState (k L M xInf lam : ℝ) : ℝ :=
  xInf + M / (lam * (1 - Real.exp (-k * L)))

/-- Stationary state solving $(x - x_\infty)(x - M) = (M / \lambda)(x - q)$ above $M$ on the
partial-hit branch. -/
@[expose] noncomputable def exactPartialHitState (q M xInf lam : ℝ) : ℝ :=
  (xInf + M + M / lam +
    Real.sqrt ((xInf + M + M / lam) ^ 2 - 4 * (xInf * M + M / lam * q))) / 2

/-- Closed-form interior stationary state $x_\lambda^\star \in (M, x_0)$ when
$H_\lambda(x_0) > 1$. -/
@[expose] noncomputable def exactInteriorState (k L q M xInf x0 lam : ℝ) : ℝ :=
  if exactRiskUpper k L q M ≤ x0 ∧
      exactRiskUpper k L q M ≤ exactFullExposureState k L M xInf lam then
    exactFullExposureState k L M xInf lam
  else exactPartialHitState q M xInf lam

/-- Optimal post-dwell entry state across boundary and interior regimes. -/
@[expose] noncomputable def exactOptimalState (k L q M xInf x0 lam : ℝ) : ℝ :=
  if exactDwellBenefit k L q M xInf lam x0 ≤ 1 then x0
  else exactInteriorState k L q M xInf x0 lam

/-- Optimal scalarized upstream dwell $\tau_\lambda^\star \ge 0$. -/
@[expose] noncomputable def exactOptimalDwell (k L q M xInf x0 lam : ℝ) : ℝ :=
  if exactDwellBenefit k L q M xInf lam x0 ≤ 1 then 0
  else (1 / k) * Real.log ((x0 - xInf) / (exactInteriorState k L q M xInf x0 lam - xInf))

/-- Definitional unfolding of `exactDwellBenefit`. -/
theorem exactDwellBenefit_def (k L q M xInf lam x : ℝ) :
    exactDwellBenefit k L q M xInf lam x =
      lam * k * (x - xInf) * exactRiskKernelDeriv k L q M x := rfl

/-- Definitional unfolding of `exactFullExposureState`. -/
theorem exactFullExposureState_def (k L M xInf lam : ℝ) :
    exactFullExposureState k L M xInf lam = xInf + M / (lam * (1 - Real.exp (-k * L))) := rfl

/-- Definitional unfolding of `exactPartialHitState`. -/
theorem exactPartialHitState_def (q M xInf lam : ℝ) :
    exactPartialHitState q M xInf lam =
      (xInf + M + M / lam +
        Real.sqrt ((xInf + M + M / lam) ^ 2 - 4 * (xInf * M + M / lam * q))) / 2 := rfl

/-- Definitional unfolding of `exactInteriorState`. -/
theorem exactInteriorState_def (k L q M xInf x0 lam : ℝ) :
    exactInteriorState k L q M xInf x0 lam =
      if exactRiskUpper k L q M ≤ x0 ∧
          exactRiskUpper k L q M ≤ exactFullExposureState k L M xInf lam then
        exactFullExposureState k L M xInf lam
      else exactPartialHitState q M xInf lam := rfl

/-- Definitional unfolding of `exactOptimalState`. -/
theorem exactOptimalState_def (k L q M xInf x0 lam : ℝ) :
    exactOptimalState k L q M xInf x0 lam =
      if exactDwellBenefit k L q M xInf lam x0 ≤ 1 then x0
      else exactInteriorState k L q M xInf x0 lam := rfl

/-- Differentiability of $J_\lambda(\tau)$ with derivative $1 - H_\lambda(x(\tau))$. -/
theorem hasDerivAt_exactDwellCost {k L q M xInf x0 lam : ℝ} (hk : 0 < k) (hL : 0 ≤ L)
    (hqM : q < M) (hM : 0 < M) (tau : ℝ) :
    HasDerivAt (exactDwellCost k L q M xInf x0 lam)
      (1 - exactDwellBenefit k L q M xInf lam
        (xInf + (x0 - xInf) * Real.exp (-k * tau))) tau := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-k * s)) (Real.exp (-k * tau) * (-k)) tau := by
    convert (((hasDerivAt_id tau).const_mul k).neg).exp using 1
    · ext s; simp [neg_mul]
    · simp [neg_mul]
  have hstate : HasDerivAt (fun s ↦ xInf + (x0 - xInf) * Real.exp (-k * s))
      ((x0 - xInf) * (Real.exp (-k * tau) * (-k))) tau :=
    (hexp.const_mul (x0 - xInf)).const_add xInf
  have hpsi := (hasDerivAt_exactRiskKernel hk hL hqM hM
    (xInf + (x0 - xInf) * Real.exp (-k * tau))).comp tau hstate
  exact ((hasDerivAt_id' tau).add (hpsi.const_mul lam)).congr_deriv (by
    dsimp [exactDwellBenefit]; ring)

/-- Monotonicity of $H_\lambda$ on $\mathbb{R}$ when $x_\infty < M$ and $\lambda \ge 0$. -/
theorem monotone_exactDwellBenefit {k L q M xInf lam : ℝ} (hk : 0 < k) (hL : 0 ≤ L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hlam : 0 ≤ lam) :
    Monotone (exactDwellBenefit k L q M xInf lam) := by
  intro x y hxy
  rcases le_or_gt x M with hxM | hxM
  · have hx0 : exactDwellBenefit k L q M xInf lam x = 0 := by
      simp [exactDwellBenefit, exactRiskKernelDeriv, hxM]
    rw [hx0]
    rcases le_or_gt y M with hyM | hyM
    · simp [exactDwellBenefit, exactRiskKernelDeriv, hyM]
    · exact mul_nonneg (mul_nonneg (mul_nonneg hlam hk.le) (by linarith))
        (exactRiskKernelDeriv_nonneg hk hL hqM hM)
  · have hyM : M < y := hxM.trans_le hxy
    have hdx_nonneg : 0 ≤ exactRiskKernelDeriv k L q M x :=
      exactRiskKernelDeriv_nonneg hk hL hqM hM
    have hd_le : exactRiskKernelDeriv k L q M x ≤ exactRiskKernelDeriv k L q M y :=
      monotone_exactRiskKernelDeriv hk hL hqM hM hxy
    dsimp [exactDwellBenefit]
    have hprod : (x - xInf) * exactRiskKernelDeriv k L q M x ≤
        (y - xInf) * exactRiskKernelDeriv k L q M y :=
      mul_le_mul (by linarith) hd_le hdx_nonneg (by linarith)
    rw [mul_assoc (lam * k), mul_assoc (lam * k)]
    exact mul_le_mul_of_nonneg_left hprod (mul_nonneg hlam hk.le)

/-- Strict monotonicity of $H_\lambda$ on $[M, \infty)$ when $L > 0$ and $\lambda > 0$. -/
theorem strictMonoOn_exactDwellBenefit {k L q M xInf lam : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hlam : 0 < lam) :
    StrictMonoOn (exactDwellBenefit k L q M xInf lam) (Set.Ici M) := by
  intro x hx y hy hxy
  have hyM : M < y := lt_of_le_of_lt hx hxy
  have hdy_pos : 0 < exactRiskKernelDeriv k L q M y :=
    exactRiskKernelDeriv_pos hk hL hqM hM hyM
  have hdx_nonneg : 0 ≤ exactRiskKernelDeriv k L q M x :=
    exactRiskKernelDeriv_nonneg hk hL.le hqM hM
  have hd_le : exactRiskKernelDeriv k L q M x ≤ exactRiskKernelDeriv k L q M y :=
    monotone_exactRiskKernelDeriv hk hL.le hqM hM hxy.le
  dsimp [exactDwellBenefit]
  rw [mul_assoc (lam * k), mul_assoc (lam * k)]
  refine mul_lt_mul_of_pos_left ?_ (mul_pos hlam hk)
  calc (x - xInf) * exactRiskKernelDeriv k L q M x
      ≤ (x - xInf) * exactRiskKernelDeriv k L q M y :=
        mul_le_mul_of_nonneg_left hd_le (by linarith [mem_Ici.mp hx])
    _ < (y - xInf) * exactRiskKernelDeriv k L q M y :=
        mul_lt_mul_of_pos_right (by linarith) hdy_pos

/-- Convexity of the scalarized dwell objective $J_\lambda$ on $[0, \infty)$. -/
theorem convexOn_exactDwellCost {k L q M xInf x0 lam : ℝ} (hk : 0 < k) (hL : 0 ≤ L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam) :
    ConvexOn ℝ (Set.Ici 0) (exactDwellCost k L q M xInf x0 lam) := by
  have hdiff : Differentiable ℝ (exactDwellCost k L q M xInf x0 lam) := fun t ↦
    (hasDerivAt_exactDwellCost hk hL hqM hM t).differentiableAt
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun s _ t _ hst ↦ ?_
  rw [(hasDerivAt_exactDwellCost hk hL hqM hM s).deriv,
    (hasDerivAt_exactDwellCost hk hL hqM hM t).deriv]
  have hst_state : xInf + (x0 - xInf) * Real.exp (-k * t) ≤
      xInf + (x0 - xInf) * Real.exp (-k * s) := by
    have hexp : Real.exp (-k * t) ≤ Real.exp (-k * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hdiff_x : 0 < x0 - xInf := by linarith
    nlinarith
  linarith [monotone_exactDwellBenefit hk hL hqM hM hxInf hlam.le hst_state]

/-- When $H_\lambda(x_0) \le 1$, zero dwell strictly dominates every positive dwell. -/
theorem exactDwellCost_zero_lt_of_benefit_le_one {k L q M xInf x0 lam tau : ℝ} (hk : 0 < k)
    (hL : 0 < L) (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam)
    (hH : exactDwellBenefit k L q M xInf lam x0 ≤ 1) (htau : 0 < tau) :
    exactDwellCost k L q M xInf x0 lam 0 < exactDwellCost k L q M xInf x0 lam tau := by
  have hdiff : Differentiable ℝ (exactDwellCost k L q M xInf x0 lam) := fun t ↦
    (hasDerivAt_exactDwellCost hk hL.le hqM hM t).differentiableAt
  have hsm : StrictMonoOn (exactDwellCost k L q M xInf x0 lam) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hdiff.continuous.continuousOn fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hasDerivAt_exactDwellCost hk hL.le hqM hM s).deriv]
    set xs := xInf + (x0 - xInf) * Real.exp (-k * s)
    have hxs_lt : xs < x0 := by
      have hexp : Real.exp (-k * s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mem_Ioi.mp hs])
      dsimp [xs]; nlinarith
    rcases lt_or_ge xs M with hxsM | hxsM
    · have h0 : exactDwellBenefit k L q M xInf lam xs = 0 := by
        simp [exactDwellBenefit, exactRiskKernelDeriv, hxsM.le]
      linarith
    · have hlt := strictMonoOn_exactDwellBenefit hk hL hqM hM hxInf hlam hxsM hx0.le hxs_lt
      linarith
  exact hsm self_mem_Ici htau.le htau

/-- Boundary optimality characterization: $H_\lambda(x_0) \le 1$ if and only if $\tau = 0$
minimizes $J_\lambda$ on $[0, \infty)$. -/
theorem exactDwellCost_isMinOn_zero_iff {k L q M xInf x0 lam : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam) :
    exactDwellBenefit k L q M xInf lam x0 ≤ 1 ↔
      IsMinOn (exactDwellCost k L q M xInf x0 lam) (Set.Ici 0) 0 := by
  constructor
  · intro hH tau htau
    rcases eq_or_lt_of_le (mem_Ici.mp htau) with rfl | hpos
    · exact le_rfl
    · exact (exactDwellCost_zero_lt_of_benefit_le_one hk hL hqM hM hxInf hx0 hlam hH hpos).le
  · intro hmin
    by_contra hgt
    push Not at hgt
    have hneg : 1 - exactDwellBenefit k L q M xInf lam x0 < 0 := by linarith
    have hd0 := (hasDerivAt_exactDwellCost (xInf := xInf) (x0 := x0) (lam := lam)
      hk hL.le hqM hM 0).tendsto_slope_zero_right
    have hlim : Filter.Tendsto (fun t : ℝ ↦
        (exactDwellCost k L q M xInf x0 lam t - exactDwellCost k L q M xInf x0 lam 0) / t)
        (𝓝[>] 0) (𝓝 (1 - exactDwellBenefit k L q M xInf lam x0)) := by
      simpa only [zero_add, mul_zero, Real.exp_zero, mul_one, add_sub_cancel, smul_eq_mul,
        inv_mul_eq_div] using hd0
    have hev_neg := hlim.eventually (gt_mem_nhds hneg)
    have hmem : (Ioo 0 1 : Set ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun y hy ↦ ⟨hy.2, hy.1⟩⟩
    obtain ⟨t, ht1, ht2⟩ := (hev_neg.and hmem).exists
    have ht_pos : 0 < t := ht2.1
    have hge : 0 ≤ (exactDwellCost k L q M xInf x0 lam t -
        exactDwellCost k L q M xInf x0 lam 0) / t :=
      div_nonneg (sub_nonneg.mpr (hmin ht_pos.le)) ht_pos.le
    linarith

private lemma exactPartialHitState_gt_M {q M xInf lam : ℝ} (hqM : q < M) (hM : 0 < M)
    (hlam : 0 < lam) : M < exactPartialHitState q M xInf lam := by
  set B := xInf + M + M / lam
  set C := xInf * M + M / lam * q
  have hdisc_id : B ^ 2 - 4 * C = (xInf - M + M / lam) ^ 2 + 4 * (M / lam) * (M - q) := by
    dsimp [B, C]; ring
  have hterm_pos : 0 < 4 * (M / lam) * (M - q) :=
    mul_pos (mul_pos (by norm_num) (div_pos hM hlam)) (sub_pos.mpr hqM)
  have hsq_lt : (M - xInf - M / lam) ^ 2 < B ^ 2 - 4 * C := by
    rw [hdisc_id]
    have heq : (M - xInf - M / lam) ^ 2 = (xInf - M + M / lam) ^ 2 := by ring
    linarith
  have hlt_sqrt : M - xInf - M / lam < Real.sqrt (B ^ 2 - 4 * C) := by
    rcases le_or_gt (M - xInf - M / lam) 0 with hle | hgt
    · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) hsq_lt))
    · exact (Real.lt_sqrt hgt.le).mpr hsq_lt
  have hB : B + (M - xInf - M / lam) = 2 * M := by dsimp [B]; ring
  dsimp [exactPartialHitState]
  linarith

private lemma exactPartialHitState_quad {q M xInf lam : ℝ} (hqM : q < M) (hM : 0 < M)
    (hlam : 0 < lam) :
    (exactPartialHitState q M xInf lam - xInf) * (exactPartialHitState q M xInf lam - M) =
      M / lam * (exactPartialHitState q M xInf lam - q) := by
  set B := xInf + M + M / lam
  set C := xInf * M + M / lam * q
  have hdisc_nonneg : 0 ≤ B ^ 2 - 4 * C := by
    have hdisc_id : B ^ 2 - 4 * C = (xInf - M + M / lam) ^ 2 + 4 * (M / lam) * (M - q) := by
      dsimp [B, C]; ring
    rw [hdisc_id]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (div_pos hM hlam).le) (sub_pos.mpr hqM).le)
  have hsq : (Real.sqrt (B ^ 2 - 4 * C)) ^ 2 = B ^ 2 - 4 * C := Real.sq_sqrt hdisc_nonneg
  set xQ := exactPartialHitState q M xInf lam
  have hxQ : 2 * xQ - B = Real.sqrt (B ^ 2 - 4 * C) := by
    dsimp [xQ, exactPartialHitState, B, C]; ring
  have hquad : (2 * xQ - B) ^ 2 = B ^ 2 - 4 * C := by rw [hxQ, hsq]
  dsimp [B, C] at hquad
  linarith

private lemma exactPartialHitState_lt_of_quad_pos {q M xInf lam y : ℝ} (hqM : q < M)
    (hM : 0 < M) (hlam : 0 < lam) (hyM : M < y)
    (hpos : M / lam * (y - q) < (y - xInf) * (y - M)) :
    exactPartialHitState q M xInf lam < y := by
  set xQ := exactPartialHitState q M xInf lam
  have hxQM : M < xQ := exactPartialHitState_gt_M hqM hM hlam
  have hroot := @exactPartialHitState_quad q M xInf lam hqM hM hlam
  by_contra hle
  push Not at hle
  set B := xInf + M + M / lam
  set C := xInf * M + M / lam * q
  have hsum : B < y + xQ := by
    have hBM : B = 2 * M + (xInf - M + M / lam) := by dsimp [B]; ring
    set D := B ^ 2 - 4 * C
    have hdisc_id : D = (xInf - M + M / lam) ^ 2 + 4 * (M / lam) * (M - q) := by
      dsimp [D, B, C]; ring
    have hgt : xInf - M + M / lam < Real.sqrt D := by
      have hsq : (xInf - M + M / lam) ^ 2 < D := by
        rw [hdisc_id]
        linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (div_pos hM hlam))
          (sub_pos.mpr hqM)]
      rcases le_or_gt (xInf - M + M / lam) 0 with hneg | hpos'
      · exact lt_of_le_of_lt hneg (Real.sqrt_pos.mpr (lt_of_le_of_lt (sq_nonneg _) hsq))
      · exact (Real.lt_sqrt hpos'.le).mpr hsq
    have hxQB : 2 * xQ = B + Real.sqrt D := by dsimp [xQ, exactPartialHitState, D, B, C]; ring
    linarith
  have hdiff_quad : (y - xInf) * (y - M) - M / lam * (y - q) -
      ((xQ - xInf) * (xQ - M) - M / lam * (xQ - q)) = (y - xQ) * (y + xQ - B) := by
    dsimp [B]; ring
  have hnonpos : (y - xQ) * (y + xQ - B) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  linarith

/-- Explicit full-exposure branch reduction of `exactInteriorState`. -/
theorem exactInteriorState_of_fullExposure {k L q M xInf x0 lam : ℝ}
    (hx0U : exactRiskUpper k L q M ≤ x0)
    (hxFU : exactRiskUpper k L q M ≤ exactFullExposureState k L M xInf lam) :
    exactInteriorState k L q M xInf x0 lam = exactFullExposureState k L M xInf lam :=
  ite_eq_left ⟨hx0U, hxFU⟩

/-- Explicit partial-hit branch reduction of `exactInteriorState`. -/
theorem exactInteriorState_of_not_fullExposure {k L q M xInf x0 lam : ℝ}
    (h : ¬ (exactRiskUpper k L q M ≤ x0 ∧
      exactRiskUpper k L q M ≤ exactFullExposureState k L M xInf lam)) :
    exactInteriorState k L q M xInf x0 lam = exactPartialHitState q M xInf lam :=
  ite_eq_right h

/-- When $H_\lambda(x_0) > 1$, `exactInteriorState` lies strictly in $(M, x_0)$ and solves
$H_\lambda(x_\lambda^\star) = 1$. -/
theorem exactInteriorState_mem_Ioo_and_benefit_eq_one {k L q M xInf x0 lam : ℝ} (hk : 0 < k)
    (hL : 0 < L) (hqM : q < M) (hM : 0 < M) (_hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam)
    (hH : 1 < exactDwellBenefit k L q M xInf lam x0) :
    exactInteriorState k L q M xInf x0 lam ∈ Set.Ioo M x0 ∧
      exactDwellBenefit k L q M xInf lam (exactInteriorState k L q M xInf x0 lam) = 1 := by
  set U := exactRiskUpper k L q M
  set xF := exactFullExposureState k L M xInf lam
  have hMU : M < U := exactRiskUpper_gt hk hL hqM
  have hexp_lt : Real.exp (-k * L) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1exp : 0 < 1 - Real.exp (-k * L) := by linarith
  by_cases hfull : U ≤ x0 ∧ U ≤ xF
  · rw [exactInteriorState_of_fullExposure hfull.1 hfull.2]
    have hx0_deriv : exactRiskKernelDeriv k L q M x0 = (1 - Real.exp (-k * L)) / (k * M) := by
      rw [exactRiskKernelDeriv, ite_eq_right (not_le.mpr hx0), ite_eq_right (not_lt.mpr hfull.1)]
    have hx0_ben : exactDwellBenefit k L q M xInf lam x0 =
        lam * (x0 - xInf) * (1 - Real.exp (-k * L)) / M := by
      rw [exactDwellBenefit, hx0_deriv]
      field_simp [hk.ne', hM.ne']
    have hxF_sub : xF - xInf = M / (lam * (1 - Real.exp (-k * L))) := by
      dsimp [xF, exactFullExposureState]; ring
    have hxF_lt : xF < x0 := by
      rw [hx0_ben, lt_div_iff₀ hM] at hH
      have h1 : M / (lam * (1 - Real.exp (-k * L))) < x0 - xInf := by
        rw [div_lt_iff₀ (mul_pos hlam h1exp)]
        linarith
      linarith
    have hxF_gt : M < xF := lt_of_lt_of_le hMU hfull.2
    have hxF_deriv : exactRiskKernelDeriv k L q M xF = (1 - Real.exp (-k * L)) / (k * M) := by
      rw [exactRiskKernelDeriv, ite_eq_right (not_le.mpr hxF_gt),
        ite_eq_right (not_lt.mpr hfull.2)]
    refine ⟨⟨hxF_gt, hxF_lt⟩, ?_⟩
    have h1exp' : 1 - Real.exp (-(k * L)) ≠ 0 := by rw [← neg_mul]; exact h1exp.ne'
    rw [exactDwellBenefit, hxF_deriv, hxF_sub]
    field_simp [hk.ne', hM.ne', hlam.ne', h1exp.ne', h1exp']
  · rw [exactInteriorState_of_not_fullExposure hfull]
    set xQ := exactPartialHitState q M xInf lam
    have hxQM : M < xQ := exactPartialHitState_gt_M hqM hM hlam
    have hquad := exactPartialHitState_quad (xInf := xInf) hqM hM hlam
    have hxQ_lt_min : xQ < min x0 U := by
      rw [lt_min_iff]
      rcases lt_or_ge x0 U with hx0U | hx0U
      · have hx0_deriv : exactRiskKernelDeriv k L q M x0 = (x0 - M) / (k * M * (x0 - q)) := by
          rw [exactRiskKernelDeriv, ite_eq_right (not_le.mpr hx0), ite_eq_left hx0U]
        have hqpos : M / lam * (x0 - q) < (x0 - xInf) * (x0 - M) := by
          rw [exactDwellBenefit, hx0_deriv] at hH
          have hx0q : 0 < x0 - q := by linarith
          have h1 : k * M * (x0 - q) < lam * k * (x0 - xInf) * (x0 - M) := by
            have hdiv : 1 < lam * k * (x0 - xInf) * (x0 - M) / (k * M * (x0 - q)) := by
              convert hH using 1; ring
            exact (one_lt_div (mul_pos (mul_pos hk hM) hx0q)).mp hdiv
          have hk_cancel : M * (x0 - q) < lam * (x0 - xInf) * (x0 - M) := by
            nlinarith
          rw [div_mul_eq_mul_div, div_lt_iff₀ hlam]
          linarith
        have hxQ_lt_x0 := exactPartialHitState_lt_of_quad_pos hqM hM hlam hx0 hqpos
        exact ⟨hxQ_lt_x0, hxQ_lt_x0.trans hx0U⟩
      · have hxFU : xF < U := by
          by_contra hge
          exact hfull ⟨hx0U, not_lt.mp hge⟩
        have hU_slope : (U - M) / (k * M * (U - q)) = (1 - Real.exp (-k * L)) / (k * M) := by
          have hMq : 0 < M - q := sub_pos.mpr hqM
          have hUq : U - q = (M - q) * Real.exp (k * L) := by dsimp [U, exactRiskUpper]; ring
          have hUM : U - M = (M - q) * (Real.exp (k * L) - 1) := by
            dsimp [U, exactRiskUpper]; ring
          rw [hUq, hUM, neg_mul, Real.exp_neg]
          field_simp [hk.ne', hM.ne', hMq.ne', (Real.exp_pos (k * L)).ne']
        have hU_ben : 1 < lam * k * (U - xInf) * ((U - M) / (k * M * (U - q))) := by
          rw [hU_slope]
          have hsub : M / (lam * (1 - Real.exp (-k * L))) < U - xInf := by
            dsimp [xF, exactFullExposureState] at hxFU
            linarith
          have hmul : M < (U - xInf) * (lam * (1 - Real.exp (-k * L))) :=
            (div_lt_iff₀ (mul_pos hlam h1exp)).mp hsub
          have hdiv : 1 < (U - xInf) * lam * (1 - Real.exp (-k * L)) / M :=
            (one_lt_div hM).mpr (by linarith)
          convert hdiv using 1
          field_simp [hk.ne', hM.ne']
        have hqpos : M / lam * (U - q) < (U - xInf) * (U - M) := by
          have hUq : 0 < U - q := by linarith
          have h1 : k * M * (U - q) < lam * k * (U - xInf) * (U - M) := by
            have hdiv : 1 < lam * k * (U - xInf) * (U - M) / (k * M * (U - q)) := by
              convert hU_ben using 1; ring
            exact (one_lt_div (mul_pos (mul_pos hk hM) hUq)).mp hdiv
          have hk_cancel : M * (U - q) < lam * (U - xInf) * (U - M) := by nlinarith
          rw [div_mul_eq_mul_div, div_lt_iff₀ hlam]
          linarith
        have hxQ_lt_U := exactPartialHitState_lt_of_quad_pos hqM hM hlam hMU hqpos
        exact ⟨hxQ_lt_U.trans_le hx0U, hxQ_lt_U⟩
    have hxQ_lt_x0 : xQ < x0 := (lt_min_iff.mp hxQ_lt_min).1
    have hxQ_lt_U : xQ < U := (lt_min_iff.mp hxQ_lt_min).2
    refine ⟨⟨hxQM, hxQ_lt_x0⟩, ?_⟩
    have hxQ_deriv : exactRiskKernelDeriv k L q M xQ = (xQ - M) / (k * M * (xQ - q)) := by
      rw [exactRiskKernelDeriv, ite_eq_right (not_le.mpr hxQM), ite_eq_left hxQ_lt_U]
    have hxQq : 0 < xQ - q := by linarith
    rw [exactDwellBenefit, hxQ_deriv]
    field_simp [hk.ne', hM.ne', hxQq.ne']
    have hquad' : lam * ((xQ - xInf) * (xQ - M)) = M * (xQ - q) := by
      have := congr_arg (lam * ·) hquad
      field_simp [hlam.ne'] at this
      linarith
    linarith

/-- Projection of `exactInteriorState ∈ (M, x_0)` when $H_\lambda(x_0) > 1$. -/
theorem exactInteriorState_mem_Ioo {k L q M xInf x0 lam : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam)
    (hH : 1 < exactDwellBenefit k L q M xInf lam x0) :
    exactInteriorState k L q M xInf x0 lam ∈ Set.Ioo M x0 :=
  (exactInteriorState_mem_Ioo_and_benefit_eq_one hk hL hqM hM hxInf hx0 hlam hH).1

/-- Stationarity equation $H_\lambda(x_\lambda^\star) = 1$ when $H_\lambda(x_0) > 1$. -/
theorem exactDwellBenefit_exactInteriorState {k L q M xInf x0 lam : ℝ} (hk : 0 < k)
    (hL : 0 < L) (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam)
    (hH : 1 < exactDwellBenefit k L q M xInf lam x0) :
    exactDwellBenefit k L q M xInf lam (exactInteriorState k L q M xInf x0 lam) = 1 :=
  (exactInteriorState_mem_Ioo_and_benefit_eq_one hk hL hqM hM hxInf hx0 hlam hH).2

/-- Existence and uniqueness of $x^\star \in (M, x_0)$ solving $H_\lambda(x^\star) = 1$ when
$H_\lambda(x_0) > 1$. -/
theorem existsUnique_exactDwellBenefit_eq_one {k L q M xInf x0 lam : ℝ} (hk : 0 < k)
    (hL : 0 < L) (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam)
    (hH : 1 < exactDwellBenefit k L q M xInf lam x0) :
    ∃! xStar, xStar ∈ Set.Ioo M x0 ∧ exactDwellBenefit k L q M xInf lam xStar = 1 := by
  refine ⟨exactInteriorState k L q M xInf x0 lam,
    exactInteriorState_mem_Ioo_and_benefit_eq_one hk hL hqM hM hxInf hx0 hlam hH, ?_⟩
  rintro y ⟨hyIoo, hyH⟩
  have hsm := strictMonoOn_exactDwellBenefit hk hL hqM hM hxInf hlam
  have hxIoo := exactInteriorState_mem_Ioo hk hL hqM hM hxInf hx0 hlam hH
  have hxH := exactDwellBenefit_exactInteriorState hk hL hqM hM hxInf hx0 hlam hH
  exact hsm.injOn hyIoo.1.le hxIoo.1.le (hyH.trans hxH.symm)

/-- Nonnegativity of `exactOptimalDwell`. -/
theorem exactOptimalDwell_nonneg {k L q M xInf x0 lam : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam) :
    0 ≤ exactOptimalDwell k L q M xInf x0 lam := by
  dsimp [exactOptimalDwell]
  split_ifs with hH
  · exact le_rfl
  · have hxIoo := exactInteriorState_mem_Ioo hk hL hqM hM hxInf hx0 hlam (not_le.mp hH)
    have hgt1 : 1 < (x0 - xInf) / (exactInteriorState k L q M xInf x0 lam - xInf) :=
      (one_lt_div (by linarith [hxIoo.1])).mpr (by linarith [hxIoo.2])
    exact mul_nonneg (one_div_pos.mpr hk).le (Real.log_pos hgt1).le

/-- Strict global optimality (unique minimizer) of `exactOptimalDwell` on $[0, \infty)$. -/
theorem exactOptimalDwell_unique {k L q M xInf x0 lam tau : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam)
    (htau : 0 ≤ tau) (hne : tau ≠ exactOptimalDwell k L q M xInf x0 lam) :
    exactDwellCost k L q M xInf x0 lam (exactOptimalDwell k L q M xInf x0 lam) <
      exactDwellCost k L q M xInf x0 lam tau := by
  by_cases hH : exactDwellBenefit k L q M xInf lam x0 ≤ 1
  · have hopt : exactOptimalDwell k L q M xInf x0 lam = 0 := ite_eq_left hH
    rw [hopt] at hne ⊢
    exact exactDwellCost_zero_lt_of_benefit_le_one hk hL hqM hM hxInf hx0 hlam hH
      (lt_of_le_of_ne htau hne.symm)
  · have hH' : 1 < exactDwellBenefit k L q M xInf lam x0 := not_le.mp hH
    set xStar := exactInteriorState k L q M xInf x0 lam
    have hxIoo := exactInteriorState_mem_Ioo hk hL hqM hM hxInf hx0 hlam hH'
    have hxH := exactDwellBenefit_exactInteriorState hk hL hqM hM hxInf hx0 hlam hH'
    set tauStar := (1 / k) * Real.log ((x0 - xInf) / (xStar - xInf))
    have hopt : exactOptimalDwell k L q M xInf x0 lam = tauStar := ite_eq_right hH
    rw [hopt] at hne ⊢
    have hrat_pos : 0 < (x0 - xInf) / (xStar - xInf) :=
      div_pos (by linarith) (by linarith [hxIoo.1])
    have hstate_star : xInf + (x0 - xInf) * Real.exp (-k * tauStar) = xStar := by
      have hkt : -k * tauStar = -Real.log ((x0 - xInf) / (xStar - xInf)) := by
        dsimp [tauStar]; field_simp [hk.ne']
      rw [hkt, Real.exp_neg, Real.exp_log hrat_pos, inv_div]
      field_simp [(show x0 - xInf ≠ 0 by linarith)]
      ring
    have hdiff : Differentiable ℝ (exactDwellCost k L q M xInf x0 lam) := fun t ↦
      (hasDerivAt_exactDwellCost hk hL.le hqM hM t).differentiableAt
    have hsm := strictMonoOn_exactDwellBenefit hk hL hqM hM hxInf hlam
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti : StrictAntiOn (exactDwellCost k L q M xInf x0 lam) (Icc tau tauStar) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc tau tauStar) hdiff.continuous.continuousOn
          fun s hs ↦ ?_
        rw [interior_Icc] at hs
        rw [(hasDerivAt_exactDwellCost hk hL.le hqM hM s).deriv]
        have hxs_gt : xStar < xInf + (x0 - xInf) * Real.exp (-k * s) := by
          rw [← hstate_star]
          have hexp : Real.exp (-k * tauStar) < Real.exp (-k * s) :=
            Real.exp_lt_exp.mpr (by nlinarith [hs.2])
          have : 0 < x0 - xInf := by linarith
          nlinarith
        have hben_gt := hsm hxIoo.1.le (hxIoo.1.trans hxs_gt).le hxs_gt
        linarith
      exact hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
    · have hmono : StrictMonoOn (exactDwellCost k L q M xInf x0 lam) (Icc tauStar tau) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc tauStar tau) hdiff.continuous.continuousOn
          fun s hs ↦ ?_
        rw [interior_Icc] at hs
        rw [(hasDerivAt_exactDwellCost hk hL.le hqM hM s).deriv]
        set xs := xInf + (x0 - xInf) * Real.exp (-k * s)
        have hxs_lt : xs < xStar := by
          rw [← hstate_star]
          have hexp : Real.exp (-k * s) < Real.exp (-k * tauStar) :=
            Real.exp_lt_exp.mpr (by nlinarith [hs.1])
          have : 0 < x0 - xInf := by linarith
          nlinarith
        rcases lt_or_ge xs M with hxsM | hxsM
        · have h0 : exactDwellBenefit k L q M xInf lam xs = 0 := by
            simp [exactDwellBenefit, exactRiskKernelDeriv, hxsM.le]
          linarith
        · have hben_lt := hsm hxsM hxIoo.1.le hxs_lt
          linarith
      exact hmono ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt

/-- Global optimality of `exactOptimalDwell` for $J_\lambda$ on $[0, \infty)$. -/
theorem isMinOn_exactOptimalDwell {k L q M xInf x0 lam : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam) :
    IsMinOn (exactDwellCost k L q M xInf x0 lam) (Set.Ici 0)
      (exactOptimalDwell k L q M xInf x0 lam) := by
  intro tau htau
  rcases eq_or_ne tau (exactOptimalDwell k L q M xInf x0 lam) with rfl | hne
  · exact le_rfl
  · exact (exactOptimalDwell_unique hk hL hqM hM hxInf hx0 hlam htau hne).le

/-! ## Exact Dwell Under a Risk Cap and Comparative Statics -/

/-- Entry state $x_\rho \ge M$ inverting $\Psi_L(x_\rho) = \rho$ across partial-hit and
full-exposure regimes. -/
@[expose] noncomputable def exactRiskCapState (k L q M rho : ℝ) : ℝ :=
  if rho ≤ exactRiskKernel k L q M (exactRiskUpper k L q M) then
    q - (M - q) * Real.lambertWNeg (-Real.exp (-1 - k * M * rho / (M - q)))
  else q + (k * M * rho + k * (M - q) * L) / (1 - Real.exp (-k * L))

/-- Minimum dwell $\tau_\rho$ satisfying the downstream risk cap $\Psi_L(x(\tau)) \le \rho$. -/
@[expose] noncomputable def exactRiskCapDwell (k L q M xInf x0 rho : ℝ) : ℝ :=
  (1 / k) * Real.log ((x0 - xInf) / (exactRiskCapState k L q M rho - xInf))

/-- Definitional unfolding of `exactRiskCapDwell`. -/
theorem exactRiskCapDwell_def (k L q M xInf x0 rho : ℝ) :
    exactRiskCapDwell k L q M xInf x0 rho =
      (1 / k) * Real.log ((x0 - xInf) / (exactRiskCapState k L q M rho - xInf)) := rfl

/-- Partial-hit closed form of $x_\rho$ via `Real.lambertWNeg` for $0 \le \rho \le \Psi_L(U)$. -/
theorem exactRiskCapState_of_le_upper {k L q M rho : ℝ}
    (hrho : rho ≤ exactRiskKernel k L q M (exactRiskUpper k L q M)) :
    exactRiskCapState k L q M rho =
      q - (M - q) * Real.lambertWNeg (-Real.exp (-1 - k * M * rho / (M - q))) :=
  ite_eq_left hrho

/-- Full-exposure closed form of $x_\rho$ for $\rho \ge \Psi_L(U)$ (including equality at the
branch point $\rho = \Psi_L(U)$). -/
theorem exactRiskCapState_of_ge_upper {k L q M rho : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M)
    (hrho : exactRiskKernel k L q M (exactRiskUpper k L q M) ≤ rho) :
    exactRiskCapState k L q M rho =
      q + (k * M * rho + k * (M - q) * L) / (1 - Real.exp (-k * L)) := by
  dsimp [exactRiskCapState]
  split_ifs with hle
  · have hEq : rho = exactRiskKernel k L q M (exactRiskUpper k L q M) := le_antisymm hle hrho
    rw [hEq]
    set U := exactRiskUpper k L q M
    have hMq : 0 < M - q := sub_pos.mpr hqM
    have hpsiU : exactRiskKernel k L q M U =
        (M - q) * (Real.exp (k * L) - 1 - k * L) / (k * M) := by
      rw [exactRiskKernel_of_ge hk hL.le hqM hM le_rfl]
      dsimp [U, exactRiskUpper]
      rw [neg_mul, Real.exp_neg]
      field_simp [hk.ne', hM.ne', (Real.exp_pos (k * L)).ne']
      ring
    rw [hpsiU]
    have harg : -1 - k * M * ((M - q) * (Real.exp (k * L) - 1 - k * L) / (k * M)) / (M - q) =
        k * L - Real.exp (k * L) := by
      field_simp [hk.ne', hM.ne', hMq.ne']
      ring
    have hw_eq : -Real.exp (k * L - Real.exp (k * L)) =
        (-Real.exp (k * L)) * Real.exp (-Real.exp (k * L)) := by
      rw [neg_mul, ← Real.exp_add, ← sub_eq_add_neg]
    have hw_le : -Real.exp (k * L) ≤ -1 := by
      linarith [Real.one_le_exp (mul_pos hk hL).le]
    rw [harg, hw_eq, Real.lambertWNeg_mul_exp_self hw_le]
    have hexp_gt1 : 1 < Real.exp (k * L) := Real.one_lt_exp_iff.mpr (mul_pos hk hL)
    have h1exp' : -1 + Real.exp (k * L) ≠ 0 := by linarith
    rw [neg_mul, Real.exp_neg]
    field_simp [hk.ne', hM.ne', h1exp', (Real.exp_pos (k * L)).ne']
    ring
  · rfl

/-- Exact inversion identity $\Psi_L(x_\rho) = \rho$ and lower bound $M \le x_\rho$ for every
$\rho \ge 0$. -/
theorem exactRiskKernel_exactRiskCapState {k L q M rho : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hrho0 : 0 ≤ rho) :
    M ≤ exactRiskCapState k L q M rho ∧
      exactRiskKernel k L q M (exactRiskCapState k L q M rho) = rho := by
  have hMq : 0 < M - q := sub_pos.mpr hqM
  set U := exactRiskUpper k L q M
  by_cases hle : rho ≤ exactRiskKernel k L q M U
  · rw [exactRiskCapState_of_le_upper hle]
    set s := k * M * rho / (M - q)
    have hs_nonneg : 0 ≤ s := div_nonneg (mul_nonneg (mul_pos hk hM).le hrho0) hMq.le
    set z := -Real.exp (-1 - s)
    have hz1 : -Real.exp (-1) ≤ z := by
      dsimp [z]
      linarith [Real.exp_le_exp.mpr (by linarith : -1 - s ≤ -1)]
    have hz2 : z < 0 := neg_lt_zero.mpr (Real.exp_pos _)
    set w := Real.lambertWNeg z
    have hw_le : w ≤ -1 := Real.lambertWNeg_le_neg_one hz1 hz2
    have hw_eq : w * Real.exp w = z := Real.lambertWNeg_mul_exp hz1 hz2
    set y := -w
    have hy_ge : 1 ≤ y := by dsimp [y]; linarith
    have hy_pos : 0 < y := zero_lt_one.trans_le hy_ge
    set xR := q - (M - q) * w
    have hxR_eq : xR = q + (M - q) * y := by dsimp [xR, y]; ring
    have hxR_ge_M : M ≤ xR := by rw [hxR_eq]; nlinarith
    refine ⟨hxR_ge_M, ?_⟩
    rcases eq_or_lt_of_le hrho0 with rfl | hrho_pos
    · have hs0 : s = 0 := by dsimp [s]; simp
      have hw1 : w = -1 := by
        dsimp [w, z]
        rw [hs0, sub_zero, Real.lambertWNeg_neg_exp_neg_one]
      have hxRM : xR = M := by dsimp [xR]; rw [hw1]; ring
      rw [hxRM, exactRiskKernel_of_le hk hL.le hqM hM le_rfl]
    · rcases eq_or_lt_of_le hle with hrhoU | hltU
      · have hfull := exactRiskCapState_of_ge_upper hk hL hqM hM hrhoU.symm.le
        rw [exactRiskCapState_of_le_upper hle] at hfull
        have hpsiU : exactRiskKernel k L q M U =
            (q - M) * L / M + (U - q) * (1 - Real.exp (-k * L)) / (k * M) :=
          exactRiskKernel_of_ge hk hL.le hqM hM le_rfl
        have h1exp : 0 < 1 - Real.exp (-k * L) := by
          linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -k * L < 0)]
        have h1exp' : 1 - Real.exp (-(k * L)) ≠ 0 := by rw [← neg_mul]; exact h1exp.ne'
        have hxRU : xR = U := by
          dsimp [xR]
          rw [hfull, hrhoU, hpsiU]
          field_simp [hk.ne', hM.ne', h1exp.ne', h1exp']
          ring
        rw [hxRU, ← hrhoU]
      · have hs_pos : 0 < s := div_pos (mul_pos (mul_pos hk hM) hrho_pos) hMq
        have hz1_lt : -Real.exp (-1) < z := by
          dsimp [z]
          linarith [Real.exp_lt_exp.mpr (by linarith : -1 - s < -1)]
        have hw_lt : w < -1 := Real.lambertWNeg_lt_neg_one hz1_lt hz2
        have hxR_gt_M : M < xR := by dsimp [xR]; nlinarith
        have hxR_lt_U : xR < U := by
          have hpsiU : exactRiskKernel k L q M U =
              (M - q) * (Real.exp (k * L) - 1 - k * L) / (k * M) := by
            rw [exactRiskKernel_of_ge hk hL.le hqM hM le_rfl]
            dsimp [U, exactRiskUpper]
            rw [neg_mul, Real.exp_neg]
            field_simp [hk.ne', hM.ne', (Real.exp_pos (k * L)).ne']
            ring
          have hs_lt : s < Real.exp (k * L) - 1 - k * L := by
            dsimp [s]
            rw [hpsiU] at hltU
            have h1 : k * M * rho < (M - q) * (Real.exp (k * L) - 1 - k * L) := by
              linarith [(lt_div_iff₀ (mul_pos hk hM)).mp hltU]
            exact (div_lt_iff₀ hMq).mpr (by linarith)
          set zU := (-Real.exp (k * L)) * Real.exp (-Real.exp (k * L))
          have hzU_eq : zU = -Real.exp (k * L - Real.exp (k * L)) := by
            dsimp [zU]; rw [neg_mul, ← Real.exp_add, ← sub_eq_add_neg]
          have hz_lt_zU : z < zU := by
            rw [hzU_eq]; dsimp [z]
            linarith [Real.exp_lt_exp.mpr (by linarith : k * L - Real.exp (k * L) < -1 - s)]
          have hzU_ge : -Real.exp (-1) ≤ zU := by
            rw [hzU_eq]
            have h1 : k * L + 1 ≤ Real.exp (k * L) := by linarith [Real.add_one_le_exp (k * L)]
            linarith [Real.exp_le_exp.mpr (by linarith : k * L - Real.exp (k * L) ≤ -1)]
          have hzU_lt0 : zU < 0 := by rw [hzU_eq]; exact neg_lt_zero.mpr (Real.exp_pos _)
          have hwU : Real.lambertWNeg zU = -Real.exp (k * L) :=
            Real.lambertWNeg_mul_exp_self (by linarith [Real.one_le_exp (mul_pos hk hL).le])
          have hw_gt : -Real.exp (k * L) < w := by
            rw [← hwU]
            exact Real.lambertWNeg_strictAntiOn ⟨hz1, hz2⟩ ⟨hzU_ge, hzU_lt0⟩ hz_lt_zU
          dsimp [xR, U, exactRiskUpper]
          nlinarith
        rw [exactRiskKernel_of_mem_Ioo hk hqM hM hxR_gt_M hxR_lt_U]
        have hrat_y : (xR - q) / (M - q) = y := by
          rw [hxR_eq]; field_simp [hMq.ne']; ring
        have hy_exp : y * Real.exp (-y) = Real.exp (-1 - s) := by
          dsimp [y]
          have := congr_arg Neg.neg hw_eq
          dsimp [z] at this
          rw [neg_neg, neg_mul]
          linarith
        have hlog_y : Real.log y - y = -1 - s := by
          have := congr_arg Real.log hy_exp
          rw [Real.log_mul hy_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
          linarith
        have hxRM_sub : xR - M = (M - q) * (y - 1) := by rw [hxR_eq]; ring
        rw [hrat_y, hxRM_sub]
        have hkey : (M - q) * (y - 1) - (M - q) * Real.log y = (M - q) * s := by nlinarith
        rw [hkey]
        dsimp [s]
        field_simp [hk.ne', hM.ne', hMq.ne']
  · have hgt : exactRiskKernel k L q M U < rho := not_le.mp hle
    rw [exactRiskCapState_of_ge_upper hk hL hqM hM hgt.le]
    have h1exp : 0 < 1 - Real.exp (-k * L) := by
      linarith [Real.exp_lt_one_iff.mpr (by nlinarith : -k * L < 0)]
    have h1exp' : 1 - Real.exp (-(L * k)) ≠ 0 := by
      rw [mul_comm, ← neg_mul]; exact h1exp.ne'
    have hpsiU : exactRiskKernel k L q M U =
        (q - M) * L / M + (U - q) * (1 - Real.exp (-k * L)) / (k * M) :=
      exactRiskKernel_of_ge hk hL.le hqM hM le_rfl
    set xR := q + (k * M * rho + k * (M - q) * L) / (1 - Real.exp (-k * L))
    have hxR_ge_U : U ≤ xR := by
      have hnum_gt : (U - q) * (1 - Real.exp (-k * L)) < k * M * rho + k * (M - q) * L := by
        rw [hpsiU] at hgt
        have h1 : (q - M) * L * k + (U - q) * (1 - Real.exp (-k * L)) < k * M * rho := by
          have hdiv : ((q - M) * L * k + (U - q) * (1 - Real.exp (-k * L))) / (k * M) < rho := by
            convert hgt using 1
            field_simp [hk.ne', hM.ne']
          linarith [(div_lt_iff₀ (mul_pos hk hM)).mp hdiv]
        linarith
      have hdiv_gt : U - q < (k * M * rho + k * (M - q) * L) / (1 - Real.exp (-k * L)) :=
        (lt_div_iff₀ h1exp).mpr hnum_gt
      dsimp [xR]; linarith
    have hMU : M < U := exactRiskUpper_gt hk hL hqM
    refine ⟨hMU.le.trans hxR_ge_U, ?_⟩
    rw [exactRiskKernel_of_ge hk hL.le hqM hM hxR_ge_U]
    dsimp [xR]
    field_simp [hk.ne', hM.ne', h1exp.ne', h1exp']
    ring

/-- For $0 \le \rho < \Psi_L(x_0)$, `exactRiskCapDwell` is the exact minimum dwell on $[0, \infty)$
satisfying the downstream risk cap $\Psi_L(x(\tau)) \le \rho$. -/
theorem isLeast_exactRiskCapDwell {k L q M xInf x0 rho : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hrho0 : 0 ≤ rho)
    (hrho_lt : rho < exactRiskKernel k L q M x0) :
    IsLeast {tau : ℝ | 0 ≤ tau ∧
      exactRiskKernel k L q M (xInf + (x0 - xInf) * Real.exp (-k * tau)) ≤ rho}
      (exactRiskCapDwell k L q M xInf x0 rho) := by
  obtain ⟨hxR_ge_M, hpsi_xR⟩ := exactRiskKernel_exactRiskCapState hk hL hqM hM hrho0
  set xR := exactRiskCapState k L q M rho
  have hsm := strictMonoOn_exactRiskKernel hk hL hqM hM
  have hxR_lt_x0 : xR < x0 := by
    by_contra hge
    have hpsi_ge := monotone_exactRiskKernel hk hL.le hqM hM (not_lt.mp hge)
    linarith
  set tauR := exactRiskCapDwell k L q M xInf x0 rho
  have hrat_gt : 1 < (x0 - xInf) / (xR - xInf) :=
    (one_lt_div (by linarith)).mpr (by linarith)
  have htauR_pos : 0 < tauR :=
    mul_pos (one_div_pos.mpr hk) (Real.log_pos hrat_gt)
  have hstate_R : xInf + (x0 - xInf) * Real.exp (-k * tauR) = xR := by
    have hkt : -k * tauR = -Real.log ((x0 - xInf) / (xR - xInf)) := by
      dsimp [tauR, exactRiskCapDwell, xR]; field_simp [hk.ne']
    rw [hkt, Real.exp_neg, Real.exp_log (zero_lt_one.trans hrat_gt), inv_div]
    field_simp [(show x0 - xInf ≠ 0 by linarith)]
    ring
  refine ⟨⟨htauR_pos.le, by rw [hstate_R, hpsi_xR]⟩, fun tau htau ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hxt_gt : xR < xInf + (x0 - xInf) * Real.exp (-k * tau) := by
    rw [← hstate_R]
    have hexp : Real.exp (-k * tauR) < Real.exp (-k * tau) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have : 0 < x0 - xInf := by linarith
    nlinarith
  have hpsi_gt : rho < exactRiskKernel k L q M (xInf + (x0 - xInf) * Real.exp (-k * tau)) := by
    rw [← hpsi_xR]
    exact hsm hxR_ge_M (hxR_ge_M.trans hxt_gt.le) hxt_gt
  linarith [htau.2]

private lemma exactOptimalState_antitone_helper {k L₁ L₂ q M xInf x0 lam₁ lam₂ : ℝ}
    (hk : 0 < k) (hL₁ : 0 < L₁) (hL₁₂ : L₁ ≤ L₂) (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M)
    (hx0 : M < x0) (hlam₁ : 0 < lam₁) (hlam₁₂ : lam₁ ≤ lam₂) :
    M < exactOptimalState k L₂ q M xInf x0 lam₂ ∧
      exactOptimalState k L₂ q M xInf x0 lam₂ ≤ exactOptimalState k L₁ q M xInf x0 lam₁ := by
  have hL₂ : 0 < L₂ := hL₁.trans_le hL₁₂
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam₁₂
  have hx2_gt : M < exactOptimalState k L₂ q M xInf x0 lam₂ := by
    dsimp [exactOptimalState]
    split_ifs with hH2
    · exact hx0
    · exact (exactInteriorState_mem_Ioo hk hL₂ hqM hM hxInf hx0 hlam₂ (not_le.mp hH2)).1
  have hx2_le_x0 : exactOptimalState k L₂ q M xInf x0 lam₂ ≤ x0 := by
    dsimp [exactOptimalState]
    split_ifs with hH2
    · exact le_rfl
    · exact (exactInteriorState_mem_Ioo hk hL₂ hqM hM hxInf hx0 hlam₂ (not_le.mp hH2)).2.le
  refine ⟨hx2_gt, ?_⟩
  have hben_le : ∀ x, M < x →
      exactDwellBenefit k L₁ q M xInf lam₁ x ≤ exactDwellBenefit k L₂ q M xInf lam₂ x := by
    intro x hxM
    have hd_le : exactRiskKernelDeriv k L₁ q M x ≤ exactRiskKernelDeriv k L₂ q M x := by
      rw [exactRiskKernelDeriv_eq_min_of_gt hk hqM hM hxM,
        exactRiskKernelDeriv_eq_min_of_gt hk hqM hM hxM]
      refine min_le_min le_rfl (div_le_div_of_nonneg_right ?_ (mul_pos hk hM).le)
      linarith [Real.exp_le_exp.mpr (by nlinarith : -k * L₂ ≤ -k * L₁)]
    dsimp [exactDwellBenefit]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlam₁₂ hk.le)
        (by linarith : 0 ≤ x - xInf)) hd_le
      (exactRiskKernelDeriv_nonneg hk hL₁.le hqM hM)
      (mul_nonneg (mul_nonneg hlam₂.le hk.le) (by linarith : 0 ≤ x - xInf))
  by_cases hH1 : exactDwellBenefit k L₁ q M xInf lam₁ x0 ≤ 1
  · dsimp only [exactOptimalState]
    rw [ite_eq_left hH1]
    exact hx2_le_x0
  · have hH1' : 1 < exactDwellBenefit k L₁ q M xInf lam₁ x0 := not_le.mp hH1
    have hH2' : 1 < exactDwellBenefit k L₂ q M xInf lam₂ x0 :=
      hH1'.trans_le (hben_le x0 hx0)
    have hH2_not : ¬ exactDwellBenefit k L₂ q M xInf lam₂ x0 ≤ 1 := not_le.mpr hH2'
    dsimp only [exactOptimalState]
    rw [ite_eq_right hH1, ite_eq_right hH2_not]
    set x1 := exactInteriorState k L₁ q M xInf x0 lam₁
    set x2 := exactInteriorState k L₂ q M xInf x0 lam₂
    have hx1Ioo := exactInteriorState_mem_Ioo hk hL₁ hqM hM hxInf hx0 hlam₁ hH1'
    have hx2Ioo := exactInteriorState_mem_Ioo hk hL₂ hqM hM hxInf hx0 hlam₂ hH2'
    have hx1H := exactDwellBenefit_exactInteriorState hk hL₁ hqM hM hxInf hx0 hlam₁ hH1'
    have hx2H := exactDwellBenefit_exactInteriorState hk hL₂ hqM hM hxInf hx0 hlam₂ hH2'
    have h2_le_1 : exactDwellBenefit k L₂ q M xInf lam₂ x2 ≤
        exactDwellBenefit k L₂ q M xInf lam₂ x1 := by
      rw [hx2H, ← hx1H]
      exact hben_le x1 hx1Ioo.1
    by_contra hgt
    push Not at hgt
    have hlt := strictMonoOn_exactDwellBenefit hk hL₂ hqM hM hxInf hlam₂
      hx1Ioo.1.le hx2Ioo.1.le hgt
    linarith

/-- Logarithmic relation between the scalarized optimal dwell $\tau_\lambda^\star$ and the
optimal state $x_\lambda^\star$. -/
theorem exactOptimalDwell_eq_log_optimalState {k L q M xInf x0 lam : ℝ} (hxInf : xInf < M)
    (hx0 : M < x0) :
    exactOptimalDwell k L q M xInf x0 lam =
      (1 / k) * Real.log ((x0 - xInf) / (exactOptimalState k L q M xInf x0 lam - xInf)) := by
  dsimp [exactOptimalDwell, exactOptimalState]
  split_ifs with hH
  · rw [div_self (by linarith), Real.log_one, mul_zero]
  · rfl

/-- Comparative statics: the optimal scalarized dwell $\tau_\lambda^\star$ is nondecreasing in
the risk weight $\lambda \in (0, \infty)$. -/
theorem monotoneOn_exactOptimalDwell_lam {k L q M xInf x0 : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) :
    MonotoneOn (exactOptimalDwell k L q M xInf x0) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ _ hlam₁₂
  obtain ⟨hx2_gt, hx2_le_x1⟩ := exactOptimalState_antitone_helper hk hL le_rfl hqM hM hxInf hx0
    hlam₁ hlam₁₂
  rw [exactOptimalDwell_eq_log_optimalState hxInf hx0,
    exactOptimalDwell_eq_log_optimalState hxInf hx0]
  have hsub2 : 0 < exactOptimalState k L q M xInf x0 lam₂ - xInf := by linarith
  have hsub1 : 0 < exactOptimalState k L q M xInf x0 lam₁ - xInf := by linarith
  have hdiv_le : (x0 - xInf) / (exactOptimalState k L q M xInf x0 lam₁ - xInf) ≤
      (x0 - xInf) / (exactOptimalState k L q M xInf x0 lam₂ - xInf) :=
    div_le_div_of_nonneg_left (by linarith) hsub2 (by linarith)
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (by linarith) hsub1) hdiv_le) (one_div_pos.mpr hk).le

/-- Comparative statics: the optimal scalarized dwell $\tau_\lambda^\star$ is nondecreasing in
the shallow-phase duration $L \in (0, \infty)$. -/
theorem monotoneOn_exactOptimalDwell_len {k q M xInf x0 lam : ℝ} (hk : 0 < k) (hqM : q < M)
    (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) (hlam : 0 < lam) :
    MonotoneOn (fun L ↦ exactOptimalDwell k L q M xInf x0 lam) (Set.Ioi 0) := by
  intro L₁ hL₁ L₂ _ hL₁₂
  obtain ⟨hx2_gt, hx2_le_x1⟩ := exactOptimalState_antitone_helper hk hL₁ hL₁₂ hqM hM hxInf hx0
    hlam le_rfl
  dsimp only
  rw [exactOptimalDwell_eq_log_optimalState hxInf hx0,
    exactOptimalDwell_eq_log_optimalState hxInf hx0]
  have hsub2 : 0 < exactOptimalState k L₂ q M xInf x0 lam - xInf := by linarith
  have hsub1 : 0 < exactOptimalState k L₁ q M xInf x0 lam - xInf := by linarith
  have hdiv_le : (x0 - xInf) / (exactOptimalState k L₁ q M xInf x0 lam - xInf) ≤
      (x0 - xInf) / (exactOptimalState k L₂ q M xInf x0 lam - xInf) :=
    div_le_div_of_nonneg_left (by linarith) hsub2 (by linarith)
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (by linarith) hsub1) hdiv_le) (one_div_pos.mpr hk).le

/-- Comparative statics: the capped dwell $\tau_\rho$ is nonincreasing in the risk cap
$\rho \in [0, \Psi_L(x_0))$. -/
theorem antitoneOn_exactRiskCapDwell {k L q M xInf x0 : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hqM : q < M) (hM : 0 < M) (hxInf : xInf < M) (hx0 : M < x0) :
    AntitoneOn (exactRiskCapDwell k L q M xInf x0)
      (Set.Ico 0 (exactRiskKernel k L q M x0)) := by
  intro rho₁ hrho₁ rho₂ hrho₂ hrho₁₂
  obtain ⟨hx1M, hpsi1⟩ := exactRiskKernel_exactRiskCapState hk hL hqM hM hrho₁.1
  obtain ⟨hx2M, hpsi2⟩ := exactRiskKernel_exactRiskCapState hk hL hqM hM hrho₂.1
  have hsm := strictMonoOn_exactRiskKernel hk hL hqM hM
  have hx1_le_x2 : exactRiskCapState k L q M rho₁ ≤ exactRiskCapState k L q M rho₂ := by
    by_contra hgt
    push Not at hgt
    have := hsm hx2M hx1M hgt
    linarith
  dsimp [exactRiskCapDwell]
  have hsub1 : 0 < exactRiskCapState k L q M rho₁ - xInf := by linarith
  have hsub2 : 0 < exactRiskCapState k L q M rho₂ - xInf := by linarith
  have hdiv_le : (x0 - xInf) / (exactRiskCapState k L q M rho₂ - xInf) ≤
      (x0 - xInf) / (exactRiskCapState k L q M rho₁ - xInf) :=
    div_le_div_of_nonneg_left (by linarith) hsub1 (by linarith)
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos (by linarith) hsub2) hdiv_le) (one_div_pos.mpr hk).le

end Papers.arxiv_2510_17551
