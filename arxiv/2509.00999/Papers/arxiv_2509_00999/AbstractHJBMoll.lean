module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linter.Style

/-!
# Right-Sided $C^2$ Bump Mollification for Piecewise-$C^2$ HJB Candidates (`arXiv:2509.00999v1`)

Constructs a compactly supported $C^2$ bump kernel on $(1/4, 3/4)$ and establishes the
analytic properties of the right-sided mollification `vhatMoll Vhat xbar K c ε` used in
`Papers/arxiv_2509_00999/AbstractHJB.lean` (Lemma 1 of `mainrevisionarxiv.tex`,
lines 340–357):

* $C^2$ regularity in $y$, joint continuity in $(y, \overline{x})$, and uniform derivative bounds
  with globally Lipschitz second derivative in $y$;
* preservation of the HJB supersolution inequality $(\mathcal{L}\hat{V}_\varepsilon -
  r\hat{V}_\varepsilon) \le 0$ on $[\overline{x} - c, \log K + c]$ via two-step integration by
  parts (with zero boundary/kink terms across $y = b(\overline{x})$ under $C^1$ smooth paste);
* uniform convergence $\hat{V}_\varepsilon \to \hat{V}$ as $\varepsilon \to 0^+$ and the
  running-maximum Lipschitz step estimate from normal reflection
  $\partial_{\overline{x}}\hat{V}(\overline{x}, \overline{x}) = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory Set
open scoped NNReal ENNReal Real Topology Interval

/-! ### 1. Compactly Supported $C^2$ Bump Kernel on $(1/4, 3/4)$ -/

section BumpKernel

private def molPoly (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 140 * (t - t ^ 2) ^ 3 else 0

private def molPoly1 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 420 * (t - t ^ 2) ^ 2 * (1 - 2 * t) else 0

private def molPoly2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 840 * (t - t ^ 2) * (5 * t ^ 2 - 5 * t + 1) else 0

private lemma hasDerivAt_molPoly1 (t : ℝ) : HasDerivAt molPoly1 (molPoly2 t) t := by
  have h1_deriv : ∀ u : ℝ, HasDerivAt
      (fun w : ℝ ↦ 420 * (w - w ^ 2) ^ 2 * (1 - 2 * w))
      (840 * (u - u ^ 2) * (5 * u ^ 2 - 5 * u + 1)) u := fun u ↦ by
    have ha : HasDerivAt (fun w : ℝ ↦ w - w ^ 2) (1 - 2 * u) u :=
      ((hasDerivAt_id u).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
    have hb : HasDerivAt (fun w : ℝ ↦ 1 - 2 * w) (-2) u :=
      ((hasDerivAt_const u 1).sub ((hasDerivAt_id u).const_mul 2)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun w : ℝ ↦ (w - w ^ 2) ^ 2) (2 * (u - u ^ 2) * (1 - 2 * u)) u :=
      (ha.pow 2).congr_deriv (by ring)
    exact ((hsq.const_mul 420).mul hb).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [molPoly2, ite_eq_left ht.le]
    refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with u hu
    rw [molPoly1, ite_eq_left (mem_Iio.mp hu).le]
  · rw [molPoly2, ite_eq_left le_rfl]
    have hL : HasDerivWithinAt molPoly1 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 0).hasDerivWithinAt.congr
        (fun u hu ↦ by rw [molPoly1, ite_eq_left (mem_Iic.mp hu)])
        (by rw [molPoly1, ite_eq_left le_rfl])
    have hR : HasDerivWithinAt molPoly1 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun w : ℝ ↦ 420 * (w - w ^ 2) ^ 2 * (1 - 2 * w)) 0 (Ici 0) 0 :=
        ((h1_deriv 0).hasDerivWithinAt (s := Ici 0)).congr_deriv (by norm_num)
      refine hd.congr_of_eventuallyEq ?_ (by rw [molPoly1, ite_eq_left le_rfl]; norm_num)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with u hu1 hu0
      rw [molPoly1]
      rcases (mem_Ici.mp hu0).eq_or_lt with rfl | hpos
      · simp
      · rw [ite_eq_right hpos.not_ge, ite_eq_left (mem_Iio.mp hu1)]
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hL.union hR)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [molPoly2, ite_eq_right ht.not_ge, ite_eq_left ht1]
      refine (h1_deriv t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht ht1] with u hu
      rw [molPoly1, ite_eq_right hu.1.not_ge, ite_eq_left hu.2]
    · rw [molPoly2, ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
      have hL : HasDerivWithinAt molPoly1 0 (Iic 1) 1 := by
        have h0 : (840 * ((1 : ℝ) - 1 ^ 2) * (5 * 1 ^ 2 - 5 * 1 + 1)) = 0 := by norm_num
        have hd : HasDerivWithinAt
            (fun w : ℝ ↦ 420 * (w - w ^ 2) ^ 2 * (1 - 2 * w)) 0 (Iic 1) 1 :=
          h0 ▸ (h1_deriv 1).hasDerivWithinAt
        refine hd.congr_of_eventuallyEq ?_ (by rw [molPoly1]; norm_num)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with u hu0 hu1
        rw [molPoly1, ite_eq_right (mem_Ioi.mp hu0).not_ge]
        rcases (mem_Iic.mp hu1).eq_or_lt with rfl | hlt
        · norm_num
        · rw [ite_eq_left hlt]
      have hR : HasDerivWithinAt molPoly1 0 (Ici 1) 1 :=
        (hasDerivAt_const 1 0).hasDerivWithinAt.congr
          (fun u hu ↦ by
            rw [molPoly1, ite_eq_right (by linarith [mem_Ici.mp hu] : ¬u ≤ 0),
              ite_eq_right (not_lt.mpr (mem_Ici.mp hu))])
          (by rw [molPoly1]; norm_num)
      exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (1 : ℝ))]; exact hL.union hR)
    · rw [molPoly2, ite_eq_right (by linarith), ite_eq_right ht1.not_gt]
      refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with u hu
      rw [molPoly1, ite_eq_right (by linarith [mem_Ioi.mp hu]),
        ite_eq_right (not_lt.mpr (mem_Ioi.mp hu).le)]

private lemma hasDerivAt_molPoly (t : ℝ) : HasDerivAt molPoly (molPoly1 t) t := by
  have h0_deriv : ∀ u : ℝ, HasDerivAt
      (fun w : ℝ ↦ 140 * (w - w ^ 2) ^ 3)
      (420 * (u - u ^ 2) ^ 2 * (1 - 2 * u)) u := fun u ↦ by
    have ha : HasDerivAt (fun w : ℝ ↦ w - w ^ 2) (1 - 2 * u) u :=
      ((hasDerivAt_id u).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
    exact ((ha.pow 3).const_mul 140).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [molPoly1, ite_eq_left ht.le]
    refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with u hu
    rw [molPoly, ite_eq_left (mem_Iio.mp hu).le]
  · rw [molPoly1, ite_eq_left le_rfl]
    have hL : HasDerivWithinAt molPoly 0 (Iic 0) 0 :=
      (hasDerivAt_const 0 0).hasDerivWithinAt.congr
        (fun u hu ↦ by rw [molPoly, ite_eq_left (mem_Iic.mp hu)])
        (by rw [molPoly, ite_eq_left le_rfl])
    have hR : HasDerivWithinAt molPoly 0 (Ici 0) 0 := by
      have hd : HasDerivWithinAt (fun w : ℝ ↦ 140 * (w - w ^ 2) ^ 3) 0 (Ici 0) 0 :=
        ((h0_deriv 0).hasDerivWithinAt (s := Ici 0)).congr_deriv (by norm_num)
      refine hd.congr_of_eventuallyEq ?_ (by rw [molPoly, ite_eq_left le_rfl]; norm_num)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with u hu1 hu0
      rw [molPoly]
      rcases (mem_Ici.mp hu0).eq_or_lt with rfl | hpos
      · simp
      · rw [ite_eq_right hpos.not_ge, ite_eq_left (mem_Iio.mp hu1)]
    exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (0 : ℝ))]; exact hL.union hR)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [molPoly1, ite_eq_right ht.not_ge, ite_eq_left ht1]
      refine (h0_deriv t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht ht1] with u hu
      rw [molPoly, ite_eq_right hu.1.not_ge, ite_eq_left hu.2]
    · rw [molPoly1, ite_eq_right (by norm_num), ite_eq_right (lt_irrefl _)]
      have hL : HasDerivWithinAt molPoly 0 (Iic 1) 1 := by
        have h0 : (420 * ((1 : ℝ) - 1 ^ 2) ^ 2 * (1 - 2 * 1)) = 0 := by norm_num
        have hd : HasDerivWithinAt (fun w : ℝ ↦ 140 * (w - w ^ 2) ^ 3) 0 (Iic 1) 1 :=
          h0 ▸ (h0_deriv 1).hasDerivWithinAt
        refine hd.congr_of_eventuallyEq ?_ (by rw [molPoly]; norm_num)
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with u hu0 hu1
        rw [molPoly, ite_eq_right (mem_Ioi.mp hu0).not_ge]
        rcases (mem_Iic.mp hu1).eq_or_lt with rfl | hlt
        · norm_num
        · rw [ite_eq_left hlt]
      have hR : HasDerivWithinAt molPoly 0 (Ici 1) 1 :=
        (hasDerivAt_const 1 0).hasDerivWithinAt.congr
          (fun u hu ↦ by
            rw [molPoly, ite_eq_right (by linarith [mem_Ici.mp hu] : ¬u ≤ 0),
              ite_eq_right (not_lt.mpr (mem_Ici.mp hu))])
          (by rw [molPoly]; norm_num)
      exact hasDerivWithinAt_univ.mp (by rw [← Iic_union_Ici (a := (1 : ℝ))]; exact hL.union hR)
    · rw [molPoly1, ite_eq_right (by linarith), ite_eq_right ht1.not_gt]
      refine (hasDerivAt_const t 0).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with u hu
      rw [molPoly, ite_eq_right (by linarith [mem_Ioi.mp hu]),
        ite_eq_right (not_lt.mpr (mem_Ioi.mp hu).le)]

private lemma continuous_molPoly2 : Continuous molPoly2 := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hcont_p : Continuous (fun u : ℝ ↦ 840 * (u - u ^ 2) * (5 * u ^ 2 - 5 * u + 1)) := by
    fun_prop
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact (continuous_const.continuousAt).congr (by
      filter_upwards [Iio_mem_nhds ht] with u hu
      rw [molPoly2, ite_eq_left (mem_Iio.mp hu).le])
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · refine ((continuous_const (y := (0 : ℝ))).continuousWithinAt).congr ?_ (by simp [molPoly2])
      intro u hu; rw [molPoly2, ite_eq_left (mem_Iio.mp hu).le]
    · refine hcont_p.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [molPoly2])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin]
        with u hu1 hu0
      rw [molPoly2, ite_eq_right (mem_Ioi.mp hu0).not_ge, ite_eq_left (mem_Iio.mp hu1)]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · exact hcont_p.continuousAt.congr (by
        filter_upwards [Ioo_mem_nhds ht ht1] with u hu
        rw [molPoly2, ite_eq_right hu.1.not_ge, ite_eq_left hu.2])
    · rw [continuousAt_iff_continuous_left'_right']
      constructor
      · refine hcont_p.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [molPoly2])
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin]
          with u hu0 hu1
        rw [molPoly2, ite_eq_right (mem_Ioi.mp hu0).not_ge, ite_eq_left (mem_Iio.mp hu1)]
      · refine ((continuous_const (y := (0 : ℝ))).continuousWithinAt).congr ?_ (by simp [molPoly2])
        intro u hu
        rw [molPoly2, ite_eq_right (by linarith [mem_Ioi.mp hu]),
          ite_eq_right (not_lt.mpr (mem_Ioi.mp hu).le)]
    · exact (continuous_const.continuousAt).congr (by
        filter_upwards [Ioi_mem_nhds ht1] with u hu
        rw [molPoly2, ite_eq_right (by linarith [mem_Ioi.mp hu]),
          ite_eq_right (not_lt.mpr (mem_Ioi.mp hu).le)])

private lemma contDiff_two_molPoly : ContDiff ℝ 2 molPoly := by
  have hd1 : deriv molPoly = molPoly1 := funext fun t ↦ (hasDerivAt_molPoly t).deriv
  have hd2 : deriv molPoly1 = molPoly2 := funext fun t ↦ (hasDerivAt_molPoly1 t).deriv
  refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t ↦ (hasDerivAt_molPoly t).differentiableAt,
    by simp, ?_⟩
  rw [hd1, contDiff_one_iff_deriv]
  exact ⟨fun t ↦ (hasDerivAt_molPoly1 t).differentiableAt, hd2 ▸ continuous_molPoly2⟩

private lemma molPoly_nonneg (t : ℝ) : 0 ≤ molPoly t := by
  dsimp only [molPoly]; split_ifs with h1 h2
  · exact le_rfl
  · have : 0 ≤ t - t ^ 2 := by nlinarith
    positivity
  · exact le_rfl

private lemma molPoly_integral_eq_one : ∫ t in (0 : ℝ)..1, molPoly t = 1 := by
  have hcongr : ∀ t ∈ Ioo (0 : ℝ) 1,
      molPoly t = 140 * (t ^ 3 - 3 * t ^ 4 + 3 * t ^ 5 - t ^ 6) := fun t ht ↦ by
    rw [molPoly, ite_eq_right ht.1.not_ge, ite_eq_left ht.2]; ring
  have hIoo : ∫ t in (0 : ℝ)..1, molPoly t =
      ∫ t in (0 : ℝ)..1, 140 * (t ^ 3 - 3 * t ^ 4 + 3 * t ^ 5 - t ^ 6) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    have hae : Ioc (0 : ℝ) 1 =ᵐ[volume] Ioo (0 : ℝ) 1 := Ioo_ae_eq_Ioc.symm
    rw [setIntegral_congr_set hae]
    conv_rhs => rw [setIntegral_congr_set hae]
    exact setIntegral_congr_fun measurableSet_Ioo hcongr
  rw [hIoo, intervalIntegral.integral_const_mul]
  have h3 : IntervalIntegrable (fun t : ℝ ↦ t ^ 3) volume 0 1 :=
    (continuous_pow 3).intervalIntegrable 0 1
  have h4 : IntervalIntegrable (fun t : ℝ ↦ 3 * t ^ 4) volume 0 1 :=
    ((continuous_const.mul (continuous_pow 4))).intervalIntegrable 0 1
  have h5 : IntervalIntegrable (fun t : ℝ ↦ 3 * t ^ 5) volume 0 1 :=
    ((continuous_const.mul (continuous_pow 5))).intervalIntegrable 0 1
  have h6 : IntervalIntegrable (fun t : ℝ ↦ t ^ 6) volume 0 1 :=
    (continuous_pow 6).intervalIntegrable 0 1
  rw [intervalIntegral.integral_sub ((h3.sub h4).add h5) h6,
    intervalIntegral.integral_add (h3.sub h4) h5,
    intervalIntegral.integral_sub h3 h4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow, integral_pow]
  norm_num

private def molKernel (u : ℝ) : ℝ :=
  2 * molPoly (2 * u - 1 / 2)

private lemma molKernel_nonneg (u : ℝ) : 0 ≤ molKernel u :=
  mul_nonneg two_pos.le (molPoly_nonneg _)

private lemma molKernel_abs_le (u : ℝ) : |molKernel u| ≤ 280 := by
  dsimp only [molKernel, molPoly]; split_ifs
  · norm_num
  · have : |(2 * u - 1 / 2) - (2 * u - 1 / 2) ^ 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith
    calc |2 * (140 * ((2 * u - 1 / 2) - (2 * u - 1 / 2) ^ 2) ^ 3)|
        = 280 * |(2 * u - 1 / 2) - (2 * u - 1 / 2) ^ 2| ^ 3 := by
          rw [← mul_assoc, abs_mul, abs_pow, show |(2 : ℝ) * 140| = 280 by norm_num]
      _ ≤ 280 * 1 ^ 3 := by gcongr
      _ = 280 := by norm_num
  · norm_num

private lemma molKernel_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    molKernel u = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hu
  dsimp only [molKernel, molPoly]
  rcases hu with hu1 | hu2
  · rw [ite_eq_left (by linarith), mul_zero]
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), mul_zero]

private lemma contDiff_two_molKernel : ContDiff ℝ 2 molKernel :=
  contDiff_const.mul
    (contDiff_two_molPoly.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma molKernel_deriv_eq_zero_of_notMem {u : ℝ} (hu : u ∉ Ioo (1 / 4 : ℝ) (3 / 4)) :
    deriv molKernel u = 0 ∧ deriv (deriv molKernel) u = 0 := by
  have hd1_eq : ∀ w : ℝ, deriv molKernel w = 4 * molPoly1 (2 * w - 1 / 2) := fun w ↦ by
    have ha : HasDerivAt (fun x : ℝ ↦ 2 * x - 1 / 2) 2 w :=
      (((hasDerivAt_id w).const_mul 2).sub_const (1 / 2)).congr_deriv (by ring)
    have hc := ((hasDerivAt_molPoly (2 * w - 1 / 2)).comp w ha).const_mul 2
    change deriv (fun x ↦ 2 * molPoly (2 * x - 1 / 2)) w = _
    exact hc.deriv.trans (by ring)
  have hd2_eq : ∀ w : ℝ, deriv (deriv molKernel) w = 8 * molPoly2 (2 * w - 1 / 2) := fun w ↦ by
    rw [show deriv molKernel = fun x ↦ 4 * molPoly1 (2 * x - 1 / 2) from funext hd1_eq]
    have ha : HasDerivAt (fun x : ℝ ↦ 2 * x - 1 / 2) 2 w :=
      (((hasDerivAt_id w).const_mul 2).sub_const (1 / 2)).congr_deriv (by ring)
    have hc := ((hasDerivAt_molPoly1 (2 * w - 1 / 2)).comp w ha).const_mul 4
    exact hc.deriv.trans (by ring)
  rw [hd1_eq, hd2_eq]
  simp only [mem_Ioo, not_and_or, not_lt] at hu
  rcases hu with hu1 | hu2
  · have hle : 2 * u - 1 / 2 ≤ 0 := by linarith
    rw [molPoly1, ite_eq_left hle, molPoly2, ite_eq_left hle]
    exact ⟨mul_zero _, mul_zero _⟩
  · have hnot0 : ¬(2 * u - 1 / 2 ≤ 0) := by linarith
    have hnot1 : ¬(2 * u - 1 / 2 < 1) := by linarith
    rw [molPoly1, ite_eq_right hnot0, ite_eq_right hnot1,
      molPoly2, ite_eq_right hnot0, ite_eq_right hnot1]
    exact ⟨mul_zero _, mul_zero _⟩

private lemma molKernel_integral_eq_one : ∫ u in (0 : ℝ)..1, molKernel u = 1 := by
  have hsub : ∫ u in (0 : ℝ)..1, 2 * molPoly (2 * u - 1 / 2) =
      ∫ t in (-1 / 2 : ℝ)..(3 / 2), molPoly t := by
    have h := intervalIntegral.integral_comp_mul_sub (f := molPoly) (a := (0 : ℝ)) (b := 1)
      (c := 2) (d := 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (∫ u in (0 : ℝ)..1, 2 * molPoly (2 * u - 1 / 2)) =
        2 * ∫ u in (0 : ℝ)..1, molPoly (2 * u - 1 / 2) from
      intervalIntegral.integral_const_mul _ _]
    rw [show (2 : ℝ)⁻¹ * ∫ t in (2 * 0 - 1 / 2 : ℝ)..(2 * 1 - 1 / 2), molPoly t =
        (1 / 2 : ℝ) * ∫ t in (-1 / 2 : ℝ)..(3 / 2), molPoly t by norm_num] at h
    linarith
  dsimp only [molKernel]
  rw [hsub]
  have hi1 : IntervalIntegrable molPoly volume (-1 / 2) 0 :=
    (contDiff_two_molPoly.continuous).intervalIntegrable _ _
  have hi2 : IntervalIntegrable molPoly volume 0 1 :=
    (contDiff_two_molPoly.continuous).intervalIntegrable _ _
  have hi3 : IntervalIntegrable molPoly volume 1 (3 / 2) :=
    (contDiff_two_molPoly.continuous).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hz1 : ∫ t in (-1 / 2 : ℝ)..0, molPoly t = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at ht
      rw [molPoly, ite_eq_left ht.2])
  have hz3 : ∫ t in (1 : ℝ)..(3 / 2), molPoly t = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)] at ht
      rw [molPoly, ite_eq_right (by linarith [ht.1]), ite_eq_right (not_lt.mpr ht.1.le)])
  rw [hz1, hz3, zero_add, add_zero, molPoly_integral_eq_one]

private lemma molKernel_bounds :
    ∃ K₁ K₂ K₃ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
      (∀ u : ℝ, |deriv molKernel u| ≤ K₁) ∧
      (∀ u : ℝ, |deriv (deriv molKernel) u| ≤ K₂) ∧
      (∀ u₁ u₂ : ℝ,
        |deriv (deriv molKernel) u₁ - deriv (deriv molKernel) u₂| ≤ K₃ * |u₁ - u₂|) := by
  have hd1_eq : ∀ u : ℝ, deriv molKernel u = 4 * molPoly1 (2 * u - 1 / 2) := fun u ↦ by
    have ha : HasDerivAt (fun w : ℝ ↦ 2 * w - 1 / 2) 2 u :=
      (((hasDerivAt_id u).const_mul 2).sub_const (1 / 2)).congr_deriv (by ring)
    have hc := ((hasDerivAt_molPoly (2 * u - 1 / 2)).comp u ha).const_mul 2
    change deriv (fun w ↦ 2 * molPoly (2 * w - 1 / 2)) u = _
    exact hc.deriv.trans (by ring)
  have hd2_eq : ∀ u : ℝ, deriv (deriv molKernel) u = 8 * molPoly2 (2 * u - 1 / 2) := fun u ↦ by
    rw [show deriv molKernel = fun w ↦ 4 * molPoly1 (2 * w - 1 / 2) from funext hd1_eq]
    have ha : HasDerivAt (fun w : ℝ ↦ 2 * w - 1 / 2) 2 u :=
      (((hasDerivAt_id u).const_mul 2).sub_const (1 / 2)).congr_deriv (by ring)
    have hc := ((hasDerivAt_molPoly1 (2 * u - 1 / 2)).comp u ha).const_mul 4
    exact hc.deriv.trans (by ring)
  have hp1_bdd : ∀ t : ℝ, |molPoly1 t| ≤ 420 := fun t ↦ by
    dsimp only [molPoly1]; split_ifs with h1 h2
    · norm_num
    · have hsq : |t - t ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
      have hlin : |1 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      calc |420 * (t - t ^ 2) ^ 2 * (1 - 2 * t)|
          = 420 * |t - t ^ 2| ^ 2 * |1 - 2 * t| := by
            rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 420)]
        _ ≤ 420 * 1 ^ 2 * 1 := by gcongr
        _ = 420 := by norm_num
    · norm_num
  have hp2_bdd : ∀ t : ℝ, |molPoly2 t| ≤ 9240 := fun t ↦ by
    dsimp only [molPoly2]; split_ifs with h1 h2
    · norm_num
    · have hsq : |t - t ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
      have hq : |5 * t ^ 2 - 5 * t + 1| ≤ 11 := by rw [abs_le]; constructor <;> nlinarith
      calc |840 * (t - t ^ 2) * (5 * t ^ 2 - 5 * t + 1)|
          = 840 * |t - t ^ 2| * |5 * t ^ 2 - 5 * t + 1| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 840)]
        _ ≤ 840 * 1 * 11 := by gcongr
        _ = 9240 := by norm_num
    · norm_num
  have hp2_lip : ∀ t₁ t₂ : ℝ, |molPoly2 t₁ - molPoly2 t₂| ≤ 17640 * |t₁ - t₂| := by
    let q : ℝ → ℝ := fun u ↦ 840 * (u - u ^ 2) * (5 * u ^ 2 - 5 * u + 1)
    let q' : ℝ → ℝ := fun u ↦ 840 * (1 - 2 * u) * (10 * u ^ 2 - 10 * u + 1)
    have hq_eq : ∀ t ∈ Icc (0 : ℝ) 1, molPoly2 t = q t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simp [molPoly2, q]
      · rcases eq_or_lt_of_le ht.2 with rfl | ht1
        · simp [molPoly2, q]
        · rw [molPoly2, ite_eq_right ht0.not_ge, ite_eq_left ht1]
    have hq_deriv : ∀ u : ℝ, HasDerivAt q (q' u) u := fun u ↦ by
      have hp1 : HasDerivAt (fun w : ℝ ↦ w - w ^ 2) (1 - 2 * u) u :=
        ((hasDerivAt_id u).sub (hasDerivAt_pow 2 u)).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun w : ℝ ↦ 5 * w ^ 2 - 5 * w + 1) (10 * u - 5) u := by
        have h1 := ((hasDerivAt_pow 2 u).const_mul 5).sub ((hasDerivAt_id u).const_mul 5)
        exact (h1.add_const 1).congr_deriv (by ring)
      exact ((hp1.const_mul 840).mul hp2).congr_deriv (by dsimp only [q']; ring)
    have h01 : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1,
        |molPoly2 s₁ - molPoly2 s₂| ≤ 17640 * |s₁ - s₂| := by
      intro s₁ hs1 s₂ hs2
      rw [hq_eq s₁ hs1, hq_eq s₂ hs2]
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := q) (f' := q')
        (s := Icc 0 1) (C := 17640)
        (fun u _ ↦ (hq_deriv u).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [Real.norm_eq_abs]; dsimp only [q']
          have hl : |1 - 2 * u| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
          have hq : |10 * u ^ 2 - 10 * u + 1| ≤ 21 := by
            rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2]
          calc |840 * (1 - 2 * u) * (10 * u ^ 2 - 10 * u + 1)|
              = 840 * |1 - 2 * u| * |10 * u ^ 2 - 10 * u + 1| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 840)]
            _ ≤ 840 * 1 * 21 := by gcongr
            _ = 17640 := by norm_num)
        (convex_Icc 0 1) hs2 hs1
      simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
    have hzero_le : ∀ t : ℝ, t ≤ 0 → molPoly2 t = 0 := fun t ht ↦ by simp [molPoly2, ht]
    have hzero_ge : ∀ t : ℝ, 1 ≤ t → molPoly2 t = 0 := fun t ht ↦ by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · simp [molPoly2]
      · simp [molPoly2, show ¬t ≤ 0 by linarith, show ¬t < 1 by linarith]
    have hle : ∀ a b : ℝ, a ≤ b → |molPoly2 a - molPoly2 b| ≤ 17640 * (b - a) := by
      intro a b hab
      let a' : ℝ := max 0 (min 1 a)
      let b' : ℝ := max 0 (min 1 b)
      have ha' : a' ∈ Icc 0 1 := ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 a)⟩
      have hb' : b' ∈ Icc 0 1 := ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 b)⟩
      have ha_eq : molPoly2 a = molPoly2 a' := by
        rcases le_or_gt a 0 with ha0 | ha0
        · have ha'_eq : a' = 0 := by
            dsimp only [a']; rw [min_eq_right (ha0.trans zero_le_one), max_eq_left ha0]
          rw [hzero_le a ha0, ha'_eq, hzero_le 0 le_rfl]
        · rcases le_or_gt 1 a with ha1 | ha1
          · have ha'_eq : a' = 1 := by
              dsimp only [a']; rw [min_eq_left ha1, max_eq_right zero_le_one]
            rw [hzero_ge a ha1, ha'_eq, hzero_ge 1 le_rfl]
          · have ha'_eq : a' = a := by
              dsimp only [a']; rw [min_eq_right ha1.le, max_eq_right ha0.le]
            rw [ha'_eq]
      have hb_eq : molPoly2 b = molPoly2 b' := by
        rcases le_or_gt b 0 with hb0 | hb0
        · have hb'_eq : b' = 0 := by
            dsimp only [b']; rw [min_eq_right (hb0.trans zero_le_one), max_eq_left hb0]
          rw [hzero_le b hb0, hb'_eq, hzero_le 0 le_rfl]
        · rcases le_or_gt 1 b with hb1 | hb1
          · have hb'_eq : b' = 1 := by
              dsimp only [b']; rw [min_eq_left hb1, max_eq_right zero_le_one]
            rw [hzero_ge b hb1, hb'_eq, hzero_ge 1 le_rfl]
          · have hb'_eq : b' = b := by
              dsimp only [b']; rw [min_eq_right hb1.le, max_eq_right hb0.le]
            rw [hb'_eq]
      have hab'_le : |a' - b'| ≤ b - a := by
        have h1 : a' ≤ b' := max_le_max_left 0 (min_le_min_left 1 hab)
        rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
        dsimp only [a', b']
        simp only [min_def, max_def]; split_ifs <;> linarith
      rw [ha_eq, hb_eq]
      exact (h01 a' ha' b' hb').trans (mul_le_mul_of_nonneg_left hab'_le (by norm_num))
    intro t₁ t₂
    rcases le_total t₁ t₂ with h | h
    · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle t₁ t₂ h
    · rw [abs_sub_comm (molPoly2 t₁) (molPoly2 t₂), abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle t₂ t₁ h
  refine ⟨1680, 73920, 282240, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro u; rw [hd1_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [hp1_bdd (2 * u - 1 / 2)]
  · intro u; rw [hd2_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [hp2_bdd (2 * u - 1 / 2)]
  · intro u₁ u₂; rw [hd2_eq, hd2_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h1 := hp2_lip (2 * u₁ - 1 / 2) (2 * u₂ - 1 / 2)
    have h2 : |(2 * u₁ - 1 / 2) - (2 * u₂ - 1 / 2)| = 2 * |u₁ - u₂| := by
      rw [show (2 * u₁ - 1 / 2) - (2 * u₂ - 1 / 2) = 2 * (u₁ - u₂) by ring, abs_mul,
        abs_of_pos two_pos]
    rw [h2] at h1
    linarith

end BumpKernel

/-! ### 2. Right-Sided Mollification of an Arbitrary Candidate Function $\hat{V}$ -/

section MollifiedCandidate

private def clampBox (a b m : ℝ) : ℝ :=
  max a (min b m)

private lemma clampBox_mem {a b : ℝ} (hab : a ≤ b) (m : ℝ) : clampBox a b m ∈ Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_left b m)⟩

private lemma clampBox_eq_self {a b m : ℝ} (hm : m ∈ Icc a b) : clampBox a b m = m := by
  dsimp only [clampBox]; rw [min_eq_right hm.2, max_eq_right hm.1]

private lemma continuous_clampBox (a b : ℝ) : Continuous (clampBox a b) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Right-sided $C^2$ mollification of $\hat{V}(\cdot, \overline{x})$ supported on
$[y + \varepsilon/4, y + 3\varepsilon/4]$. -/
@[nolint defsWithUnderscore]
def vhatMoll (Vhat : ℝ → ℝ → ℝ) (xbar K c ε y m : ℝ) : ℝ :=
  ∫ z in (clampBox xbar (Real.log K + c) m - c)..(Real.log K + c + 1),
    (1 / ε) * molKernel ((z - y) / ε) * Vhat z (clampBox xbar (Real.log K + c) m)

/-- First $y$-derivative of `vhatMoll Vhat xbar K c ε`. -/
@[nolint defsWithUnderscore]
def vhatMollDeriv (Vhat : ℝ → ℝ → ℝ) (xbar K c ε y m : ℝ) : ℝ :=
  ∫ z in (clampBox xbar (Real.log K + c) m - c)..(Real.log K + c + 1),
    -(1 / ε ^ 2) * deriv molKernel ((z - y) / ε) * Vhat z (clampBox xbar (Real.log K + c) m)

/-- Second $y$-derivative of `vhatMoll Vhat xbar K c ε`. -/
@[nolint defsWithUnderscore]
def vhatMollSecondDeriv (Vhat : ℝ → ℝ → ℝ) (xbar K c ε y m : ℝ) : ℝ :=
  ∫ z in (clampBox xbar (Real.log K + c) m - c)..(Real.log K + c + 1),
    (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y) / ε) *
      Vhat z (clampBox xbar (Real.log K + c) m)

private lemma vhatMoll_eq_integral_unit {Vhat : ℝ → ℝ → ℝ} {K c xbar ε y m : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hm : m ∈ Icc xbar (Real.log K + c)) (hy : y ∈ Icc (m - c) (Real.log K + c))
    (hcont_V : ContinuousOn (fun z ↦ Vhat z m) (Icc (m - c) (Real.log K + c + 1))) :
    vhatMoll Vhat xbar K c ε y m = ∫ u in (0 : ℝ)..1, molKernel u * Vhat (y + ε * u) m := by
  dsimp only [vhatMoll]
  rw [clampBox_eq_self hm]
  have hsub_le1 : m - c ≤ y := hy.1
  have hy_le2 : y + ε ≤ Real.log K + c + 1 := by linarith [hy.2]
  have hy_le : y ≤ y + ε := by linarith
  have h1 : m - c ≤ Real.log K + c + 1 := by linarith [hy.1, hy.2]
  have hint_full : IntervalIntegrable
      (fun z ↦ (1 / ε) * molKernel ((z - y) / ε) * Vhat z m)
      volume (m - c) (Real.log K + c + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h1]
    exact (continuous_const.mul (contDiff_two_molKernel.continuous.comp
      ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul hcont_V
  have hint_l : IntervalIntegrable
      (fun z ↦ (1 / ε) * molKernel ((z - y) / ε) * Vhat z m) volume (m - c) y :=
    hint_full.mono_set
      (uIcc_subset_uIcc_left (by rw [uIcc_of_le h1]; exact ⟨hsub_le1, by linarith⟩))
  have hint_m : IntervalIntegrable
      (fun z ↦ (1 / ε) * molKernel ((z - y) / ε) * Vhat z m) volume y (y + ε) :=
    hint_full.mono_set (by
      rw [uIcc_of_le h1, uIcc_of_le hy_le]
      exact fun z hz ↦ ⟨hsub_le1.trans hz.1, hz.2.trans hy_le2⟩)
  have hint_r : IntervalIntegrable
      (fun z ↦ (1 / ε) * molKernel ((z - y) / ε) * Vhat z m) volume (y + ε) (Real.log K + c + 1) :=
    hint_full.mono_set (uIcc_subset_uIcc_right (by rw [uIcc_of_le h1]; exact ⟨by linarith, hy_le2⟩))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_l.trans hint_m) hint_r,
    ← intervalIntegral.integral_add_adjacent_intervals hint_l hint_m]
  have hz_l : ∫ z in (m - c)..y, (1 / ε) * molKernel ((z - y) / ε) * Vhat z m = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz ↦ by
      rw [uIoc_of_le hsub_le1] at hz
      have hnot : (z - y) / ε ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h ↦ by
        have : 0 < (z - y) / ε := lt_trans (by norm_num) h.1
        rw [lt_div_iff₀ hε_pos, zero_mul] at this
        linarith [hz.2]
      rw [molKernel_eq_zero_of_notMem hnot, mul_zero, zero_mul])
  have hz_r : ∫ z in (y + ε)..(Real.log K + c + 1),
      (1 / ε) * molKernel ((z - y) / ε) * Vhat z m = 0 :=
    intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz ↦ by
      rw [uIoc_of_le hy_le2] at hz
      have hnot : (z - y) / ε ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h ↦ by
        have hlt : (z - y) / ε < 1 := lt_trans h.2 (by norm_num)
        rw [div_lt_one hε_pos] at hlt
        linarith [hz.1]
      rw [molKernel_eq_zero_of_notMem hnot, mul_zero, zero_mul])
  rw [hz_l, hz_r, zero_add, add_zero]
  have hcomp := intervalIntegral.integral_comp_mul_add
    (f := fun z ↦ (1 / ε) * molKernel ((z - y) / ε) * Vhat z m)
    (a := (0 : ℝ)) (b := 1) (c := ε) (d := y) hε_pos.ne'
  simp only [mul_zero, zero_add, mul_one, add_comm ε y, smul_eq_mul] at hcomp
  have hrew : (∫ u in (0 : ℝ)..1,
      (1 / ε) * molKernel ((ε * u + y - y) / ε) * Vhat (ε * u + y) m) =
      (1 / ε) * ∫ u in (0 : ℝ)..1, molKernel u * Vhat (y + ε * u) m := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have heq : (ε * u + y - y) / ε = u := by
      rw [add_sub_cancel_right]
      field_simp [hε_pos.ne']
    rw [heq, add_comm (ε * u) y]; ring
  rw [hrew] at hcomp
  have hcomp' := congrArg (fun t ↦ ε * t) hcomp
  have h1 : ε * (ε⁻¹ * ∫ z in y..(y + ε), (1 / ε) * molKernel ((z - y) / ε) * Vhat z m) =
      ∫ z in y..(y + ε), (1 / ε) * molKernel ((z - y) / ε) * Vhat z m := by
    field_simp [hε_pos.ne']
  have h2 : ε * ((1 / ε) * ∫ u in (0 : ℝ)..1, molKernel u * Vhat (y + ε * u) m) =
      ∫ u in (0 : ℝ)..1, molKernel u * Vhat (y + ε * u) m := by
    field_simp [hε_pos.ne']
  rw [h1, h2] at hcomp'
  exact hcomp'.symm

/-- Global $y$-derivatives and $C^2(\mathbb{R})$ regularity of `vhatMoll`. -/
lemma vhatMoll_derivs_and_contDiff {Vhat : ℝ → ℝ → ℝ} {xbar K c ε M₀ : ℝ}
    (hc : 0 < c) (hxk : xbar ≤ Real.log K + c) (hε_pos : 0 < ε) (hM₀ : 0 ≤ M₀)
    (hcont_V : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ Vhat z m) (Icc (m - c) (Real.log K + c + 1)))
    (hbdd_V : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m - c) (Real.log K + c + 1),
      |Vhat z m| ≤ M₀)
    (m : ℝ) :
    (∀ y : ℝ, HasDerivAt (fun u ↦ vhatMoll Vhat xbar K c ε u m)
      (vhatMollDeriv Vhat xbar K c ε y m) y) ∧
    (∀ y : ℝ, HasDerivAt (fun u ↦ vhatMollDeriv Vhat xbar K c ε u m)
      (vhatMollSecondDeriv Vhat xbar K c ε y m) y) ∧
    ContDiff ℝ 2 (fun u ↦ vhatMoll Vhat xbar K c ε u m) := by
  let m' : ℝ := clampBox xbar (Real.log K + c) m
  have hm' : m' ∈ Icc xbar (Real.log K + c) := clampBox_mem hxk m
  have hm'_def : clampBox xbar (Real.log K + c) m = m' := rfl
  have h_le : m' - c ≤ Real.log K + c + 1 := by linarith [hm'.1, hm'.2]
  have hcont_m' := hcont_V m' hm'
  have hbdd_m' := hbdd_V m' hm'
  obtain ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hk1_bd, hk2_bd, hk2_lip⟩ := molKernel_bounds
  have hderiv1 : ∀ y : ℝ, HasDerivAt (fun u ↦ vhatMoll Vhat xbar K c ε u m)
      (vhatMollDeriv Vhat xbar K c ε y m) y := fun y ↦ by
    let F : ℝ → ℝ → ℝ := fun u z ↦ (1 / ε) * molKernel ((z - u) / ε) * Vhat z m'
    let F' : ℝ → ℝ → ℝ := fun u z ↦
      -(1 / ε ^ 2) * deriv molKernel ((z - u) / ε) * Vhat z m'
    have hF_meas : ∀ u : ℝ, AEStronglyMeasurable (F u)
        (volume.restrict (Ι (m' - c) (Real.log K + c + 1))) := fun u ↦ by
      rw [uIoc_of_le h_le]
      have hcF : ContinuousOn (F u) (Icc (m' - c) (Real.log K + c + 1)) :=
        (continuous_const.mul (contDiff_two_molKernel.continuous.comp
          ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul hcont_m'
      exact (hcF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : IntervalIntegrable (F y) volume (m' - c) (Real.log K + c + 1) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h_le]
      exact (continuous_const.mul (contDiff_two_molKernel.continuous.comp
        ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul hcont_m'
    have hF'_meas : AEStronglyMeasurable (F' y)
        (volume.restrict (Ι (m' - c) (Real.log K + c + 1))) := by
      rw [uIoc_of_le h_le]
      have hd1_cont : Continuous (deriv molKernel) :=
        (contDiff_two_molKernel.of_le one_le_two).continuous_deriv le_rfl
      have hcF' : ContinuousOn (F' y) (Icc (m' - c) (Real.log K + c + 1)) :=
        (continuous_const.mul (hd1_cont.comp
          ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul hcont_m'
      exact (hcF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (F := F) (F' := F') (a := m' - c) (b := Real.log K + c + 1) (x₀ := y) (s := univ)
      univ_mem (Eventually.of_forall hF_meas) hF_int hF'_meas
      (ae_of_all _ fun z hz u _ ↦ by
        rw [uIoc_of_le h_le] at hz
        rw [Real.norm_eq_abs]; dsimp only [F']
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε_pos))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hk1_bd _) (by positivity))
          (hbdd_m' z (Ioc_subset_Icc_self hz)) (abs_nonneg _) (by positivity))
      intervalIntegrable_const
      (ae_of_all _ fun z _ u _ ↦ by
        have hsub : HasDerivAt (fun w : ℝ ↦ (z - w) / ε) (-(1 / ε)) u :=
          (((hasDerivAt_const u z).sub (hasDerivAt_id u)).div_const ε).congr_deriv (by ring)
        have hker : HasDerivAt (fun w ↦ molKernel ((z - w) / ε))
            (deriv molKernel ((z - u) / ε) * (-(1 / ε))) u :=
          ((contDiff_two_molKernel.of_le one_le_two).differentiable one_ne_zero _).hasDerivAt.comp
            u hsub
        have htot := ((hker.const_mul (1 / ε)).mul_const (Vhat z m'))
        refine htot.congr_deriv ?_
        dsimp only [F']; ring)
    exact hres.2
  have hderiv2 : ∀ y : ℝ, HasDerivAt (fun u ↦ vhatMollDeriv Vhat xbar K c ε u m)
      (vhatMollSecondDeriv Vhat xbar K c ε y m) y := fun y ↦ by
    let F : ℝ → ℝ → ℝ := fun u z ↦ -(1 / ε ^ 2) * deriv molKernel ((z - u) / ε) * Vhat z m'
    let F' : ℝ → ℝ → ℝ := fun u z ↦
      (1 / ε ^ 3) * deriv (deriv molKernel) ((z - u) / ε) * Vhat z m'
    have hd1_cont : Continuous (deriv molKernel) :=
      (contDiff_two_molKernel.of_le one_le_two).continuous_deriv le_rfl
    have hd2_cont : Continuous (deriv (deriv molKernel)) :=
      (contDiff_two_molKernel.deriv' (n := 1)).continuous_deriv le_rfl
    have hF_meas : ∀ u : ℝ, AEStronglyMeasurable (F u)
        (volume.restrict (Ι (m' - c) (Real.log K + c + 1))) := fun u ↦ by
      rw [uIoc_of_le h_le]
      have hcF : ContinuousOn (F u) (Icc (m' - c) (Real.log K + c + 1)) :=
        (continuous_const.mul (hd1_cont.comp
          ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul hcont_m'
      exact (hcF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hF_int : IntervalIntegrable (F y) volume (m' - c) (Real.log K + c + 1) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h_le]
      exact (continuous_const.mul (hd1_cont.comp
        ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul hcont_m'
    have hF'_meas : AEStronglyMeasurable (F' y)
        (volume.restrict (Ι (m' - c) (Real.log K + c + 1))) := by
      rw [uIoc_of_le h_le]
      have hcF' : ContinuousOn (F' y) (Icc (m' - c) (Real.log K + c + 1)) :=
        (continuous_const.mul (hd2_cont.comp
          ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul hcont_m'
      exact (hcF'.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
      (F := F) (F' := F') (a := m' - c) (b := Real.log K + c + 1) (x₀ := y) (s := univ)
      univ_mem (Eventually.of_forall hF_meas) hF_int hF'_meas
      (ae_of_all _ fun z hz u _ ↦ by
        rw [uIoc_of_le h_le] at hz
        rw [Real.norm_eq_abs]; dsimp only [F']
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hε_pos 3))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hk2_bd _) (by positivity))
          (hbdd_m' z (Ioc_subset_Icc_self hz)) (abs_nonneg _) (by positivity))
      intervalIntegrable_const
      (ae_of_all _ fun z _ u _ ↦ by
        have hsub : HasDerivAt (fun w : ℝ ↦ (z - w) / ε) (-(1 / ε)) u :=
          (((hasDerivAt_const u z).sub (hasDerivAt_id u)).div_const ε).congr_deriv (by ring)
        have hker : HasDerivAt (fun w ↦ deriv molKernel ((z - w) / ε))
            (deriv (deriv molKernel) ((z - u) / ε) * (-(1 / ε))) u :=
          ((contDiff_two_molKernel.deriv' (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp
            u hsub
        have htot := ((hker.const_mul (-(1 / ε ^ 2))).mul_const (Vhat z m'))
        refine htot.congr_deriv ?_
        dsimp only [F']; ring)
    exact hres.2
  have hlip2 : ∀ y₁ y₂ : ℝ,
      |vhatMollSecondDeriv Vhat xbar K c ε y₁ m - vhatMollSecondDeriv Vhat xbar K c ε y₂ m| ≤
        (Real.log K + 2 * c + 1 - xbar) * (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := by
    intro y₁ y₂
    have hd2_cont : Continuous (deriv (deriv molKernel)) :=
      (contDiff_two_molKernel.deriv' (n := 1)).continuous_deriv le_rfl
    have hi : ∀ y : ℝ, IntervalIntegrable
        (fun z ↦ (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y) / ε) * Vhat z m')
        volume (m' - c) (Real.log K + c + 1) := fun y ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h_le]
      exact (continuous_const.mul (hd2_cont.comp
        ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul hcont_m'
    dsimp only [vhatMollSecondDeriv]
    simp only [hm'_def]
    rw [← intervalIntegral.integral_sub (hi y₁) (hi y₂)]
    have hbd_int : ∫ z in (m' - c)..(Real.log K + c + 1),
        ‖(1 / ε ^ 3) * deriv (deriv molKernel) ((z - y₁) / ε) * Vhat z m' -
          (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y₂) / ε) * Vhat z m'‖ ≤
        ∫ _ in (m' - c)..(Real.log K + c + 1), (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := by
      refine intervalIntegral.integral_mono_on h_le (hi y₁ |>.sub (hi y₂)).norm
        intervalIntegrable_const fun z hz ↦ ?_
      rw [Real.norm_eq_abs]
      have hfac : (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y₁) / ε) * Vhat z m' -
          (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y₂) / ε) * Vhat z m' =
          (1 / ε ^ 3) * (deriv (deriv molKernel) ((z - y₁) / ε) -
            deriv (deriv molKernel) ((z - y₂) / ε)) * Vhat z m' := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hε_pos 3))]
      have hl := hk2_lip ((z - y₁) / ε) ((z - y₂) / ε)
      have harg : |(z - y₁) / ε - (z - y₂) / ε| = (1 / ε) * |y₁ - y₂| := by
        rw [show (z - y₁) / ε - (z - y₂) / ε = (-(y₁ - y₂)) / ε by ring, abs_div, abs_neg,
          abs_of_pos hε_pos]; ring
      rw [harg] at hl
      calc (1 / ε ^ 3) * |deriv (deriv molKernel) ((z - y₁) / ε) -
              deriv (deriv molKernel) ((z - y₂) / ε)| * |Vhat z m'|
          ≤ (1 / ε ^ 3) * (K₃ * ((1 / ε) * |y₁ - y₂|)) * M₀ := by
            gcongr; exact hbdd_m' z hz
        _ = (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := by field_simp [hε_pos.ne']
    calc |∫ z in (m' - c)..(Real.log K + c + 1), _|
        ≤ ∫ z in (m' - c)..(Real.log K + c + 1), ‖_‖ :=
          (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm h_le
      _ ≤ ∫ _ in (m' - c)..(Real.log K + c + 1), (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := hbd_int
      _ = (Real.log K + c + 1 - (m' - c)) * ((1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂|) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (Real.log K + 2 * c + 1 - xbar) * (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := by
          have hlen : Real.log K + c + 1 - (m' - c) ≤ Real.log K + 2 * c + 1 - xbar := by
            linarith [hm'.1]
          have hnn : 0 ≤ (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := by positivity
          nlinarith
  have hcont2 : Continuous (fun y ↦ vhatMollSecondDeriv Vhat xbar K c ε y m) := by
    rw [Metric.continuous_iff]; intro y η hη
    let C_lip : ℝ := (Real.log K + 2 * c + 1 - xbar) * (1 / ε ^ 4) * K₃ * M₀ + 1
    have hC_pos : 0 < C_lip := by
      have : 0 ≤ Real.log K + 2 * c + 1 - xbar := by linarith [hxk]
      dsimp only [C_lip]; positivity
    refine ⟨η / C_lip, div_pos hη hC_pos, fun w hw ↦ ?_⟩
    rw [Real.dist_eq] at hw ⊢
    calc |vhatMollSecondDeriv Vhat xbar K c ε w m - vhatMollSecondDeriv Vhat xbar K c ε y m|
        ≤ (Real.log K + 2 * c + 1 - xbar) * (1 / ε ^ 4) * K₃ * M₀ * |w - y| := hlip2 w y
      _ ≤ C_lip * |w - y| := by
          gcongr; exact le_add_of_nonneg_right zero_le_one
      _ < C_lip * (η / C_lip) := mul_lt_mul_of_pos_left hw hC_pos
      _ = η := mul_div_cancel₀ _ hC_pos.ne'
  have hcd : ContDiff ℝ 2 (fun u ↦ vhatMoll Vhat xbar K c ε u m) := by
    have hd1 : deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) =
        fun y ↦ vhatMollDeriv Vhat xbar K c ε y m := funext fun y ↦ (hderiv1 y).deriv
    have hd2 : deriv (fun u ↦ vhatMollDeriv Vhat xbar K c ε u m) =
        fun y ↦ vhatMollSecondDeriv Vhat xbar K c ε y m := funext fun y ↦ (hderiv2 y).deriv
    refine (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun y ↦ (hderiv1 y).differentiableAt, by simp, ?_⟩
    rw [hd1, contDiff_one_iff_deriv]
    exact ⟨fun y ↦ (hderiv2 y).differentiableAt, hd2 ▸ hcont2⟩
  exact ⟨hderiv1, hderiv2, hcd⟩

/-- Joint continuity of `vhatMoll` and its first two $y$-derivatives on
$\mathbb{R} \times \mathbb{R}$. -/
lemma vhatMoll_joint_continuous {Vhat : ℝ → ℝ → ℝ} {xbar K c ε M₀ : ℝ}
    (hc : 0 < c) (hxk : xbar ≤ Real.log K + c) (hε_pos : 0 < ε)
    (hcont_V : ContinuousOn (fun p : ℝ × ℝ ↦ Vhat p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc xbar (Real.log K + c) ∧ p.1 ∈ Icc (p.2 - c) (Real.log K + c + 1)})
    (hbdd_V : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m - c) (Real.log K + c + 1),
      |Vhat z m| ≤ M₀) :
    Continuous (fun p : ℝ × ℝ ↦ vhatMoll Vhat xbar K c ε p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ vhatMollDeriv Vhat xbar K c ε p.1 p.2) ∧
    Continuous (fun p : ℝ × ℝ ↦ vhatMollSecondDeriv Vhat xbar K c ε p.1 p.2) := by
  obtain ⟨K₁, K₂, _, hK₁, hK₂, _, hk1_bd, hk2_bd, _⟩ := molKernel_bounds
  have hker_cont_gen : ∀ (g : ℝ → ℝ) (Cg : ℝ), Continuous g → 0 ≤ Cg → (∀ u, |g u| ≤ Cg) →
      Continuous (fun p : ℝ × ℝ ↦
        ∫ z in (clampBox xbar (Real.log K + c) p.2 - c)..(Real.log K + c + 1),
          g ((z - p.1) / ε) * Vhat z (clampBox xbar (Real.log K + c) p.2)) := by
    intro g Cg hg_cont hCg hg_bd
    let cl : ℝ → ℝ := clampBox xbar (Real.log K + c)
    let len : ℝ → ℝ := fun m ↦ Real.log K + c + 1 - (cl m - c)
    have hcl_cont : Continuous cl := continuous_clampBox xbar (Real.log K + c)
    have hlen_cont : Continuous len := continuous_const.sub (hcl_cont.sub continuous_const)
    have hlen_pos : ∀ m : ℝ, 0 < len m := fun m ↦ by
      have hm := clampBox_mem hxk m; dsimp only [len, cl]; linarith [hm.2]
    let H : (ℝ × ℝ) → ℝ → ℝ := fun p θ ↦
      g (((cl p.2 - c + len p.2 * θ) - p.1) / ε) * Vhat (cl p.2 - c + len p.2 * θ) (cl p.2)
    have heq_int : ∀ p : ℝ × ℝ,
        (∫ z in (cl p.2 - c)..(Real.log K + c + 1), g ((z - p.1) / ε) * Vhat z (cl p.2)) =
        len p.2 * ∫ θ in (0 : ℝ)..1, H p θ := fun p ↦ by
      have hcomp := intervalIntegral.integral_comp_mul_add
        (f := fun z ↦ g ((z - p.1) / ε) * Vhat z (cl p.2))
        (a := (0 : ℝ)) (b := 1) (c := len p.2) (d := cl p.2 - c) (hlen_pos p.2).ne'
      simp only [mul_zero, zero_add, mul_one, smul_eq_mul] at hcomp
      have hend : len p.2 + (cl p.2 - c) = Real.log K + c + 1 := by dsimp only [len]; ring
      rw [hend] at hcomp
      have hH_eq : (fun θ ↦ g (((len p.2 * θ + (cl p.2 - c)) - p.1) / ε) *
          Vhat (len p.2 * θ + (cl p.2 - c)) (cl p.2)) = H p := by
        ext θ; dsimp only [H]; rw [add_comm (len p.2 * θ) (cl p.2 - c)]
      rw [hH_eq] at hcomp
      have h1 := congrArg (fun t ↦ len p.2 * t) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ (hlen_pos p.2).ne', one_mul] at h1
      exact h1.symm
    have hInt_cont : Continuous (fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1, H p θ) := by
      rw [continuous_iff_continuousAt]; intro p₀
      have h_eq_ioc : (fun p : ℝ × ℝ ↦ ∫ θ in (0 : ℝ)..1, H p θ) =
          fun p ↦ ∫ θ in Ioc (0 : ℝ) 1, H p θ := funext fun p ↦
        intervalIntegral.integral_of_le zero_le_one
      rw [h_eq_ioc]
      refine continuousAt_of_dominated (F := H) (bound := fun _ ↦ Cg * M₀)
        (x₀ := p₀) (μ := volume.restrict (Ioc 0 1)) ?_ ?_
        (integrableOn_const (C := Cg * M₀) (hs := measure_Ioc_lt_top.ne)) ?_
      · refine Eventually.of_forall fun p ↦ ?_
        have hmap_p : Continuous (fun θ : ℝ ↦ (cl p.2 - c + len p.2 * θ, cl p.2)) :=
          (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_const
        have hV_p : ContinuousOn (fun θ ↦ Vhat (cl p.2 - c + len p.2 * θ) (cl p.2)) (Icc 0 1) :=
          hcont_V.comp hmap_p.continuousOn fun θ hθ ↦ by
            have hm := clampBox_mem hxk p.2
            refine ⟨hm, ?_, ?_⟩
            · nlinarith [hlen_pos p.2, hθ.1]
            · dsimp only [len]; nlinarith [hlen_pos p.2, hθ.2]
        have hg_p : Continuous (fun θ : ℝ ↦ g (((cl p.2 - c + len p.2 * θ) - p.1) / ε)) :=
          hg_cont.comp (((continuous_const.add (continuous_const.mul continuous_id)).sub
            continuous_const).div_const ε)
        have hp_cont : ContinuousOn (H p) (Icc 0 1) := hg_p.continuousOn.mul hV_p
        exact (hp_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun p ↦ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        rw [Real.norm_eq_abs]; dsimp only [H]
        rw [abs_mul]
        have hm := clampBox_mem hxk p.2
        have hz_mem : cl p.2 - c + len p.2 * θ ∈ Icc (cl p.2 - c) (Real.log K + c + 1) := by
          dsimp only [len]; constructor <;> nlinarith [hlen_pos p.2, hθ.1, hθ.2]
        exact mul_le_mul (hg_bd _) (hbdd_V (cl p.2) hm _ hz_mem) (abs_nonneg _) hCg
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hmap_θ : Continuous (fun p : ℝ × ℝ ↦ (cl p.2 - c + len p.2 * θ, cl p.2)) :=
          (((hcl_cont.comp continuous_snd).sub continuous_const).add
            ((hlen_cont.comp continuous_snd).mul continuous_const)).prodMk
            (hcl_cont.comp continuous_snd)
        have hV_θ : ContinuousOn
            (fun p : ℝ × ℝ ↦ Vhat (cl p.2 - c + len p.2 * θ) (cl p.2)) univ :=
          hcont_V.comp hmap_θ.continuousOn fun p _ ↦ by
            have hm := clampBox_mem hxk p.2
            refine ⟨hm, ?_, ?_⟩
            · nlinarith [hlen_pos p.2, hθ.1]
            · dsimp only [len]; nlinarith [hlen_pos p.2, hθ.2]
        have hg_θ : Continuous (fun p : ℝ × ℝ ↦
            g (((cl p.2 - c + len p.2 * θ) - p.1) / ε)) :=
          hg_cont.comp (((((hcl_cont.comp continuous_snd).sub continuous_const).add
            ((hlen_cont.comp continuous_snd).mul continuous_const)).sub
            continuous_fst).div_const ε)
        have h_slice : Continuous (fun p : ℝ × ℝ ↦ H p θ) :=
          continuousOn_univ.mp (hg_θ.continuousOn.mul hV_θ)
        exact h_slice.continuousAt
    rw [show (fun p : ℝ × ℝ ↦ ∫ z in (cl p.2 - c)..(Real.log K + c + 1),
        g ((z - p.1) / ε) * Vhat z (cl p.2)) = fun p ↦ len p.2 * ∫ θ in (0 : ℝ)..1, H p θ from
      funext heq_int]
    exact (hlen_cont.comp continuous_snd).mul hInt_cont
  have hc0 := hker_cont_gen (fun u ↦ (1 / ε) * molKernel u) ((1 / ε) * 280)
    (continuous_const.mul contDiff_two_molKernel.continuous) (by positivity)
    (fun u ↦ by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hε_pos)]
      exact mul_le_mul_of_nonneg_left (molKernel_abs_le u) (one_div_nonneg.mpr hε_pos.le))
  have hd1_cont : Continuous (deriv molKernel) :=
    (contDiff_two_molKernel.of_le one_le_two).continuous_deriv le_rfl
  have hc1 := hker_cont_gen (fun u ↦ -(1 / ε ^ 2) * deriv molKernel u) ((1 / ε ^ 2) * K₁)
    (continuous_const.mul hd1_cont) (by positivity)
    (fun u ↦ by
      rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε_pos))]
      exact mul_le_mul_of_nonneg_left (hk1_bd u) (one_div_nonneg.mpr (sq_nonneg ε)))
  have hd2_cont : Continuous (deriv (deriv molKernel)) :=
    (contDiff_two_molKernel.deriv' (n := 1)).continuous_deriv le_rfl
  have hc2 := hker_cont_gen (fun u ↦ (1 / ε ^ 3) * deriv (deriv molKernel) u) ((1 / ε ^ 3) * K₂)
    (continuous_const.mul hd2_cont) (by positivity)
    (fun u ↦ by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hε_pos 3))]
      exact mul_le_mul_of_nonneg_left (hk2_bd u) (one_div_nonneg.mpr (pow_nonneg hε_pos.le 3)))
  exact ⟨hc0, hc1, hc2⟩

private lemma vhatMoll_ker_abs_le {Vhat : ℝ → ℝ → ℝ} {xbar K c ε M₀ : ℝ}
    (hc : 0 < c) (hxk : xbar ≤ Real.log K + c) (hM₀ : 0 ≤ M₀)
    (hcont_V : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ Vhat z m) (Icc (m - c) (Real.log K + c + 1)))
    (hbdd_V : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m - c) (Real.log K + c + 1),
      |Vhat z m| ≤ M₀)
    {g : ℝ → ℝ} {Cg : ℝ} (hg_cont : Continuous g) (hCg : 0 ≤ Cg) (hg_bd : ∀ u, |g u| ≤ Cg)
    (y m : ℝ) :
    |∫ z in (clampBox xbar (Real.log K + c) m - c)..(Real.log K + c + 1),
      g ((z - y) / ε) * Vhat z (clampBox xbar (Real.log K + c) m)| ≤
      (Real.log K + 2 * c + 1 - xbar) * Cg * M₀ := by
  let m' := clampBox xbar (Real.log K + c) m
  have hm' : m' ∈ Icc xbar (Real.log K + c) := clampBox_mem hxk m
  have h_le : m' - c ≤ Real.log K + c + 1 := by linarith [hm'.1, hm'.2]
  have hi : IntervalIntegrable
      (fun z ↦ g ((z - y) / ε) * Vhat z m') volume (m' - c) (Real.log K + c + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h_le]
    exact (hg_cont.comp ((continuous_id.sub continuous_const).div_const ε)).continuousOn.mul
      (hcont_V m' hm')
  calc |∫ z in (m' - c)..(Real.log K + c + 1), g ((z - y) / ε) * Vhat z m'|
      ≤ ∫ z in (m' - c)..(Real.log K + c + 1), ‖g ((z - y) / ε) * Vhat z m'‖ :=
        (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm h_le
    _ ≤ ∫ _ in (m' - c)..(Real.log K + c + 1), Cg * M₀ := by
        refine intervalIntegral.integral_mono_on h_le hi.norm intervalIntegrable_const fun z hz ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hg_bd _) (hbdd_V m' hm' z hz) (abs_nonneg _) hCg
    _ = (Real.log K + c + 1 - (m' - c)) * (Cg * M₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (Real.log K + 2 * c + 1 - xbar) * Cg * M₀ := by
        have hlen : Real.log K + c + 1 - (m' - c) ≤ Real.log K + 2 * c + 1 - xbar := by
          linarith [hm'.1]
        have hnn : 0 ≤ Cg * M₀ := mul_nonneg hCg hM₀
        nlinarith

/-- Uniform bounds on `vhatMoll` and its first two $y$-derivatives, together with a uniform
Lipschitz bound on `vhatMollSecondDeriv` in $y$. -/
lemma vhatMoll_uniform_bounds {Vhat : ℝ → ℝ → ℝ} {r σ xbar K c ε M₀ : ℝ}
    (hc : 0 < c) (hxk : xbar ≤ Real.log K + c) (hε_pos : 0 < ε) (hM₀ : 0 ≤ M₀)
    (hcont_V : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ Vhat z m) (Icc (m - c) (Real.log K + c + 1)))
    (hbdd_V : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m - c) (Real.log K + c + 1),
      |Vhat z m| ≤ M₀) :
    ∃ M₀ε M₁ε M₂'ε M₂ε L₂ε : ℝ,
      0 ≤ M₀ε ∧ 0 ≤ M₁ε ∧ 0 ≤ M₂'ε ∧ 0 ≤ M₂ε ∧ 0 ≤ L₂ε ∧
      (∀ y m : ℝ, |vhatMoll Vhat xbar K c ε y m| ≤ M₀ε) ∧
      (∀ y m : ℝ, |vhatMollDeriv Vhat xbar K c ε y m| ≤ M₁ε) ∧
      (∀ y m : ℝ, |vhatMollSecondDeriv Vhat xbar K c ε y m| ≤ M₂'ε) ∧
      (∀ y m : ℝ, |bsGenerator r σ (fun u ↦ vhatMoll Vhat xbar K c ε u m) y -
        r * vhatMoll Vhat xbar K c ε y m| ≤ M₂ε) ∧
      (∀ y₁ y₂ m : ℝ,
        |vhatMollSecondDeriv Vhat xbar K c ε y₁ m - vhatMollSecondDeriv Vhat xbar K c ε y₂ m| ≤
          L₂ε * |y₁ - y₂|) := by
  obtain ⟨K₁, K₂, K₃, hK₁, hK₂, hK₃, hk1_bd, hk2_bd, hk2_lip⟩ := molKernel_bounds
  let W : ℝ := Real.log K + 2 * c + 1 - xbar
  have hW : 0 ≤ W := by dsimp only [W]; linarith
  let M₀ε : ℝ := W * ((1 / ε) * 280) * M₀
  let M₁ε : ℝ := W * ((1 / ε ^ 2) * K₁) * M₀
  let M₂'ε : ℝ := W * ((1 / ε ^ 3) * K₂) * M₀
  let M₂ε : ℝ := |r - σ ^ 2 / 2| * M₁ε + (σ ^ 2 / 2) * M₂'ε + |r| * M₀ε
  let L₂ε : ℝ := W * (1 / ε ^ 4) * K₃ * M₀
  have hd1_cont : Continuous (deriv molKernel) :=
    (contDiff_two_molKernel.of_le one_le_two).continuous_deriv le_rfl
  have hd2_cont : Continuous (deriv (deriv molKernel)) :=
    (contDiff_two_molKernel.deriv' (n := 1)).continuous_deriv le_rfl
  have hb0 : ∀ y m : ℝ, |vhatMoll Vhat xbar K c ε y m| ≤ M₀ε := fun y m ↦
    vhatMoll_ker_abs_le hc hxk hM₀ hcont_V hbdd_V (g := fun u ↦ (1 / ε) * molKernel u)
      (continuous_const.mul contDiff_two_molKernel.continuous)
      (by positivity : 0 ≤ (1 / ε) * 280)
      (fun u ↦ by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hε_pos)]
        exact mul_le_mul_of_nonneg_left (molKernel_abs_le u) (one_div_nonneg.mpr hε_pos.le))
      y m
  have hb1 : ∀ y m : ℝ, |vhatMollDeriv Vhat xbar K c ε y m| ≤ M₁ε := fun y m ↦
    vhatMoll_ker_abs_le hc hxk hM₀ hcont_V hbdd_V
      (g := fun u ↦ -(1 / ε ^ 2) * deriv molKernel u) (continuous_const.mul hd1_cont)
      (by positivity : 0 ≤ (1 / ε ^ 2) * K₁)
      (fun u ↦ by
        rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hε_pos))]
        exact mul_le_mul_of_nonneg_left (hk1_bd u) (one_div_nonneg.mpr (sq_nonneg ε)))
      y m
  have hb2 : ∀ y m : ℝ, |vhatMollSecondDeriv Vhat xbar K c ε y m| ≤ M₂'ε := fun y m ↦
    vhatMoll_ker_abs_le hc hxk hM₀ hcont_V hbdd_V
      (g := fun u ↦ (1 / ε ^ 3) * deriv (deriv molKernel) u) (continuous_const.mul hd2_cont)
      (by positivity : 0 ≤ (1 / ε ^ 3) * K₂)
      (fun u ↦ by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hε_pos 3))]
        exact mul_le_mul_of_nonneg_left (hk2_bd u) (one_div_nonneg.mpr (pow_nonneg hε_pos.le 3)))
      y m
  refine ⟨M₀ε, M₁ε, M₂'ε, M₂ε, L₂ε,
    by positivity, by positivity, by positivity, by positivity, by positivity,
    hb0, hb1, hb2, ?_, ?_⟩
  · intro y m
    obtain ⟨hd1, hd2, _⟩ := vhatMoll_derivs_and_contDiff hc hxk hε_pos hM₀ hcont_V hbdd_V m
    have h1 : |deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) y| ≤ M₁ε := by
      rw [(hd1 y).deriv]; exact hb1 y m
    have h2 : |deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m)) y| ≤ M₂'ε := by
      have hd_eq : deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) =
          fun u ↦ vhatMollDeriv Vhat xbar K c ε u m := funext fun u ↦ (hd1 u).deriv
      rw [hd_eq, (hd2 y).deriv]; exact hb2 y m
    rw [bsGenerator_def]
    calc |(r - σ ^ 2 / 2) * deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) y +
          (σ ^ 2 / 2) * deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m)) y -
          r * vhatMoll Vhat xbar K c ε y m|
        ≤ |(r - σ ^ 2 / 2) * deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) y +
            (σ ^ 2 / 2) * deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m)) y| +
            |r * vhatMoll Vhat xbar K c ε y m| := abs_sub _ _
      _ ≤ |(r - σ ^ 2 / 2) * deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) y| +
            |(σ ^ 2 / 2) * deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m)) y| +
            |r * vhatMoll Vhat xbar K c ε y m| := by
          linarith [abs_add_le
            ((r - σ ^ 2 / 2) * deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) y)
            ((σ ^ 2 / 2) * deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m)) y)]
      _ = |r - σ ^ 2 / 2| * |deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) y| +
            (σ ^ 2 / 2) * |deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m)) y| +
            |r| * |vhatMoll Vhat xbar K c ε y m| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ ^ 2 / 2)]
      _ ≤ M₂ε := by
          have h0 := hb0 y m
          dsimp only [M₂ε]; gcongr
  · intro y₁ y₂ m
    let m' := clampBox xbar (Real.log K + c) m
    have hm' : m' ∈ Icc xbar (Real.log K + c) := clampBox_mem hxk m
    have hm'_def : clampBox xbar (Real.log K + c) m = m' := rfl
    have h_le : m' - c ≤ Real.log K + c + 1 := by linarith [hm'.1, hm'.2]
    have hi : ∀ y : ℝ, IntervalIntegrable
        (fun z ↦ (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y) / ε) * Vhat z m')
        volume (m' - c) (Real.log K + c + 1) := fun y ↦ by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h_le]
      exact (continuous_const.mul (hd2_cont.comp
        ((continuous_id.sub continuous_const).div_const ε))).continuousOn.mul (hcont_V m' hm')
    dsimp only [vhatMollSecondDeriv]
    simp only [hm'_def]
    rw [← intervalIntegral.integral_sub (hi y₁) (hi y₂)]
    have hbd_int : ∫ z in (m' - c)..(Real.log K + c + 1),
        ‖(1 / ε ^ 3) * deriv (deriv molKernel) ((z - y₁) / ε) * Vhat z m' -
          (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y₂) / ε) * Vhat z m'‖ ≤
        ∫ _ in (m' - c)..(Real.log K + c + 1), (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := by
      refine intervalIntegral.integral_mono_on h_le (hi y₁ |>.sub (hi y₂)).norm
        intervalIntegrable_const fun z hz ↦ ?_
      rw [Real.norm_eq_abs]
      have hfac : (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y₁) / ε) * Vhat z m' -
          (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y₂) / ε) * Vhat z m' =
          (1 / ε ^ 3) * (deriv (deriv molKernel) ((z - y₁) / ε) -
            deriv (deriv molKernel) ((z - y₂) / ε)) * Vhat z m' := by ring
      rw [hfac, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hε_pos 3))]
      have hl := hk2_lip ((z - y₁) / ε) ((z - y₂) / ε)
      have harg : |(z - y₁) / ε - (z - y₂) / ε| = (1 / ε) * |y₁ - y₂| := by
        rw [show (z - y₁) / ε - (z - y₂) / ε = (-(y₁ - y₂)) / ε by ring, abs_div, abs_neg,
          abs_of_pos hε_pos]; ring
      rw [harg] at hl
      calc (1 / ε ^ 3) * |deriv (deriv molKernel) ((z - y₁) / ε) -
              deriv (deriv molKernel) ((z - y₂) / ε)| * |Vhat z m'|
          ≤ (1 / ε ^ 3) * (K₃ * ((1 / ε) * |y₁ - y₂|)) * M₀ := by
            gcongr; exact hbdd_V m' hm' z hz
        _ = (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := by field_simp [hε_pos.ne']
    calc |∫ z in (m' - c)..(Real.log K + c + 1), _|
        ≤ ∫ z in (m' - c)..(Real.log K + c + 1), ‖_‖ :=
          (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm h_le
      _ ≤ ∫ _ in (m' - c)..(Real.log K + c + 1), (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := hbd_int
      _ = (Real.log K + c + 1 - (m' - c)) * ((1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂|) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ L₂ε * |y₁ - y₂| := by
          have hlen : Real.log K + c + 1 - (m' - c) ≤ W := by dsimp only [W]; linarith [hm'.1]
          have hnn : 0 ≤ (1 / ε ^ 4) * K₃ * M₀ * |y₁ - y₂| := by positivity
          dsimp only [L₂ε]; nlinarith

/-- Preservation of $(\mathcal{L}\hat{V} - r\hat{V}) \le 0$ under right-sided mollification on
$y \in [\overline{x} - c, \log K + c]$ via two-step integration by parts. -/
lemma vhatMoll_bsGenerator_sub_nonpos {Vhat : ℝ → ℝ → ℝ} {b : ℝ → ℝ}
    {r σ xbar K c ε M₀ y m : ℝ}
    (hc : 0 < c) (hxk : xbar ≤ Real.log K + c) (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hM₀ : 0 ≤ M₀)
    (hcont_V : ∀ m' ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ Vhat z m') (Icc (m' - c) (Real.log K + c + 1)))
    (hbdd_V : ∀ m' ∈ Icc xbar (Real.log K + c), ∀ z ∈ Icc (m' - c) (Real.log K + c + 1),
      |Vhat z m'| ≤ M₀)
    (hm : m ∈ Icc xbar (Real.log K + c)) (hy : y ∈ Icc (m - c) (Real.log K + c))
    (hV_d1 : ∀ z ∈ Ioo (m - c) (Real.log K + c + 1), DifferentiableAt ℝ (fun u ↦ Vhat u m) z)
    (hV_c1 : ContinuousOn (fun z ↦ deriv (fun u ↦ Vhat u m) z) (Ioo (m - c) (Real.log K + c + 1)))
    (hV_d2 : ∀ z ∈ Ioo (m - c) (Real.log K + c + 1), z ≠ b m →
      DifferentiableAt ℝ (deriv (fun u ↦ Vhat u m)) z)
    (hV_c2 : ContinuousOn (fun z ↦ deriv (deriv (fun u ↦ Vhat u m)) z)
      (Ioo (m - c) (Real.log K + c + 1) \ {b m}))
    (hV_b2 : ∃ M₂ : ℝ, ∀ z ∈ Ioo (m - c) (Real.log K + c + 1), z ≠ b m →
      |deriv (deriv (fun u ↦ Vhat u m)) z| ≤ M₂)
    (hV_hjb : ∀ z ∈ Ioo (m - c) (Real.log K + c + 1), z ≠ b m →
      bsGenerator r σ (fun u ↦ Vhat u m) z - r * Vhat z m ≤ 0) :
    bsGenerator r σ (fun u ↦ vhatMoll Vhat xbar K c ε u m) y -
      r * vhatMoll Vhat xbar K c ε y m ≤ 0 := by
  obtain ⟨hd1_m, hd2_m, _⟩ := vhatMoll_derivs_and_contDiff hc hxk hε_pos hM₀ hcont_V hbdd_V m
  have hd_eq1 : deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) y =
      vhatMollDeriv Vhat xbar K c ε y m := (hd1_m y).deriv
  have hd_eq2 : deriv (deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m)) y =
      vhatMollSecondDeriv Vhat xbar K c ε y m := by
    rw [show deriv (fun u ↦ vhatMoll Vhat xbar K c ε u m) =
        fun u ↦ vhatMollDeriv Vhat xbar K c ε u m from funext fun u ↦ (hd1_m u).deriv]
    exact (hd2_m y).deriv
  rw [bsGenerator_def, hd_eq1, hd_eq2]
  let α : ℝ := y + ε / 4
  let β : ℝ := y + 3 * ε / 4
  have hmc_lt_α : m - c < α := by dsimp only [α]; linarith [hy.1]
  have hα_lt_β : α < β := by dsimp only [α, β]; linarith
  have hβ_lt_end : β < Real.log K + c + 1 := by dsimp only [β]; linarith [hy.2]
  have hsub_full : Icc α β ⊆ Ioo (m - c) (Real.log K + c + 1) := fun z hz ↦
    ⟨hmc_lt_α.trans_le hz.1, hz.2.trans_lt hβ_lt_end⟩
  have hcont_m := hcont_V m hm
  let φ : ℝ → ℝ := fun z ↦ (1 / ε) * molKernel ((z - y) / ε)
  let φ' : ℝ → ℝ := fun z ↦ (1 / ε ^ 2) * deriv molKernel ((z - y) / ε)
  let φ'' : ℝ → ℝ := fun z ↦ (1 / ε ^ 3) * deriv (deriv molKernel) ((z - y) / ε)
  have hφ_cd : ContDiff ℝ 2 φ :=
    contDiff_const.mul (contDiff_two_molKernel.comp ((contDiff_id.sub contDiff_const).div_const ε))
  have hφ_d1 : ∀ z : ℝ, HasDerivAt φ (φ' z) z := fun z ↦ by
    have ha : HasDerivAt (fun w : ℝ ↦ (w - y) / ε) (1 / ε) z :=
      (((hasDerivAt_id z).sub_const y).div_const ε).congr_deriv (by ring)
    have hcomp := (((contDiff_two_molKernel.of_le one_le_two).differentiable
      one_ne_zero ((z - y) / ε)).hasDerivAt.comp z ha).const_mul (1 / ε)
    refine hcomp.congr_deriv ?_; dsimp only [φ']; ring
  have hφ_d2 : ∀ z : ℝ, HasDerivAt φ' (φ'' z) z := fun z ↦ by
    have ha : HasDerivAt (fun w : ℝ ↦ (w - y) / ε) (1 / ε) z :=
      (((hasDerivAt_id z).sub_const y).div_const ε).congr_deriv (by ring)
    have hcomp := (((contDiff_two_molKernel.deriv' (n := 1)).differentiable
      one_ne_zero ((z - y) / ε)).hasDerivAt.comp z ha).const_mul (1 / ε ^ 2)
    refine hcomp.congr_deriv ?_; dsimp only [φ'']; ring
  have hφ'_cont : Continuous φ' := by
    have : φ' = deriv φ := funext fun z ↦ (hφ_d1 z).deriv.symm
    rw [this]; exact (hφ_cd.of_le one_le_two).continuous_deriv le_rfl
  have hφ''_cont : Continuous φ'' := by
    have : φ'' = deriv (deriv φ) := funext fun z ↦ by
      rw [show deriv φ = φ' from funext fun w ↦ (hφ_d1 w).deriv]
      exact (hφ_d2 z).deriv.symm
    rw [this]; exact (hφ_cd.deriv' (n := 1)).continuous_deriv le_rfl
  have hφ_zero : ∀ z ∉ Ioo α β, φ z = 0 ∧ φ' z = 0 ∧ φ'' z = 0 := fun z hz ↦ by
    have hnot : (z - y) / ε ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun h ↦ by
      apply hz
      refine ⟨?_, ?_⟩
      · have := (lt_div_iff₀ hε_pos).mp h.1; dsimp only [α]; linarith
      · have := (div_lt_iff₀ hε_pos).mp h.2; dsimp only [β]; linarith
    obtain ⟨h1, h2⟩ := molKernel_deriv_eq_zero_of_notMem hnot
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [φ]; rw [molKernel_eq_zero_of_notMem hnot, mul_zero]
    · dsimp only [φ']; rw [h1, mul_zero]
    · dsimp only [φ'']; rw [h2, mul_zero]
  have hα_not : α ∉ Ioo α β := fun h ↦ (lt_irrefl α) h.1
  have hβ_not : β ∉ Ioo α β := fun h ↦ (lt_irrefl β) h.2
  have hsplit_eq : ∀ (g : ℝ → ℝ), Continuous g →
      (∀ z ∉ Ioo α β, g z = 0) →
      (∫ z in (clampBox xbar (Real.log K + c) m - c)..(Real.log K + c + 1),
        g z * Vhat z (clampBox xbar (Real.log K + c) m)) =
      ∫ z in α..β, g z * Vhat z m := by
    intro g hg_cont hg_zero
    rw [clampBox_eq_self hm]
    have h_le : m - c ≤ Real.log K + c + 1 := by linarith [hmc_lt_α, hα_lt_β, hβ_lt_end]
    have hi_full : IntervalIntegrable
        (fun z ↦ g z * Vhat z m) volume (m - c) (Real.log K + c + 1) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le h_le]; exact hg_cont.continuousOn.mul hcont_m
    have hi_l : IntervalIntegrable (fun z ↦ g z * Vhat z m) volume (m - c) α :=
      hi_full.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le h_le]; exact ⟨hmc_lt_α.le, by linarith⟩))
    have hi_m : IntervalIntegrable (fun z ↦ g z * Vhat z m) volume α β :=
      hi_full.mono_set (by
        rw [uIcc_of_le h_le, uIcc_of_le hα_lt_β.le]
        exact fun z hz ↦ ⟨hmc_lt_α.le.trans hz.1, hz.2.trans hβ_lt_end.le⟩)
    have hi_r : IntervalIntegrable
        (fun z ↦ g z * Vhat z m) volume β (Real.log K + c + 1) :=
      hi_full.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le h_le]; exact ⟨by linarith, hβ_lt_end.le⟩))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi_l.trans hi_m) hi_r,
      ← intervalIntegral.integral_add_adjacent_intervals hi_l hi_m]
    have hzl : ∫ z in (m - c)..α, g z * Vhat z m = 0 :=
      intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz ↦ by
        rw [uIoc_of_le hmc_lt_α.le] at hz
        rw [hg_zero z (fun h ↦ (not_lt.mpr hz.2) h.1), zero_mul])
    have hzr : ∫ z in β..(Real.log K + c + 1), g z * Vhat z m = 0 :=
      intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz ↦ by
        rw [uIoc_of_le hβ_lt_end.le] at hz
        rw [hg_zero z (fun h ↦ (not_lt.mpr hz.1.le) h.2), zero_mul])
    rw [hzl, hzr, zero_add, add_zero]
  have hv0_eq : vhatMoll Vhat xbar K c ε y m = ∫ z in α..β, φ z * Vhat z m :=
    hsplit_eq φ hφ_cd.continuous (fun z hz ↦ (hφ_zero z hz).1)
  have hv1_eq : vhatMollDeriv Vhat xbar K c ε y m = ∫ z in α..β, (-φ' z) * Vhat z m := by
    rw [← hsplit_eq (fun z ↦ -φ' z) hφ'_cont.neg (fun z hz ↦ by rw [(hφ_zero z hz).2.1, neg_zero])]
    dsimp only [vhatMollDeriv]
    refine intervalIntegral.integral_congr fun z _ ↦ by dsimp only [φ']; ring
  have hv2_eq : vhatMollSecondDeriv Vhat xbar K c ε y m = ∫ z in α..β, φ'' z * Vhat z m :=
    hsplit_eq φ'' hφ''_cont (fun z hz ↦ (hφ_zero z hz).2.2)
  let f : ℝ → ℝ := fun z ↦ Vhat z m
  let f' : ℝ → ℝ := fun z ↦ deriv (fun u ↦ Vhat u m) z
  let f'' : ℝ → ℝ := fun z ↦ deriv (deriv (fun u ↦ Vhat u m)) z
  have hf_cont : ContinuousOn f (Icc α β) := hcont_m.mono fun z hz ↦
    ⟨hmc_lt_α.le.trans hz.1, hz.2.trans hβ_lt_end.le⟩
  have hf'_cont : ContinuousOn f' (Icc α β) := hV_c1.mono hsub_full
  have hf'_int : IntervalIntegrable f' volume α β :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hα_lt_β.le])
  have hv1_ibp : vhatMollDeriv Vhat xbar K c ε y m = ∫ z in α..β, φ z * f' z := by
    rw [hv1_eq]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := φ) (u' := φ') (v := f) (v' := f')
      (hφ_cd.continuous.continuousOn) (by rwa [uIcc_of_le hα_lt_β.le])
      (fun z _ ↦ hφ_d1 z) (fun z hz ↦ by
        rw [min_eq_left hα_lt_β.le, max_eq_right hα_lt_β.le] at hz
        exact (hV_d1 z ⟨hmc_lt_α.trans hz.1, hz.2.trans hβ_lt_end⟩).hasDerivAt)
      (hφ'_cont.intervalIntegrable _ _) hf'_int
    rw [(hφ_zero β hβ_not).1, (hφ_zero α hα_not).1, zero_mul, zero_mul, sub_self, zero_sub]
      at hibp
    rw [hibp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun z _ ↦ by ring
  obtain ⟨M₂, hM₂⟩ := hV_b2
  have hf''_int_sub : ∀ p q : ℝ, α ≤ p → p ≤ q → q ≤ β → b m ∉ Ioo p q →
      IntervalIntegrable f'' volume p q := by
    intro p q hap hpq hqb hnot
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
    have hsub_oo : Ioo p q ⊆ Ioo (m - c) (Real.log K + c + 1) \ {b m} := fun z hz ↦
      ⟨⟨hmc_lt_α.trans (hap.trans_lt hz.1), (hz.2.trans_le hqb).trans hβ_lt_end⟩,
       fun hmem ↦ hnot (hmem ▸ hz)⟩
    have haesm : AEStronglyMeasurable f'' (volume.restrict (Ioc p q)) := by
      have hae_set : Ioc p q =ᵐ[volume] Ioo p q := Ioo_ae_eq_Ioc.symm
      rw [Measure.restrict_congr_set hae_set]
      exact (hV_c2.mono hsub_oo).aestronglyMeasurable measurableSet_Ioo
    refine (integrableOn_const (C := max M₂ 0) (hs := measure_Ioc_lt_top.ne)).mono' haesm ?_
    have hae_neq : ∀ᵐ z ∂(volume.restrict (Ioc p q)), z ∈ Ioc p q ∧ z ≠ b m := by
      have hne : ∀ᵐ z ∂(volume.restrict (Ioc p q)), z ≠ b m :=
        ae_restrict_of_ae (ae_iff.mpr (by simp : volume {z : ℝ | ¬z ≠ b m} = 0))
      exact (ae_restrict_mem measurableSet_Ioc).and hne
    filter_upwards [hae_neq] with z ⟨hz, hzb⟩
    rw [Real.norm_eq_abs]
    have hz_oo : z ∈ Ioo (m - c) (Real.log K + c + 1) :=
      ⟨hmc_lt_α.trans_le (hap.trans hz.1.le), (hz.2.trans hqb).trans_lt hβ_lt_end⟩
    exact (hM₂ z hz_oo hzb).trans (le_max_left M₂ 0)
  have hibp_sub : ∀ p q : ℝ, α ≤ p → p ≤ q → q ≤ β → b m ∉ Ioo p q →
      ∫ z in p..q, f' z * φ' z = f' q * φ q - f' p * φ p - ∫ z in p..q, f'' z * φ z := by
    intro p q hap hpq hqb hnot
    have hsub_pq : Icc p q ⊆ Icc α β := fun z hz ↦ ⟨hap.trans hz.1, hz.2.trans hqb⟩
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := f') (u' := f'') (v := φ) (v' := φ')
      (by rw [uIcc_of_le hpq]; exact hf'_cont.mono hsub_pq)
      (hφ_cd.continuous.continuousOn)
      (fun z hz ↦ by
        rw [min_eq_left hpq, max_eq_right hpq] at hz
        have hzb : z ≠ b m := fun h ↦ hnot (h ▸ hz)
        have hz_oo : z ∈ Ioo (m - c) (Real.log K + c + 1) :=
          hsub_full ⟨hap.trans hz.1.le, hz.2.le.trans hqb⟩
        exact (hV_d2 z hz_oo hzb).hasDerivAt)
      (fun z _ ↦ hφ_d1 z)
      (hf''_int_sub p q hap hpq hqb hnot)
      (hφ'_cont.intervalIntegrable _ _)
  have hf''_int_full : IntervalIntegrable f'' volume α β := by
    by_cases hmem : b m ∈ Ioo α β
    · exact (hf''_int_sub α (b m) le_rfl hmem.1.le hmem.2.le (fun h ↦ (lt_irrefl _) h.2)).trans
        (hf''_int_sub (b m) β hmem.1.le hmem.2.le le_rfl (fun h ↦ (lt_irrefl _) h.1))
    · exact hf''_int_sub α β le_rfl hα_lt_β.le le_rfl hmem
  have hv2_ibp : vhatMollSecondDeriv Vhat xbar K c ε y m = ∫ z in α..β, φ z * f'' z := by
    rw [hv2_eq]
    have hrew1 : ∫ z in α..β, φ'' z * Vhat z m = ∫ z in α..β, f z * φ'' z :=
      intervalIntegral.integral_congr fun z _ ↦ mul_comm _ _
    have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := f) (u' := f') (v := φ') (v' := φ'')
      (by rwa [uIcc_of_le hα_lt_β.le]) hφ'_cont.continuousOn
      (fun z hz ↦ by
        rw [min_eq_left hα_lt_β.le, max_eq_right hα_lt_β.le] at hz
        exact (hV_d1 z ⟨hmc_lt_α.trans hz.1, hz.2.trans hβ_lt_end⟩).hasDerivAt)
      (fun z _ ↦ hφ_d2 z)
      hf'_int (hφ''_cont.intervalIntegrable _ _)
    rw [(hφ_zero β hβ_not).2.1, (hφ_zero α hα_not).2.1, mul_zero, mul_zero, sub_self, zero_sub]
      at hibp1
    have hibp2 : ∫ z in α..β, f' z * φ' z = -∫ z in α..β, f'' z * φ z := by
      by_cases hmem : b m ∈ Ioo α β
      · have h1 := hibp_sub α (b m) le_rfl hmem.1.le hmem.2.le (fun h ↦ (lt_irrefl _) h.2)
        have h2 := hibp_sub (b m) β hmem.1.le hmem.2.le le_rfl (fun h ↦ (lt_irrefl _) h.1)
        have hiL : IntervalIntegrable (fun z ↦ f' z * φ' z) volume α (b m) :=
          ((hf'_cont.mono fun z (hz : z ∈ Icc α (b m)) ↦ ⟨hz.1, hz.2.trans hmem.2.le⟩).mul
            hφ'_cont.continuousOn).intervalIntegrable_of_Icc hmem.1.le
        have hiR : IntervalIntegrable (fun z ↦ f' z * φ' z) volume (b m) β :=
          ((hf'_cont.mono fun z (hz : z ∈ Icc (b m) β) ↦ ⟨hmem.1.le.trans hz.1, hz.2⟩).mul
            hφ'_cont.continuousOn).intervalIntegrable_of_Icc hmem.2.le
        have hiL2 : IntervalIntegrable (fun z ↦ f'' z * φ z) volume α (b m) :=
          (hf''_int_sub α (b m) le_rfl hmem.1.le hmem.2.le
            (fun h ↦ (lt_irrefl _) h.2)).mul_continuousOn hφ_cd.continuous.continuousOn
        have hiR2 : IntervalIntegrable (fun z ↦ f'' z * φ z) volume (b m) β :=
          (hf''_int_sub (b m) β hmem.1.le hmem.2.le le_rfl
            (fun h ↦ (lt_irrefl _) h.1)).mul_continuousOn hφ_cd.continuous.continuousOn
        rw [← intervalIntegral.integral_add_adjacent_intervals hiL hiR, h1, h2,
          ← intervalIntegral.integral_add_adjacent_intervals hiL2 hiR2,
          (hφ_zero α hα_not).1, (hφ_zero β hβ_not).1]
        ring
      · have h1 := hibp_sub α β le_rfl hα_lt_β.le le_rfl hmem
        rw [(hφ_zero α hα_not).1, (hφ_zero β hβ_not).1, mul_zero, mul_zero, sub_self, zero_sub]
          at h1
        exact h1
    rw [hrew1, hibp1, hibp2, neg_neg]
    exact intervalIntegral.integral_congr fun z _ ↦ mul_comm _ _
  have hi0 : IntervalIntegrable (fun z ↦ φ z * f z) volume α β :=
    (hφ_cd.continuous.continuousOn.mul hf_cont).intervalIntegrable_of_Icc hα_lt_β.le
  have hi1 : IntervalIntegrable (fun z ↦ φ z * f' z) volume α β :=
    (hφ_cd.continuous.continuousOn.mul hf'_cont).intervalIntegrable_of_Icc hα_lt_β.le
  have hi2 : IntervalIntegrable (fun z ↦ φ z * f'' z) volume α β :=
    hf''_int_full.continuousOn_mul hφ_cd.continuous.continuousOn
  rw [hv0_eq, hv1_ibp, hv2_ibp, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    ← intervalIntegral.integral_sub ((hi1.const_mul _).add (hi2.const_mul _)) (hi0.const_mul _)]
  have hint_eq : ∫ z in α..β,
      ((r - σ ^ 2 / 2) * (φ z * f' z) + (σ ^ 2 / 2) * (φ z * f'' z) - r * (φ z * f z)) =
      ∫ z in α..β, φ z * (bsGenerator r σ (fun u ↦ Vhat u m) z - r * Vhat z m) :=
    intervalIntegral.integral_congr fun z _ ↦ by rw [bsGenerator_def]; ring
  rw [hint_eq]
  rw [intervalIntegral.integral_of_le hα_lt_β.le]
  refine integral_nonpos_of_ae ?_
  have hae_neq : ∀ᵐ z ∂(volume.restrict (Ioc α β)), z ≠ b m :=
    ae_restrict_of_ae (ae_iff.mpr (by simp : volume {z : ℝ | ¬z ≠ b m} = 0))
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_neq] with z hz hzb
  have hφ_nn : 0 ≤ φ z := mul_nonneg (one_div_pos.mpr hε_pos).le (molKernel_nonneg _)
  have hz_oo : z ∈ Ioo (m - c) (Real.log K + c + 1) :=
    ⟨hmc_lt_α.trans hz.1, hz.2.trans_lt hβ_lt_end⟩
  exact mul_nonpos_of_nonneg_of_nonpos hφ_nn (hV_hjb z hz_oo hzb)

/-- Uniform convergence `vhatMoll Vhat xbar K c ε y m → Vhat y m` on the active domain as
$\varepsilon \to 0^+$. -/
lemma vhatMoll_close_to_Vhat {Vhat : ℝ → ℝ → ℝ} {xbar K c : ℝ}
    (hcont_V : ContinuousOn (fun p : ℝ × ℝ ↦ Vhat p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc xbar (Real.log K + c) ∧ p.1 ∈ Icc (p.2 - c) (Real.log K + c + 1)}) :
    ∀ η > 0, ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε < δ →
      ∀ m ∈ Icc xbar (Real.log K + c), ∀ y ∈ Icc (m - c) (Real.log K + c),
        |vhatMoll Vhat xbar K c ε y m - Vhat y m| ≤ η := by
  intro η hη
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.2 ∈ Icc xbar (Real.log K + c) ∧ p.1 ∈ Icc (p.2 - c) (Real.log K + c + 1)}
  have hS_closed : IsClosed S :=
    (isClosed_Icc.preimage continuous_snd).inter
      (IsClosed.and (isClosed_le (continuous_snd.sub continuous_const) continuous_fst)
        (isClosed_le continuous_fst continuous_const))
  have hS_sub : S ⊆ Icc (xbar - c) (Real.log K + c + 1) ×ˢ Icc xbar (Real.log K + c) := by
    intro p hp; exact ⟨⟨by linarith [hp.1.1, hp.2.1], hp.2.2⟩, hp.1⟩
  have hS_compact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ Vhat p.1 p.2) S :=
    hS_compact.uniformContinuousOn_of_continuous hcont_V
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη
  refine ⟨δ, hδ_pos, fun ε hε_pos hε_le hε_lt m hm y hy ↦ ?_⟩
  have hcont_m : ContinuousOn (fun z ↦ Vhat z m) (Icc (m - c) (Real.log K + c + 1)) :=
    hcont_V.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz ↦ ⟨hm, hz⟩)
  rw [vhatMoll_eq_integral_unit hε_pos hε_le hm hy hcont_m]
  have hsub_1 : Vhat y m = ∫ u in (0 : ℝ)..1, molKernel u * Vhat y m := by
    rw [intervalIntegral.integral_mul_const, molKernel_integral_eq_one, one_mul]
  rw [hsub_1, ← intervalIntegral.integral_sub]
  · have hrew : (∫ u in (0 : ℝ)..1, molKernel u * Vhat (y + ε * u) m - molKernel u * Vhat y m) =
        ∫ u in (0 : ℝ)..1, molKernel u * (Vhat (y + ε * u) m - Vhat y m) :=
      intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hrew]
    have hi_diff : IntervalIntegrable
        (fun u ↦ molKernel u * (Vhat (y + ε * u) m - Vhat y m)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      have hmap : ContinuousOn (fun u : ℝ ↦ (y + ε * u, m)) (Icc 0 1) :=
        ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
          continuous_const).continuousOn
      have hmem : ∀ u ∈ Icc (0 : ℝ) 1, (y + ε * u, m) ∈ S := fun u hu ↦
        ⟨hm, by nlinarith [hy.1, hu.1], by nlinarith [hy.2, hu.2]⟩
      exact contDiff_two_molKernel.continuous.continuousOn.mul
        ((hcont_V.comp hmap hmem).sub continuousOn_const)
    have hi_eta : IntervalIntegrable (fun u ↦ molKernel u * η) volume 0 1 :=
      (contDiff_two_molKernel.continuous.mul continuous_const).intervalIntegrable 0 1
    calc |∫ u in (0 : ℝ)..1, molKernel u * (Vhat (y + ε * u) m - Vhat y m)|
        ≤ ∫ u in (0 : ℝ)..1, ‖molKernel u * (Vhat (y + ε * u) m - Vhat y m)‖ :=
          (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ u in (0 : ℝ)..1, molKernel u * η := by
          refine intervalIntegral.integral_mono_on zero_le_one hi_diff.norm hi_eta fun u hu ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molKernel_nonneg u)]
          refine mul_le_mul_of_nonneg_left ?_ (molKernel_nonneg u)
          have h1 : (y + ε * u, m) ∈ S :=
            ⟨hm, by nlinarith [hy.1, hu.1], by nlinarith [hy.2, hu.2]⟩
          have h2 : (y, m) ∈ S := ⟨hm, hy.1, by linarith [hy.2]⟩
          have hdist : dist (y + ε * u, m) (y, m) < δ := by
            rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
              max_eq_left (abs_nonneg _), add_sub_cancel_left, abs_mul, abs_of_pos hε_pos,
              abs_of_nonneg hu.1]
            exact (mul_le_of_le_one_right hε_pos.le hu.2).trans_lt hε_lt
          simpa [Real.dist_eq] using (hδ _ h1 _ h2 hdist).le
      _ = η := by
          rw [intervalIntegral.integral_mul_const, molKernel_integral_eq_one, one_mul]
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hmap : ContinuousOn (fun u : ℝ ↦ (y + ε * u, m)) (Icc 0 1) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
        continuous_const).continuousOn
    exact contDiff_two_molKernel.continuous.continuousOn.mul
      (hcont_V.comp hmap (fun u hu ↦ ⟨hm, by nlinarith [hy.1, hu.1], by nlinarith [hy.2, hu.2]⟩))
  · exact (contDiff_two_molKernel.continuous.mul continuous_const).intervalIntegrable 0 1

/-- Running-maximum step bound for `vhatMoll` induced by normal reflection
$\partial_{\overline{x}}\hat{V}(\overline{x}, \overline{x}) = 0$. -/
lemma vhatMoll_xbar_step_bound {Vhat : ℝ → ℝ → ℝ} {xbar K c ε L₁ y m₀ m₁ : ℝ}
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1)
    (hL₁ : 0 ≤ L₁)
    (hcont_V : ∀ m ∈ Icc xbar (Real.log K + c),
      ContinuousOn (fun z ↦ Vhat z m) (Icc (m - c) (Real.log K + c + 1)))
    (hV_dm : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      DifferentiableAt ℝ (fun m' ↦ Vhat z m') m)
    (hV_lipm : ∀ m ∈ Icc xbar (Real.log K + c), ∀ z ∈ Ioo (m - c) (Real.log K + c + 1),
      |deriv (fun m' ↦ Vhat z m') m| ≤ L₁ * |z - m|)
    (hm₀ : m₀ ∈ Icc xbar (Real.log K + c)) (hm₁ : m₁ ∈ Icc xbar (Real.log K + c))
    (hm_le : m₀ ≤ m₁) (hy : y ∈ Icc (m₁ - c) (Real.log K + c)) :
    |vhatMoll Vhat xbar K c ε y m₁ - vhatMoll Vhat xbar K c ε y m₀| ≤
      L₁ * (|y - m₁| + (m₁ - m₀) + ε) * (m₁ - m₀) := by
  have hy₀ : y ∈ Icc (m₀ - c) (Real.log K + c) := ⟨by linarith [hy.1], hy.2⟩
  rw [vhatMoll_eq_integral_unit hε_pos hε_le hm₁ hy (hcont_V m₁ hm₁),
    vhatMoll_eq_integral_unit hε_pos hε_le hm₀ hy₀ (hcont_V m₀ hm₀)]
  have hi_m : ∀ m ∈ Icc xbar (Real.log K + c), y ∈ Icc (m - c) (Real.log K + c) →
      IntervalIntegrable (fun u ↦ molKernel u * Vhat (y + ε * u) m) volume 0 1 := fun m hm hy' ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact contDiff_two_molKernel.continuous.continuousOn.mul
      ((hcont_V m hm).comp (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (fun u hu ↦ ⟨by nlinarith [hy'.1, hu.1], by nlinarith [hy'.2, hu.2]⟩))
  rw [← intervalIntegral.integral_sub (hi_m m₁ hm₁ hy) (hi_m m₀ hm₀ hy₀)]
  have hrew : (∫ u in (0 : ℝ)..1,
      molKernel u * Vhat (y + ε * u) m₁ - molKernel u * Vhat (y + ε * u) m₀) =
      ∫ u in (0 : ℝ)..1, molKernel u * (Vhat (y + ε * u) m₁ - Vhat (y + ε * u) m₀) :=
    intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hrew]
  have hi_diff : IntervalIntegrable
      (fun u ↦ molKernel u * (Vhat (y + ε * u) m₁ - Vhat (y + ε * u) m₀)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hV1 : ContinuousOn (fun u ↦ Vhat (y + ε * u) m₁) (Icc 0 1) :=
      (hcont_V m₁ hm₁).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (fun u hu ↦ ⟨by nlinarith [hy.1, hu.1], by nlinarith [hy.2, hu.2]⟩)
    have hV0 : ContinuousOn (fun u ↦ Vhat (y + ε * u) m₀) (Icc 0 1) :=
      (hcont_V m₀ hm₀).comp
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
        (fun u hu ↦ ⟨by nlinarith [hy₀.1, hu.1], by nlinarith [hy₀.2, hu.2]⟩)
    exact contDiff_two_molKernel.continuous.continuousOn.mul (hV1.sub hV0)
  let B : ℝ := L₁ * (|y - m₁| + (m₁ - m₀) + ε) * (m₁ - m₀)
  have hi_B : IntervalIntegrable (fun u ↦ molKernel u * B) volume 0 1 :=
    (contDiff_two_molKernel.continuous.mul continuous_const).intervalIntegrable 0 1
  calc |∫ u in (0 : ℝ)..1, molKernel u * (Vhat (y + ε * u) m₁ - Vhat (y + ε * u) m₀)|
      ≤ ∫ u in (0 : ℝ)..1, ‖molKernel u * (Vhat (y + ε * u) m₁ - Vhat (y + ε * u) m₀)‖ :=
        (Real.norm_eq_abs _).symm ▸ intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ u in (0 : ℝ)..1, molKernel u * B := by
        refine intervalIntegral.integral_mono_on zero_le_one hi_diff.norm hi_B fun u hu ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (molKernel_nonneg u)]
        by_cases hu_supp : u ∈ Ioo (1 / 4 : ℝ) (3 / 4)
        · refine mul_le_mul_of_nonneg_left ?_ (molKernel_nonneg u)
          have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
            (f := fun m' ↦ Vhat (y + ε * u) m') (s := Icc m₀ m₁)
            (C := L₁ * (|y - m₁| + (m₁ - m₀) + ε))
            (fun m' hm' ↦ hV_dm m' ⟨hm₀.1.trans hm'.1, hm'.2.trans hm₁.2⟩ (y + ε * u)
              ⟨by nlinarith [hy.1, hm'.2, hu_supp.1], by nlinarith [hy.2, hu_supp.2]⟩)
            (fun m' hm' ↦ by
              rw [Real.norm_eq_abs]
              have hm'_box : m' ∈ Icc xbar (Real.log K + c) :=
                ⟨hm₀.1.trans hm'.1, hm'.2.trans hm₁.2⟩
              have hz_oo : y + ε * u ∈ Ioo (m' - c) (Real.log K + c + 1) :=
                ⟨by nlinarith [hy.1, hm'.2, hu_supp.1], by nlinarith [hy.2, hu_supp.2]⟩
              have hdist : |y + ε * u - m'| ≤ |y - m₁| + (m₁ - m₀) + ε := by
                have h1 : y + ε * u - m' = (y - m₁) + (m₁ - m') + ε * u := by ring
                have h2 : |m₁ - m'| ≤ m₁ - m₀ := by
                  rw [abs_of_nonneg (by linarith [hm'.2])]; linarith [hm'.1]
                have h3 : |ε * u| ≤ ε := by
                  rw [abs_of_nonneg (mul_nonneg hε_pos.le hu.1)]
                  exact mul_le_of_le_one_right hε_pos.le hu.2
                calc |y + ε * u - m'|
                    = |(y - m₁) + (m₁ - m') + ε * u| := by rw [h1]
                  _ ≤ |(y - m₁) + (m₁ - m')| + |ε * u| := abs_add_le _ _
                  _ ≤ (|y - m₁| + |m₁ - m'|) + |ε * u| := add_le_add (abs_add_le _ _) le_rfl
                  _ ≤ (|y - m₁| + (m₁ - m₀)) + ε := by linarith
                  _ = |y - m₁| + (m₁ - m₀) + ε := by ring
              exact (hV_lipm m' hm'_box _ hz_oo).trans (mul_le_mul_of_nonneg_left hdist hL₁))
            (convex_Icc m₀ m₁) ⟨le_rfl, hm_le⟩ ⟨hm_le, le_rfl⟩
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_le)] at hmvt
          exact hmvt
        · rw [molKernel_eq_zero_of_notMem hu_supp, zero_mul, zero_mul]
    _ = B := by rw [intervalIntegral.integral_mul_const, molKernel_integral_eq_one, one_mul]

end MollifiedCandidate

end Papers.arxiv_2509_00999
