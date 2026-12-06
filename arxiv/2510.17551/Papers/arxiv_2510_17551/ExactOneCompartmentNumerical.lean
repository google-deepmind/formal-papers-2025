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

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2510_17551.ExactOneCompartment

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form One-Compartment Numerical Instance and Finite Menu Nonconvexity

Section 4.7 (`ex:exact-numerical`, `ex:nonconvex-menu`) of Benjamin Marsh, *The Algorithmic
Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `exactNumerical_upper`, `exactNumerical_kernel_upper`, `exactNumerical_kernel_x0`,
  `exactNumerical_optimalState`, `exactNumerical_optimalDwell_bounds`,
  `exactNumerical_riskCapState_bounds`, `exactNumerical_riskCapDwell_bounds`: exact closed forms
  and tight five-decimal enclosures (`ex:exact-numerical`).
* `menuChoiceA`, `menuChoiceB`, `menuChoiceC`, `nonconvexMenu`, `isEfficient_menuChoiceA`,
  `isEfficient_menuChoiceB`, `isEfficient_menuChoiceC`, `menuChoiceB_scalar_le_A_iff`,
  `menuChoiceB_scalar_le_C_iff`, `isMinOn_menuChoiceB_riskCap`,
  `not_isMinOn_menuChoiceB_scalar`: unsupported Pareto-efficient choice in a three-point finite
  menu (`ex:nonconvex-menu`).

## Source correspondence

* `main.tex`: Section 4.7 (`ex:exact-numerical`,
  `ex:nonconvex-menu`).

## Formalization notes

None in this module.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_17551

/-! ## Closed-Form Numerical Instance -/

private lemma sqrt_two_enclosure :
    (141421356 / 100000000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (141421357 / 100000000 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_ninety_seven_enclosure :
    (984885780 / 100000000 : ℝ) < Real.sqrt 97 ∧ Real.sqrt 97 < (984885781 / 100000000 : ℝ) :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma abs_log_one_sub_poly6_le {x : ℝ} (hx : |x| < 1) :
    |Real.log (1 - x) +
        (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4 + x ^ 5 / 5 + x ^ 6 / 6)| ≤
      |x| ^ 7 / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx 6
  convert h using 2
  norm_num [Finset.sum_range_succ]
  ring

/-- Exact closed form and five-decimal enclosure of $U = 2/5 + (3/5)\sqrt{2} \approx 1.24853$. -/
theorem exactNumerical_upper :
    exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1 = 2 / 5 + 3 / 5 * Real.sqrt 2 ∧
      |exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1 - 1.24853| < 5 / 10 ^ 6 := by
  have hexp : Real.exp (Real.log 2 / 20 * 10) = Real.sqrt 2 := by
    have h1 : Real.log 2 / 20 * 10 = Real.log (Real.sqrt 2) := by
      rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [h1, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
  have hU : exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1 = 2 / 5 + 3 / 5 * Real.sqrt 2 := by
    rw [exactRiskUpper_def, hexp]
    ring
  refine ⟨hU, ?_⟩
  rw [hU, abs_lt]
  obtain ⟨hs1, hs2⟩ := sqrt_two_enclosure
  constructor <;> linarith

/-- Exact closed form and five-decimal enclosure of
$\Psi_{10}(U) = -6 + 12(\sqrt{2} - 1)/\log 2 \approx 1.17101$. -/
theorem exactNumerical_kernel_upper :
    exactRiskKernel (Real.log 2 / 20) 10 (2 / 5) 1
        (exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1) =
      -6 + 12 * (Real.sqrt 2 - 1) / Real.log 2 ∧
    |exactRiskKernel (Real.log 2 / 20) 10 (2 / 5) 1
        (exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1) - 1.17101| < 5 / 10 ^ 6 := by
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < Real.log 2 / 20 := div_pos hlg2_pos (by norm_num)
  have hexp_neg : Real.exp (-(Real.log 2 / 20) * 10) = 1 / Real.sqrt 2 := by
    have h1 : -(Real.log 2 / 20) * 10 = -Real.log (Real.sqrt 2) := by
      rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [h1, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (by norm_num)), one_div]
  have hval : exactRiskKernel (Real.log 2 / 20) 10 (2 / 5) 1
      (exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1) =
      -6 + 12 * (Real.sqrt 2 - 1) / Real.log 2 := by
    rw [exactRiskKernel_of_ge hk (by norm_num) (by norm_num) (by norm_num) le_rfl,
      exactNumerical_upper.1, hexp_neg]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hlg2_pos.ne', hs2_ne]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, abs_lt]
  obtain ⟨hs1, hs2⟩ := sqrt_two_enclosure
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  constructor
  · have : (1.17101 - 5 / 10 ^ 6 + 6) * Real.log 2 < 12 * (Real.sqrt 2 - 1) := by nlinarith
    have := (lt_div_iff₀ hlg2_pos).mpr this
    linarith
  · have : 12 * (Real.sqrt 2 - 1) < (1.17101 + 5 / 10 ^ 6 + 6) * Real.log 2 := by nlinarith
    have := (div_lt_iff₀ hlg2_pos).mpr this
    linarith

/-- Exact closed form and five-decimal enclosure of
$\Psi_{10}(8/5) = -6 + 12(2 - \sqrt{2})/\log 2 \approx 4.14133$. -/
theorem exactNumerical_kernel_x0 :
    exactRiskKernel (Real.log 2 / 20) 10 (2 / 5) 1 (8 / 5) =
      -6 + 12 * (2 - Real.sqrt 2) / Real.log 2 ∧
    |exactRiskKernel (Real.log 2 / 20) 10 (2 / 5) 1 (8 / 5) - 4.14133| < 5 / 10 ^ 6 := by
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < Real.log 2 / 20 := div_pos hlg2_pos (by norm_num)
  obtain ⟨hs1, hs2⟩ := sqrt_two_enclosure
  have hx0_ge : exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1 ≤ 8 / 5 := by
    rw [exactNumerical_upper.1]; linarith
  have hexp_neg : Real.exp (-(Real.log 2 / 20) * 10) = Real.sqrt 2 / 2 := by
    have h1 : -(Real.log 2 / 20) * 10 = -Real.log (Real.sqrt 2) := by
      rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [h1, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2_ne]
    linear_combination -hsq2
  have hval : exactRiskKernel (Real.log 2 / 20) 10 (2 / 5) 1 (8 / 5) =
      -6 + 12 * (2 - Real.sqrt 2) / Real.log 2 := by
    rw [exactRiskKernel_of_ge hk (by norm_num) (by norm_num) (by norm_num) hx0_ge, hexp_neg]
    field_simp [hlg2_pos.ne']
    ring
  refine ⟨hval, ?_⟩
  rw [hval, abs_lt]
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  constructor
  · have : (4.14133 - 5 / 10 ^ 6 + 6) * Real.log 2 < 12 * (2 - Real.sqrt 2) := by nlinarith
    have := (lt_div_iff₀ hlg2_pos).mpr this
    linarith
  · have : 12 * (2 - Real.sqrt 2) < (4.14133 + 5 / 10 ^ 6 + 6) * Real.log 2 := by nlinarith
    have := (div_lt_iff₀ hlg2_pos).mpr this
    linarith

/-- Exact closed form and five-decimal enclosure of $x_{20}^\star = (33 + \sqrt{97}) / 40
\approx 1.07122$. -/
theorem exactNumerical_optimalState :
    exactOptimalState (Real.log 2 / 20) 10 (2 / 5) 1 (3 / 5) (8 / 5) 20 =
      (33 + Real.sqrt 97) / 40 ∧
    |exactOptimalState (Real.log 2 / 20) 10 (2 / 5) 1 (3 / 5) (8 / 5) 20 - 1.07122| <
      5 / 10 ^ 6 := by
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < Real.log 2 / 20 := div_pos hlg2_pos (by norm_num)
  obtain ⟨hs1, hs2⟩ := sqrt_two_enclosure
  have hexp_neg : Real.exp (-(Real.log 2 / 20) * 10) = Real.sqrt 2 / 2 := by
    have h1 : -(Real.log 2 / 20) * 10 = -Real.log (Real.sqrt 2) := by
      rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [h1, Real.exp_neg, Real.exp_log (Real.sqrt_pos.mpr (by norm_num))]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2_ne]
    linear_combination -hsq2
  have hx0_ge : exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1 ≤ 8 / 5 := by
    rw [exactNumerical_upper.1]; linarith
  have hH_gt : 1 < exactDwellBenefit (Real.log 2 / 20) 10 (2 / 5) 1 (3 / 5) 20 (8 / 5) := by
    rw [exactDwellBenefit_def, exactRiskKernelDeriv_def, ite_eq_right (by norm_num),
      ite_eq_right (not_lt.mpr hx0_ge), hexp_neg]
    have hsimpl : (20 : ℝ) * (Real.log 2 / 20) * (8 / 5 - 3 / 5) *
        ((1 - Real.sqrt 2 / 2) / (Real.log 2 / 20 * 1)) = 20 * (1 - Real.sqrt 2 / 2) := by
      field_simp [hlg2_pos.ne']; ring
    rw [hsimpl]; linarith
  have hxF_lt : exactFullExposureState (Real.log 2 / 20) 10 1 (3 / 5) 20 <
      exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1 := by
    rw [exactFullExposureState_def, hexp_neg, exactNumerical_upper.1]
    have hpos : (0 : ℝ) < 20 * (1 - Real.sqrt 2 / 2) := by linarith
    have : (1 : ℝ) < (2 / 5 + 3 / 5 * Real.sqrt 2 - 3 / 5) * (20 * (1 - Real.sqrt 2 / 2)) := by
      nlinarith
    linarith [(div_lt_iff₀ hpos).mpr this]
  have hquad_eq : exactPartialHitState (2 / 5) 1 (3 / 5) 20 = (33 + Real.sqrt 97) / 40 := by
    rw [exactPartialHitState_def]
    have hrad : ((3 / 5 : ℝ) + 1 + 1 / 20) ^ 2 - 4 * (3 / 5 * 1 + 1 / 20 * (2 / 5)) =
        97 / 400 := by norm_num
    have hsqrt : Real.sqrt (97 / 400 : ℝ) = Real.sqrt 97 / 20 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 97),
        show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrad, hsqrt]
    ring
  have hval : exactOptimalState (Real.log 2 / 20) 10 (2 / 5) 1 (3 / 5) (8 / 5) 20 =
      (33 + Real.sqrt 97) / 40 := by
    rw [exactOptimalState_def, ite_eq_right (not_le.mpr hH_gt), exactInteriorState_def,
      ite_eq_right (fun h ↦ hxF_lt.not_ge h.2), hquad_eq]
  refine ⟨hval, ?_⟩
  rw [hval, abs_lt]
  obtain ⟨hr1, hr2⟩ := sqrt_ninety_seven_enclosure
  constructor <;> linarith

/-- Five-decimal enclosure of the optimal scalarized dwell $\tau_{20}^\star \approx 21.71046$. -/
theorem exactNumerical_optimalDwell_bounds :
    |exactOptimalDwell (Real.log 2 / 20) 10 (2 / 5) 1 (3 / 5) (8 / 5) 20 - 21.71046| <
      5 / 10 ^ 6 := by
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [exactOptimalDwell_eq_log_optimalState (by norm_num) (by norm_num),
    exactNumerical_optimalState.1]
  set r := (33 + Real.sqrt 97) / 40 - 3 / 5
  obtain ⟨hr1, hr2⟩ := sqrt_ninety_seven_enclosure
  set r_lo : ℝ := (33 + 984885780 / 100000000) / 40 - 3 / 5
  set r_hi : ℝ := (33 + 984885781 / 100000000) / 40 - 3 / 5
  have hr_bounds : r_lo < r ∧ r < r_hi := by dsimp [r, r_lo, r_hi]; constructor <;> linarith
  have hr_lo_pos : 0 < r_lo := by dsimp [r_lo]; norm_num
  have hr_pos : 0 < r := hr_lo_pos.trans hr_bounds.1
  have htau_eq : 1 / (Real.log 2 / 20) * Real.log ((8 / 5 - 3 / 5) / r) =
      -20 * Real.log r / Real.log 2 := by
    have h1 : (8 / 5 - 3 / 5 : ℝ) / r = r⁻¹ := by ring
    rw [h1, Real.log_inv]
    field_simp [hlg2_pos.ne']
  rw [htau_eq, abs_lt]
  set u1 : ℝ := 1 - 2 * r_lo
  set u2 : ℝ := 1 - 2 * r_hi
  have hlog_lo : Real.log r_lo = -Real.log 2 + Real.log (1 - u1) := by
    have : r_lo = 2⁻¹ * (1 - u1) := by dsimp [u1]; ring
    rw [this, Real.log_mul (by norm_num) (by dsimp [u1, r_lo]; norm_num), Real.log_inv]
  have hlog_hi : Real.log r_hi = -Real.log 2 + Real.log (1 - u2) := by
    have : r_hi = 2⁻¹ * (1 - u2) := by dsimp [u2]; ring
    rw [this, Real.log_mul (by norm_num) (by dsimp [u2, r_hi]; norm_num), Real.log_inv]
  have hu1_abs : |u1| = u1 := abs_of_pos (by dsimp [u1, r_lo]; norm_num)
  have hu2_abs : |u2| = u2 := abs_of_pos (by dsimp [u2, r_hi]; norm_num)
  have hb1 := abs_log_one_sub_poly6_le (x := u1) (by rw [hu1_abs]; dsimp [u1, r_lo]; norm_num)
  have hb2 := abs_log_one_sub_poly6_le (x := u2) (by rw [hu2_abs]; dsimp [u2, r_hi]; norm_num)
  rw [hu1_abs] at hb1
  rw [hu2_abs] at hb2
  have hlg_r_gt : Real.log r_lo < Real.log r := Real.log_lt_log hr_lo_pos hr_bounds.1
  have hlg_r_lt : Real.log r < Real.log r_hi := Real.log_lt_log hr_pos hr_bounds.2
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have h1 := (abs_le.mp hb1).1
  have h2 := (abs_le.mp hb2).2
  rw [hlog_lo] at hlg_r_gt
  rw [hlog_hi] at hlg_r_lt
  dsimp [u1, u2, r_lo, r_hi] at h1 h2 hlg_r_gt hlg_r_lt
  norm_num at h1 h2 hlg_r_gt hlg_r_lt
  constructor
  · have : (21.71046 - 5 / 10 ^ 6) * Real.log 2 < -20 * Real.log r := by linarith
    linarith [(lt_div_iff₀ hlg2_pos).mpr this]
  · have : -20 * Real.log r < (21.71046 + 5 / 10 ^ 6) * Real.log 2 := by linarith
    linarith [(div_lt_iff₀ hlg2_pos).mpr this]

private lemma exactNumerical_riskCapState_fine_bounds :
    (122766374 / 100000000 : ℝ) < exactRiskCapState (Real.log 2 / 20) 10 (2 / 5) 1 1 ∧
      exactRiskCapState (Real.log 2 / 20) 10 (2 / 5) 1 1 < (122766376 / 100000000 : ℝ) := by
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : 0 < Real.log 2 / 20 := div_pos hlg2_pos (by norm_num)
  obtain ⟨hxR_ge, hpsi_xR⟩ := @exactRiskKernel_exactRiskCapState (Real.log 2 / 20) 10 (2 / 5) 1 1
    hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hs1, hs2⟩ := sqrt_two_enclosure
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9
  have hl3_hi := Real.log_three_lt_d9
  set xl : ℝ := 122766374 / 100000000
  set xr : ℝ := 122766376 / 100000000
  have hxr_lt_U : xr < exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1 := by
    rw [exactNumerical_upper.1]; dsimp [xr]; linarith
  have hxl_lt_U : xl < exactRiskUpper (Real.log 2 / 20) 10 (2 / 5) 1 :=
    (show xl < xr by dsimp [xl, xr]; norm_num).trans hxr_lt_U
  set vl : ℝ := 1 - (5 * xl - 2) / 4
  set vr : ℝ := 1 - (5 * xr - 2) / 4
  have hlog_xl : Real.log ((xl - 2 / 5) / (1 - 2 / 5)) =
      2 * Real.log 2 - Real.log 3 + Real.log (1 - vl) := by
    have h1 : (xl - 2 / 5) / (1 - 2 / 5) = 2 ^ 2 / 3 * (1 - vl) := by dsimp [vl]; ring
    rw [h1, Real.log_mul (by norm_num) (by dsimp [vl, xl]; norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; ring
  have hlog_xr : Real.log ((xr - 2 / 5) / (1 - 2 / 5)) =
      2 * Real.log 2 - Real.log 3 + Real.log (1 - vr) := by
    have h1 : (xr - 2 / 5) / (1 - 2 / 5) = 2 ^ 2 / 3 * (1 - vr) := by dsimp [vr]; ring
    rw [h1, Real.log_mul (by norm_num) (by dsimp [vr, xr]; norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_pow]; ring
  have hvl_abs : |vl| = -vl := abs_of_neg (by dsimp [vl, xl]; norm_num)
  have hvr_abs : |vr| = -vr := abs_of_neg (by dsimp [vr, xr]; norm_num)
  have hbl := abs_log_one_sub_poly6_le (x := vl) (by rw [hvl_abs]; dsimp [vl, xl]; norm_num)
  have hbr := abs_log_one_sub_poly6_le (x := vr) (by rw [hvr_abs]; dsimp [vr, xr]; norm_num)
  rw [hvl_abs] at hbl
  rw [hvr_abs] at hbr
  have hbl1 := (abs_le.mp hbl).1
  have hbr2 := (abs_le.mp hbr).2
  dsimp [vl, vr, xl, xr] at hbl1 hbr2 hlog_xl hlog_xr
  norm_num at hbl1 hbr2 hlog_xl hlog_xr
  constructor
  · by_contra hle
    push Not at hle
    have hpsi_le : 1 ≤ exactRiskKernel (Real.log 2 / 20) 10 (2 / 5) 1 xl :=
      hpsi_xR.symm.trans_le (monotone_exactRiskKernel hk (by norm_num : (0 : ℝ) ≤ 10)
        (by norm_num : (2 / 5 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hle)
    rw [exactRiskKernel_of_mem_Ioo hk (by norm_num) (by norm_num)
      (by dsimp [xl]; norm_num) hxl_lt_U] at hpsi_le
    dsimp [xl] at hpsi_le
    norm_num at hpsi_le
    rw [hlog_xl] at hpsi_le
    have hmul := (le_div_iff₀ hk).mp hpsi_le
    linarith
  · by_contra hge
    push Not at hge
    have hpsi_ge : exactRiskKernel (Real.log 2 / 20) 10 (2 / 5) 1 xr ≤ 1 :=
      (monotone_exactRiskKernel hk (by norm_num : (0 : ℝ) ≤ 10)
        (by norm_num : (2 / 5 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) hge).trans_eq hpsi_xR
    rw [exactRiskKernel_of_mem_Ioo hk (by norm_num) (by norm_num)
      (by dsimp [xr]; norm_num) hxr_lt_U] at hpsi_ge
    dsimp [xr] at hpsi_ge
    norm_num at hpsi_ge
    rw [hlog_xr] at hpsi_ge
    have hmul := (div_le_iff₀ hk).mp hpsi_ge
    linarith

/-- Five-decimal enclosure of the capped state $x_\rho \approx 1.22766$ at $\rho = 1$. -/
theorem exactNumerical_riskCapState_bounds :
    |exactRiskCapState (Real.log 2 / 20) 10 (2 / 5) 1 1 - 1.22766| < 5 / 10 ^ 6 := by
  rw [abs_lt]
  obtain ⟨h1, h2⟩ := exactNumerical_riskCapState_fine_bounds
  constructor <;> linarith

/-- Five-decimal enclosure of the capped dwell $\tau_\rho \approx 13.43872$ at $\rho = 1$. -/
theorem exactNumerical_riskCapDwell_bounds :
    |exactRiskCapDwell (Real.log 2 / 20) 10 (2 / 5) 1 (3 / 5) (8 / 5) 1 - 13.43872| <
      5 / 10 ^ 6 := by
  have hlg2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hx_lo, hx_hi⟩ := exactNumerical_riskCapState_fine_bounds
  set s := exactRiskCapState (Real.log 2 / 20) 10 (2 / 5) 1 1 - 3 / 5
  set s_lo : ℝ := 122766374 / 100000000 - 3 / 5
  set s_hi : ℝ := 122766376 / 100000000 - 3 / 5
  have hs_bounds : s_lo < s ∧ s < s_hi := by dsimp [s, s_lo, s_hi]; constructor <;> linarith
  have hs_lo_pos : 0 < s_lo := by dsimp [s_lo]; norm_num
  have hs_pos : 0 < s := hs_lo_pos.trans hs_bounds.1
  have htau_eq : exactRiskCapDwell (Real.log 2 / 20) 10 (2 / 5) 1 (3 / 5) (8 / 5) 1 =
      -20 * Real.log s / Real.log 2 := by
    rw [exactRiskCapDwell_def]
    have hs_sub : exactRiskCapState (Real.log 2 / 20) 10 (2 / 5) 1 1 - 3 / 5 = s := rfl
    have h1 : (8 / 5 - 3 / 5 : ℝ) / s = s⁻¹ := by ring
    rw [hs_sub, h1, Real.log_inv]
    field_simp [hlg2_pos.ne']
  rw [htau_eq, abs_lt]
  set w1 : ℝ := 1 - 3 / 2 * s_lo
  set w2 : ℝ := 1 - 3 / 2 * s_hi
  have hlog_lo : Real.log s_lo = Real.log 2 - Real.log 3 + Real.log (1 - w1) := by
    have : s_lo = 2 / 3 * (1 - w1) := by dsimp [w1]; ring
    rw [this, Real.log_mul (by norm_num) (by dsimp [w1, s_lo]; norm_num),
      Real.log_div (by norm_num) (by norm_num)]
  have hlog_hi : Real.log s_hi = Real.log 2 - Real.log 3 + Real.log (1 - w2) := by
    have : s_hi = 2 / 3 * (1 - w2) := by dsimp [w2]; ring
    rw [this, Real.log_mul (by norm_num) (by dsimp [w2, s_hi]; norm_num),
      Real.log_div (by norm_num) (by norm_num)]
  have hw1_abs : |w1| = w1 := abs_of_pos (by dsimp [w1, s_lo]; norm_num)
  have hw2_abs : |w2| = w2 := abs_of_pos (by dsimp [w2, s_hi]; norm_num)
  have hb1 := abs_log_one_sub_poly6_le (x := w1) (by rw [hw1_abs]; dsimp [w1, s_lo]; norm_num)
  have hb2 := abs_log_one_sub_poly6_le (x := w2) (by rw [hw2_abs]; dsimp [w2, s_hi]; norm_num)
  rw [hw1_abs] at hb1
  rw [hw2_abs] at hb2
  have hlg_s_gt : Real.log s_lo < Real.log s := Real.log_lt_log hs_lo_pos hs_bounds.1
  have hlg_s_lt : Real.log s < Real.log s_hi := Real.log_lt_log hs_pos hs_bounds.2
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9
  have hl3_hi := Real.log_three_lt_d9
  have h1 := (abs_le.mp hb1).1
  have h2 := (abs_le.mp hb2).2
  rw [hlog_lo] at hlg_s_gt
  rw [hlog_hi] at hlg_s_lt
  dsimp [w1, w2, s_lo, s_hi] at h1 h2 hlg_s_gt hlg_s_lt
  norm_num at h1 h2 hlg_s_gt hlg_s_lt
  constructor
  · have : (13.43872 - 5 / 10 ^ 6) * Real.log 2 < -20 * Real.log s := by linarith
    linarith [(lt_div_iff₀ hlg2_pos).mpr this]
  · have : -20 * Real.log s < (13.43872 + 5 / 10 ^ 6) * Real.log 2 := by linarith
    linarith [(div_lt_iff₀ hlg2_pos).mpr this]

/-! ## Finite Menu Nonconvexity -/

/-- First feasible choice $A = (1, 6)$ in the three-point time-risk menu. -/
@[expose] def menuChoiceA : Fin 2 → ℝ := ![1, 6]

/-- Second feasible choice $B = (4, 4)$ in the three-point time-risk menu. -/
@[expose] def menuChoiceB : Fin 2 → ℝ := ![4, 4]

/-- Third feasible choice $C = (6, 1)$ in the three-point time-risk menu. -/
@[expose] def menuChoiceC : Fin 2 → ℝ := ![6, 1]

/-- Three-element finite menu $\{A, B, C\} \subseteq \mathbb{R}^2$. -/
@[expose] def nonconvexMenu : Set (Fin 2 → ℝ) := {menuChoiceA, menuChoiceB, menuChoiceC}

/-- Choice $A = (1, 6)$ is Pareto efficient on `nonconvexMenu`. -/
theorem isEfficient_menuChoiceA : Multiobjective.IsEfficient nonconvexMenu id menuChoiceA := by
  refine ⟨by simp [nonconvexMenu], ?_⟩
  rintro v (rfl | rfl | rfl) hlt
  · exact lt_irrefl _ hlt
  · have h0 := (Pi.lt_def.mp hlt).1 0; norm_num [menuChoiceA, menuChoiceB] at h0
  · have h0 := (Pi.lt_def.mp hlt).1 0; norm_num [menuChoiceA, menuChoiceC] at h0

/-- Choice $B = (4, 4)$ is Pareto efficient on `nonconvexMenu`. -/
theorem isEfficient_menuChoiceB : Multiobjective.IsEfficient nonconvexMenu id menuChoiceB := by
  refine ⟨by simp [nonconvexMenu], ?_⟩
  rintro v (rfl | rfl | rfl) hlt
  · have h1 := (Pi.lt_def.mp hlt).1 1; norm_num [menuChoiceA, menuChoiceB] at h1
  · exact lt_irrefl _ hlt
  · have h0 := (Pi.lt_def.mp hlt).1 0; norm_num [menuChoiceB, menuChoiceC] at h0

/-- Choice $C = (6, 1)$ is Pareto efficient on `nonconvexMenu`. -/
theorem isEfficient_menuChoiceC : Multiobjective.IsEfficient nonconvexMenu id menuChoiceC := by
  refine ⟨by simp [nonconvexMenu], ?_⟩
  rintro v (rfl | rfl | rfl) hlt
  · have h1 := (Pi.lt_def.mp hlt).1 1; norm_num [menuChoiceA, menuChoiceC] at h1
  · have h1 := (Pi.lt_def.mp hlt).1 1; norm_num [menuChoiceB, menuChoiceC] at h1
  · exact lt_irrefl _ hlt

/-- Scalarization comparison between $B$ and $A$: $4 + 4\lambda \le 1 + 6\lambda \iff 3/2 \le
\lambda$. -/
theorem menuChoiceB_scalar_le_A_iff (lam : ℝ) :
    menuChoiceB 0 + lam * menuChoiceB 1 ≤ menuChoiceA 0 + lam * menuChoiceA 1 ↔ 3 / 2 ≤ lam := by
  simp only [menuChoiceA, menuChoiceB, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Scalarization comparison between $B$ and $C$: $4 + 4\lambda \le 6 + \lambda \iff \lambda \le
2/3$. -/
theorem menuChoiceB_scalar_le_C_iff (lam : ℝ) :
    menuChoiceB 0 + lam * menuChoiceB 1 ≤ menuChoiceC 0 + lam * menuChoiceC 1 ↔ lam ≤ 2 / 3 := by
  simp only [menuChoiceB, menuChoiceC, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> intro h <;> linarith

/-- Choice $B$ is feasible and optimal for minimizing time $v_0$ on `nonconvexMenu` under the
risk cap $v_1 \le 4$. -/
theorem isMinOn_menuChoiceB_riskCap :
    menuChoiceB ∈ {v ∈ nonconvexMenu | v 1 ≤ 4} ∧
      IsMinOn (fun v : Fin 2 → ℝ ↦ v 0) {v ∈ nonconvexMenu | v 1 ≤ 4} menuChoiceB := by
  refine ⟨⟨by simp [nonconvexMenu], by norm_num [menuChoiceB]⟩, ?_⟩
  rintro v ⟨(rfl | rfl | rfl), hcap⟩
  · exfalso; norm_num [menuChoiceA] at hcap
  · exact le_rfl
  · norm_num [menuChoiceB, menuChoiceC]

/-- Choice $B$ is unsupported: no $\lambda > 0$ makes $B$ optimal for $v_0 + \lambda v_1$ on
`nonconvexMenu`. -/
theorem not_isMinOn_menuChoiceB_scalar {lam : ℝ} (_hlam : 0 < lam) :
    ¬ IsMinOn (fun v : Fin 2 → ℝ ↦ v 0 + lam * v 1) nonconvexMenu menuChoiceB := by
  intro hmin
  have hA : menuChoiceB 0 + lam * menuChoiceB 1 ≤ menuChoiceA 0 + lam * menuChoiceA 1 :=
    hmin (by simp [nonconvexMenu])
  have hC : menuChoiceB 0 + lam * menuChoiceB 1 ≤ menuChoiceC 0 + lam * menuChoiceC 1 :=
    hmin (by simp [nonconvexMenu])
  rw [menuChoiceB_scalar_le_A_iff] at hA
  rw [menuChoiceB_scalar_le_C_iff] at hC
  linarith

end Papers.arxiv_2510_17551
