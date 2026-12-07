module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Lederer, Anne Sabourin, Mahsa
   Taheri, "Adaptive tail index estimation: minimal assumptions and non-asymptotic guarantees",
   arXiv:2505.22371 (v2), https://arxiv.org/abs/2505.22371. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2505_22371.TailQuantile

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbed Pareto Distribution: Standardized Karamata Representation Without Von Mises Decay

Formalizes the Perturbed Pareto law (`L_{α, β}`, Appendix 2, §A.6 `\label{sec:xt}` of
`arXiv:2505.22371v2`) on `[x₀, ∞)` (`x₀ = exp (β / α)`, `c = (e * α / β) ^ β`, survival
`c * x ^ (-α) * (log x) ^ β`): regular variation of index `-α`, von Mises ratio limit `α`,
logarithmic and standardized Karamata representations with `b(s) ~ (β / α) / log s`, Potter lower
bound, and universal failure of Condition 3 (`\label{cond:vonMises}`).

## Main declarations

* `perturbedParetoThreshold`, `perturbedParetoScale`, `perturbedParetoCdf`,
  `perturbedParetoDensity`, `perturbedParetoMeasure`, `perturbedParetoVonMisesB`
* `isProbabilityMeasure_perturbedParetoMeasure`, `survivalFun_perturbedParetoMeasure_of_ge`,
  `counterexample_perturbedPareto_transposed_threshold`, `tendsto_vonMisesRatio_perturbedPareto`
* `isStandardKaramataTailQuantile_perturbedPareto`,
  `exists_isLogKaramataTailQuantile_perturbedPareto`,
  `eventually_potter_lower_bound_perturbedParetoVonMisesB`,
  `isEquivalent_perturbedParetoVonMisesB`, `not_isVonMisesTailQuantile_perturbedPareto`

## Source correspondence & errata

Corresponds to `arXiv:2505.22371v2`, `Appendix.tex` `\label{sec:xt}` and `Simulations.tex` item 3.
`Appendix.tex` (lines 5–6) writes `x₀ = exp (α / β)` and `F(c) = 0`, whereas `Simulations.tex`
(line 73) states `x₀ = exp (β / α)` where `F(x₀) = 0` and `-β + α * log x ≥ 0` on `[x₀, ∞)`; see
`counterexample_perturbedPareto_transposed_threshold` and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2505_22371

/-! ### 1. Perturbed Pareto Distribution and Threshold Discrepancy -/

/-- Support threshold `x₀ = exp (β / α)` of the Perturbed Pareto distribution. -/
noncomputable def perturbedParetoThreshold (α β : ℝ) : ℝ := Real.exp (β / α)

lemma perturbedParetoThreshold_def (α β : ℝ) :
    perturbedParetoThreshold α β = Real.exp (β / α) := by rfl

/-- Scale constant `c = (e * α / β) ^ β` of the Perturbed Pareto survival function. -/
noncomputable def perturbedParetoScale (α β : ℝ) : ℝ := (Real.exp 1 * α / β) ^ β

lemma perturbedParetoScale_def (α β : ℝ) :
    perturbedParetoScale α β = (Real.exp 1 * α / β) ^ β := by rfl

/-- Functional cumulative distribution function of the Perturbed Pareto law on `ℝ`. -/
noncomputable def perturbedParetoCdf (α β x : ℝ) : ℝ :=
  if x ≤ perturbedParetoThreshold α β then 0
  else 1 - perturbedParetoScale α β * x ^ (-α) * (Real.log x) ^ β

lemma perturbedParetoCdf_def (α β x : ℝ) :
    perturbedParetoCdf α β x = if x ≤ perturbedParetoThreshold α β then 0
      else 1 - perturbedParetoScale α β * x ^ (-α) * (Real.log x) ^ β := by rfl

/-- Lebesgue density `f(x) = c * (log x) ^ (β - 1) * x ^ (-α - 1) * (-β + α * log x)` on `(x₀, ∞)`
(and `0` on `(-∞, x₀]`) of the Perturbed Pareto distribution. -/
noncomputable def perturbedParetoDensity (α β x : ℝ) : ℝ :=
  if x ≤ perturbedParetoThreshold α β then 0
  else perturbedParetoScale α β * (Real.log x) ^ (β - 1) * x ^ (-α - 1) * (-β + α * Real.log x)

lemma perturbedParetoDensity_def (α β x : ℝ) :
    perturbedParetoDensity α β x = if x ≤ perturbedParetoThreshold α β then 0
      else perturbedParetoScale α β * (Real.log x) ^ (β - 1) * x ^ (-α - 1) *
        (-β + α * Real.log x) := by rfl

/-- Borel measure on `ℝ` with Lebesgue density `perturbedParetoDensity α β`. -/
noncomputable def perturbedParetoMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (perturbedParetoDensity α β x))

lemma perturbedParetoMeasure_def (α β : ℝ) :
    perturbedParetoMeasure α β =
      volume.withDensity (fun x ↦ ENNReal.ofReal (perturbedParetoDensity α β x)) := by rfl

private lemma one_lt_perturbedParetoThreshold {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    1 < perturbedParetoThreshold α β := Real.one_lt_exp_iff.mpr (div_pos hβ hα)

private lemma perturbedParetoScale_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < perturbedParetoScale α β :=
  Real.rpow_pos_of_pos (div_pos (mul_pos (Real.exp_pos 1) hα) hβ) β

private lemma gt_perturbedParetoThreshold_facts {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : perturbedParetoThreshold α β < x) :
    0 < x ∧ 1 < x ∧ 0 < Real.log x ∧ 0 < α * Real.log x - β := by
  have hx1 : 1 < x := (one_lt_perturbedParetoThreshold hα hβ).trans hx
  have hlg : β / α < Real.log x := Real.log_exp (β / α) ▸ Real.log_lt_log (Real.exp_pos _) hx
  exact ⟨zero_lt_one.trans hx1, hx1, (div_pos hβ hα).trans hlg,
    by have := (div_lt_iff₀ hα).mp hlg; linarith⟩

/-- At `x₀ = exp (β / α)`, the tail factor `c * x₀ ^ (-α) * (log x₀) ^ β` equals `1`. -/
theorem perturbedParetoScale_mul_threshold_eq_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    perturbedParetoScale α β * (perturbedParetoThreshold α β) ^ (-α) *
      (Real.log (perturbedParetoThreshold α β)) ^ β = 1 := by
  have hexp : β / α * (-α) = -β := by field_simp [hα.ne']
  rw [perturbedParetoScale_def, perturbedParetoThreshold_def, Real.log_exp, ← Real.exp_mul, hexp,
    mul_right_comm _ (Real.exp (-β)),
    ← Real.mul_rpow (div_pos (mul_pos (Real.exp_pos 1) hα) hβ).le (div_pos hβ hα).le,
    show (Real.exp 1 * α / β) * (β / α) = Real.exp 1 by field_simp [hα.ne', hβ.ne'],
    ← Real.exp_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma hasDerivAt_one_sub_perturbedParetoTail (α β : ℝ) {x : ℝ} (hx1 : 1 < x) :
    HasDerivAt (fun y ↦ 1 - perturbedParetoScale α β * y ^ (-α) * (Real.log y) ^ β)
      (perturbedParetoScale α β * (Real.log x) ^ (β - 1) * x ^ (-α - 1) *
        (-β + α * Real.log x)) x := by
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlog : 0 < Real.log x := Real.log_pos hx1
  refine ((((Real.hasDerivAt_rpow_const (p := -α) (Or.inl hx0.ne')).const_mul
    (perturbedParetoScale α β)).mul ((Real.hasDerivAt_log hx0.ne').rpow_const (p := β)
      (Or.inl hlog.ne'))).const_sub 1).congr_deriv ?_
  rw [show -α - 1 = -α - (1 : ℝ) from rfl, Real.rpow_sub_one hx0.ne' (-α),
    Real.rpow_sub_one hlog.ne' β]
  field_simp [hx0.ne', hlog.ne']; ring

private lemma perturbedParetoDensity_pos_of_gt {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : perturbedParetoThreshold α β < x) : 0 < perturbedParetoDensity α β x := by
  obtain ⟨hx0, _, hlog, hd⟩ := gt_perturbedParetoThreshold_facts hα hβ hx
  rw [perturbedParetoDensity_def, ite_eq_right (not_le.mpr hx)]
  exact mul_pos (mul_pos (mul_pos (perturbedParetoScale_pos hα hβ)
    (Real.rpow_pos_of_pos hlog _)) (Real.rpow_pos_of_pos hx0 _)) (by linarith)

/-- Nonnegativity of `perturbedParetoDensity α β` on `ℝ` for `α > 0` and `β > 0`. -/
theorem perturbedParetoDensity_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ perturbedParetoDensity α β x := by
  rcases le_or_gt x (perturbedParetoThreshold α β) with hle | hgt
  · rw [perturbedParetoDensity_def, ite_eq_left hle]
  · exact (perturbedParetoDensity_pos_of_gt hα hβ hgt).le

private lemma hasDerivAt_perturbedParetoCdf {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : perturbedParetoThreshold α β < x) :
    HasDerivAt (perturbedParetoCdf α β) (perturbedParetoDensity α β x) x := by
  rw [perturbedParetoDensity_def, ite_eq_right (not_le.mpr hx)]
  refine (hasDerivAt_one_sub_perturbedParetoTail α β
    ((one_lt_perturbedParetoThreshold hα hβ).trans hx)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [perturbedParetoCdf_def, ite_eq_right (not_le.mpr hy)]

/-- The Perturbed Pareto tail `c * x ^ (-α) * (log x) ^ β` tends to `0` as `x → ∞`. -/
theorem tendsto_perturbedParetoTail_atTop_zero {α β : ℝ} (hα : 0 < α) :
    Tendsto (fun x ↦ perturbedParetoScale α β * x ^ (-α) * (Real.log x) ^ β) atTop (𝓝 0) := by
  simpa only [mul_zero, mul_assoc] using
    ((Asymptotics.isSlowlyVarying_log.rpow_const β).tendsto_rpow_neg_mul_nhds_zero
      (Real.measurable_log.pow_const β) hα).const_mul (perturbedParetoScale α β)

private lemma integrableOn_perturbedParetoDensity_Ioi {α β a : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ha : perturbedParetoThreshold α β ≤ a) :
    IntegrableOn (perturbedParetoDensity α β) (Ioi a) ∧
      ∫ x in Ioi a, perturbedParetoDensity α β x = 1 - perturbedParetoCdf α β a := by
  have hx1 := one_lt_perturbedParetoThreshold hα hβ
  have hx₀ : 0 < perturbedParetoThreshold α β := zero_lt_one.trans hx1
  have hcont : Continuous (perturbedParetoCdf α β) := by
    rw [funext (perturbedParetoCdf_def α β)]
    refine continuous_if_le continuous_id continuous_const continuousOn_const
      (continuousOn_const.sub ((continuousOn_const.mul
        (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (hx₀.trans_le hy).ne')).mul
        (ContinuousOn.rpow_const (Real.continuousOn_log.mono fun y hy ↦ (hx₀.trans_le hy).ne')
          fun y hy ↦ Or.inl (Real.log_pos (hx1.trans_le hy)).ne'))) fun x hx ↦ by
      rw [hx, perturbedParetoScale_mul_threshold_eq_one hα hβ, sub_self]
  have hderiv := fun x (hx : x ∈ Ioi a) ↦ hasDerivAt_perturbedParetoCdf hα hβ (ha.trans_lt hx)
  have hnn := fun x (_ : x ∈ Ioi a) ↦ perturbedParetoDensity_nonneg hα hβ x
  have hlim : Tendsto (perturbedParetoCdf α β) atTop (𝓝 1) :=
    (show Tendsto (fun x ↦ 1 - perturbedParetoScale α β * x ^ (-α) * (Real.log x) ^ β) atTop (𝓝 1)
      by simpa using tendsto_const_nhds.sub (tendsto_perturbedParetoTail_atTop_zero hα)).congr'
      (by filter_upwards [eventually_gt_atTop (perturbedParetoThreshold α β)] with x hx
          rw [perturbedParetoCdf_def, ite_eq_right (not_le.mpr hx)])
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt hderiv hnn hlim,
    integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt hderiv hnn hlim⟩

private lemma perturbedParetoMeasure_Iic_threshold_eq_zero (α β : ℝ) :
    perturbedParetoMeasure α β (Iic (perturbedParetoThreshold α β)) = 0 := by
  rw [perturbedParetoMeasure_def, withDensity_apply _ measurableSet_Iic, setLIntegral_congr_fun
    measurableSet_Iic (fun x hx ↦ by
      rw [perturbedParetoDensity_def, ite_eq_left (mem_Iic.mp hx), ENNReal.ofReal_zero]),
    lintegral_zero]

/-- `perturbedParetoMeasure α β` assigns zero mass to `(-∞, x₀)`. -/
theorem perturbedParetoMeasure_Iio_threshold_eq_zero (α β : ℝ) :
    perturbedParetoMeasure α β (Iio (perturbedParetoThreshold α β)) = 0 :=
  measure_mono_null Iio_subset_Iic_self (perturbedParetoMeasure_Iic_threshold_eq_zero α β)

/-- For `α > 0` and `β > 0`, `perturbedParetoMeasure α β` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_perturbedParetoMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (perturbedParetoMeasure α β) := by
  constructor
  obtain ⟨hint, hval⟩ := integrableOn_perturbedParetoDensity_Ioi hα hβ le_rfl
  rw [← Iic_union_Ioi (a := perturbedParetoThreshold α β),
    measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    perturbedParetoMeasure_Iic_threshold_eq_zero, zero_add, perturbedParetoMeasure_def,
    withDensity_apply _ measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (perturbedParetoDensity_nonneg hα hβ)), hval,
    perturbedParetoCdf_def, ite_eq_left le_rfl, sub_zero, ENNReal.ofReal_one]

/-- Continuity of `cdf (perturbedParetoMeasure α β)` for `α > 0` and `β > 0`. -/
theorem continuous_cdf_perturbedParetoMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Continuous (cdf (perturbedParetoMeasure α β)) := by
  let _ := isProbabilityMeasure_perturbedParetoMeasure hα hβ
  let _ : NullSingletonClass (perturbedParetoMeasure α β) := ⟨fun x ↦
    perturbedParetoMeasure_def α β ▸
      withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  exact Measure.continuous_cdf_of_noAtoms (perturbedParetoMeasure α β)

/-- Exact closed form of `survivalFun (perturbedParetoMeasure α β)` on `[x₀, ∞)`. -/
theorem survivalFun_perturbedParetoMeasure_of_ge {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : perturbedParetoThreshold α β ≤ x) :
    survivalFun (perturbedParetoMeasure α β) x =
      perturbedParetoScale α β * x ^ (-α) * (Real.log x) ^ β := by
  let _ := isProbabilityMeasure_perturbedParetoMeasure hα hβ
  obtain ⟨hint, hval⟩ := integrableOn_perturbedParetoDensity_Ioi hα hβ hx
  have htail : 1 - perturbedParetoCdf α β x =
      perturbedParetoScale α β * x ^ (-α) * (Real.log x) ^ β := by
    rcases eq_or_lt_of_le hx with rfl | hlt
    · rw [perturbedParetoCdf_def, ite_eq_left le_rfl, sub_zero,
        perturbedParetoScale_mul_threshold_eq_one hα hβ]
    · rw [perturbedParetoCdf_def, ite_eq_right (not_le.mpr hlt), sub_sub_cancel]
  have hx1 := (one_lt_perturbedParetoThreshold hα hβ).trans_le hx
  have h1 : 0 ≤ 1 - perturbedParetoCdf α β x := htail.symm ▸ mul_nonneg (mul_nonneg
    (perturbedParetoScale_pos hα hβ).le (Real.rpow_nonneg (zero_lt_one.trans hx1).le _))
    (Real.rpow_nonneg (Real.log_pos hx1).le _)
  rw [survivalFun_eq_measureReal_Ioi, measureReal_def, perturbedParetoMeasure_def,
    withDensity_apply _ measurableSet_Ioi, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (perturbedParetoDensity_nonneg hα hβ)), hval, ENNReal.toReal_ofReal h1, htail]

/-- Exact agreement `cdf (perturbedParetoMeasure α β) = perturbedParetoCdf α β` on `ℝ`. -/
theorem cdf_perturbedParetoMeasure_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    cdf (perturbedParetoMeasure α β) x = perturbedParetoCdf α β x := by
  let _ := isProbabilityMeasure_perturbedParetoMeasure hα hβ
  rcases le_or_gt x (perturbedParetoThreshold α β) with hle | hgt
  · rw [perturbedParetoCdf_def, ite_eq_left hle, cdf_eq_real, measureReal_def, measure_mono_null
      (Iic_subset_Iic.mpr hle) (perturbedParetoMeasure_Iic_threshold_eq_zero α β),
      ENNReal.toReal_zero]
  · have hsurv := survivalFun_def (perturbedParetoMeasure α β) x ▸
      survivalFun_perturbedParetoMeasure_of_ge hα hβ hgt.le
    rw [perturbedParetoCdf_def, ite_eq_right (not_le.mpr hgt)]; linarith

/-- Derivative of `cdf (perturbedParetoMeasure α β)` on `(x₀, ∞)`. -/
theorem hasDerivAt_cdf_perturbedParetoMeasure {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : perturbedParetoThreshold α β < x) :
    HasDerivAt (cdf (perturbedParetoMeasure α β)) (perturbedParetoDensity α β x) x := by
  rw [funext (cdf_perturbedParetoMeasure_eq hα hβ)]; exact hasDerivAt_perturbedParetoCdf hα hβ hx

/-- Disproof of the transposed threshold `exp (α / β)`: at `α = 1` and `β = 2`,
`1 - (e / 2) ^ 2 * x ^ (-1) * (log x) ^ 2` has strictly negative derivative on
`(exp (1 / 2), exp 2)` and is not monotone on `(exp (1 / 2), ∞)`. -/
theorem counterexample_perturbedPareto_transposed_threshold :
    let g : ℝ → ℝ :=
      fun x ↦ 1 - (Real.exp 1 * 1 / 2) ^ (2 : ℝ) * x ^ (-1 : ℝ) * (Real.log x) ^ (2 : ℝ)
    (∀ x ∈ Ioo (Real.exp (1 / 2)) (Real.exp 2), deriv g x < 0) ∧
      ¬ MonotoneOn g (Ioi (Real.exp (1 / 2))) := by
  intro g
  have hg : g = fun y ↦ 1 - perturbedParetoScale 1 2 * y ^ (-1 : ℝ) * (Real.log y) ^ (2 : ℝ) := rfl
  refine ⟨fun x hx ↦ ?_, fun hmono ↦ ?_⟩
  · have hx1 : 1 < x := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1 / 2)).trans hx.1
    rw [hg, (hasDerivAt_one_sub_perturbedParetoTail 1 2 hx1).deriv]
    have hlt2 : Real.log x < 2 := Real.log_exp 2 ▸ Real.log_lt_log (zero_lt_one.trans hx1) hx.2
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (perturbedParetoScale_pos zero_lt_one two_pos)
      (Real.rpow_pos_of_pos (Real.log_pos hx1) _))
      (Real.rpow_pos_of_pos (zero_lt_one.trans hx1) ((-1 : ℝ) - 1))) (by linarith)
  · have hge := hmono (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) / 2 < 1))
      (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) / 2 < 2))
      (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2))
    have hg2 : g (Real.exp 2) = 0 := by
      have := perturbedParetoScale_mul_threshold_eq_one (α := 1) (β := 2) zero_lt_one two_pos
      rw [perturbedParetoThreshold_def, div_one] at this; rw [hg]; linarith
    have hg1 : 0 < g (Real.exp 1) := by
      dsimp [g]; rw [Real.log_exp, Real.one_rpow, mul_one, ← Real.exp_mul, one_mul, Real.rpow_two,
        show (Real.exp 1 * 1 / 2) ^ 2 * Real.exp (-1) =
          Real.exp 1 * (Real.exp 1 * Real.exp (-1)) / 4 by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      linarith [Real.exp_one_lt_d9]
    linarith

/-! ### 2. Regular Variation and Von Mises Hazard Ratio -/

/-- `survivalFun (perturbedParetoMeasure α β)` is regularly varying at `+∞` with index `-α`. -/
theorem isRegularlyVarying_survivalFun_perturbedParetoMeasure {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    Asymptotics.IsRegularlyVarying (survivalFun (perturbedParetoMeasure α β)) (-α) := by
  refine (((Asymptotics.isSlowlyVarying_log.rpow_const β).const_mul
    (perturbedParetoScale_pos hα hβ)).rpow_mul (-α)).congr ?_
  filter_upwards [eventually_ge_atTop (perturbedParetoThreshold α β)] with x hx
  rw [survivalFun_perturbedParetoMeasure_of_ge hα hβ hx]; ring

private lemma vonMisesRatio_perturbedPareto_of_gt {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hx : perturbedParetoThreshold α β < x) :
    x * perturbedParetoDensity α β x / survivalFun (perturbedParetoMeasure α β) x =
      (-β + α * Real.log x) / Real.log x := by
  obtain ⟨hx0, _, hlog, _⟩ := gt_perturbedParetoThreshold_facts hα hβ hx
  rw [perturbedParetoDensity_def, ite_eq_right (not_le.mpr hx),
    survivalFun_perturbedParetoMeasure_of_ge hα hβ hx.le,
    show -α - 1 = -α - (1 : ℝ) from rfl, Real.rpow_sub_one hx0.ne' (-α),
    Real.rpow_sub_one hlog.ne' β]
  field_simp [(perturbedParetoScale_pos hα hβ).ne', (Real.rpow_pos_of_pos hx0 (-α)).ne',
    (Real.rpow_pos_of_pos hlog β).ne', hx0.ne', hlog.ne']

/-- Convergence `x * f(x) / (1 - F(x)) → α` as `x → ∞` for the Perturbed Pareto hazard ratio. -/
theorem tendsto_vonMisesRatio_perturbedPareto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun x ↦ x * perturbedParetoDensity α β x /
      survivalFun (perturbedParetoMeasure α β) x) atTop (𝓝 α) := by
  refine (show Tendsto (fun x : ℝ ↦ α - β / Real.log x) atTop (𝓝 α) by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)).congr' ?_
  filter_upwards [eventually_gt_atTop (perturbedParetoThreshold α β)] with x hx
  obtain ⟨_, _, hlog, _⟩ := gt_perturbedParetoThreshold_facts hα hβ hx
  rw [vonMisesRatio_perturbedPareto_of_gt hα hβ hx]; field_simp [hlog.ne']; ring

/-! ### 3. Standardized Karamata Representation and Slow Logarithmic Decay -/

/-- Canonical Karamata integrand `b(s) = β / (α * (α * log Q(s) - β))` on `(1, ∞)` (`0` on
`(-∞, 1]`) for the Perturbed Pareto tail quantile function. -/
noncomputable def perturbedParetoVonMisesB (α β s : ℝ) : ℝ :=
  if s ≤ 1 then 0
  else β / (α * (α * Real.log (tailQuantile (perturbedParetoMeasure α β) s) - β))

lemma perturbedParetoVonMisesB_def (α β s : ℝ) :
    perturbedParetoVonMisesB α β s = if s ≤ 1 then 0
      else β / (α * (α * Real.log (tailQuantile (perturbedParetoMeasure α β) s) - β)) := by rfl

private lemma one_sub_one_div_mem_Ioo {t : ℝ} (ht : 1 < t) : 1 - 1 / t ∈ Ioo (0 : ℝ) 1 :=
  ⟨sub_pos.mpr ((div_lt_one (zero_lt_one.trans ht)).mpr ht),
    sub_lt_self 1 (one_div_pos.mpr (zero_lt_one.trans ht))⟩

private lemma strictMonoOn_and_preimage_cdf_perturbedPareto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (cdf (perturbedParetoMeasure α β)) (Ici (perturbedParetoThreshold α β)) ∧
      cdf (perturbedParetoMeasure α β) ⁻¹' Ioo (0 : ℝ) 1 = Ioi (perturbedParetoThreshold α β) := by
  have hmono : StrictMonoOn (cdf (perturbedParetoMeasure α β))
      (Ici (perturbedParetoThreshold α β)) :=
    strictMonoOn_of_deriv_pos (convex_Ici _)
      (continuous_cdf_perturbedParetoMeasure hα hβ).continuousOn fun x hx ↦ by
        rw [interior_Ici] at hx; rw [(hasDerivAt_cdf_perturbedParetoMeasure hα hβ hx).deriv]
        exact perturbedParetoDensity_pos_of_gt hα hβ hx
  refine ⟨hmono, Set.ext fun x ↦ ⟨fun hx ↦ lt_of_not_ge fun hle ↦ ?_, fun hx ↦ ⟨?_, ?_⟩⟩⟩
  · rw [mem_preimage, cdf_perturbedParetoMeasure_eq hα hβ, perturbedParetoCdf_def,
      ite_eq_left hle] at hx; exact lt_irrefl 0 hx.1
  · have hmin : cdf (perturbedParetoMeasure α β) (perturbedParetoThreshold α β) = 0 := by
      rw [cdf_perturbedParetoMeasure_eq hα hβ, perturbedParetoCdf_def, ite_eq_left le_rfl]
    exact hmin ▸ hmono le_rfl hx.le hx
  · obtain ⟨hx0, _, hlog, _⟩ := gt_perturbedParetoThreshold_facts hα hβ hx
    rw [cdf_perturbedParetoMeasure_eq hα hβ, perturbedParetoCdf_def, ite_eq_right (not_le.mpr hx)]
    linarith [mul_pos (mul_pos (perturbedParetoScale_pos hα hβ) (Real.rpow_pos_of_pos hx0 (-α)))
      (Real.rpow_pos_of_pos hlog β)]

/-- Exact survival evaluation `survivalFun (perturbedParetoMeasure α β) (Q t) = 1 / t` on `(1, ∞)`.
-/
theorem survivalFun_tailQuantile_perturbedParetoMeasure {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 1 < t) : survivalFun (perturbedParetoMeasure α β)
      (tailQuantile (perturbedParetoMeasure α β) t) = 1 / t := by
  obtain ⟨hu0, hu1⟩ := one_sub_one_div_mem_Ioo ht
  rw [survivalFun_def, tailQuantile_def,
    Measure.cdf_quantile _ (continuous_cdf_perturbedParetoMeasure hα hβ) hu0 hu1]; ring

/-- For `t > 1`, `tailQuantile (perturbedParetoMeasure α β) t` lies strictly above `x₀`. -/
theorem perturbedParetoThreshold_lt_tailQuantile {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 1 < t) : perturbedParetoThreshold α β < tailQuantile (perturbedParetoMeasure α β) t := by
  have hsurv := survivalFun_def (perturbedParetoMeasure α β)
    (tailQuantile (perturbedParetoMeasure α β) t) ▸
      survivalFun_tailQuantile_perturbedParetoMeasure hα hβ ht
  rw [← mem_Ioi, ← (strictMonoOn_and_preimage_cdf_perturbedPareto hα hβ).2, mem_preimage,
    show cdf (perturbedParetoMeasure α β) _ = 1 - 1 / t by linarith]
  exact one_sub_one_div_mem_Ioo ht

/-- Strict monotonicity of `tailQuantile (perturbedParetoMeasure α β)` on `(1, ∞)`. -/
theorem strictMonoOn_tailQuantile_perturbedParetoMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    StrictMonoOn (tailQuantile (perturbedParetoMeasure α β)) (Ioi 1) := fun _ ht₁ _ ht₂ hlt ↦ by
  rw [tailQuantile_def, tailQuantile_def]
  exact Measure.strictMonoOn_quantile _ (continuous_cdf_perturbedParetoMeasure hα hβ)
    (one_sub_one_div_mem_Ioo ht₁) (one_sub_one_div_mem_Ioo ht₂)
    (sub_lt_sub_left (one_div_lt_one_div_of_lt (zero_lt_one.trans ht₁) hlt) 1)

/-- Continuity of `tailQuantile (perturbedParetoMeasure α β)` on `(1, ∞)`. -/
theorem continuousOn_tailQuantile_perturbedParetoMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContinuousOn (tailQuantile (perturbedParetoMeasure α β)) (Ioi 1) := by
  obtain ⟨hmono, hpre⟩ := strictMonoOn_and_preimage_cdf_perturbedPareto hα hβ
  rw [funext (tailQuantile_def _)]
  exact (Measure.continuousOn_quantile _ (hpre ▸ hmono.mono Ioi_subset_Ici_self)).comp
    (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      fun _ ht ↦ (zero_lt_one.trans ht).ne')) fun _ ht ↦ one_sub_one_div_mem_Ioo ht

/-- Right-hand limit `tailQuantile (perturbedParetoMeasure α β) t → x₀` as `t → 1⁺`. -/
theorem tendsto_tailQuantile_perturbedParetoMeasure_nhdsGT_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (tailQuantile (perturbedParetoMeasure α β)) (𝓝[>] 1)
      (𝓝 (perturbedParetoThreshold α β)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let y := perturbedParetoThreshold α β + ε / 2
  have hy : cdf (perturbedParetoMeasure α β) y ∈ Ioo (0 : ℝ) 1 := by
    rw [← mem_preimage, (strictMonoOn_and_preimage_cdf_perturbedPareto hα hβ).2, mem_Ioi]
    dsimp [y]; linarith
  have hsub : 0 < 1 - cdf (perturbedParetoMeasure α β) y := sub_pos.mpr hy.2
  filter_upwards [Ioo_mem_nhdsGT (one_lt_inv₀ hsub |>.mpr (sub_lt_self 1 hy.1))] with t ht
  obtain ⟨hu0, hu1⟩ := one_sub_one_div_mem_Ioo ht.1
  have hlt : 1 - 1 / t < cdf (perturbedParetoMeasure α β) y := by
    have := (lt_inv_comm₀ (zero_lt_one.trans ht.1) hsub).mp ht.2; rw [one_div]; linarith
  have hQ_le : tailQuantile (perturbedParetoMeasure α β) t ≤ y :=
    (tailQuantile_def _ t).symm ▸ (Measure.quantile_le_iff _ hu0 hu1).mpr hlt.le
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (perturbedParetoThreshold_lt_tailQuantile hα hβ ht.1))]
  dsimp [y] at hQ_le; linarith

private lemma log_eq_perturbedPareto_tailQuantile {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 1 < s) :
    Real.log s = α * Real.log (tailQuantile (perturbedParetoMeasure α β) s) -
      β * Real.log (Real.log (tailQuantile (perturbedParetoMeasure α β) s)) -
      Real.log (perturbedParetoScale α β) := by
  have hQ_gt := perturbedParetoThreshold_lt_tailQuantile hα hβ hs
  obtain ⟨hQ0, _, hLs_pos, _⟩ := gt_perturbedParetoThreshold_facts hα hβ hQ_gt
  have hc0 := perturbedParetoScale_pos hα hβ
  have hlog_eq := congr_arg Real.log (survivalFun_perturbedParetoMeasure_of_ge hα hβ hQ_gt.le ▸
    survivalFun_tailQuantile_perturbedParetoMeasure hα hβ hs)
  rw [Real.log_mul (mul_pos hc0 (Real.rpow_pos_of_pos hQ0 _)).ne'
    (Real.rpow_pos_of_pos hLs_pos _).ne', Real.log_mul hc0.ne' (Real.rpow_pos_of_pos hQ0 _).ne',
    Real.log_rpow hQ0, Real.log_rpow hLs_pos, one_div, Real.log_inv] at hlog_eq; linarith

private lemma isSlowlyVarying_rpow_neg_mul_tailQuantile_perturbedPareto {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) : Asymptotics.IsSlowlyVarying
      (fun t ↦ t ^ (-(1 / α)) * tailQuantile (perturbedParetoMeasure α β) t) :=
  Asymptotics.isRegularlyVarying_iff_isSlowlyVarying_rpow_neg_mul.mp
    (isRegularlyVarying_tailQuantile (one_div_pos.mpr hα) (by
      simpa only [one_div_one_div] using
        isRegularlyVarying_survivalFun_perturbedParetoMeasure hα hβ))

private lemma tendsto_tailQuantile_perturbedParetoMeasure_atTop {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) : Tendsto (tailQuantile (perturbedParetoMeasure α β)) atTop atTop :=
  ((isSlowlyVarying_rpow_neg_mul_tailQuantile_perturbedPareto hα hβ).tendsto_rpow_mul_atTop
    ((measurable_id.pow_const _).mul (measurable_tailQuantile _)) (one_div_pos.mpr hα)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ by
      rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul])

/-- Derivative of `s ↦ log (tailQuantile (perturbedParetoMeasure α β) s)` on `(1, ∞)`. -/
theorem hasDerivAt_log_tailQuantile_perturbedPareto {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 1 < s) : HasDerivAt (fun t ↦ Real.log (tailQuantile (perturbedParetoMeasure α β) t))
      ((1 / α + perturbedParetoVonMisesB α β s) / s) s := by
  let μ := perturbedParetoMeasure α β
  let Q := tailQuantile μ s
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨hu0, hu1⟩ := one_sub_one_div_mem_Ioo hs
  have hQ_gt : perturbedParetoThreshold α β < Q := perturbedParetoThreshold_lt_tailQuantile hα hβ hs
  obtain ⟨hQ0, _, hlog_pos, hdenom_pos⟩ := gt_perturbedParetoThreshold_facts hα hβ hQ_gt
  obtain ⟨hmono, hpre⟩ := strictMonoOn_and_preimage_cdf_perturbedPareto hα hβ
  have hf_pos := perturbedParetoDensity_pos_of_gt hα hβ hQ_gt
  have hq_deriv : HasDerivAt μ.quantile (perturbedParetoDensity α β Q)⁻¹ (1 - 1 / s) :=
    HasDerivAt.of_local_left_inverse
      ((Measure.continuousOn_quantile μ (hpre ▸ hmono.mono Ioi_subset_Ici_self)).continuousAt
        (Ioo_mem_nhds hu0 hu1))
      (by rw [← tailQuantile_def μ s]; exact hasDerivAt_cdf_perturbedParetoMeasure hα hβ hQ_gt)
      hf_pos.ne' (by filter_upwards [Ioo_mem_nhds hu0 hu1] with y hy
                     exact Measure.cdf_quantile μ
                       (continuous_cdf_perturbedParetoMeasure hα hβ) hy.1 hy.2)
  have hu_deriv : HasDerivAt (fun t : ℝ ↦ 1 - 1 / t) ((s ^ 2)⁻¹) s := by
    simpa only [one_div, neg_neg] using (hasDerivAt_inv hs0.ne').const_sub (1 : ℝ)
  have hQ_deriv : HasDerivAt (tailQuantile μ) ((perturbedParetoDensity α β Q)⁻¹ * (s ^ 2)⁻¹) s := by
    rw [funext (tailQuantile_def μ)]; exact hq_deriv.comp s hu_deriv
  refine (hQ_deriv.log hQ0.ne').congr_deriv ?_
  have hratio := survivalFun_tailQuantile_perturbedParetoMeasure hα hβ hs ▸
    vonMisesRatio_perturbedPareto_of_gt hα hβ hQ_gt
  have hQf : Q * perturbedParetoDensity α β Q = (α * Real.log Q - β) / (s * Real.log Q) := by
    linear_combination (div_eq_iff (one_div_ne_zero hs0.ne')).mp hratio
  rw [perturbedParetoVonMisesB_def, ite_eq_right (not_le.mpr hs),
    show (perturbedParetoDensity α β Q)⁻¹ * (s ^ 2)⁻¹ / Q =
      1 / (s ^ 2 * (Q * perturbedParetoDensity α β Q)) by
      field_simp [hf_pos.ne', hs0.ne', hQ0.ne'], hQf]
  dsimp only [μ, Q] at *
  field_simp [hs0.ne', hα.ne', hlog_pos.ne', hdenom_pos.ne']; ring

private lemma measurable_perturbedParetoVonMisesB (α β : ℝ) :
    Measurable (perturbedParetoVonMisesB α β) := by
  rw [funext (perturbedParetoVonMisesB_def α β)]
  exact Measurable.ite measurableSet_Iic measurable_const (measurable_const.div
    (measurable_const.mul ((measurable_const.mul
      (Real.measurable_log.comp (measurable_tailQuantile _))).sub measurable_const)))

/-- Drees–von Mises identity `b(s) = (1 - F(Q(s))) / (Q(s) * f(Q(s))) - 1 / α` on `(1, ∞)`. -/
theorem perturbedParetoVonMisesB_eq_inv_vonMisesRatio_sub {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 1 < s) :
    perturbedParetoVonMisesB α β s =
      survivalFun (perturbedParetoMeasure α β) (tailQuantile (perturbedParetoMeasure α β) s) /
        (tailQuantile (perturbedParetoMeasure α β) s *
          perturbedParetoDensity α β (tailQuantile (perturbedParetoMeasure α β) s)) - 1 / α := by
  have hQ_gt := perturbedParetoThreshold_lt_tailQuantile hα hβ hs
  obtain ⟨_, _, _, hd⟩ := gt_perturbedParetoThreshold_facts hα hβ hQ_gt
  have hinv := congr_arg Inv.inv (vonMisesRatio_perturbedPareto_of_gt hα hβ hQ_gt)
  rw [inv_div, inv_div] at hinv
  rw [hinv, perturbedParetoVonMisesB_def, ite_eq_right (not_le.mpr hs)]
  have hd' : -β + α * Real.log (tailQuantile (perturbedParetoMeasure α β) s) ≠ 0 := by linarith
  field_simp [hα.ne', hd.ne', hd']; ring

/-- Lower bound `β / (α ^ 2 * log Q(s)) ≤ perturbedParetoVonMisesB α β s` on `(1, ∞)`. -/
theorem perturbedParetoVonMisesB_ge_div_log_tailQuantile {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 1 < s) :
    β / (α ^ 2 * Real.log (tailQuantile (perturbedParetoMeasure α β) s)) ≤
      perturbedParetoVonMisesB α β s := by
  obtain ⟨_, _, _, hd⟩ :=
    gt_perturbedParetoThreshold_facts hα hβ (perturbedParetoThreshold_lt_tailQuantile hα hβ hs)
  rw [perturbedParetoVonMisesB_def, ite_eq_right (not_le.mpr hs)]
  exact div_le_div_of_nonneg_left hβ.le (mul_pos hα hd) (by nlinarith)

/-- Potter upper bound on `tailQuantile` and logarithmic lower bound on
`perturbedParetoVonMisesB`. -/
theorem eventually_potter_lower_bound_perturbedParetoVonMisesB {α β ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ s in atTop, tailQuantile (perturbedParetoMeasure α β) s ≤ s ^ (1 / α + ε) ∧
      β / (α ^ 2 * (1 / α + ε) * Real.log s) ≤ perturbedParetoVonMisesB α β s := by
  have h0 := ((isSlowlyVarying_rpow_neg_mul_tailQuantile_perturbedPareto hα hβ
    ).tendsto_rpow_neg_mul_nhds_zero ((measurable_id.pow_const _).mul (measurable_tailQuantile _))
    hε).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [eventually_gt_atTop (1 : ℝ), h0] with s hs hlt
  have hs0 : 0 < s := zero_lt_one.trans hs
  obtain ⟨hQ0, _, hlogQ, _⟩ :=
    gt_perturbedParetoThreshold_facts hα hβ (perturbedParetoThreshold_lt_tailQuantile hα hβ hs)
  have hprod : s ^ (-(1 / α + ε)) * tailQuantile (perturbedParetoMeasure α β) s < 1 := by
    simpa only [← mul_assoc, ← Real.rpow_add hs0, neg_add_rev, add_comm (-ε)] using hlt
  have hQ_le : tailQuantile (perturbedParetoMeasure α β) s ≤ s ^ (1 / α + ε) := by
    have := (mul_lt_mul_of_pos_left hprod (Real.rpow_pos_of_pos hs0 (1 / α + ε))).le
    rwa [← mul_assoc, ← Real.rpow_add hs0, add_neg_cancel, Real.rpow_zero, one_mul, mul_one] at this
  have hlog_le : Real.log (tailQuantile (perturbedParetoMeasure α β) s) ≤
      (1 / α + ε) * Real.log s := by simpa [Real.log_rpow hs0] using Real.log_le_log hQ0 hQ_le
  refine ⟨hQ_le, (div_le_div_of_nonneg_left hβ.le (mul_pos (sq_pos_of_pos hα) hlogQ) ?_).trans
    (perturbedParetoVonMisesB_ge_div_log_tailQuantile hα hβ hs)⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlog_le (sq_nonneg α)

private lemma perturbedParetoVonMisesB_nonneg_of_gt_one {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 1 < s) : 0 ≤ perturbedParetoVonMisesB α β s := by
  obtain ⟨_, _, hlog, _⟩ :=
    gt_perturbedParetoThreshold_facts hα hβ (perturbedParetoThreshold_lt_tailQuantile hα hβ hs)
  exact (div_nonneg hβ.le (mul_nonneg (sq_nonneg α) hlog.le)).trans
    (perturbedParetoVonMisesB_ge_div_log_tailQuantile hα hβ hs)

private lemma antitoneOn_perturbedParetoVonMisesB {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    AntitoneOn (perturbedParetoVonMisesB α β) (Ioi 1) := fun s₁ hs₁ s₂ hs₂ hle ↦ by
  obtain ⟨hQ₁_pos, _, _, hd₁⟩ :=
    gt_perturbedParetoThreshold_facts hα hβ (perturbedParetoThreshold_lt_tailQuantile hα hβ hs₁)
  have hlog_le := Real.log_le_log hQ₁_pos
    ((strictMonoOn_tailQuantile_perturbedParetoMeasure hα hβ).monotoneOn hs₁ hs₂ hle)
  rw [perturbedParetoVonMisesB_def, perturbedParetoVonMisesB_def,
    ite_eq_right (not_le.mpr hs₁), ite_eq_right (not_le.mpr hs₂)]
  exact div_le_div_of_nonneg_left hβ.le (mul_pos hα hd₁)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog_le hα.le) β) hα.le)

/-- Exact asymptotic equivalence `perturbedParetoVonMisesB α β s ~ (β / α) / log s` as `s → +∞`. -/
theorem isEquivalent_perturbedParetoVonMisesB {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    perturbedParetoVonMisesB α β ~[atTop] fun s ↦ (β / α) / Real.log s := by
  let L : ℝ → ℝ := fun s ↦ Real.log (tailQuantile (perturbedParetoMeasure α β) s)
  have hL_atTop :=
    Real.tendsto_log_atTop.comp (tendsto_tailQuantile_perturbedParetoMeasure_atTop hα hβ)
  have hlogL_div_L : Tendsto (fun s ↦ Real.log (L s) / L s) atTop (𝓝 0) :=
    ((Asymptotics.isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero Real.measurable_log
      zero_lt_one).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by
        rw [Real.rpow_neg_one, inv_mul_eq_div]) :
      Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0)).comp hL_atTop
  have hlogs_div_L : Tendsto (fun s ↦ Real.log s / L s) atTop (𝓝 α) := by
    refine (show Tendsto (fun s ↦ α - β * (Real.log (L s) / L s) -
        Real.log (perturbedParetoScale α β) / L s) atTop (𝓝 α) by
      simpa using (tendsto_const_nhds.sub (hlogL_div_L.const_mul β)).sub
        (tendsto_const_nhds.div_atTop hL_atTop)).congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    obtain ⟨_, _, hLs_pos, _⟩ :=
      gt_perturbedParetoThreshold_facts hα hβ (perturbedParetoThreshold_lt_tailQuantile hα hβ hs)
    rw [log_eq_perturbedPareto_tailQuantile hα hβ hs]; dsimp only [L]; field_simp [hLs_pos.ne']
  refine Asymptotics.isEquivalent_iff_tendsto_one ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦
    div_ne_zero (div_pos hβ hα).ne' (Real.log_pos hs).ne') |>.mpr ?_
  have hquot := Filter.Tendsto.div hlogs_div_L (show Tendsto (fun s ↦ α - β / L s) atTop (𝓝 α) by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hL_atTop)) hα.ne'
  rw [div_self hα.ne'] at hquot
  refine hquot.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun s hs ↦ ?_)
  obtain ⟨_, _, hLs_pos, hd_pos⟩ :=
    gt_perturbedParetoThreshold_facts hα hβ (perturbedParetoThreshold_lt_tailQuantile hα hβ hs)
  have hα_sub : α - β / L s ≠ 0 := fun h0 ↦ by
    have := (eq_div_iff hLs_pos.ne').mp (sub_eq_zero.mp h0); linarith
  dsimp only [Pi.div_apply, L]; rw [perturbedParetoVonMisesB_def, ite_eq_right (not_le.mpr hs)]
  field_simp [hα.ne', hβ.ne', hLs_pos.ne', hd_pos.ne', (Real.log_pos hs).ne', hα_sub]

/-- For every `ρ < 0`, `perturbedParetoVonMisesB α β s / s ^ ρ → +∞` as `s → +∞`. -/
theorem tendsto_perturbedParetoVonMisesB_div_rpow_atTop {α β ρ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hρ : ρ < 0) :
    Tendsto (fun s ↦ perturbedParetoVonMisesB α β s / s ^ ρ) atTop atTop := by
  have hsv := (show Asymptotics.IsSlowlyVarying (fun s ↦ (β / α) / Real.log s) by
    simpa only [div_eq_mul_inv] using Asymptotics.isSlowlyVarying_inv_log.const_mul
      (div_pos hβ hα)).of_isEquivalent (isEquivalent_perturbedParetoVonMisesB hα hβ)
  refine (hsv.tendsto_rpow_mul_atTop (measurable_perturbedParetoVonMisesB α β)
    (neg_pos.mpr hρ)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s hs ↦ ?_)
  rw [Real.rpow_neg hs.le, inv_mul_eq_div]

/-- Standardized Karamata representation of `tailQuantile (perturbedParetoMeasure α β)` on
`[2, ∞)`. -/
theorem isStandardKaramataTailQuantile_perturbedPareto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsStandardKaramataTailQuantile (perturbedParetoMeasure α β) (1 / α)
      (perturbedParetoVonMisesB α β)
      (tailQuantile (perturbedParetoMeasure α β) 2 / (2 : ℝ) ^ (1 / α)) 2 := by
  let μ := perturbedParetoMeasure α β
  obtain ⟨hQ2_pos, _, _, _⟩ := gt_perturbedParetoThreshold_facts hα hβ
    (perturbedParetoThreshold_lt_tailQuantile hα hβ one_lt_two)
  have hb_bdd : BddAbove ((fun x ↦ |perturbedParetoVonMisesB α β x|) '' Ici 2) :=
    ⟨perturbedParetoVonMisesB α β 2, by
      rintro _ ⟨x, hx, rfl⟩; dsimp only
      rw [abs_of_nonneg (perturbedParetoVonMisesB_nonneg_of_gt_one hα hβ (one_lt_two.trans_le hx))]
      exact antitoneOn_perturbedParetoVonMisesB hα hβ one_lt_two (one_lt_two.trans_le hx) hx⟩
  have hb_lim := (isEquivalent_perturbedParetoVonMisesB hα hβ).symm.tendsto_nhds
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine isStandardKaramataTailQuantile_iff.mpr
    ⟨one_div_pos.mpr hα, div_pos hQ2_pos (Real.rpow_pos_of_pos two_pos _), two_pos,
      measurable_perturbedParetoVonMisesB α β, hb_bdd, hb_lim, fun t ht ↦ ?_⟩
  have ht1 : 1 < t := one_lt_two.trans_le ht
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  obtain ⟨hQt_pos, _, _, _⟩ :=
    gt_perturbedParetoThreshold_facts hα hβ (perturbedParetoThreshold_lt_tailQuantile hα hβ ht1)
  have hd : ∀ u ∈ uIcc (2 : ℝ) t, HasDerivAt
      (fun z ↦ Real.log (tailQuantile μ z) - (1 / α) * Real.log z)
      (perturbedParetoVonMisesB α β u / u) u := fun u hu ↦ by
    have hu2 : 2 ≤ u := (uIcc_of_le ht ▸ hu).1
    exact ((hasDerivAt_log_tailQuantile_perturbedPareto hα hβ (one_lt_two.trans_le hu2)).sub
      ((Real.hasDerivAt_log (two_pos.trans_le hu2).ne').const_mul (1 / α))).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_div_of_bddAbove two_pos (measurable_perturbedParetoVonMisesB α β)
      hb_bdd le_rfl ht)
  have hlog_eq : Real.log (tailQuantile μ t) = Real.log (tailQuantile μ 2) +
      (1 / α) * (Real.log t - Real.log 2) +
      ∫ u in (2 : ℝ)..t, perturbedParetoVonMisesB α β u / u := by linarith
  rw [← Real.exp_log hQt_pos, hlog_eq, Real.exp_add, Real.exp_add, Real.exp_log hQ2_pos,
    ← Real.log_div ht_pos.ne' two_pos.ne', mul_comm (1 / α),
    ← Real.rpow_def_of_pos (div_pos ht_pos two_pos), Real.div_rpow ht_pos.le two_pos.le]; ring

/-- Logarithmic Karamata representation of `tailQuantile` for `perturbedParetoMeasure α β`. -/
theorem exists_isLogKaramataTailQuantile_perturbedPareto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (a b : ℝ → ℝ) (A : ℝ),
      IsLogKaramataTailQuantile (perturbedParetoMeasure α β) (1 / α) a b A := by
  let _ := isProbabilityMeasure_perturbedParetoMeasure hα hβ
  refine exists_isLogKaramataTailQuantile (one_div_pos.mpr hα)
    ⟨perturbedParetoThreshold α β, zero_lt_one.trans (one_lt_perturbedParetoThreshold hα hβ),
      perturbedParetoMeasure_Iio_threshold_eq_zero α β⟩ ?_
  simpa only [one_div_one_div] using isRegularlyVarying_survivalFun_perturbedParetoMeasure hα hβ

/-- Running supremum identity `karamataSupB (perturbedParetoVonMisesB α β) s = b(s)` on `(1, ∞)`. -/
theorem karamataSupB_perturbedParetoVonMisesB_of_gt_one {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 1 < s) :
    karamataSupB (perturbedParetoVonMisesB α β) s = perturbedParetoVonMisesB α β s := by
  rw [karamataSupB_def, max_eq_right hs.le]
  have hmem : perturbedParetoVonMisesB α β s ∈
      (fun x ↦ |perturbedParetoVonMisesB α β x|) '' Ici s :=
    ⟨s, le_rfl, abs_of_nonneg (perturbedParetoVonMisesB_nonneg_of_gt_one hα hβ hs)⟩
  have hup : ∀ y ∈ (fun x ↦ |perturbedParetoVonMisesB α β x|) '' Ici s,
      y ≤ perturbedParetoVonMisesB α β s := by
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    rw [abs_of_nonneg (perturbedParetoVonMisesB_nonneg_of_gt_one hα hβ (hs.trans_le hx))]
    exact antitoneOn_perturbedParetoVonMisesB hα hβ hs (hs.trans_le hx) hx
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup ⟨_, hup⟩ hmem)

/-! ### 4. Universal Failure of the Second-Order Von Mises Condition -/

/-- Universal impossibility of a polynomial-decay von Mises Karamata representation for the
Perturbed Pareto tail quantile function above any threshold `t₀ > 0`. -/
theorem not_exists_vonMisesRepresentation_perturbedPareto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ ∃ (b : ℝ → ℝ) (A t₀ C ρ : ℝ),
      0 < A ∧ 0 < t₀ ∧ 0 < C ∧ ρ < 0 ∧ Measurable b ∧
        (∀ t ≥ max 2 t₀, ∀ x ≥ t, |b x| ≤ C * t ^ ρ) ∧
        ∀ t ≥ max 2 t₀, tailQuantile (perturbedParetoMeasure α β) t =
          A * t ^ (1 / α) * Real.exp (∫ u in t₀..t, b u / u) := by
  rintro ⟨b, A, t₀, C, ρ, hA, _, hC, hρ, hb_meas, hb_bound, hrep⟩
  let t₁ : ℝ := max 2 t₀
  have ht₁_pos : 0 < t₁ := two_pos.trans_le (le_max_left 2 t₀)
  have ht₁_get₀ : t₀ ≤ t₁ := le_max_right 2 t₀
  let M : ℝ := |∫ u in t₀..t₁, b u / u| + C / (-ρ) * t₁ ^ ρ
  have hint_t₁ : ∀ t ≥ t₁, IntervalIntegrable (fun u ↦ b u / u) volume t₁ t := fun t ht ↦
    intervalIntegrable_div_of_bddAbove ht₁_pos hb_meas
      ⟨C * t₁ ^ ρ, by rintro _ ⟨x, hx, rfl⟩; exact hb_bound t₁ le_rfl x hx⟩ le_rfl ht
  have hint_le : ∀ t ≥ t₁, ∫ u in t₀..t, b u / u ≤ M := fun t ht ↦ by
    by_cases h01 : IntervalIntegrable (fun u ↦ b u / u) volume t₀ t₁
    · rw [← intervalIntegral.integral_add_adjacent_intervals h01 (hint_t₁ t ht)]
      have hdom : IntervalIntegrable (fun u : ℝ ↦ C * u ^ (ρ - 1)) volume t₁ t :=
        ContinuousOn.intervalIntegrable_of_Icc ht (continuousOn_const.mul
          (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (ht₁_pos.trans_le hu.1).ne'))
      have hmono : ∫ u in t₁..t, b u / u ≤ ∫ u in t₁..t, C * u ^ (ρ - 1) :=
        intervalIntegral.integral_mono_on ht (hint_t₁ t ht) hdom fun u hu ↦ by
          have hu0 : 0 < u := ht₁_pos.trans_le hu.1
          exact (div_le_div_of_nonneg_right ((le_abs_self _).trans (hb_bound u hu.1 u le_rfl))
            hu0.le).trans_eq (by rw [mul_div_assoc, Real.rpow_sub_one hu0.ne'])
      have hd : ∀ u ∈ uIcc t₁ t, HasDerivAt (fun z : ℝ ↦ C / ρ * z ^ ρ) (C * u ^ (ρ - 1)) u :=
        fun u hu ↦ ((Real.hasDerivAt_rpow_const (p := ρ)
          (Or.inl (ht₁_pos.trans_le ((uIcc_of_le ht ▸ hu).1)).ne')).const_mul
            (C / ρ)).congr_deriv (by rw [← mul_assoc, div_mul_cancel₀ C hρ.ne])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hdom
      have hneg := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hC.le hρ.le)
        (Real.rpow_nonneg (ht₁_pos.trans_le ht).le ρ)
      dsimp only [M]; linarith [le_abs_self (∫ u in t₀..t₁, b u / u),
        show -(C / ρ * t₁ ^ ρ) = C / (-ρ) * t₁ ^ ρ by ring]
    · have hmem : t₁ ∈ uIcc t₀ t := (uIcc_of_le (ht₁_get₀.trans ht)).symm ▸ ⟨ht₁_get₀, ht⟩
      rw [intervalIntegral.integral_undef (fun h ↦ h01 (h.mono_set (uIcc_subset_uIcc_left hmem)))]
      dsimp only [M]; linarith [abs_nonneg (∫ u in t₀..t₁, b u / u),
        mul_nonneg (div_nonneg hC.le (neg_nonneg.mpr hρ.le)) (Real.rpow_nonneg ht₁_pos.le ρ)]
  have hlog_atTop := ((tendsto_rpow_atTop hβ).comp (Real.tendsto_log_atTop.comp
    (tendsto_tailQuantile_perturbedParetoMeasure_atTop hα hβ))).const_mul_atTop
      (perturbedParetoScale_pos hα hβ)
  obtain ⟨t, ht_ge, ht_gt⟩ := ((eventually_ge_atTop t₁).and
    (hlog_atTop.eventually_gt_atTop ((A * Real.exp M) ^ α))).exists
  have ht1 : 1 < t := one_lt_two.trans_le ((le_max_left 2 t₀).trans ht_ge)
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hQ_gt := perturbedParetoThreshold_lt_tailQuantile hα hβ ht1
  obtain ⟨hQ0, _, _, _⟩ := gt_perturbedParetoThreshold_facts hα hβ hQ_gt
  have hQ_div : tailQuantile (perturbedParetoMeasure α β) t / t ^ (1 / α) ≤ A * Real.exp M := by
    rw [hrep t ht_ge, mul_div_right_comm,
      mul_div_cancel_right₀ A (Real.rpow_pos_of_pos ht0 _).ne']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hint_le t ht_ge)) hA.le
  have hpow_le := Real.rpow_le_rpow (div_nonneg hQ0.le (Real.rpow_nonneg ht0.le _)) hQ_div hα.le
  have hsurv := survivalFun_perturbedParetoMeasure_of_ge hα hβ hQ_gt.le ▸
    survivalFun_tailQuantile_perturbedParetoMeasure hα hβ ht1
  rw [Real.div_rpow hQ0.le (Real.rpow_nonneg ht0.le _) α, ← Real.rpow_mul ht0.le,
    one_div_mul_cancel hα.ne', Real.rpow_one, div_eq_mul_one_div, ← hsurv,
    ← mul_assoc, mul_left_comm _ (perturbedParetoScale α β),
    ← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero, mul_one] at hpow_le
  exact not_lt_of_ge hpow_le ht_gt

/-- The Perturbed Pareto law does not satisfy `IsVonMisesTailQuantile` for any `(b, A, C, ρ)`. -/
theorem not_isVonMisesTailQuantile_perturbedPareto {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ ∃ (b : ℝ → ℝ) (A C ρ : ℝ),
      IsVonMisesTailQuantile (perturbedParetoMeasure α β) (1 / α) b A C ρ := by
  rintro ⟨b, A, C, ρ, hvm⟩
  rcases isVonMisesTailQuantile_iff.mp hvm with ⟨_, hA, hC, hρ, hb_meas, hb_bound, hrep⟩
  exact not_exists_vonMisesRepresentation_perturbedPareto hα hβ ⟨b, A, 1, C, ρ, hA, zero_lt_one,
    hC, hρ, hb_meas, fun t ht x hx ↦ hb_bound t ((le_max_right 2 1).trans ht) x hx,
    fun t ht ↦ hrep t (one_lt_two.trans_le ((le_max_left 2 1).trans ht))⟩

end Papers.arxiv_2505_22371
