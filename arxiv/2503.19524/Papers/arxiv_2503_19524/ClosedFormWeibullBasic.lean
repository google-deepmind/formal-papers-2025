module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhashree Patra, Subarna Bhattacharjee,
   "Use of Lambert W function in the simulation of Weibull and non-Weibull distributions",
   arXiv:2503.19524 (v1), https://arxiv.org/abs/2503.19524. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.ReversedHazard
public import Papers.arxiv_2503_19524.QuantileFramework
public import TauCeti.Probability.Distributions.Gompertz.Quantile
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Kumaraswamy.Basic
public import TauCeti.Probability.Distributions.Weibull.Quantile

import TauCeti.Probability.Quantile.Map

/-!
# Closed-Form Quantile Weibull Family Distributions

Formalization of the seven Weibull-family distributions with closed-form quantiles not using
Lambert `W` from Section 3.1 of `main.tex` (`arXiv:2503.19524v1`):
`W_2(a, b)` (Weibull), `GW(a, b)` (Gompertz), `TLW(a, b)` (truncated log-Weibull / reflected
Gumbel), `FW(a, b)` (Flexible Weibull), `P(a, b)` (Pham's Weibull), `KW_4(a, b, c, d)` (Kies
4-parameter Weibull), and `EKumW(a, b, c, d, e)` (Exponentiated Kumaraswamy Weibull).

## Source correspondence

* `main.tex` (`arXiv:2503.19524v1`):
  Section 3.1.1 (lines 329--371), Section 3.1.3 (lines 443--454), Section 3.1.4 (lines 455--470).

## Formalization notes

* `GW(a, b)` (line 337): restricted to `0 < b` (`b = 0` divides by zero; `b < 0` fails
  normalization).
* `FW(a, b)` (line 363): extraneous outer `-ln` removed; exact positive quadratic root used.
* `EKumW(a, b, c, d, e)` (line 468): `(1 - u) ^ (1 / c)` repaired to `u ^ (1 / c)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_19524

private lemma measurable_rpow_const_real (p : ℝ) : Measurable (fun x : ℝ ↦ x ^ p) :=
  Measurable.pow_const measurable_id p

private lemma measurable_log_one_sub : Measurable (fun u : ℝ ↦ Real.log (1 - u)) :=
  Real.measurable_log.comp (measurable_const.sub measurable_id)

private lemma rpow_inv_rpow_of_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    (x ^ (1 / r)) ^ r = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma rpow_rpow_inv_of_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    (x ^ r) ^ (1 / r) = x := by
  rw [← Real.rpow_mul hx, mul_one_div_cancel hr.ne', Real.rpow_one]

private lemma one_sub_rpow_mem_Ioo {x r : ℝ} (hx : x ∈ Ioo 0 1) (hr : 0 < r) :
    1 - x ^ r ∈ Ioo 0 1 :=
  ⟨sub_pos.mpr (Real.rpow_lt_one hx.1.le hx.2 hr), by linarith [rpow_pos_of_pos hx.1 r]⟩

private lemma tendsto_exp_neg_exp_atBot {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atBot) : Tendsto (fun x ↦ Real.exp (-Real.exp (f x))) l (𝓝 1) := by
  have hexp := (Real.continuous_exp.tendsto 0).comp
    (by simpa using (Real.tendsto_exp_atBot.comp hf).neg :
      Tendsto (fun x ↦ -Real.exp (f x)) l (𝓝 0))
  rw [Real.exp_zero] at hexp; exact hexp.congr fun _ ↦ rfl

private lemma tendsto_exp_neg_exp_atTop {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : Tendsto f l atTop) : Tendsto (fun x ↦ Real.exp (-Real.exp (f x))) l (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp hf))

private lemma mem_Ioi_of_ite_zero {d x v : ℝ} (hx : (if x ≤ d then 0 else v) ∈ Ioo 0 1) :
    x ∈ Ioi d := by
  by_contra h; simp [not_lt.mp h] at hx

private lemma strictMonoOn_ite_zero {d : ℝ} {g : ℝ → ℝ} (hg : StrictMonoOn g (Ioi d)) :
    StrictMonoOn (fun t ↦ if t ≤ d then 0 else g t) (Ioi d) := fun x hx y hy hxy ↦ by
  simp only [ite_eq_right (not_le.mpr hx), ite_eq_right (not_le.mpr hy)]
  exact hg hx hy hxy

/-! ### 1. Two-parameter Weibull distribution `W_2(a, b)` -/

section WeibullTwoParam

/-- Cumulative distribution function of `W_2(a, b)` (`a, b > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def w2Cdf (a b t : ℝ) : ℝ := if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b)
/-- Function-level unfolding of `w2Cdf`. -/
theorem w2Cdf_def (a b : ℝ) :
    w2Cdf a b = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b) := by rfl
/-- Pointwise evaluation of `w2Cdf`. -/
@[simp] theorem w2Cdf_apply (a b t : ℝ) :
    w2Cdf a b t = if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b) := by rfl
/-- Borel probability measure of `W_2(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def w2Measure (a b : ℝ) : Measure ℝ := measureOfCdf (w2Cdf a b)
/-- Definitional unfolding of `w2Measure`. -/
theorem w2Measure_def (a b : ℝ) : w2Measure a b = measureOfCdf (w2Cdf a b) := by rfl
/-- Closed-form quantile function of `W_2(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def w2Quantile (a b u : ℝ) : ℝ := (Real.log (1 - u) / (-a)) ^ (1 / b)
/-- Function-level unfolding of `w2Quantile`. -/
theorem w2Quantile_def (a b : ℝ) :
    w2Quantile a b = fun u ↦ (Real.log (1 - u) / (-a)) ^ (1 / b) := by rfl
/-- Pointwise evaluation of `w2Quantile`. -/
@[simp] theorem w2Quantile_apply (a b u : ℝ) :
    w2Quantile a b u = (Real.log (1 - u) / (-a)) ^ (1 / b) := by rfl
/-- Pointwise equality between `w2Cdf a b` and the CDF of `weibullMeasure`. -/
theorem w2Cdf_eq_cdf_weibullMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    w2Cdf a b t = cdf (TauCeti.Probability.weibullMeasure b (a ^ (-(1 / b)))) t := by
  rw [w2Cdf_apply, TauCeti.Probability.cdf_weibullMeasure_eq hb (rpow_pos_of_pos ha _)]
  by_cases ht : t ≤ 0
  · simp [ht]
  · simp only [ite_eq_right ht]
    rw [div_eq_mul_inv, ← rpow_neg ha.le, neg_neg,
      mul_rpow (lt_of_not_ge ht).le (rpow_nonneg ha.le _), rpow_inv_rpow_of_nonneg ha.le hb]
    congr 2; ring
/-- `w2Cdf a b` is a cumulative distribution function for `0 < a`, `0 < b`. -/
theorem isCdf_w2Cdf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsCdf (w2Cdf a b) :=
  (show w2Cdf a b = cdf (TauCeti.Probability.weibullMeasure b (a ^ (-(1 / b)))) from
    funext (w2Cdf_eq_cdf_weibullMeasure ha hb)) ▸ isCdf_cdf _
/-- Continuity of `w2Cdf a b` for `0 < b`. -/
theorem continuous_w2Cdf (a : ℝ) {b : ℝ} (hb : 0 < b) : Continuous (w2Cdf a b) := by
  rw [show w2Cdf a b = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-(a * t ^ b)) from
    funext fun t ↦ by simp [w2Cdf_apply]]
  exact continuous_exp_neg_Ici (H := fun t ↦ a * t ^ b) (by simp [zero_rpow hb.ne'])
    (continuousOn_const.mul (continuous_rpow_const hb.le).continuousOn)
/-- Exact identification of `w2Measure a b` with `TauCeti.Probability.weibullMeasure`. -/
theorem w2Measure_eq_weibullMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    w2Measure a b = TauCeti.Probability.weibullMeasure b (a ^ (-(1 / b))) := by
  have hF := isCdf_w2Cdf ha hb
  let _ := isProbabilityMeasure_measureOfCdf hF
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure b (a ^ (-(1 / b)))) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hb (rpow_pos_of_pos ha _)
  exact w2Measure_def a b ▸ (survivalFun_eq_iff _ _).mp fun t ↦ by
    rw [survivalFun_measureOfCdf hF, survivalFun_def, w2Cdf_eq_cdf_weibullMeasure ha hb]
/-- `w2Measure a b` is a probability measure for `0 < a`, `0 < b`. -/
theorem isProbabilityMeasure_w2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (w2Measure a b) :=
  w2Measure_def a b ▸ isProbabilityMeasure_measureOfCdf (isCdf_w2Cdf ha hb)
/-- `w2Measure a b` is atomless (`NullSingletonClass`) for `0 < a`, `0 < b`. -/
theorem nullSingletonClass_w2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    NullSingletonClass (w2Measure a b) :=
  w2Measure_def a b ▸ nullSingletonClass_measureOfCdf (isCdf_w2Cdf ha hb) (continuous_w2Cdf a hb)
/-- Exact cumulative distribution function of `w2Measure a b`. -/
@[simp] theorem cdf_w2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    cdf (w2Measure a b) t = if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b) := by
  rw [w2Measure_def, cdf_measureOfCdf (isCdf_w2Cdf ha hb), w2Cdf_apply]
/-- Exact survival function of `w2Measure a b`. -/
@[simp] theorem survivalFun_w2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    survivalFun (w2Measure a b) t = if t ≤ 0 then 1 else Real.exp (-a * t ^ b) := by
  rw [survivalFun_def, cdf_w2Measure ha hb]; split_ifs <;> ring
/-- Exact quantile formula for `w2Measure a b` on `Ioo 0 1`. -/
theorem quantile_w2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (w2Measure a b).quantile u = w2Quantile a b u := by
  rw [w2Measure_eq_weibullMeasure ha hb,
    TauCeti.Probability.quantile_weibullMeasure hb (rpow_pos_of_pos ha _) hu, w2Quantile_apply,
    show Real.log (1 - u) / (-a) = a⁻¹ * (-Real.log (1 - u)) by ring,
    mul_rpow (inv_pos.mpr ha).le (neg_pos.mpr (Real.log_neg (sub_pos.mpr hu.2)
      (by linarith [hu.1]))).le, ← Real.rpow_neg_one a, ← Real.rpow_mul ha.le, neg_one_mul]
/-- Measurability of `w2Quantile a b`. -/
theorem measurable_w2Quantile (a b : ℝ) : Measurable (w2Quantile a b) := by
  rw [w2Quantile_def]
  exact (measurable_rpow_const_real _).comp (measurable_log_one_sub.div_const (-a))
/-- Inverse-transform simulation for `W_2(a, b)`. -/
theorem measurePreserving_w2Quantile {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving (w2Quantile a b) (volume.restrict (Ioo (0 : ℝ) 1)) (w2Measure a b) :=
  let _ := isProbabilityMeasure_w2Measure ha hb
  measurePreserving_of_eqOn_quantile (measurable_w2Quantile a b)
    fun _ hu ↦ (quantile_w2Measure ha hb hu).symm

end WeibullTwoParam

/-! ### 2. Gompertz distribution `GW(a, b)` -/

section Gompertz

/-- Cumulative distribution function of `GW(a, b)` (`a, b > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def gw2Cdf (a b t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp ((a / b) * (1 - Real.exp (b * t)))
/-- Function-level unfolding of `gw2Cdf`. -/
theorem gw2Cdf_def (a b : ℝ) : gw2Cdf a b =
    fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp ((a / b) * (1 - Real.exp (b * t))) := by rfl
/-- Pointwise evaluation of `gw2Cdf`. -/
@[simp] theorem gw2Cdf_apply (a b t : ℝ) :
    gw2Cdf a b t = if t ≤ 0 then 0 else 1 - Real.exp ((a / b) * (1 - Real.exp (b * t))) := by rfl
/-- Borel probability measure of `GW(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def gw2Measure (a b : ℝ) : Measure ℝ := measureOfCdf (gw2Cdf a b)
/-- Definitional unfolding of `gw2Measure`. -/
theorem gw2Measure_def (a b : ℝ) : gw2Measure a b = measureOfCdf (gw2Cdf a b) := by rfl
/-- Closed-form quantile function of `GW(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def gw2Quantile (a b u : ℝ) : ℝ :=
  (1 / b) * Real.log (1 - (b / a) * Real.log (1 - u))
/-- Function-level unfolding of `gw2Quantile`. -/
theorem gw2Quantile_def (a b : ℝ) :
    gw2Quantile a b = fun u ↦ (1 / b) * Real.log (1 - (b / a) * Real.log (1 - u)) := by rfl
/-- Pointwise evaluation of `gw2Quantile`. -/
@[simp] theorem gw2Quantile_apply (a b u : ℝ) :
    gw2Quantile a b u = (1 / b) * Real.log (1 - (b / a) * Real.log (1 - u)) := by rfl
/-- Pointwise equality between `gw2Cdf a b` and the CDF of `gompertzMeasure`. -/
theorem gw2Cdf_eq_cdf_gompertzMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    gw2Cdf a b t = cdf (TauCeti.Probability.gompertzMeasure (a / b) b) t := by
  rw [gw2Cdf_apply, TauCeti.Probability.cdf_gompertzMeasure_eq (div_pos ha hb) hb]
  by_cases ht : t ≤ 0 <;> [simp [ht]; (simp only [ite_eq_right ht]; congr 2; ring)]
/-- `gw2Cdf a b` is a cumulative distribution function for `0 < a`, `0 < b`. -/
theorem isCdf_gw2Cdf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsCdf (gw2Cdf a b) :=
  (show gw2Cdf a b = cdf (TauCeti.Probability.gompertzMeasure (a / b) b) from
    funext (gw2Cdf_eq_cdf_gompertzMeasure ha hb)) ▸ isCdf_cdf _
/-- Continuity of `gw2Cdf a b`. -/
theorem continuous_gw2Cdf (a b : ℝ) : Continuous (gw2Cdf a b) := by
  rw [show gw2Cdf a b = fun t ↦ if t ≤ 0 then 0 else
      1 - Real.exp (-((a / b) * (Real.exp (b * t) - 1))) from
    funext fun t ↦ by rw [gw2Cdf_apply]; split_ifs <;> [rfl; (congr 2; ring)]]
  exact continuous_exp_neg_Ici (H := fun t ↦ (a / b) * (Real.exp (b * t) - 1)) (by simp)
    (by fun_prop)
/-- Exact identification of `gw2Measure a b` with `TauCeti.Probability.gompertzMeasure`. -/
theorem gw2Measure_eq_gompertzMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gw2Measure a b = TauCeti.Probability.gompertzMeasure (a / b) b := by
  have hF := isCdf_gw2Cdf ha hb
  let _ := isProbabilityMeasure_measureOfCdf hF
  let _ := TauCeti.Probability.isProbabilityMeasure_gompertzMeasure (div_pos ha hb) hb
  exact gw2Measure_def a b ▸ (survivalFun_eq_iff _ _).mp fun t ↦ by
    rw [survivalFun_measureOfCdf hF, survivalFun_def, gw2Cdf_eq_cdf_gompertzMeasure ha hb]
/-- `gw2Measure a b` is a probability measure for `0 < a`, `0 < b`. -/
theorem isProbabilityMeasure_gw2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (gw2Measure a b) :=
  gw2Measure_def a b ▸ isProbabilityMeasure_measureOfCdf (isCdf_gw2Cdf ha hb)
/-- `gw2Measure a b` is atomless (`NullSingletonClass`) for `0 < a`, `0 < b`. -/
theorem nullSingletonClass_gw2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    NullSingletonClass (gw2Measure a b) :=
  gw2Measure_def a b ▸
    nullSingletonClass_measureOfCdf (isCdf_gw2Cdf ha hb) (continuous_gw2Cdf a b)
/-- Exact cumulative distribution function of `gw2Measure a b`. -/
@[simp] theorem cdf_gw2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    cdf (gw2Measure a b) t =
      if t ≤ 0 then 0 else 1 - Real.exp ((a / b) * (1 - Real.exp (b * t))) := by
  rw [gw2Measure_def, cdf_measureOfCdf (isCdf_gw2Cdf ha hb), gw2Cdf_apply]
/-- Exact survival function of `gw2Measure a b`. -/
@[simp] theorem survivalFun_gw2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    survivalFun (gw2Measure a b) t =
      if t ≤ 0 then 1 else Real.exp ((a / b) * (1 - Real.exp (b * t))) := by
  rw [survivalFun_def, cdf_gw2Measure ha hb]; split_ifs <;> ring
/-- Exact quantile formula for `gw2Measure a b` on `Ioo 0 1`. -/
theorem quantile_gw2Measure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (gw2Measure a b).quantile u = gw2Quantile a b u := by
  rw [gw2Measure_eq_gompertzMeasure ha hb,
    TauCeti.Probability.quantile_gompertzMeasure (div_pos ha hb) hb hu, gw2Quantile_apply,
    show Real.log (1 - u) / (a / b) = (b / a) * Real.log (1 - u) by field_simp [ha.ne', hb.ne']]
  ring
/-- Measurability of `gw2Quantile a b`. -/
theorem measurable_gw2Quantile (a b : ℝ) : Measurable (gw2Quantile a b) := by
  rw [gw2Quantile_def]
  exact ((measurable_log_one_sub.const_mul (b / a)).const_sub 1).log.const_mul (1 / b)
/-- Inverse-transform simulation for `GW(a, b)`. -/
theorem measurePreserving_gw2Quantile {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving (gw2Quantile a b) (volume.restrict (Ioo (0 : ℝ) 1)) (gw2Measure a b) :=
  let _ := isProbabilityMeasure_gw2Measure ha hb
  measurePreserving_of_eqOn_quantile (measurable_gw2Quantile a b)
    fun _ hu ↦ (quantile_gw2Measure ha hb hu).symm

end Gompertz

/-! ### 3. Truncated Log-Weibull / Gumbel-minimum distribution `TLW(a, b)` -/

section TruncatedLogWeibull

/-- Cumulative distribution function of `TLW(a, b)` (`a : ℝ`, `0 < b`). -/
@[nolint defsWithUnderscore]
noncomputable def tlwCdf (a b t : ℝ) : ℝ := 1 - Real.exp (-Real.exp ((t - a) / b))
/-- Function-level unfolding of `tlwCdf`. -/
theorem tlwCdf_def (a b : ℝ) :
    tlwCdf a b = fun t ↦ 1 - Real.exp (-Real.exp ((t - a) / b)) := by rfl
/-- Pointwise evaluation of `tlwCdf`. -/
@[simp] theorem tlwCdf_apply (a b t : ℝ) :
    tlwCdf a b t = 1 - Real.exp (-Real.exp ((t - a) / b)) := by rfl
/-- Borel probability measure of `TLW(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def tlwMeasure (a b : ℝ) : Measure ℝ := measureOfCdf (tlwCdf a b)
/-- Definitional unfolding of `tlwMeasure`. -/
theorem tlwMeasure_def (a b : ℝ) : tlwMeasure a b = measureOfCdf (tlwCdf a b) := by rfl
/-- Closed-form quantile function of `TLW(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def tlwQuantile (a b u : ℝ) : ℝ := a + b * Real.log (-Real.log (1 - u))
/-- Function-level unfolding of `tlwQuantile`. -/
theorem tlwQuantile_def (a b : ℝ) :
    tlwQuantile a b = fun u ↦ a + b * Real.log (-Real.log (1 - u)) := by rfl
/-- Pointwise evaluation of `tlwQuantile`. -/
@[simp] theorem tlwQuantile_apply (a b u : ℝ) :
    tlwQuantile a b u = a + b * Real.log (-Real.log (1 - u)) := by rfl
/-- Continuity of `tlwCdf a b`. -/
theorem continuous_tlwCdf (a b : ℝ) : Continuous (tlwCdf a b) := by
  rw [tlwCdf_def]; fun_prop
/-- `tlwCdf a b` is a cumulative distribution function for `a : ℝ`, `0 < b`. -/
theorem isCdf_tlwCdf (a : ℝ) {b : ℝ} (hb : 0 < b) : IsCdf (tlwCdf a b) := by
  refine isCdf_one_sub_of_survival (S := fun t ↦ Real.exp (-Real.exp ((t - a) / b))) ?_ ?_ ?_ ?_
  · exact fun _ _ h ↦ Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (sub_le_sub_right h a) hb.le)))
  · exact fun _ ↦ (Real.continuous_exp.comp (Real.continuous_exp.comp
      ((continuous_id.sub continuous_const).div_const b)).neg).continuousAt.continuousWithinAt
  · refine tendsto_exp_neg_exp_atBot ?_
    simpa [sub_eq_add_neg] using
      (Filter.tendsto_atBot_add_const_right atBot (-a) tendsto_id).atBot_div_const hb
  · refine tendsto_exp_neg_exp_atTop ?_
    simpa [sub_eq_add_neg] using
      (Filter.tendsto_atTop_add_const_right atTop (-a) tendsto_id).atTop_div_const hb
/-- Exact identification of `tlwMeasure a b` with `(gumbelMeasure (-a) b).map (-·)`. -/
theorem tlwMeasure_eq_neg_gumbelMeasure (a : ℝ) {b : ℝ} (hb : 0 < b) :
    tlwMeasure a b = (TauCeti.Probability.gumbelMeasure (-a) b).map (-·) := by
  have hF := isCdf_tlwCdf a hb
  let μ := TauCeti.Probability.gumbelMeasure (-a) b
  let _ := isProbabilityMeasure_measureOfCdf hF
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hb (-a)
  let _ : IsProbabilityMeasure (μ.map (-·)) :=
    ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hcont : Continuous (cdf μ) := by
    rw [show cdf μ = fun x ↦ Real.exp (-Real.exp (-((x - (-a)) / b))) from
      funext (TauCeti.Probability.cdf_gumbelMeasure_eq hb (-a))]
    fun_prop
  refine tlwMeasure_def a b ▸ (survivalFun_eq_iff _ _).mp fun t ↦ ?_
  have hIio : μ.real (Iio (-t)) = μ.real (Iic (-t)) := by
    rw [measureReal_def, measureReal_def, ← Iio_union_right (a := -t),
      measure_union (Set.disjoint_singleton_right.mpr (notMem_Iio.mpr le_rfl))
        (measurableSet_singleton (-t)),
      (Measure.continuousAt_cdf_iff μ (-t)).mp hcont.continuousAt, add_zero]
  rw [survivalFun_measureOfCdf hF, survivalFun_def, cdf_eq_real,
    map_measureReal_apply measurable_neg measurableSet_Iic,
    show (-· : ℝ → ℝ) ⁻¹' Iic t = (Iio (-t))ᶜ from by ext x; simp,
    measureReal_compl measurableSet_Iio, probReal_univ, hIio, ← cdf_eq_real,
    TauCeti.Probability.cdf_gumbelMeasure_eq hb (-a), tlwCdf_apply,
    show -((-t - (-a)) / b) = (t - a) / b from by ring]
/-- `tlwMeasure a b` is a probability measure for `a : ℝ`, `0 < b`. -/
theorem isProbabilityMeasure_tlwMeasure (a : ℝ) {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure (tlwMeasure a b) :=
  tlwMeasure_def a b ▸ isProbabilityMeasure_measureOfCdf (isCdf_tlwCdf a hb)
/-- `tlwMeasure a b` is atomless (`NullSingletonClass`) for `a : ℝ`, `0 < b`. -/
theorem nullSingletonClass_tlwMeasure (a : ℝ) {b : ℝ} (hb : 0 < b) :
    NullSingletonClass (tlwMeasure a b) :=
  tlwMeasure_def a b ▸ nullSingletonClass_measureOfCdf (isCdf_tlwCdf a hb) (continuous_tlwCdf a b)
/-- Exact cumulative distribution function of `tlwMeasure a b`. -/
@[simp] theorem cdf_tlwMeasure (a : ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    cdf (tlwMeasure a b) t = 1 - Real.exp (-Real.exp ((t - a) / b)) := by
  rw [tlwMeasure_def, cdf_measureOfCdf (isCdf_tlwCdf a hb), tlwCdf_apply]
/-- Exact survival function of `tlwMeasure a b`. -/
@[simp] theorem survivalFun_tlwMeasure (a : ℝ) {b : ℝ} (hb : 0 < b) (t : ℝ) :
    survivalFun (tlwMeasure a b) t = Real.exp (-Real.exp ((t - a) / b)) := by
  rw [survivalFun_def, cdf_tlwMeasure a hb]; ring
/-- Exact quantile formula for `tlwMeasure a b` on `Ioo 0 1`. -/
theorem quantile_tlwMeasure (a : ℝ) {b : ℝ} (hb : 0 < b) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (tlwMeasure a b).quantile u = tlwQuantile a b u := by
  let μ := TauCeti.Probability.gumbelMeasure (-a) b
  let _ := TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hb (-a)
  have hneg : tlwMeasure a b = μ.neg := by
    rw [tlwMeasure_eq_neg_gumbelMeasure a hb, Measure.neg_def]
  rw [hneg, Measure.quantile_neg hu.1 hu.2,
    TauCeti.Probability.upperQuantile_gumbelMeasure hb (-a) ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩,
    tlwQuantile_apply]
  ring
/-- Measurability of `tlwQuantile a b`. -/
theorem measurable_tlwQuantile (a b : ℝ) : Measurable (tlwQuantile a b) := by
  rw [tlwQuantile_def]
  exact measurable_const.add (measurable_log_one_sub.neg.log.const_mul b)
/-- Inverse-transform simulation for `TLW(a, b)`. -/
theorem measurePreserving_tlwQuantile (a : ℝ) {b : ℝ} (hb : 0 < b) :
    MeasurePreserving (tlwQuantile a b) (volume.restrict (Ioo (0 : ℝ) 1)) (tlwMeasure a b) :=
  let _ := isProbabilityMeasure_tlwMeasure a hb
  measurePreserving_of_eqOn_quantile (measurable_tlwQuantile a b)
    fun _ hu ↦ (quantile_tlwMeasure a hb hu).symm

end TruncatedLogWeibull

/-! ### 4. Flexible Weibull distribution `FW(a, b)` -/

section FlexibleWeibull

/-- Cumulative distribution function of `FW(a, b)` (`a, b > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def fwCdf (a b t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (-Real.exp (a * t - b / t))
/-- Function-level unfolding of `fwCdf`. -/
theorem fwCdf_def (a b : ℝ) :
    fwCdf a b = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-Real.exp (a * t - b / t)) := by rfl
/-- Pointwise evaluation of `fwCdf`. -/
@[simp] theorem fwCdf_apply (a b t : ℝ) :
    fwCdf a b t = if t ≤ 0 then 0 else 1 - Real.exp (-Real.exp (a * t - b / t)) := by rfl
/-- Borel probability measure of `FW(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def fwMeasure (a b : ℝ) : Measure ℝ := measureOfCdf (fwCdf a b)
/-- Definitional unfolding of `fwMeasure`. -/
theorem fwMeasure_def (a b : ℝ) : fwMeasure a b = measureOfCdf (fwCdf a b) := by rfl
/-- Closed-form quantile function of `FW(a, b)` (repaired quadratic-formula root). -/
@[nolint defsWithUnderscore]
noncomputable def fwQuantile (a b u : ℝ) : ℝ :=
  (Real.log (-Real.log (1 - u)) +
    √((Real.log (-Real.log (1 - u))) ^ 2 + 4 * a * b)) / (2 * a)
/-- Function-level unfolding of `fwQuantile`. -/
theorem fwQuantile_def (a b : ℝ) :
    fwQuantile a b = fun u ↦ (Real.log (-Real.log (1 - u)) +
      √((Real.log (-Real.log (1 - u))) ^ 2 + 4 * a * b)) / (2 * a) := by rfl
/-- Pointwise evaluation of `fwQuantile`. -/
@[simp] theorem fwQuantile_apply (a b u : ℝ) :
    fwQuantile a b u = (Real.log (-Real.log (1 - u)) +
      √((Real.log (-Real.log (1 - u))) ^ 2 + 4 * a * b)) / (2 * a) := by rfl

private lemma strictMonoOn_fwExpArg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (fun t : ℝ ↦ a * t - b / t) (Ioi 0) := fun _ hx _ _ hxy ↦
  sub_lt_sub (mul_lt_mul_of_pos_left hxy ha) (div_lt_div_of_pos_left hb hx hxy)

private lemma tendsto_fwSurv_nhdsGT_zero {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ Real.exp (-Real.exp (a * t - b / t))) (𝓝[>] 0) (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ ↦ b / t) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hb
  have hlin : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul a).mono_left
      nhdsWithin_le_nhds
  refine tendsto_exp_neg_exp_atBot ?_
  simpa [sub_eq_add_neg] using hlin.add_atBot (tendsto_neg_atTop_atBot.comp hinv)

private lemma tendsto_fwSurv_atTop {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-Real.exp (a * t - b / t))) atTop (𝓝 0) :=
  tendsto_exp_neg_exp_atTop (by simpa [sub_eq_add_neg] using
    (tendsto_id.const_mul_atTop ha).atTop_add (tendsto_const_nhds.div_atTop tendsto_id).neg)

private lemma continuousOn_fwSurv (a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (-Real.exp (a * t - b / t))) (Ioi 0) := fun _ ht ↦
  ContinuousAt.continuousWithinAt (by fun_prop (disch := exact ne_of_gt ht))

/-- Continuity of `fwCdf a b` for `0 < b`. -/
theorem continuous_fwCdf {a b : ℝ} (hb : 0 < b) : Continuous (fwCdf a b) := by
  simpa [fwCdf_def] using
    continuous_piecewise_Ioi_zero (continuousOn_fwSurv a b) (tendsto_fwSurv_nhdsGT_zero hb)
/-- `fwCdf a b` is a cumulative distribution function for `0 < a`, `0 < b`. -/
theorem isCdf_fwCdf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsCdf (fwCdf a b) := by
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.exp (-Real.exp (a * t - b / t))) (Ioi 0) :=
    fun _ hx _ hy hxy ↦ Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr
      ((strictMonoOn_fwExpArg ha hb).monotoneOn hx hy hxy)))
  simpa [fwCdf_def] using isCdf_piecewise_Ioi_zero hanti (continuousOn_fwSurv a b)
    (tendsto_fwSurv_nhdsGT_zero hb) (tendsto_fwSurv_atTop ha)
/-- `fwMeasure a b` is a probability measure for `0 < a`, `0 < b`. -/
theorem isProbabilityMeasure_fwMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (fwMeasure a b) :=
  fwMeasure_def a b ▸ isProbabilityMeasure_measureOfCdf (isCdf_fwCdf ha hb)
/-- `fwMeasure a b` is atomless (`NullSingletonClass`) for `0 < a`, `0 < b`. -/
theorem nullSingletonClass_fwMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    NullSingletonClass (fwMeasure a b) :=
  fwMeasure_def a b ▸ nullSingletonClass_measureOfCdf (isCdf_fwCdf ha hb) (continuous_fwCdf hb)
/-- Exact cumulative distribution function of `fwMeasure a b`. -/
@[simp] theorem cdf_fwMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    cdf (fwMeasure a b) t = if t ≤ 0 then 0 else 1 - Real.exp (-Real.exp (a * t - b / t)) := by
  rw [fwMeasure_def, cdf_measureOfCdf (isCdf_fwCdf ha hb), fwCdf_apply]
/-- Exact survival function of `fwMeasure a b`. -/
@[simp] theorem survivalFun_fwMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    survivalFun (fwMeasure a b) t =
      if t ≤ 0 then 1 else Real.exp (-Real.exp (a * t - b / t)) := by
  rw [survivalFun_def, cdf_fwMeasure ha hb]; split_ifs <;> ring
/-- Exact quantile formula for `fwMeasure a b` on `Ioo 0 1`. -/
theorem quantile_fwMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (fwMeasure a b).quantile u = fwQuantile a b u := by
  have hmono : StrictMonoOn (fwCdf a b) (Ioi 0) :=
    fwCdf_def a b ▸ strictMonoOn_ite_zero fun _ hx _ hy hxy ↦
      sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr
        (strictMonoOn_fwExpArg ha hb hx hy hxy)))) 1
  let y := Real.log (-Real.log (1 - u))
  let q := fwQuantile a b u
  have hsqrt_gt : |y| < √(y ^ 2 + 4 * a * b) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) (by linarith [mul_pos ha hb])
  have hq_pos : 0 < q := div_pos (by linarith [neg_abs_le y]) (by linarith)
  have hquad : a * q - b / q = y := by
    have hqdef : 2 * a * q - y = √(y ^ 2 + 4 * a * b) := by
      dsimp [q]; rw [fwQuantile_apply]; field_simp [ha.ne']; ring
    have hpoly : 4 * a * (a * q ^ 2 - y * q - b) = 0 := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ y ^ 2 + 4 * a * b), congrArg (· ^ 2) hqdef]
    have hq0 : a * q ^ 2 - y * q - b = 0 := (mul_eq_zero.mp hpoly).resolve_left (by linarith)
    field_simp [hq_pos.ne']; linarith
  have hneglog : 0 < -Real.log (1 - u) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hu.2) (by linarith [hu.1]))
  have hFq : fwCdf a b q = u := by
    rw [fwCdf_apply, ite_eq_right (not_le.mpr hq_pos), hquad]
    dsimp [y]; rw [Real.exp_log hneglog, neg_neg, Real.exp_log (sub_pos.mpr hu.2)]; ring
  exact fwMeasure_def a b ▸ quantile_measureOfCdf_eq (isCdf_fwCdf ha hb) hmono
    (fun x hx ↦ mem_Ioi_of_ite_zero (fwCdf_apply a b x ▸ hx)) hu hFq
/-- Measurability of `fwQuantile a b`. -/
theorem measurable_fwQuantile (a b : ℝ) : Measurable (fwQuantile a b) := by
  rw [fwQuantile_def]
  have hlog := measurable_log_one_sub.neg.log
  exact (hlog.add ((hlog.pow_const 2).add_const (4 * a * b)).sqrt).div_const (2 * a)
/-- Inverse-transform simulation for `FW(a, b)`. -/
theorem measurePreserving_fwQuantile {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    MeasurePreserving (fwQuantile a b) (volume.restrict (Ioo (0 : ℝ) 1)) (fwMeasure a b) :=
  let _ := isProbabilityMeasure_fwMeasure ha hb
  measurePreserving_of_eqOn_quantile (measurable_fwQuantile a b)
    fun _ hu ↦ (quantile_fwMeasure ha hb hu).symm

end FlexibleWeibull

/-! ### 5. Pham's Weibull distribution `P(a, b)` -/

section PhamWeibull

/-- Cumulative distribution function of Pham's Weibull `P(a, b)` (`1 < a`, `0 < b`). -/
@[nolint defsWithUnderscore]
noncomputable def phamCdf (a b t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (1 - a ^ (t ^ b))
/-- Function-level unfolding of `phamCdf`. -/
theorem phamCdf_def (a b : ℝ) :
    phamCdf a b = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (1 - a ^ (t ^ b)) := by rfl
/-- Pointwise evaluation of `phamCdf`. -/
@[simp] theorem phamCdf_apply (a b t : ℝ) :
    phamCdf a b t = if t ≤ 0 then 0 else 1 - Real.exp (1 - a ^ (t ^ b)) := by rfl
/-- Borel probability measure of `P(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def phamMeasure (a b : ℝ) : Measure ℝ := measureOfCdf (phamCdf a b)
/-- Definitional unfolding of `phamMeasure`. -/
theorem phamMeasure_def (a b : ℝ) : phamMeasure a b = measureOfCdf (phamCdf a b) := by rfl
/-- Closed-form quantile function of `P(a, b)`. -/
@[nolint defsWithUnderscore]
noncomputable def phamQuantile (a b u : ℝ) : ℝ :=
  (Real.log (1 - Real.log (1 - u)) / Real.log a) ^ (1 / b)
/-- Function-level unfolding of `phamQuantile`. -/
theorem phamQuantile_def (a b : ℝ) :
    phamQuantile a b = fun u ↦ (Real.log (1 - Real.log (1 - u)) / Real.log a) ^ (1 / b) := by rfl
/-- Pointwise evaluation of `phamQuantile`. -/
@[simp] theorem phamQuantile_apply (a b u : ℝ) :
    phamQuantile a b u = (Real.log (1 - Real.log (1 - u)) / Real.log a) ^ (1 / b) := by rfl

private lemma strictMonoOn_phamH {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    StrictMonoOn (fun t : ℝ ↦ a ^ (t ^ b) - 1) (Ici 0) := fun _ hx _ _ hxy ↦
  sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt ha (Real.rpow_lt_rpow hx hxy hb)) 1

private lemma continuous_phamH {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    Continuous (fun t : ℝ ↦ a ^ (t ^ b) - 1) :=
  (continuous_const.rpow (Real.continuous_rpow_const hb.le)
    fun _ ↦ Or.inl (zero_lt_one.trans ha).ne').sub continuous_const

/-- Continuity of `phamCdf a b` for `1 < a`, `0 < b`. -/
theorem continuous_phamCdf {a b : ℝ} (ha : 1 < a) (hb : 0 < b) : Continuous (phamCdf a b) := by
  rw [show phamCdf a b = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-(a ^ (t ^ b) - 1)) from
    funext fun t ↦ by simp [phamCdf_apply]]
  exact continuous_exp_neg_Ici (H := fun t ↦ a ^ (t ^ b) - 1)
    (by simp [zero_rpow hb.ne']) (continuous_phamH ha hb).continuousOn
/-- `phamCdf a b` is a cumulative distribution function for `1 < a`, `0 < b`. -/
theorem isCdf_phamCdf {a b : ℝ} (ha : 1 < a) (hb : 0 < b) : IsCdf (phamCdf a b) := by
  rw [show phamCdf a b = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-(a ^ (t ^ b) - 1)) from
    funext fun t ↦ by simp [phamCdf_apply]]
  have h1 : Tendsto (fun r : ℝ ↦ a ^ r) atTop atTop := by
    rw [show (fun r : ℝ ↦ a ^ r) = fun r ↦ Real.exp (Real.log a * r) from
      funext (Real.rpow_def_of_pos (zero_lt_one.trans ha))]
    exact tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (Real.log_pos ha))
  exact isCdf_exp_neg_Ici (by simp [zero_rpow hb.ne']) (strictMonoOn_phamH ha hb).monotoneOn
    (continuous_phamH ha hb).continuousOn ((h1.comp (tendsto_rpow_atTop hb)).atTop_add
      tendsto_const_nhds)
/-- `phamMeasure a b` is a probability measure for `1 < a`, `0 < b`. -/
theorem isProbabilityMeasure_phamMeasure {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    IsProbabilityMeasure (phamMeasure a b) :=
  phamMeasure_def a b ▸ isProbabilityMeasure_measureOfCdf (isCdf_phamCdf ha hb)
/-- `phamMeasure a b` is atomless (`NullSingletonClass`) for `1 < a`, `0 < b`. -/
theorem nullSingletonClass_phamMeasure {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    NullSingletonClass (phamMeasure a b) :=
  phamMeasure_def a b ▸
    nullSingletonClass_measureOfCdf (isCdf_phamCdf ha hb) (continuous_phamCdf ha hb)
/-- Exact cumulative distribution function of `phamMeasure a b`. -/
@[simp] theorem cdf_phamMeasure {a b : ℝ} (ha : 1 < a) (hb : 0 < b) (t : ℝ) :
    cdf (phamMeasure a b) t = if t ≤ 0 then 0 else 1 - Real.exp (1 - a ^ (t ^ b)) := by
  rw [phamMeasure_def, cdf_measureOfCdf (isCdf_phamCdf ha hb), phamCdf_apply]
/-- Exact survival function of `phamMeasure a b`. -/
@[simp] theorem survivalFun_phamMeasure {a b : ℝ} (ha : 1 < a) (hb : 0 < b) (t : ℝ) :
    survivalFun (phamMeasure a b) t = if t ≤ 0 then 1 else Real.exp (1 - a ^ (t ^ b)) := by
  rw [survivalFun_def, cdf_phamMeasure ha hb]; split_ifs <;> ring
/-- Exact quantile formula for `phamMeasure a b` on `Ioo 0 1`. -/
theorem quantile_phamMeasure {a b : ℝ} (ha : 1 < a) (hb : 0 < b) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (phamMeasure a b).quantile u = phamQuantile a b u := by
  have hmono : StrictMonoOn (phamCdf a b) (Ioi 0) :=
    phamCdf_def a b ▸ strictMonoOn_ite_zero fun _ hx _ hy hxy ↦
      sub_lt_sub_left (Real.exp_lt_exp.mpr
        (by linarith [strictMonoOn_phamH ha hb hx.le hy.le hxy])) 1
  have h1sub_gt : 1 < 1 - Real.log (1 - u) := by
    linarith [Real.log_neg (sub_pos.mpr hu.2) (by linarith [hu.1])]
  have hratio_pos : 0 < Real.log (1 - Real.log (1 - u)) / Real.log a :=
    div_pos (Real.log_pos h1sub_gt) (Real.log_pos ha)
  have hq_pos : 0 < phamQuantile a b u := by
    rw [phamQuantile_apply]; exact rpow_pos_of_pos hratio_pos _
  have hqb : (phamQuantile a b u) ^ b = Real.log (1 - Real.log (1 - u)) / Real.log a :=
    phamQuantile_apply a b u ▸ rpow_inv_rpow_of_nonneg hratio_pos.le hb
  have hFq : phamCdf a b (phamQuantile a b u) = u := by
    have haqb : a ^ ((phamQuantile a b u) ^ b) = 1 - Real.log (1 - u) := by
      rw [hqb, Real.rpow_def_of_pos (zero_lt_one.trans ha),
        mul_div_cancel₀ _ (Real.log_pos ha).ne', Real.exp_log (zero_lt_one.trans h1sub_gt)]
    rw [phamCdf_apply, ite_eq_right (not_le.mpr hq_pos), haqb,
      show 1 - (1 - Real.log (1 - u)) = Real.log (1 - u) by ring, Real.exp_log (sub_pos.mpr hu.2)]
    ring
  exact phamMeasure_def a b ▸ quantile_measureOfCdf_eq (isCdf_phamCdf ha hb) hmono
    (fun x hx ↦ mem_Ioi_of_ite_zero (phamCdf_apply a b x ▸ hx)) hu hFq
/-- Measurability of `phamQuantile a b`. -/
theorem measurable_phamQuantile (a b : ℝ) : Measurable (phamQuantile a b) := by
  rw [phamQuantile_def]
  exact (measurable_rpow_const_real _).comp
    (((measurable_const.sub measurable_log_one_sub).log).div_const (Real.log a))
/-- Inverse-transform simulation for `P(a, b)`. -/
theorem measurePreserving_phamQuantile {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    MeasurePreserving (phamQuantile a b) (volume.restrict (Ioo (0 : ℝ) 1)) (phamMeasure a b) :=
  let _ := isProbabilityMeasure_phamMeasure ha hb
  measurePreserving_of_eqOn_quantile (measurable_phamQuantile a b)
    fun _ hu ↦ (quantile_phamMeasure ha hb hu).symm

end PhamWeibull

/-! ### 6. Kies four-parameter Weibull distribution `KW_4(a, b, c, d)` -/

section KiesWeibull

/-- Cumulative distribution function of `KW_4(a, b, c, d)` (`0 ≤ a < b`, `c, d > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def kiesWeibullCdf (a b c d t : ℝ) : ℝ :=
  if t ≤ a then 0 else if t < b then 1 - Real.exp (-c * ((t - a) / (b - t)) ^ d) else 1
/-- Function-level unfolding of `kiesWeibullCdf`. -/
theorem kiesWeibullCdf_def (a b c d : ℝ) :
    kiesWeibullCdf a b c d = fun t ↦
      if t ≤ a then 0
      else if t < b then 1 - Real.exp (-c * ((t - a) / (b - t)) ^ d) else 1 := by rfl
/-- Pointwise evaluation of `kiesWeibullCdf`. -/
@[simp] theorem kiesWeibullCdf_apply (a b c d t : ℝ) :
    kiesWeibullCdf a b c d t =
      if t ≤ a then 0
      else if t < b then 1 - Real.exp (-c * ((t - a) / (b - t)) ^ d) else 1 := by rfl
/-- Borel probability measure of `KW_4(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def kiesWeibullMeasure (a b c d : ℝ) : Measure ℝ :=
  measureOfCdf (kiesWeibullCdf a b c d)
/-- Definitional unfolding of `kiesWeibullMeasure`. -/
theorem kiesWeibullMeasure_def (a b c d : ℝ) :
    kiesWeibullMeasure a b c d = measureOfCdf (kiesWeibullCdf a b c d) := by rfl
/-- Closed-form quantile function of `KW_4(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def kiesWeibullQuantile (a b c d u : ℝ) : ℝ :=
  ((b ^ d * Real.log (1 - u) / (-c)) ^ (1 / d) + a) /
    ((Real.log (1 - u) / (-c)) ^ (1 / d) + 1)
/-- Function-level unfolding of `kiesWeibullQuantile`. -/
theorem kiesWeibullQuantile_def (a b c d : ℝ) :
    kiesWeibullQuantile a b c d = fun u ↦
      ((b ^ d * Real.log (1 - u) / (-c)) ^ (1 / d) + a) /
        ((Real.log (1 - u) / (-c)) ^ (1 / d) + 1) := by rfl
/-- Pointwise evaluation of `kiesWeibullQuantile`. -/
@[simp] theorem kiesWeibullQuantile_apply (a b c d u : ℝ) :
    kiesWeibullQuantile a b c d u =
      ((b ^ d * Real.log (1 - u) / (-c)) ^ (1 / d) + a) /
        ((Real.log (1 - u) / (-c)) ^ (1 / d) + 1) := by rfl

private lemma strictMonoOn_kiesRatio (a b : ℝ) :
    StrictMonoOn (fun t : ℝ ↦ (t - a) / (b - t)) (Ioo a b) := fun _ hx _ hy hxy ↦
  (div_lt_div_of_pos_right (sub_lt_sub_right hxy a) (sub_pos.mpr hx.2)).trans
    (div_lt_div_of_pos_left (sub_pos.mpr hy.1) (sub_pos.mpr hy.2) (sub_lt_sub_left hxy b))

private lemma continuousOn_kiesSurv {a b c d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun t : ℝ ↦ Real.exp (-c * ((t - a) / (b - t)) ^ d)) (Ioo a b) := by
  refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
  refine ContinuousOn.rpow_const ?_ fun _ _ ↦ Or.inr hd.le
  exact (continuousOn_id.sub continuousOn_const).div (continuousOn_const.sub continuousOn_id)
    fun _ ht ↦ (sub_pos.mpr ht.2).ne'

private lemma tendsto_kiesSurv_nhdsGT {a b c d : ℝ} (hab : a < b) (hd : 0 < d) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * ((t - a) / (b - t)) ^ d)) (𝓝[>] a) (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ t - a) (𝓝[>] a) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).sub_const a).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ ↦ b - t) (𝓝[>] a) (𝓝 (b - a)) :=
    ((tendsto_id : Tendsto id (𝓝 a) (𝓝 a)).const_sub b).mono_left nhdsWithin_le_nhds
  have hratio : Tendsto (fun t : ℝ ↦ (t - a) / (b - t)) (𝓝[>] a) (𝓝 0) := by
    have h := h1.div h2 (sub_pos.mpr hab).ne'
    rw [zero_div] at h; exact h.congr fun _ ↦ rfl
  have hrpow : Tendsto (fun t : ℝ ↦ ((t - a) / (b - t)) ^ d) (𝓝[>] a) (𝓝 0) := by
    have h0 := ((Real.continuous_rpow_const hd.le).tendsto 0).comp hratio
    rw [Real.zero_rpow hd.ne'] at h0; exact h0.congr fun _ ↦ rfl
  have hmul : Tendsto (fun t : ℝ ↦ -c * ((t - a) / (b - t)) ^ d) (𝓝[>] a) (𝓝 0) := by
    simpa using hrpow.const_mul (-c)
  have hexp := (Real.continuous_exp.tendsto 0).comp hmul
  rw [Real.exp_zero] at hexp; exact hexp.congr fun _ ↦ rfl

private lemma tendsto_kiesSurv_nhdsLT {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * ((t - a) / (b - t)) ^ d)) (𝓝[<] b) (𝓝 0) := by
  have hsub_lim : Tendsto (fun t : ℝ ↦ b - t) (𝓝[<] b) (𝓝 0) := by
    simpa using
      ((tendsto_id : Tendsto id (𝓝 b) (𝓝 b)).const_sub b).mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun t : ℝ ↦ b - t) (𝓝[<] b) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hsub_lim, eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.mpr ht⟩
  have hratio : Tendsto (fun t : ℝ ↦ (t - a) / (b - t)) (𝓝[<] b) atTop := by
    have htop : Tendsto (fun t : ℝ ↦ (b - a) * (b - t)⁻¹ - 1) (𝓝[<] b) atTop := by
      simpa [sub_eq_add_neg] using
        ((tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (sub_pos.mpr hab)).atTop_add
          tendsto_const_nhds
    refine htop.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    have hbt : b - t ≠ 0 := (sub_pos.mpr ht.2).ne'
    field_simp [hbt]; ring
  have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (((tendsto_rpow_atTop hd).comp hratio).const_mul_atTop hc))
  exact h.congr fun _ ↦ by simp only [Function.comp_apply, neg_mul]

/-- Continuity of `kiesWeibullCdf a b c d` for `a < b`, `0 < c`, `0 < d`. -/
theorem continuous_kiesWeibullCdf {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d) :
    Continuous (kiesWeibullCdf a b c d) := by
  simpa [kiesWeibullCdf_def] using continuous_piecewise_Ioo hab (continuousOn_kiesSurv hd)
    (tendsto_kiesSurv_nhdsGT hab hd) (tendsto_kiesSurv_nhdsLT hab hc hd)
/-- `kiesWeibullCdf a b c d` is a cumulative distribution function. -/
theorem isCdf_kiesWeibullCdf {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d) :
    IsCdf (kiesWeibullCdf a b c d) := by
  have hanti : AntitoneOn (fun t : ℝ ↦ Real.exp (-c * ((t - a) / (b - t)) ^ d)) (Ioo a b) :=
    fun x hx y hy hxy ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le))
        ((strictMonoOn_kiesRatio a b).monotoneOn hx hy hxy) hd.le)
      (neg_nonpos.mpr hc.le))
  simpa [kiesWeibullCdf_def] using isCdf_piecewise_Ioo hab hanti (continuousOn_kiesSurv hd)
    (tendsto_kiesSurv_nhdsGT hab hd) (tendsto_kiesSurv_nhdsLT hab hc hd)
/-- `kiesWeibullMeasure a b c d` is a probability measure for `a < b`, `0 < c`, `0 < d`. -/
theorem isProbabilityMeasure_kiesWeibullMeasure {a b c d : ℝ} (hab : a < b) (hc : 0 < c)
    (hd : 0 < d) : IsProbabilityMeasure (kiesWeibullMeasure a b c d) :=
  kiesWeibullMeasure_def a b c d ▸ isProbabilityMeasure_measureOfCdf
    (isCdf_kiesWeibullCdf hab hc hd)
/-- `kiesWeibullMeasure a b c d` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_kiesWeibullMeasure {a b c d : ℝ} (hab : a < b) (hc : 0 < c)
    (hd : 0 < d) : NullSingletonClass (kiesWeibullMeasure a b c d) :=
  kiesWeibullMeasure_def a b c d ▸ nullSingletonClass_measureOfCdf
    (isCdf_kiesWeibullCdf hab hc hd) (continuous_kiesWeibullCdf hab hc hd)
/-- Exact cumulative distribution function of `kiesWeibullMeasure a b c d`. -/
@[simp] theorem cdf_kiesWeibullMeasure {a b c d : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (t : ℝ) : cdf (kiesWeibullMeasure a b c d) t =
      if t ≤ a then 0 else if t < b then 1 - Real.exp (-c * ((t - a) / (b - t)) ^ d) else 1 := by
  rw [kiesWeibullMeasure_def, cdf_measureOfCdf (isCdf_kiesWeibullCdf hab hc hd),
    kiesWeibullCdf_apply]
/-- Exact survival function of `kiesWeibullMeasure a b c d`. -/
@[simp] theorem survivalFun_kiesWeibullMeasure {a b c d : ℝ} (hab : a < b) (hc : 0 < c)
    (hd : 0 < d) (t : ℝ) : survivalFun (kiesWeibullMeasure a b c d) t =
      if t ≤ a then 1 else if t < b then Real.exp (-c * ((t - a) / (b - t)) ^ d) else 0 := by
  rw [survivalFun_def, cdf_kiesWeibullMeasure hab hc hd]; split_ifs <;> ring
/-- Exact quantile formula for `kiesWeibullMeasure a b c d` on `Ioo 0 1`. -/
theorem quantile_kiesWeibullMeasure {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hc : 0 < c)
    (hd : 0 < d) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (kiesWeibullMeasure a b c d).quantile u = kiesWeibullQuantile a b c d u := by
  have hb_pos : 0 < b := ha.trans_lt hab
  have hmono : StrictMonoOn (kiesWeibullCdf a b c d) (Ioo a b) := fun x hx y hy hxy ↦ by
    simp only [kiesWeibullCdf_apply, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2,
      ite_eq_right (not_le.mpr hy.1), ite_eq_left hy.2]
    have hr := Real.rpow_lt_rpow (div_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hx.2.le))
      (strictMonoOn_kiesRatio a b hx hy hxy) hd
    exact sub_lt_sub_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hr (neg_lt_zero.mpr hc))) 1
  have hs : ∀ x : ℝ, kiesWeibullCdf a b c d x ∈ Ioo 0 1 → x ∈ Ioo a b := fun x hx ↦ by
    by_contra hxmem
    by_cases hxa : x ≤ a
    · simp [kiesWeibullCdf_apply, hxa] at hx
    · simp [kiesWeibullCdf_apply, hxa,
        show ¬ x < b from fun h ↦ hxmem ⟨not_le.mp hxa, h⟩] at hx
  let r := Real.log (1 - u) / (-c)
  have hr_pos : 0 < r := div_pos_of_neg_of_neg
    (Real.log_neg (sub_pos.mpr hu.2) (by linarith [hu.1])) (neg_lt_zero.mpr hc)
  let z := r ^ (1 / d)
  have hz_pos : 0 < z := rpow_pos_of_pos hr_pos _
  have hnum_eq : (b ^ d * Real.log (1 - u) / (-c)) ^ (1 / d) = b * z := by
    rw [mul_div_assoc, mul_rpow (rpow_nonneg hb_pos.le d) hr_pos.le,
      rpow_rpow_inv_of_nonneg hb_pos.le hd]
  let q := kiesWeibullQuantile a b c d u
  have hq_eq : q = (b * z + a) / (z + 1) := by dsimp [q]; rw [kiesWeibullQuantile_apply, hnum_eq]
  have hqa : a < q := by
    rw [hq_eq, lt_div_iff₀ (by linarith)]; nlinarith [sub_pos.mpr hab, hz_pos]
  have hqb : q < b := by rw [hq_eq, div_lt_iff₀ (by linarith)]; nlinarith [sub_pos.mpr hab]
  have hz1 : z + 1 ≠ 0 := by linarith
  have hratio : (q - a) / (b - q) = z := by
    rw [show q - a = (b - a) * z / (z + 1) from by rw [hq_eq]; field_simp [hz1]; ring,
      show b - q = (b - a) / (z + 1) from by rw [hq_eq]; field_simp [hz1]; ring]
    field_simp [hz1, (sub_pos.mpr hab).ne']
  have hFq : kiesWeibullCdf a b c d q = u := by
    rw [kiesWeibullCdf_apply, ite_eq_right (not_le.mpr hqa), ite_eq_left hqb, hratio,
      show z ^ d = r from rpow_inv_rpow_of_nonneg hr_pos.le hd,
      show -c * r = Real.log (1 - u) from by dsimp [r]; field_simp [hc.ne'],
      Real.exp_log (sub_pos.mpr hu.2)]
    ring
  exact kiesWeibullMeasure_def a b c d ▸
    quantile_measureOfCdf_eq (isCdf_kiesWeibullCdf hab hc hd) hmono hs hu hFq
/-- Measurability of `kiesWeibullQuantile a b c d`. -/
theorem measurable_kiesWeibullQuantile (a b c d : ℝ) :
    Measurable (kiesWeibullQuantile a b c d) := by
  rw [kiesWeibullQuantile_def]
  exact (((measurable_rpow_const_real _).comp
    ((measurable_log_one_sub.const_mul (b ^ d)).div_const (-c))).add_const a).div
    (((measurable_rpow_const_real _).comp (measurable_log_one_sub.div_const (-c))).add_const 1)
/-- Inverse-transform simulation for `KW_4(a, b, c, d)`. -/
theorem measurePreserving_kiesWeibullQuantile {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 0 < c) (hd : 0 < d) :
    MeasurePreserving (kiesWeibullQuantile a b c d) (volume.restrict (Ioo (0 : ℝ) 1))
      (kiesWeibullMeasure a b c d) :=
  let _ := isProbabilityMeasure_kiesWeibullMeasure hab hc hd
  measurePreserving_of_eqOn_quantile (measurable_kiesWeibullQuantile a b c d)
    fun _ hu ↦ (quantile_kiesWeibullMeasure ha hab hc hd hu).symm

end KiesWeibull

/-! ### 7. Exponentiated Kumaraswamy Weibull distribution `EKumW(a, b, c, d, e)` -/

section ExponentiatedKumaraswamyWeibull

/-- Cumulative distribution function of `EKumW(a, b, c, d, e)` (`a, b, c, d, e > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def ekumwCdf (a b c d e t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (1 - (1 - (1 - Real.exp (-d * t ^ e)) ^ a) ^ b) ^ c
/-- Function-level unfolding of `ekumwCdf`. -/
theorem ekumwCdf_def (a b c d e : ℝ) : ekumwCdf a b c d e =
    fun t ↦ if t ≤ 0 then 0 else (1 - (1 - (1 - Real.exp (-d * t ^ e)) ^ a) ^ b) ^ c := by rfl
/-- Pointwise evaluation of `ekumwCdf`. -/
@[simp] theorem ekumwCdf_apply (a b c d e t : ℝ) : ekumwCdf a b c d e t =
    if t ≤ 0 then 0 else (1 - (1 - (1 - Real.exp (-d * t ^ e)) ^ a) ^ b) ^ c := by rfl
/-- Borel probability measure of `EKumW(a, b, c, d, e)`. -/
@[nolint defsWithUnderscore]
noncomputable def ekumwMeasure (a b c d e : ℝ) : Measure ℝ := measureOfCdf (ekumwCdf a b c d e)
/-- Definitional unfolding of `ekumwMeasure`. -/
theorem ekumwMeasure_def (a b c d e : ℝ) :
    ekumwMeasure a b c d e = measureOfCdf (ekumwCdf a b c d e) := by rfl
/-- Closed-form quantile function of `EKumW(a, b, c, d, e)` (repaired `u ^ (1 / c)` formula). -/
@[nolint defsWithUnderscore]
noncomputable def ekumwQuantile (a b c d e u : ℝ) : ℝ :=
  (-Real.log (1 - (1 - (1 - u ^ (1 / c)) ^ (1 / b)) ^ (1 / a)) / d) ^ (1 / e)
/-- Function-level unfolding of `ekumwQuantile`. -/
theorem ekumwQuantile_def (a b c d e : ℝ) : ekumwQuantile a b c d e =
    fun u ↦ (-Real.log (1 - (1 - (1 - u ^ (1 / c)) ^ (1 / b)) ^ (1 / a)) / d) ^ (1 / e) := by rfl
/-- Pointwise evaluation of `ekumwQuantile`. -/
@[simp] theorem ekumwQuantile_apply (a b c d e u : ℝ) : ekumwQuantile a b c d e u =
    (-Real.log (1 - (1 - (1 - u ^ (1 / c)) ^ (1 / b)) ^ (1 / a)) / d) ^ (1 / e) := by rfl
/-- Composition representation of `ekumwCdf` via `kumaraswamyMeasure` and `weibullMeasure`. -/
theorem ekumwCdf_eq_kumaraswamy_comp_weibull {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (t : ℝ) :
    ekumwCdf a b c d e t =
      (cdf (TauCeti.Probability.kumaraswamyMeasure a b)
        (cdf (TauCeti.Probability.weibullMeasure e (d ^ (-(1 / e)))) t)) ^ c := by
  rw [ekumwCdf_apply, TauCeti.Probability.cdf_weibullMeasure_eq he (rpow_pos_of_pos hd _)]
  by_cases ht : t ≤ 0
  · simp [ht, TauCeti.Probability.cdf_kumaraswamyMeasure_of_nonpos ha hb le_rfl,
      Real.zero_rpow hc.ne']
  · simp only [ite_eq_right ht]
    have ht_pos : 0 < t := lt_of_not_ge ht
    have hpow : (t / d ^ (-(1 / e))) ^ e = d * t ^ e := by
      rw [div_eq_mul_inv, ← rpow_neg hd.le, neg_neg, mul_rpow ht_pos.le (rpow_nonneg hd.le _),
        rpow_inv_rpow_of_nonneg hd.le he, mul_comm]
    have hexp_lt : Real.exp (-d * t ^ e) < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (rpow_pos_of_pos ht_pos _))
    rw [show -(t / d ^ (-(1 / e))) ^ e = -d * t ^ e by linarith [hpow],
      TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb
        ⟨by linarith, by linarith [Real.exp_pos (-d * t ^ e)]⟩]

private lemma isCdf_kumaraswamy_comp_weibull {a b d e : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCdf (fun t ↦ cdf (TauCeti.Probability.kumaraswamyMeasure a b)
      (cdf (TauCeti.Probability.weibullMeasure e (d ^ (-(1 / e)))) t)) :=
  (isCdf_cdf _).comp_isDistortionFun
    ⟨(TauCeti.Probability.continuous_cdf_kumaraswamyMeasure ha hb).continuousOn,
      (monotone_cdf _).monotoneOn _,
      TauCeti.Probability.cdf_kumaraswamyMeasure_of_nonpos ha hb le_rfl,
      TauCeti.Probability.cdf_kumaraswamyMeasure_of_one_le le_rfl⟩

/-- `ekumwCdf a b c d e` is a cumulative distribution function for `a, b, c, d, e > 0`. -/
theorem isCdf_ekumwCdf {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) : IsCdf (ekumwCdf a b c d e) := by
  rw [show ekumwCdf a b c d e = fun t ↦ (cdf (TauCeti.Probability.kumaraswamyMeasure a b)
      (cdf (TauCeti.Probability.weibullMeasure e (d ^ (-(1 / e)))) t)) ^ c from
    funext (ekumwCdf_eq_kumaraswamy_comp_weibull ha hb hc hd he)]
  exact (isCdf_kumaraswamy_comp_weibull ha hb).comp_isDistortionFun (isDistortionFun_rpow hc)
/-- Continuity of `ekumwCdf a b c d e` for `a, b, c, d, e > 0`. -/
theorem continuous_ekumwCdf {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) : Continuous (ekumwCdf a b c d e) := by
  have hcw : Continuous (cdf (TauCeti.Probability.weibullMeasure e (d ^ (-(1 / e))))) :=
    (show cdf (TauCeti.Probability.weibullMeasure e (d ^ (-(1 / e)))) = w2Cdf d e from
      funext fun t ↦ (w2Cdf_eq_cdf_weibullMeasure hd he t).symm) ▸ continuous_w2Cdf d he
  rw [show ekumwCdf a b c d e = fun t ↦ (cdf (TauCeti.Probability.kumaraswamyMeasure a b)
      (cdf (TauCeti.Probability.weibullMeasure e (d ^ (-(1 / e)))) t)) ^ c from
    funext (ekumwCdf_eq_kumaraswamy_comp_weibull ha hb hc hd he)]
  exact (Real.continuous_rpow_const hc.le).comp
    ((TauCeti.Probability.continuous_cdf_kumaraswamyMeasure ha hb).comp hcw)
/-- Identification of `ekumwMeasure` via `ProbabilityTheory.propRevHazardMeasure`. -/
theorem ekumwMeasure_eq_propRevHazard {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) :
    ekumwMeasure a b c d e =
      propRevHazardMeasure (measureOfCdf (fun t ↦ cdf (TauCeti.Probability.kumaraswamyMeasure a b)
        (cdf (TauCeti.Probability.weibullMeasure e (d ^ (-(1 / e)))) t))) c := by
  have hbase := isCdf_kumaraswamy_comp_weibull (d := d) (e := e) ha hb
  have hF := isCdf_ekumwCdf ha hb hc hd he
  let _ := isProbabilityMeasure_measureOfCdf hbase
  let _ := isProbabilityMeasure_measureOfCdf hF
  let _ := isProbabilityMeasure_propRevHazardMeasure
    (μ := measureOfCdf (fun t ↦ cdf (TauCeti.Probability.kumaraswamyMeasure a b)
      (cdf (TauCeti.Probability.weibullMeasure e (d ^ (-(1 / e)))) t))) hc
  exact ekumwMeasure_def a b c d e ▸ (survivalFun_eq_iff _ _).mp fun t ↦ by
    rw [survivalFun_measureOfCdf hF, survivalFun_def, cdf_propRevHazardMeasure hc,
      cdf_measureOfCdf hbase, ekumwCdf_eq_kumaraswamy_comp_weibull ha hb hc hd he]
/-- `ekumwMeasure a b c d e` is a probability measure for `a, b, c, d, e > 0`. -/
theorem isProbabilityMeasure_ekumwMeasure {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) : IsProbabilityMeasure (ekumwMeasure a b c d e) :=
  ekumwMeasure_def a b c d e ▸ isProbabilityMeasure_measureOfCdf (isCdf_ekumwCdf ha hb hc hd he)
/-- `ekumwMeasure a b c d e` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_ekumwMeasure {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) : NullSingletonClass (ekumwMeasure a b c d e) :=
  ekumwMeasure_def a b c d e ▸ nullSingletonClass_measureOfCdf
    (isCdf_ekumwCdf ha hb hc hd he) (continuous_ekumwCdf ha hb hc hd he)
/-- Exact cumulative distribution function of `ekumwMeasure a b c d e`. -/
@[simp] theorem cdf_ekumwMeasure {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (t : ℝ) : cdf (ekumwMeasure a b c d e) t =
      if t ≤ 0 then 0 else (1 - (1 - (1 - Real.exp (-d * t ^ e)) ^ a) ^ b) ^ c := by
  rw [ekumwMeasure_def, cdf_measureOfCdf (isCdf_ekumwCdf ha hb hc hd he), ekumwCdf_apply]
/-- Exact survival function of `ekumwMeasure a b c d e`. -/
@[simp] theorem survivalFun_ekumwMeasure {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (t : ℝ) : survivalFun (ekumwMeasure a b c d e) t =
      if t ≤ 0 then 1 else 1 - (1 - (1 - (1 - Real.exp (-d * t ^ e)) ^ a) ^ b) ^ c := by
  rw [survivalFun_def, cdf_ekumwMeasure ha hb hc hd he]; split_ifs <;> ring

private lemma one_sub_rpow_strictAnti {x y r : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1)
    (hr : 0 < r) : 1 - y ^ r ∈ Ioo 0 1 ∧ 1 - y ^ r < 1 - x ^ r ∧ 1 - x ^ r < 1 :=
  ⟨one_sub_rpow_mem_Ioo ⟨hx.trans hxy, hy⟩ hr,
    sub_lt_sub_left (Real.rpow_lt_rpow hx.le hxy hr) 1, sub_lt_self 1 (rpow_pos_of_pos hx r)⟩

private lemma strictMonoOn_ekumwCdf {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) : StrictMonoOn (ekumwCdf a b c d e) (Ioi 0) :=
  ekumwCdf_def a b c d e ▸ strictMonoOn_ite_zero fun x (hx : 0 < x) y _ hxy ↦ by
    have hexp : Real.exp (-d * y ^ e) < Real.exp (-d * x ^ e) :=
      Real.exp_lt_exp.mpr (by nlinarith [Real.rpow_lt_rpow hx.le hxy he])
    have hx1 : Real.exp (-d * x ^ e) < 1 := Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hd) (rpow_pos_of_pos hx _))
    obtain ⟨ha_mem, ha_lt, ha_lt1⟩ := one_sub_rpow_strictAnti (sub_pos.mpr hx1)
      (sub_lt_sub_left hexp 1) (sub_lt_self 1 (Real.exp_pos _)) ha
    obtain ⟨hb_mem, hb_lt, _⟩ := one_sub_rpow_strictAnti ha_mem.1 ha_lt ha_lt1 hb
    exact Real.rpow_lt_rpow hb_mem.1.le hb_lt hc

/-- Exact quantile formula for `ekumwMeasure a b c d e` on `Ioo 0 1`. -/
theorem quantile_ekumwMeasure {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (ekumwMeasure a b c d e).quantile u = ekumwQuantile a b c d e u := by
  let p1 := 1 - u ^ (1 / c)
  have hp1 : p1 ∈ Ioo 0 1 := one_sub_rpow_mem_Ioo hu (one_div_pos.mpr hc)
  let p2 := 1 - p1 ^ (1 / b)
  have hp2 : p2 ∈ Ioo 0 1 := one_sub_rpow_mem_Ioo hp1 (one_div_pos.mpr hb)
  let p3 := 1 - p2 ^ (1 / a)
  have hp3 : p3 ∈ Ioo 0 1 := one_sub_rpow_mem_Ioo hp2 (one_div_pos.mpr ha)
  have harg_pos : 0 < -Real.log p3 / d := div_pos (neg_pos.mpr (Real.log_neg hp3.1 hp3.2)) hd
  let q := ekumwQuantile a b c d e u
  have hq_pos : 0 < q := by dsimp [q]; rw [ekumwQuantile_apply]; exact rpow_pos_of_pos harg_pos _
  have hqe : q ^ e = -Real.log p3 / d := by
    dsimp [q, ekumwQuantile, p3, p2, p1]; exact rpow_inv_rpow_of_nonneg harg_pos.le he
  have hFq : ekumwCdf a b c d e q = u := by
    rw [ekumwCdf_apply, ite_eq_right (not_le.mpr hq_pos), hqe,
      show -d * (-Real.log p3 / d) = Real.log p3 by field_simp [hd.ne'], Real.exp_log hp3.1]
    dsimp [p3, p2, p1]
    rw [sub_sub_cancel, rpow_inv_rpow_of_nonneg hp2.1.le ha,
      sub_sub_cancel, rpow_inv_rpow_of_nonneg hp1.1.le hb,
      sub_sub_cancel, rpow_inv_rpow_of_nonneg hu.1.le hc]
  exact ekumwMeasure_def a b c d e ▸ quantile_measureOfCdf_eq (isCdf_ekumwCdf ha hb hc hd he)
    (strictMonoOn_ekumwCdf ha hb hc hd he)
    (fun x hx ↦ mem_Ioi_of_ite_zero (ekumwCdf_apply a b c d e x ▸ hx)) hu hFq
/-- Measurability of `ekumwQuantile a b c d e`. -/
theorem measurable_ekumwQuantile (a b c d e : ℝ) : Measurable (ekumwQuantile a b c d e) := by
  rw [ekumwQuantile_def]
  let f1 : ℝ → ℝ := fun u ↦ (1 - u ^ (1 / c)) ^ (1 / b)
  have hf1 : Measurable f1 := (measurable_rpow_const_real _).comp
    (measurable_const.sub (measurable_rpow_const_real _))
  have hf2 : Measurable (fun u : ℝ ↦ 1 - (1 - f1 u) ^ (1 / a)) :=
    measurable_const.sub ((measurable_rpow_const_real _).comp (measurable_const.sub hf1))
  exact (measurable_rpow_const_real _).comp (((hf2.log).neg).div_const d)
/-- Inverse-transform simulation for `EKumW(a, b, c, d, e)`. -/
theorem measurePreserving_ekumwQuantile {a b c d e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    MeasurePreserving (ekumwQuantile a b c d e) (volume.restrict (Ioo (0 : ℝ) 1))
      (ekumwMeasure a b c d e) :=
  let _ := isProbabilityMeasure_ekumwMeasure ha hb hc hd he
  measurePreserving_of_eqOn_quantile (measurable_ekumwQuantile a b c d e)
    fun _ hu ↦ (quantile_ekumwMeasure ha hb hc hd he hu).symm

end ExponentiatedKumaraswamyWeibull

end Papers.arxiv_2503_19524
