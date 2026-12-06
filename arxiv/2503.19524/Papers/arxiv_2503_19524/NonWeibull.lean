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

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Probability.Distributions.GompertzMakeham
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2503_19524.QuantileFramework
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.LogLogistic.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Non-Weibull Lifetime Distributions and Lambert W Quantiles

Formalization of Section 4 (`main.tex` lines 1166--1312, Propositions 6--10) of
`arXiv:2503.19524v1` under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:
* `MLL(a, b, c)` (Prop 6), with `c = 0` bridge `mllMeasure_zero` to
  `TauCeti.Probability.logLogisticMeasure`;
* `GM(a, b, c)` (Prop 7), realized directly via `ProbabilityTheory.gompertzMakehamMeasure` and
  `ProbabilityTheory.expMeasure`, with `quantile_gompertzMakehamMeasure` and
  `measurePreserving_gmQuantile_gompertzMakehamMeasure`;
* `MPL(a, b, c, d)` (Prop 8);
* repaired `MPIV(a, b, c, d, μ)` (Prop 9), supported on `(μ, ∞)`;
* `MLN(a, b, c, d, μ)` (Prop 10), with `c = 0` bridge `mlnMeasure_zero` to
  `TauCeti.Probability.logNormalMeasure`.

## Formalization notes

* Propositions 6--10 write `\approx`, whereas `Real.lambertW` gives exact quantiles on `(0, 1)`.
* Lines 1171, 1196, 1236, and 1258 list `≥ 0` bounds that degenerate or divide by zero at
  boundaries; exact positivity hypotheses are enforced (`mllMeasure_zero` and
  `quantile_mllMeasure_zero` cover `c = 0`).
* `MPIV` (lines 1257--1280, Prop 9) states support `t ≥ 0` instead of `t > μ`, misprints `-β`
  for `-d` (line 1267), and omits the `c * b / a` scaling factor inside `W`.
* `MLN` (lines 1281--1311, Prop 10) omits outer parens around `(a * t) ^ b * exp (c * t)` in
  `\ln(...)` and writes `\int_0^t` for `\Phi` (line 1282), and `c x` for `c t` (line 1291).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_19524

/-! ### Helpers -/

private lemma measurable_lambertW : Measurable Real.lambertW := by
  have heq : Real.lambertW = (Ici (-Real.exp (-1))).piecewise Real.lambertW
      (fun _ ↦ Classical.choice (inferInstance : Nonempty ℝ)) := by
    ext x; by_cases hx : x ∈ Ici (-Real.exp (-1))
    · simp [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, Real.lambertW_def]
      refine Function.invFunOn_neg ?_; rintro ⟨w, _, hw⟩
      have hmul : -w * Real.exp w ≤ Real.exp (-1) :=
        (mul_le_mul_of_nonneg_right (show -w ≤ Real.exp (-w - 1) by
          linarith [Real.add_one_le_exp (-w - 1)]) (Real.exp_pos w).le).trans_eq
          (by rw [← Real.exp_add]; congr 1; ring)
      linarith [not_le.mp (by simpa using hx : ¬ -Real.exp (-1) ≤ x)]
  rw [heq]
  exact Real.continuousOn_lambertW.measurable_piecewise continuousOn_const measurableSet_Ici

private lemma measurable_powExpQuantile {g : ℝ → ℝ} (hg : Measurable g) (a b c : ℝ) :
    Measurable fun u ↦ (b / c) * Real.lambertW ((c / (a * b)) * (g u) ^ (1 / b)) :=
  measurable_const.mul (measurable_lambertW.comp (measurable_const.mul (hg.pow_const (1 / b))))

private lemma powExp_nonneg {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (a * t) ^ b * Real.exp (c * t) :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg ha ht) b) (Real.exp_pos _).le

private lemma quantile_piecewise_Ici {d : ℝ} {F S : ℝ → ℝ} (hF : IsCdf F)
    (hmono : StrictMonoOn F (Ici d)) (hFeq : ∀ t, F t = if t ≤ d then 0 else S t)
    {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : F q = u) : (measureOfCdf F).quantile u = q := by
  refine quantile_measureOfCdf_eq hF hmono (fun x hx ↦ ?_) hu hq
  by_contra h
  rw [hFeq x, ite_eq_left_iff.mpr fun h' ↦ absurd (not_le.mp h).le h'] at hx
  exact hx.1.false

private lemma strictMonoOn_piecewise_Ici {d : ℝ} {S₀ : ℝ → ℝ} (hSd : S₀ d = 1)
    (hanti : StrictAntiOn S₀ (Ici d)) :
    StrictMonoOn (fun t ↦ if t ≤ d then 0 else 1 - S₀ t) (Ici d) := by
  intro x hx y hy hxy
  have hS := hanti hx hy hxy; have hy' : ¬y ≤ d := not_le.mpr (hx.trans_lt hxy)
  rcases hx.eq_or_lt with rfl | hx'
  · rw [hSd] at hS; simp only [le_rfl, ↓reduceIte, hy']; linarith
  · simp only [not_le.mpr hx', ↓reduceIte, hy']; linarith

private lemma powExpSurv_strictAntiOn {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) :
    StrictAntiOn (fun t ↦ (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d)) (Ici 0) := by
  intro x hx y hy hxy; dsimp only
  have hx1 : 0 < 1 + (a * x) ^ b * Real.exp (c * x) := by linarith [powExp_nonneg ha.le b c hx]
  have hy1 : 0 < 1 + (a * y) ^ b * Real.exp (c * y) := by linarith [powExp_nonneg ha.le b c hy]
  have hpow := Real.rpow_lt_rpow (mul_nonneg ha.le hx) (mul_lt_mul_of_pos_left hxy ha) hb
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le hc)
  have hlt := lt_of_lt_of_le (mul_lt_mul_of_pos_right hpow (Real.exp_pos _))
    (mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (mul_nonneg ha.le hy) b))
  rw [Real.rpow_neg hx1.le, Real.rpow_neg hy1.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx1 d) (Real.rpow_lt_rpow hx1.le (by linarith) hd)

private lemma powExpSurv_continuousOn {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (d : ℝ) :
    ContinuousOn (fun t ↦ (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d)) (Ici 0) := by
  have hcont : Continuous fun t : ℝ ↦ (a * t) ^ b * Real.exp (c * t) :=
    ((Real.continuous_rpow_const hb.le).comp (continuous_const_mul a)).mul
      (Real.continuous_exp.comp (continuous_const_mul c))
  refine (continuous_const.add hcont).continuousOn.rpow_const fun t ht ↦ ?_
  dsimp only [Pi.add_apply]; exact Or.inl (by linarith [powExp_nonneg ha b c ht])

private lemma powExpCdf_isCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d) :
    IsCdf (fun t ↦ if t ≤ 0 then 0 else 1 - (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d)) := by
  have ht : Tendsto (fun t : ℝ ↦ (a * t) ^ b * Real.exp (c * t)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop hb).comp ((Filter.tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa using mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hc ht))
      (Real.rpow_nonneg (mul_nonneg ha.le ht) b)
  exact isCdf_piecewise_Ici (by simp [Real.zero_rpow hb.ne'])
    (powExpSurv_strictAntiOn ha hb hc hd).antitoneOn (powExpSurv_continuousOn ha.le hb d)
    ((tendsto_rpow_neg_atTop hd).comp (tendsto_atTop_add_const_left atTop 1 ht))

private lemma powExpCdf_continuous {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (d : ℝ) :
    Continuous (fun t ↦ if t ≤ 0 then 0 else 1 - (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d)) :=
  continuous_piecewise_Ici (by simp [Real.zero_rpow hb.ne']) (powExpSurv_continuousOn ha hb d)

private lemma powExpCdf_strictMonoOn {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) : StrictMonoOn (fun t ↦ if t ≤ 0 then 0 else
      1 - (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d)) (Ici 0) :=
  strictMonoOn_piecewise_Ici (by simp [Real.zero_rpow hb.ne'])
    (powExpSurv_strictAntiOn ha hb hc hd)

private lemma powExp_quantile_solve {a b c r q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (hq_def : q = (b / c) * Real.lambertW ((c / (a * b)) * r ^ (1 / b))) :
    0 < q ∧ (a * q) ^ b * Real.exp (c * q) = r := by
  have harg_eq : (c / b) * (r / a ^ b) ^ (1 / b) = (c / (a * b)) * r ^ (1 / b) := by
    rw [Real.div_rpow hr.le (Real.rpow_pos_of_pos ha b).le, ← Real.rpow_mul ha.le,
      mul_one_div_cancel hb.ne', Real.rpow_one]; ring
  have harg_pos : 0 < (c / (a * b)) * r ^ (1 / b) :=
    mul_pos (div_pos hc (mul_pos ha hb)) (Real.rpow_pos_of_pos hr _)
  have hq : 0 < q := by rw [hq_def]; exact mul_pos (div_pos hb hc) (Real.lambertW_pos harg_pos)
  refine ⟨hq, ?_⟩; rw [Real.mul_rpow ha.le hq.le]
  exact (lambertW_pow_exp_eq_iff (Real.rpow_pos_of_pos ha b) hb hc hr hq.le).mpr
    (by rw [hq_def, harg_eq])

/-! ### 1. Modified Log-Logistic Distribution `MLL(a, b, c)` (Proposition 6) -/

/-- Cumulative distribution function of `MLL(a, b, c)` (`a, b > 0`, `c ≥ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def mllCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - (1 + (a * t) ^ b * Real.exp (c * t))⁻¹
/-- Function-level unfolding of `mllCdf`. -/
theorem mllCdf_def (a b c : ℝ) : mllCdf a b c =
    fun t ↦ if t ≤ 0 then 0 else 1 - (1 + (a * t) ^ b * Real.exp (c * t))⁻¹ := by rfl
/-- Pointwise evaluation of `mllCdf`. -/
@[simp] theorem mllCdf_apply (a b c t : ℝ) : mllCdf a b c t =
    if t ≤ 0 then 0 else 1 - (1 + (a * t) ^ b * Real.exp (c * t))⁻¹ := by rfl
private lemma mllCdf_eq_powExp (a b c : ℝ) : mllCdf a b c = fun t ↦ if t ≤ 0 then 0 else
    1 - (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-(1 : ℝ)) := by
  ext t; rw [mllCdf_apply]; split_ifs <;> simp [Real.rpow_neg_one]
/-- `mllCdf a b c` is a valid cumulative distribution function for `a, b > 0` and `c ≥ 0`. -/
theorem isCdf_mllCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) : IsCdf (mllCdf a b c) :=
  by rw [mllCdf_eq_powExp]; exact powExpCdf_isCdf ha hb hc zero_lt_one
/-- `mllCdf a b c` is continuous on `ℝ` for `a ≥ 0` and `b > 0`. -/
theorem continuous_mllCdf {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : Continuous (mllCdf a b c) := by
  rw [mllCdf_eq_powExp]; exact powExpCdf_continuous ha hb 1
/-- `mllCdf a b c` is strictly increasing on `[0, ∞)` for `a, b > 0` and `c ≥ 0`. -/
theorem strictMonoOn_mllCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    StrictMonoOn (mllCdf a b c) (Ici 0) := by
  rw [mllCdf_eq_powExp]; exact powExpCdf_strictMonoOn ha hb hc zero_lt_one

/-- Borel probability measure of `MLL(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def mllMeasure (a b c : ℝ) : Measure ℝ := measureOfCdf (mllCdf a b c)
/-- Definitional unfolding of `mllMeasure`. -/
theorem mllMeasure_def (a b c : ℝ) : mllMeasure a b c = measureOfCdf (mllCdf a b c) := by rfl
/-- `mllMeasure a b c` is a probability measure for `a, b > 0` and `c ≥ 0`. -/
theorem isProbabilityMeasure_mllMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    IsProbabilityMeasure (mllMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_mllCdf ha hb hc)
/-- `mllMeasure a b c` is atomless for `a, b > 0` and `c ≥ 0`. -/
theorem nullSingletonClass_mllMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    NullSingletonClass (mllMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_mllCdf ha hb hc) (continuous_mllCdf ha.le hb)
/-- The CDF of `mllMeasure a b c` equals `mllCdf a b c`. -/
theorem cdf_mllMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (cdf (mllMeasure a b c) : ℝ → ℝ) = mllCdf a b c :=
  cdf_measureOfCdf (isCdf_mllCdf ha hb hc)
/-- The survival function of `mllMeasure a b c`. -/
theorem survivalFun_mllMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (t : ℝ) :
    survivalFun (mllMeasure a b c) t =
      if t ≤ 0 then 1 else (1 + (a * t) ^ b * Real.exp (c * t))⁻¹ := by
  rw [mllMeasure_def, survivalFun_measureOfCdf (isCdf_mllCdf ha hb hc), mllCdf_apply]
  split_ifs <;> ring

/-- Closed-form Lambert `W` quantile function of `MLL(a, b, c)` (`c > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def mllQuantile (a b c u : ℝ) : ℝ :=
  (b / c) * Real.lambertW ((c / (a * b)) * ((1 - u)⁻¹ - 1) ^ (1 / b))
/-- Function-level unfolding of `mllQuantile`. -/
theorem mllQuantile_def (a b c : ℝ) : mllQuantile a b c =
    fun u ↦ (b / c) * Real.lambertW ((c / (a * b)) * ((1 - u)⁻¹ - 1) ^ (1 / b)) := by rfl
/-- Pointwise evaluation of `mllQuantile`. -/
@[simp] theorem mllQuantile_apply (a b c u : ℝ) : mllQuantile a b c u =
    (b / c) * Real.lambertW ((c / (a * b)) * ((1 - u)⁻¹ - 1) ^ (1 / b)) := by rfl
/-- **Proposition 6 (`main.tex:1172-1193`)**: exact quantile identity for `MLL(a, b, c)`
on `(0, 1)`. -/
theorem quantile_mllMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (mllMeasure a b c).quantile u = mllQuantile a b c u := by
  have hr : 0 < (1 - u)⁻¹ - 1 :=
    sub_pos.mpr ((one_lt_inv₀ (sub_pos.mpr hu.2)).mpr (by linarith [hu.1]))
  have ⟨hq, hsolve⟩ := powExp_quantile_solve ha hb hc hr (mllQuantile_apply a b c u)
  have hcdf_q : mllCdf a b c (mllQuantile a b c u) = u := by
    rw [mllCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, hsolve, add_sub_cancel,
      inv_inv]; ring
  rw [mllMeasure_def]
  exact quantile_piecewise_Ici (isCdf_mllCdf ha hb hc.le) (strictMonoOn_mllCdf ha hb hc.le)
    (mllCdf_apply a b c) hu hcdf_q
/-- Measurability of `mllQuantile a b c`. -/
theorem measurable_mllQuantile (a b c : ℝ) : Measurable (mllQuantile a b c) := by
  rw [mllQuantile_def]
  exact measurable_powExpQuantile ((measurable_const.sub measurable_id).inv.sub measurable_const)
    a b c
/-- Inverse-transform simulation for `MLL(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_mllQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (mllQuantile a b c) (volume.restrict (Ioo 0 1)) (mllMeasure a b c) := by
  let _ := isProbabilityMeasure_mllMeasure ha hb hc.le
  exact measurePreserving_of_eqOn_quantile (measurable_mllQuantile a b c)
    fun u hu ↦ (quantile_mllMeasure ha hb hc hu).symm
/-- Boundary `c = 0` specialization of `MLL`: `mllMeasure a b 0` equals the canonical
log-logistic measure `TauCeti.Probability.logLogisticMeasure a⁻¹ b`. -/
theorem mllMeasure_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    mllMeasure a b 0 = TauCeti.Probability.logLogisticMeasure a⁻¹ b := by
  let _ := isProbabilityMeasure_mllMeasure ha hb le_rfl
  let _ := TauCeti.Probability.isProbabilityMeasure_logLogisticMeasure (inv_pos.mpr ha) hb
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [congrFun (cdf_mllMeasure ha hb le_rfl) t, mllCdf_apply,
    TauCeti.Probability.cdf_logLogisticMeasure_eq (inv_pos.mpr ha) hb t]
  by_cases ht : t ≤ 0
  · simp [ht]
  · have ht_pos : 0 < t := not_le.mp ht
    have hpow : 0 < (a * t) ^ b := Real.rpow_pos_of_pos (mul_pos ha ht_pos) b
    rw [ite_eq_right ht, ite_eq_right ht, zero_mul, Real.exp_zero, mul_one, div_inv_eq_mul,
      mul_comm t a, Real.rpow_neg (mul_pos ha ht_pos).le]
    field_simp
    ring
/-- Boundary `c = 0` specialization of `MLL`: Log-Logistic quantile
`((1 - u)⁻¹ - 1) ^ (1 / b) / a`. -/
theorem quantile_mllMeasure_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (mllMeasure a b 0).quantile u = ((1 - u)⁻¹ - 1) ^ (1 / b) / a := by
  have hr : 0 < (1 - u)⁻¹ - 1 :=
    sub_pos.mpr ((one_lt_inv₀ (sub_pos.mpr hu.2)).mpr (by linarith [hu.1]))
  have hq : 0 < ((1 - u)⁻¹ - 1) ^ (1 / b) / a := div_pos (Real.rpow_pos_of_pos hr _) ha
  have hcdf_q : mllCdf a b 0 (((1 - u)⁻¹ - 1) ^ (1 / b) / a) = u := by
    rw [mllCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, zero_mul, Real.exp_zero,
      mul_one, mul_div_cancel₀ _ ha.ne', ← Real.rpow_mul hr.le, one_div_mul_cancel hb.ne',
      Real.rpow_one, add_sub_cancel, inv_inv]; ring
  rw [mllMeasure_def]
  exact quantile_piecewise_Ici (isCdf_mllCdf ha hb le_rfl) (strictMonoOn_mllCdf ha hb le_rfl)
    (mllCdf_apply a b 0) hu hcdf_q

/-! ### 2. Gompertz--Makeham Distribution `GM(a, b, c)` (Proposition 7) -/

/-- Cumulative distribution function of `GM(a, b, c)` (`a, b ≥ 0`, `a > 0 ∨ b > 0`, `c > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def gmCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (-a * t - (b / c) * (Real.exp (c * t) - 1))
/-- Function-level unfolding of `gmCdf`. -/
theorem gmCdf_def (a b c : ℝ) : gmCdf a b c = fun t ↦
    if t ≤ 0 then 0 else 1 - Real.exp (-a * t - (b / c) * (Real.exp (c * t) - 1)) := by rfl
/-- Pointwise evaluation of `gmCdf`. -/
@[simp] theorem gmCdf_apply (a b c t : ℝ) : gmCdf a b c t =
    if t ≤ 0 then 0 else 1 - Real.exp (-a * t - (b / c) * (Real.exp (c * t) - 1)) := by rfl
private lemma gmCdf_eq_exp_neg (a b c : ℝ) : gmCdf a b c = fun t ↦ if t ≤ 0 then 0 else
    1 - Real.exp (-(a * t + (b / c) * (Real.exp (c * t) - 1))) := by
  ext t; rw [gmCdf_apply]; split_ifs <;> [rfl; (congr 2; ring)]
private lemma gmCumHazard_strictMonoOn {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ∨ 0 < b) (hc : 0 < c) :
    StrictMonoOn (fun t : ℝ ↦ a * t + (b / c) * (Real.exp (c * t) - 1)) (Ici 0) := by
  intro x _ y _ hxy; dsimp only
  rcases hab with ha_pos | hb_pos
  · linarith [mul_lt_mul_of_pos_left hxy ha_pos, mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le hc.le)) 1) (div_nonneg hb hc.le)]
  · linarith [mul_le_mul_of_nonneg_left hxy.le ha, mul_lt_mul_of_pos_left (sub_lt_sub_right
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy hc)) 1) (div_pos hb_pos hc)]
/-- Pointwise equality between `gmCdf a b c` (`a ≥ 0`, `b, c > 0`) and the CDF of the canonical
Gompertz--Makeham measure `gompertzMakehamMeasure (b / c) c a`. -/
theorem gmCdf_eq_cdf_gompertzMakehamMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (t : ℝ) : gmCdf a b c t = cdf (gompertzMakehamMeasure (b / c) c a) t := by
  rw [gmCdf_apply, cdf_gompertzMakehamMeasure_eq (div_pos hb hc) hc ha t]
  split_ifs <;> [rfl; (congr 2; ring)]
/-- Pointwise equality between `gmCdf a 0 c` (`a > 0`) and `cdf (expMeasure a)`. -/
theorem gmCdf_zero_right_eq_cdf_expMeasure {a : ℝ} (ha : 0 < a) (c t : ℝ) :
    gmCdf a 0 c t = cdf (expMeasure a) t := by
  rw [gmCdf_apply, cdf_expMeasure_eq ha t]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_left ht.le, ite_eq_right ht.not_ge]
  · simp
  · rw [ite_eq_right ht.not_ge, ite_eq_left ht.le, zero_div, zero_mul, sub_zero, neg_mul]
/-- `gmCdf a b c` is a valid CDF for `a, b ≥ 0`, `a > 0 ∨ b > 0`, and `c > 0`. -/
theorem isCdf_gmCdf {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) (hc : 0 < c) :
    IsCdf (gmCdf a b c) := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [show gmCdf a 0 c = cdf (expMeasure a) from
      funext (gmCdf_zero_right_eq_cdf_expMeasure (hab.resolve_right (lt_irrefl 0)) c)]
    exact isCdf_cdf _
  · rw [show gmCdf a b c = cdf (gompertzMakehamMeasure (b / c) c a) from
      funext (gmCdf_eq_cdf_gompertzMakehamMeasure ha (lt_of_le_of_ne hb (Ne.symm hb0)) hc)]
    exact isCdf_cdf _
/-- `gmCdf a b c` is continuous on `ℝ`. -/
theorem continuous_gmCdf (a b c : ℝ) : Continuous (gmCdf a b c) := by
  rw [gmCdf_eq_exp_neg]
  exact continuous_exp_neg_Ici (by simp) (by fun_prop)
/-- `gmCdf a b c` is strictly increasing on `[0, ∞)` for `a, b ≥ 0`, `a > 0 ∨ b > 0`, `c > 0`. -/
theorem strictMonoOn_gmCdf {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b)
    (hc : 0 < c) : StrictMonoOn (gmCdf a b c) (Ici 0) := by
  rw [gmCdf_eq_exp_neg]
  exact strictMonoOn_piecewise_Ici (by simp) fun _ hx _ hy hxy ↦
    Real.exp_lt_exp.mpr (neg_lt_neg (gmCumHazard_strictMonoOn ha hb hab hc hx hy hxy))

/-- Borel probability measure of `GM(a, b, c)`, realized via `ProbabilityTheory.expMeasure a`
at `b = 0` and `ProbabilityTheory.gompertzMakehamMeasure (b / c) c a` for `b ≠ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def gmMeasure (a b c : ℝ) : Measure ℝ :=
  if b = 0 then expMeasure a else gompertzMakehamMeasure (b / c) c a
/-- Definitional unfolding of `gmMeasure`. -/
theorem gmMeasure_def (a b c : ℝ) :
    gmMeasure a b c = if b = 0 then expMeasure a else gompertzMakehamMeasure (b / c) c a := by
  rfl
/-- For `b ≠ 0`, `gmMeasure a b c` equals `gompertzMakehamMeasure (b / c) c a`. -/
theorem gmMeasure_eq_gompertzMakehamMeasure {a b c : ℝ} (hb : b ≠ 0) :
    gmMeasure a b c = gompertzMakehamMeasure (b / c) c a := by
  rw [gmMeasure_def, ite_eq_right hb]
/-- Boundary `a = 0` specialization (`b ≠ 0`): `gmMeasure 0 b c` equals
`TauCeti.Probability.gompertzMeasure (b / c) c`. -/
theorem gmMeasure_zero_left {b c : ℝ} (hb : b ≠ 0) :
    gmMeasure 0 b c = TauCeti.Probability.gompertzMeasure (b / c) c := by
  rw [gmMeasure_eq_gompertzMakehamMeasure hb, gompertzMakehamMeasure_zero_makeham]
/-- Boundary `b = 0` specialization: `gmMeasure a 0 c` equals `expMeasure a`. -/
theorem gmMeasure_zero_right (a c : ℝ) : gmMeasure a 0 c = expMeasure a := by
  rw [gmMeasure_def, ite_eq_left rfl]
/-- `gmMeasure a b c` is a probability measure. -/
theorem isProbabilityMeasure_gmMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ∨ 0 < b) (hc : 0 < c) : IsProbabilityMeasure (gmMeasure a b c) := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [gmMeasure_zero_right]
    exact isProbabilityMeasure_expMeasure (hab.resolve_right (lt_irrefl 0))
  · rw [gmMeasure_eq_gompertzMakehamMeasure hb0]
    exact isProbabilityMeasure_gompertzMakehamMeasure
      (div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hc) hc ha
/-- `gmMeasure a b c` is atomless. -/
theorem nullSingletonClass_gmMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a ∨ 0 < b) (hc : 0 < c) : NullSingletonClass (gmMeasure a b c) := by
  by_cases hb0 : b = 0
  · subst hb0
    have ha_pos : 0 < a := hab.resolve_right (lt_irrefl 0)
    let _ := isProbabilityMeasure_expMeasure ha_pos
    have hcont : Continuous (cdf (expMeasure a)) := by
      rw [show (cdf (expMeasure a) : ℝ → ℝ) = gmCdf a 0 c from
        funext fun t ↦ (gmCdf_zero_right_eq_cdf_expMeasure ha_pos c t).symm]
      exact continuous_gmCdf a 0 c
    rw [gmMeasure_zero_right]
    exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff _ x).mp hcont.continuousAt⟩
  · let _ := isProbabilityMeasure_gompertzMakehamMeasure
      (div_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hc) hc ha
    rw [gmMeasure_eq_gompertzMakehamMeasure hb0]
    infer_instance
/-- The CDF of `gmMeasure a b c` equals `gmCdf a b c`. -/
theorem cdf_gmMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) (hc : 0 < c) :
    (cdf (gmMeasure a b c) : ℝ → ℝ) = gmCdf a b c := by
  ext t
  by_cases hb0 : b = 0
  · subst hb0
    rw [gmMeasure_zero_right]
    exact (gmCdf_zero_right_eq_cdf_expMeasure (hab.resolve_right (lt_irrefl 0)) c t).symm
  · rw [gmMeasure_eq_gompertzMakehamMeasure hb0]
    exact (gmCdf_eq_cdf_gompertzMakehamMeasure ha (lt_of_le_of_ne hb (Ne.symm hb0)) hc t).symm
/-- The survival function of `gmMeasure a b c`. -/
theorem survivalFun_gmMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b)
    (hc : 0 < c) (t : ℝ) : survivalFun (gmMeasure a b c) t =
      if t ≤ 0 then 1 else Real.exp (-a * t - (b / c) * (Real.exp (c * t) - 1)) := by
  rw [survivalFun_def, congrFun (cdf_gmMeasure ha hb hab hc) t, gmCdf_apply]
  split_ifs <;> ring

/-- Closed-form Lambert `W` quantile function of `GM(a, b, c)` (`a, b, c > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def gmQuantile (a b c u : ℝ) : ℝ :=
  Real.log (((a / b) * Real.lambertW ((b / a) * Real.exp ((b - c * Real.log (1 - u)) / a))) ^
    (1 / c))
/-- Function-level unfolding of `gmQuantile`. -/
theorem gmQuantile_def (a b c : ℝ) : gmQuantile a b c = fun u ↦ Real.log (((a / b) *
    Real.lambertW ((b / a) * Real.exp ((b - c * Real.log (1 - u)) / a))) ^ (1 / c)) := by rfl
/-- Pointwise evaluation of `gmQuantile`. -/
@[simp] theorem gmQuantile_apply (a b c u : ℝ) : gmQuantile a b c u = Real.log (((a / b) *
    Real.lambertW ((b / a) * Real.exp ((b - c * Real.log (1 - u)) / a))) ^ (1 / c)) := by rfl
/-- **Proposition 7 (`main.tex:1197-1235`)** on canonical
`ProbabilityTheory.gompertzMakehamMeasure`: exact quantile identity on `(0, 1)`. -/
theorem quantile_gompertzMakehamMeasure {η b lam : ℝ} (hη : 0 < η) (hb : 0 < b)
    (hlam : 0 < lam) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (gompertzMakehamMeasure η b lam).quantile u = gmQuantile lam (η * b) b u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hr : 0 < -Real.log (1 - u) := neg_pos.mpr (Real.log_neg h1u (by linarith [hu.1]))
  set q : ℝ := gmQuantile lam (η * b) b u
  have hsolve : lam * q + η * (Real.exp (b * q) - 1) = -Real.log (1 - u) := by
    have hlin : lam * q + (η * b / b) * (Real.exp (b * q) - 1) = -Real.log (1 - u) := by
      refine (lambertW_linear_exp_eq_iff hlam (mul_pos hη hb) hb).mpr ?_
      rw [show q = gmQuantile lam (η * b) b u by rfl, gmQuantile_apply,
        show (η * b + b * (-Real.log (1 - u))) / lam = (η * b - b * Real.log (1 - u)) / lam by
          ring]
    rwa [mul_div_cancel_right₀ η hb.ne'] at hlin
  have hq : 0 < q := by
    by_contra hq_le
    have hq' : q ≤ 0 := not_lt.mp hq_le
    have hexp_le : Real.exp (b * q) - 1 ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hb.le hq'))
    linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le hq',
      mul_nonpos_of_nonneg_of_nonpos hη.le hexp_le]
  have hcdf_q : cdf (gompertzMakehamMeasure η b lam) q = u := by
    rw [cdf_gompertzMakehamMeasure_of_pos hη hb hlam.le hq,
      show -η * (Real.exp (b * q) - 1) - lam * q = Real.log (1 - u) by linarith,
      Real.exp_log h1u]
    ring
  have hmono : StrictMonoOn (cdf (gompertzMakehamMeasure η b lam)) (Ici 0) := by
    have heq : (cdf (gompertzMakehamMeasure η b lam) : ℝ → ℝ) = gmCdf lam (η * b) b :=
      funext fun t ↦ by
        rw [gmCdf_eq_cdf_gompertzMakehamMeasure hlam.le (mul_pos hη hb) hb t,
          mul_div_cancel_right₀ η hb.ne']
    rw [heq]
    exact strictMonoOn_gmCdf hlam.le (mul_pos hη hb).le (Or.inl hlam) hb
  refine quantile_eq_of_strictMonoOn_cdf hmono (fun x hx ↦ ?_) hu hcdf_q
  by_contra h
  rw [cdf_gompertzMakehamMeasure_of_nonpos hη hb hlam.le (not_le.mp h).le] at hx
  exact hx.1.false
/-- **Proposition 7 (`main.tex:1197-1235`)**: exact quantile identity for `GM(a, b, c)`
on `(0, 1)`. -/
theorem quantile_gmMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (gmMeasure a b c).quantile u = gmQuantile a b c u := by
  rw [gmMeasure_eq_gompertzMakehamMeasure hb.ne',
    quantile_gompertzMakehamMeasure (div_pos hb hc) hc ha hu, div_mul_cancel₀ b hc.ne']
/-- Measurability of `gmQuantile a b c`. -/
theorem measurable_gmQuantile (a b c : ℝ) : Measurable (gmQuantile a b c) := by
  rw [gmQuantile_def]
  exact ((measurable_const.mul (measurable_lambertW.comp (measurable_const.mul
    (((measurable_const.sub (measurable_const.mul
      (measurable_const.sub measurable_id).log)).div_const a).exp)))).pow_const (1 / c)).log
/-- Inverse-transform simulation for `gompertzMakehamMeasure η b lam` from `Unif(0, 1)`. -/
theorem measurePreserving_gmQuantile_gompertzMakehamMeasure {η b lam : ℝ} (hη : 0 < η)
    (hb : 0 < b) (hlam : 0 < lam) :
    MeasurePreserving (gmQuantile lam (η * b) b) (volume.restrict (Ioo (0 : ℝ) 1))
      (gompertzMakehamMeasure η b lam) := by
  let _ := isProbabilityMeasure_gompertzMakehamMeasure hη hb hlam.le
  exact measurePreserving_of_eqOn_quantile (measurable_gmQuantile lam (η * b) b)
    fun u hu ↦ (quantile_gompertzMakehamMeasure hη hb hlam hu).symm
/-- Inverse-transform simulation for `GM(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_gmQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (gmQuantile a b c) (volume.restrict (Ioo 0 1)) (gmMeasure a b c) := by
  rw [gmMeasure_eq_gompertzMakehamMeasure hb.ne']
  simpa only [div_mul_cancel₀ b hc.ne'] using
    measurePreserving_gmQuantile_gompertzMakehamMeasure (div_pos hb hc) hc ha

/-! ### 3. Modified Power Lomax Distribution `MPL(a, b, c, d)` (Proposition 8) -/

/-- Cumulative distribution function of `MPL(a, b, c, d)` (`a, b, d > 0`, `c ≥ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def mplCdf (a b c d t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d)
/-- Function-level unfolding of `mplCdf`. -/
theorem mplCdf_def (a b c d : ℝ) : mplCdf a b c d =
    fun t ↦ if t ≤ 0 then 0 else 1 - (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d) := by rfl
/-- Pointwise evaluation of `mplCdf`. -/
@[simp] theorem mplCdf_apply (a b c d t : ℝ) : mplCdf a b c d t =
    if t ≤ 0 then 0 else 1 - (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d) := by rfl
/-- `mplCdf a b c d` is a valid CDF for `a, b, d > 0` and `c ≥ 0`. -/
theorem isCdf_mplCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d) :
    IsCdf (mplCdf a b c d) := by rw [mplCdf_def]; exact powExpCdf_isCdf ha hb hc hd
/-- `mplCdf a b c d` is continuous on `ℝ` for `a ≥ 0` and `b > 0`. -/
theorem continuous_mplCdf {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Continuous (mplCdf a b c d) := by rw [mplCdf_def]; exact powExpCdf_continuous ha hb d
/-- `mplCdf a b c d` is strictly increasing on `[0, ∞)` for `a, b, d > 0` and `c ≥ 0`. -/
theorem strictMonoOn_mplCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d) :
    StrictMonoOn (mplCdf a b c d) (Ici 0) := by
  rw [mplCdf_def]; exact powExpCdf_strictMonoOn ha hb hc hd

/-- Borel probability measure of `MPL(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def mplMeasure (a b c d : ℝ) : Measure ℝ := measureOfCdf (mplCdf a b c d)
/-- Definitional unfolding of `mplMeasure`. -/
theorem mplMeasure_def (a b c d : ℝ) : mplMeasure a b c d = measureOfCdf (mplCdf a b c d) :=
  by rfl
/-- `mplMeasure a b c d` is a probability measure for `a, b, d > 0` and `c ≥ 0`. -/
theorem isProbabilityMeasure_mplMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) : IsProbabilityMeasure (mplMeasure a b c d) :=
  isProbabilityMeasure_measureOfCdf (isCdf_mplCdf ha hb hc hd)
/-- `mplMeasure a b c d` is atomless for `a, b, d > 0` and `c ≥ 0`. -/
theorem nullSingletonClass_mplMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) : NullSingletonClass (mplMeasure a b c d) :=
  nullSingletonClass_measureOfCdf (isCdf_mplCdf ha hb hc hd) (continuous_mplCdf ha.le hb)
/-- The CDF of `mplMeasure a b c d` equals `mplCdf a b c d`. -/
theorem cdf_mplMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d) :
    (cdf (mplMeasure a b c d) : ℝ → ℝ) = mplCdf a b c d :=
  cdf_measureOfCdf (isCdf_mplCdf ha hb hc hd)
/-- The survival function of `mplMeasure a b c d`. -/
theorem survivalFun_mplMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (t : ℝ) : survivalFun (mplMeasure a b c d) t =
      if t ≤ 0 then 1 else (1 + (a * t) ^ b * Real.exp (c * t)) ^ (-d) := by
  rw [mplMeasure_def, survivalFun_measureOfCdf (isCdf_mplCdf ha hb hc hd), mplCdf_apply]
  split_ifs <;> ring
/-- Specialization `d = 1`: `mplCdf a b c 1 t = mllCdf a b c t`. -/
theorem mplCdf_one (a b c t : ℝ) : mplCdf a b c 1 t = mllCdf a b c t := by
  rw [mplCdf_apply, mllCdf_apply]; split_ifs <;> simp [Real.rpow_neg_one]
/-- Specialization `d = 1`: `mplMeasure a b c 1 = mllMeasure a b c`. -/
theorem mplMeasure_one (a b c : ℝ) : mplMeasure a b c 1 = mllMeasure a b c := by
  rw [mplMeasure_def, mllMeasure_def, funext (mplCdf_one a b c)]

/-- Closed-form Lambert `W` quantile function of `MPL(a, b, c, d)` (`c > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def mplQuantile (a b c d u : ℝ) : ℝ :=
  (b / c) * Real.lambertW ((c / (a * b)) * ((1 - u) ^ (-1 / d) - 1) ^ (1 / b))
/-- Function-level unfolding of `mplQuantile`. -/
theorem mplQuantile_def (a b c d : ℝ) : mplQuantile a b c d = fun u ↦
    (b / c) * Real.lambertW ((c / (a * b)) * ((1 - u) ^ (-1 / d) - 1) ^ (1 / b)) := by rfl
/-- Pointwise evaluation of `mplQuantile`. -/
@[simp] theorem mplQuantile_apply (a b c d u : ℝ) : mplQuantile a b c d u =
    (b / c) * Real.lambertW ((c / (a * b)) * ((1 - u) ^ (-1 / d) - 1) ^ (1 / b)) := by rfl
private lemma mplCdf_mplQuantile {a b c d u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hu : u ∈ Ioo 0 1) : mplCdf a b c d (mplQuantile a b c d u) = u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hpow_lt : (1 - u) ^ (1 / d) < 1 :=
    Real.rpow_lt_one h1u.le (by linarith [hu.1]) (one_div_pos.mpr hd)
  have hr : 0 < (1 - u) ^ (-1 / d) - 1 := by
    rw [show (-1 / d : ℝ) = -(1 / d) by ring, Real.rpow_neg h1u.le]
    exact sub_pos.mpr ((one_lt_inv₀ (Real.rpow_pos_of_pos h1u _)).mpr hpow_lt)
  have ⟨hq, hsolve⟩ := powExp_quantile_solve ha hb hc hr (mplQuantile_apply a b c d u)
  rw [mplCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, hsolve, add_sub_cancel,
    ← Real.rpow_mul h1u.le, show (-1 / d) * (-d) = 1 by field_simp [hd.ne'], Real.rpow_one]; ring
/-- **Proposition 8 (`main.tex:1237-1256`)**: exact quantile identity for `MPL` on `(0, 1)`. -/
theorem quantile_mplMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (mplMeasure a b c d).quantile u = mplQuantile a b c d u := by
  rw [mplMeasure_def]
  exact quantile_piecewise_Ici (isCdf_mplCdf ha hb hc.le hd) (strictMonoOn_mplCdf ha hb hc.le hd)
    (mplCdf_apply a b c d) hu (mplCdf_mplQuantile ha hb hc hd hu)
/-- Measurability of `mplQuantile a b c d`. -/
theorem measurable_mplQuantile (a b c d : ℝ) : Measurable (mplQuantile a b c d) := by
  rw [mplQuantile_def]
  exact measurable_powExpQuantile
    (((measurable_const.sub measurable_id).pow_const (-1 / d)).sub measurable_const) a b c
/-- Inverse-transform simulation for `MPL(a, b, c, d)` from `Unif(0, 1)`. -/
theorem measurePreserving_mplQuantile {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    MeasurePreserving (mplQuantile a b c d) (volume.restrict (Ioo 0 1)) (mplMeasure a b c d) := by
  let _ := isProbabilityMeasure_mplMeasure ha hb hc.le hd
  exact measurePreserving_of_eqOn_quantile (measurable_mplQuantile a b c d)
    fun u hu ↦ (quantile_mplMeasure ha hb hc hd hu).symm

/-! ### 4. Modified Pareto IV Distribution `MPIV(a, b, c, d, μ)` (Proposition 9, Repaired) -/

/-- Repaired cumulative distribution function of `MPIV(a, b, c, d, μ)` supported on `(μ, ∞)`
(correcting the source cutoff `t ≥ 0` in `main.tex:1258`, which fails `IsCdf` when `μ > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def mpivCdf (a b c d μ t : ℝ) : ℝ :=
  if t ≤ μ then 0 else 1 - (1 + (a * (t - μ)) ^ (1 / b) * Real.exp (c * (t - μ))) ^ (-d)
/-- Function-level unfolding of `mpivCdf`. -/
theorem mpivCdf_def (a b c d μ : ℝ) : mpivCdf a b c d μ = fun t ↦ if t ≤ μ then 0 else
    1 - (1 + (a * (t - μ)) ^ (1 / b) * Real.exp (c * (t - μ))) ^ (-d) := by rfl
/-- Pointwise evaluation of `mpivCdf`. -/
@[simp] theorem mpivCdf_apply (a b c d μ t : ℝ) : mpivCdf a b c d μ t = if t ≤ μ then 0 else
    1 - (1 + (a * (t - μ)) ^ (1 / b) * Real.exp (c * (t - μ))) ^ (-d) := by rfl
/-- Shift reduction identifying `mpivCdf a b c d μ t` with `mplCdf a (1 / b) c d (t - μ)`. -/
theorem mpivCdf_eq_mplCdf_sub (a b c d μ t : ℝ) :
    mpivCdf a b c d μ t = mplCdf a (1 / b) c d (t - μ) := by
  by_cases h : t ≤ μ <;> simp [mpivCdf_apply, mplCdf_apply, h]
/-- `mpivCdf a b c d μ` is a valid CDF for `a, b, d > 0`, `c ≥ 0`, and `μ : ℝ`. -/
theorem isCdf_mpivCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (μ : ℝ) : IsCdf (mpivCdf a b c d μ) := by
  rw [show mpivCdf a b c d μ = fun t ↦ mplCdf a (1 / b) c d ((t - μ) / 1) from
    funext fun t ↦ by rw [div_one, mpivCdf_eq_mplCdf_sub]]
  exact (isCdf_mplCdf ha (one_div_pos.mpr hb) hc hd).comp_sub_div μ zero_lt_one
/-- `mpivCdf a b c d μ` is continuous on `ℝ` for `a ≥ 0` and `b > 0`. -/
theorem continuous_mpivCdf {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (c d μ : ℝ) :
    Continuous (mpivCdf a b c d μ) := by
  rw [show mpivCdf a b c d μ = fun t ↦ mplCdf a (1 / b) c d (t - μ) from
    funext (mpivCdf_eq_mplCdf_sub a b c d μ)]
  exact (continuous_mplCdf ha (one_div_pos.mpr hb)).comp (continuous_id.sub continuous_const)
/-- `mpivCdf a b c d μ` is strictly increasing on `[μ, ∞)` for `a, b, d > 0`, `c ≥ 0`. -/
theorem strictMonoOn_mpivCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (μ : ℝ) : StrictMonoOn (mpivCdf a b c d μ) (Ici μ) := fun _ hx _ hy hxy ↦ by
  rw [mpivCdf_eq_mplCdf_sub, mpivCdf_eq_mplCdf_sub]
  exact strictMonoOn_mplCdf ha (one_div_pos.mpr hb) hc hd
    (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (sub_lt_sub_right hxy μ)

/-- Borel probability measure of `MPIV(a, b, c, d, μ)`. -/
@[nolint defsWithUnderscore]
noncomputable def mpivMeasure (a b c d μ : ℝ) : Measure ℝ := measureOfCdf (mpivCdf a b c d μ)
/-- Definitional unfolding of `mpivMeasure`. -/
theorem mpivMeasure_def (a b c d μ : ℝ) :
    mpivMeasure a b c d μ = measureOfCdf (mpivCdf a b c d μ) := by rfl
/-- `mpivMeasure a b c d μ` is a probability measure. -/
theorem isProbabilityMeasure_mpivMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (μ : ℝ) : IsProbabilityMeasure (mpivMeasure a b c d μ) :=
  isProbabilityMeasure_measureOfCdf (isCdf_mpivCdf ha hb hc hd μ)
/-- `mpivMeasure a b c d μ` is atomless. -/
theorem nullSingletonClass_mpivMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (μ : ℝ) : NullSingletonClass (mpivMeasure a b c d μ) :=
  nullSingletonClass_measureOfCdf (isCdf_mpivCdf ha hb hc hd μ)
    (continuous_mpivCdf ha.le hb c d μ)
/-- The CDF of `mpivMeasure a b c d μ` equals `mpivCdf a b c d μ`. -/
theorem cdf_mpivMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (μ : ℝ) : (cdf (mpivMeasure a b c d μ) : ℝ → ℝ) = mpivCdf a b c d μ :=
  cdf_measureOfCdf (isCdf_mpivCdf ha hb hc hd μ)
/-- The survival function of `mpivMeasure a b c d μ`. -/
theorem survivalFun_mpivMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (μ t : ℝ) : survivalFun (mpivMeasure a b c d μ) t =
      if t ≤ μ then 1 else (1 + (a * (t - μ)) ^ (1 / b) * Real.exp (c * (t - μ))) ^ (-d) := by
  rw [mpivMeasure_def, survivalFun_measureOfCdf (isCdf_mpivCdf ha hb hc hd μ), mpivCdf_apply]
  split_ifs <;> ring
/-- Pushforward identification: `mpivMeasure a b c d μ = (mplMeasure a (1 / b) c d).map (· + μ)`. -/
theorem mpivMeasure_eq_map_add {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hd : 0 < d) (μ : ℝ) :
    mpivMeasure a b c d μ = (mplMeasure a (1 / b) c d).map (· + μ) := by
  let _ := isProbabilityMeasure_mpivMeasure ha hb hc hd μ
  let _ := isProbabilityMeasure_mplMeasure ha (one_div_pos.mpr hb) hc hd
  have hmeas : Measurable (fun x : ℝ ↦ x + μ) := measurable_id.add_const μ
  let _ : IsProbabilityMeasure ((mplMeasure a (1 / b) c d).map (· + μ)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (by ext t; rw [congrFun (cdf_mpivMeasure ha hb hc hd μ) t,
    mpivCdf_eq_mplCdf_sub, cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic,
    show (· + μ : ℝ → ℝ) ⁻¹' Iic t = Iic (t - μ) by ext x; simp [le_sub_iff_add_le],
    ← cdf_eq_real, congrFun (cdf_mplMeasure ha (one_div_pos.mpr hb) hc hd) (t - μ)])

/-- Repaired closed-form Lambert `W` quantile function of `MPIV(a, b, c, d, μ)`. -/
@[nolint defsWithUnderscore]
noncomputable def mpivQuantile (a b c d μ u : ℝ) : ℝ :=
  μ + (1 / (c * b)) * Real.lambertW ((c * b / a) * ((1 - u) ^ (-1 / d) - 1) ^ b)
/-- Function-level unfolding of `mpivQuantile`. -/
theorem mpivQuantile_def (a b c d μ : ℝ) : mpivQuantile a b c d μ = fun u ↦
    μ + (1 / (c * b)) * Real.lambertW ((c * b / a) * ((1 - u) ^ (-1 / d) - 1) ^ b) := by rfl
/-- Pointwise evaluation of `mpivQuantile`. -/
@[simp] theorem mpivQuantile_apply (a b c d μ u : ℝ) : mpivQuantile a b c d μ u =
    μ + (1 / (c * b)) * Real.lambertW ((c * b / a) * ((1 - u) ^ (-1 / d) - 1) ^ b) := by rfl
/-- Shift bridge relating `mpivQuantile` to `mplQuantile`. -/
theorem mpivQuantile_eq_add_mplQuantile (a b c d μ u : ℝ) :
    mpivQuantile a b c d μ u = μ + mplQuantile a (1 / b) c d u := by
  rw [mpivQuantile_apply, mplQuantile_apply, mul_one_div, div_div_eq_mul_div, one_div_one_div,
    div_div, mul_comm b c]
/-- **Proposition 9 (repaired, `main.tex:1259-1280`)**: exact quantile identity for `MPIV`. -/
theorem quantile_mpivMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (μ : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (mpivMeasure a b c d μ).quantile u = mpivQuantile a b c d μ u := by
  have hcdf_q : mpivCdf a b c d μ (mpivQuantile a b c d μ u) = u := by
    rw [mpivCdf_eq_mplCdf_sub, mpivQuantile_eq_add_mplQuantile, add_sub_cancel_left]
    exact mplCdf_mplQuantile ha (one_div_pos.mpr hb) hc hd hu
  rw [mpivMeasure_def]
  exact quantile_piecewise_Ici (isCdf_mpivCdf ha hb hc.le hd μ)
    (strictMonoOn_mpivCdf ha hb hc.le hd μ) (mpivCdf_apply a b c d μ) hu hcdf_q
/-- Measurability of `mpivQuantile a b c d μ`. -/
theorem measurable_mpivQuantile (a b c d μ : ℝ) : Measurable (mpivQuantile a b c d μ) := by
  rw [show mpivQuantile a b c d μ = fun u ↦ μ + mplQuantile a (1 / b) c d u from
    funext (mpivQuantile_eq_add_mplQuantile a b c d μ)]
  exact measurable_const.add (measurable_mplQuantile a (1 / b) c d)
/-- Inverse-transform simulation for `MPIV(a, b, c, d, μ)` from `Unif(0, 1)`. -/
theorem measurePreserving_mpivQuantile {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (μ : ℝ) : MeasurePreserving (mpivQuantile a b c d μ)
      (volume.restrict (Ioo 0 1)) (mpivMeasure a b c d μ) := by
  let _ := isProbabilityMeasure_mpivMeasure ha hb hc.le hd μ
  exact measurePreserving_of_eqOn_quantile (measurable_mpivQuantile a b c d μ)
    fun u hu ↦ (quantile_mpivMeasure ha hb hc hd μ hu).symm

/-! ### 5. Modified Lognormal Distribution `MLN(a, b, c, d, μ)` (Proposition 10) -/

/-- Cumulative distribution function of `MLN(a, b, c, d, μ)` via `cdf (gaussianReal 0 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def mlnCdf (a b c d μ t : ℝ) : ℝ := if t ≤ 0 then 0 else
  cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ)
/-- Function-level unfolding of `mlnCdf`. -/
theorem mlnCdf_def (a b c d μ : ℝ) : mlnCdf a b c d μ = fun t ↦ if t ≤ 0 then 0 else
    cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ) := by rfl
/-- Pointwise evaluation of `mlnCdf`. -/
@[simp] theorem mlnCdf_apply (a b c d μ t : ℝ) : mlnCdf a b c d μ t = if t ≤ 0 then 0 else
    cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ) := by rfl

private lemma mlnLog_eq {a b c t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.log ((a * t) ^ b * Real.exp (c * t)) = b * Real.log (a * t) + c * t := by
  have hat : 0 < a * t := mul_pos ha ht
  rw [Real.log_mul (Real.rpow_pos_of_pos hat b).ne' (Real.exp_ne_zero _), Real.log_rpow hat,
    Real.log_exp]
private lemma mlnCdf_eq_one_sub (a b c d μ : ℝ) : mlnCdf a b c d μ = fun t ↦ if t ≤ 0 then 0 else
    1 - (1 - cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ)) := by
  ext t; rw [mlnCdf_apply]; split_ifs <;> ring
private lemma mlnSurv_continuousOn {a b c d μ : ℝ} (ha : 0 < a) : ContinuousOn
    (fun t ↦ 1 - cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ))
    (Ioi 0) := by
  have hcdf : Continuous (cdf (gaussianReal 0 1) : ℝ → ℝ) := by
    rw [show (cdf (gaussianReal 0 1) : ℝ → ℝ) = fun x ↦ (1 + TauCeti.Real.erf (x / √2)) / 2 from
      funext TauCeti.Probability.cdf_gaussianReal_zero_one]
    exact (continuous_const.add (TauCeti.Real.continuous_erf.comp
      (continuous_id.div_const √2))).div_const 2
  refine continuousOn_const.sub (hcdf.comp_continuousOn
    (((ContinuousOn.log ?_ fun t ht ↦ ?_).sub continuousOn_const).div_const μ))
  · exact ((continuous_const_mul a).continuousOn.rpow_const
      fun t ht ↦ Or.inl (mul_pos ha (mem_Ioi.mp ht)).ne').mul
      (Real.continuous_exp.comp (continuous_const_mul c)).continuousOn
  · exact mul_ne_zero (Real.rpow_pos_of_pos (mul_pos ha (mem_Ioi.mp ht)) b).ne'
      (Real.exp_ne_zero _)
private lemma mlnSurv_tendsto_zero {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    Tendsto (fun t ↦ 1 - cdf (gaussianReal 0 1)
      ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ)) (𝓝[>] 0) (𝓝 1) := by
  have hat0 : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul a).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hat : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hat0, eventually_nhdsWithin_of_forall fun _ ht ↦ mul_pos ha ht⟩
  have h2 : Tendsto (fun t : ℝ ↦ c * t - d) (𝓝[>] 0) (𝓝 (-d)) := by
    simpa using
      (((continuous_const_mul c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).sub_const d
  have hlog : Tendsto (fun t : ℝ ↦ b * Real.log (a * t) + (c * t - d)) (𝓝[>] 0) atBot :=
    ((Real.tendsto_log_nhdsGT_zero.comp hat).const_mul_atBot hb).atBot_add h2
  have hdiv : Tendsto (fun t ↦ (Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ)
      (𝓝[>] 0) atBot :=
    (hlog.atBot_div_const hμ).congr' (eventually_nhdsWithin_of_forall fun t ht ↦ by
      dsimp only; rw [mlnLog_eq ha (mem_Ioi.mp ht)]; ring)
  have hcdf : Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) x) atBot (𝓝 0) :=
    (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (TauCeti.Real.tendsto_erf_atBot.comp
      (tendsto_id.atBot_div_const (Real.sqrt_pos.mpr two_pos)))).div_const 2 :
      Tendsto (fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / √2)) / 2) atBot (𝓝 0)).congr
      fun x ↦ (TauCeti.Probability.cdf_gaussianReal_zero_one x).symm
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hcdf.comp hdiv)

/-- `mlnCdf a b c d μ` is a valid CDF for `a, b, μ > 0`, `c ≥ 0`, and `d : ℝ`. -/
theorem isCdf_mlnCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d : ℝ)
    {μ : ℝ} (hμ : 0 < μ) : IsCdf (mlnCdf a b c d μ) := by
  rw [mlnCdf_eq_one_sub]
  refine isCdf_piecewise_Ioi_zero ?_ (mlnSurv_continuousOn ha) (mlnSurv_tendsto_zero ha hb hμ) ?_
  · intro x hx y hy hxy
    refine sub_le_sub_left ((TauCeti.Probability.strictMono_cdf_gaussianReal 0
      one_ne_zero).monotone ?_) 1
    rw [mlnLog_eq ha hx, mlnLog_eq ha hy]
    have hlog := Real.log_le_log (mul_pos ha hx) (mul_le_mul_of_nonneg_left hxy ha.le)
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hxy hc]) hμ.le
  · have hlin := tendsto_atTop_add_const_right atTop (-d)
      ((Filter.tendsto_const_mul_atTop_of_pos hb).mpr (Real.tendsto_log_atTop.comp
        ((Filter.tendsto_const_mul_atTop_of_pos ha).mpr tendsto_id)))
    have hscore : Tendsto (fun t ↦ (Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ)
        atTop atTop := by
      refine (tendsto_atTop_mono' atTop ?_ hlin).atTop_div_const hμ
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, id_eq]
      rw [mlnLog_eq ha ht]; linarith [mul_nonneg hc (mem_Ioi.mp ht).le]
    have hcdf : Tendsto (fun x : ℝ ↦ cdf (gaussianReal 0 1) x) atTop (𝓝 1) :=
      (by simpa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add (TauCeti.Real.tendsto_erf_atTop.comp
          (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr two_pos)))).div_const 2 :
        Tendsto (fun x : ℝ ↦ (1 + TauCeti.Real.erf (x / √2)) / 2) atTop (𝓝 1)).congr
        fun x ↦ (TauCeti.Probability.cdf_gaussianReal_zero_one x).symm
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hcdf.comp hscore)
/-- `mlnCdf a b c d μ` is continuous on `ℝ` for `a, b, μ > 0`. -/
theorem continuous_mlnCdf {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ)
    {μ : ℝ} (hμ : 0 < μ) : Continuous (mlnCdf a b c d μ) := by
  rw [mlnCdf_eq_one_sub]
  exact continuous_piecewise_Ioi_zero (mlnSurv_continuousOn ha) (mlnSurv_tendsto_zero ha hb hμ)
/-- `mlnCdf a b c d μ` is strictly increasing on `(0, ∞)` for `a, b, μ > 0`, `c ≥ 0`. -/
theorem strictMonoOn_mlnCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d : ℝ)
    {μ : ℝ} (hμ : 0 < μ) : StrictMonoOn (mlnCdf a b c d μ) (Ioi 0) := by
  intro x hx y hy hxy
  rw [mlnCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hx h.not_gt, mlnCdf_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd hy h.not_gt]
  refine TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero ?_
  rw [mlnLog_eq ha hx, mlnLog_eq ha hy]
  have hlog := Real.log_lt_log (mul_pos ha hx) (mul_lt_mul_of_pos_left hxy ha)
  exact div_lt_div_of_pos_right (by nlinarith [mul_le_mul_of_nonneg_left hxy.le hc]) hμ

/-- Borel probability measure of `MLN(a, b, c, d, μ)`. -/
@[nolint defsWithUnderscore]
noncomputable def mlnMeasure (a b c d μ : ℝ) : Measure ℝ := measureOfCdf (mlnCdf a b c d μ)
/-- Definitional unfolding of `mlnMeasure`. -/
theorem mlnMeasure_def (a b c d μ : ℝ) :
    mlnMeasure a b c d μ = measureOfCdf (mlnCdf a b c d μ) := by rfl
/-- `mlnMeasure a b c d μ` is a probability measure. -/
theorem isProbabilityMeasure_mlnMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (d : ℝ) {μ : ℝ} (hμ : 0 < μ) : IsProbabilityMeasure (mlnMeasure a b c d μ) :=
  isProbabilityMeasure_measureOfCdf (isCdf_mlnCdf ha hb hc d hμ)
/-- `mlnMeasure a b c d μ` is atomless. -/
theorem nullSingletonClass_mlnMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (d : ℝ) {μ : ℝ} (hμ : 0 < μ) : NullSingletonClass (mlnMeasure a b c d μ) :=
  nullSingletonClass_measureOfCdf (isCdf_mlnCdf ha hb hc d hμ) (continuous_mlnCdf ha hb c d hμ)
/-- The CDF of `mlnMeasure a b c d μ` equals `mlnCdf a b c d μ`. -/
theorem cdf_mlnMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d : ℝ)
    {μ : ℝ} (hμ : 0 < μ) : (cdf (mlnMeasure a b c d μ) : ℝ → ℝ) = mlnCdf a b c d μ :=
  cdf_measureOfCdf (isCdf_mlnCdf ha hb hc d hμ)
/-- The survival function of `mlnMeasure a b c d μ`. -/
theorem survivalFun_mlnMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (t : ℝ) : survivalFun (mlnMeasure a b c d μ) t =
      if t ≤ 0 then 1 else
        1 - cdf (gaussianReal 0 1) ((Real.log ((a * t) ^ b * Real.exp (c * t)) - d) / μ) := by
  rw [mlnMeasure_def, survivalFun_measureOfCdf (isCdf_mlnCdf ha hb hc d hμ), mlnCdf_apply]
  split_ifs <;> ring
/-- Boundary `c = 0` specialization of `MLN`: `mlnMeasure a b 0 d μ` equals the canonical
log-normal measure
`TauCeti.Probability.logNormalMeasure (d / b - Real.log a) ⟨(μ / b) ^ 2, sq_nonneg _⟩`. -/
theorem mlnMeasure_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (d : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    mlnMeasure a b 0 d μ =
      TauCeti.Probability.logNormalMeasure (d / b - Real.log a) ⟨(μ / b) ^ 2, sq_nonneg _⟩ := by
  let v : NNReal := ⟨(μ / b) ^ 2, sq_nonneg _⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_pos (div_pos hμ hb) 2).ne'
  let _ := isProbabilityMeasure_mlnMeasure ha hb le_rfl d hμ
  let _ := TauCeti.Probability.isProbabilityMeasure_logNormalMeasure (d / b - Real.log a) v
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [congrFun (cdf_mlnMeasure ha hb le_rfl d hμ) t, mlnCdf_apply,
    TauCeti.Probability.cdf_logNormalMeasure_eq (d / b - Real.log a) hv t]
  by_cases ht : t ≤ 0
  · simp [ht]
  · have ht_pos : 0 < t := not_le.mp ht
    rw [ite_eq_right ht, ite_eq_right ht, zero_mul, Real.exp_zero, mul_one,
      Real.log_rpow (mul_pos ha ht_pos), Real.log_mul ha.ne' ht_pos.ne',
      TauCeti.Probability.cdf_gaussianReal_zero_one]
    have hsqrt : √(2 * (v : ℝ)) = √2 * (μ / b) := by
      change √(2 * (μ / b) ^ 2) = √2 * (μ / b)
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq (div_pos hμ hb).le]
    have harg : (b * (Real.log a + Real.log t) - d) / μ / √2 =
        (Real.log t - (d / b - Real.log a)) / (√2 * (μ / b)) := by
      have hsq2 : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
      field_simp [hb.ne', hμ.ne', hsq2]
      ring
    rw [hsqrt, harg]

/-- Exact closed-form quantile function of `N(0, 1)`: `Φ⁻¹(u) = √2 * erfInv (2 * u - 1)`. -/
theorem quantile_gaussianReal_zero_one {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (gaussianReal 0 1).quantile u = √2 * Real.erfInv (2 * u - 1) := by
  have hcdf : cdf (gaussianReal 0 1) (√2 * Real.erfInv (2 * u - 1)) = u := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one,
      mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos),
      Real.erf_erfInv ⟨by linarith [hu.1], by linarith [hu.2]⟩]; ring
  exact quantile_eq_of_strictMonoOn_cdf
    ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
    (fun _ _ ↦ mem_univ _) hu hcdf
/-- Closed-form Lambert `W` quantile function of `MLN(a, b, c, d, μ)` (`c > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def mlnQuantile (a b c d μ u : ℝ) : ℝ := (b / c) *
  Real.lambertW ((c / (a * b)) * (Real.exp (μ * (gaussianReal 0 1).quantile u + d)) ^ (1 / b))
/-- Function-level unfolding of `mlnQuantile`. -/
theorem mlnQuantile_def (a b c d μ : ℝ) : mlnQuantile a b c d μ = fun u ↦ (b / c) *
    Real.lambertW ((c / (a * b)) * (Real.exp (μ * (gaussianReal 0 1).quantile u + d)) ^ (1 / b)) :=
  by rfl
/-- Pointwise evaluation of `mlnQuantile`. -/
@[simp] theorem mlnQuantile_apply (a b c d μ u : ℝ) : mlnQuantile a b c d μ u = (b / c) *
    Real.lambertW ((c / (a * b)) * (Real.exp (μ * (gaussianReal 0 1).quantile u + d)) ^ (1 / b)) :=
  by rfl
/-- Expression of `mlnQuantile` in terms of `Real.erfInv` on `(0, 1)`. -/
theorem mlnQuantile_eq_erfInv (a b c d μ : ℝ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    mlnQuantile a b c d μ u = (b / c) * Real.lambertW ((c / (a * b)) *
      (Real.exp (μ * (√2 * Real.erfInv (2 * u - 1)) + d)) ^ (1 / b)) := by
  rw [mlnQuantile_apply, quantile_gaussianReal_zero_one hu]
/-- **Proposition 10 (`main.tex:1284-1311`)**: exact quantile identity for `MLN` on `(0, 1)`. -/
theorem quantile_mlnMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : ℝ)
    {μ : ℝ} (hμ : 0 < μ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (mlnMeasure a b c d μ).quantile u = mlnQuantile a b c d μ u := by
  set z : ℝ := (gaussianReal 0 1).quantile u
  have ⟨hq, hsolve⟩ :=
    powExp_quantile_solve ha hb hc (Real.exp_pos (μ * z + d)) (mlnQuantile_apply a b c d μ u)
  have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_q : mlnCdf a b c d μ (mlnQuantile a b c d μ u) = u := by
    rw [mlnCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, hsolve, Real.log_exp,
      add_sub_cancel_right, mul_div_cancel_left₀ _ hμ.ne',
      Measure.cdf_quantile_of_noAtoms (gaussianReal 0 1) hu.1 hu.2]
  rw [mlnMeasure_def]
  refine quantile_measureOfCdf_eq (isCdf_mlnCdf ha hb hc.le d hμ)
    (strictMonoOn_mlnCdf ha hb hc.le d hμ) (fun x hx ↦ ?_) hu hcdf_q
  by_contra h
  rw [mlnCdf_apply, ite_eq_left_iff.mpr fun h' ↦ absurd (not_lt.mp h) h'] at hx
  exact hx.1.false
/-- Measurability of `mlnQuantile a b c d μ`. -/
theorem measurable_mlnQuantile (a b c d μ : ℝ) : Measurable (mlnQuantile a b c d μ) := by
  rw [mlnQuantile_def]
  exact measurable_powExpQuantile ((measurable_const.mul
    (Measure.measurable_quantile (gaussianReal 0 1))).add measurable_const).exp a b c
/-- Inverse-transform simulation for `MLN(a, b, c, d, μ)` from `Unif(0, 1)`. -/
theorem measurePreserving_mlnQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (d : ℝ) {μ : ℝ} (hμ : 0 < μ) : MeasurePreserving (mlnQuantile a b c d μ)
      (volume.restrict (Ioo 0 1)) (mlnMeasure a b c d μ) := by
  let _ := isProbabilityMeasure_mlnMeasure ha hb hc.le d hμ
  exact measurePreserving_of_eqOn_quantile (measurable_mlnQuantile a b c d μ)
    fun u hu ↦ (quantile_mlnMeasure ha hb hc d hμ hu).symm

end Papers.arxiv_2503_19524
