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

public import Papers.arxiv_2503_19524.QuantileFramework
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Statistics.Survival.HazardAging
public import PaperLib.Statistics.Survival.MonotoneHazard
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Three-Parameter Weibull Distributions Without Elementary Closed-Form Quantiles

Formalization of Section 3.2.1 of `main.tex` (`arXiv:2503.19524v1`)
under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* `WL(a, b, c)` (Lai--Xie--Murthy modified Weibull distribution, 2003): CDF, Borel probability
  measure `wlMeasure`, atomlessness, specialization
  `wlMeasure a b 0 = weibullMeasure b (a ^ (-(1 / b)))`, exact Lambert `W` quantile formula
  `wlQuantile` and inverse-transform simulation (Proposition 1), hazard rate `wlHazardRate`,
  derivative formula, `IsIFR` classification for `1 ≤ b`, bathtub shape with unique minimum
  `tStar = (√b - b) / c` for `0 < b < 1` and `0 < c`, and `IsDFR` at `c = 0` for `0 < b ≤ 1`.
* `IW(a, b, c)` (inverse modified Weibull distribution): CDF, Borel probability measure
  `iwMeasure`, atomlessness, and exact Lambert `W` quantile formula `iwQuantile` with simulation
  (Proposition 2).
* `XLW(a, b, c)` (Xie--Lai three-parameter Weibull distribution, 1995): CDF, Borel probability
  measure `xlwMeasure`, strict monotonicity on `[0, ∞)`, exact transcendental quantile equation
  characterized via `xlwMeasure.quantile`, and exponential specialization at `a = 0`.

## Source correspondence

* `main.tex` (`arXiv:2503.19524v1`), Section 3.2.1
  (lines 897--963).

## Formalization notes

* Propositions 1 and 2 write "approximated by" (`\approx`), whereas `Real.lambertW` gives the
  exact quantile function on `(0, 1)`.
* Proposition 1 omits `c > 0`; at `c = 0`, `wlMeasure a b 0` reduces to `weibullMeasure b
  (a ^ (-(1 / b)))` while the `(b / c) * W(...)` expression vanishes by totalization.
* For `WL(a, b, c)` failure rate (`main.tex:904`), the bathtub shape for `0 < b < 1` also
  requires `0 < c`: at `c = 0`, `wlHazardRate a b 0` is strictly decreasing on `(0, ∞)` and
  `wlMeasure a b 0` is `IsDFR`.
* For `IW(a, b, c)`, line 928 writes `a, b, c ≥ 0` (which fails normalization at `b = 0` and
  degenerates at `a = 0`), and line 931 misprints `WL(a,b,c)` instead of `IW(a,b,c)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_19524

private lemma measurable_lambertW : Measurable Real.lambertW := by
  have heq : Real.lambertW = (Ici (-Real.exp (-1))).piecewise Real.lambertW
      (fun _ ↦ Classical.choice (inferInstance : Nonempty ℝ)) := by
    ext x
    by_cases hx : x ∈ Ici (-Real.exp (-1))
    · simp [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, Real.lambertW_def]
      refine Function.invFunOn_neg ?_
      rintro ⟨w, _, hw⟩
      have hle : -w ≤ Real.exp (-w - 1) := by
        simpa [sub_eq_add_neg, add_assoc] using Real.add_one_le_exp (-w - 1)
      have hmul : -w * Real.exp w ≤ Real.exp (-1) := by
        calc -w * Real.exp w
            ≤ Real.exp (-w - 1) * Real.exp w :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos w).le
          _ = Real.exp (-1) := by
              rw [← Real.exp_add]; congr 1; ring
      have hxlt : x < -Real.exp (-1) := not_le.mp (by simpa using hx)
      linarith
  rw [heq]
  exact Real.continuousOn_lambertW.measurable_piecewise continuousOn_const measurableSet_Ici

/-! ### 1. Lai--Xie--Murthy Modified Weibull Distribution `WL(a, b, c)` -/

section LaiXieMurthyWeibull

/-- Cumulative distribution function of the Lai--Xie--Murthy modified Weibull distribution
`WL(a, b, c)` with parameters `a, b > 0` and `c ≥ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def wlCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b * Real.exp (c * t))

/-- Function-level unfolding of `wlCdf`. -/
theorem wlCdf_def (a b c : ℝ) :
    wlCdf a b c = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b * Real.exp (c * t)) :=
  by rfl

/-- Pointwise evaluation of `wlCdf`. -/
@[simp]
theorem wlCdf_eq (a b c t : ℝ) :
    wlCdf a b c t = if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b * Real.exp (c * t)) :=
  by rfl

private lemma wlCdf_eq_exp_neg (a b c : ℝ) :
    wlCdf a b c =
      fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-(a * t ^ b * Real.exp (c * t))) := by
  ext t; rw [wlCdf_eq]; split_ifs <;> simp [neg_mul]

private lemma wlCumHazard_zero {a b c : ℝ} (hb : 0 < b) :
    a * (0 : ℝ) ^ b * Real.exp (c * 0) = 0 := by simp [Real.zero_rpow hb.ne']

private lemma wlCumHazard_monoOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    MonotoneOn (fun t ↦ a * t ^ b * Real.exp (c * t)) (Ici 0) := by
  intro x hx y hy hxy
  have h1 : x ^ b ≤ y ^ b := Real.rpow_le_rpow hx hxy hb.le
  have h2 : Real.exp (c * x) ≤ Real.exp (c * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hc)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 ha.le) h2 (Real.exp_pos _).le
    (mul_nonneg ha.le (Real.rpow_nonneg hy b))

private lemma wlCumHazard_continuousOn (a : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ContinuousOn (fun t ↦ a * t ^ b * Real.exp (c * t)) (Ici 0) := by
  have hpow : Continuous fun t : ℝ ↦ t ^ b := Real.continuous_rpow_const hb.le
  have hexp : Continuous fun t : ℝ ↦ Real.exp (c * t) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  exact ((continuous_const.mul hpow).mul hexp).continuousOn

private lemma wlCumHazard_tendsto_atTop {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun t ↦ a * t ^ b * Real.exp (c * t)) atTop atTop := by
  have hbase : Tendsto (fun t : ℝ ↦ a * t ^ b) atTop atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos ha).mpr (tendsto_rpow_atTop hb)
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hexp_ge : 1 ≤ Real.exp (c * t) := Real.one_le_exp (mul_nonneg hc ht)
  have hnn : 0 ≤ a * t ^ b := mul_nonneg ha.le (Real.rpow_nonneg ht b)
  calc a * t ^ b = (a * t ^ b) * 1 := (mul_one _).symm
    _ ≤ (a * t ^ b) * Real.exp (c * t) := mul_le_mul_of_nonneg_left hexp_ge hnn

/-- For `a, b > 0` and `c ≥ 0`, `wlCdf a b c` is a cumulative distribution function. -/
theorem isCdf_wlCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    IsCdf (wlCdf a b c) := by
  rw [wlCdf_eq_exp_neg]
  exact isCdf_exp_neg_Ici (wlCumHazard_zero hb) (wlCumHazard_monoOn ha hb hc)
    (wlCumHazard_continuousOn a hb c) (wlCumHazard_tendsto_atTop ha hb hc)

/-- For `a, b > 0` and `c ≥ 0`, `wlCdf a b c` is continuous on `ℝ`. -/
theorem continuous_wlCdf {a b c : ℝ} (hb : 0 < b) :
    Continuous (wlCdf a b c) := by
  rw [wlCdf_eq_exp_neg]
  exact continuous_exp_neg_Ici (wlCumHazard_zero hb) (wlCumHazard_continuousOn a hb c)

/-- For `a, b > 0` and `c ≥ 0`, `wlCdf a b c` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_wlCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    StrictMonoOn (wlCdf a b c) (Ici 0) := by
  intro x hx y hy hxy
  have hy_pos : 0 < y := hx.trans_lt hxy
  have hpow : x ^ b < y ^ b := Real.rpow_lt_rpow hx hxy hb
  have hexp : Real.exp (c * x) ≤ Real.exp (c * y) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy.le hc)
  have hH_lt : a * x ^ b * Real.exp (c * x) < a * y ^ b * Real.exp (c * y) := by
    calc a * x ^ b * Real.exp (c * x)
        ≤ a * x ^ b * Real.exp (c * y) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg ha.le (Real.rpow_nonneg hx b))
      _ < a * y ^ b * Real.exp (c * y) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hpow ha) (Real.exp_pos _)
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [wlCdf_eq, le_rfl, ↓reduceIte, not_le.mpr hy_pos, sub_pos, Real.exp_lt_one_iff]
    have hH_pos : 0 < a * y ^ b * Real.exp (c * y) :=
      mul_pos (mul_pos ha (Real.rpow_pos_of_pos hy_pos b)) (Real.exp_pos _)
    linarith
  · simp only [wlCdf_eq, not_le.mpr hx_pos, ↓reduceIte, not_le.mpr hy_pos, sub_lt_sub_iff_left,
      Real.exp_lt_exp]
    linarith

/-- Borel probability measure of the Lai--Xie--Murthy modified Weibull law `WL(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def wlMeasure (a b c : ℝ) : Measure ℝ :=
  measureOfCdf (wlCdf a b c)

/-- Definitional unfolding of `wlMeasure`. -/
theorem wlMeasure_def (a b c : ℝ) : wlMeasure a b c = measureOfCdf (wlCdf a b c) := by rfl

/-- `wlMeasure a b c` is a probability measure for `a, b > 0` and `c ≥ 0`. -/
theorem isProbabilityMeasure_wlMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    IsProbabilityMeasure (wlMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_wlCdf ha hb hc)

/-- `wlMeasure a b c` is atomless for `a, b > 0` and `c ≥ 0`. -/
theorem nullSingletonClass_wlMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    NullSingletonClass (wlMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_wlCdf ha hb hc) (continuous_wlCdf hb)

/-- The CDF of `wlMeasure a b c` equals `wlCdf a b c`. -/
theorem cdf_wlMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (cdf (wlMeasure a b c) : ℝ → ℝ) = wlCdf a b c :=
  cdf_measureOfCdf (isCdf_wlCdf ha hb hc)

/-- The survival function of `wlMeasure a b c`. -/
theorem survivalFun_wlMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (t : ℝ) :
    survivalFun (wlMeasure a b c) t =
      if t ≤ 0 then 1 else Real.exp (-a * t ^ b * Real.exp (c * t)) := by
  rw [wlMeasure_def, survivalFun_measureOfCdf (isCdf_wlCdf ha hb hc), wlCdf_eq]
  split_ifs <;> ring

/-- At `c = 0`, `wlMeasure a b 0` reduces to the two-parameter Weibull law
`weibullMeasure b (a ^ (-(1 / b)))`. -/
theorem wlMeasure_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    wlMeasure a b 0 = TauCeti.Probability.weibullMeasure b (a ^ (-(1 / b))) := by
  set s : ℝ := a ^ (-(1 / b))
  have hs : 0 < s := Real.rpow_pos_of_pos ha _
  let _ := isProbabilityMeasure_wlMeasure ha hb le_rfl
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hb hs
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [congrFun (cdf_wlMeasure ha hb le_rfl) t, TauCeti.Probability.cdf_weibullMeasure_eq hb hs t]
  by_cases ht : t ≤ 0
  · simp [ht]
  · have ht_pos : 0 < t := not_le.mp ht
    have hpow : (t / s) ^ b = a * t ^ b := by
      have hsb : s ^ b = a⁻¹ := by
        dsimp only [s]
        rw [← Real.rpow_mul ha.le, show -(1 / b) * b = -1 by field_simp [hb.ne'],
          Real.rpow_neg_one]
      rw [Real.div_rpow ht_pos.le hs.le, hsb, div_inv_eq_mul, mul_comm]
    simp only [wlCdf_eq, ht, ↓reduceIte, zero_mul, Real.exp_zero, mul_one, hpow, neg_mul]

/-- Closed-form Lambert `W` quantile function of `WL(a, b, c)` for `a, b, c > 0`
(Proposition 1). -/
@[nolint defsWithUnderscore]
noncomputable def wlQuantile (a b c u : ℝ) : ℝ :=
  (b / c) * Real.lambertW ((c / b) * ((-1 / a) * Real.log (1 - u)) ^ (1 / b))

/-- Function-level unfolding of `wlQuantile`. -/
theorem wlQuantile_def (a b c : ℝ) :
    wlQuantile a b c =
      fun u ↦ (b / c) * Real.lambertW ((c / b) * ((-1 / a) * Real.log (1 - u)) ^ (1 / b)) :=
  by rfl

/-- Pointwise evaluation of `wlQuantile`. -/
@[simp]
theorem wlQuantile_eq (a b c u : ℝ) :
    wlQuantile a b c u =
      (b / c) * Real.lambertW ((c / b) * ((-1 / a) * Real.log (1 - u)) ^ (1 / b)) :=
  by rfl

/-- **Proposition 1 (`main.tex:906-926`)**: for `a, b, c > 0` and `u ∈ (0, 1)`, the exact quantile
function of `wlMeasure a b c` is `wlQuantile a b c u`. -/
theorem quantile_wlMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (wlMeasure a b c).quantile u = wlQuantile a b c u := by
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have h1u_lt : 1 - u < 1 := by linarith [hu.1]
  have hr_pos : 0 < -Real.log (1 - u) := neg_pos.mpr (Real.log_neg h1u_pos h1u_lt)
  set q : ℝ := wlQuantile a b c u
  have harg_pos : 0 < (c / b) * ((-1 / a) * Real.log (1 - u)) ^ (1 / b) := by
    have hdiv : (-1 / a) * Real.log (1 - u) = (-Real.log (1 - u)) / a := by ring
    rw [hdiv]
    exact mul_pos (div_pos hc hb) (Real.rpow_pos_of_pos (div_pos hr_pos ha) _)
  have hq_pos : 0 < q := mul_pos (div_pos hb hc) (Real.lambertW_pos harg_pos)
  have hsolve : a * q ^ b * Real.exp (c * q) = -Real.log (1 - u) := by
    refine (lambertW_pow_exp_eq_iff ha hb hc hr_pos hq_pos.le).mpr ?_
    dsimp only [q, wlQuantile]
    rw [show (-1 / a) * Real.log (1 - u) = (-Real.log (1 - u)) / a by ring]
  have hcdf_q : wlCdf a b c q = u := by
    rw [wlCdf_eq, ite_eq_right (not_le.mpr hq_pos)]
    have hneg : -a * q ^ b * Real.exp (c * q) = Real.log (1 - u) := by linarith
    rw [hneg, Real.exp_log h1u_pos]
    ring
  refine quantile_measureOfCdf_eq (isCdf_wlCdf ha hb hc.le) (strictMonoOn_wlCdf ha hb hc.le)
    (fun x hx ↦ not_lt.mp fun hx0 ↦ by simp [wlCdf_eq, hx0.le] at hx) hu hcdf_q

/-- Inverse-transform simulation for `WL(a, b, c)`: `wlQuantile a b c` pushes forward `Unif(0, 1)`
to `wlMeasure a b c`. -/
theorem measurePreserving_wlQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (wlQuantile a b c) (volume.restrict (Ioo 0 1)) (wlMeasure a b c) := by
  let _ := isProbabilityMeasure_wlMeasure ha hb hc.le
  have hmeas_inner : Measurable fun u : ℝ ↦ (-1 / a) * Real.log (1 - u) :=
    measurable_const.mul (measurable_const.sub measurable_id).log
  have hmeas_rpow : Measurable fun x : ℝ ↦ x ^ (1 / b) :=
    (Real.continuous_rpow_const (one_div_pos.mpr hb).le).measurable
  have hmeas : Measurable (wlQuantile a b c) :=
    measurable_const.mul (measurable_lambertW.comp
      (measurable_const.mul (hmeas_rpow.comp hmeas_inner)))
  exact measurePreserving_of_eqOn_quantile hmeas fun u hu ↦ (quantile_wlMeasure ha hb hc hu).symm

/-- Failure (hazard) rate function `a * (b + c * t) * t ^ (b - 1) * exp (c * t)` of
`WL(a, b, c)` (`main.tex:904`). -/
@[nolint defsWithUnderscore]
noncomputable def wlHazardRate (a b c t : ℝ) : ℝ :=
  a * (b + c * t) * t ^ (b - 1) * Real.exp (c * t)

/-- Function-level unfolding of `wlHazardRate`. -/
theorem wlHazardRate_def (a b c : ℝ) :
    wlHazardRate a b c = fun t ↦ a * (b + c * t) * t ^ (b - 1) * Real.exp (c * t) :=
  by rfl

/-- Pointwise evaluation of `wlHazardRate`. -/
@[simp]
theorem wlHazardRate_eq (a b c t : ℝ) :
    wlHazardRate a b c t = a * (b + c * t) * t ^ (b - 1) * Real.exp (c * t) :=
  by rfl

private lemma hasDerivAt_wlCumHazard {a b c t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ ↦ a * y ^ b * Real.exp (c * y)) (wlHazardRate a b c t) t := by
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ b) (b * t ^ (b - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (c * y)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  have hmul := (hpow.const_mul a).mul hexp
  refine hmul.congr_deriv ?_
  have htb : t ^ b = t ^ (b - 1) * t := by
    rw [Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
  rw [wlHazardRate_eq, htb]
  ring

/-- Right-hand hazard rate of `wlMeasure a b c` on `(0, ∞)` (`main.tex:904`). -/
theorem hazardRate_wlMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    {t : ℝ} (ht : 0 < t) :
    hazardRate (wlMeasure a b c) t = wlHazardRate a b c t := by
  refine hazardRate_eq_of_survivalFun_exp_neg ?_ (hasDerivAt_wlCumHazard ht)
  filter_upwards [Ioi_mem_nhds ht] with y hy
  rw [survivalFun_wlMeasure ha hb hc y, ite_eq_right (not_le.mpr (mem_Ioi.mp hy))]
  congr 1
  ring

/-- Derivative of `wlHazardRate a b c` on `(0, ∞)`:
`d/dt wlHazardRate a b c t = a * t ^ (b - 2) * exp (c * t) * ((c * t + b) ^ 2 - b)`. -/
theorem hasDerivAt_wlHazardRate (a b c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (wlHazardRate a b c)
      (a * t ^ (b - 2) * Real.exp (c * t) * ((c * t + b) ^ 2 - b)) t := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * (b + c * y)) (a * c) t := by
    simpa using (((hasDerivAt_id t).const_mul c).const_add b).const_mul a
  have hpow : HasDerivAt (fun y : ℝ ↦ y ^ (b - 1)) ((b - 1) * t ^ (b - 2)) t := by
    rw [show b - 2 = (b - 1) - 1 by ring]
    exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (c * y)) (Real.exp (c * t) * c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).exp
  have hprod := (hlin.mul hpow).mul hexp
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · simp [wlHazardRate_eq]
  · simp only [Pi.mul_apply]
    have htb1 : t ^ (b - 1) = t ^ (b - 2) * t := by
      have h := Real.rpow_sub_one ht.ne' (b - 1)
      rw [show b - 1 - 1 = b - 2 by ring] at h
      rw [h, div_mul_cancel₀ _ ht.ne']
    rw [htb1]
    ring

private lemma continuousOn_wlHazardRate_Ioi (a b c : ℝ) :
    ContinuousOn (wlHazardRate a b c) (Ioi 0) := by
  rw [wlHazardRate_def]
  have hlin : ContinuousOn (fun t : ℝ ↦ a * (b + c * t)) (Ioi 0) := by fun_prop
  have hpow : ContinuousOn (fun t : ℝ ↦ t ^ (b - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (mem_Ioi.mp hx).ne'
  have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (c * t)) (Ioi 0) := by fun_prop
  exact (hlin.mul hpow).mul hexp

/-- For `a > 0`, `b ≥ 1`, and `c ≥ 0`, `wlHazardRate a b c` is monotone increasing on `(0, ∞)`. -/
theorem wlHazardRate_monotoneOn_of_one_le {a b c : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    MonotoneOn (wlHazardRate a b c) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (continuousOn_wlHazardRate_Ioi a b c)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ioi] at ht
    exact (hasDerivAt_wlHazardRate a b c ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at ht
    rw [(hasDerivAt_wlHazardRate a b c ht).deriv]
    have hpoly : 0 ≤ (c * t + b) ^ 2 - b := by
      have h1 : b ≤ b ^ 2 := by nlinarith
      have h2 : b ^ 2 ≤ (c * t + b) ^ 2 := by nlinarith [mul_nonneg hc (mem_Ioi.mp ht).le]
      linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg ha.le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
      (Real.exp_pos _).le) hpoly

/-- For `a > 0`, `b ≥ 1`, `c ≥ 0` with `b > 1 ∨ c > 0`, `wlHazardRate a b c` is strictly
increasing on `(0, ∞)`. -/
theorem wlHazardRate_strictMonoOn_of_one_le {a b c : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hc : 0 ≤ c)
    (hbc : 1 < b ∨ 0 < c) :
    StrictMonoOn (wlHazardRate a b c) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_wlHazardRate_Ioi a b c)
    fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [(hasDerivAt_wlHazardRate a b c ht_pos).deriv]
  have hpoly : 0 < (c * t + b) ^ 2 - b := by
    rcases hbc with hb1 | hc0
    · have h1 : b < b ^ 2 := by nlinarith
      have h2 : b ^ 2 ≤ (c * t + b) ^ 2 := by nlinarith [mul_nonneg hc ht_pos.le]
      linarith
    · have hct : 0 < c * t := mul_pos hc0 ht_pos
      have h1 : b ≤ b ^ 2 := by nlinarith
      have h2 : b ^ 2 < (c * t + b) ^ 2 := by nlinarith
      linarith
  exact mul_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos ht_pos _)) (Real.exp_pos _)) hpoly

private lemma hasDerivAt_cdf_wlMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cdf (wlMeasure a b c))
      (wlHazardRate a b c t * Real.exp (-a * t ^ b * Real.exp (c * t))) t := by
  have hev : (cdf (wlMeasure a b c) : ℝ → ℝ) =ᶠ[𝓝 t]
      fun y ↦ 1 - Real.exp (-(a * y ^ b * Real.exp (c * y))) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [congrFun (cdf_wlMeasure ha hb hc) y, wlCdf_eq, ite_eq_right (not_le.mpr (mem_Ioi.mp hy))]
    congr 2; ring
  have hd : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-(a * y ^ b * Real.exp (c * y))))
      (wlHazardRate a b c t * Real.exp (-a * t ^ b * Real.exp (c * t))) t := by
    refine ((hasDerivAt_wlCumHazard (a := a) (b := b) (c := c) ht).fun_neg.exp.const_sub
      1).congr_deriv ?_
    simp only [neg_mul, mul_neg, neg_neg]; ring
  exact hd.congr_of_eventuallyEq hev

/-- For `a > 0`, `b ≥ 1`, and `c ≥ 0`, `wlMeasure a b c` belongs to the `IsIFR` aging class
(`main.tex:904-905`). -/
theorem isIFR_wlMeasure {a b c : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hc : 0 ≤ c) :
    IsIFR (wlMeasure a b c) := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have hcont : Continuous (survivalFun (wlMeasure a b c)) := by
    have heq : survivalFun (wlMeasure a b c) = fun t ↦ 1 - wlCdf a b c t := by
      ext t; rw [survivalFun_def, congrFun (cdf_wlMeasure ha hb0 hc) t]
    rw [heq]
    exact continuous_const.sub (continuous_wlCdf hb0)
  let f : ℝ → ℝ := fun t ↦ wlHazardRate a b c t * Real.exp (-a * t ^ b * Real.exp (c * t))
  have hderiv : ∀ t, 0 < t → 0 < survivalFun (wlMeasure a b c) t →
      HasDerivAt (cdf (wlMeasure a b c)) (f t) t := fun t ht _ ↦
    hasDerivAt_cdf_wlMeasure ha hb0 hc ht
  refine (isIFR_iff_monotoneOn_hazard hcont.continuousOn hderiv).mpr ?_
  have heq : EqOn (fun t ↦ f t / survivalFun (wlMeasure a b c) t) (wlHazardRate a b c)
      {t : ℝ | 0 < t ∧ 0 < survivalFun (wlMeasure a b c) t} := fun t ht ↦ by
    dsimp only
    rw [survivalFun_wlMeasure ha hb0 hc t, ite_eq_right (not_le.mpr ht.1)]
    exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)
  have hmono : MonotoneOn (wlHazardRate a b c)
      {t : ℝ | 0 < t ∧ 0 < survivalFun (wlMeasure a b c) t} :=
    (wlHazardRate_monotoneOn_of_one_le ha hb hc).mono fun _ ht ↦ ht.1
  exact hmono.congr heq.symm

/-- Bathtub shape of `wlHazardRate a b c` for `a > 0`, `0 < b < 1`, and `c > 0`
(`main.tex:904-905`): `wlHazardRate a b c` is strictly decreasing on `(0, tStar]`, strictly
increasing on `[tStar, ∞)`, and attains a strict global minimum on `(0, ∞)` at
`tStar = (√b - b) / c`. -/
theorem wlHazardRate_bathtub {a b c : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (hc : 0 < c) :
    let tStar := (Real.sqrt b - b) / c
    0 < tStar ∧
      StrictAntiOn (wlHazardRate a b c) (Ioc 0 tStar) ∧
      StrictMonoOn (wlHazardRate a b c) (Ici tStar) ∧
      ∀ t > 0, t ≠ tStar → wlHazardRate a b c tStar < wlHazardRate a b c t := by
  intro tStar
  have hsqrt_gt : b < Real.sqrt b := by
    have hsqrt_lt : Real.sqrt b < 1 := by
      simpa using Real.sqrt_lt_sqrt hb0.le hb1
    have hmul : Real.sqrt b * Real.sqrt b < 1 * Real.sqrt b :=
      mul_lt_mul_of_pos_right hsqrt_lt (Real.sqrt_pos.mpr hb0)
    rwa [Real.mul_self_sqrt hb0.le, one_mul] at hmul
  have htStar_pos : 0 < tStar := div_pos (sub_pos.mpr hsqrt_gt) hc
  have hfactor : ∀ t : ℝ,
      (c * t + b) ^ 2 - b = c * (t - tStar) * (c * t + b + Real.sqrt b) := fun t ↦ by
    have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb0.le
    have hct : c * tStar = Real.sqrt b - b := mul_div_cancel₀ _ hc.ne'
    calc (c * t + b) ^ 2 - b
        = (c * t + b) ^ 2 - Real.sqrt b ^ 2 := by rw [hsq]
      _ = (c * t + b - Real.sqrt b) * (c * t + b + Real.sqrt b) := by ring
      _ = c * (t - tStar) * (c * t + b + Real.sqrt b) := by rw [mul_sub, hct]; ring
  have hanti : StrictAntiOn (wlHazardRate a b c) (Ioc 0 tStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 tStar)
      ((continuousOn_wlHazardRate_Ioi a b c).mono fun _ hx ↦ hx.1) fun t ht ↦ ?_
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_wlHazardRate a b c ht.1).deriv, hfactor t]
    have hsum_pos : 0 < c * t + b + Real.sqrt b := by
      linarith [mul_pos hc ht.1, Real.sqrt_pos.mpr hb0]
    have hpoly_neg : c * (t - tStar) * (c * t + b + Real.sqrt b) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc (sub_neg.mpr ht.2)) hsum_pos
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos ha (Real.rpow_pos_of_pos ht.1 _)) (Real.exp_pos _)) hpoly_neg
  have hmono : StrictMonoOn (wlHazardRate a b c) (Ici tStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici tStar)
      ((continuousOn_wlHazardRate_Ioi a b c).mono fun _ hx ↦ htStar_pos.trans_le hx)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := htStar_pos.trans (mem_Ioi.mp ht)
    rw [(hasDerivAt_wlHazardRate a b c ht_pos).deriv, hfactor t]
    have hsum_pos : 0 < c * t + b + Real.sqrt b := by
      linarith [mul_pos hc ht_pos, Real.sqrt_pos.mpr hb0]
    have hpoly_pos : 0 < c * (t - tStar) * (c * t + b + Real.sqrt b) :=
      mul_pos (mul_pos hc (sub_pos.mpr (mem_Ioi.mp ht))) hsum_pos
    exact mul_pos (mul_pos (mul_pos ha (Real.rpow_pos_of_pos ht_pos _)) (Real.exp_pos _))
      hpoly_pos
  refine ⟨htStar_pos, hanti, hmono, fun t ht hne ↦ ?_⟩
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · exact hanti ⟨ht, hlt.le⟩ ⟨htStar_pos, le_rfl⟩ hlt
  · exact absurd rfl hne
  · exact hmono self_mem_Ici hgt.le hgt

/-- At `c = 0` with `0 < b < 1`, `wlHazardRate a b 0` is strictly decreasing on `(0, ∞)`. -/
theorem wlHazardRate_strictAntiOn_of_zero {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) :
    StrictAntiOn (wlHazardRate a b 0) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [wlHazardRate_eq, zero_mul, add_zero, Real.exp_zero, mul_one]
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_neg hx hxy (sub_neg.mpr hb1)) (mul_pos ha hb0)

/-- At `c = 0` with `0 < b ≤ 1`, `wlMeasure a b 0` belongs to the `IsDFR` aging class. -/
theorem isDFR_wlMeasure_zero {a b : ℝ} (ha : 0 < a) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    IsDFR (wlMeasure a b 0) := by
  have hpos : ∀ t ≥ 0, 0 < survivalFun (wlMeasure a b 0) t := fun t _ ↦ by
    rw [survivalFun_wlMeasure ha hb0 le_rfl t]
    split_ifs <;> [exact zero_lt_one; exact Real.exp_pos _]
  have hcont : ContinuousOn (survivalFun (wlMeasure a b 0)) (Ici 0) := by
    have heq : survivalFun (wlMeasure a b 0) = fun t ↦ 1 - wlCdf a b 0 t := by
      ext t; rw [survivalFun_def, congrFun (cdf_wlMeasure ha hb0 le_rfl) t]
    rw [heq]
    exact (continuous_const.sub (continuous_wlCdf hb0)).continuousOn
  let f : ℝ → ℝ := fun t ↦ wlHazardRate a b 0 t * Real.exp (-a * t ^ b * Real.exp (0 * t))
  have hderiv : ∀ t > 0, HasDerivAt (cdf (wlMeasure a b 0)) (f t) t := fun t ht ↦
    hasDerivAt_cdf_wlMeasure ha hb0 le_rfl ht
  refine (isDFR_iff_antitoneOn_hazard hpos hcont hderiv).mpr ?_
  have heq : EqOn (fun t ↦ f t / survivalFun (wlMeasure a b 0) t) (wlHazardRate a b 0) (Ioi 0) :=
    fun t ht ↦ by
      dsimp only
      rw [survivalFun_wlMeasure ha hb0 le_rfl t, ite_eq_right (not_le.mpr ht)]
      exact mul_div_cancel_right₀ _ (Real.exp_ne_zero _)
  rcases hb1.eq_or_lt with rfl | hb_lt
  · have hconst : AntitoneOn (wlHazardRate a 1 0) (Ioi 0) := fun x _ y _ _ ↦ by
      simp [wlHazardRate_eq]
    exact hconst.congr heq.symm
  · exact (wlHazardRate_strictAntiOn_of_zero ha hb0 hb_lt).antitoneOn.congr heq.symm

end LaiXieMurthyWeibull

/-! ### 2. Inverse Modified Weibull Distribution `IW(a, b, c)` -/

section InverseModifiedWeibull

/-- Cumulative distribution function of the inverse modified Weibull distribution
`IW(a, b, c)` (`main.tex:928`). -/
@[nolint defsWithUnderscore]
noncomputable def iwCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else Real.exp (-(a / t) ^ b * Real.exp (c / t))

/-- Function-level unfolding of `iwCdf`. -/
theorem iwCdf_def (a b c : ℝ) :
    iwCdf a b c = fun t ↦ if t ≤ 0 then 0 else Real.exp (-(a / t) ^ b * Real.exp (c / t)) :=
  by rfl

/-- Pointwise evaluation of `iwCdf`. -/
@[simp]
theorem iwCdf_eq (a b c t : ℝ) :
    iwCdf a b c t = if t ≤ 0 then 0 else Real.exp (-(a / t) ^ b * Real.exp (c / t)) :=
  by rfl

private lemma iwCdf_eq_piecewise (a b c : ℝ) :
    iwCdf a b c =
      fun t ↦ if t ≤ 0 then 0 else 1 - (1 - Real.exp (-(a / t) ^ b * Real.exp (c / t))) := by
  ext t
  rw [iwCdf_eq]
  split_ifs <;> ring

private lemma iwCumHazard_antiOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    AntitoneOn (fun t ↦ (a / t) ^ b * Real.exp (c / t)) (Ioi 0) := by
  intro x hx y hy hxy
  have hdiv : a / y ≤ a / x := div_le_div_of_nonneg_left ha.le hx hxy
  have h1 : (a / y) ^ b ≤ (a / x) ^ b := Real.rpow_le_rpow (div_pos ha hy).le hdiv hb.le
  have hcdiv : c / y ≤ c / x := div_le_div_of_nonneg_left hc hx hxy
  have h2 : Real.exp (c / y) ≤ Real.exp (c / x) := Real.exp_le_exp.mpr hcdiv
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (Real.rpow_nonneg (div_pos ha hx).le b)

private lemma iwCumHazard_continuousOn_pos {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ContinuousOn (fun t ↦ (a / t) ^ b * Real.exp (c / t)) (Ioi 0) := by
  have hdiv : ContinuousOn (fun t : ℝ ↦ a / t) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ hx ↦ (mem_Ioi.mp hx).ne'
  have hpow : ContinuousOn (fun t : ℝ ↦ (a / t) ^ b) (Ioi 0) :=
    hdiv.rpow_const fun _ hx ↦ Or.inl (div_pos ha (mem_Ioi.mp hx)).ne'
  have hexp : ContinuousOn (fun t : ℝ ↦ Real.exp (c / t)) (Ioi 0) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun _ hx ↦ (mem_Ioi.mp hx).ne')
  exact hpow.mul hexp

private lemma iwSurvival_continuousOn {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    ContinuousOn (fun t ↦ 1 - Real.exp (-(a / t) ^ b * Real.exp (c / t))) (Ioi 0) := by
  have heq : (fun t ↦ 1 - Real.exp (-(a / t) ^ b * Real.exp (c / t))) =
      fun t ↦ 1 - Real.exp (-((a / t) ^ b * Real.exp (c / t))) := by
    ext t; ring_nf
  rw [heq]
  exact continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
    (iwCumHazard_continuousOn_pos ha b c).neg)

private lemma iwSurvival_tendsto_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    Tendsto (fun t ↦ 1 - Real.exp (-(a / t) ^ b * Real.exp (c / t))) (𝓝[>] 0) (𝓝 1) := by
  have hinv : Tendsto (fun t : ℝ ↦ a * t⁻¹) (𝓝[>] 0) atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos ha).mpr tendsto_inv_nhdsGT_zero
  have hrpow : Tendsto (fun t : ℝ ↦ (a / t) ^ b) (𝓝[>] 0) atTop := by
    simpa [Function.comp_def, div_eq_mul_inv] using (tendsto_rpow_atTop hb).comp hinv
  have hK : Tendsto (fun t : ℝ ↦ (a / t) ^ b * Real.exp (c / t)) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' (𝓝[>] 0) ?_ hrpow
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hnn : 0 ≤ (a / t) ^ b := Real.rpow_nonneg (div_pos ha (mem_Ioi.mp ht)).le b
    have hexp_ge : 1 ≤ Real.exp (c / t) :=
      Real.one_le_exp (div_nonneg hc (mem_Ioi.mp ht).le)
    calc (a / t) ^ b = (a / t) ^ b * 1 := (mul_one _).symm
      _ ≤ (a / t) ^ b * Real.exp (c / t) := mul_le_mul_of_nonneg_left hexp_ge hnn
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-(a / t) ^ b * Real.exp (c / t)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hK)
    simpa [Function.comp_def, neg_mul] using h
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero

private lemma iwSurvival_tendsto_atTop (a : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) :
    Tendsto (fun t ↦ 1 - Real.exp (-(a / t) ^ b * Real.exp (c / t))) atTop (𝓝 0) := by
  have hdiv (k : ℝ) : Tendsto (fun t : ℝ ↦ k / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hpow : Tendsto (fun t : ℝ ↦ (a / t) ^ b) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hb.ne'] using
      (Real.continuous_rpow_const hb.le).continuousAt.tendsto.comp (hdiv a)
  have hexp_c : Tendsto (fun t : ℝ ↦ Real.exp (c / t)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (hdiv c)
  have hK : Tendsto (fun t : ℝ ↦ (a / t) ^ b * Real.exp (c / t)) atTop (𝓝 0) := by
    simpa using hpow.mul hexp_c
  have hexp_one : Tendsto (fun t : ℝ ↦ Real.exp (-(a / t) ^ b * Real.exp (c / t)))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, neg_mul] using Real.continuous_exp.continuousAt.tendsto.comp hK.neg
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_one

/-- For `a, b > 0` and `c ≥ 0`, `iwCdf a b c` is a cumulative distribution function. -/
theorem isCdf_iwCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    IsCdf (iwCdf a b c) := by
  rw [iwCdf_eq_piecewise]
  refine isCdf_piecewise_Ioi_zero (fun x hx y hy hxy ↦ ?_) (iwSurvival_continuousOn ha b c)
    (iwSurvival_tendsto_zero ha hb hc) (iwSurvival_tendsto_atTop a hb c)
  have hle : Real.exp (-(a / x) ^ b * Real.exp (c / x)) ≤
      Real.exp (-(a / y) ^ b * Real.exp (c / y)) := by
    rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
    exact iwCumHazard_antiOn ha hb hc hx hy hxy
  linarith

/-- For `a, b > 0` and `c ≥ 0`, `iwCdf a b c` is continuous on `ℝ`. -/
theorem continuous_iwCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    Continuous (iwCdf a b c) := by
  rw [iwCdf_eq_piecewise]
  exact continuous_piecewise_Ioi_zero (iwSurvival_continuousOn ha b c)
    (iwSurvival_tendsto_zero ha hb hc)

/-- For `a, b > 0` and `c ≥ 0`, `iwCdf a b c` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_iwCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    StrictMonoOn (iwCdf a b c) (Ici 0) := by
  intro x hx y hy hxy
  have hy_pos : 0 < y := hx.trans_lt hxy
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [iwCdf_eq, le_rfl, ↓reduceIte, not_le.mpr hy_pos, Real.exp_pos]
  · have hdiv : a / y < a / x := div_lt_div_of_pos_left ha hx_pos hxy
    have h1 : (a / y) ^ b < (a / x) ^ b := Real.rpow_lt_rpow (div_pos ha hy_pos).le hdiv hb
    have h2 : Real.exp (c / y) ≤ Real.exp (c / x) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hc hx_pos hxy.le)
    have hK_lt : (a / y) ^ b * Real.exp (c / y) < (a / x) ^ b * Real.exp (c / x) := by
      calc (a / y) ^ b * Real.exp (c / y)
          < (a / x) ^ b * Real.exp (c / y) :=
            mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
        _ ≤ (a / x) ^ b * Real.exp (c / x) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (div_pos ha hx_pos).le b)
    simp only [iwCdf_eq, not_le.mpr hx_pos, ↓reduceIte, not_le.mpr hy_pos, Real.exp_lt_exp]
    linarith

/-- Borel probability measure of the inverse modified Weibull distribution `IW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def iwMeasure (a b c : ℝ) : Measure ℝ :=
  measureOfCdf (iwCdf a b c)

/-- Definitional unfolding of `iwMeasure`. -/
theorem iwMeasure_def (a b c : ℝ) : iwMeasure a b c = measureOfCdf (iwCdf a b c) := by rfl

/-- `iwMeasure a b c` is a probability measure for `a, b > 0` and `c ≥ 0`. -/
theorem isProbabilityMeasure_iwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    IsProbabilityMeasure (iwMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_iwCdf ha hb hc)

/-- `iwMeasure a b c` is atomless for `a, b > 0` and `c ≥ 0`. -/
theorem nullSingletonClass_iwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    NullSingletonClass (iwMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_iwCdf ha hb hc) (continuous_iwCdf ha hb hc)

/-- The CDF of `iwMeasure a b c` equals `iwCdf a b c`. -/
theorem cdf_iwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (cdf (iwMeasure a b c) : ℝ → ℝ) = iwCdf a b c :=
  cdf_measureOfCdf (isCdf_iwCdf ha hb hc)

/-- The survival function of `iwMeasure a b c`. -/
theorem survivalFun_iwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (t : ℝ) :
    survivalFun (iwMeasure a b c) t =
      if t ≤ 0 then 1 else 1 - Real.exp (-(a / t) ^ b * Real.exp (c / t)) := by
  rw [iwMeasure_def, survivalFun_measureOfCdf (isCdf_iwCdf ha hb hc), iwCdf_eq]
  split_ifs <;> ring

/-- Closed-form Lambert `W` quantile function of `IW(a, b, c)` for `a, b, c > 0`
(Proposition 2). -/
@[nolint defsWithUnderscore]
noncomputable def iwQuantile (a b c u : ℝ) : ℝ :=
  (c / b) * (Real.lambertW ((c / (b * a)) * (-Real.log u) ^ (1 / b)))⁻¹

/-- Function-level unfolding of `iwQuantile`. -/
theorem iwQuantile_def (a b c : ℝ) :
    iwQuantile a b c =
      fun u ↦ (c / b) * (Real.lambertW ((c / (b * a)) * (-Real.log u) ^ (1 / b)))⁻¹ :=
  by rfl

/-- Pointwise evaluation of `iwQuantile`. -/
@[simp]
theorem iwQuantile_eq (a b c u : ℝ) :
    iwQuantile a b c u =
      (c / b) * (Real.lambertW ((c / (b * a)) * (-Real.log u) ^ (1 / b)))⁻¹ :=
  by rfl

/-- **Proposition 2 (`main.tex:930-957`)**: for `a, b, c > 0` and `u ∈ (0, 1)`, the exact quantile
function of `iwMeasure a b c` is `iwQuantile a b c u`. -/
theorem quantile_iwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (iwMeasure a b c).quantile u = iwQuantile a b c u := by
  have hr_pos : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  set q : ℝ := iwQuantile a b c u
  have harg_pos : 0 < (c / (b * a)) * (-Real.log u) ^ (1 / b) :=
    mul_pos (div_pos hc (mul_pos hb ha)) (Real.rpow_pos_of_pos hr_pos _)
  have hq_pos : 0 < q := mul_pos (div_pos hc hb) (inv_pos.mpr (Real.lambertW_pos harg_pos))
  have hsolve : (a / q) ^ b * Real.exp (c / q) = -Real.log u :=
    (lambertW_inv_pow_exp_eq_iff ha hb hc hr_pos hq_pos).mpr rfl
  have hcdf_q : iwCdf a b c q = u := by
    rw [iwCdf_eq, ite_eq_right (not_le.mpr hq_pos)]
    have hneg : -(a / q) ^ b * Real.exp (c / q) = Real.log u := by linarith
    rw [hneg, Real.exp_log hu.1]
  refine quantile_measureOfCdf_eq (isCdf_iwCdf ha hb hc.le) (strictMonoOn_iwCdf ha hb hc.le)
    (fun x hx ↦ not_lt.mp fun hx0 ↦ by simp [iwCdf_eq, hx0.le] at hx) hu hcdf_q

/-- Inverse-transform simulation for `IW(a, b, c)`: `iwQuantile a b c` pushes forward `Unif(0, 1)`
to `iwMeasure a b c`. -/
theorem measurePreserving_iwQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (iwQuantile a b c) (volume.restrict (Ioo 0 1)) (iwMeasure a b c) := by
  let _ := isProbabilityMeasure_iwMeasure ha hb hc.le
  have hmeas_rpow : Measurable fun x : ℝ ↦ x ^ (1 / b) :=
    (Real.continuous_rpow_const (one_div_pos.mpr hb).le).measurable
  have hmeas_W : Measurable fun u : ℝ ↦
      Real.lambertW ((c / (b * a)) * (-Real.log u) ^ (1 / b)) :=
    measurable_lambertW.comp
      (measurable_const.mul (hmeas_rpow.comp (measurable_id.log.neg)))
  have hmeas : Measurable (iwQuantile a b c) :=
    measurable_const.mul hmeas_W.inv
  exact measurePreserving_of_eqOn_quantile hmeas fun u hu ↦ (quantile_iwMeasure ha hb hc hu).symm

end InverseModifiedWeibull

/-! ### 3. Xie--Lai Three-Parameter Weibull Distribution `XLW(a, b, c)` -/

section XieLaiWeibull

/-- Cumulative distribution function of the Xie--Lai three-parameter Weibull distribution
`XLW(a, b, c)` (`main.tex:959-963`) with `a ≥ 0`, `b > 1`, and `c > 0`. -/
@[nolint defsWithUnderscore]
noncomputable def xlwCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (-(a * t) ^ b - (a * t) ^ (1 / b) - c * t)

/-- Function-level unfolding of `xlwCdf`. -/
theorem xlwCdf_def (a b c : ℝ) :
    xlwCdf a b c =
      fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-(a * t) ^ b - (a * t) ^ (1 / b) - c * t) :=
  by rfl

/-- Pointwise evaluation of `xlwCdf`. -/
@[simp]
theorem xlwCdf_eq (a b c t : ℝ) :
    xlwCdf a b c t =
      if t ≤ 0 then 0 else 1 - Real.exp (-(a * t) ^ b - (a * t) ^ (1 / b) - c * t) :=
  by rfl

private lemma xlwCdf_eq_exp_neg (a b c : ℝ) :
    xlwCdf a b c =
      fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-((a * t) ^ b + (a * t) ^ (1 / b) + c * t)) := by
  ext t; rw [xlwCdf_eq]; split_ifs
  · rfl
  · congr 2; ring

private lemma xlwCumHazard_zero (a : ℝ) {b : ℝ} (hb : 1 < b) (c : ℝ) :
    (a * 0) ^ b + (a * 0) ^ (1 / b) + c * 0 = 0 := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  simp [Real.zero_rpow hb0.ne', Real.zero_rpow (inv_ne_zero hb0.ne')]

private lemma xlwCumHazard_monoOn {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c) :
    MonotoneOn (fun t ↦ (a * t) ^ b + (a * t) ^ (1 / b) + c * t) (Ici 0) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  intro x hx y hy hxy
  have hax : 0 ≤ a * x := mul_nonneg ha hx
  have haxy : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have h1 : (a * x) ^ b ≤ (a * y) ^ b := Real.rpow_le_rpow hax haxy hb0.le
  have h2 : (a * x) ^ (1 / b) ≤ (a * y) ^ (1 / b) :=
    Real.rpow_le_rpow hax haxy (one_div_pos.mpr hb0).le
  have h3 : c * x ≤ c * y := mul_le_mul_of_nonneg_left hxy hc.le
  linarith

private lemma xlwCumHazard_continuousOn (a : ℝ) {b : ℝ} (hb : 1 < b) (c : ℝ) :
    ContinuousOn (fun t ↦ (a * t) ^ b + (a * t) ^ (1 / b) + c * t) (Ici 0) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have h1 : Continuous fun t : ℝ ↦ (a * t) ^ b :=
    (Real.continuous_rpow_const hb0.le).comp (continuous_const.mul continuous_id)
  have h2 : Continuous fun t : ℝ ↦ (a * t) ^ (1 / b) :=
    (Real.continuous_rpow_const (one_div_pos.mpr hb0).le).comp
      (continuous_const.mul continuous_id)
  exact ((h1.add h2).add (continuous_const.mul continuous_id)).continuousOn

private lemma xlwCumHazard_tendsto_atTop {a : ℝ} (ha : 0 ≤ a) {b c : ℝ} (hc : 0 < c) :
    Tendsto (fun t ↦ (a * t) ^ b + (a * t) ^ (1 / b) + c * t) atTop atTop := by
  have hbase : Tendsto (fun t : ℝ ↦ c * t) atTop atTop :=
    (Filter.tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hax : 0 ≤ a * t := mul_nonneg ha ht
  have h1 : 0 ≤ (a * t) ^ b := Real.rpow_nonneg hax b
  have h2 : 0 ≤ (a * t) ^ (1 / b) := Real.rpow_nonneg hax (1 / b)
  linarith

/-- For `a ≥ 0`, `b > 1`, and `c > 0`, `xlwCdf a b c` is a cumulative distribution function. -/
theorem isCdf_xlwCdf {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c) :
    IsCdf (xlwCdf a b c) := by
  rw [xlwCdf_eq_exp_neg]
  exact isCdf_exp_neg_Ici (xlwCumHazard_zero a hb c) (xlwCumHazard_monoOn ha hb hc)
    (xlwCumHazard_continuousOn a hb c) (xlwCumHazard_tendsto_atTop ha hc)

/-- For `a ≥ 0`, `b > 1`, and `c > 0`, `xlwCdf a b c` is continuous on `ℝ`. -/
theorem continuous_xlwCdf {a b : ℝ} (hb : 1 < b) (c : ℝ) :
    Continuous (xlwCdf a b c) := by
  rw [xlwCdf_eq_exp_neg]
  exact continuous_exp_neg_Ici (xlwCumHazard_zero a hb c) (xlwCumHazard_continuousOn a hb c)

/-- For `a ≥ 0`, `b > 1`, and `c > 0`, `xlwCdf a b c` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_xlwCdf {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c) :
    StrictMonoOn (xlwCdf a b c) (Ici 0) := by
  intro x hx y hy hxy
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hy_pos : 0 < y := hx.trans_lt hxy
  have hax : 0 ≤ a * x := mul_nonneg ha hx
  have haxy : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy.le ha
  have h1 : (a * x) ^ b ≤ (a * y) ^ b := Real.rpow_le_rpow hax haxy hb0.le
  have h2 : (a * x) ^ (1 / b) ≤ (a * y) ^ (1 / b) :=
    Real.rpow_le_rpow hax haxy (one_div_pos.mpr hb0).le
  have h3 : c * x < c * y := mul_lt_mul_of_pos_left hxy hc
  have hH_lt : (a * x) ^ b + (a * x) ^ (1 / b) + c * x <
      (a * y) ^ b + (a * y) ^ (1 / b) + c * y := by linarith
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [xlwCdf_eq, le_rfl, ↓reduceIte, not_le.mpr hy_pos, sub_pos, Real.exp_lt_one_iff]
    have hHy_pos : 0 < (a * y) ^ b + (a * y) ^ (1 / b) + c * y := by
      have ha1 : 0 ≤ (a * y) ^ b := Real.rpow_nonneg (mul_nonneg ha hy) b
      have ha2 : 0 ≤ (a * y) ^ (1 / b) := Real.rpow_nonneg (mul_nonneg ha hy) (1 / b)
      linarith [mul_pos hc hy_pos]
    linarith
  · simp only [xlwCdf_eq, not_le.mpr hx_pos, ↓reduceIte, not_le.mpr hy_pos, sub_lt_sub_iff_left,
      Real.exp_lt_exp]
    linarith

/-- Borel probability measure of the Xie--Lai three-parameter Weibull distribution
`XLW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def xlwMeasure (a b c : ℝ) : Measure ℝ :=
  measureOfCdf (xlwCdf a b c)

/-- Definitional unfolding of `xlwMeasure`. -/
theorem xlwMeasure_def (a b c : ℝ) : xlwMeasure a b c = measureOfCdf (xlwCdf a b c) := by rfl

/-- `xlwMeasure a b c` is a probability measure for `a ≥ 0`, `b > 1`, and `c > 0`. -/
theorem isProbabilityMeasure_xlwMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c) :
    IsProbabilityMeasure (xlwMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_xlwCdf ha hb hc)

/-- `xlwMeasure a b c` is atomless for `a ≥ 0`, `b > 1`, and `c > 0`. -/
theorem nullSingletonClass_xlwMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c) :
    NullSingletonClass (xlwMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_xlwCdf ha hb hc) (continuous_xlwCdf hb c)

/-- The CDF of `xlwMeasure a b c` equals `xlwCdf a b c`. -/
theorem cdf_xlwMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c) :
    (cdf (xlwMeasure a b c) : ℝ → ℝ) = xlwCdf a b c :=
  cdf_measureOfCdf (isCdf_xlwCdf ha hb hc)

/-- The survival function of `xlwMeasure a b c`. -/
theorem survivalFun_xlwMeasure {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c) (t : ℝ) :
    survivalFun (xlwMeasure a b c) t =
      if t ≤ 0 then 1 else Real.exp (-(a * t) ^ b - (a * t) ^ (1 / b) - c * t) := by
  rw [xlwMeasure_def, survivalFun_measureOfCdf (isCdf_xlwCdf ha hb hc), xlwCdf_eq]
  split_ifs <;> ring

/-- Every interior quantile of `xlwMeasure a b c` is strictly positive. -/
theorem quantile_xlwMeasure_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    0 < (xlwMeasure a b c).quantile u := by
  have hF := isCdf_xlwCdf ha hb hc
  rw [← genInvCdf_cdf, cdf_xlwMeasure ha hb hc, hF.lt_genInvCdf_iff hu.1 hu.2]
  simp [xlwCdf_eq, hu.1]

/-- Exact implicit characterization of the quantile function of `XLW(a, b, c)`:
for `u ∈ (0, 1)` and `q > 0`,
`quantile u = q ↔ (a * q)^b + (a * q)^(1/b) + c * q = -log (1 - u)`. -/
theorem quantile_xlwMeasure_eq_iff {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c)
    {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : 0 < q) :
    (xlwMeasure a b c).quantile u = q ↔
      (a * q) ^ b + (a * q) ^ (1 / b) + c * q = -Real.log (1 - u) := by
  have hF := isCdf_xlwCdf ha hb hc
  have hcont := continuous_xlwCdf (a := a) hb c
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  constructor
  · intro hquant
    have happly : xlwCdf a b c q = u := by
      have h := hF.apply_genInvCdf hcont hu.1 hu.2
      rwa [← hF.quantile_measure, ← measureOfCdf_eq hF, ← xlwMeasure_def, hquant] at h
    rw [xlwCdf_eq, ite_eq_right (not_le.mpr hq)] at happly
    have hexp : Real.exp (-(a * q) ^ b - (a * q) ^ (1 / b) - c * q) = 1 - u := by linarith
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    linarith
  · intro heq
    have hcdf_q : xlwCdf a b c q = u := by
      rw [xlwCdf_eq, ite_eq_right (not_le.mpr hq)]
      have hneg : -(a * q) ^ b - (a * q) ^ (1 / b) - c * q = Real.log (1 - u) := by linarith
      rw [hneg, Real.exp_log h1u]
      ring
    refine quantile_measureOfCdf_eq hF (strictMonoOn_xlwCdf ha hb hc)
      (fun x hx ↦ not_lt.mp fun hx0 ↦ by simp [xlwCdf_eq, hx0.le] at hx) hu hcdf_q

/-- The quantile function `(xlwMeasure a b c).quantile u` solves the `XLW(a, b, c)` equation
`(a * q)^b + (a * q)^(1/b) + c * q = -log (1 - u)` for every `u ∈ (0, 1)`. -/
theorem xlwQuantile_equation {a b c : ℝ} (ha : 0 ≤ a) (hb : 1 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (a * (xlwMeasure a b c).quantile u) ^ b + (a * (xlwMeasure a b c).quantile u) ^ (1 / b) +
        c * (xlwMeasure a b c).quantile u =
      -Real.log (1 - u) :=
  (quantile_xlwMeasure_eq_iff ha hb hc hu (quantile_xlwMeasure_pos ha hb hc hu)).mp rfl

/-- At `a = 0`, `xlwMeasure 0 b c` specializes to the exponential distribution `expMeasure c`. -/
theorem xlwMeasure_zero_left {b c : ℝ} (hb : 1 < b) (hc : 0 < c) :
    xlwMeasure 0 b c = expMeasure c := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  let _ := isProbabilityMeasure_xlwMeasure le_rfl hb hc
  let _ := isProbabilityMeasure_expMeasure hc
  refine Measure.eq_of_cdf _ _ ?_
  ext t
  rw [congrFun (cdf_xlwMeasure le_rfl hb hc) t, cdf_expMeasure_eq hc]
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · simp [xlwCdf_eq, ht_neg.le, not_le.mpr ht_neg]
  · simp [xlwCdf_eq]
  · simp [xlwCdf_eq, not_le.mpr ht_pos, ht_pos.le, Real.zero_rpow hb0.ne',
      Real.zero_rpow (inv_ne_zero hb0.ne')]

end XieLaiWeibull

end Papers.arxiv_2503_19524
