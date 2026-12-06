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
public import Papers.arxiv_2503_19524.IntractableWeibullThree
public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Statistics.Survival.ReversedHazard
public import TauCeti.Probability.Distributions.Kumaraswamy.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Four- and Five-Parameter Weibull Distributions Without Elementary Closed-Form Quantiles

Formalization of Sections 3.2.2--3.2.3 of `main.tex`
(`arXiv:2503.19524v1`) under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

1. **`GMW(a, b, c, d)`** (Carrasco--Ortega--Cordeiro, 2008): CDF, `gmwMeasure`,
   `gmwMeasure a b c d = propRevHazardMeasure (wlMeasure a c b) d`, `gmwQuantile` & simulation
   (Proposition 3).
2. **`SMW(a, b, c, d)`** (Shifted Modified Weibull): CDF, `smwMeasure`, shift identity
   `smwMeasure a b c d = (wlMeasure (a ^ b) b c).map (· + d)`, `smwQuantile` & simulation
   (Proposition 4).
3. **`AW(a, b, c, d)`** (Xie--Lai Additive Weibull, 1996): CDF, continuity, strict monotonicity,
   `awMeasure`, and implicit quantile equation.
4. **`NK(a, b, c, d)`** (Nadarajah--Kotz Weibull, 2005): CDF, continuity, strict monotonicity,
   `nkMeasure`, and implicit quantile equation.
5. **`KMW(a, b, c, d, μ)`** (Kumaraswamy Modified Weibull): CDF, Kumaraswamy--`WL` composition,
   `kmwMeasure`, `kmwQuantile` & simulation (Proposition 5).
6. **`W_5(a, b, c, d, e)`** (Phani Five-Parameter Weibull, 1987): CDF, continuity, strict
   monotonicity on `(a, b)`, `w5Measure`, implicit quantile equation, and `d = e` Kies reduction.

## Source correspondence

* `main.tex` (`arXiv:2503.19524v1`), Sections 3.2.2--3.2.3
  (lines 964--1067).

## Formalization notes

* Propositions 3, 4, and 5 write `\approx`, whereas `Real.lambertW` gives exact quantiles on
  `(0, 1)`.
* For `SMW(a, b, c, d)`, line 995 states `a, b, c, d ≥ 0` (degenerating at `a = 0`, `b = 0`, or
  `c = 0`), and the proof of Proposition 4 (lines 1008, 1012, 1016) misprints `(c / a)(t - d)` in
  the exponent instead of `(c / b)(t - d)`, while line 998 is exact.
* For `AW(a, b, c, d)`, line 1028 writes `a, b, c, d > 0` then `a, b, c, d ≥ 0` (failing
  normalization when `a = c = 0` or `b = d = 0`, and jumping when `c > 0, d = 0`).
* For `NK(a, b, c, d)`, line 1029 states `a, d > 0, b, c ≥ 0`, failing normalization at `c = 0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_19524

private lemma measurable_lambertW : Measurable Real.lambertW := by
  have heq : Real.lambertW = (Ici (-Real.exp (-1))).piecewise Real.lambertW
      (fun _ ↦ Classical.choice (inferInstance : Nonempty ℝ)) := by
    ext x; by_cases hx : x ∈ Ici (-Real.exp (-1))
    · simp [Set.piecewise_eq_of_mem _ _ _ hx]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, Real.lambertW_def]
      refine Function.invFunOn_neg ?_; rintro ⟨w, _, hw⟩
      have hle : -w ≤ Real.exp (-w - 1) := by
        simpa [sub_eq_add_neg, add_assoc] using Real.add_one_le_exp (-w - 1)
      have hmul : -w * Real.exp w ≤ Real.exp (-1) := calc
        -w * Real.exp w ≤ Real.exp (-w - 1) * Real.exp w :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos w).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
      linarith [not_le.mp (by simpa using hx : ¬ -Real.exp (-1) ≤ x)]
  rw [heq]
  exact Real.continuousOn_lambertW.measurable_piecewise continuousOn_const measurableSet_Ici

private lemma rpow_inv_rpow_of_nonneg {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    (x ^ (1 / r)) ^ r = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hr.ne', Real.rpow_one]

private lemma wlCdf_wlQuantile {a b c u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hu : u ∈ Ioo 0 1) : wlCdf a b c (wlQuantile a b c u) = u := by
  have hF := isCdf_wlCdf ha hb hc.le
  have h := hF.apply_genInvCdf (continuous_wlCdf hb) hu.1 hu.2
  rwa [← hF.quantile_measure, ← measureOfCdf_eq hF, ← wlMeasure_def,
    quantile_wlMeasure ha hb hc hu] at h

private lemma quantile_exp_neg_pos {F : ℝ → ℝ} (H : ℝ → ℝ) (hF : IsCdf F)
    (hFeq : ∀ t, F t = if t ≤ 0 then 0 else 1 - Real.exp (-H t))
    {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < (measureOfCdf F).quantile u := by
  rw [← genInvCdf_cdf, cdf_measureOfCdf hF, hF.lt_genInvCdf_iff hu.1 hu.2, hFeq 0]; simp [hu.1]

private lemma quantile_exp_neg_eq_iff {F : ℝ → ℝ} (H : ℝ → ℝ) (hF : IsCdf F)
    (hcont : Continuous F) (hmono : StrictMonoOn F (Ici 0))
    (hFeq : ∀ t, F t = if t ≤ 0 then 0 else 1 - Real.exp (-H t))
    {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : 0 < q) :
    (measureOfCdf F).quantile u = q ↔ H q = -Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  constructor
  · intro hquant
    have happly : F q = u := by
      have h := hF.apply_genInvCdf hcont hu.1 hu.2
      rwa [← hF.quantile_measure, ← measureOfCdf_eq hF, hquant] at h
    rw [hFeq q, ite_eq_right (not_le.mpr hq)] at happly
    have hlog := congrArg Real.log (show Real.exp (-H q) = 1 - u by linarith)
    rw [Real.log_exp] at hlog; linarith
  · intro heq
    have hcdf_q : F q = u := by
      rw [hFeq q, ite_eq_right (not_le.mpr hq), show -H q = Real.log (1 - u) by linarith,
        Real.exp_log h1u]; ring
    exact quantile_measureOfCdf_eq hF hmono
      (fun x hx ↦ not_lt.mp fun hx0 ↦ by simp [hFeq x, hx0.le] at hx) hu hcdf_q

/-! ### 1. Generalized Modified Weibull Distribution `GMW(a, b, c, d)` -/

section GeneralizedModifiedWeibull

/-- Cumulative distribution function of `GMW(a, b, c, d)` (`a, b, c, d > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def gmwCdf (a b c d t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (1 - Real.exp (-a * t ^ c * Real.exp (b * t))) ^ d
/-- Function-level unfolding of `gmwCdf`. -/
theorem gmwCdf_def (a b c d : ℝ) : gmwCdf a b c d = fun t ↦
    if t ≤ 0 then 0 else (1 - Real.exp (-a * t ^ c * Real.exp (b * t))) ^ d := by rfl
/-- Pointwise evaluation of `gmwCdf`. -/
@[simp] theorem gmwCdf_eq (a b c d t : ℝ) : gmwCdf a b c d t =
    if t ≤ 0 then 0 else (1 - Real.exp (-a * t ^ c * Real.exp (b * t))) ^ d := by rfl

/-- Relation between `gmwCdf a b c d` and the Lai--Xie--Murthy CDF `wlCdf a c b`. -/
theorem gmwCdf_eq_wlCdf_rpow {a b c d : ℝ} (hd : 0 < d) (t : ℝ) :
    gmwCdf a b c d t = (wlCdf a c b t) ^ d := by
  by_cases ht : t ≤ 0 <;> simp [gmwCdf_eq, wlCdf_eq, ht, Real.zero_rpow hd.ne']

/-- `gmwCdf a b c d` is a valid cumulative distribution function for `a, b, c, d > 0`. -/
theorem isCdf_gmwCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    IsCdf (gmwCdf a b c d) := by
  rw [show gmwCdf a b c d = fun t ↦ (wlCdf a c b t) ^ d from funext (gmwCdf_eq_wlCdf_rpow hd)]
  exact (isCdf_wlCdf ha hc hb.le).comp_isDistortionFun (isDistortionFun_rpow hd)

/-- `gmwCdf a b c d` is continuous on `ℝ` for `c, d > 0`. -/
theorem continuous_gmwCdf {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Continuous (gmwCdf a b c d) := by
  rw [show gmwCdf a b c d = fun t ↦ (wlCdf a c b t) ^ d from funext (gmwCdf_eq_wlCdf_rpow hd)]
  exact (Real.continuous_rpow_const hd.le).comp (continuous_wlCdf hc)

/-- `gmwCdf a b c d` is strictly increasing on `[0, ∞)` for `a, b, c, d > 0`. -/
theorem strictMonoOn_gmwCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    StrictMonoOn (gmwCdf a b c d) (Ici 0) := fun x hx y hy hxy ↦ by
  rw [gmwCdf_eq_wlCdf_rpow hd, gmwCdf_eq_wlCdf_rpow hd]
  exact Real.rpow_lt_rpow ((isCdf_wlCdf ha hc hb.le).nonneg x)
    (strictMonoOn_wlCdf ha hc hb.le hx hy hxy) hd

/-- Borel probability measure of `GMW(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def gmwMeasure (a b c d : ℝ) : Measure ℝ := measureOfCdf (gmwCdf a b c d)
/-- Definitional unfolding of `gmwMeasure`. -/
theorem gmwMeasure_def (a b c d : ℝ) :
    gmwMeasure a b c d = measureOfCdf (gmwCdf a b c d) := by rfl
/-- `gmwMeasure a b c d` is a probability measure for `a, b, c, d > 0`. -/
theorem isProbabilityMeasure_gmwMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : IsProbabilityMeasure (gmwMeasure a b c d) :=
  isProbabilityMeasure_measureOfCdf (isCdf_gmwCdf ha hb hc hd)
/-- `gmwMeasure a b c d` is atomless for `a, b, c, d > 0`. -/
theorem nullSingletonClass_gmwMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : NullSingletonClass (gmwMeasure a b c d) :=
  nullSingletonClass_measureOfCdf (isCdf_gmwCdf ha hb hc hd) (continuous_gmwCdf hc hd)
/-- The CDF of `gmwMeasure a b c d` equals `gmwCdf a b c d`. -/
theorem cdf_gmwMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (cdf (gmwMeasure a b c d) : ℝ → ℝ) = gmwCdf a b c d :=
  cdf_measureOfCdf (isCdf_gmwCdf ha hb hc hd)
/-- The survival function of `gmwMeasure a b c d`. -/
theorem survivalFun_gmwMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (t : ℝ) : survivalFun (gmwMeasure a b c d) t =
      if t ≤ 0 then 1 else 1 - (1 - Real.exp (-a * t ^ c * Real.exp (b * t))) ^ d := by
  rw [gmwMeasure_def, survivalFun_measureOfCdf (isCdf_gmwCdf ha hb hc hd), gmwCdf_eq]
  split_ifs <;> ring

/-- Exact bridge: `gmwMeasure a b c d = propRevHazardMeasure (wlMeasure a c b) d`. -/
theorem gmwMeasure_eq_propRevHazardMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    gmwMeasure a b c d = propRevHazardMeasure (wlMeasure a c b) d := by
  let _ := isProbabilityMeasure_wlMeasure ha hc hb.le
  let _ := isProbabilityMeasure_gmwMeasure ha hb hc hd
  let _ := isProbabilityMeasure_propRevHazardMeasure (μ := wlMeasure a c b) hd
  refine Measure.eq_of_cdf _ _ (by ext t; rw [congrFun (cdf_gmwMeasure ha hb hc hd) t,
    cdf_propRevHazardMeasure hd, congrFun (cdf_wlMeasure ha hc hb.le) t,
    gmwCdf_eq_wlCdf_rpow hd])

/-- Closed-form Lambert `W` quantile function of `GMW(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def gmwQuantile (a b c d u : ℝ) : ℝ :=
  (c / b) * Real.lambertW ((b / c) * ((-1 / a) * Real.log (1 - u ^ (1 / d))) ^ (1 / c))
/-- Function-level unfolding of `gmwQuantile`. -/
theorem gmwQuantile_def (a b c d : ℝ) : gmwQuantile a b c d = fun u ↦ (c / b) *
    Real.lambertW ((b / c) * ((-1 / a) * Real.log (1 - u ^ (1 / d))) ^ (1 / c)) := by rfl
/-- Pointwise evaluation of `gmwQuantile`. -/
@[simp] theorem gmwQuantile_eq (a b c d u : ℝ) : gmwQuantile a b c d u = (c / b) *
    Real.lambertW ((b / c) * ((-1 / a) * Real.log (1 - u ^ (1 / d))) ^ (1 / c)) := by rfl

/-- **Proposition 3**: exact quantile identity for `GMW(a, b, c, d)` on `(0, 1)`. -/
theorem quantile_gmwMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (gmwMeasure a b c d).quantile u = gmwQuantile a b c d u := by
  set v : ℝ := u ^ (1 / d)
  have hv : v ∈ Ioo 0 1 := ⟨Real.rpow_pos_of_pos hu.1 _,
    Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hd)⟩
  have hcdf_q : gmwCdf a b c d (gmwQuantile a b c d u) = u := by
    rw [gmwCdf_eq_wlCdf_rpow hd,
      show gmwQuantile a b c d u = wlQuantile a c b v by rw [gmwQuantile_eq, wlQuantile_eq],
      wlCdf_wlQuantile ha hc hb hv]
    exact rpow_inv_rpow_of_nonneg hu.1.le hd
  refine quantile_measureOfCdf_eq (isCdf_gmwCdf ha hb hc hd) (strictMonoOn_gmwCdf ha hb hc hd)
    (fun x hx ↦ not_lt.mp fun hx0 ↦ by simp [gmwCdf_eq, hx0.le] at hx) hu hcdf_q

/-- Inverse-transform simulation for `GMW(a, b, c, d)` from `Unif(0, 1)`. -/
theorem measurePreserving_gmwQuantile {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    MeasurePreserving (gmwQuantile a b c d) (volume.restrict (Ioo 0 1)) (gmwMeasure a b c d) := by
  let _ := isProbabilityMeasure_gmwMeasure ha hb hc hd
  have hmeas : Measurable (gmwQuantile a b c d) := measurable_const.mul (measurable_lambertW.comp
    (measurable_const.mul ((measurable_const.mul
      (measurable_const.sub (measurable_id.pow_const (1 / d))).log).pow_const (1 / c))))
  exact measurePreserving_of_eqOn_quantile hmeas
    fun u hu ↦ (quantile_gmwMeasure ha hb hc hd hu).symm

end GeneralizedModifiedWeibull

/-! ### 2. Shifted Modified Weibull Distribution `SMW(a, b, c, d)` -/

section ShiftedModifiedWeibull

/-- Cumulative distribution function of `SMW(a, b, c, d)` (`a, b, c > 0`, shift `d : ℝ`). -/
@[nolint defsWithUnderscore]
noncomputable def smwCdf (a b c d t : ℝ) : ℝ :=
  if t ≤ d then 0 else 1 - Real.exp (-(a * (t - d)) ^ b * Real.exp (c * (t - d)))
/-- Function-level unfolding of `smwCdf`. -/
theorem smwCdf_def (a b c d : ℝ) : smwCdf a b c d = fun t ↦
    if t ≤ d then 0 else 1 - Real.exp (-(a * (t - d)) ^ b * Real.exp (c * (t - d))) := by rfl
/-- Pointwise evaluation of `smwCdf`. -/
@[simp] theorem smwCdf_eq (a b c d t : ℝ) : smwCdf a b c d t =
    if t ≤ d then 0 else 1 - Real.exp (-(a * (t - d)) ^ b * Real.exp (c * (t - d))) := by rfl

/-- Shift reduction identifying `smwCdf a b c d t` with `wlCdf (a ^ b) b c (t - d)`. -/
theorem smwCdf_eq_wlCdf_sub {a : ℝ} (ha : 0 ≤ a) (b c d t : ℝ) :
    smwCdf a b c d t = wlCdf (a ^ b) b c (t - d) := by
  by_cases htd : t ≤ d
  · simp [smwCdf_eq, wlCdf_eq, htd, sub_nonpos.mpr htd]
  · have htd0 : ¬ (t - d ≤ 0) := by linarith
    simp only [smwCdf_eq, wlCdf_eq, htd, htd0, ↓reduceIte]
    rw [Real.mul_rpow ha (sub_nonneg.mpr (not_le.mp htd).le)]; congr 2; ring

private lemma smwCdf_eq_exp_neg (a b c d : ℝ) : smwCdf a b c d = fun t ↦ if t ≤ d then 0 else
    1 - Real.exp (-((a * (t - d)) ^ b * Real.exp (c * (t - d)))) := by
  ext t; rw [smwCdf_eq]; split_ifs <;> [rfl; (congr 2; ring)]

private lemma smwCumHazard_continuousOn (a : ℝ) {b : ℝ} (hb : 0 < b) (c d : ℝ) :
    ContinuousOn (fun t ↦ (a * (t - d)) ^ b * Real.exp (c * (t - d))) (Ici d) :=
  (((Real.continuous_rpow_const hb.le).comp
    (continuous_const.mul (continuous_id.sub continuous_const))).mul
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn

/-- `smwCdf a b c d` is a valid cumulative distribution function for `a, b > 0`, `c ≥ 0`. -/
theorem isCdf_smwCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d : ℝ) :
    IsCdf (smwCdf a b c d) := by
  rw [smwCdf_eq_exp_neg]
  refine isCdf_exp_neg_Ici (by simp [Real.zero_rpow hb.ne']) ?_
    (smwCumHazard_continuousOn a hb c d) ?_
  · intro x hx y hy hxy
    exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg ha.le (sub_nonneg.mpr hx))
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy d) ha.le) hb.le)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy d) hc))
      (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hy)) b)
  · have hlin : Tendsto (fun t : ℝ ↦ a * (t - d)) atTop atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos ha).mpr
        (by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-d) tendsto_id)
    refine tendsto_atTop_mono' atTop ?_ ((tendsto_rpow_atTop hb).comp hlin)
    filter_upwards [eventually_ge_atTop d] with t ht
    calc (a * (t - d)) ^ b = (a * (t - d)) ^ b * 1 := (mul_one _).symm
      _ ≤ (a * (t - d)) ^ b * Real.exp (c * (t - d)) := mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hc (sub_nonneg.mpr ht)))
          (Real.rpow_nonneg (mul_nonneg ha.le (sub_nonneg.mpr ht)) b)

/-- `smwCdf a b c d` is continuous on `ℝ` for `b > 0`. -/
theorem continuous_smwCdf {a b : ℝ} (hb : 0 < b) (c d : ℝ) : Continuous (smwCdf a b c d) := by
  rw [smwCdf_eq_exp_neg]
  exact continuous_exp_neg_Ici (by simp [Real.zero_rpow hb.ne'])
    (smwCumHazard_continuousOn a hb c d)

/-- `smwCdf a b c d` is strictly increasing on `[d, ∞)` for `a, b > 0`, `c ≥ 0`. -/
theorem strictMonoOn_smwCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d : ℝ) :
    StrictMonoOn (smwCdf a b c d) (Ici d) := fun x hx y hy hxy ↦ by
  rw [smwCdf_eq_wlCdf_sub ha.le, smwCdf_eq_wlCdf_sub ha.le]
  exact strictMonoOn_wlCdf (Real.rpow_pos_of_pos ha b) hb hc
    (sub_nonneg.mpr hx) (sub_nonneg.mpr hy) (sub_lt_sub_right hxy d)

/-- Borel probability measure of `SMW(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def smwMeasure (a b c d : ℝ) : Measure ℝ := measureOfCdf (smwCdf a b c d)
/-- Definitional unfolding of `smwMeasure`. -/
theorem smwMeasure_def (a b c d : ℝ) :
    smwMeasure a b c d = measureOfCdf (smwCdf a b c d) := by rfl
/-- `smwMeasure a b c d` is a probability measure for `a, b > 0`, `c ≥ 0`. -/
theorem isProbabilityMeasure_smwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (d : ℝ) : IsProbabilityMeasure (smwMeasure a b c d) :=
  isProbabilityMeasure_measureOfCdf (isCdf_smwCdf ha hb hc d)
/-- `smwMeasure a b c d` is atomless for `a, b > 0`, `c ≥ 0`. -/
theorem nullSingletonClass_smwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (d : ℝ) : NullSingletonClass (smwMeasure a b c d) :=
  nullSingletonClass_measureOfCdf (isCdf_smwCdf ha hb hc d) (continuous_smwCdf hb c d)
/-- The CDF of `smwMeasure a b c d` equals `smwCdf a b c d`. -/
theorem cdf_smwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d : ℝ) :
    (cdf (smwMeasure a b c d) : ℝ → ℝ) = smwCdf a b c d :=
  cdf_measureOfCdf (isCdf_smwCdf ha hb hc d)
/-- The survival function of `smwMeasure a b c d`. -/
theorem survivalFun_smwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d t : ℝ) :
    survivalFun (smwMeasure a b c d) t =
      if t ≤ d then 1 else Real.exp (-(a * (t - d)) ^ b * Real.exp (c * (t - d))) := by
  rw [smwMeasure_def, survivalFun_measureOfCdf (isCdf_smwCdf ha hb hc d), smwCdf_eq]
  split_ifs <;> ring

/-- Pushforward identification: `smwMeasure a b c d = (wlMeasure (a ^ b) b c).map (· + d)`. -/
theorem smwMeasure_eq_map_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (d : ℝ) :
    smwMeasure a b c d = (wlMeasure (a ^ b) b c).map (· + d) := by
  let _ := isProbabilityMeasure_smwMeasure ha hb hc d
  let _ := isProbabilityMeasure_wlMeasure (Real.rpow_pos_of_pos ha b) hb hc
  have hmeas : Measurable (fun x : ℝ ↦ x + d) := measurable_id.add_const d
  let _ : IsProbabilityMeasure ((wlMeasure (a ^ b) b c).map (· + d)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (by ext t; rw [congrFun (cdf_smwMeasure ha hb hc d) t,
    smwCdf_eq_wlCdf_sub ha.le, cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic,
    show (· + d : ℝ → ℝ) ⁻¹' Iic t = Iic (t - d) by ext x; simp [le_sub_iff_add_le],
    ← cdf_eq_real, congrFun (cdf_wlMeasure (Real.rpow_pos_of_pos ha b) hb hc) (t - d)])

/-- Closed-form Lambert `W` quantile function of `SMW(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def smwQuantile (a b c d u : ℝ) : ℝ :=
  d + (b / c) * Real.lambertW ((c * (-Real.log (1 - u)) ^ (1 / b)) / (a * b))
/-- Function-level unfolding of `smwQuantile`. -/
theorem smwQuantile_def (a b c d : ℝ) : smwQuantile a b c d = fun u ↦
    d + (b / c) * Real.lambertW ((c * (-Real.log (1 - u)) ^ (1 / b)) / (a * b)) := by rfl
/-- Pointwise evaluation of `smwQuantile`. -/
@[simp] theorem smwQuantile_eq (a b c d u : ℝ) : smwQuantile a b c d u =
    d + (b / c) * Real.lambertW ((c * (-Real.log (1 - u)) ^ (1 / b)) / (a * b)) := by rfl

/-- **Proposition 4**: exact quantile identity for `SMW(a, b, c, d)` on `(0, 1)`. -/
theorem quantile_smwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (d : ℝ)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (smwMeasure a b c d).quantile u = smwQuantile a b c d u := by
  have hr_pos : 0 < -Real.log (1 - u) :=
    neg_pos.mpr (Real.log_neg (sub_pos.mpr hu.2) (by linarith [hu.1]))
  have harg_eq : (c * (-Real.log (1 - u)) ^ (1 / b)) / (a * b) =
      (c / b) * ((-1 / a ^ b) * Real.log (1 - u)) ^ (1 / b) := by
    rw [show (-1 / a ^ b) * Real.log (1 - u) = (-Real.log (1 - u)) / a ^ b by ring,
      Real.div_rpow hr_pos.le (Real.rpow_pos_of_pos ha b).le, ← Real.rpow_mul ha.le,
      mul_one_div_cancel hb.ne', Real.rpow_one]; ring
  have hq : smwQuantile a b c d u - d = wlQuantile (a ^ b) b c u := by
    rw [smwQuantile_eq, wlQuantile_eq, harg_eq]; ring
  have hcdf_q : smwCdf a b c d (smwQuantile a b c d u) = u := by
    rw [smwCdf_eq_wlCdf_sub ha.le, hq]
    exact wlCdf_wlQuantile (Real.rpow_pos_of_pos ha b) hb hc hu
  refine quantile_measureOfCdf_eq (isCdf_smwCdf ha hb hc.le d)
    (strictMonoOn_smwCdf ha hb hc.le d)
    (fun x hx ↦ not_lt.mp fun hxd ↦ by simp [smwCdf_eq, hxd.le] at hx) hu hcdf_q

/-- Inverse-transform simulation for `SMW(a, b, c, d)` from `Unif(0, 1)`. -/
theorem measurePreserving_smwQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (d : ℝ) :
    MeasurePreserving (smwQuantile a b c d) (volume.restrict (Ioo 0 1)) (smwMeasure a b c d) := by
  let _ := isProbabilityMeasure_smwMeasure ha hb hc.le d
  have hmeas : Measurable (smwQuantile a b c d) := measurable_const.add (measurable_const.mul
    (measurable_lambertW.comp ((measurable_const.mul
      ((measurable_const.sub measurable_id).log.neg.pow_const (1 / b))).div_const (a * b))))
  exact measurePreserving_of_eqOn_quantile hmeas
    fun u hu ↦ (quantile_smwMeasure ha hb hc d hu).symm

end ShiftedModifiedWeibull

/-! ### 3. Additive Weibull Distribution `AW(a, b, c, d)` -/

section AdditiveWeibull

/-- Cumulative distribution function of `AW(a, b, c, d)` (`a, b, c, d > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def awCdf (a b c d t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b - c * t ^ d)
/-- Function-level unfolding of `awCdf`. -/
theorem awCdf_def (a b c d : ℝ) :
    awCdf a b c d = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b - c * t ^ d) := by rfl
/-- Pointwise evaluation of `awCdf`. -/
@[simp] theorem awCdf_eq (a b c d t : ℝ) :
    awCdf a b c d t = if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b - c * t ^ d) := by rfl

private lemma awCdf_eq_exp_neg (a b c d : ℝ) :
    awCdf a b c d = fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-(a * t ^ b + c * t ^ d)) := by
  ext t; rw [awCdf_eq]; split_ifs <;> [rfl; (congr 2; ring)]

private lemma awCumHazard_continuousOn (a : ℝ) {b : ℝ} (hb : 0 < b) (c : ℝ) {d : ℝ}
    (hd : 0 < d) : ContinuousOn (fun t ↦ a * t ^ b + c * t ^ d) (Ici 0) :=
  ((continuous_const.mul (Real.continuous_rpow_const hb.le)).add
    (continuous_const.mul (Real.continuous_rpow_const hd.le))).continuousOn

/-- `awCdf a b c d` is a valid cumulative distribution function for `a, b, c, d > 0`. -/
theorem isCdf_awCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    IsCdf (awCdf a b c d) := by
  rw [awCdf_eq_exp_neg]
  refine isCdf_exp_neg_Ici (by simp [Real.zero_rpow hb.ne', Real.zero_rpow hd.ne']) ?_
    (awCumHazard_continuousOn a hb c hd) ?_
  · intro x hx y _ hxy
    linarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hb.le) ha.le,
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hd.le) hc.le]
  · refine tendsto_atTop_mono' atTop ?_
      ((Filter.tendsto_const_mul_atTop_of_pos ha).mpr (tendsto_rpow_atTop hb))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [mul_nonneg hc.le (Real.rpow_nonneg ht d)]

/-- `awCdf a b c d` is continuous on `ℝ` for `b, d > 0`. -/
theorem continuous_awCdf {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    Continuous (awCdf a b c d) := by
  rw [awCdf_eq_exp_neg]
  exact continuous_exp_neg_Ici (by simp [Real.zero_rpow hb.ne', Real.zero_rpow hd.ne'])
    (awCumHazard_continuousOn a hb c hd)

/-- `awCdf a b c d` is strictly increasing on `[0, ∞)` for `a, b, c, d > 0`. -/
theorem strictMonoOn_awCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    StrictMonoOn (awCdf a b c d) (Ici 0) := fun x hx y _ hxy ↦ by
  have hy_pos : 0 < y := hx.trans_lt hxy
  have h1 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hb) ha
  have h2 := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hd) hc
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [awCdf_eq, le_rfl, ↓reduceIte, not_le.mpr hy_pos, sub_pos, Real.exp_lt_one_iff]
    linarith [mul_pos ha (Real.rpow_pos_of_pos hy_pos b),
      mul_pos hc (Real.rpow_pos_of_pos hy_pos d)]
  · simp only [awCdf_eq, not_le.mpr hx_pos, ↓reduceIte, not_le.mpr hy_pos,
      sub_lt_sub_iff_left, Real.exp_lt_exp]; linarith

/-- Borel probability measure of `AW(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def awMeasure (a b c d : ℝ) : Measure ℝ := measureOfCdf (awCdf a b c d)
/-- Definitional unfolding of `awMeasure`. -/
theorem awMeasure_def (a b c d : ℝ) :
    awMeasure a b c d = measureOfCdf (awCdf a b c d) := by rfl
/-- `awMeasure a b c d` is a probability measure for `a, b, c, d > 0`. -/
theorem isProbabilityMeasure_awMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : IsProbabilityMeasure (awMeasure a b c d) :=
  isProbabilityMeasure_measureOfCdf (isCdf_awCdf ha hb hc hd)
/-- `awMeasure a b c d` is atomless for `a, b, c, d > 0`. -/
theorem nullSingletonClass_awMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) : NullSingletonClass (awMeasure a b c d) :=
  nullSingletonClass_measureOfCdf (isCdf_awCdf ha hb hc hd) (continuous_awCdf hb hd)
/-- The CDF of `awMeasure a b c d` equals `awCdf a b c d`. -/
theorem cdf_awMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (cdf (awMeasure a b c d) : ℝ → ℝ) = awCdf a b c d :=
  cdf_measureOfCdf (isCdf_awCdf ha hb hc hd)
/-- The survival function of `awMeasure a b c d`. -/
theorem survivalFun_awMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (t : ℝ) : survivalFun (awMeasure a b c d) t =
      if t ≤ 0 then 1 else Real.exp (-a * t ^ b - c * t ^ d) := by
  rw [awMeasure_def, survivalFun_measureOfCdf (isCdf_awCdf ha hb hc hd), awCdf_eq]
  split_ifs <;> ring

/-- Every interior quantile of `awMeasure a b c d` is strictly positive. -/
theorem quantile_awMeasure_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < (awMeasure a b c d).quantile u :=
  quantile_exp_neg_pos (fun t ↦ a * t ^ b + c * t ^ d) (isCdf_awCdf ha hb hc hd)
    (congrFun (awCdf_eq_exp_neg a b c d)) hu

/-- Exact implicit characterization of `(awMeasure a b c d).quantile u` on `(0, 1)`. -/
theorem quantile_awMeasure_eq_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : 0 < q) :
    (awMeasure a b c d).quantile u = q ↔ a * q ^ b + c * q ^ d = -Real.log (1 - u) :=
  quantile_exp_neg_eq_iff (fun t ↦ a * t ^ b + c * t ^ d) (isCdf_awCdf ha hb hc hd)
    (continuous_awCdf hb hd) (strictMonoOn_awCdf ha hb hc hd)
    (congrFun (awCdf_eq_exp_neg a b c d)) hu hq

/-- `(awMeasure a b c d).quantile u` solves `a * q ^ b + c * q ^ d = -log (1 - u)`. -/
theorem awQuantile_equation {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    a * ((awMeasure a b c d).quantile u) ^ b + c * ((awMeasure a b c d).quantile u) ^ d =
      -Real.log (1 - u) :=
  (quantile_awMeasure_eq_iff ha hb hc hd hu (quantile_awMeasure_pos ha hb hc hd hu)).mp rfl

end AdditiveWeibull

/-! ### 4. Nadarajah--Kotz Weibull Distribution `NK(a, b, c, d)` -/

section NadarajahKotzWeibull

/-- Cumulative distribution function of `NK(a, b, c, d)` (`a, c, d > 0`, `b ≥ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def nkCdf (a b c d t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b * (Real.exp (c * t ^ d) - 1))
/-- Function-level unfolding of `nkCdf`. -/
theorem nkCdf_def (a b c d : ℝ) : nkCdf a b c d = fun t ↦
    if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b * (Real.exp (c * t ^ d) - 1)) := by rfl
/-- Pointwise evaluation of `nkCdf`. -/
@[simp] theorem nkCdf_eq (a b c d t : ℝ) : nkCdf a b c d t =
    if t ≤ 0 then 0 else 1 - Real.exp (-a * t ^ b * (Real.exp (c * t ^ d) - 1)) := by rfl

private lemma nkCdf_eq_exp_neg (a b c d : ℝ) : nkCdf a b c d = fun t ↦ if t ≤ 0 then 0 else
    1 - Real.exp (-(a * t ^ b * (Real.exp (c * t ^ d) - 1))) := by
  ext t; rw [nkCdf_eq]; split_ifs <;> [rfl; (congr 2; ring)]

private lemma nkCumHazard_continuousOn (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (c : ℝ) {d : ℝ}
    (hd : 0 < d) : ContinuousOn (fun t ↦ a * t ^ b * (Real.exp (c * t ^ d) - 1)) (Ici 0) :=
  ((continuous_const.mul (Real.continuous_rpow_const hb)).mul
    ((Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_rpow_const hd.le))).sub
      continuous_const)).continuousOn

/-- `nkCdf a b c d` is a valid cumulative distribution function for `a, c, d > 0`, `b ≥ 0`. -/
theorem isCdf_nkCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    IsCdf (nkCdf a b c d) := by
  rw [nkCdf_eq_exp_neg]
  refine isCdf_exp_neg_Ici (by simp [Real.zero_rpow hd.ne']) ?_
    (nkCumHazard_continuousOn a hb c hd) ?_
  · intro x hx y hy hxy
    have h2_nn : 0 ≤ Real.exp (c * x ^ d) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc.le (Real.rpow_nonneg hx d)))
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hb) ha.le)
      (sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy hd.le) hc.le)) 1)
      h2_nn (mul_nonneg ha.le (Real.rpow_nonneg hy b))
  · have hsub : Tendsto (fun t : ℝ ↦ Real.exp (c * t ^ d) - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ)
        (Real.tendsto_exp_atTop.comp ((Filter.tendsto_const_mul_atTop_of_pos hc).mpr
          (tendsto_rpow_atTop hd)))
    refine tendsto_atTop_mono' atTop ?_ ((Filter.tendsto_const_mul_atTop_of_pos ha).mpr hsub)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h2_nn : 0 ≤ Real.exp (c * t ^ d) - 1 := sub_nonneg.mpr
      (Real.one_le_exp (mul_nonneg hc.le (Real.rpow_nonneg (zero_le_one.trans ht) d)))
    calc a * (Real.exp (c * t ^ d) - 1) = (a * 1) * (Real.exp (c * t ^ d) - 1) := by ring
      _ ≤ (a * t ^ b) * (Real.exp (c * t ^ d) - 1) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.one_le_rpow ht hb) ha.le) h2_nn

/-- `nkCdf a b c d` is continuous on `ℝ` for `b ≥ 0`, `d > 0`. -/
theorem continuous_nkCdf {a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 < d) :
    Continuous (nkCdf a b c d) := by
  rw [nkCdf_eq_exp_neg]
  exact continuous_exp_neg_Ici (by simp [Real.zero_rpow hd.ne'])
    (nkCumHazard_continuousOn a hb c hd)

/-- `nkCdf a b c d` is strictly increasing on `[0, ∞)` for `a, c, d > 0`, `b ≥ 0`. -/
theorem strictMonoOn_nkCdf {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    StrictMonoOn (nkCdf a b c d) (Ici 0) := fun x hx y _ hxy ↦ by
  have hy_pos : 0 < y := hx.trans_lt hxy
  have hcy_pos : 0 < Real.exp (c * y ^ d) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hc (Real.rpow_pos_of_pos hy_pos d)))
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [nkCdf_eq, le_rfl, ↓reduceIte, not_le.mpr hy_pos, sub_pos, Real.exp_lt_one_iff]
    linarith [mul_pos (mul_pos ha (Real.rpow_pos_of_pos hy_pos b)) hcy_pos]
  · have hH_lt : a * x ^ b * (Real.exp (c * x ^ d) - 1) <
        a * y ^ b * (Real.exp (c * y ^ d) - 1) := calc
      a * x ^ b * (Real.exp (c * x ^ d) - 1)
          < a * x ^ b * (Real.exp (c * y ^ d) - 1) := mul_lt_mul_of_pos_left
            (sub_lt_sub_right (Real.exp_lt_exp.mpr
              (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hd) hc)) 1)
            (mul_pos ha (Real.rpow_pos_of_pos hx_pos b))
      _ ≤ a * y ^ b * (Real.exp (c * y ^ d) - 1) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy.le hb) ha.le) hcy_pos.le
    simp only [nkCdf_eq, not_le.mpr hx_pos, ↓reduceIte, not_le.mpr hy_pos,
      sub_lt_sub_iff_left, Real.exp_lt_exp]; linarith

/-- Borel probability measure of `NK(a, b, c, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def nkMeasure (a b c d : ℝ) : Measure ℝ := measureOfCdf (nkCdf a b c d)
/-- Definitional unfolding of `nkMeasure`. -/
theorem nkMeasure_def (a b c d : ℝ) :
    nkMeasure a b c d = measureOfCdf (nkCdf a b c d) := by rfl
/-- `nkMeasure a b c d` is a probability measure for `a, c, d > 0`, `b ≥ 0`. -/
theorem isProbabilityMeasure_nkMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < d) : IsProbabilityMeasure (nkMeasure a b c d) :=
  isProbabilityMeasure_measureOfCdf (isCdf_nkCdf ha hb hc hd)
/-- `nkMeasure a b c d` is atomless for `a, c, d > 0`, `b ≥ 0`. -/
theorem nullSingletonClass_nkMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < d) : NullSingletonClass (nkMeasure a b c d) :=
  nullSingletonClass_measureOfCdf (isCdf_nkCdf ha hb hc hd) (continuous_nkCdf hb hd)
/-- The CDF of `nkMeasure a b c d` equals `nkCdf a b c d`. -/
theorem cdf_nkMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 < d) :
    (cdf (nkMeasure a b c d) : ℝ → ℝ) = nkCdf a b c d :=
  cdf_measureOfCdf (isCdf_nkCdf ha hb hc hd)
/-- The survival function of `nkMeasure a b c d`. -/
theorem survivalFun_nkMeasure {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < d) (t : ℝ) : survivalFun (nkMeasure a b c d) t =
      if t ≤ 0 then 1 else Real.exp (-a * t ^ b * (Real.exp (c * t ^ d) - 1)) := by
  rw [nkMeasure_def, survivalFun_measureOfCdf (isCdf_nkCdf ha hb hc hd), nkCdf_eq]
  split_ifs <;> ring

/-- Every interior quantile of `nkMeasure a b c d` is strictly positive. -/
theorem quantile_nkMeasure_pos {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < d) {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < (nkMeasure a b c d).quantile u :=
  quantile_exp_neg_pos (fun t ↦ a * t ^ b * (Real.exp (c * t ^ d) - 1))
    (isCdf_nkCdf ha hb hc hd) (congrFun (nkCdf_eq_exp_neg a b c d)) hu

/-- Exact implicit characterization of `(nkMeasure a b c d).quantile u` on `(0, 1)`. -/
theorem quantile_nkMeasure_eq_iff {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < d) {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : 0 < q) :
    (nkMeasure a b c d).quantile u = q ↔
      a * q ^ b * (Real.exp (c * q ^ d) - 1) = -Real.log (1 - u) :=
  quantile_exp_neg_eq_iff (fun t ↦ a * t ^ b * (Real.exp (c * t ^ d) - 1))
    (isCdf_nkCdf ha hb hc hd) (continuous_nkCdf hb hd) (strictMonoOn_nkCdf ha hb hc hd)
    (congrFun (nkCdf_eq_exp_neg a b c d)) hu hq

/-- `(nkMeasure a b c d).quantile u` solves `a * q ^ b * (exp (c * q ^ d) - 1) = -log (1 - u)`. -/
theorem nkQuantile_equation {a b c d : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hd : 0 < d) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    a * ((nkMeasure a b c d).quantile u) ^ b *
        (Real.exp (c * ((nkMeasure a b c d).quantile u) ^ d) - 1) = -Real.log (1 - u) :=
  (quantile_nkMeasure_eq_iff ha hb hc hd hu (quantile_nkMeasure_pos ha hb hc hd hu)).mp rfl

end NadarajahKotzWeibull

/-! ### 5. Kumaraswamy Modified Weibull Distribution `KMW(a, b, c, d, μ)` -/

section KumaraswamyModifiedWeibull

/-- Cumulative distribution function of `KMW(a, b, c, d, μ)` (`a, b, c, d, μ > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def kmwCdf (a b c d μ t : ℝ) : ℝ := if t ≤ 0 then 0 else
  1 - (1 - (1 - Real.exp (-c * t ^ d * Real.exp (μ * t))) ^ a) ^ b
/-- Function-level unfolding of `kmwCdf`. -/
theorem kmwCdf_def (a b c d μ : ℝ) : kmwCdf a b c d μ = fun t ↦ if t ≤ 0 then 0 else
    1 - (1 - (1 - Real.exp (-c * t ^ d * Real.exp (μ * t))) ^ a) ^ b := by rfl
/-- Pointwise evaluation of `kmwCdf`. -/
@[simp] theorem kmwCdf_eq (a b c d μ t : ℝ) : kmwCdf a b c d μ t = if t ≤ 0 then 0 else
    1 - (1 - (1 - Real.exp (-c * t ^ d * Real.exp (μ * t))) ^ a) ^ b := by rfl

/-- Composition bridge: `kmwCdf a b c d μ` is the Kumaraswamy distortion of `wlMeasure c d μ`. -/
theorem kmwCdf_eq_kumaraswamy_comp_wl {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hμ : 0 ≤ μ) (t : ℝ) :
    kmwCdf a b c d μ t =
      cdf (TauCeti.Probability.kumaraswamyMeasure a b) (cdf (wlMeasure c d μ) t) := by
  rw [kmwCdf_eq, congrFun (cdf_wlMeasure hc hd hμ) t, wlCdf_eq]
  by_cases ht : t ≤ 0
  · simp [ht, TauCeti.Probability.cdf_kumaraswamyMeasure_of_nonpos ha hb le_rfl]
  · simp only [ht, ↓reduceIte]
    have hpos : 0 < c * t ^ d * Real.exp (μ * t) :=
      mul_pos (mul_pos hc (Real.rpow_pos_of_pos (not_le.mp ht) d)) (Real.exp_pos _)
    have hexp_lt : Real.exp (-c * t ^ d * Real.exp (μ * t)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have hmem : 1 - Real.exp (-c * t ^ d * Real.exp (μ * t)) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [Real.exp_pos (-c * t ^ d * Real.exp (μ * t))]⟩
    rw [TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb hmem]

/-- `kmwCdf a b c d μ` is a valid CDF for `a, b, c, d > 0` and `μ ≥ 0`. -/
theorem isCdf_kmwCdf {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hμ : 0 ≤ μ) : IsCdf (kmwCdf a b c d μ) := by
  rw [show kmwCdf a b c d μ = fun t ↦
      cdf (TauCeti.Probability.kumaraswamyMeasure a b) (cdf (wlMeasure c d μ) t) from
    funext (kmwCdf_eq_kumaraswamy_comp_wl ha hb hc hd hμ)]
  exact (isCdf_cdf _).comp_isDistortionFun
    ⟨(TauCeti.Probability.continuous_cdf_kumaraswamyMeasure ha hb).continuousOn,
      (monotone_cdf _).monotoneOn _,
      TauCeti.Probability.cdf_kumaraswamyMeasure_of_nonpos ha hb le_rfl,
      TauCeti.Probability.cdf_kumaraswamyMeasure_of_one_le le_rfl⟩

/-- `kmwCdf a b c d μ` is continuous on `ℝ` for `a, b, c, d > 0`, `μ ≥ 0`. -/
theorem continuous_kmwCdf {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hμ : 0 ≤ μ) : Continuous (kmwCdf a b c d μ) := by
  have hcw : Continuous (cdf (wlMeasure c d μ)) := by
    rw [cdf_wlMeasure hc hd hμ]; exact continuous_wlCdf hd
  rw [show kmwCdf a b c d μ = fun t ↦
      cdf (TauCeti.Probability.kumaraswamyMeasure a b) (cdf (wlMeasure c d μ) t) from
    funext (kmwCdf_eq_kumaraswamy_comp_wl ha hb hc hd hμ)]
  exact (TauCeti.Probability.continuous_cdf_kumaraswamyMeasure ha hb).comp hcw

/-- `kmwCdf a b c d μ` is strictly increasing on `[0, ∞)` for `a, b, c, d > 0`, `μ ≥ 0`. -/
theorem strictMonoOn_kmwCdf {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hμ : 0 ≤ μ) : StrictMonoOn (kmwCdf a b c d μ) (Ici 0) := fun x hx y hy hxy ↦ by
  have hwl := strictMonoOn_wlCdf hc hd hμ hx hy hxy
  have hwl_x := (isCdf_wlCdf hc hd hμ).mem_Icc x
  have hwl_y := (isCdf_wlCdf hc hd hμ).mem_Icc y
  rw [kmwCdf_eq_kumaraswamy_comp_wl ha hb hc hd hμ, kmwCdf_eq_kumaraswamy_comp_wl ha hb hc hd hμ,
    congrFun (cdf_wlMeasure hc hd hμ) x, congrFun (cdf_wlMeasure hc hd hμ) y,
    TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb hwl_x,
    TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb hwl_y]
  have ha_lt := Real.rpow_lt_rpow hwl_x.1 hwl ha
  have hy_a : (wlCdf c d μ y) ^ a ≤ 1 := Real.rpow_le_one hwl_y.1 hwl_y.2 ha.le
  linarith [Real.rpow_lt_rpow (sub_nonneg.mpr hy_a) (sub_lt_sub_left ha_lt 1) hb]

/-- Borel probability measure of `KMW(a, b, c, d, μ)`. -/
@[nolint defsWithUnderscore]
noncomputable def kmwMeasure (a b c d μ : ℝ) : Measure ℝ := measureOfCdf (kmwCdf a b c d μ)
/-- Definitional unfolding of `kmwMeasure`. -/
theorem kmwMeasure_def (a b c d μ : ℝ) :
    kmwMeasure a b c d μ = measureOfCdf (kmwCdf a b c d μ) := by rfl
/-- `kmwMeasure a b c d μ` is a probability measure for `a, b, c, d > 0`, `μ ≥ 0`. -/
theorem isProbabilityMeasure_kmwMeasure {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hμ : 0 ≤ μ) : IsProbabilityMeasure (kmwMeasure a b c d μ) :=
  isProbabilityMeasure_measureOfCdf (isCdf_kmwCdf ha hb hc hd hμ)
/-- `kmwMeasure a b c d μ` is atomless for `a, b, c, d > 0`, `μ ≥ 0`. -/
theorem nullSingletonClass_kmwMeasure {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hμ : 0 ≤ μ) : NullSingletonClass (kmwMeasure a b c d μ) :=
  nullSingletonClass_measureOfCdf (isCdf_kmwCdf ha hb hc hd hμ)
    (continuous_kmwCdf ha hb hc hd hμ)
/-- The CDF of `kmwMeasure a b c d μ` equals `kmwCdf a b c d μ`. -/
theorem cdf_kmwMeasure {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hμ : 0 ≤ μ) : (cdf (kmwMeasure a b c d μ) : ℝ → ℝ) = kmwCdf a b c d μ :=
  cdf_measureOfCdf (isCdf_kmwCdf ha hb hc hd hμ)
/-- The survival function of `kmwMeasure a b c d μ`. -/
theorem survivalFun_kmwMeasure {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hμ : 0 ≤ μ) (t : ℝ) : survivalFun (kmwMeasure a b c d μ) t =
      if t ≤ 0 then 1 else (1 - (1 - Real.exp (-c * t ^ d * Real.exp (μ * t))) ^ a) ^ b := by
  rw [kmwMeasure_def, survivalFun_measureOfCdf (isCdf_kmwCdf ha hb hc hd hμ), kmwCdf_eq]
  split_ifs <;> ring

/-- Closed-form Lambert `W` quantile function of `KMW(a, b, c, d, μ)`. -/
@[nolint defsWithUnderscore]
noncomputable def kmwQuantile (a b c d μ u : ℝ) : ℝ := (d / μ) * Real.lambertW
  ((μ / d) * ((-1 / c) * Real.log (1 - (1 - (1 - u) ^ (1 / b)) ^ (1 / a))) ^ (1 / d))
/-- Function-level unfolding of `kmwQuantile`. -/
theorem kmwQuantile_def (a b c d μ : ℝ) : kmwQuantile a b c d μ = fun u ↦ (d / μ) * Real.lambertW
    ((μ / d) * ((-1 / c) * Real.log (1 - (1 - (1 - u) ^ (1 / b)) ^ (1 / a))) ^ (1 / d)) := by
  rfl
/-- Pointwise evaluation of `kmwQuantile`. -/
@[simp] theorem kmwQuantile_eq (a b c d μ u : ℝ) : kmwQuantile a b c d μ u =
    (d / μ) * Real.lambertW ((μ / d) *
      ((-1 / c) * Real.log (1 - (1 - (1 - u) ^ (1 / b)) ^ (1 / a))) ^ (1 / d)) := by rfl

/-- **Proposition 5**: exact quantile identity for `KMW(a, b, c, d, μ)` on `(0, 1)`. -/
theorem quantile_kmwMeasure {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hμ : 0 < μ) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    (kmwMeasure a b c d μ).quantile u = kmwQuantile a b c d μ u := by
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  set p1 : ℝ := 1 - (1 - u) ^ (1 / b)
  have hp1_pos : 0 < p1 := sub_pos.mpr
    (Real.rpow_lt_one h1u_pos.le (by linarith [hu.1]) (one_div_pos.mpr hb))
  have hp1_lt : p1 < 1 := by linarith [Real.rpow_pos_of_pos h1u_pos (1 / b)]
  set v : ℝ := p1 ^ (1 / a)
  have hv : v ∈ Ioo 0 1 := ⟨Real.rpow_pos_of_pos hp1_pos _,
    Real.rpow_lt_one hp1_pos.le hp1_lt (one_div_pos.mpr ha)⟩
  have hcdf_q : kmwCdf a b c d μ (kmwQuantile a b c d μ u) = u := by
    rw [kmwCdf_eq_kumaraswamy_comp_wl ha hb hc hd hμ.le, congrFun (cdf_wlMeasure hc hd hμ.le) _,
      show kmwQuantile a b c d μ u = wlQuantile c d μ v by rw [kmwQuantile_eq, wlQuantile_eq],
      wlCdf_wlQuantile hc hd hμ hv,
      TauCeti.Probability.cdf_kumaraswamyMeasure_of_mem_Icc ha hb ⟨hv.1.le, hv.2.le⟩,
      rpow_inv_rpow_of_nonneg hp1_pos.le ha, show 1 - p1 = (1 - u) ^ (1 / b) by
        dsimp only [p1]; ring, rpow_inv_rpow_of_nonneg h1u_pos.le hb]; ring
  refine quantile_measureOfCdf_eq (isCdf_kmwCdf ha hb hc hd hμ.le)
    (strictMonoOn_kmwCdf ha hb hc hd hμ.le)
    (fun x hx ↦ not_lt.mp fun hx0 ↦ by simp [kmwCdf_eq, hx0.le] at hx) hu hcdf_q

/-- Inverse-transform simulation for `KMW(a, b, c, d, μ)` from `Unif(0, 1)`. -/
theorem measurePreserving_kmwQuantile {a b c d μ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hμ : 0 < μ) :
    MeasurePreserving (kmwQuantile a b c d μ) (volume.restrict (Ioo 0 1))
      (kmwMeasure a b c d μ) := by
  let _ := isProbabilityMeasure_kmwMeasure ha hb hc hd hμ.le
  let p1 : ℝ → ℝ := fun u ↦ 1 - (1 - u) ^ (1 / b)
  have hp1 : Measurable p1 :=
    measurable_const.sub ((measurable_const.sub measurable_id).pow_const (1 / b))
  let p2 : ℝ → ℝ := fun u ↦ (-1 / c) * Real.log (1 - (p1 u) ^ (1 / a))
  have hp2 : Measurable p2 :=
    measurable_const.mul (measurable_const.sub (hp1.pow_const (1 / a))).log
  have hmeas : Measurable (kmwQuantile a b c d μ) := measurable_const.mul
    (measurable_lambertW.comp (measurable_const.mul (hp2.pow_const (1 / d))))
  exact measurePreserving_of_eqOn_quantile hmeas
    fun u hu ↦ (quantile_kmwMeasure ha hb hc hd hμ hu).symm

end KumaraswamyModifiedWeibull

/-! ### 6. Phani Five-Parameter Weibull Distribution `W_5(a, b, c, d, e)` -/

section PhaniFiveParamWeibull

/-- Cumulative distribution function of `W_5(a, b, c, d, e)` (`0 ≤ a < b`, `c, d, e > 0`). -/
@[nolint defsWithUnderscore]
noncomputable def w5Cdf (a b c d e t : ℝ) : ℝ :=
  if t ≤ a then 0 else if t < b then 1 - Real.exp (-c * (t - a) ^ d / (b - t) ^ e) else 1
/-- Function-level unfolding of `w5Cdf`. -/
theorem w5Cdf_def (a b c d e : ℝ) : w5Cdf a b c d e = fun t ↦ if t ≤ a then 0 else
    if t < b then 1 - Real.exp (-c * (t - a) ^ d / (b - t) ^ e) else 1 := by rfl
/-- Pointwise evaluation of `w5Cdf`. -/
@[simp] theorem w5Cdf_eq (a b c d e t : ℝ) : w5Cdf a b c d e t = if t ≤ a then 0 else
    if t < b then 1 - Real.exp (-c * (t - a) ^ d / (b - t) ^ e) else 1 := by rfl

private lemma w5Surv_strictAntiOn {a b c d e : ℝ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    StrictAntiOn (fun t ↦ Real.exp (-c * (t - a) ^ d / (b - t) ^ e)) (Ioo a b) := by
  intro x hx y hy hxy
  have hnum_lt := mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow (sub_nonneg.mpr hx.1.le) (sub_lt_sub_right hxy a) hd) hc
  have hden_lt := Real.rpow_lt_rpow (sub_nonneg.mpr hy.2.le) (sub_lt_sub_left hxy b) he
  have hH_lt : c * (x - a) ^ d / (b - x) ^ e < c * (y - a) ^ d / (b - y) ^ e := calc
    c * (x - a) ^ d / (b - x) ^ e < c * (y - a) ^ d / (b - x) ^ e :=
      div_lt_div_of_pos_right hnum_lt (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) e)
    _ < c * (y - a) ^ d / (b - y) ^ e := div_lt_div_of_pos_left
        (mul_pos hc (Real.rpow_pos_of_pos (sub_pos.mpr hy.1) d))
        (Real.rpow_pos_of_pos (sub_pos.mpr hy.2) e) hden_lt
  rw [Real.exp_lt_exp, neg_mul, neg_mul, neg_div, neg_div, neg_lt_neg_iff]; exact hH_lt

private lemma w5Surv_continuousOn {a b c d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ContinuousOn (fun t ↦ Real.exp (-c * (t - a) ^ d / (b - t) ^ e)) (Ioo a b) :=
  Real.continuous_exp.comp_continuousOn <|
    (continuous_const.mul ((Real.continuous_rpow_const hd.le).comp
      (continuous_id.sub continuous_const))).continuousOn.div
    ((Real.continuous_rpow_const he.le).comp (continuous_const.sub continuous_id)).continuousOn
    fun _ ht ↦ (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) e).ne'

private lemma w5Surv_tendsto_left {a b c d e : ℝ} (hab : a < b) (hd : 0 < d) (he : 0 < e) :
    Tendsto (fun t ↦ Real.exp (-c * (t - a) ^ d / (b - t) ^ e)) (𝓝[>] a) (𝓝 1) := by
  have hc0 : Continuous fun t : ℝ ↦ -c * (t - a) ^ d := continuous_const.mul
    ((Real.continuous_rpow_const hd.le).comp (continuous_id.sub continuous_const))
  have hnum : Tendsto (fun t : ℝ ↦ -c * (t - a) ^ d) (𝓝[>] a) (𝓝 0) := by
    simpa [Real.zero_rpow hd.ne'] using
      (hc0.continuousAt (x := a)).tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun t : ℝ ↦ (b - t) ^ e) (𝓝[>] a) (𝓝 ((b - a) ^ e)) :=
    (((Real.continuous_rpow_const he.le).comp
      (continuous_const.sub continuous_id)).continuousAt (x := a)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hdiv : Tendsto (fun t : ℝ ↦ -c * (t - a) ^ d / (b - t) ^ e) (𝓝[>] a) (𝓝 0) := by
    simpa [Pi.div_def] using hnum.div hden (Real.rpow_pos_of_pos (sub_pos.mpr hab) e).ne'
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hdiv

private lemma w5Surv_tendsto_right {a b c d e : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) :
    Tendsto (fun t ↦ Real.exp (-c * (t - a) ^ d / (b - t) ^ e)) (𝓝[<] b) (𝓝 0) := by
  have hsub0 : Tendsto (fun t : ℝ ↦ b - t) (𝓝[<] b) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := b)).sub
      (tendsto_id : Tendsto id (𝓝 b) (𝓝 b))).mono_left nhdsWithin_le_nhds
  have hsub : Tendsto (fun t : ℝ ↦ b - t) (𝓝[<] b) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hsub0, eventually_nhdsWithin_of_forall fun _ ht ↦ sub_pos.mpr ht⟩
  have hpow_lim : Tendsto (fun s : ℝ ↦ s ^ e) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow he.ne'] using
      ((Real.continuous_rpow_const he.le).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hpow0 : Tendsto (fun s : ℝ ↦ s ^ e) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hpow_lim, eventually_nhdsWithin_of_forall fun s hs ↦ Real.rpow_pos_of_pos (mem_Ioi.mp hs) e⟩
  have hinv := tendsto_inv_nhdsGT_zero.comp (hpow0.comp hsub)
  have hm_pos := mul_pos hc (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hab) two_pos) d)
  have hH : Tendsto (fun t : ℝ ↦ c * (t - a) ^ d / (b - t) ^ e) (𝓝[<] b) atTop := by
    refine tendsto_atTop_mono' (𝓝[<] b) ?_ (hinv.const_mul_atTop hm_pos)
    filter_upwards [Ioo_mem_nhdsLT (show (a + b) / 2 < b by linarith)] with t ht
    have hpow_le : c * ((b - a) / 2) ^ d ≤ c * (t - a) ^ d := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg (sub_pos.mpr hab).le two_pos.le) (by linarith [ht.1])
        hd.le) hc.le
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hpow_le
      (inv_nonneg.mpr (Real.rpow_nonneg (sub_pos.mpr ht.2).le e))
  exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hH)).congr'
    (Eventually.of_forall fun t ↦ by dsimp only [Function.comp_def]; ring_nf)

/-- `w5Cdf a b c d e` is a valid cumulative distribution function for `a < b`, `c, d, e > 0`. -/
theorem isCdf_w5Cdf {a b c d e : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    IsCdf (w5Cdf a b c d e) :=
  isCdf_piecewise_Ioo hab (w5Surv_strictAntiOn hc hd he).antitoneOn
    (w5Surv_continuousOn hd he) (w5Surv_tendsto_left hab hd he)
    (w5Surv_tendsto_right hab hc hd he)

/-- `w5Cdf a b c d e` is continuous on `ℝ` for `a < b`, `c, d, e > 0`. -/
theorem continuous_w5Cdf {a b c d e : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) : Continuous (w5Cdf a b c d e) :=
  continuous_piecewise_Ioo hab (w5Surv_continuousOn hd he)
    (w5Surv_tendsto_left hab hd he) (w5Surv_tendsto_right hab hc hd he)

/-- `w5Cdf a b c d e` is strictly increasing on `(a, b)` for `c, d, e > 0`. -/
theorem strictMonoOn_w5Cdf {a b c d e : ℝ} (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    StrictMonoOn (w5Cdf a b c d e) (Ioo a b) := fun x hx y hy hxy ↦ by
  simp only [w5Cdf_eq, ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2,
    ite_eq_right (not_le.mpr hy.1), ite_eq_left hy.2]
  exact sub_lt_sub_left (w5Surv_strictAntiOn hc hd he hx hy hxy) 1

/-- Borel probability measure of `W_5(a, b, c, d, e)`. -/
@[nolint defsWithUnderscore]
noncomputable def w5Measure (a b c d e : ℝ) : Measure ℝ := measureOfCdf (w5Cdf a b c d e)
/-- Definitional unfolding of `w5Measure`. -/
theorem w5Measure_def (a b c d e : ℝ) :
    w5Measure a b c d e = measureOfCdf (w5Cdf a b c d e) := by rfl
/-- `w5Measure a b c d e` is a probability measure for `a < b`, `c, d, e > 0`. -/
theorem isProbabilityMeasure_w5Measure {a b c d e : ℝ} (hab : a < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) : IsProbabilityMeasure (w5Measure a b c d e) :=
  isProbabilityMeasure_measureOfCdf (isCdf_w5Cdf hab hc hd he)
/-- `w5Measure a b c d e` is atomless for `a < b`, `c, d, e > 0`. -/
theorem nullSingletonClass_w5Measure {a b c d e : ℝ} (hab : a < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) : NullSingletonClass (w5Measure a b c d e) :=
  nullSingletonClass_measureOfCdf (isCdf_w5Cdf hab hc hd he) (continuous_w5Cdf hab hc hd he)
/-- The CDF of `w5Measure a b c d e` equals `w5Cdf a b c d e`. -/
theorem cdf_w5Measure {a b c d e : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    (cdf (w5Measure a b c d e) : ℝ → ℝ) = w5Cdf a b c d e :=
  cdf_measureOfCdf (isCdf_w5Cdf hab hc hd he)
/-- The survival function of `w5Measure a b c d e`. -/
theorem survivalFun_w5Measure {a b c d e : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (t : ℝ) : survivalFun (w5Measure a b c d e) t =
      if t ≤ a then 1 else if t < b then Real.exp (-c * (t - a) ^ d / (b - t) ^ e) else 0 := by
  rw [w5Measure_def, survivalFun_measureOfCdf (isCdf_w5Cdf hab hc hd he), w5Cdf_eq]
  split_ifs <;> ring

/-- When `0 ≤ a`, `w5Measure a b c d e` has nonnegative support (`Iio 0` has measure zero). -/
theorem w5Measure_Iio_zero_of_nonneg {a b c d e : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) : w5Measure a b c d e (Iio 0) = 0 := by
  let _ := isProbabilityMeasure_w5Measure hab hc hd he
  have hle : (w5Measure a b c d e).real (Iio 0) ≤ 0 :=
    (Measure.measureReal_Iio_le_iff_forall_cdf_le _).mpr fun y hy ↦ by
      rw [congrFun (cdf_w5Measure hab hc hd he) y, w5Cdf_eq, ite_eq_left (hy.le.trans ha)]
  exact (measureReal_eq_zero_iff (μ := w5Measure a b c d e)).mp
    (le_antisymm hle measureReal_nonneg)

/-- Every interior quantile of `w5Measure a b c d e` lies in `(a, b)`. -/
theorem quantile_w5Measure_mem_Ioo {a b c d e : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) {u : ℝ} (hu : u ∈ Ioo 0 1) : (w5Measure a b c d e).quantile u ∈ Ioo a b := by
  have hF := isCdf_w5Cdf hab hc hd he
  have hgt : a < (w5Measure a b c d e).quantile u := by
    rw [← genInvCdf_cdf, cdf_w5Measure hab hc hd he, hF.lt_genInvCdf_iff hu.1 hu.2]
    simp [w5Cdf_eq, hu.1]
  have happly : w5Cdf a b c d e ((w5Measure a b c d e).quantile u) = u := by
    have h := hF.apply_genInvCdf (continuous_w5Cdf hab hc hd he) hu.1 hu.2
    rwa [← hF.quantile_measure, ← measureOfCdf_eq hF, ← w5Measure_def] at h
  refine ⟨hgt, lt_of_not_ge fun hge ↦ ?_⟩
  rw [w5Cdf_eq, ite_eq_right (not_le.mpr hgt), ite_eq_right (not_lt.mpr hge)] at happly
  linarith [hu.2]

/-- Exact implicit characterization of `(w5Measure a b c d e).quantile u` on `(0, 1)`. -/
theorem quantile_w5Measure_eq_iff {a b c d e : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : q ∈ Ioo a b) :
    (w5Measure a b c d e).quantile u = q ↔
      c * (q - a) ^ d / (b - q) ^ e = -Real.log (1 - u) := by
  have hF := isCdf_w5Cdf hab hc hd he
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  constructor
  · intro hquant
    have happly : w5Cdf a b c d e q = u := by
      have h := hF.apply_genInvCdf (continuous_w5Cdf hab hc hd he) hu.1 hu.2
      rwa [← hF.quantile_measure, ← measureOfCdf_eq hF, ← w5Measure_def, hquant] at h
    rw [w5Cdf_eq, ite_eq_right (not_le.mpr hq.1), ite_eq_left hq.2] at happly
    have hlog := congrArg Real.log (show Real.exp (-c * (q - a) ^ d / (b - q) ^ e) = 1 - u by
      linarith)
    rw [Real.log_exp] at hlog
    linarith [show -c * (q - a) ^ d / (b - q) ^ e = -(c * (q - a) ^ d / (b - q) ^ e) by ring]
  · intro heq
    have hcdf_q : w5Cdf a b c d e q = u := by
      rw [w5Cdf_eq, ite_eq_right (not_le.mpr hq.1), ite_eq_left hq.2,
        show -c * (q - a) ^ d / (b - q) ^ e = Real.log (1 - u) by
          rw [show -c * (q - a) ^ d / (b - q) ^ e = -(c * (q - a) ^ d / (b - q) ^ e) by ring,
            heq]; ring, Real.exp_log h1u]; ring
    refine quantile_measureOfCdf_eq hF (strictMonoOn_w5Cdf hc hd he) (fun x hx ↦ ?_) hu hcdf_q
    by_cases hxa : x ≤ a
    · simp [w5Cdf_eq, hxa] at hx
    · by_cases hxb : x < b
      · exact ⟨not_le.mp hxa, hxb⟩
      · simp [w5Cdf_eq, hxa, hxb] at hx

/-- `(w5Measure a b c d e).quantile u` solves `c * (q - a) ^ d / (b - q) ^ e = -log (1 - u)`. -/
theorem w5Quantile_equation {a b c d e : ℝ} (hab : a < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    c * ((w5Measure a b c d e).quantile u - a) ^ d /
        (b - (w5Measure a b c d e).quantile u) ^ e = -Real.log (1 - u) :=
  (quantile_w5Measure_eq_iff hab hc hd he hu
    (quantile_w5Measure_mem_Ioo hab hc hd he hu)).mp rfl

/-- When `d = e`, `w5Cdf a b c d d` reduces pointwise to the Kies four-parameter Weibull CDF. -/
theorem w5Cdf_eq_kiesWeibullCdf (a b c d t : ℝ) :
    w5Cdf a b c d d t =
      if t ≤ a then 0 else if t < b then 1 - Real.exp (-c * ((t - a) / (b - t)) ^ d) else 1 := by
  by_cases hta : t ≤ a
  · simp [w5Cdf_eq, hta]
  · by_cases htb : t < b
    · simp only [w5Cdf_eq, hta, htb, ↓reduceIte]
      rw [Real.div_rpow (sub_nonneg.mpr (not_le.mp hta).le) (sub_nonneg.mpr htb.le) d]
      congr 2; ring
    · simp [w5Cdf_eq, hta, htb]

end PhaniFiveParamWeibull

end Papers.arxiv_2503_19524
