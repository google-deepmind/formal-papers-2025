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
public import PaperLib.Statistics.Survival.ReversedHazard
public import TauCeti.Probability.Distributions.Weibull.Quantile

/-!
# Closed-Form Three-Parameter Weibull Distributions (Section 3.1.2)

Formalization of all seven three-parameter Weibull models in Section 3.1.2 of
`main.tex` (`arXiv:2503.19524v1`):
`MS(a, b, c)` (with its bridge to `propRevHazardMeasure (weibullMeasure b (a ^ -(1 / b))) c`),
`XTG(a, b, c)`, `KW_3(a, b, c)`, `GW_3(a, b, c)`, `EW(a, b, c)`, `GPW(a, b, c)`,
and `OW(a, b, c)`. All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2503.19524v1`), Section 3.1.2
  (lines 372--442).

## Formalization notes

* `XTG(a, b, c)` (line 393): inverse CDF prints leading factor `a` instead of `b`.
* `KW_3(a, b, c)` (line 397): notation `KW(a, b)` omits `c` and states `b ∈ ℝ`; `0 < b` is
  required for a valid CDF.
* `GW_3(a, b, c)` (line 404): upper support endpoint prints `(a c)^{1/b}` for `(a c)^{-1/b}`.
* `EW(a, b, c)` (lines 413, 417): line 413 omits `0 < c`, and line 417 prints
  `((2a - 1) + u(1 - a)) / u` instead of `(1 - u(1 - a)) / (1 - u)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_19524

section Helpers

private lemma quantile_Ioi_zero_eq {F : ℝ → ℝ} (hF : IsCdf F) (hnonpos : ∀ x ≤ 0, F x = 0)
    (hmono : StrictMonoOn F (Ioi 0)) {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : F q = u) :
    (measureOfCdf F).quantile u = q := by
  refine quantile_measureOfCdf_eq hF hmono (fun x hx ↦ ?_) hu hq
  by_contra hxn
  rw [hnonpos x (not_lt.mp hxn)] at hx
  exact absurd hx.1 (lt_irrefl 0)

private lemma strictMonoOn_Ioi_one_sub {F S₀ : ℝ → ℝ}
    (hF : ∀ t, F t = if t ≤ 0 then 0 else 1 - S₀ t) (hanti : StrictAntiOn S₀ (Ioi 0)) :
    StrictMonoOn F (Ioi 0) := fun x hx y hy hxy ↦ by
  simp only [hF, not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
  exact sub_lt_sub_left (hanti hx hy hxy) 1

private lemma strictMonoOn_Ioi_exp_neg {F H : ℝ → ℝ}
    (hF : ∀ t, F t = if t ≤ 0 then 0 else 1 - Real.exp (-H t))
    (hmono : StrictMonoOn H (Ioi 0)) : StrictMonoOn F (Ioi 0) :=
  strictMonoOn_Ioi_one_sub hF fun _ hx _ hy hxy ↦
    Real.exp_lt_exp.mpr (neg_lt_neg (hmono hx hy hxy))

private lemma survivalFun_Ioi {μ : Measure ℝ} {F S₀ : ℝ → ℝ} (hμ : μ = measureOfCdf F)
    (hF : IsCdf F) (h : ∀ t, F t = if t ≤ 0 then 0 else 1 - S₀ t) (t : ℝ) :
    survivalFun μ t = if t ≤ 0 then 1 else S₀ t := by
  rw [hμ, survivalFun_measureOfCdf hF, h t]; split_ifs <;> ring

private lemma tendsto_add_const_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) (c : ℝ) :
    Tendsto (fun t ↦ f t + c) atTop atTop :=
  tendsto_atTop.mpr fun M ↦ (tendsto_atTop.mp hf (M - c)).mono fun _ h ↦ by linarith

private lemma tendsto_const_add_atTop {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) (c : ℝ) :
    Tendsto (fun t ↦ c + f t) atTop atTop :=
  tendsto_atTop.mpr fun M ↦ (tendsto_atTop.mp hf (M - c)).mono fun _ h ↦ by linarith

end Helpers

section MudholkarSrivastava

/-- CDF of the Mudholkar–Srivastava exponentiated Weibull distribution `MS(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def msCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else (1 - Real.exp (-a * t ^ b)) ^ c
/-- Definitional unfolding of `msCdf`. -/
theorem msCdf_def (a b c : ℝ) :
    msCdf a b c = fun t ↦ if t ≤ 0 then 0 else (1 - Real.exp (-a * t ^ b)) ^ c := by rfl
/-- Pointwise evaluation of `msCdf`. -/
@[simp] theorem msCdf_apply (a b c t : ℝ) :
    msCdf a b c t = if t ≤ 0 then 0 else (1 - Real.exp (-a * t ^ b)) ^ c := by rfl

private lemma msCdf_eq_piecewise (a b c : ℝ) :
    msCdf a b c = fun t ↦ if t ≤ 0 then 0 else 1 - (1 - (1 - Real.exp (-a * t ^ b)) ^ c) := by
  ext t; rw [msCdf_apply]; split_ifs <;> ring

private lemma msSurv_continuous {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ 1 - (1 - Real.exp (-a * t ^ b)) ^ c) :=
  continuous_const.sub ((continuous_const.sub (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hb.le)))).rpow_const
      fun _ ↦ Or.inr hc.le)

/-- `msCdf a b c` is a valid cumulative distribution function for `a, b, c > 0`. -/
theorem isCdf_msCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsCdf (msCdf a b c) := by
  rw [msCdf_eq_piecewise]
  refine isCdf_piecewise_Ici (by simp [Real.zero_rpow hb.ne', Real.zero_rpow hc.ne']) ?_
    (msSurv_continuous hb hc).continuousOn ?_
  · intro x hx y _ hxy
    have hexp := Real.exp_le_exp.mpr (show -a * y ^ b ≤ -a * x ^ b by
      nlinarith [Real.rpow_le_rpow hx hxy hb.le])
    have hbase : 0 ≤ 1 - Real.exp (-a * x ^ b) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (Real.rpow_nonneg hx b)))
    exact sub_le_sub_left (Real.rpow_le_rpow hbase (sub_le_sub_left hexp 1) hc.le) 1
  · have h2 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-a * t ^ b)) ^ c) atTop (𝓝 1) := by
      simpa [Real.one_rpow] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.tendsto_exp_atBot.comp ((tendsto_rpow_atTop hb).const_mul_atTop_of_neg
          (neg_lt_zero.mpr ha)))).rpow_const (Or.inl (by norm_num))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h2

/-- `msCdf a b c` is continuous on `ℝ` for `a, b, c > 0`. -/
theorem continuous_msCdf {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) : Continuous (msCdf a b c) := by
  rw [msCdf_eq_piecewise]
  exact continuous_piecewise_Ici (by simp [Real.zero_rpow hb.ne', Real.zero_rpow hc.ne'])
    (msSurv_continuous hb hc).continuousOn

/-- Borel probability measure of `MS(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def msMeasure (a b c : ℝ) : Measure ℝ := measureOfCdf (msCdf a b c)
/-- Definitional unfolding of `msMeasure`. -/
theorem msMeasure_def (a b c : ℝ) : msMeasure a b c = measureOfCdf (msCdf a b c) := by rfl

/-- `msMeasure a b c` is a probability measure for `a, b, c > 0`. -/
theorem isProbabilityMeasure_msMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (msMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_msCdf ha hb hc)

/-- `msMeasure a b c` is atomless (`NullSingletonClass`) for `a, b, c > 0`. -/
theorem nullSingletonClass_msMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    NullSingletonClass (msMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_msCdf ha hb hc) (continuous_msCdf hb hc)

/-- CDF of `msMeasure a b c` for `a, b, c > 0`. -/
theorem cdf_msMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    cdf (msMeasure a b c) t = msCdf a b c t :=
  congrFun (cdf_measureOfCdf (isCdf_msCdf ha hb hc)) t

/-- Survival function of `msMeasure a b c` for `a, b, c > 0`. -/
theorem survivalFun_msMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    survivalFun (msMeasure a b c) t =
      if t ≤ 0 then 1 else 1 - (1 - Real.exp (-a * t ^ b)) ^ c := by
  rw [msMeasure_def, survivalFun_measureOfCdf (isCdf_msCdf ha hb hc), msCdf_apply]
  split_ifs <;> ring

/-- Exact identification of `MS(a, b, c)` with `propRevHazardMeasure`. -/
theorem msMeasure_eq_propRevHazardMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    msMeasure a b c =
      propRevHazardMeasure (TauCeti.Probability.weibullMeasure b (a ^ (-(1 / b)))) c := by
  have hs : 0 < a ^ (-(1 / b)) := Real.rpow_pos_of_pos ha _
  let _ := isProbabilityMeasure_msMeasure ha hb hc
  let _ := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hb hs
  let _ := isProbabilityMeasure_propRevHazardMeasure
    (μ := TauCeti.Probability.weibullMeasure b (a ^ (-(1 / b)))) hc
  refine (survivalFun_eq_iff _ _).mp fun t ↦ ?_
  rw [survivalFun_msMeasure ha hb hc, survivalFun_def, cdf_propRevHazardMeasure hc,
    TauCeti.Probability.cdf_weibullMeasure_eq hb hs]
  split_ifs with ht
  · rw [Real.zero_rpow hc.ne', sub_zero]
  · have hpow : (t / a ^ (-(1 / b))) ^ b = a * t ^ b := by
      rw [Real.div_rpow (not_le.mp ht).le hs.le, ← Real.rpow_mul ha.le, neg_mul,
        one_div_mul_cancel hb.ne', Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
    rw [hpow, neg_mul]

/-- Closed-form quantile function of `MS(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def msQuantile (a b c u : ℝ) : ℝ :=
  ((-1 / a) * Real.log (1 - u ^ (1 / c))) ^ (1 / b)
/-- Definitional unfolding of `msQuantile`. -/
theorem msQuantile_def (a b c : ℝ) :
    msQuantile a b c = fun u ↦ ((-1 / a) * Real.log (1 - u ^ (1 / c))) ^ (1 / b) := by rfl
/-- Pointwise evaluation of `msQuantile`. -/
@[simp] theorem msQuantile_apply (a b c u : ℝ) :
    msQuantile a b c u = ((-1 / a) * Real.log (1 - u ^ (1 / c))) ^ (1 / b) := by rfl

/-- Exact quantile identity for `msMeasure a b c` on `(0, 1)`. -/
theorem quantile_msMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (msMeasure a b c).quantile u = msQuantile a b c u := by
  have hsub : 0 < 1 - u ^ (1 / c) :=
    sub_pos.mpr (Real.rpow_lt_one hu.1.le hu.2 (one_div_pos.mpr hc))
  have harg : 0 < (-1 / a) * Real.log (1 - u ^ (1 / c)) := mul_pos_of_neg_of_neg
    (div_neg_of_neg_of_pos (by norm_num) ha)
    (Real.log_neg hsub (sub_lt_self 1 (Real.rpow_pos_of_pos hu.1 _)))
  have hq : 0 < msQuantile a b c u := Real.rpow_pos_of_pos harg _
  refine quantile_Ioi_zero_eq (isCdf_msCdf ha hb hc) (fun x hx ↦ by simp [msCdf_apply, hx])
    (fun x hx y _ hxy ↦ ?_) hu ?_
  · simp only [msCdf_apply, not_le.mpr hx, not_le.mpr (hx.trans hxy), ↓reduceIte]
    have hexp := Real.exp_lt_exp.mpr (show -a * y ^ b < -a * x ^ b by
      nlinarith [Real.rpow_lt_rpow (mem_Ioi.mp hx).le hxy hb])
    exact Real.rpow_lt_rpow (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (Real.rpow_pos_of_pos hx b)))).le
      (sub_lt_sub_left hexp 1) hc
  · rw [msCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, msQuantile_apply,
      ← Real.rpow_mul harg.le, one_div_mul_cancel hb.ne', Real.rpow_one,
      show -a * ((-1 / a) * Real.log (1 - u ^ (1 / c))) = Real.log (1 - u ^ (1 / c)) by
        field_simp [ha.ne'], Real.exp_log hsub, sub_sub_cancel, ← Real.rpow_mul hu.1.le,
      one_div_mul_cancel hc.ne', Real.rpow_one]

/-- Inverse-transform simulation of `MS(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_msQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (msQuantile a b c) (volume.restrict (Ioo (0 : ℝ) 1)) (msMeasure a b c) := by
  let _ := isProbabilityMeasure_msMeasure ha hb hc
  exact measurePreserving_of_eqOn_quantile ((((measurable_const.sub
    (measurable_id.pow_const (1 / c))).log).const_mul (-1 / a)).pow_const (1 / b))
    fun _ hu ↦ (quantile_msMeasure ha hb hc hu).symm

end MudholkarSrivastava

section XieTangGoh

/-- CDF of the Xie–Tang–Goh modified Weibull extension `XTG(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def xtgCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (a * b * (1 - Real.exp ((t / b) ^ c)))
/-- Definitional unfolding of `xtgCdf`. -/
theorem xtgCdf_def (a b c : ℝ) : xtgCdf a b c =
    fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (a * b * (1 - Real.exp ((t / b) ^ c))) := by rfl
/-- Pointwise evaluation of `xtgCdf`. -/
@[simp] theorem xtgCdf_apply (a b c t : ℝ) : xtgCdf a b c t =
    if t ≤ 0 then 0 else 1 - Real.exp (a * b * (1 - Real.exp ((t / b) ^ c))) := by rfl

private lemma xtgCdf_eq_exp_neg (a b c : ℝ) : xtgCdf a b c =
    fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-(a * b * (Real.exp ((t / b) ^ c) - 1))) := by
  ext t; rw [xtgCdf_apply]; split_ifs <;> [rfl; (congr 2; ring)]

private lemma xtgH_continuous {a b c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ a * b * (Real.exp ((t / b) ^ c) - 1)) :=
  continuous_const.mul ((Real.continuous_exp.comp
    ((continuous_id.div_const b).rpow_const fun _ ↦ Or.inr hc.le)).sub continuous_const)

/-- `xtgCdf a b c` is a valid cumulative distribution function for `a, b, c > 0`. -/
theorem isCdf_xtgCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsCdf (xtgCdf a b c) := by
  rw [xtgCdf_eq_exp_neg]
  refine isCdf_exp_neg_Ici (by simp [Real.zero_rpow hc.ne']) ?_
    (xtgH_continuous hc).continuousOn ?_
  · intro x hx _ _ hxy
    have hpow := Real.rpow_le_rpow (div_nonneg hx hb.le) (div_le_div_of_nonneg_right hxy hb.le)
      hc.le
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr hpow) 1)
      (mul_pos ha hb).le
  · exact (tendsto_add_const_atTop (Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop hc).comp (tendsto_id.atTop_div_const hb))) (-1)).const_mul_atTop
      (mul_pos ha hb)

/-- `xtgCdf a b c` is continuous on `ℝ` for `a, b, c > 0`. -/
theorem continuous_xtgCdf {a b c : ℝ} (hc : 0 < c) : Continuous (xtgCdf a b c) := by
  rw [xtgCdf_eq_exp_neg]
  exact continuous_exp_neg_Ici (by simp [Real.zero_rpow hc.ne']) (xtgH_continuous hc).continuousOn

/-- Borel probability measure of `XTG(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def xtgMeasure (a b c : ℝ) : Measure ℝ := measureOfCdf (xtgCdf a b c)
/-- Definitional unfolding of `xtgMeasure`. -/
theorem xtgMeasure_def (a b c : ℝ) : xtgMeasure a b c = measureOfCdf (xtgCdf a b c) := by rfl

/-- `xtgMeasure a b c` is a probability measure for `a, b, c > 0`. -/
theorem isProbabilityMeasure_xtgMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (xtgMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_xtgCdf ha hb hc)

/-- `xtgMeasure a b c` is atomless (`NullSingletonClass`) for `a, b, c > 0`. -/
theorem nullSingletonClass_xtgMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    NullSingletonClass (xtgMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_xtgCdf ha hb hc) (continuous_xtgCdf hc)

/-- CDF of `xtgMeasure a b c` for `a, b, c > 0`. -/
theorem cdf_xtgMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    cdf (xtgMeasure a b c) t = xtgCdf a b c t :=
  congrFun (cdf_measureOfCdf (isCdf_xtgCdf ha hb hc)) t

/-- Survival function of `xtgMeasure a b c` for `a, b, c > 0`. -/
theorem survivalFun_xtgMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    survivalFun (xtgMeasure a b c) t =
      if t ≤ 0 then 1 else Real.exp (a * b * (1 - Real.exp ((t / b) ^ c))) := by
  rw [xtgMeasure_def, survivalFun_measureOfCdf (isCdf_xtgCdf ha hb hc), xtgCdf_apply]
  split_ifs <;> ring

/-- Repaired closed-form quantile function of `XTG(a, b, c)` (replacing the source typo leading
coefficient `a` at line 393 of `main.tex` with `b`). -/
@[nolint defsWithUnderscore]
noncomputable def xtgQuantile (a b c u : ℝ) : ℝ :=
  b * (Real.log (1 - (1 / (a * b)) * Real.log (1 - u))) ^ (1 / c)
/-- Definitional unfolding of `xtgQuantile`. -/
theorem xtgQuantile_def (a b c : ℝ) : xtgQuantile a b c =
    fun u ↦ b * (Real.log (1 - (1 / (a * b)) * Real.log (1 - u))) ^ (1 / c) := by rfl
/-- Pointwise evaluation of `xtgQuantile`. -/
@[simp] theorem xtgQuantile_apply (a b c u : ℝ) : xtgQuantile a b c u =
    b * (Real.log (1 - (1 / (a * b)) * Real.log (1 - u))) ^ (1 / c) := by rfl

/-- Exact quantile identity for `xtgMeasure a b c` on `(0, 1)`. -/
theorem quantile_xtgMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (xtgMeasure a b c).quantile u = xtgQuantile a b c u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hinner : 1 < 1 - (1 / (a * b)) * Real.log (1 - u) := lt_sub_iff_add_lt'.mpr (by
    simpa using mul_neg_of_pos_of_neg (one_div_pos.mpr (mul_pos ha hb))
      (Real.log_neg h1u (sub_lt_self 1 hu.1)))
  have hlog2 : 0 < Real.log (1 - (1 / (a * b)) * Real.log (1 - u)) := Real.log_pos hinner
  have hq : 0 < xtgQuantile a b c u := mul_pos hb (Real.rpow_pos_of_pos hlog2 _)
  refine quantile_Ioi_zero_eq (isCdf_xtgCdf ha hb hc) (fun x hx ↦ by simp [xtgCdf_apply, hx])
    (strictMonoOn_Ioi_exp_neg (fun t ↦ by rw [xtgCdf_eq_exp_neg]) fun x hx _ _ hxy ↦
      mul_lt_mul_of_pos_left (sub_lt_sub_right (Real.exp_lt_exp.mpr
        (Real.rpow_lt_rpow (div_pos hx hb).le (div_lt_div_of_pos_right hxy hb) hc)) 1)
        (mul_pos ha hb)) hu ?_
  rw [xtgCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, xtgQuantile_apply,
    mul_div_cancel_left₀ _ hb.ne', ← Real.rpow_mul hlog2.le, one_div_mul_cancel hc.ne',
    Real.rpow_one, Real.exp_log (zero_lt_one.trans hinner),
    show a * b * (1 - (1 - (1 / (a * b)) * Real.log (1 - u))) = Real.log (1 - u) by
      field_simp [ha.ne', hb.ne']; ring, Real.exp_log h1u, sub_sub_cancel]

/-- Inverse-transform simulation of `XTG(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_xtgQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (xtgQuantile a b c)
      (volume.restrict (Ioo (0 : ℝ) 1)) (xtgMeasure a b c) := by
  let _ := isProbabilityMeasure_xtgMeasure ha hb hc
  exact measurePreserving_of_eqOn_quantile ((((measurable_const.sub
    ((measurable_const.sub measurable_id).log.const_mul (1 / (a * b)))).log).pow_const
    (1 / c)).const_mul b) fun _ hu ↦ (quantile_xtgMeasure ha hb hc hu).symm

end XieTangGoh

section ExponentiatedInverseWeibull

/-- CDF of the exponentiated inverse Weibull distribution `KW_3(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def kw3Cdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - (1 - Real.exp (-a * t ^ (-c))) ^ b
/-- Definitional unfolding of `kw3Cdf`. -/
theorem kw3Cdf_def (a b c : ℝ) :
    kw3Cdf a b c = fun t ↦ if t ≤ 0 then 0 else 1 - (1 - Real.exp (-a * t ^ (-c))) ^ b := by rfl
/-- Pointwise evaluation of `kw3Cdf`. -/
@[simp] theorem kw3Cdf_apply (a b c t : ℝ) :
    kw3Cdf a b c t = if t ≤ 0 then 0 else 1 - (1 - Real.exp (-a * t ^ (-c))) ^ b := by rfl

private lemma kw3Surv_strictAntiOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictAntiOn (fun t : ℝ ↦ (1 - Real.exp (-a * t ^ (-c))) ^ b) (Ioi 0) := by
  intro x hx y hy hxy
  have hexp := Real.exp_lt_exp.mpr (show -a * x ^ (-c) < -a * y ^ (-c) by
    nlinarith [Real.rpow_lt_rpow_of_neg hx hxy (neg_lt_zero.mpr hc)])
  have hbase : 0 < 1 - Real.exp (-a * y ^ (-c)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (Real.rpow_pos_of_pos hy _)))
  exact Real.rpow_lt_rpow hbase.le (sub_lt_sub_left hexp 1) hb

private lemma kw3Surv_continuousOn {a b c : ℝ} (hb : 0 < b) :
    ContinuousOn (fun t : ℝ ↦ (1 - Real.exp (-a * t ^ (-c))) ^ b) (Ioi 0) :=
  (continuousOn_const.sub (Real.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦
      Or.inl (ne_of_gt ht))))).rpow_const fun _ _ ↦ Or.inr hb.le

private lemma kw3Surv_tendsto_zero {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-a * t ^ (-c))) ^ b) (𝓝[>] 0) (𝓝 1) := by
  have hpow0 : Tendsto (fun t : ℝ ↦ t ^ c) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hc.ne'] using ((continuous_id.rpow_const
      fun _ ↦ Or.inr hc.le).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun t : ℝ ↦ t ^ (-c)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
      (eventually_nhdsWithin_of_forall fun _ ht ↦ Real.rpow_pos_of_pos ht c))).congr' (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact (Real.rpow_neg ht.le c).symm)
  have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-a * t ^ (-c))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (Real.tendsto_exp_atBot.comp (hinv.const_mul_atTop_of_neg (neg_lt_zero.mpr ha)))
  simpa [Real.one_rpow] using hsub.rpow_const (Or.inl one_ne_zero)

/-- `kw3Cdf a b c` is a valid cumulative distribution function for `a, b, c > 0`. -/
theorem isCdf_kw3Cdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsCdf (kw3Cdf a b c) := by
  refine isCdf_piecewise_Ioi_zero (kw3Surv_strictAntiOn ha hb hc).antitoneOn
    (kw3Surv_continuousOn hb) (kw3Surv_tendsto_zero ha hc) ?_
  have hmul : Tendsto (fun t : ℝ ↦ -(a * t ^ (-c))) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hc)).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (Real.rpow_neg ht c).symm)
    simpa using ((tendsto_const_nhds (x := a)).mul h0).neg
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(a * t ^ (-c)))) atTop (𝓝 1) := by
    convert (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp hmul <;> simp
  simpa [Real.zero_rpow hb.ne'] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).rpow_const (Or.inr hb.le)

/-- `kw3Cdf a b c` is continuous on `ℝ` for `a, b, c > 0`. -/
theorem continuous_kw3Cdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Continuous (kw3Cdf a b c) :=
  continuous_piecewise_Ioi_zero (kw3Surv_continuousOn hb) (kw3Surv_tendsto_zero ha hc)

/-- Borel probability measure of `KW_3(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def kw3Measure (a b c : ℝ) : Measure ℝ := measureOfCdf (kw3Cdf a b c)
/-- Definitional unfolding of `kw3Measure`. -/
theorem kw3Measure_def (a b c : ℝ) : kw3Measure a b c = measureOfCdf (kw3Cdf a b c) := by rfl

/-- `kw3Measure a b c` is a probability measure for `a, b, c > 0`. -/
theorem isProbabilityMeasure_kw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (kw3Measure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_kw3Cdf ha hb hc)

/-- `kw3Measure a b c` is atomless (`NullSingletonClass`) for `a, b, c > 0`. -/
theorem nullSingletonClass_kw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    NullSingletonClass (kw3Measure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_kw3Cdf ha hb hc) (continuous_kw3Cdf ha hb hc)

/-- CDF of `kw3Measure a b c` for `a, b, c > 0`. -/
theorem cdf_kw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    cdf (kw3Measure a b c) t = kw3Cdf a b c t :=
  congrFun (cdf_measureOfCdf (isCdf_kw3Cdf ha hb hc)) t

/-- Survival function of `kw3Measure a b c` for `a, b, c > 0`. -/
theorem survivalFun_kw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    survivalFun (kw3Measure a b c) t =
      if t ≤ 0 then 1 else (1 - Real.exp (-a * t ^ (-c))) ^ b :=
  survivalFun_Ioi (kw3Measure_def a b c) (isCdf_kw3Cdf ha hb hc) (kw3Cdf_apply a b c) t

/-- Closed-form quantile function of `KW_3(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def kw3Quantile (a b c u : ℝ) : ℝ :=
  ((-a) / Real.log (1 - (1 - u) ^ (1 / b))) ^ (1 / c)
/-- Definitional unfolding of `kw3Quantile`. -/
theorem kw3Quantile_def (a b c : ℝ) :
    kw3Quantile a b c = fun u ↦ ((-a) / Real.log (1 - (1 - u) ^ (1 / b))) ^ (1 / c) := by rfl
/-- Pointwise evaluation of `kw3Quantile`. -/
@[simp] theorem kw3Quantile_apply (a b c u : ℝ) :
    kw3Quantile a b c u = ((-a) / Real.log (1 - (1 - u) ^ (1 / b))) ^ (1 / c) := by rfl

/-- Exact quantile identity for `kw3Measure a b c` on `(0, 1)`. -/
theorem quantile_kw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (kw3Measure a b c).quantile u = kw3Quantile a b c u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hsub : 0 < 1 - (1 - u) ^ (1 / b) :=
    sub_pos.mpr (Real.rpow_lt_one h1u.le (sub_lt_self 1 hu.1) (one_div_pos.mpr hb))
  have harg : 0 < (-a) / Real.log (1 - (1 - u) ^ (1 / b)) := div_pos_of_neg_of_neg
    (neg_lt_zero.mpr ha) (Real.log_neg hsub (sub_lt_self 1 (Real.rpow_pos_of_pos h1u _)))
  have hq : 0 < kw3Quantile a b c u := Real.rpow_pos_of_pos harg _
  refine quantile_Ioi_zero_eq (isCdf_kw3Cdf ha hb hc) (fun x hx ↦ by simp [kw3Cdf_apply, hx])
    (strictMonoOn_Ioi_one_sub (kw3Cdf_apply a b c) (kw3Surv_strictAntiOn ha hb hc)) hu ?_
  rw [kw3Cdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, kw3Quantile_apply,
    ← Real.rpow_mul harg.le, show (1 / c) * (-c) = -1 by field_simp [hc.ne'],
    Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ (neg_ne_zero.mpr ha.ne'),
    Real.exp_log hsub, sub_sub_cancel, ← Real.rpow_mul h1u.le, one_div_mul_cancel hb.ne',
    Real.rpow_one, sub_sub_cancel]

/-- Inverse-transform simulation of `KW_3(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_kw3Quantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (kw3Quantile a b c)
      (volume.restrict (Ioo (0 : ℝ) 1)) (kw3Measure a b c) := by
  let _ := isProbabilityMeasure_kw3Measure ha hb hc
  exact measurePreserving_of_eqOn_quantile ((measurable_const.div (measurable_const.sub
    ((measurable_const.sub measurable_id).pow_const (1 / b))).log).pow_const (1 / c))
    fun _ hu ↦ (quantile_kw3Measure ha hb hc hu).symm

end ExponentiatedInverseWeibull

section GeneralizedWeibull

/-- CDF of the Mudholkar–Srivastava–Kollia generalized Weibull distribution `GW_3(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def gw3Cdf (a b c t : ℝ) : ℝ := if t ≤ 0 then 0 else
  if t < (a * c) ^ (-(1 / b)) then 1 - (1 - a * c * t ^ b) ^ (1 / c) else 1
/-- Definitional unfolding of `gw3Cdf`. -/
theorem gw3Cdf_def (a b c : ℝ) : gw3Cdf a b c = fun t ↦ if t ≤ 0 then 0 else
    if t < (a * c) ^ (-(1 / b)) then 1 - (1 - a * c * t ^ b) ^ (1 / c) else 1 := by rfl
/-- Pointwise evaluation of `gw3Cdf`. -/
@[simp] theorem gw3Cdf_apply (a b c t : ℝ) : gw3Cdf a b c t = if t ≤ 0 then 0 else
    if t < (a * c) ^ (-(1 / b)) then 1 - (1 - a * c * t ^ b) ^ (1 / c) else 1 := by rfl

private lemma gw3_endpoint_pow {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * c * ((a * c) ^ (-(1 / b))) ^ b = 1 := by
  have hac : 0 < a * c := mul_pos ha hc
  rw [← Real.rpow_mul hac.le, neg_mul, one_div_mul_cancel hb.ne', Real.rpow_neg_one,
    mul_inv_cancel₀ hac.ne']

private lemma gw3Surv_continuous {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ (1 - a * c * t ^ b) ^ (1 / c)) :=
  (continuous_const.sub (continuous_const.mul
    (continuous_id.rpow_const fun _ ↦ Or.inr hb.le))).rpow_const
      fun _ ↦ Or.inr (one_div_pos.mpr hc).le

private lemma gw3Surv_strictAntiOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictAntiOn (fun t : ℝ ↦ (1 - a * c * t ^ b) ^ (1 / c)) (Ioo 0 ((a * c) ^ (-(1 / b)))) := by
  intro x hx y hy hxy
  have hac : 0 < a * c := mul_pos ha hc
  have hbase : 0 < 1 - a * c * y ^ b := sub_pos.mpr (by
    have hlt := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hy.1.le hy.2 hb) hac
    rwa [gw3_endpoint_pow ha hb hc] at hlt)
  exact Real.rpow_lt_rpow hbase.le
    (sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.1.le hxy hb) hac) 1)
    (one_div_pos.mpr hc)

private lemma gw3Surv_tendsto_zero {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (1 - a * c * t ^ b) ^ (1 / c)) (𝓝[>] 0) (𝓝 1) := by
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  convert ((gw3Surv_continuous (a := a) hb hc).continuousAt (x := (0 : ℝ))).tendsto using 2
  simp [Real.zero_rpow hb.ne']

private lemma gw3Surv_tendsto_end {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ (1 - a * c * t ^ b) ^ (1 / c))
      (𝓝[<] ((a * c) ^ (-(1 / b)))) (𝓝 0) := by
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  convert ((gw3Surv_continuous (a := a) hb hc).continuousAt
    (x := (a * c) ^ (-(1 / b)))).tendsto using 2
  rw [gw3_endpoint_pow ha hb hc, sub_self, Real.zero_rpow (one_div_pos.mpr hc).ne']

/-- `gw3Cdf a b c` is a valid cumulative distribution function for `a, b, c > 0`. -/
theorem isCdf_gw3Cdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : IsCdf (gw3Cdf a b c) :=
  isCdf_piecewise_Ioo (Real.rpow_pos_of_pos (mul_pos ha hc) _)
    (gw3Surv_strictAntiOn ha hb hc).antitoneOn (gw3Surv_continuous hb hc).continuousOn
    (gw3Surv_tendsto_zero hb hc) (gw3Surv_tendsto_end ha hb hc)

/-- `gw3Cdf a b c` is continuous on `ℝ` for `a, b, c > 0`. -/
theorem continuous_gw3Cdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Continuous (gw3Cdf a b c) :=
  continuous_piecewise_Ioo (Real.rpow_pos_of_pos (mul_pos ha hc) _)
    (gw3Surv_continuous hb hc).continuousOn (gw3Surv_tendsto_zero hb hc)
    (gw3Surv_tendsto_end ha hb hc)

/-- Borel probability measure of `GW_3(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def gw3Measure (a b c : ℝ) : Measure ℝ := measureOfCdf (gw3Cdf a b c)
/-- Definitional unfolding of `gw3Measure`. -/
theorem gw3Measure_def (a b c : ℝ) : gw3Measure a b c = measureOfCdf (gw3Cdf a b c) := by rfl

/-- `gw3Measure a b c` is a probability measure for `a, b, c > 0`. -/
theorem isProbabilityMeasure_gw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (gw3Measure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_gw3Cdf ha hb hc)

/-- `gw3Measure a b c` is atomless (`NullSingletonClass`) for `a, b, c > 0`. -/
theorem nullSingletonClass_gw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    NullSingletonClass (gw3Measure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_gw3Cdf ha hb hc) (continuous_gw3Cdf ha hb hc)

/-- CDF of `gw3Measure a b c` for `a, b, c > 0`. -/
theorem cdf_gw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    cdf (gw3Measure a b c) t = gw3Cdf a b c t :=
  congrFun (cdf_measureOfCdf (isCdf_gw3Cdf ha hb hc)) t

/-- Survival function of `gw3Measure a b c` for `a, b, c > 0`. -/
theorem survivalFun_gw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    survivalFun (gw3Measure a b c) t =
      if t ≤ 0 then 1 else
        if t < (a * c) ^ (-(1 / b)) then (1 - a * c * t ^ b) ^ (1 / c) else 0 := by
  rw [gw3Measure_def, survivalFun_measureOfCdf (isCdf_gw3Cdf ha hb hc), gw3Cdf_apply]
  split_ifs <;> ring

/-- Closed-form quantile function of `GW_3(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def gw3Quantile (a b c u : ℝ) : ℝ := ((1 - (1 - u) ^ c) / (a * c)) ^ (1 / b)
/-- Definitional unfolding of `gw3Quantile`. -/
theorem gw3Quantile_def (a b c : ℝ) :
    gw3Quantile a b c = fun u ↦ ((1 - (1 - u) ^ c) / (a * c)) ^ (1 / b) := by rfl
/-- Pointwise evaluation of `gw3Quantile`. -/
@[simp] theorem gw3Quantile_apply (a b c u : ℝ) :
    gw3Quantile a b c u = ((1 - (1 - u) ^ c) / (a * c)) ^ (1 / b) := by rfl

/-- Exact quantile identity for `gw3Measure a b c` on `(0, 1)`. -/
theorem quantile_gw3Measure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (gw3Measure a b c).quantile u = gw3Quantile a b c u := by
  have hac : 0 < a * c := mul_pos ha hc
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have harg : 0 < (1 - (1 - u) ^ c) / (a * c) :=
    div_pos (sub_pos.mpr (Real.rpow_lt_one h1u.le (sub_lt_self 1 hu.1) hc)) hac
  have hq : 0 < gw3Quantile a b c u := Real.rpow_pos_of_pos harg _
  have harg_lt : (1 - (1 - u) ^ c) / (a * c) < (a * c) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← one_div]
    exact div_lt_div_of_pos_right (sub_lt_self 1 (Real.rpow_pos_of_pos h1u c)) hac
  have hq_lt : gw3Quantile a b c u < (a * c) ^ (-(1 / b)) := by
    have h := Real.rpow_lt_rpow harg.le harg_lt (one_div_pos.mpr hb)
    rwa [← Real.rpow_mul hac.le, neg_one_mul] at h
  refine quantile_measureOfCdf_eq (s := Ioo 0 ((a * c) ^ (-(1 / b)))) (isCdf_gw3Cdf ha hb hc)
    (fun x hx y hy hxy ↦ ?_) (fun x hx ↦ ?_) hu ?_
  · simp only [gw3Cdf_apply, not_le.mpr hx.1, not_le.mpr hy.1, hx.2, hy.2, ↓reduceIte]
    exact sub_lt_sub_left (gw3Surv_strictAntiOn ha hb hc hx hy hxy) 1
  · rw [gw3Cdf_apply] at hx; split_ifs at hx with hx0 hxR
    · exact absurd hx.1 (lt_irrefl 0)
    · exact ⟨not_le.mp hx0, hxR⟩
    · exact absurd hx.2 (lt_irrefl 1)
  · rw [gw3Cdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt,
      ite_eq_left_iff.mpr fun h ↦ absurd hq_lt h, gw3Quantile_apply,
      ← Real.rpow_mul harg.le, one_div_mul_cancel hb.ne', Real.rpow_one,
      mul_div_cancel₀ _ hac.ne', sub_sub_cancel, ← Real.rpow_mul h1u.le,
      mul_one_div_cancel hc.ne', Real.rpow_one, sub_sub_cancel]

/-- Inverse-transform simulation of `GW_3(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_gw3Quantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (gw3Quantile a b c)
      (volume.restrict (Ioo (0 : ℝ) 1)) (gw3Measure a b c) := by
  let _ := isProbabilityMeasure_gw3Measure ha hb hc
  exact measurePreserving_of_eqOn_quantile (((measurable_const.sub
    ((measurable_const.sub measurable_id).pow_const c)).div_const (a * c)).pow_const (1 / b))
    fun _ hu ↦ (quantile_gw3Measure ha hb hc hu).symm

end GeneralizedWeibull

section ExtendedWeibull

/-- CDF of the Ghitany–Al-Hussaini–Al-Jarallah extended Weibull distribution `EW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def ewCdf (a b c t : ℝ) : ℝ := if t ≤ 0 then 0 else
  1 - (a * Real.exp (-(b * t) ^ c)) / (1 - (1 - a) * Real.exp (-(b * t) ^ c))
/-- Definitional unfolding of `ewCdf`. -/
theorem ewCdf_def (a b c : ℝ) : ewCdf a b c = fun t ↦ if t ≤ 0 then 0 else
    1 - (a * Real.exp (-(b * t) ^ c)) / (1 - (1 - a) * Real.exp (-(b * t) ^ c)) := by rfl
/-- Pointwise evaluation of `ewCdf`. -/
@[simp] theorem ewCdf_apply (a b c t : ℝ) : ewCdf a b c t = if t ≤ 0 then 0 else
    1 - (a * Real.exp (-(b * t) ^ c)) / (1 - (1 - a) * Real.exp (-(b * t) ^ c)) := by rfl

private lemma ew_denom_pos {a E : ℝ} (ha : 0 < a) (hE₀ : 0 < E) (hE₁ : E ≤ 1) :
    0 < 1 - (1 - a) * E := by nlinarith

private lemma ewSurv_continuousOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ContinuousOn
      (fun t : ℝ ↦ (a * Real.exp (-(b * t) ^ c)) / (1 - (1 - a) * Real.exp (-(b * t) ^ c)))
      (Ici 0) := by
  have hE : Continuous (fun t : ℝ ↦ Real.exp (-(b * t) ^ c)) := Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hc.le).neg
  refine (continuous_const.mul hE).continuousOn.div
    (continuous_const.sub (continuous_const.mul hE)).continuousOn fun t ht ↦ ?_
  exact (ew_denom_pos ha (Real.exp_pos _) (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (mul_nonneg hb.le ht) c)))).ne'

private lemma ewSurv_strictAntiOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictAntiOn
      (fun t : ℝ ↦ (a * Real.exp (-(b * t) ^ c)) / (1 - (1 - a) * Real.exp (-(b * t) ^ c)))
      (Ici 0) := by
  intro x hx y _ hxy
  have hElt : Real.exp (-(b * y) ^ c) < Real.exp (-(b * x) ^ c) := Real.exp_lt_exp.mpr
    (neg_lt_neg (Real.rpow_lt_rpow (mul_nonneg hb.le hx) (mul_lt_mul_of_pos_left hxy hb) hc))
  have hEx : Real.exp (-(b * x) ^ c) ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (mul_nonneg hb.le hx) c))
  rw [div_lt_div_iff₀ (ew_denom_pos ha (Real.exp_pos _) (hElt.le.trans hEx))
    (ew_denom_pos ha (Real.exp_pos _) hEx)]
  have hid : a * Real.exp (-(b * x) ^ c) * (1 - (1 - a) * Real.exp (-(b * y) ^ c)) -
      a * Real.exp (-(b * y) ^ c) * (1 - (1 - a) * Real.exp (-(b * x) ^ c)) =
      a * (Real.exp (-(b * x) ^ c) - Real.exp (-(b * y) ^ c)) := by ring
  linarith [mul_pos ha (sub_pos.mpr hElt)]

/-- `ewCdf a b c` is a valid cumulative distribution function for `a, b, c > 0`. -/
theorem isCdf_ewCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : IsCdf (ewCdf a b c) := by
  refine isCdf_piecewise_Ici (by simp [Real.zero_rpow hc.ne', div_self ha.ne'])
    (ewSurv_strictAntiOn ha hb hc).antitoneOn (ewSurv_continuousOn ha hb hc) ?_
  have hE : Tendsto (fun t : ℝ ↦ Real.exp (-(b * t) ^ c)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_rpow_atTop hc).comp (tendsto_id.const_mul_atTop hb)))
  convert ((tendsto_const_nhds (x := a)).mul hE).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := 1 - a)).mul hE))
    (by simp); simp

/-- `ewCdf a b c` is continuous on `ℝ` for `a, b, c > 0`. -/
theorem continuous_ewCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Continuous (ewCdf a b c) :=
  continuous_piecewise_Ici (by simp [Real.zero_rpow hc.ne', div_self ha.ne'])
    (ewSurv_continuousOn ha hb hc)

/-- Borel probability measure of `EW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def ewMeasure (a b c : ℝ) : Measure ℝ := measureOfCdf (ewCdf a b c)
/-- Definitional unfolding of `ewMeasure`. -/
theorem ewMeasure_def (a b c : ℝ) : ewMeasure a b c = measureOfCdf (ewCdf a b c) := by rfl

/-- `ewMeasure a b c` is a probability measure for `a, b, c > 0`. -/
theorem isProbabilityMeasure_ewMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (ewMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_ewCdf ha hb hc)

/-- `ewMeasure a b c` is atomless (`NullSingletonClass`) for `a, b, c > 0`. -/
theorem nullSingletonClass_ewMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    NullSingletonClass (ewMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_ewCdf ha hb hc) (continuous_ewCdf ha hb hc)

/-- CDF of `ewMeasure a b c` for `a, b, c > 0`. -/
theorem cdf_ewMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    cdf (ewMeasure a b c) t = ewCdf a b c t :=
  congrFun (cdf_measureOfCdf (isCdf_ewCdf ha hb hc)) t

/-- Survival function of `ewMeasure a b c` for `a, b, c > 0`. -/
theorem survivalFun_ewMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    survivalFun (ewMeasure a b c) t =
      if t ≤ 0 then 1 else
        (a * Real.exp (-(b * t) ^ c)) / (1 - (1 - a) * Real.exp (-(b * t) ^ c)) :=
  survivalFun_Ioi (ewMeasure_def a b c) (isCdf_ewCdf ha hb hc) (ewCdf_apply a b c) t

/-- Repaired closed-form quantile function of `EW(a, b, c)` (correcting line 417 of `main.tex`
from `((2a - 1) + u(1 - a)) / u` to `(1 - u(1 - a)) / (1 - u)`). -/
@[nolint defsWithUnderscore]
noncomputable def ewQuantile (a b c u : ℝ) : ℝ :=
  (1 / b) * (Real.log ((1 - u * (1 - a)) / (1 - u))) ^ (1 / c)
/-- Definitional unfolding of `ewQuantile`. -/
theorem ewQuantile_def (a b c : ℝ) : ewQuantile a b c =
    fun u ↦ (1 / b) * (Real.log ((1 - u * (1 - a)) / (1 - u))) ^ (1 / c) := by rfl
/-- Pointwise evaluation of `ewQuantile`. -/
@[simp] theorem ewQuantile_apply (a b c u : ℝ) : ewQuantile a b c u =
    (1 / b) * (Real.log ((1 - u * (1 - a)) / (1 - u))) ^ (1 / c) := by rfl

/-- Exact quantile identity for `ewMeasure a b c` on `(0, 1)`. -/
theorem quantile_ewMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (ewMeasure a b c).quantile u = ewQuantile a b c u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hnum_gt : 1 - u < 1 - u * (1 - a) := by nlinarith [hu.1]
  have hdiv_gt : 1 < (1 - u * (1 - a)) / (1 - u) := (one_lt_div h1u).mpr hnum_gt
  have hlog : 0 < Real.log ((1 - u * (1 - a)) / (1 - u)) := Real.log_pos hdiv_gt
  have hq : 0 < ewQuantile a b c u := mul_pos (one_div_pos.mpr hb) (Real.rpow_pos_of_pos hlog _)
  refine quantile_Ioi_zero_eq (isCdf_ewCdf ha hb hc) (fun x hx ↦ by simp [ewCdf_apply, hx])
    (strictMonoOn_Ioi_one_sub (ewCdf_apply a b c)
      ((ewSurv_strictAntiOn ha hb hc).mono fun _ hx ↦ hx.le)) hu ?_
  rw [ewCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, ewQuantile_apply,
    show b * ((1 / b) * (Real.log ((1 - u * (1 - a)) / (1 - u))) ^ (1 / c)) =
      (Real.log ((1 - u * (1 - a)) / (1 - u))) ^ (1 / c) by field_simp [hb.ne'],
    ← Real.rpow_mul hlog.le, one_div_mul_cancel hc.ne', Real.rpow_one, Real.exp_neg,
    Real.exp_log (zero_lt_one.trans hdiv_gt), inv_div]
  field_simp [(h1u.trans hnum_gt).ne']
  rw [show 1 - u * (1 - a) - (1 - u) * (1 - a) = a by ring, mul_div_cancel_left₀ _ ha.ne',
    sub_sub_cancel]

/-- Inverse-transform simulation of `EW(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_ewQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (ewQuantile a b c) (volume.restrict (Ioo (0 : ℝ) 1)) (ewMeasure a b c) := by
  let _ := isProbabilityMeasure_ewMeasure ha hb hc
  exact measurePreserving_of_eqOn_quantile ((((measurable_const.sub
    (measurable_id.mul_const (1 - a))).div (measurable_const.sub measurable_id)).log.pow_const
    (1 / c)).const_mul (1 / b)) fun _ hu ↦ (quantile_ewMeasure ha hb hc hu).symm

end ExtendedWeibull

section GeneralizedPowerWeibull

/-- CDF of the Nikulin–Haghighi generalized power Weibull distribution `GPW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def gpwCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - Real.exp (1 - (1 + a * t ^ b) ^ (1 / c))
/-- Definitional unfolding of `gpwCdf`. -/
theorem gpwCdf_def (a b c : ℝ) : gpwCdf a b c =
    fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (1 - (1 + a * t ^ b) ^ (1 / c)) := by rfl
/-- Pointwise evaluation of `gpwCdf`. -/
@[simp] theorem gpwCdf_apply (a b c t : ℝ) : gpwCdf a b c t =
    if t ≤ 0 then 0 else 1 - Real.exp (1 - (1 + a * t ^ b) ^ (1 / c)) := by rfl

private lemma gpwCdf_eq_exp_neg (a b c : ℝ) : gpwCdf a b c =
    fun t ↦ if t ≤ 0 then 0 else 1 - Real.exp (-((1 + a * t ^ b) ^ (1 / c) - 1)) := by
  ext t; rw [gpwCdf_apply]; split_ifs <;> [rfl; (congr 2; ring)]

private lemma gpwH_continuous {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ (1 + a * t ^ b) ^ (1 / c) - 1) :=
  ((continuous_const.add (continuous_const.mul
    (continuous_id.rpow_const fun _ ↦ Or.inr hb.le))).rpow_const
      fun _ ↦ Or.inr (one_div_pos.mpr hc).le).sub continuous_const

/-- `gpwCdf a b c` is a valid cumulative distribution function for `a, b, c > 0`. -/
theorem isCdf_gpwCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsCdf (gpwCdf a b c) := by
  rw [gpwCdf_eq_exp_neg]
  refine isCdf_exp_neg_Ici (by simp [Real.zero_rpow hb.ne']) ?_
    (gpwH_continuous hb hc).continuousOn ?_
  · intro x hx _ _ hxy
    have hbase : 0 ≤ 1 + a * x ^ b :=
      add_nonneg zero_le_one (mul_nonneg ha.le (Real.rpow_nonneg hx b))
    exact sub_le_sub_right (Real.rpow_le_rpow hbase
      (by nlinarith [Real.rpow_le_rpow hx hxy hb.le]) (one_div_pos.mpr hc).le) 1
  · exact tendsto_add_const_atTop ((tendsto_rpow_atTop (one_div_pos.mpr hc)).comp
      (tendsto_const_add_atTop ((tendsto_rpow_atTop hb).const_mul_atTop ha) 1)) (-1)

/-- `gpwCdf a b c` is continuous on `ℝ` for `a, b, c > 0`. -/
theorem continuous_gpwCdf {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) : Continuous (gpwCdf a b c) := by
  rw [gpwCdf_eq_exp_neg]
  exact continuous_exp_neg_Ici (by simp [Real.zero_rpow hb.ne'])
    (gpwH_continuous hb hc).continuousOn

/-- Borel probability measure of `GPW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def gpwMeasure (a b c : ℝ) : Measure ℝ := measureOfCdf (gpwCdf a b c)
/-- Definitional unfolding of `gpwMeasure`. -/
theorem gpwMeasure_def (a b c : ℝ) : gpwMeasure a b c = measureOfCdf (gpwCdf a b c) := by rfl

/-- `gpwMeasure a b c` is a probability measure for `a, b, c > 0`. -/
theorem isProbabilityMeasure_gpwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (gpwMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_gpwCdf ha hb hc)

/-- `gpwMeasure a b c` is atomless (`NullSingletonClass`) for `a, b, c > 0`. -/
theorem nullSingletonClass_gpwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    NullSingletonClass (gpwMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_gpwCdf ha hb hc) (continuous_gpwCdf hb hc)

/-- CDF of `gpwMeasure a b c` for `a, b, c > 0`. -/
theorem cdf_gpwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    cdf (gpwMeasure a b c) t = gpwCdf a b c t :=
  congrFun (cdf_measureOfCdf (isCdf_gpwCdf ha hb hc)) t

/-- Survival function of `gpwMeasure a b c` for `a, b, c > 0`. -/
theorem survivalFun_gpwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    survivalFun (gpwMeasure a b c) t =
      if t ≤ 0 then 1 else Real.exp (1 - (1 + a * t ^ b) ^ (1 / c)) := by
  rw [gpwMeasure_def, survivalFun_measureOfCdf (isCdf_gpwCdf ha hb hc), gpwCdf_apply]
  split_ifs <;> ring

/-- Closed-form quantile function of `GPW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def gpwQuantile (a b c u : ℝ) : ℝ :=
  (((1 - Real.log (1 - u)) ^ c - 1) / a) ^ (1 / b)
/-- Definitional unfolding of `gpwQuantile`. -/
theorem gpwQuantile_def (a b c : ℝ) : gpwQuantile a b c =
    fun u ↦ (((1 - Real.log (1 - u)) ^ c - 1) / a) ^ (1 / b) := by rfl
/-- Pointwise evaluation of `gpwQuantile`. -/
@[simp] theorem gpwQuantile_apply (a b c u : ℝ) : gpwQuantile a b c u =
    (((1 - Real.log (1 - u)) ^ c - 1) / a) ^ (1 / b) := by rfl

/-- Exact quantile identity for `gpwMeasure a b c` on `(0, 1)`. -/
theorem quantile_gpwMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (gpwMeasure a b c).quantile u = gpwQuantile a b c u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hbase : 1 < 1 - Real.log (1 - u) :=
    lt_sub_iff_add_lt'.mpr (by simpa using Real.log_neg h1u (sub_lt_self 1 hu.1))
  have harg : 0 < ((1 - Real.log (1 - u)) ^ c - 1) / a :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow hbase hc)) ha
  have hq : 0 < gpwQuantile a b c u := Real.rpow_pos_of_pos harg _
  refine quantile_Ioi_zero_eq (isCdf_gpwCdf ha hb hc) (fun x hx ↦ by simp [gpwCdf_apply, hx])
    (strictMonoOn_Ioi_exp_neg (fun t ↦ by rw [gpwCdf_eq_exp_neg]) fun x hx y _ hxy ↦ by
      have hbx : 0 < 1 + a * x ^ b := by positivity [Real.rpow_nonneg (mem_Ioi.mp hx).le b]
      have hlt : 1 + a * x ^ b < 1 + a * y ^ b := by
        nlinarith [Real.rpow_lt_rpow (mem_Ioi.mp hx).le hxy hb]
      exact sub_lt_sub_right (Real.rpow_lt_rpow hbx.le hlt (one_div_pos.mpr hc)) 1) hu ?_
  rw [gpwCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, gpwQuantile_apply,
    ← Real.rpow_mul harg.le, one_div_mul_cancel hb.ne', Real.rpow_one,
    mul_div_cancel₀ _ ha.ne', add_sub_cancel, ← Real.rpow_mul (zero_le_one.trans hbase.le),
    mul_one_div_cancel hc.ne', Real.rpow_one, sub_sub_cancel, Real.exp_log h1u, sub_sub_cancel]

/-- Inverse-transform simulation of `GPW(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_gpwQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (gpwQuantile a b c)
      (volume.restrict (Ioo (0 : ℝ) 1)) (gpwMeasure a b c) := by
  let _ := isProbabilityMeasure_gpwMeasure ha hb hc
  exact measurePreserving_of_eqOn_quantile (((((measurable_const.sub
    (measurable_const.sub measurable_id).log).pow_const c).sub measurable_const).div_const
    a).pow_const (1 / b)) fun _ hu ↦ (quantile_gpwMeasure ha hb hc hu).symm

end GeneralizedPowerWeibull

section OddWeibull

/-- CDF of the Cooray odd Weibull distribution `OW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def owCdf (a b c t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - (1 + (Real.exp (a * t ^ b) - 1) ^ c)⁻¹
/-- Definitional unfolding of `owCdf`. -/
theorem owCdf_def (a b c : ℝ) : owCdf a b c =
    fun t ↦ if t ≤ 0 then 0 else 1 - (1 + (Real.exp (a * t ^ b) - 1) ^ c)⁻¹ := by rfl
/-- Pointwise evaluation of `owCdf`. -/
@[simp] theorem owCdf_apply (a b c t : ℝ) : owCdf a b c t =
    if t ≤ 0 then 0 else 1 - (1 + (Real.exp (a * t ^ b) - 1) ^ c)⁻¹ := by rfl

private lemma owSurv_continuousOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ContinuousOn (fun t : ℝ ↦ (1 + (Real.exp (a * t ^ b) - 1) ^ c)⁻¹) (Ici 0) := by
  have hden : Continuous (fun t : ℝ ↦ 1 + (Real.exp (a * t ^ b) - 1) ^ c) :=
    continuous_const.add (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hb.le))).sub
        continuous_const).rpow_const fun _ ↦ Or.inr hc.le)
  refine hden.continuousOn.inv₀ fun t ht ↦ ?_
  have hexp := Real.one_le_exp_iff.mpr (mul_nonneg ha.le (Real.rpow_nonneg ht b))
  linarith [Real.rpow_nonneg (sub_nonneg.mpr hexp) c]

private lemma owSurv_strictAntiOn {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    StrictAntiOn (fun t : ℝ ↦ (1 + (Real.exp (a * t ^ b) - 1) ^ c)⁻¹) (Ici 0) := by
  intro x hx y _ hxy
  have hexp := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy hb) ha)
  have hx1 : 0 ≤ Real.exp (a * x ^ b) - 1 := sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (mul_nonneg ha.le (Real.rpow_nonneg hx b)))
  have hrpow := Real.rpow_lt_rpow hx1 (sub_lt_sub_right hexp 1) hc
  have hden_x : 0 < 1 + (Real.exp (a * x ^ b) - 1) ^ c := by linarith [Real.rpow_nonneg hx1 c]
  exact (inv_lt_inv₀ (by linarith) hden_x).mpr (by linarith)

/-- `owCdf a b c` is a valid cumulative distribution function for `a, b, c > 0`. -/
theorem isCdf_owCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : IsCdf (owCdf a b c) := by
  refine isCdf_piecewise_Ici (by simp [Real.zero_rpow hb.ne', Real.zero_rpow hc.ne'])
    (owSurv_strictAntiOn ha hb hc).antitoneOn (owSurv_continuousOn ha hb hc) ?_
  have h1 := tendsto_add_const_atTop
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hb).const_mul_atTop ha)) (-1)
  exact tendsto_inv_atTop_zero.comp (tendsto_const_add_atTop ((tendsto_rpow_atTop hc).comp h1) 1)

/-- `owCdf a b c` is continuous on `ℝ` for `a, b, c > 0`. -/
theorem continuous_owCdf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Continuous (owCdf a b c) :=
  continuous_piecewise_Ici (by simp [Real.zero_rpow hb.ne', Real.zero_rpow hc.ne'])
    (owSurv_continuousOn ha hb hc)

/-- Borel probability measure of `OW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def owMeasure (a b c : ℝ) : Measure ℝ := measureOfCdf (owCdf a b c)
/-- Definitional unfolding of `owMeasure`. -/
theorem owMeasure_def (a b c : ℝ) : owMeasure a b c = measureOfCdf (owCdf a b c) := by rfl

/-- `owMeasure a b c` is a probability measure for `a, b, c > 0`. -/
theorem isProbabilityMeasure_owMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsProbabilityMeasure (owMeasure a b c) :=
  isProbabilityMeasure_measureOfCdf (isCdf_owCdf ha hb hc)

/-- `owMeasure a b c` is atomless (`NullSingletonClass`) for `a, b, c > 0`. -/
theorem nullSingletonClass_owMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    NullSingletonClass (owMeasure a b c) :=
  nullSingletonClass_measureOfCdf (isCdf_owCdf ha hb hc) (continuous_owCdf ha hb hc)

/-- CDF of `owMeasure a b c` for `a, b, c > 0`. -/
theorem cdf_owMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    cdf (owMeasure a b c) t = owCdf a b c t :=
  congrFun (cdf_measureOfCdf (isCdf_owCdf ha hb hc)) t

/-- Survival function of `owMeasure a b c` for `a, b, c > 0`. -/
theorem survivalFun_owMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : ℝ) :
    survivalFun (owMeasure a b c) t =
      if t ≤ 0 then 1 else (1 + (Real.exp (a * t ^ b) - 1) ^ c)⁻¹ :=
  survivalFun_Ioi (owMeasure_def a b c) (isCdf_owCdf ha hb hc) (owCdf_apply a b c) t

/-- Closed-form quantile function of `OW(a, b, c)`. -/
@[nolint defsWithUnderscore]
noncomputable def owQuantile (a b c u : ℝ) : ℝ :=
  ((1 / a) * Real.log ((u / (1 - u)) ^ (1 / c) + 1)) ^ (1 / b)
/-- Definitional unfolding of `owQuantile`. -/
theorem owQuantile_def (a b c : ℝ) : owQuantile a b c =
    fun u ↦ ((1 / a) * Real.log ((u / (1 - u)) ^ (1 / c) + 1)) ^ (1 / b) := by rfl
/-- Pointwise evaluation of `owQuantile`. -/
@[simp] theorem owQuantile_apply (a b c u : ℝ) : owQuantile a b c u =
    ((1 / a) * Real.log ((u / (1 - u)) ^ (1 / c) + 1)) ^ (1 / b) := by rfl

/-- Exact quantile identity for `owMeasure a b c` on `(0, 1)`. -/
theorem quantile_owMeasure {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {u : ℝ} (hu : u ∈ Ioo 0 1) : (owMeasure a b c).quantile u = owQuantile a b c u := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hdiv : 0 < u / (1 - u) := div_pos hu.1 h1u
  have hadd : 1 < (u / (1 - u)) ^ (1 / c) + 1 :=
    lt_add_of_pos_left 1 (Real.rpow_pos_of_pos hdiv _)
  have harg : 0 < (1 / a) * Real.log ((u / (1 - u)) ^ (1 / c) + 1) :=
    mul_pos (one_div_pos.mpr ha) (Real.log_pos hadd)
  have hq : 0 < owQuantile a b c u := Real.rpow_pos_of_pos harg _
  refine quantile_Ioi_zero_eq (isCdf_owCdf ha hb hc) (fun x hx ↦ by simp [owCdf_apply, hx])
    (strictMonoOn_Ioi_one_sub (owCdf_apply a b c)
      ((owSurv_strictAntiOn ha hb hc).mono fun _ hx ↦ hx.le)) hu ?_
  rw [owCdf_apply, ite_eq_right_iff.mpr fun h ↦ absurd hq h.not_gt, owQuantile_apply,
    ← Real.rpow_mul harg.le, one_div_mul_cancel hb.ne', Real.rpow_one,
    show a * ((1 / a) * Real.log ((u / (1 - u)) ^ (1 / c) + 1)) =
      Real.log ((u / (1 - u)) ^ (1 / c) + 1) by field_simp [ha.ne'],
    Real.exp_log (zero_lt_one.trans hadd), add_sub_cancel_right,
    ← Real.rpow_mul hdiv.le, one_div_mul_cancel hc.ne', Real.rpow_one,
    show 1 + u / (1 - u) = (1 - u)⁻¹ by field_simp [h1u.ne']; ring,
    inv_inv, sub_sub_cancel]

/-- Inverse-transform simulation of `OW(a, b, c)` from `Unif(0, 1)`. -/
theorem measurePreserving_owQuantile {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    MeasurePreserving (owQuantile a b c) (volume.restrict (Ioo (0 : ℝ) 1)) (owMeasure a b c) := by
  let _ := isProbabilityMeasure_owMeasure ha hb hc
  exact measurePreserving_of_eqOn_quantile ((((((measurable_id.div
    (measurable_const.sub measurable_id)).pow_const (1 / c)).add_const 1).log.const_mul
    (1 / a)).pow_const (1 / b))) fun _ hu ↦ (quantile_owMeasure ha hb hc hu).symm

end OddWeibull

end Papers.arxiv_2503_19524
