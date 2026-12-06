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
public import PaperLib.Probability.Cdf.Basic
public import PaperLib.Statistics.Survival.HazardAging

/-!
# Shared CDF, Survival, Quantile, Simulation, and Lambert W Framework

Shared helper infrastructure for `Papers.arxiv-2503.19524` built strictly on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.IsCdf`,
`ProbabilityTheory.survivalFun`, `ProbabilityTheory.hazardRate`, `MeasureTheory.Measure.quantile`,
and `Real.lambertW`):

* `measureOfCdf`: Borel probability measure associated to a cumulative distribution function `F`
  via its `StieltjesFunction`, with `cdf`, `survivalFun`, `IsProbabilityMeasure`, and
  `NullSingletonClass` bridges.
* `IsCdf` constructors for survival functions on `[d, ∞)`, `(0, ∞)`, `(a, b)`, and `ℝ`.
* Generic quantile-formula (`quantile_eq_of_strictMonoOn_cdf`, `quantile_measureOfCdf_eq`),
  inverse-transform simulation (`MeasurePreserving` from `Unif(0, 1)`), and hazard-rate bridges.
* Algebraic Lambert `W` solvers (`lambertW_pow_exp_eq_iff`, `lambertW_inv_pow_exp_eq_iff`,
  `lambertW_linear_exp_eq_iff`) matching the paper's core `f(t) exp(f(t))` reductions.

## Source correspondence

* `main.tex` (`arXiv:2503.19524v1`), Sections 1--4.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2503_19524

section MeasureOfCdf

/-- Canonical Borel probability measure induced by a cumulative distribution function `F : ℝ → ℝ`
via `ProbabilityTheory.IsCdf.toStieltjesFunction.measure` (totalized to `0` when `¬ IsCdf F`). -/
@[nolint defsWithUnderscore]
noncomputable def measureOfCdf (F : ℝ → ℝ) : Measure ℝ := by
  classical
  exact if hF : IsCdf F then hF.toStieltjesFunction.measure else 0

/-- Definitional unfolding of `measureOfCdf` when `hF : IsCdf F`. -/
theorem measureOfCdf_eq {F : ℝ → ℝ} (hF : IsCdf F) :
    measureOfCdf F = hF.toStieltjesFunction.measure := by
  classical
  dsimp only [measureOfCdf]
  split_ifs
  rfl

/-- `measureOfCdf F` is a probability measure whenever `IsCdf F`. -/
theorem isProbabilityMeasure_measureOfCdf {F : ℝ → ℝ} (hF : IsCdf F) :
    IsProbabilityMeasure (measureOfCdf F) := by
  rw [measureOfCdf_eq hF]
  exact hF.isProbabilityMeasure_measure

/-- The cumulative distribution function of `measureOfCdf F` equals `F`. -/
theorem cdf_measureOfCdf {F : ℝ → ℝ} (hF : IsCdf F) :
    (cdf (measureOfCdf F) : ℝ → ℝ) = F := by
  rw [measureOfCdf_eq hF, hF.cdf_measure]

/-- The survival function of `measureOfCdf F` equals `1 - F`. -/
theorem survivalFun_measureOfCdf {F : ℝ → ℝ} (hF : IsCdf F) (t : ℝ) :
    survivalFun (measureOfCdf F) t = 1 - F t := by
  rw [survivalFun_def, cdf_measureOfCdf hF]

/-- A continuous `IsCdf F` induces an atomless probability measure `measureOfCdf F`. -/
theorem nullSingletonClass_measureOfCdf {F : ℝ → ℝ} (hF : IsCdf F) (hc : Continuous F) :
    NullSingletonClass (measureOfCdf F) := by
  let _ := isProbabilityMeasure_measureOfCdf hF
  refine ⟨fun x ↦ ?_⟩
  have hcont : Continuous (cdf (measureOfCdf F)) := by
    simpa only [cdf_measureOfCdf hF] using hc
  exact (Measure.continuousAt_cdf_iff _ x).mp hcont.continuousAt

end MeasureOfCdf

section IsCdfConstructors

/-- Construct `IsCdf` from a survival function `S : ℝ → ℝ` that is antitone, right-continuous,
tends to `1` at `-∞`, and tends to `0` at `+∞`. -/
theorem isCdf_one_sub_of_survival {S : ℝ → ℝ} (hanti : Antitone S)
    (hrc : ∀ t : ℝ, ContinuousWithinAt S (Ici t) t)
    (hbot : Tendsto S atBot (𝓝 1)) (htop : Tendsto S atTop (𝓝 0)) :
    IsCdf (fun t ↦ 1 - S t) := by
  refine isCdf_iff.mpr ⟨fun _ _ h ↦ sub_le_sub_left (hanti h) 1,
    fun t ↦ continuousWithinAt_const.sub (hrc t), ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hbot
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htop

/-- Construct `IsCdf` for a distribution supported on `[d, ∞)` whose survival function on `[d, ∞)`
is `S₀ : ℝ → ℝ` (`F t = if t ≤ d then 0 else 1 - S₀ t`), continuous at `d` (`S₀ d = 1`). -/
theorem isCdf_piecewise_Ici {d : ℝ} {S₀ : ℝ → ℝ} (hSd : S₀ d = 1)
    (hanti : AntitoneOn S₀ (Ici d)) (hcont : ContinuousOn S₀ (Ici d))
    (htop : Tendsto S₀ atTop (𝓝 0)) :
    IsCdf (fun t ↦ if t ≤ d then 0 else 1 - S₀ t) := by
  have hF_eq : (fun t ↦ if t ≤ d then 0 else 1 - S₀ t) = fun t ↦ 1 - S₀ (max t d) := by
    ext t
    by_cases h : t ≤ d
    · simp [h, hSd]
    · simp [h, max_eq_left (not_le.mp h).le]
  rw [hF_eq]
  refine isCdf_one_sub_of_survival ?_ ?_ ?_ ?_
  · intro x y hxy
    exact hanti (le_max_right x d) (le_max_right y d) (max_le_max_right d hxy)
  · intro t
    have hcts : Continuous (fun x : ℝ ↦ S₀ (max x d)) :=
      hcont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x d
    exact hcts.continuousAt.continuousWithinAt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot d] with t ht
    rw [max_eq_right ht, hSd]
  · refine htop.congr' ?_
    filter_upwards [eventually_ge_atTop d] with t ht
    rw [max_eq_left ht]

/-- Continuity of the piecewise CDF `t ↦ if t ≤ d then 0 else 1 - S₀ t` when `S₀ d = 1` and
`S₀` is continuous on `[d, ∞)`. -/
theorem continuous_piecewise_Ici {d : ℝ} {S₀ : ℝ → ℝ} (hSd : S₀ d = 1)
    (hcont : ContinuousOn S₀ (Ici d)) :
    Continuous (fun t ↦ if t ≤ d then 0 else 1 - S₀ t) := by
  have hF_eq : (fun t ↦ if t ≤ d then 0 else 1 - S₀ t) = fun t ↦ 1 - S₀ (max t d) := by
    ext t
    by_cases h : t ≤ d
    · simp [h, hSd]
    · simp [h, max_eq_left (not_le.mp h).le]
  rw [hF_eq]
  exact continuous_const.sub
    (hcont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t d)

/-- Construct `IsCdf` for a survival function of the form `exp (-H t)` on `[d, ∞)` where
`H d = 0`, `H` is monotone and continuous on `[d, ∞)`, and `H t → +∞` as `t → +∞`. -/
theorem isCdf_exp_neg_Ici {d : ℝ} {H : ℝ → ℝ} (hHd : H d = 0)
    (hmono : MonotoneOn H (Ici d)) (hcont : ContinuousOn H (Ici d))
    (htop : Tendsto H atTop atTop) :
    IsCdf (fun t ↦ if t ≤ d then 0 else 1 - Real.exp (-H t)) :=
  isCdf_piecewise_Ici (S₀ := fun t ↦ Real.exp (-H t))
    (by simp [hHd])
    (fun _ hx _ hy hxy ↦ Real.exp_le_exp.mpr (neg_le_neg (hmono hx hy hxy)))
    (continuousOn_iff_continuous_domRestrict.mpr
      (Real.continuous_exp.comp (continuousOn_iff_continuous_domRestrict.mp hcont).neg))
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop))

/-- Continuity of `t ↦ if t ≤ d then 0 else 1 - Real.exp (-H t)` when `H d = 0` and
`H` is continuous on `[d, ∞)`. -/
theorem continuous_exp_neg_Ici {d : ℝ} {H : ℝ → ℝ} (hHd : H d = 0)
    (hcont : ContinuousOn H (Ici d)) :
    Continuous (fun t ↦ if t ≤ d then 0 else 1 - Real.exp (-H t)) :=
  continuous_piecewise_Ici (S₀ := fun t ↦ Real.exp (-H t)) (by simp [hHd])
    (continuousOn_iff_continuous_domRestrict.mpr
      (Real.continuous_exp.comp (continuousOn_iff_continuous_domRestrict.mp hcont).neg))

private lemma continuousAt_of_tendsto_Iio_Ioi {f : ℝ → ℝ} {c v : ℝ} (hfc : f c = v)
    (hleft : Tendsto f (𝓝[<] c) (𝓝 v)) (hright : Tendsto f (𝓝[>] c) (𝓝 v)) :
    ContinuousAt f c := by
  rw [ContinuousAt, hfc, Metric.tendsto_nhds]
  intro ε hε
  have hL : ∀ᶠ x in 𝓝 c, x ∈ Iio c → dist (f x) v < ε :=
    eventually_nhdsWithin_iff.mp (hleft (Metric.ball_mem_nhds v hε))
  have hR : ∀ᶠ x in 𝓝 c, x ∈ Ioi c → dist (f x) v < ε :=
    eventually_nhdsWithin_iff.mp (hright (Metric.ball_mem_nhds v hε))
  filter_upwards [hL, hR] with x hxL hxR
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · exact hxL hlt
  · simpa [hfc] using hε
  · exact hxR hgt

/-- Continuity of `t ↦ if t ≤ 0 then 0 else 1 - S₀ t` when `S₀` is continuous on `(0, ∞)` and
`S₀ t → 1` as `t → 0⁺`. -/
theorem continuous_piecewise_Ioi_zero {S₀ : ℝ → ℝ} (hcont : ContinuousOn S₀ (Ioi 0))
    (hzero : Tendsto S₀ (𝓝[>] 0) (𝓝 1)) :
    Continuous (fun t ↦ if t ≤ 0 then 0 else 1 - S₀ t) := by
  let F : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else 1 - S₀ t
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t 0 with ht | h0 | ht
  · have heq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] F :=
      mem_of_superset (Iio_mem_nhds ht) fun z hz ↦ by simp [F, (mem_Iio.mp hz).le]
    exact continuousAt_const.congr heq
  · rw [h0]
    refine continuousAt_of_tendsto_Iio_Ioi (f := F) (v := 0) (by simp [F]) ?_ ?_
    · exact tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun z hz ↦ by simp [F, (mem_Iio.mp hz).le])
    · have h1 : Tendsto (fun z ↦ 1 - S₀ z) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
      exact h1.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ by
        simp [F, not_le.mpr (mem_Ioi.mp hz)])
  · have heq : (fun z ↦ 1 - S₀ z) =ᶠ[𝓝 t] F :=
      mem_of_superset (Ioi_mem_nhds ht) fun z hz ↦ by simp [F, not_le.mpr (mem_Ioi.mp hz)]
    exact (continuousAt_const.sub (hcont.continuousAt (Ioi_mem_nhds ht))).congr heq

/-- Construct `IsCdf` for a distribution supported on `(0, ∞)` with survival function `S₀` on
`(0, ∞)` (`F t = if t ≤ 0 then 0 else 1 - S₀ t`) tending to `1` at `0⁺` and `0` at `+∞`. -/
theorem isCdf_piecewise_Ioi_zero {S₀ : ℝ → ℝ} (hanti : AntitoneOn S₀ (Ioi 0))
    (hcont : ContinuousOn S₀ (Ioi 0)) (hzero : Tendsto S₀ (𝓝[>] 0) (𝓝 1))
    (htop : Tendsto S₀ atTop (𝓝 0)) :
    IsCdf (fun t ↦ if t ≤ 0 then 0 else 1 - S₀ t) := by
  have hF_cont := continuous_piecewise_Ioi_zero hcont hzero
  refine isCdf_iff.mpr ⟨?_, fun t ↦ hF_cont.continuousAt.continuousWithinAt, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
    · simp [hx, hy]
    · simp only [ite_eq_left hx, ite_eq_right hy, sub_nonneg]
      have hy0 : 0 < y := not_le.mp hy
      have hmem : Ioo 0 y ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hy0
      exact ge_of_tendsto hzero (mem_of_superset hmem fun z hz ↦ hanti hz.1 hy0 hz.2.le)
    · exact absurd (hxy.trans hy) hx
    · simp only [ite_eq_right hx, ite_eq_right hy]
      exact sub_le_sub_left (hanti (not_le.mp hx) (not_le.mp hy) hxy) 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    simp [ht]
  · have hsub : Tendsto (fun t ↦ 1 - S₀ t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htop
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [not_le.mpr ht]

/-- Continuity of the piecewise `(a, b)`-supported CDF when `S₀` is continuous on `(a, b)`,
`S₀ t → 1` at `a⁺`, and `S₀ t → 0` at `b⁻`. -/
theorem continuous_piecewise_Ioo {a b : ℝ} (hab : a < b) {S₀ : ℝ → ℝ}
    (hcont : ContinuousOn S₀ (Ioo a b))
    (hleft : Tendsto S₀ (𝓝[>] a) (𝓝 1)) (hright : Tendsto S₀ (𝓝[<] b) (𝓝 0)) :
    Continuous (fun t ↦ if t ≤ a then 0 else if t < b then 1 - S₀ t else 1) := by
  let F : ℝ → ℝ := fun t ↦ if t ≤ a then 0 else if t < b then 1 - S₀ t else 1
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  rcases lt_trichotomy t a with hta | hta | hta
  · have heq : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 t] F :=
      mem_of_superset (Iio_mem_nhds hta) fun z hz ↦ by simp [F, (mem_Iio.mp hz).le]
    exact continuousAt_const.congr heq
  · rw [hta]
    refine continuousAt_of_tendsto_Iio_Ioi (f := F) (v := 0) (by simp [F]) ?_ ?_
    · exact tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun z hz ↦ by simp [F, (mem_Iio.mp hz).le])
    · have h1 : Tendsto (fun z ↦ 1 - S₀ z) (𝓝[>] a) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hleft
      exact h1.congr' (mem_of_superset (Ioo_mem_nhdsGT hab) fun z hz ↦ by
        simp [F, not_le.mpr hz.1, hz.2])
  · rcases lt_trichotomy t b with htb | htb | htb
    · have heq : (fun z ↦ 1 - S₀ z) =ᶠ[𝓝 t] F :=
        mem_of_superset (Ioo_mem_nhds hta htb) fun z hz ↦ by
          simp [F, not_le.mpr hz.1, hz.2]
      exact (continuousAt_const.sub (hcont.continuousAt (Ioo_mem_nhds hta htb))).congr heq
    · rw [htb]
      refine continuousAt_of_tendsto_Iio_Ioi (f := F) (v := 1) (by simp [F, not_le.mpr hab]) ?_ ?_
      · have h1 : Tendsto (fun z ↦ 1 - S₀ z) (𝓝[<] b) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hright
        exact h1.congr' (mem_of_superset (Ioo_mem_nhdsLT hab) fun z hz ↦ by
          simp [F, not_le.mpr hz.1, hz.2])
      · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ by
          have hz1 : a < z := hab.trans (mem_Ioi.mp hz)
          have hz2 : ¬ z < b := not_lt.mpr (mem_Ioi.mp hz).le
          simp [F, not_le.mpr hz1, hz2])
    · have heq : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 t] F :=
        mem_of_superset (Ioi_mem_nhds htb) fun z hz ↦ by
          have hbz : b < z := mem_Ioi.mp hz
          simp [F, not_le.mpr (hab.trans hbz), not_lt.mpr hbz.le]
      exact continuousAt_const.congr heq

/-- Construct `IsCdf` for a bounded-support distribution on `(a, b)` (`a < b`) with survival
function `S₀` on `(a, b)` tending to `1` at `a⁺` and `0` at `b⁻`. -/
theorem isCdf_piecewise_Ioo {a b : ℝ} (hab : a < b) {S₀ : ℝ → ℝ}
    (hanti : AntitoneOn S₀ (Ioo a b)) (hcont : ContinuousOn S₀ (Ioo a b))
    (hleft : Tendsto S₀ (𝓝[>] a) (𝓝 1)) (hright : Tendsto S₀ (𝓝[<] b) (𝓝 0)) :
    IsCdf (fun t ↦ if t ≤ a then 0 else if t < b then 1 - S₀ t else 1) := by
  let F : ℝ → ℝ := fun t ↦ if t ≤ a then 0 else if t < b then 1 - S₀ t else 1
  have hS_Icc : ∀ t ∈ Ioo a b, S₀ t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    refine ⟨?_, ?_⟩
    · have hmem : Ioo t b ∈ 𝓝[<] b := Ioo_mem_nhdsLT ht.2
      exact le_of_tendsto hright
        (mem_of_superset hmem fun z hz ↦ hanti ht ⟨ht.1.trans hz.1, hz.2⟩ hz.1.le)
    · have hmem : Ioo a t ∈ 𝓝[>] a := Ioo_mem_nhdsGT ht.1
      exact ge_of_tendsto hleft
        (mem_of_superset hmem fun z hz ↦ hanti ⟨hz.1, hz.2.trans ht.2⟩ ht hz.2.le)
  have hF_mono : Monotone F := fun x y hxy ↦ by
    dsimp only [F]
    by_cases hxa : x ≤ a <;> by_cases hya : y ≤ a
    · simp [hxa, hya]
    · simp only [ite_eq_left hxa, ite_eq_right hya]
      by_cases hyb : y < b
      · simp [hyb, sub_nonneg.mpr (hS_Icc y ⟨not_le.mp hya, hyb⟩).2]
      · simp [hyb]
    · exact absurd (hxy.trans hya) hxa
    · by_cases hxb : x < b <;> by_cases hyb : y < b
      · simp [hxa, hya, hxb, hyb, sub_le_sub_left
          (hanti ⟨not_le.mp hxa, hxb⟩ ⟨not_le.mp hya, hyb⟩ hxy) 1]
      · simp [hxa, hya, hxb, hyb, (hS_Icc x ⟨not_le.mp hxa, hxb⟩).1]
      · exact absurd (hxy.trans_lt hyb) hxb
      · simp [hxa, hya, hxb, hyb]
  have hF_cont := continuous_piecewise_Ioo hab hcont hleft hright
  refine isCdf_iff.mpr ⟨hF_mono, fun t ↦ hF_cont.continuousAt.continuousWithinAt, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot a] with t ht
    simp [ht]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    simp [not_le.mpr (hab.trans_le ht), not_lt.mpr ht]

end IsCdfConstructors

section QuantileAndSimulation

/-- Exact quantile identity for any probability measure `μ` whose `cdf` is strictly monotone on a
locus `s` containing `cdf μ ⁻¹' Ioo 0 1`, once `cdf μ q = u` is established. -/
theorem quantile_eq_of_strictMonoOn_cdf {μ : Measure ℝ} {s : Set ℝ}
    (hmono : StrictMonoOn (cdf μ) s) (hs : ∀ x : ℝ, cdf μ x ∈ Ioo 0 1 → x ∈ s)
    {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : cdf μ q = u) :
    μ.quantile u = q :=
  Measure.quantile_eq_of_cdf_eq μ (hmono.mono fun x hx ↦ hs x hx) hq hu

/-- Exact quantile identity for `measureOfCdf F` when `F` is strictly monotone on `s` containing
`F ⁻¹' Ioo 0 1` and `F q = u`. -/
theorem quantile_measureOfCdf_eq {F : ℝ → ℝ} (hF : IsCdf F) {s : Set ℝ}
    (hmono : StrictMonoOn F s) (hs : ∀ x : ℝ, F x ∈ Ioo 0 1 → x ∈ s)
    {u q : ℝ} (hu : u ∈ Ioo 0 1) (hq : F q = u) :
    (measureOfCdf F).quantile u = q := by
  refine quantile_eq_of_strictMonoOn_cdf (s := s) ?_ ?_ hu ?_
  · simpa only [cdf_measureOfCdf hF] using hmono
  · simpa only [cdf_measureOfCdf hF] using hs
  · simpa only [cdf_measureOfCdf hF] using hq

/-- Inverse transform simulation theorem: any measurable function `Q` agreeing with `μ.quantile` on
`(0, 1)` pushes forward `Unif(0, 1)` (`volume.restrict (Ioo 0 1)`) to `μ`. -/
theorem map_eq_of_eqOn_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {Q : ℝ → ℝ}
    (hQ : ∀ u ∈ Ioo (0 : ℝ) 1, Q u = μ.quantile u) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map Q = μ := by
  have hae : Q =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] μ.quantile :=
    (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hQ)
  rw [Measure.map_congr hae, Measure.map_quantile_volume_Ioo]

/-- Inverse transform `MeasurePreserving` version of `map_eq_of_eqOn_quantile`. -/
theorem measurePreserving_of_eqOn_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ] {Q : ℝ → ℝ}
    (hQm : Measurable Q) (hQ : ∀ u ∈ Ioo (0 : ℝ) 1, Q u = μ.quantile u) :
    MeasurePreserving Q (volume.restrict (Ioo (0 : ℝ) 1)) μ :=
  ⟨hQm, map_eq_of_eqOn_quantile hQ⟩

/-- Compute `ProbabilityTheory.hazardRate μ t` for `survivalFun μ = Real.exp (-H)` near `t` when
`H` has derivative `h` at `t`. -/
theorem hazardRate_eq_of_survivalFun_exp_neg {μ : Measure ℝ} {H : ℝ → ℝ} {t h : ℝ}
    (hS : ∀ᶠ y in 𝓝 t, survivalFun μ y = Real.exp (-H y)) (hH : HasDerivAt H h t) :
    hazardRate μ t = h := by
  have hcdf : ∀ᶠ y in 𝓝 t, cdf μ y = 1 - Real.exp (-H y) := by
    filter_upwards [hS] with y hy
    rw [← hy, survivalFun_def, sub_sub_cancel]
  have hd : HasDerivAt (cdf μ) (h * Real.exp (-H t)) t := by
    have h1 : HasDerivAt (fun y ↦ 1 - Real.exp (-H y)) (-(Real.exp (-H t) * (-h))) t :=
      (hH.neg.exp).const_sub 1
    have h2 : HasDerivAt (fun y ↦ 1 - Real.exp (-H y)) (h * Real.exp (-H t)) t := by
      convert h1 using 1; ring
    exact h2.congr_of_eventuallyEq hcdf
  have hpos : 0 < survivalFun μ t := by
    rw [hS.self_of_nhds]
    exact Real.exp_pos _
  rw [hazardRate_eq_div_of_hasDerivAt hd hpos, hS.self_of_nhds,
    mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

end QuantileAndSimulation

section LambertWSolvers

/-- Exact solution of `a * t ^ b * exp (c * t) = r` (`a, b, c, r > 0`, `0 ≤ t`) via the
principal Lambert `W` branch: `t = (b / c) * Real.lambertW ((c / b) * (r / a) ^ (1 / b))`. -/
theorem lambertW_pow_exp_eq_iff {a b c r t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (ht : 0 ≤ t) :
    a * t ^ b * Real.exp (c * t) = r ↔
      t = (b / c) * Real.lambertW ((c / b) * (r / a) ^ (1 / b)) := by
  have harg : 0 < (c / b) * (r / a) ^ (1 / b) :=
    mul_pos (div_pos hc hb) (rpow_pos_of_pos (div_pos hr ha) _)
  have harg_ge : -Real.exp (-1) ≤ (c / b) * (r / a) ^ (1 / b) :=
    (neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans harg.le
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [zero_rpow hb.ne', mul_zero, zero_mul]
    exact ⟨fun h ↦ absurd h hr.ne,
      fun h ↦ absurd h (ne_of_lt (mul_pos (div_pos hb hc) (Real.lambertW_pos harg)))⟩
  · have hstep1 : a * t ^ b * Real.exp (c * t) = r ↔
        (t * Real.exp (c * t / b)) ^ b = r / a := by
      have hexp : Real.exp (c * t) = (Real.exp (c * t / b)) ^ b := by
        rw [← Real.exp_mul, mul_comm (c * t / b) b, mul_div_cancel₀ _ hb.ne']
      rw [hexp, mul_rpow ht_pos.le (Real.exp_pos _).le, mul_assoc]
      exact ⟨fun h ↦ eq_div_of_mul_eq ha.ne' ((mul_comm _ a).trans h),
        fun h ↦ by rw [h, mul_div_cancel₀ _ ha.ne']⟩
    have hstep2 : (t * Real.exp (c * t / b)) ^ b = r / a ↔
        t * Real.exp (c * t / b) = (r / a) ^ (1 / b) := by
      have hlhs_pos : 0 < t * Real.exp (c * t / b) := mul_pos ht_pos (Real.exp_pos _)
      constructor
      · intro h
        have := congrArg (· ^ (1 / b)) h
        rwa [← Real.rpow_mul hlhs_pos.le, mul_one_div_cancel hb.ne', Real.rpow_one] at this
      · intro h
        rw [h, ← Real.rpow_mul (div_pos hr ha).le, one_div_mul_cancel hb.ne', Real.rpow_one]
    have hstep3 : t * Real.exp (c * t / b) = (r / a) ^ (1 / b) ↔
        (c * t / b) * Real.exp (c * t / b) = (c / b) * (r / a) ^ (1 / b) := by
      constructor
      · intro h
        calc (c * t / b) * Real.exp (c * t / b)
            = (c / b) * (t * Real.exp (c * t / b)) := by ring
          _ = (c / b) * (r / a) ^ (1 / b) := by rw [h]
      · intro h
        have h' : (c / b) * (t * Real.exp (c * t / b)) = (c / b) * (r / a) ^ (1 / b) := by
          linarith [show (c / b) * (t * Real.exp (c * t / b)) =
            (c * t / b) * Real.exp (c * t / b) by ring]
        exact mul_left_cancel₀ (div_pos hc hb).ne' h'
    have hhw : -1 ≤ c * t / b := by linarith [div_pos (mul_pos hc ht_pos) hb]
    have hstep4 : (c * t / b) * Real.exp (c * t / b) = (c / b) * (r / a) ^ (1 / b) ↔
        Real.lambertW ((c / b) * (r / a) ^ (1 / b)) = c * t / b :=
      (Real.lambertW_eq_iff harg_ge hhw).symm
    have hstep5 : Real.lambertW ((c / b) * (r / a) ^ (1 / b)) = c * t / b ↔
        t = (b / c) * Real.lambertW ((c / b) * (r / a) ^ (1 / b)) := by
      constructor <;> intro h
      · rw [h]; field_simp [hb.ne', hc.ne']
      · rw [h]; field_simp [hb.ne', hc.ne']
    exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))

/-- Exact solution of `(a / t) ^ b * exp (c / t) = r` (`a, b, c, r, t > 0`) via `Real.lambertW`:
`t = (c / b) * (Real.lambertW ((c / (b * a)) * r ^ (1 / b)))⁻¹`. -/
theorem lambertW_inv_pow_exp_eq_iff {a b c r t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 < r) (ht : 0 < t) :
    (a / t) ^ b * Real.exp (c / t) = r ↔
      t = (c / b) * (Real.lambertW ((c / (b * a)) * r ^ (1 / b)))⁻¹ := by
  have h1 : (a / t) ^ b * Real.exp (c / t) = a ^ b * (t⁻¹) ^ b * Real.exp (c * t⁻¹) := by
    rw [div_eq_mul_inv, mul_rpow ha.le (inv_pos.mpr ht).le, div_eq_mul_inv]
  have harg_eq : (c / b) * (r / a ^ b) ^ (1 / b) = (c / (b * a)) * r ^ (1 / b) := by
    rw [Real.div_rpow hr.le (rpow_pos_of_pos ha b).le, ← Real.rpow_mul ha.le,
      mul_one_div_cancel hb.ne', Real.rpow_one]
    ring
  rw [h1, lambertW_pow_exp_eq_iff (rpow_pos_of_pos ha b) hb hc hr (inv_pos.mpr ht).le, harg_eq]
  constructor <;> intro h
  · have := congrArg Inv.inv h
    rw [inv_inv, mul_inv, inv_div] at this
    exact this
  · rw [h, mul_inv, inv_div, inv_inv]

/-- Exact solution of `a * t + (b / c) * (exp (c * t) - 1) = r` (`a, b, c > 0`, `r : ℝ`) via
`Real.lambertW`:
`t = Real.log (((a / b) * Real.lambertW ((b / a) * Real.exp ((b + c * r) / a))) ^ (1 / c))`. -/
theorem lambertW_linear_exp_eq_iff {a b c r t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * t + (b / c) * (Real.exp (c * t) - 1) = r ↔
      t = Real.log
        (((a / b) * Real.lambertW ((b / a) * Real.exp ((b + c * r) / a))) ^ (1 / c)) := by
  let x := Real.exp (c * t)
  have hx : 0 < x := Real.exp_pos _
  have hlin : a * t + (b / c) * (Real.exp (c * t) - 1) = r ↔
      b * x + a * Real.log x = b + c * r := by
    change a * t + (b / c) * (x - 1) = r ↔ b * x + a * Real.log x = b + c * r
    rw [Real.log_exp]
    constructor <;> intro h
    · have h' := congrArg (c * ·) h
      field_simp [hc.ne'] at h' ⊢
      linarith
    · field_simp [hc.ne']
      linarith
  have hW_pos : 0 < (a / b) * Real.lambertW ((b / a) * Real.exp ((b + c * r) / a)) :=
    mul_pos (div_pos ha hb) (Real.lambertW_pos (mul_pos (div_pos hb ha) (Real.exp_pos _)))
  rw [hlin, Real.lambertW_exp_mul_eq_iff hb ha hx]
  constructor
  · intro h
    have hrpow := congrArg (· ^ (1 / c)) h
    have hlog := congrArg Real.log hrpow
    have hL : (x ^ (1 / c)) = Real.exp t := by
      change (Real.exp (c * t)) ^ (1 / c) = Real.exp t
      rw [← Real.exp_mul]
      congr 1
      field_simp [hc.ne']
    rwa [hL, Real.log_exp] at hlog
  · intro h
    have hexp := congrArg (fun z ↦ Real.exp (c * z)) h
    have hexp_eq : Real.exp (c * Real.log
        (((a / b) * Real.lambertW ((b / a) * Real.exp ((b + c * r) / a))) ^ (1 / c))) =
        (a / b) * Real.lambertW ((b / a) * Real.exp ((b + c * r) / a)) := by
      rw [mul_comm c _, Real.exp_mul, Real.exp_log (rpow_pos_of_pos hW_pos _),
        ← Real.rpow_mul hW_pos.le, one_div_mul_cancel hc.ne', Real.rpow_one]
    exact hexp.trans hexp_eq

end LambertWSolvers

end Papers.arxiv_2503_19524
