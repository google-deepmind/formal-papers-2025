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

public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Frechet
public import Papers.arxiv_2505_22371.HillDecomposition
public import Papers.arxiv_2505_22371.HoleDistribution
public import Papers.arxiv_2505_22371.PerturbedPareto

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Shifted Pareto Second-Order Model, Positive-Bias Lower Bound, and Appendix EAV Guarantees

Formalizes the pure and shifted Pareto tail-quantile models, the Fréchet maximum domain of
attraction entry point to non-asymptotic Hill bias-variance decomposition, the almost-sure
positive-bias lower bound on the Hill estimator under nonnegative von Mises integrands, and the
end-to-end adaptive validation (EAV) guarantees for the Perturbed Pareto and support-hole Pareto
distributions of `arXiv:2505.22371v2` under standard Lean axioms.

## Main declarations

* `tailQuantile_paretoMeasure_of_gt_one`, `isVonMisesTailQuantile_paretoMeasure`,
  `exists_hasBiasVarianceDecompOn_hillEstimator_of_inMaxDomainOfAttraction`
* `shiftedParetoMeasure`, `shiftedParetoVonMisesB`, `isVonMisesTailQuantile_shiftedParetoMeasure`,
  `hillBiasB_shiftedPareto_eq`, `hillBiasB_shiftedPareto_pos`,
  `carpentier_kim_bound_shiftedParetoMeasure`
* `hillEstimator_ge_mul_logSurvivalSpacingStat_ae`,
  `hillEstimator_ge_mul_logSurvivalSpacingStat_shiftedPareto_ae`
* `eav_hillEstimator_guarantees_perturbedPareto`, `eav_hillEstimator_guarantees_holePareto`

## Source correspondence

Corresponds to `arXiv:2505.22371v2` (`Introduction.tex` `\eqref{eq:rv-definition}`,
`SectionHill.tex` `\label{thm:main}` and `\label{cor:hatk}`, `SecondOrder.tex`
`\label{cond:vonMises}`, `\eqref{eq:secondorderClassical}`, and `\eqref{eq:carpentierK_assum}`,
and `Appendix.tex` `\label{sec:xt}` and `\label{sec:counterExample}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2505_22371

/-! ### 1. Pure Pareto Von Mises Law and Fréchet Domain-of-Attraction Entry Point
(`Introduction.tex` `\eqref{eq:rv-definition}`, `SectionHill.tex` `\label{thm:main}`) -/

private lemma div_rpow_inv_le_inv_iff {a y γ t : ℝ} (ha : 0 < a) (hy : 0 < y) (hγ : 0 < γ)
    (ht : 0 < t) : (a / y) ^ (1 / γ) ≤ t⁻¹ ↔ a * t ^ γ ≤ y := by
  have hay : 0 ≤ a / y := (div_pos ha hy).le
  have htγ : 0 < t ^ γ := Real.rpow_pos_of_pos ht γ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hay _) h hγ.le
    rw [← Real.rpow_mul hay, one_div_mul_cancel hγ.ne', Real.rpow_one,
      Real.inv_rpow ht.le] at hpow
    have hmul := (le_inv_mul_iff₀ htγ).mp ((div_le_iff₀ hy).mp hpow)
    linarith
  · have hdiv : a / y ≤ (t⁻¹) ^ γ := by
      rw [Real.inv_rpow ht.le, div_le_iff₀ hy]
      exact (le_inv_mul_iff₀ htγ).mpr (by linarith)
    have hpow := Real.rpow_le_rpow hay hdiv (one_div_pos.mpr hγ).le
    rwa [← Real.rpow_mul (inv_nonneg.mpr ht.le), mul_one_div_cancel hγ.ne',
      Real.rpow_one] at hpow

/-- Exact tail quantile formula `Q(t) = x₀ * t ^ γ` on `(1, ∞)` for `paretoMeasure x₀ (1 / γ)`
with `x₀ > 0` and `γ > 0`. -/
theorem tailQuantile_paretoMeasure_of_gt_one {x₀ γ t : ℝ} (hx₀ : 0 < x₀) (hγ : 0 < γ)
    (ht : 1 < t) : tailQuantile (paretoMeasure x₀ (1 / γ)) t = x₀ * t ^ γ := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hu0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht)
  have hgt : x₀ < x₀ * t ^ γ := lt_mul_of_one_lt_right hx₀ (Real.one_lt_rpow ht hγ)
  have hset : {x : ℝ | 1 - 1 / t ≤ cdf (paretoMeasure x₀ (1 / γ)) x} = Ici (x₀ * t ^ γ) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici,
      TauCeti.Probability.cdf_paretoMeasure_eq hx₀ (one_div_pos.mpr hγ) x]
    split_ifs with hlt
    · exact ⟨fun h ↦ absurd h (not_le.mpr hu0),
        fun h ↦ absurd (hgt.trans_le h) (not_lt.mpr hlt.le)⟩
    · have hx_pos : 0 < x := hx₀.trans_le (not_lt.mp hlt)
      rw [show (1 - 1 / t ≤ 1 - (x₀ / x) ^ (1 / γ)) ↔ (x₀ / x) ^ (1 / γ) ≤ t⁻¹ by
        rw [one_div]; constructor <;> intro h <;> linarith]
      exact div_rpow_inv_le_inv_iff hx₀ hx_pos hγ ht0
  rw [tailQuantile_def, Measure.quantile_def, hset, csInf_Ici]

/-- Every pure Pareto law `paretoMeasure x₀ (1 / γ)` (`x₀ > 0`, `γ > 0`) satisfies the
second-order von Mises tail-quantile condition with identically zero Karamata integrand `b = 0`. -/
theorem isVonMisesTailQuantile_paretoMeasure {x₀ γ C ρ : ℝ} (hx₀ : 0 < x₀) (hγ : 0 < γ)
    (hC : 0 < C) (hρ : ρ < 0) :
    IsVonMisesTailQuantile (paretoMeasure x₀ (1 / γ)) γ (fun _ ↦ 0) x₀ C ρ := by
  refine isVonMisesTailQuantile_iff.mpr ⟨hγ, hx₀, hC, hρ, measurable_const, fun t ht _ _ ↦ ?_,
    fun t ht ↦ ?_⟩
  · rw [abs_zero]
    exact mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans ht) ρ)
  · rw [tailQuantile_paretoMeasure_of_gt_one hx₀ hγ ht,
      show (∫ u in (1 : ℝ)..t, (0 : ℝ) / u) = 0 by simp, Real.exp_zero, mul_one]

/-- Fréchet maximum-domain-of-attraction entry point to the non-asymptotic Hill bias-variance
decomposition: if `μ` has continuous CDF, positive lower support threshold `m₀ > 0`, and belongs
to `InMaxDomainOfAttraction μ (frechetMeasure (1 / γ))` (`γ > 0`), then `μ` admits a logarithmic
Karamata representation and `hillEstimator` satisfies `HasBiasVarianceDecompOn` on `{1, ..., n-1}`.
-/
theorem exists_hasBiasVarianceDecompOn_hillEstimator_of_inMaxDomainOfAttraction {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) μ P) (hmeas : ∀ j, Measurable (X j)) (hcont : Continuous (cdf μ))
    {γ : ℝ} (hγ : 0 < γ) (hm₀ : ∃ m₀ > 0, μ (Iio m₀) = 0)
    (hmda : InMaxDomainOfAttraction μ (frechetMeasure (1 / γ))) (n : ℕ) :
    ∃ (a b : ℝ → ℝ) (A : ℝ), IsLogKaramataTailQuantile μ γ a b A ∧
      HasBiasVarianceDecompOn P (fun k ω ↦ hillEstimator X n k ω) γ hillDevV
        (hillBiasB a b A) n (n - 1) :=
  exists_hasBiasVarianceDecompOn_hillEstimator_of_regularVariation hindep hlaw hmeas hcont hγ hm₀
    (((inMaxDomainOfAttraction_frechetMeasure_iff_isRegularlyVarying μ
      (one_div_pos.mpr hγ)).mp hmda).2) n

/-! ### 2. Shifted Pareto Second-Order Model (`SecondOrder.tex` `\label{cond:vonMises}`,
`\eqref{eq:secondorderClassical}`, `\eqref{eq:carpentierK_assum}`) -/

/-- Shifted Pareto law on `[1, ∞)`: pushforward of `paretoMeasure (1 + d) (1 / γ)` under
`z ↦ z - d`. For `γ > 0` and `d > 0`, its survival function on `[1, ∞)` is
`((1 + d) / (x + d)) ^ (1 / γ)` and its tail quantile is `(1 + d) * t ^ γ - d`. -/
noncomputable def shiftedParetoMeasure (γ d : ℝ) : Measure ℝ :=
  (paretoMeasure (1 + d) (1 / γ)).map (fun z ↦ z - d)

lemma shiftedParetoMeasure_def (γ d : ℝ) :
    shiftedParetoMeasure γ d = (paretoMeasure (1 + d) (1 / γ)).map (fun z ↦ z - d) := by
  rfl

/-- Canonical von Mises Karamata integrand `b(u) = γ * d / ((1 + d) * u ^ γ - d)` on `[1, ∞)`
(totalized to `0` on `(-∞, 1)`) of `shiftedParetoMeasure γ d`. -/
noncomputable def shiftedParetoVonMisesB (γ d u : ℝ) : ℝ :=
  if u < 1 then 0 else γ * d / ((1 + d) * u ^ γ - d)

lemma shiftedParetoVonMisesB_def (γ d u : ℝ) :
    shiftedParetoVonMisesB γ d u = if u < 1 then 0 else γ * d / ((1 + d) * u ^ γ - d) := by
  rfl

private lemma rpow_le_shiftedParetoDenom {γ d u : ℝ} (hγ : 0 < γ) (hd : 0 < d) (hu : 1 ≤ u) :
    u ^ γ ≤ (1 + d) * u ^ γ - d := by
  have huγ : 1 ≤ u ^ γ := Real.one_le_rpow hu hγ.le
  nlinarith

private lemma shiftedParetoDenom_pos {γ d u : ℝ} (hγ : 0 < γ) (hd : 0 < d) (hu : 1 ≤ u) :
    0 < (1 + d) * u ^ γ - d :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu) γ).trans_le
    (rpow_le_shiftedParetoDenom hγ hd hu)

/-- For `γ > 0` and `d > 0`, `shiftedParetoMeasure γ d` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_shiftedParetoMeasure {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    IsProbabilityMeasure (shiftedParetoMeasure γ d) := by
  let _ := isProbabilityMeasure_paretoMeasure (by linarith : 0 < 1 + d) (one_div_pos.mpr hγ)
  rw [shiftedParetoMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sub_const d).aemeasurable).mpr
    inferInstance

/-- `shiftedParetoMeasure γ d` assigns zero mass to `(-∞, 1)`. -/
theorem shiftedParetoMeasure_Iio_one_eq_zero (γ d : ℝ) :
    shiftedParetoMeasure γ d (Iio 1) = 0 := by
  rw [shiftedParetoMeasure_def,
    Measure.map_apply (measurable_sub_const d) measurableSet_Iio,
    show ((fun z : ℝ ↦ z - d) ⁻¹' Iio 1) = Iio (1 + d) by ext z; simp,
    paretoMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le le_rfl

/-- Exact cumulative distribution function of `shiftedParetoMeasure γ d` on `ℝ` for `γ > 0` and
`d > 0`. -/
theorem cdf_shiftedParetoMeasure_eq {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) (x : ℝ) :
    cdf (shiftedParetoMeasure γ d) x =
      if x < 1 then 0 else 1 - ((1 + d) / (x + d)) ^ (1 / γ) := by
  let μp : Measure ℝ := paretoMeasure (1 + d) (1 / γ)
  let _ := isProbabilityMeasure_paretoMeasure (by linarith : 0 < 1 + d) (one_div_pos.mpr hγ)
  rw [shiftedParetoMeasure_def,
    Measure.cdf_map μp _ (measurable_sub_const d).aemeasurable x,
    show ((fun z : ℝ ↦ z - d) ⁻¹' Iic x) = Iic (x + d) by ext z; simp,
    ← cdf_eq_real,
    TauCeti.Probability.cdf_paretoMeasure_eq (by linarith : 0 < 1 + d) (one_div_pos.mpr hγ) (x + d)]
  simp only [add_lt_add_iff_right]

/-- Continuity of `cdf (shiftedParetoMeasure γ d)` on `ℝ` for `γ > 0` and `d > 0`. -/
theorem continuous_cdf_shiftedParetoMeasure {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    Continuous (cdf (shiftedParetoMeasure γ d)) := by
  let _ := isProbabilityMeasure_shiftedParetoMeasure hγ hd
  let _ : NullSingletonClass (shiftedParetoMeasure γ d) := ⟨fun x ↦ by
    rw [shiftedParetoMeasure_def,
      Measure.map_apply (measurable_sub_const d) (measurableSet_singleton x),
      show ((fun z : ℝ ↦ z - d) ⁻¹' {x}) = {x + d} by ext z; simp [sub_eq_iff_eq_add],
      paretoMeasure, withDensity_apply _ (measurableSet_singleton _),
      Measure.restrict_eq_zero.mpr (measure_singleton _), lintegral_zero_measure]⟩
  exact Measure.continuous_cdf_of_noAtoms (shiftedParetoMeasure γ d)

/-- Survival function `((1 + d) / (x + d)) ^ (1 / γ)` of `shiftedParetoMeasure γ d` on `[1, ∞)`. -/
theorem survivalFun_shiftedParetoMeasure_of_ge {γ d x : ℝ} (hγ : 0 < γ) (hd : 0 < d)
    (hx : 1 ≤ x) :
    survivalFun (shiftedParetoMeasure γ d) x = ((1 + d) / (x + d)) ^ (1 / γ) := by
  rw [survivalFun_def, cdf_shiftedParetoMeasure_eq hγ hd x, ite_eq_right (not_lt.mpr hx),
    sub_sub_cancel]

/-- Exact tail quantile formula `Q(t) = (1 + d) * t ^ γ - d` of `shiftedParetoMeasure γ d` for
`t > 1`, `γ > 0`, and `d > 0`. -/
theorem tailQuantile_shiftedParetoMeasure_of_gt_one {γ d t : ℝ} (hγ : 0 < γ) (hd : 0 < d)
    (ht : 1 < t) :
    tailQuantile (shiftedParetoMeasure γ d) t = (1 + d) * t ^ γ - d := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hu0 : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht)
  have htγ : 1 < t ^ γ := Real.one_lt_rpow ht hγ
  have hgt1 : 1 < (1 + d) * t ^ γ - d := by nlinarith
  have hset : {x : ℝ | 1 - 1 / t ≤ cdf (shiftedParetoMeasure γ d) x} =
      Ici ((1 + d) * t ^ γ - d) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ici, cdf_shiftedParetoMeasure_eq hγ hd x]
    split_ifs with hlt
    · exact ⟨fun h ↦ absurd h (not_le.mpr hu0),
        fun h ↦ absurd (hgt1.trans_le h) (not_lt.mpr hlt.le)⟩
    · have hxd : 0 < x + d := by linarith [not_lt.mp hlt]
      rw [show (1 - 1 / t ≤ 1 - ((1 + d) / (x + d)) ^ (1 / γ)) ↔
          ((1 + d) / (x + d)) ^ (1 / γ) ≤ t⁻¹ by
        rw [one_div]; constructor <;> intro h <;> linarith,
        div_rpow_inv_le_inv_iff (by linarith) hxd hγ ht0, sub_le_iff_le_add]
  rw [tailQuantile_def, Measure.quantile_def, hset, csInf_Ici]

/-- Borel measurability of `shiftedParetoVonMisesB γ d`. -/
theorem measurable_shiftedParetoVonMisesB (γ d : ℝ) :
    Measurable (shiftedParetoVonMisesB γ d) := by
  rw [funext (shiftedParetoVonMisesB_def γ d)]
  exact Measurable.ite measurableSet_Iio measurable_const
    (measurable_const.div (((measurable_id.pow_const γ).const_mul (1 + d)).sub measurable_const))

/-- Strict positivity of `shiftedParetoVonMisesB γ d u` on `[1, ∞)` for `γ > 0` and `d > 0`. -/
theorem shiftedParetoVonMisesB_pos {γ d u : ℝ} (hγ : 0 < γ) (hd : 0 < d) (hu : 1 ≤ u) :
    0 < shiftedParetoVonMisesB γ d u := by
  rw [shiftedParetoVonMisesB_def, ite_eq_right (not_lt.mpr hu)]
  exact div_pos (mul_pos hγ hd) (shiftedParetoDenom_pos hγ hd hu)

/-- Antitonicity of `shiftedParetoVonMisesB γ d` on `[1, ∞)` for `γ > 0` and `d > 0`. -/
theorem antitoneOn_shiftedParetoVonMisesB {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    AntitoneOn (shiftedParetoVonMisesB γ d) (Ici 1) := by
  intro u₁ hu₁ u₂ hu₂ hle
  rw [shiftedParetoVonMisesB_def, shiftedParetoVonMisesB_def,
    ite_eq_right (not_lt.mpr hu₁), ite_eq_right (not_lt.mpr hu₂)]
  refine div_le_div_of_nonneg_left (mul_pos hγ hd).le (shiftedParetoDenom_pos hγ hd hu₁) ?_
  have hpow : u₁ ^ γ ≤ u₂ ^ γ := Real.rpow_le_rpow (zero_le_one.trans hu₁) hle hγ.le
  exact sub_le_sub_right (mul_le_mul_of_nonneg_left hpow (by linarith)) d

/-- Closed form of the running supremum `karamataSupB (shiftedParetoVonMisesB γ d) s` on `ℝ`. -/
theorem karamataSupB_shiftedParetoVonMisesB {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) (s : ℝ) :
    karamataSupB (shiftedParetoVonMisesB γ d) s =
      γ * d / ((1 + d) * (max 1 s) ^ γ - d) := by
  set m : ℝ := max 1 s
  have hm1 : 1 ≤ m := le_max_left 1 s
  have hm_val : shiftedParetoVonMisesB γ d m = γ * d / ((1 + d) * m ^ γ - d) := by
    rw [shiftedParetoVonMisesB_def, ite_eq_right (not_lt.mpr hm1)]
  rw [karamataSupB_def, ← hm_val]
  have hmem : shiftedParetoVonMisesB γ d m ∈
      (fun x ↦ |shiftedParetoVonMisesB γ d x|) '' Ici m :=
    ⟨m, le_rfl, abs_of_pos (shiftedParetoVonMisesB_pos hγ hd hm1)⟩
  have hup : ∀ y ∈ (fun x ↦ |shiftedParetoVonMisesB γ d x|) '' Ici m,
      y ≤ shiftedParetoVonMisesB γ d m := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [abs_of_pos (shiftedParetoVonMisesB_pos hγ hd (hm1.trans hx))]
    exact antitoneOn_shiftedParetoVonMisesB hγ hd hm1 (hm1.trans hx) hx
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hup) (le_csSup ⟨_, hup⟩ hmem)

/-- Exact closed form of the Hill bias upper envelope `hillBiasB` for the shifted Pareto von Mises
representation (`A = 1`, `a = 0`, `b = shiftedParetoVonMisesB γ d`). -/
theorem hillBiasB_shiftedPareto_eq {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) (k n : ℕ) (δ : ℝ) :
    hillBiasB (fun _ ↦ Real.log 1) (shiftedParetoVonMisesB γ d) (Real.log 1) k n δ =
      (1 + subGammaUpperV 1 (δ / 2)) *
        (γ * d / ((1 + d) *
          (max 1 ((n : ℝ) / (((k : ℝ) + 1) * (1 + orderStatDevR 1 (δ / 2))))) ^ γ - d)) := by
  rw [hillBiasB_def, karamataSupA_const, mul_zero, zero_add,
    karamataSupB_shiftedParetoVonMisesB hγ hd]

/-- Strict positivity of the shifted Pareto Hill bias profile `hillBiasB` for `γ > 0`, `d > 0`,
and `δ ∈ (0, 2]`. -/
theorem hillBiasB_shiftedPareto_pos {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) (k n : ℕ)
    {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 2) :
    0 < hillBiasB (fun _ ↦ Real.log 1) (shiftedParetoVonMisesB γ d) (Real.log 1) k n δ := by
  rw [hillBiasB_shiftedPareto_eq hγ hd k n δ]
  have hV : 0 < 1 + subGammaUpperV 1 (δ / 2) := by
    linarith [subGammaUpperV_nonneg (k := 1) (half_pos hδ.1) (by linarith [hδ.2])]
  exact mul_pos hV (div_pos (mul_pos hγ hd) (shiftedParetoDenom_pos hγ hd (le_max_left 1 _)))

/-- For `γ > 0` and `d > 0`, `shiftedParetoMeasure γ d` satisfies `IsVonMisesTailQuantile` with
prefactor `A = 1`, scale constant `C = γ * d`, second-order exponent `ρ = -γ < 0`, and strictly
positive Karamata integrand `shiftedParetoVonMisesB γ d`. -/
theorem isVonMisesTailQuantile_shiftedParetoMeasure {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    IsVonMisesTailQuantile (shiftedParetoMeasure γ d) γ (shiftedParetoVonMisesB γ d)
      1 (γ * d) (-γ) := by
  have hb_bound : ∀ t ≥ 1, ∀ x ≥ t, |shiftedParetoVonMisesB γ d x| ≤ (γ * d) * t ^ (-γ) := by
    intro t ht x hxt
    have hx1 : 1 ≤ x := ht.trans hxt
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have htγ_pos : 0 < t ^ γ := Real.rpow_pos_of_pos ht0 γ
    have hpow_le : t ^ γ ≤ (1 + d) * x ^ γ - d :=
      (Real.rpow_le_rpow ht0.le hxt hγ.le).trans (rpow_le_shiftedParetoDenom hγ hd hx1)
    rw [abs_of_pos (shiftedParetoVonMisesB_pos hγ hd hx1), shiftedParetoVonMisesB_def,
      ite_eq_right (not_lt.mpr hx1), Real.rpow_neg ht0.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (mul_pos hγ hd).le htγ_pos hpow_le
  have hb_bdd : BddAbove ((fun x ↦ |shiftedParetoVonMisesB γ d x|) '' Ici 1) :=
    ⟨γ * d, by rintro _ ⟨x, hx, rfl⟩; simpa using hb_bound 1 le_rfl x hx⟩
  refine isVonMisesTailQuantile_iff.mpr ⟨hγ, zero_lt_one, mul_pos hγ hd, neg_lt_zero.mpr hγ,
    measurable_shiftedParetoVonMisesB γ d, hb_bound, fun t ht ↦ ?_⟩
  have haux_pos : ∀ u : ℝ, 1 ≤ u → 0 < (1 + d) - d * u ^ (-γ) := fun u hu ↦ by
    have hu0 : 0 < u := zero_lt_one.trans_le hu
    have hinv_le : u ^ (-γ) ≤ 1 := by
      rw [Real.rpow_neg hu0.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu hγ.le)
    nlinarith
  let g : ℝ → ℝ := fun u ↦ Real.log ((1 + d) - d * u ^ (-γ))
  have hderiv : ∀ u ∈ uIcc (1 : ℝ) t,
      HasDerivAt g (shiftedParetoVonMisesB γ d u / u) u := fun u hu ↦ by
    have hu1 : 1 ≤ u := (uIcc_of_le ht.le ▸ hu).1
    have hu0 : 0 < u := zero_lt_one.trans_le hu1
    have huγ : 0 < u ^ γ := Real.rpow_pos_of_pos hu0 γ
    have hinner : HasDerivAt (fun z : ℝ ↦ (1 + d) - d * z ^ (-γ))
        (γ * d * u ^ (-γ - 1)) u := by
      convert (hasDerivAt_const u (1 + d)).sub
        ((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hu0.ne')).const_mul d) using 1
      ring
    refine (hinner.log (haux_pos u hu1).ne').congr_deriv ?_
    have hnum : γ * d * u ^ (-γ - 1) * u ^ γ = γ * d / u := by
      rw [mul_assoc (γ * d), ← Real.rpow_add hu0, show -γ - 1 + γ = -1 by ring,
        Real.rpow_neg_one, div_eq_mul_inv]
    have hden : ((1 + d) - d * u ^ (-γ)) * u ^ γ = (1 + d) * u ^ γ - d := by
      calc ((1 + d) - d * u ^ (-γ)) * u ^ γ
          = (1 + d) * u ^ γ - d * (u ^ (-γ) * u ^ γ) := by ring
        _ = (1 + d) * u ^ γ - d := by
            rw [← Real.rpow_add hu0, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [shiftedParetoVonMisesB_def, ite_eq_right (not_lt.mpr hu1),
      ← mul_div_mul_right _ _ huγ.ne', hnum, hden, div_right_comm]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_div_of_bddAbove zero_lt_one (measurable_shiftedParetoVonMisesB γ d)
      hb_bdd le_rfl ht.le)
  have hg1 : g 1 = 0 := by simp [g]
  have ht0 : 0 < t := zero_lt_one.trans ht
  rw [tailQuantile_shiftedParetoMeasure_of_gt_one hγ hd ht, hftc, hg1, sub_zero, one_mul,
    Real.exp_log (haux_pos t ht.le)]
  calc (1 + d) * t ^ γ - d
      = (1 + d) * t ^ γ - d * (t ^ (-γ) * t ^ γ) := by
          rw [← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
    _ = t ^ γ * (1 + d - d * t ^ (-γ)) := by ring

/-- Carpentier–Kim second-order Pareto survival approximation bound for `shiftedParetoMeasure γ d`
on `[1, ∞)`: with `C = (1 + d) ^ (1 / γ)`, `ρ = -γ`, and `D = (1 / γ) * d * (1 + d) ^ (1 / γ)`,
`|survivalFun (shiftedParetoMeasure γ d) x - C * x ^ (-1 / γ)| ≤ D * x ^ ((-γ - 1) / γ)`. -/
theorem carpentier_kim_bound_shiftedParetoMeasure {γ d x : ℝ} (hγ : 0 < γ) (hd : 0 < d)
    (hx : 1 ≤ x) :
    |survivalFun (shiftedParetoMeasure γ d) x - (1 + d) ^ (1 / γ) * x ^ (-(1 / γ))| ≤
      ((1 / γ) * d * (1 + d) ^ (1 / γ)) * x ^ ((-γ - 1) / γ) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h1d : 0 < 1 + d := by linarith
  have hxd : 0 < x + d := by linarith
  have hpow1d : 0 < (1 + d) ^ (1 / γ) := Real.rpow_pos_of_pos h1d _
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope
    (fun y : ℝ ↦ y ^ (-(1 / γ)))
    (fun y : ℝ ↦ -(1 / γ) * y ^ (-(1 / γ) - 1))
    (lt_add_of_pos_right x hd)
    (continuousOn_id.rpow_const fun y hy ↦ Or.inl (hx0.trans_le hy.1).ne')
    (fun y hy ↦ Real.hasDerivAt_rpow_const (Or.inl (hx0.trans hy.1).ne'))
  have hdiff : (x + d) ^ (-(1 / γ)) - x ^ (-(1 / γ)) =
      -(1 / γ) * d * c ^ (-(1 / γ) - 1) := by
    have h1 := (eq_div_iff (show x + d - x ≠ 0 by linarith)).mp hc_eq
    linarith [show -(1 / γ) * c ^ (-(1 / γ) - 1) * (x + d - x) =
      -(1 / γ) * d * c ^ (-(1 / γ) - 1) by ring]
  have hsurv : survivalFun (shiftedParetoMeasure γ d) x - (1 + d) ^ (1 / γ) * x ^ (-(1 / γ)) =
      (1 + d) ^ (1 / γ) * ((x + d) ^ (-(1 / γ)) - x ^ (-(1 / γ))) := by
    rw [survivalFun_shiftedParetoMeasure_of_ge hγ hd hx, Real.div_rpow h1d.le hxd.le,
      div_eq_mul_inv, ← Real.rpow_neg hxd.le]
    ring
  have hc0 : 0 < c := hx0.trans hc.1
  have hexp : -(1 / γ) - 1 = (-γ - 1) / γ := by field_simp [hγ.ne']; ring
  have hexp_np : (-γ - 1) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
  rw [hsurv, hdiff,
    show (1 + d) ^ (1 / γ) * (-(1 / γ) * d * c ^ (-(1 / γ) - 1)) =
      -(((1 / γ) * d * (1 + d) ^ (1 / γ)) * c ^ ((-γ - 1) / γ)) by rw [hexp]; ring,
    abs_neg,
    abs_of_pos (mul_pos (mul_pos (mul_pos (one_div_pos.mpr hγ) hd) hpow1d)
      (Real.rpow_pos_of_pos hc0 _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx0 hc.1.le hexp_np)
    (mul_pos (mul_pos (one_div_pos.mpr hγ) hd) hpow1d).le

/-! ### 3. Almost-Sure Positive-Bias Lower Bound on the Hill Estimator
(`SectionHill.tex` `\eqref{eq:exposum}`–`\eqref{eq:bias2}`, `SecondOrder.tex`
`\label{cond:vonMises}`) -/

/-- Under `IsVonMisesTailQuantile μ γ b A C ρ` with a nonnegative Karamata integrand `b ≥ 0` on
`[1, ∞)`, the centered Hill estimator almost surely dominates the centered Rényi spacing deviation
`γ * (logSurvivalSpacingStat (cdf μ) X n k ω - 1)` for `1 ≤ k < n`. -/
theorem hillEstimator_ge_mul_logSurvivalSpacingStat_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P)
    (hcont : Continuous (cdf μ)) {γ : ℝ} {b : ℝ → ℝ} {A C ρ : ℝ}
    (hvm : IsVonMisesTailQuantile μ γ b A C ρ) (hb_nn : ∀ u ≥ 1, 0 ≤ b u)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∀ᵐ ω ∂P, γ * (logSurvivalSpacingStat (cdf μ) X n k ω - 1) ≤
      hillEstimator X n k ω - γ := by
  have hk_nn : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg k)
  filter_upwards [hillEstimator_eq_karamata_sum_ae hindep hlaw hcont
    hvm.isLogKaramataTailQuantile hk1 hkn] with ω hdec
  rcases hdec with ⟨ht1, htle, _, hhill⟩
  let U : ℕ → Ω → ℝ := fun j ω' ↦ cdf μ (X j ω')
  let tThr : ℝ := (1 - thresholdOrderStat U n k ω)⁻¹
  let tUpp : Fin k → ℝ := fun i ↦ (1 - upperOrderStats U n k ω i)⁻¹
  have ha0 : (k : ℝ)⁻¹ * ∑ i : Fin k, ((fun _ : ℝ ↦ Real.log A) (tUpp i) -
      (fun _ : ℝ ↦ Real.log A) tThr) = 0 := by simp
  have hb_sum_nn : 0 ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ∫ u in tThr..(tUpp i), b u / u :=
    mul_nonneg hk_nn (Finset.sum_nonneg fun i _ ↦
      intervalIntegral.integral_nonneg (htle i) fun u hu ↦
        div_nonneg (hb_nn u (ht1.le.trans hu.1)) (zero_lt_one.trans_le (ht1.le.trans hu.1)).le)
  linarith [hhill]

/-- Specialization of `hillEstimator_ge_mul_logSurvivalSpacingStat_ae` to
`shiftedParetoMeasure γ d` (`γ > 0`, `d > 0`), where `shiftedParetoVonMisesB γ d > 0` on `[1, ∞)`.
-/
theorem hillEstimator_ge_mul_logSurvivalSpacingStat_shiftedPareto_ae {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {γ d : ℝ}
    (hγ : 0 < γ) (hd : 0 < d) {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (shiftedParetoMeasure γ d) P) {n k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < n) :
    ∀ᵐ ω ∂P, γ * (logSurvivalSpacingStat (cdf (shiftedParetoMeasure γ d)) X n k ω - 1) ≤
      hillEstimator X n k ω - γ := by
  let _ := isProbabilityMeasure_shiftedParetoMeasure hγ hd
  exact hillEstimator_ge_mul_logSurvivalSpacingStat_ae hindep hlaw
    (continuous_cdf_shiftedParetoMeasure hγ hd)
    (isVonMisesTailQuantile_shiftedParetoMeasure hγ hd)
    (fun _ hu ↦ (shiftedParetoVonMisesB_pos hγ hd hu).le) hk1 hkn

/-! ### 4. End-to-End Adaptive Hill Guarantees on Ill-Behaved Heavy-Tailed Laws
(`SectionHill.tex` `\label{thm:main}`, `\label{cor:hatk}`, `Appendix.tex` `\label{sec:xt}`,
`\label{sec:counterExample}`) -/

/-- End-to-end adaptive validation (EAV) guarantees for the Perturbed Pareto law
`perturbedParetoMeasure α β` (`α > 0`, `β > 0`): although `perturbedParetoMeasure α β` fails
`IsVonMisesTailQuantile` universally due to logarithmic second-order decay, it admits a
logarithmic Karamata representation under which `hillEstimator` satisfies both the uniform
non-asymptotic bias-variance decomposition on `{1, ..., n - 1}` and the high-probability EAV
oracle inequality. -/
theorem eav_hillEstimator_guarantees_perturbedPareto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (perturbedParetoMeasure α β) P)
    (hmeas : ∀ j, Measurable (X j)) :
    (¬ ∃ (b : ℝ → ℝ) (A C ρ : ℝ),
      IsVonMisesTailQuantile (perturbedParetoMeasure α β) (1 / α) b A C ρ) ∧
    ∃ (a b : ℝ → ℝ) (A : ℝ),
      IsLogKaramataTailQuantile (perturbedParetoMeasure α β) (1 / α) a b A ∧
      (∀ n : ℕ, HasBiasVarianceDecompOn P (fun k ω ↦ hillEstimator X n k ω) (1 / α)
        hillDevV (hillBiasB a b A) n (n - 1)) ∧
      (∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) 1 → ∀ {n k₀ : ℕ} {grid : Finset ℕ},
        grid ⊆ Finset.Icc 1 (n - 1) →
        IsWideGrid (1 / α) hillDevV (hillBiasB a b A) (gridTol δ grid) n grid →
        minExtremeKInf hillDevV δ grid ≤ k₀ →
        k₀ ≤ oracleK (1 / α) hillDevV (hillBiasB a b A) (gridTol δ grid) n grid →
        let kHat : Ω → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
        let kStar : ℕ := oracleK (1 / α) hillDevV (hillBiasB a b A) (gridTol δ grid) n grid
        P.real {ω | |hillEstimator X n (kHat ω) ω - 1 / α| ≤
          (4 * hillEstimator X n (kHat ω) ω /
            (1 - 2 * hillDevV (kHat ω) (gridTol δ grid)) + 2 * (1 / α)) *
            hillDevV kStar (gridTol δ grid)} ≥ 1 - δ) := by
  let _ := isProbabilityMeasure_perturbedParetoMeasure hα hβ
  have hcont := continuous_cdf_perturbedParetoMeasure hα hβ
  obtain ⟨a, b, A, hkar⟩ := exists_isLogKaramataTailQuantile_perturbedPareto hα hβ
  exact ⟨not_isVonMisesTailQuantile_perturbedPareto hα hβ, a, b, A, hkar,
    fun n ↦ hasBiasVarianceDecompOn_hillEstimator hindep hlaw hmeas hcont hkar n,
    fun {_} hδ {_ _ _} hgrid hw hk₀ hn₀ ↦
      eav_hillEstimator_error_bound_prob hindep hlaw hmeas hcont hkar hδ hgrid hw hk₀ hn₀⟩

/-- End-to-end adaptive validation (EAV) guarantees for the support-hole heavy-tailed distribution
`holeParetoMeasure γ s` (`γ > 0`, `s ∈ (0, 1]`): although `holeParetoMeasure γ s` fails both
`IsStandardKaramataTailQuantile` and `IsVonMisesTailQuantile` due to infinitely many jump
discontinuities in `tailQuantile`, it admits a logarithmic Karamata representation under which
`hillEstimator` satisfies both the non-asymptotic bias-variance decomposition on `{1, ..., n - 1}`
and the high-probability EAV oracle inequality. -/
theorem eav_hillEstimator_guarantees_holePareto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {γ s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc (0 : ℝ) 1)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (holeParetoMeasure γ s) P)
    (hmeas : ∀ j, Measurable (X j)) :
    (¬ ∃ b A t₀, IsStandardKaramataTailQuantile (holeParetoMeasure γ s) γ b A t₀) ∧
    (¬ ∃ b A C ρ, IsVonMisesTailQuantile (holeParetoMeasure γ s) γ b A C ρ) ∧
    ∃ (a b : ℝ → ℝ) (A : ℝ),
      IsLogKaramataTailQuantile (holeParetoMeasure γ s) γ a b A ∧
      (∀ n : ℕ, HasBiasVarianceDecompOn P (fun k ω ↦ hillEstimator X n k ω) γ
        hillDevV (hillBiasB a b A) n (n - 1)) ∧
      (∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) 1 → ∀ {n k₀ : ℕ} {grid : Finset ℕ},
        grid ⊆ Finset.Icc 1 (n - 1) →
        IsWideGrid γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid →
        minExtremeKInf hillDevV δ grid ≤ k₀ →
        k₀ ≤ oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid →
        let kHat : Ω → ℕ := eavK (fun k ω' ↦ hillEstimator X n k ω') hillDevV δ k₀ grid
        let kStar : ℕ := oracleK γ hillDevV (hillBiasB a b A) (gridTol δ grid) n grid
        P.real {ω | |hillEstimator X n (kHat ω) ω - γ| ≤
          (4 * hillEstimator X n (kHat ω) ω /
            (1 - 2 * hillDevV (kHat ω) (gridTol δ grid)) + 2 * γ) *
            hillDevV kStar (gridTol δ grid)} ≥ 1 - δ) := by
  let _ := isProbabilityMeasure_holeParetoMeasure hγ s
  have hcont := continuous_cdf_holeParetoMeasure hγ hs
  obtain ⟨a, b, A, hkar⟩ := exists_isLogKaramataTailQuantile_holePareto hγ hs
  exact ⟨not_isStandardKaramataTailQuantile_holePareto hγ hs,
    not_isVonMisesTailQuantile_holePareto hγ hs, a, b, A, hkar,
    fun n ↦ hasBiasVarianceDecompOn_hillEstimator hindep hlaw hmeas hcont hkar n,
    fun {_} hδ {_ _ _} hgrid hw hk₀ hn₀ ↦
      eav_hillEstimator_error_bound_prob hindep hlaw hmeas hcont hkar hδ hgrid hw hk₀ hn₀⟩

end Papers.arxiv_2505_22371
