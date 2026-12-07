module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghui Chen, Edward Furman, X. Sheldon
   Lin, "Static marginal expected shortfall: Systemic risk measurement under dependence
   uncertainty", arXiv:2504.19953 (v2), https://arxiv.org/abs/2504.19953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19953.Examples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Real

/-!
# Exponential MBBRM Example and Antimonotone Formulas (Example 3.3)

Formalization of Example 3.3 (`\label{exponential example}`) from Section 3.3 of Chen, Furman,
and Lin, *Static marginal expected shortfall: Systemic risk measurement under dependence
uncertainty* (`arXiv:2504.19953v2`), strictly under standard Lean axioms. Lower-bound
counterexamples refuting $m_j(p)$ and $m_j^f(p)$ live in `ExponentialMbbrmUnconstrainedErratum`
and `ExponentialMbbrmFactorErratum`.

## Main declarations

* `Papers.«arxiv-2504.19953».mbbrm_exp_upperBounds`:
  exact unconstrained and factor-constrained upper bounds
  `unconstrainedContUpperBound F j p = factorContUpperBound H j p = (1 - log (1 - p)) / (r₀ + r)`
  for exponential $\mathrm{MBBRM}$ risks.
* `Papers.«arxiv-2504.19953».example33_paper_unconstrained_antimonotone_eq`:
  exact evaluation of the paper's antimonotone $\mathrm{MES}_p$ formula for two `Exp(r₀ + r)` risks.
* `Papers.«arxiv-2504.19953».example33_paper_condAntimonotone_eq`:
  realization and factor-law / continuous-CDF verification for the paper's conditionally
  antimonotone $\mathrm{MBBRM}$ coupling on `Unif[0, 1] × Unif[0, 1]`.

## Source correspondence

* Section 3.3 (`\label{MBBRM}`, Example `\label{exponential example}`) of
  `MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Exponential Quantiles, Piecewise Maps, and Log-Integral Helpers -/

section Helpers

private lemma unitUniform_real_inter_Ioo (A : Set ℝ) :
    unitUniformMeasure.real A = (volume (A ∩ Set.Ioo (0 : ℝ) 1)).toReal := by
  rw [measureReal_def, unitUniformMeasure_eq_Ioo, Measure.restrict_apply' measurableSet_Ioo]

private lemma unitUniform_real_inter_Ioo_eq (A : Set ℝ) :
    unitUniformMeasure.real (A ∩ Set.Ioo (0 : ℝ) 1) = unitUniformMeasure.real A := by
  rw [unitUniform_real_inter_Ioo, unitUniform_real_inter_Ioo, Set.inter_assoc, Set.inter_self]

private lemma unitUniform_real_Icc_of_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    unitUniformMeasure.real (Set.Icc a b) = b - a := by
  rw [unitUniform_real_inter_Ioo, show Set.Icc a b ∩ Set.Ioo (0 : ℝ) 1 = Set.Icc a b from
    Set.inter_eq_left.mpr fun _ hx ↦ ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

lemma integrableOn_volume_Ioo_of_unitUniform {f : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hf : Integrable f unitUniformMeasure) :
    IntegrableOn f (Set.Ioo a b) volume := by
  have h : IntegrableOn f (Set.Ioo a b) unitUniformMeasure := hf.integrableOn
  rwa [IntegrableOn, unitUniformMeasure_eq_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb)] at h

lemma unitUniform_Ioi_ae_eq_of_Icc {S : ℝ → ℝ} {a b v : ℝ}
    (hpre_v : S ⁻¹' Set.Iic v ∩ Set.Ioo (0 : ℝ) 1 = Set.Icc a b) :
    (S ⁻¹' Set.Ioi v : Set ℝ) =ᵐ[unitUniformMeasure] (Set.Ioo 0 a ∪ Set.Ioo b 1) := by
  filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
  have hiff : S u ≤ v ↔ u ∈ Set.Icc a b := by simpa [hu] using Set.ext_iff.mp hpre_v u
  simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo]
  rw [← not_le, hiff, Set.mem_Icc, not_and_or, not_le, not_le]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨hu.1, h1⟩) (fun h1 ↦ Or.inr ⟨h1, hu.2⟩),
    fun h ↦ h.elim (fun h1 ↦ Or.inl h1.2) (fun h1 ↦ Or.inr h1.1)⟩

private lemma volume_preimage_const_sub (c : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    volume ((fun x : ℝ ↦ c - x) ⁻¹' A) = volume A := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ c - x) volume volume := by
    have heq : (fun x : ℝ ↦ c - x) = (fun x ↦ c + x) ∘ Neg.neg := by ext x; dsimp; ring
    rw [heq]
    exact (measurePreserving_add_left volume c).comp (Measure.measurePreserving_neg volume)
  exact hmp.measure_preimage hA.nullMeasurableSet

private lemma volume_eq_of_subset_union_pair {A B : Set ℝ} {c₁ c₂ : ℝ}
    (h1 : A ⊆ B ∪ {c₁, c₂}) (h2 : B ⊆ A ∪ {c₁, c₂}) : volume A = volume B := by
  have hnull : volume ({c₁, c₂} : Set ℝ) = 0 := by
    rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
  exact le_antisymm
    ((measure_mono h1).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero])))
    ((measure_mono h2).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero])))

private lemma volume_inter_Ioo_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {A : Set ℝ} (hA : MeasurableSet A) :
    volume (A ∩ Set.Ioo a c) = volume (A ∩ Set.Ioo a b) + volume (A ∩ Set.Ioo b c) := by
  have h1 : A ∩ Set.Ioo a c ⊆ ((A ∩ Set.Ioo a b) ∪ (A ∩ Set.Ioo b c)) ∪ {b, b} :=
    fun x ⟨hx, hxac⟩ ↦ by
      rcases lt_trichotomy x b with h | rfl | h
      · exact Or.inl (Or.inl ⟨hx, hxac.1, h⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨hx, h, hxac.2⟩)
  have h2 : (A ∩ Set.Ioo a b) ∪ (A ∩ Set.Ioo b c) ⊆ A ∩ Set.Ioo a c ∪ {b, b} := by
    rintro x (⟨hx, h⟩ | ⟨hx, h⟩)
    · exact Or.inl ⟨hx, h.1, h.2.trans_le hbc⟩
    · exact Or.inl ⟨hx, hab.trans_lt h.1, h.2⟩
  rw [volume_eq_of_subset_union_pair h1 h2,
    measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.1])
      (hA.inter measurableSet_Ioo)]

private lemma volume_inter_Ioo_const_sub {c a b : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    volume ((fun u : ℝ ↦ c - u) ⁻¹' s ∩ Set.Ioo a b) = volume (s ∩ Set.Ioo (c - b) (c - a)) := by
  have heq : (fun u : ℝ ↦ c - u) ⁻¹' s ∩ Set.Ioo a b =
      (fun u : ℝ ↦ c - u) ⁻¹' (s ∩ Set.Ioo (c - b) (c - a)) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  rw [heq, volume_preimage_const_sub c (hs.inter measurableSet_Ioo)]

private lemma volume_inter_Ioo_sub_const {c a b : ℝ} {s : Set ℝ} (hs : MeasurableSet s) :
    volume ((fun u : ℝ ↦ u - c) ⁻¹' s ∩ Set.Ioo a b) = volume (s ∩ Set.Ioo (a - c) (b - c)) := by
  have heq : (fun u : ℝ ↦ u - c) ⁻¹' s ∩ Set.Ioo a b =
      (fun u : ℝ ↦ u - c) ⁻¹' (s ∩ Set.Ioo (a - c) (b - c)) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  rw [heq, (measurePreserving_sub_right volume c).measure_preimage
    (hs.inter measurableSet_Ioo).nullMeasurableSet]

lemma unitUniform_map_neg_log_div {q : ℝ} (hq : 0 < q) :
    unitUniformMeasure.map (fun u : ℝ ↦ -Real.log (1 - u) / q) = expMeasure q := by
  have _ : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  have hae : (fun u : ℝ ↦ -Real.log (1 - u) / q) =ᵐ[unitUniformMeasure]
      (expMeasure q).quantile := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    have hvar := varRisk_expMeasure hq hu
    rw [varRisk_apply, Measure.map_id] at hvar
    exact hvar.symm
  rw [Measure.map_congr hae, map_unitUniform_quantile (expMeasure q)]

lemma unitUniform_map_neg_log_self_div {q : ℝ} (hq : 0 < q) :
    unitUniformMeasure.map (fun u : ℝ ↦ -Real.log u / q) = expMeasure q := by
  have heq : (fun u : ℝ ↦ -Real.log u / q) =
      (fun u : ℝ ↦ -Real.log (1 - u) / q) ∘ (fun u : ℝ ↦ 1 - u) := by
    ext u; simp [sub_sub_cancel]
  have hmeas : Measurable (fun u : ℝ ↦ -Real.log (1 - u) / q) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const q
  rw [heq, ← Measure.map_map hmeas (by fun_prop), map_unitUniform_one_sub,
    unitUniform_map_neg_log_div hq]

lemma unitUniform_map_twoPiece :
    let V : ℝ → ℝ := fun u ↦ if u ≤ 25 / 31 then 1 - u else u - 25 / 31
    unitUniformMeasure.map V = unitUniformMeasure := by
  intro V
  have hm : Measurable V :=
    Measurable.ite measurableSet_Iic (measurable_const.sub measurable_id)
      (measurable_id.sub_const _)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hm hs, unitUniformMeasure_eq_Ioo,
    Measure.restrict_apply (hs.preimage hm), Measure.restrict_apply hs,
    volume_inter_Ioo_split (b := 25 / 31) (by norm_num) (by norm_num) (hs.preimage hm),
    volume_inter_Ioo_split (b := 6 / 31) (by norm_num) (by norm_num) hs]
  have h1 : V ⁻¹' s ∩ Set.Ioo 0 (25 / 31) = (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Set.Ioo 0 (25 / 31) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, V]
    exact and_congr_left fun hu ↦ by split_ifs with h <;> [rfl; linarith [hu.2]]
  have h2 : V ⁻¹' s ∩ Set.Ioo (25 / 31) 1 =
      (fun u : ℝ ↦ u - 25 / 31) ⁻¹' s ∩ Set.Ioo (25 / 31) 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, V]
    exact and_congr_left fun hu ↦ by split_ifs with h <;> [linarith [hu.1]; rfl]
  rw [h1, h2, volume_inter_Ioo_const_sub hs, volume_inter_Ioo_sub_const hs]
  norm_num; rw [add_comm]

lemma unitUniform_map_threePiece :
    let T : ℝ → ℝ := fun u ↦
      if u < 31 / 100 then 81 / 100 - u
      else if u < 1 / 2 then 131 / 100 - u
      else 1 - u
    unitUniformMeasure.map T = unitUniformMeasure := by
  intro T
  have hm : Measurable T :=
    Measurable.ite measurableSet_Iio (measurable_const.sub measurable_id)
      (Measurable.ite measurableSet_Iio (measurable_const.sub measurable_id)
        (measurable_const.sub measurable_id))
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hm hs, unitUniformMeasure_eq_Ioo,
    Measure.restrict_apply (hs.preimage hm), Measure.restrict_apply hs,
    volume_inter_Ioo_split (b := 1 / 2) (by norm_num) (by norm_num) (hs.preimage hm),
    volume_inter_Ioo_split (b := 31 / 100) (by norm_num) (by norm_num) (hs.preimage hm),
    volume_inter_Ioo_split (b := 81 / 100) (by norm_num) (by norm_num) hs,
    volume_inter_Ioo_split (b := 1 / 2) (by norm_num) (by norm_num) hs]
  have h1 : T ⁻¹' s ∩ Set.Ioo 0 (31 / 100) =
      (fun u : ℝ ↦ 81 / 100 - u) ⁻¹' s ∩ Set.Ioo 0 (31 / 100) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, T]
    exact and_congr_left fun hu ↦ by split_ifs <;> first | rfl | linarith [hu.2]
  have h2 : T ⁻¹' s ∩ Set.Ioo (31 / 100) (1 / 2) =
      (fun u : ℝ ↦ 131 / 100 - u) ⁻¹' s ∩ Set.Ioo (31 / 100) (1 / 2) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, T]
    exact and_congr_left fun hu ↦ by
      split_ifs <;> first | rfl | linarith [hu.1, hu.2]
  have h3 : T ⁻¹' s ∩ Set.Ioo (1 / 2) 1 =
      (fun u : ℝ ↦ 1 - u) ⁻¹' s ∩ Set.Ioo (1 / 2) 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, T]
    exact and_congr_left fun hu ↦ by
      split_ifs <;> first | rfl | linarith [hu.1]
  rw [h1, h2, h3, volume_inter_Ioo_const_sub hs, volume_inter_Ioo_const_sub hs,
    volume_inter_Ioo_const_sub hs]
  norm_num; ac_rfl

lemma integral_neg_log_one_sub_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∫ u in Set.Ioo a b, -Real.log (1 - u) =
      (1 - b) * Real.log (1 - b) - (1 - a) * Real.log (1 - a) + (b - a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left Real.log 1,
    integral_log]
  ring

lemma unitUniform_quadratic_eq_null (b c : ℝ) :
    unitUniformMeasure {u : ℝ | u ^ 2 + b * u = c} = 0 := by
  by_cases hneg : c + b ^ 2 / 4 < 0
  · have hemp : {u : ℝ | u ^ 2 + b * u = c} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hu
      have hsq : (u + b / 2) ^ 2 = c + b ^ 2 / 4 := by linarith
      nlinarith [sq_nonneg (u + b / 2)]
    rw [hemp, measure_empty]
  · push Not at hneg
    set d : ℝ := √(c + b ^ 2 / 4)
    have hd_sq : d ^ 2 = c + b ^ 2 / 4 := Real.sq_sqrt hneg
    have hsub : {u : ℝ | u ^ 2 + b * u = c} ⊆ {-b / 2 + d, -b / 2 - d} := by
      intro u hu
      change u ^ 2 + b * u = c at hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hsq : (u + b / 2) ^ 2 = d ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · left; linarith
      · right; linarith
    refine measure_mono_null hsub ?_
    have : NullSingletonClass unitUniformMeasure := inferInstance
    rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]

private lemma unitUniform_injOn_neg_log_one_sub_div {q : ℝ} (hq : 0 < q) :
    Set.InjOn (fun u : ℝ ↦ -Real.log (1 - u) / q) (Set.Ioo (0 : ℝ) 1) := by
  intro u₁ hu₁ u₂ hu₂ h
  have hlog : Real.log (1 - u₁) = Real.log (1 - u₂) := by
    have := congrArg (fun x ↦ -q * x) h
    field_simp [hq.ne'] at this
    linarith
  have h1 : 1 - u₁ = 1 - u₂ :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (sub_pos.mpr hu₁.2))
      (Set.mem_Ioi.mpr (sub_pos.mpr hu₂.2)) hlog
  linarith

lemma prod_unitUniform_nullSingleton_of_piecewise_quad {r₀ : ℝ} (hr₀ : 0 < r₀)
    {Z₀ Z₁ : ℝ → ℝ} (hZ₀ : Measurable Z₀) (hZ₁ : Measurable Z₁)
    (hquad : ∀ s : ℝ, unitUniformMeasure {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ Z₀ u + Z₁ u = s} = 0) :
    let P := unitUniformMeasure.prod unitUniformMeasure
    let Y : ℝ → ℝ := fun u₁ ↦ -Real.log (1 - u₁) / r₀
    let X : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ mbbrmRisk Y ![Z₀, Z₁] i ω.1 ω.2
    NullSingletonClass (P.map (aggRisk X)) := by
  intro P Y X
  have hY_m : Measurable Y :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const r₀
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · exact (hY_m.comp measurable_fst).min (hZ₀.comp measurable_snd)
    · exact (hY_m.comp measurable_fst).min (hZ₁.comp measurable_snd)
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX_m
  refine ⟨fun s ↦ ?_⟩
  rw [Measure.map_apply hS_m (measurableSet_singleton s)]
  set A : Set (ℝ × ℝ) :=
    (aggRisk X ⁻¹' {s}) ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)
  have hA_m : MeasurableSet A :=
    ((measurableSet_singleton s).preimage hS_m).inter (measurableSet_Ioo.prod measurableSet_Ioo)
  have hnull_Ioo : P (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
    have h1 : ∀ᵐ ω ∂P, ω.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by rw [Measure.map_fst_prod, measure_univ, one_smul]; exact ae_mem_Ioo_unitUniformMeasure)
    have h2 : ∀ᵐ ω ∂P, ω.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact ae_mem_Ioo_unitUniformMeasure)
    exact ae_iff.mp ((h1.and h2).mono fun _ ⟨ha, hb⟩ ↦ ⟨ha, hb⟩)
  have hle : P (aggRisk X ⁻¹' {s}) ≤ P A := by
    have hsub : aggRisk X ⁻¹' {s} ⊆ A ∪ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)ᶜ :=
      fun ω hω ↦ by
        by_cases hI : ω ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1
        · exact Or.inl ⟨hω, hI⟩
        · exact Or.inr hI
    exact (measure_mono hsub).trans
      ((measure_union_le A (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1)ᶜ).trans
        (by rw [hnull_Ioo, add_zero]))
  refine le_antisymm (hle.trans_eq ?_) bot_le
  rw [Measure.prod_apply_symm hA_m]
  have hae_u : ∀ᵐ u ∂unitUniformMeasure,
      unitUniformMeasure {u₁ : ℝ | (u₁, u) ∈ A} = 0 := by
    have hB : unitUniformMeasure {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ Z₀ u + Z₁ u = s} = 0 := hquad s
    have hnot_B : ∀ᵐ u ∂unitUniformMeasure, ¬ (u ∈ Set.Ioo (0 : ℝ) 1 ∧ Z₀ u + Z₁ u = s) :=
      ae_iff.mpr (by simpa only [not_not] using hB)
    filter_upwards [ae_mem_Ioo_unitUniformMeasure, hnot_B] with u hu hnot
    have hne : Z₀ u + Z₁ u ≠ s := fun heq ↦ hnot ⟨hu, heq⟩
    have hinv : ∀ c : ℝ, Set.Subsingleton {u₁ : ℝ | u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ Y u₁ = c} :=
      fun c _ h1 _ h2 ↦ unitUniform_injOn_neg_log_one_sub_div hr₀ h1.1 h2.1 (h1.2.trans h2.2.symm)
    have hsub : {u₁ : ℝ | (u₁, u) ∈ A} ⊆
        {u₁ : ℝ | u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ Y u₁ = s / 2} ∪
        ({u₁ : ℝ | u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ Y u₁ = s - Z₁ u} ∪
         {u₁ : ℝ | u₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ Y u₁ = s - Z₀ u}) := by
      intro u₁ hu₁
      rcases hu₁ with ⟨hs_eq, hu₁_I, _⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, aggRisk_apply, Fin.sum_univ_two, X,
        mbbrmRisk_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs_eq
      rcases min_choice (Y u₁) (Z₀ u) with h0 | h0 <;>
        rcases min_choice (Y u₁) (Z₁ u) with h1 | h1 <;> rw [h0, h1] at hs_eq
      · left; exact ⟨hu₁_I, by linarith⟩
      · right; left; exact ⟨hu₁_I, by linarith⟩
      · right; right; exact ⟨hu₁_I, by linarith⟩
      · exact absurd hs_eq hne
    have hnull_sub : ∀ {S : Set ℝ}, Set.Subsingleton S → unitUniformMeasure S = 0 := by
      intro S hS
      rcases hS.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · exact measure_empty
      · exact measure_singleton x
    exact measure_mono_null hsub
      (measure_union_null (hnull_sub (hinv _))
        (measure_union_null (hnull_sub (hinv _)) (hnull_sub (hinv _))))
  change ∫⁻ y, unitUniformMeasure {u₁ : ℝ | (u₁, y) ∈ A} ∂unitUniformMeasure = 0
  rw [lintegral_congr_ae hae_u, lintegral_zero]

lemma unitUniform_varRisk_eq_of_Icc {S S₀ : ℝ → ℝ} {a b v p δ₀ : ℝ}
    (hS_m : Measurable S) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hδ₀ : 0 < δ₀) (hδ₀_le : a + δ₀ ≤ b)
    (hpre_v : S ⁻¹' Set.Iic v ∩ Set.Ioo (0 : ℝ) 1 = Set.Icc a b)
    (hp_eq : b - a = p) (hcont : ContinuousAt S₀ a) (hSa : S₀ a = v)
    (hagree : ∀ u ∈ Set.Ioo a (a + δ₀), S u = S₀ u) :
    cdf (unitUniformMeasure.map S) v = p ∧ varRisk unitUniformMeasure p S = v := by
  have : IsProbabilityMeasure (unitUniformMeasure.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have hcdf_v : cdf (unitUniformMeasure.map S) v = p := by
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic,
      ← unitUniform_real_inter_Ioo_eq, hpre_v, unitUniform_real_Icc_of_Ioo ha hab.le hb, hp_eq]
  refine ⟨hcdf_v, ?_⟩
  rw [varRisk_apply, Measure.quantile_def]
  refine le_antisymm
    (csInf_le (Measure.bddBelow_setOf_le_cdf _ hp.1) (by rw [Set.mem_ofPred_eq, hcdf_v]))
    (le_csInf (Measure.nonempty_setOf_le_cdf _ hp.2) fun t ht ↦ ?_)
  by_contra! hlt
  change p ≤ cdf (unitUniformMeasure.map S) t at ht
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont (S₀ a - t) (sub_pos.mpr (hSa ▸ hlt))
  set δ : ℝ := min (ε / 2) δ₀
  have hδ_pos : 0 < δ := lt_min (half_pos hε) hδ₀
  have hδ_le_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le_d0 : a + δ ≤ a + δ₀ := add_le_add_right (min_le_right _ _) a
  have hsub : S ⁻¹' Set.Iic t ∩ Set.Ioo (0 : ℝ) 1 ⊆
      Set.Icc a b \ Set.Ioo a (a + δ) := by
    intro u hu
    have hu_v : u ∈ S ⁻¹' Set.Iic v ∩ Set.Ioo (0 : ℝ) 1 := ⟨hu.1.trans hlt.le, hu.2⟩
    rw [hpre_v] at hu_v
    refine ⟨hu_v, fun hu_box ↦ ?_⟩
    have hdist : dist u a < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_box.1)]
      exact (sub_lt_iff_lt_add'.mpr hu_box.2).trans hδ_le_eps
    have hlt_u : t < S u := by
      rw [hagree u ⟨hu_box.1, hu_box.2.trans_le hδ_le_d0⟩]
      have := hball hdist
      rw [Real.dist_eq, abs_lt] at this
      linarith
    exact hlt_u.not_ge hu.1
  rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic,
    ← unitUniform_real_inter_Ioo_eq] at ht
  have hvol := measureReal_mono (μ := unitUniformMeasure) hsub
  have hsub_box : Set.Ioo a (a + δ) ⊆ Set.Icc a b :=
    fun u hu ↦ ⟨hu.1.le, hu.2.le.trans (hδ_le_d0.trans hδ₀_le)⟩
  have hdiff_vol : unitUniformMeasure.real (Set.Icc a b \ Set.Ioo a (a + δ)) = p - δ := by
    rw [measureReal_sdiff hsub_box measurableSet_Ioo, unitUniform_real_Icc_of_Ioo ha hab.le hb,
      unitUniform_real_Ioo ha.le (by linarith) ((hδ_le_d0.trans hδ₀_le).trans hb.le), hp_eq]
    ring
  have hlt_p : unitUniformMeasure.real (S ⁻¹' Set.Iic t ∩ Set.Ioo (0 : ℝ) 1) < p :=
    (hvol.trans_eq hdiff_vol).trans_lt (sub_lt_self p hδ_pos)
  exact hlt_p.not_ge ht

end Helpers

/-! ### 2. Valid MBBRM Upper Bounds (`mbbrm_exp_upperBounds`) -/

section UpperBounds

/-- **Example 3.3 (exact unconstrained and factor-constrained upper bounds)**:
for exponential $\mathrm{MBBRM}$ risks $X_i = \min(Y, Z_i)$ with independent
$Y \sim \mathrm{Exp}(r_0)$ and $Z_i \sim \mathrm{Exp}(r)$, both the unconstrained upper bound
$M_j^{\mathrm{cont}}(p)$ and the factor-constrained upper bound $M_j^{f,\mathrm{cont}}(p)$ equal
$(1 - \ln(1 - p)) / (r_0 + r)$ and are attained by the comonotone vector $Z_i = Z$. -/
theorem mbbrm_exp_upperBounds {d : ℕ} (j : Fin d) {r₀ r p : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let PY := expMeasure r₀
    let PZ := expMeasure r
    let P := PY.prod PZ
    let X : Fin d → ℝ × ℝ → ℝ := fun i yz ↦ mbbrmRisk id (fun _ z ↦ z) i yz.1 yz.2
    let H : Fin d → Measure (ℝ × ℝ) :=
      fun _ ↦ (PY.prod PZ).map (fun yz ↦ (min yz.1 yz.2, yz.1))
    let F : Fin d → Measure ℝ := fun _ ↦ expMeasure (r₀ + r)
    unconstrainedContUpperBound F j p = (1 - Real.log (1 - p)) / (r₀ + r) ∧
    (∀ i, (H i).fst = F i) ∧
    cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p ∧
    mesRisk P p (X j) (aggRisk X) = (1 - Real.log (1 - p)) / (r₀ + r) ∧
    mesRisk P p (X j) (aggRisk X) ∈ factorContMesSet H j p ∧
    factorContUpperBound H j p = (1 - Real.log (1 - p)) / (r₀ + r) := by
  intro PY PZ P X H F
  have hd : 0 < d := Fin.pos j
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hr_sum : 0 < r₀ + r := add_pos hr₀ hr
  have _ : IsProbabilityMeasure PY := isProbabilityMeasure_expMeasure hr₀
  have _ : IsProbabilityMeasure PZ := isProbabilityMeasure_expMeasure hr
  have _ : IsProbabilityMeasure (expMeasure (r₀ + r)) := isProbabilityMeasure_expMeasure hr_sum
  have hInt_F : Integrable id (expMeasure (r₀ + r)) :=
    (TauCeti.Probability.memLp_id_expMeasure hr_sum).integrable one_le_two
  have hcont_F : Continuous (cdf (expMeasure (r₀ + r))) :=
    continuous_cdf_of_nullSingletonClass _
  have hunc : unconstrainedContUpperBound F j p = (1 - Real.log (1 - p)) / (r₀ + r) := by
    rw [unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf F j hp hInt_F (fun _ ↦ hcont_F)]
    have hq_es : (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u =
        esRisk (expMeasure (r₀ + r)) p id := by
      dsimp only [F]; rw [esRisk_apply, Measure.map_id]
    rw [hq_es, esRisk_expMeasure hr_sum hp]
  have hX_eq : ∀ i : Fin d, X i = fun yz : ℝ × ℝ ↦ min yz.1 yz.2 := fun i ↦ by
    ext yz; exact mbbrmRisk_apply id (fun _ z ↦ z) i yz.1 yz.2
  have hX_m : ∀ i : Fin d, Measurable (X i) := fun i ↦ by
    rw [hX_eq i]; exact measurable_fst.min measurable_snd
  have hX_map : ∀ i : Fin d, P.map (X i) = F i := fun i ↦ by
    rw [hX_eq i]; exact mbbrm_expMeasure_law hr₀ hr
  have hH_fst : ∀ i : Fin d, (H i).fst = F i := fun i ↦ by
    change (P.map (fun yz : ℝ × ℝ ↦ (min yz.1 yz.2, yz.1))).fst = F i
    rw [fst_map_prodMk P (measurable_fst.min measurable_snd) measurable_fst]
    exact mbbrm_expMeasure_law hr₀ hr
  have hS_eq : aggRisk X = (fun x : ℝ ↦ (d : ℝ) * x) ∘ X j := by
    ext yz
    simp only [aggRisk_apply, Function.comp_apply, hX_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hS_law : P.map (aggRisk X) = expMeasure ((r₀ + r) / (d : ℝ)) := by
    have hmul_m : Measurable (fun x : ℝ ↦ (d : ℝ) * x) := by fun_prop
    rw [hS_eq, ← Measure.map_map hmul_m (hX_m j), hX_map j]
    dsimp only [F]
    simpa using TauCeti.Probability.expMeasure_map_const_mul (r := r₀ + r) hd_pos
  have hnull_S : NullSingletonClass (P.map (aggRisk X)) := by
    rw [hS_law]; exact inferInstance
  have hcdf_S : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p := by
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hvar_S : varRisk P p (aggRisk X) = (d : ℝ) * varRisk P p (X j) := by
    have h1 : varRisk P p (aggRisk X) = -Real.log (1 - p) / ((r₀ + r) / (d : ℝ)) := by
      rw [varRisk_apply, hS_law, ← Measure.map_id (μ := expMeasure ((r₀ + r) / (d : ℝ))),
        ← varRisk_apply, varRisk_expMeasure (div_pos hr_sum hd_pos) hp]
    have h2 : varRisk P p (X j) = -Real.log (1 - p) / (r₀ + r) := by
      rw [varRisk_apply, hX_map j]
      dsimp only [F]
      rw [← Measure.map_id (μ := expMeasure (r₀ + r)), ← varRisk_apply,
        varRisk_expMeasure hr_sum hp]
    rw [h1, h2]
    field_simp [hr_sum.ne', hd_pos.ne']
  have htail : aggRisk X ⁻¹' Set.Ioi (rvValueAtRisk P p (aggRisk X)) =
      X j ⁻¹' Set.Ioi (rvValueAtRisk P p (X j)) := by
    have hvar' : rvValueAtRisk P p (aggRisk X) = (d : ℝ) * rvValueAtRisk P p (X j) := by
      simp only [← varRisk_def, hvar_S]
    ext yz
    simp only [Set.mem_preimage, Set.mem_Ioi, hvar']
    rw [hS_eq, Function.comp_apply]
    exact mul_lt_mul_iff_right₀ hd_pos
  have hXj_int : Integrable (X j) P := integrable_of_map_eq_id (hX_m j) (hX_map j) hInt_F
  have hcdf_Xj : cdf (P.map (X j)) (rvValueAtRisk P p (X j)) = p := by
    rw [← varRisk_def, varRisk_apply, hX_map j]
    dsimp only [F]
    have hq : (expMeasure (r₀ + r)).quantile p = rvValueAtRisk (expMeasure (r₀ + r)) p id := by
      rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.map_id]
    have hcdf_id := cdf_rvValueAtRisk_eq_of_continuous_cdf (P := expMeasure (r₀ + r)) (X := id)
      (by rw [Measure.map_id]; exact hcont_F) hp
    rwa [Measure.map_id, ← hq] at hcdf_id
  have hmes_eq : mesRisk P p (X j) (aggRisk X) = (1 - Real.log (1 - p)) / (r₀ + r) := by
    rw [mesRisk_apply, htail, ← mesRisk_apply, mesRisk_def,
      marginalExpectedShortfall_self_eq_rvExpectedShortfall hXj_int hp hcdf_Xj,
      ← esRisk_def, esRisk_apply, hX_map j]
    have hq_es : (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u =
        esRisk (expMeasure (r₀ + r)) p id := by
      dsimp only [F]; rw [esRisk_apply, Measure.map_id]
    rw [hq_es, esRisk_expMeasure hr_sum hp]
  have hH_law : ∀ i : Fin d, P.map (fun yz ↦ (X i yz, yz.1)) = H i := fun i ↦ by
    have hfun : (fun yz : ℝ × ℝ ↦ (X i yz, yz.1)) = fun yz ↦ (min yz.1 yz.2, yz.1) :=
      funext fun yz ↦ by rw [hX_eq i]
    rw [hfun]
  have hmem : mesRisk P p (X j) (aggRisk X) ∈ factorContMesSet H j p :=
    mem_factorContMesSet_iff.mpr
      ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, Prod.fst, hX_m, measurable_fst, hH_law,
        by simpa [varRisk_def] using hcdf_S, by rw [mesRisk_def]⟩
  have hInt_Hj : Integrable id (H j).fst := by rw [hH_fst j]; exact hInt_F
  have hfac_le : factorContUpperBound H j p ≤ (1 - Real.log (1 - p)) / (r₀ + r) := by
    have h1 := factorContUpperBound_le_unconstrainedContUpperBound H j hp hInt_Hj ⟨_, hmem⟩
    have hfun : (fun i : Fin d ↦ (H i).fst) = F := funext hH_fst
    rwa [hfun, hunc] at h1
  have hle_fac : (1 - Real.log (1 - p)) / (r₀ + r) ≤ factorContUpperBound H j p := by
    rw [← hmes_eq]
    exact le_csSup (factorContMesSet_bddAbove H j hp hInt_Hj) hmem
  exact ⟨hunc, hH_fst, hcdf_S, hmes_eq, hmem, le_antisymm hfac_le hle_fac⟩

end UpperBounds

/-! ### 3. Paper's Antimonotone Formulas in Example 3.3 -/

section PaperAntimonotone

/-- **Example 3.3 (paper's unconstrained antimonotone formula)**: for `r₀, r > 0` and
`p ∈ (0, 1)`, the antimonotone coupling `X₀(u) = -log (1 - u) / (r₀ + r)`,
`X₁(u) = -log u / (r₀ + r)` gives `VaR_p(S) = -log (a * (1 - a)) / (r₀ + r)` with
`a = (1 - p) / 2`, `F_S(VaR_p(S)) = p`, and closed-form
`MES_p(X₀, S) = (1 - p)⁻¹ * (1 - p + (1 - a) * log (1 - a) - a * log a) / (r₀ + r)`. -/
theorem example33_paper_unconstrained_antimonotone_eq {r₀ r p : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let X : Fin 2 → ℝ → ℝ :=
      ![fun u ↦ -Real.log (1 - u) / (r₀ + r), fun u ↦ -Real.log u / (r₀ + r)]
    let S : ℝ → ℝ := fun u ↦ -Real.log (u * (1 - u)) / (r₀ + r)
    let a : ℝ := (1 - p) / 2
    (∀ i, unitUniformMeasure.map (X i) = expMeasure (r₀ + r)) ∧
    (∀ᵐ u ∂unitUniformMeasure, aggRisk X u = S u) ∧
    varRisk unitUniformMeasure p S = -Real.log (a * (1 - a)) / (r₀ + r) ∧
    cdf (unitUniformMeasure.map S) (varRisk unitUniformMeasure p S) = p ∧
    mesRisk unitUniformMeasure p (X 0) S =
      (1 - p)⁻¹ * (1 - p + (1 - a) * Real.log (1 - a) - a * Real.log a) / (r₀ + r) ∧
    mesRisk unitUniformMeasure p (X 0) (aggRisk X) = mesRisk unitUniformMeasure p (X 0) S ∧
    mesRisk unitUniformMeasure p (X 0) (aggRisk X) ∈
      unconstrainedContMesSet (fun _ : Fin 2 ↦ expMeasure (r₀ + r)) 0 p := by
  intro X S a
  have hr_sum : 0 < r₀ + r := add_pos hr₀ hr
  have _ : IsProbabilityMeasure (expMeasure (r₀ + r)) := isProbabilityMeasure_expMeasure hr_sum
  have ha_pos : 0 < a := div_pos (sub_pos.mpr hp.2) zero_lt_two
  have ha_lt_12 : a < 1 / 2 := by dsimp only [a]; linarith [hp.1]
  have ha1_pos : 0 < 1 - a := by linarith
  have ha1_lt : 1 - a < 1 := by linarith
  have ha_lt : a < 1 - a := by linarith
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · exact (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const _
    · exact (Real.measurable_log.comp measurable_id).neg.div_const _
  have hS_m : Measurable S :=
    (Real.measurable_log.comp
      (measurable_id.mul (measurable_const.sub measurable_id))).neg.div_const (r₀ + r)
  have hX_map : ∀ i : Fin 2, unitUniformMeasure.map (X i) = expMeasure (r₀ + r) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · exact unitUniform_map_neg_log_div hr_sum
    · exact unitUniform_map_neg_log_self_div hr_sum
  have hae_agg : ∀ᵐ u ∂unitUniformMeasure, aggRisk X u = S u := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    simp only [aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one, S]
    rw [Real.log_mul hu.1.ne' (sub_pos.mpr hu.2).ne']
    ring
  set v : ℝ := -Real.log (a * (1 - a)) / (r₀ + r)
  have hpre_v : S ⁻¹' Set.Iic v ∩ Set.Ioo (0 : ℝ) 1 = Set.Icc a (1 - a) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Icc, S,
      v]
    constructor
    · rintro ⟨hle, hu⟩
      have h1 : Real.log (a * (1 - a)) ≤ Real.log (u * (1 - u)) := by
        have hmul := mul_le_mul_of_nonneg_left hle hr_sum.le
        field_simp [hr_sum.ne'] at hmul
        linarith
      have h2 : a * (1 - a) ≤ u * (1 - u) :=
        (Real.log_le_log_iff (mul_pos ha_pos ha1_pos) (mul_pos hu.1 (sub_pos.mpr hu.2))).mp h1
      have hfac : 0 ≤ (u - a) * (1 - a - u) := by linarith
      rcases mul_nonneg_iff.mp hfac with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · intro ⟨h1, h2⟩
      have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_pos.trans_le h1, h2.trans_lt ha1_lt⟩
      refine ⟨?_, hu⟩
      have hfac : 0 ≤ (u - a) * (1 - a - u) := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)
      have hle : a * (1 - a) ≤ u * (1 - u) := by linarith
      have hlog : Real.log (a * (1 - a)) ≤ Real.log (u * (1 - u)) :=
        Real.log_le_log (mul_pos ha_pos ha1_pos) hle
      exact div_le_div_of_nonneg_right (neg_le_neg hlog) hr_sum.le
  have hcont_S : ContinuousAt S a := by
    have hmul_ne : a * (1 - a) ≠ 0 := (mul_pos ha_pos ha1_pos).ne'
    have hm1 : ContinuousAt (fun u : ℝ ↦ u * (1 - u)) a :=
      continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
    exact ((Real.continuousAt_log hmul_ne).comp (f := fun u : ℝ ↦ u * (1 - u)) hm1).neg.div_const
      (r₀ + r)
  have ⟨hcdf_v, hvar⟩ := unitUniform_varRisk_eq_of_Icc hS_m hp ha_pos ha_lt ha1_lt
    (half_pos (sub_pos.mpr ha_lt)) (by linarith) hpre_v (by dsimp only [a]; ring) hcont_S rfl
    (fun _ _ ↦ rfl)
  have hcdf_var : cdf (unitUniformMeasure.map S) (varRisk unitUniformMeasure p S) = p := by
    rw [hvar, hcdf_v]
  have hpre_tail : (S ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure p S) : Set ℝ) =ᵐ[
      unitUniformMeasure] (Set.Ioo 0 a ∪ Set.Ioo (1 - a) 1) := by
    rw [← varRisk_def, hvar]
    exact unitUniform_Ioi_ae_eq_of_Icc hpre_v
  have hreal_tail : unitUniformMeasure.real (Set.Ioo 0 a ∪ Set.Ioo (1 - a) 1) = 1 - p := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) a) (Set.Ioo (1 - a) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [measureReal_union hdisj measurableSet_Ioo,
      unitUniform_real_Ioo le_rfl ha_pos.le (ha_lt.le.trans ha1_lt.le),
      unitUniform_real_Ioo ha1_pos.le ha1_lt.le le_rfl]
    dsimp only [a]; ring
  have hmes_eq : mesRisk unitUniformMeasure p (X 0) S =
      (1 - p)⁻¹ * (1 - p + (1 - a) * Real.log (1 - a) - a * Real.log a) / (r₀ + r) := by
    rw [mesRisk_apply, cond_congr_ae hpre_tail, integral_cond_eq_inv_mul_setIntegral, hreal_tail]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) a) (Set.Ioo (1 - a) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    have hIoo_sub : Set.Ioo (0 : ℝ) a ∪ Set.Ioo (1 - a) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.union_subset (Set.Ioo_subset_Ioo le_rfl (ha_lt.le.trans ha1_lt.le))
        (Set.Ioo_subset_Ioo ha1_pos.le le_rfl)
    have h_int_X0 : Integrable (X 0) unitUniformMeasure :=
      integrable_of_map_eq_id (hX_m 0) (hX_map 0)
        ((TauCeti.Probability.memLp_id_expMeasure hr_sum).integrable one_le_two)
    have h_int_u1 : IntegrableOn (fun u ↦ -Real.log (1 - u) / (r₀ + r)) (Set.Ioo 0 a) :=
      integrableOn_volume_Ioo_of_unitUniform le_rfl (ha_lt.le.trans ha1_lt.le) h_int_X0
    have h_int_u2 : IntegrableOn (fun u ↦ -Real.log (1 - u) / (r₀ + r)) (Set.Ioo (1 - a) 1) :=
      integrableOn_volume_Ioo_of_unitUniform ha1_pos.le le_rfl h_int_X0
    rw [unitUniformMeasure_eq_Ioo, Measure.restrict_restrict
        (measurableSet_Ioo.union measurableSet_Ioo), Set.inter_eq_left.mpr hIoo_sub]
    change (1 - p)⁻¹ *
      ∫ u in Set.Ioo 0 a ∪ Set.Ioo (1 - a) 1, -Real.log (1 - u) / (r₀ + r) = _
    rw [setIntegral_union hdisj measurableSet_Ioo h_int_u1 h_int_u2]
    simp only [div_eq_mul_inv, integral_mul_const]
    rw [integral_neg_log_one_sub_Ioo ha_pos.le, integral_neg_log_one_sub_Ioo ha1_lt.le,
      sub_sub_cancel]
    simp only [sub_zero, sub_self, mul_zero, zero_mul, Real.log_one]
    have hp2a : 1 - p = 2 * a := by dsimp only [a]; ring
    rw [hp2a]
    ring
  have hmes_agg : mesRisk unitUniformMeasure p (X 0) (aggRisk X) =
      mesRisk unitUniformMeasure p (X 0) S := by
    simp only [mesRisk_def]
    exact marginalExpectedShortfall_congr_ae Filter.EventuallyEq.rfl hae_agg
  have hmem : mesRisk unitUniformMeasure p (X 0) (aggRisk X) ∈
      unconstrainedContMesSet (fun _ : Fin 2 ↦ expMeasure (r₀ + r)) 0 p := by
    have hcdf_agg : cdf (unitUniformMeasure.map (aggRisk X))
        (varRisk unitUniformMeasure p (aggRisk X)) = p := by
      have hmap_eq : unitUniformMeasure.map (aggRisk X) = unitUniformMeasure.map S :=
        Measure.map_congr hae_agg
      rw [varRisk_apply, hmap_eq, ← varRisk_apply, hcdf_var]
    have h := mem_unconstrainedContMesSet_of_law hX_m 0 hcdf_agg
    rwa [show (fun i : Fin 2 ↦ unitUniformMeasure.map (X i)) = fun _ ↦ expMeasure (r₀ + r) from
      funext hX_map] at h
  exact ⟨hX_map, hae_agg, hvar, hcdf_var, hmes_eq, hmes_agg, hmem⟩

/-- **Example 3.3 (paper's conditionally antimonotone MBBRM formula)**:
for `r₀, r > 0` and `p ∈ (0, 1)`, taking `Y(u₁) = -log (1 - u₁) / r₀`,
`Z₀(u) = -log (1 - u) / r`, `Z₁(u) = -log u / r` on `unitUniformMeasure.prod unitUniformMeasure`
realizes `(X_i, Y) ~ H_i` with `NullSingletonClass (P.map S)` and `F_S(VaR_p(S)) = p`, so its
MES lies in `factorContMesSet H 0 p`. -/
theorem example33_paper_condAntimonotone_eq {r₀ r p : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := unitUniformMeasure.prod unitUniformMeasure
    let Y : ℝ → ℝ := fun u₁ ↦ -Real.log (1 - u₁) / r₀
    let Z : Fin 2 → ℝ → ℝ := ![fun u ↦ -Real.log (1 - u) / r, fun u ↦ -Real.log u / r]
    let X : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ mbbrmRisk Y Z i ω.1 ω.2
    let H : Fin 2 → Measure (ℝ × ℝ) :=
      fun _ ↦ ((expMeasure r₀).prod (expMeasure r)).map (fun yz ↦ (min yz.1 yz.2, yz.1))
    (∀ i, P.map (fun ω ↦ (X i ω, Y ω.1)) = H i) ∧
    NullSingletonClass (P.map (aggRisk X)) ∧
    cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p ∧
    mesRisk P p (X 0) (aggRisk X) ∈ factorContMesSet H 0 p := by
  intro P Y Z X H
  have hY_m : Measurable Y :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const r₀
  have hZ_m : ∀ i : Fin 2, Measurable (Z i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · exact (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const r
    · exact (Real.measurable_log.comp measurable_id).neg.div_const r
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦
    (hY_m.comp measurable_fst).min ((hZ_m i).comp measurable_snd)
  have hY_map : unitUniformMeasure.map Y = expMeasure r₀ := unitUniform_map_neg_log_div hr₀
  have hZ_map : ∀ i : Fin 2, unitUniformMeasure.map (Z i) = expMeasure r := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · exact unitUniform_map_neg_log_div hr
    · exact unitUniform_map_neg_log_self_div hr
  have hH_eq : ∀ i : Fin 2, P.map (fun ω ↦ (X i ω, Y ω.1)) = H i := fun i ↦ by
    have hprod_map : P.map (Prod.map Y (Z i)) = (expMeasure r₀).prod (expMeasure r) := by
      rw [← Measure.map_prod_map unitUniformMeasure unitUniformMeasure hY_m (hZ_m i),
        hY_map, hZ_map i]
    have hcomp : (fun ω : ℝ × ℝ ↦ (X i ω, Y ω.1)) =
        (fun yz : ℝ × ℝ ↦ (min yz.1 yz.2, yz.1)) ∘ Prod.map Y (Z i) := by
      ext ω <;> simp [X, mbbrmRisk_apply]
    rw [hcomp, ← Measure.map_map ((measurable_fst.min measurable_snd).prodMk measurable_fst)
      (hY_m.prodMap (hZ_m i)), hprod_map]
  have hquad : ∀ s : ℝ,
      unitUniformMeasure {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ Z 0 u + Z 1 u = s} = 0 := fun s ↦ by
    have heq : {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ Z 0 u + Z 1 u = s} ⊆
        {u : ℝ | u ^ 2 + (-1) * u = -Real.exp (-(r * s))} := by
      intro u ⟨hu, hsum⟩
      simp only [Set.mem_ofPred_eq, Z, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum ⊢
      have hlog : Real.log (u * (1 - u)) = -(r * s) := by
        rw [Real.log_mul hu.1.ne' (sub_pos.mpr hu.2).ne']
        have hmul := congrArg (fun x ↦ -r * x) hsum
        field_simp [hr.ne'] at hmul
        linarith
      have hexp := congrArg Real.exp hlog
      rw [Real.exp_log (mul_pos hu.1 (sub_pos.mpr hu.2))] at hexp
      linarith
    exact measure_mono_null heq (unitUniform_quadratic_eq_null _ _)
  have hnull : NullSingletonClass (P.map (aggRisk X)) := by
    have hX_eq : X = fun i ω ↦ mbbrmRisk Y ![Z 0, Z 1] i ω.1 ω.2 := by
      ext i ω; fin_cases i <;> rfl
    rw [hX_eq]
    exact prod_unitUniform_nullSingleton_of_piecewise_quad hr₀ (hZ_m 0) (hZ_m 1) hquad
  have hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p := by
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hmem : mesRisk P p (X 0) (aggRisk X) ∈ factorContMesSet H 0 p :=
    mem_factorContMesSet_iff.mpr
      ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, fun ω ↦ Y ω.1, hX_m, hY_m.comp measurable_fst,
        hH_eq, by simpa [varRisk_def] using hcdf, by rw [mesRisk_def]⟩
  exact ⟨hH_eq, hnull, hcdf, hmem⟩

end PaperAntimonotone

end Papers.arxiv_2504_19953
