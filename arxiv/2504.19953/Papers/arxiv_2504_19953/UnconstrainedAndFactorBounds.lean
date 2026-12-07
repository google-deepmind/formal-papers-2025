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

public import Papers.arxiv_2504_19953.Defs
public import PaperLib.Probability.Copula.Wasserstein

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Unconstrained and Factor-Constrained MES Bounds

Formalization of Section 2 (`\label{no information}`, `\label{upper bound}`) and Appendix A
(`\label{stoch order proof}`) of `MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`),
covering product disintegration helpers, the five-term stochastic-dominance rearrangement chain,
unconstrained and factor-constrained feasible-set $\mathrm{MES}$ bounds, valid cross-bounds, and
unboundedness of the unrestricted feasible set.

## Main declarations

* `Papers.«arxiv-2504.19953».upper_bound_rearrangement_chain`,
  `Papers.«arxiv-2504.19953».mesRisk_le_esRisk_of_cdf_eq`,
  `Papers.«arxiv-2504.19953».mesRisk_antimonotone_le_unconstrainedContLowerBound`,
  `Papers.«arxiv-2504.19953».unconstrainedContUpperBound_le_mesRisk_comonotone`.
* `Papers.«arxiv-2504.19953».unconstrainedContMesSet_bddBelow`,
  `Papers.«arxiv-2504.19953».unconstrainedContMesSet_bddAbove`,
  `Papers.«arxiv-2504.19953».factorContMesSet_bddBelow`,
  `Papers.«arxiv-2504.19953».factorContMesSet_bddAbove`,
  `Papers.«arxiv-2504.19953».unconstrainedContLowerBound_le_factorContLowerBound`,
  `Papers.«arxiv-2504.19953».factorContLowerBound_le_mesRisk`,
  `Papers.«arxiv-2504.19953».mesRisk_le_factorContUpperBound`,
  `Papers.«arxiv-2504.19953».factorContUpperBound_le_unconstrainedContUpperBound`,
  `Papers.«arxiv-2504.19953».not_bddAbove_unconstrainedMesSet_gaussian`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Measurability, Product Disintegration, and Feasible-Set Helpers -/

section Helpers

/-- First-coordinate projection of the pushforward of a product pair `(X, Y)`. -/
lemma fst_map_prodMk {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) : (P.map (fun ω ↦ (X ω, Y ω))).fst = P.map X := by
  rw [Measure.fst, Measure.map_map measurable_fst (hX.prodMk hY)]; rfl

/-- Second-coordinate projection of the pushforward of a product pair `(X, Y)`. -/
lemma snd_map_prodMk {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) : (P.map (fun ω ↦ (X ω, Y ω))).snd = P.map Y := by
  rw [Measure.snd, Measure.map_map measurable_snd (hX.prodMk hY)]; rfl

/-- Integrability of a real random variable whose pushforward equals an `id`-integrable law.
-/
lemma integrable_of_map_eq_id {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {F : Measure ℝ} (hX : Measurable X) (hmap : P.map X = F)
    (hInt : Integrable id F) : Integrable X P := by
  simpa using (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp (hmap ▸ hInt)

private lemma factorMesSet_subset_unconstrainedMesSet {d : ℕ} (H : Fin d → Measure (ℝ × ℝ))
    (j : Fin d) (p : ℝ) : factorMesSet H j p ⊆ unconstrainedMesSet (fun i ↦ (H i).fst) j p := by
  rintro r ⟨Ω, mΩ, P, hP, X, Y, hX, hY, hH, hpos, rfl⟩
  exact ⟨Ω, mΩ, P, hP, X, hX,
    fun i ↦ (fst_map_prodMk P (hX i) hY).symm.trans (congrArg Measure.fst (hH i)), hpos, rfl⟩

private lemma factorContMesSet_subset_unconstrainedContMesSet {d : ℕ}
    (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) (p : ℝ) :
    factorContMesSet H j p ⊆ unconstrainedContMesSet (fun i ↦ (H i).fst) j p := by
  rintro r ⟨Ω, mΩ, P, hP, X, Y, hX, hY, hH, hcdf, rfl⟩
  exact ⟨Ω, mΩ, P, hP, X, hX,
    fun i ↦ (fst_map_prodMk P (hX i) hY).symm.trans (congrArg Measure.fst (hH i)), hcdf, rfl⟩

/-- Pushing `unitUniformMeasure` forward through `ν.quantile` recovers `ν`. -/
lemma map_unitUniform_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    unitUniformMeasure.map ν.quantile = ν :=
  unitUniformMeasure_eq_Ioo ▸ Measure.map_quantile_volume_Ioo ν

/-- Pushing `unitUniformMeasure` forward through `1 - ·` preserves `unitUniformMeasure`. -/
lemma map_unitUniform_one_sub :
    unitUniformMeasure.map (fun u : ℝ ↦ 1 - u) = unitUniformMeasure := by
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  rw [map_measureReal_apply (by fun_prop : Measurable fun u : ℝ ↦ 1 - u) measurableSet_Iic,
    measureReal_congr (by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u _
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, Set.mem_Iio, not_lt]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ :
      ((fun u : ℝ ↦ 1 - u) ⁻¹' Set.Iic x : Set ℝ) =ᵐ[unitUniformMeasure] (Set.Iio (1 - x))ᶜ),
    probReal_compl_eq_one_sub measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (1 - x))),
    measureReal_Iic_unitUniformMeasure, measureReal_Iic_unitUniformMeasure]
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total x 1 with hx1 | hx1 <;> grind

/-- Pushing `unitUniformMeasure` forward through `fun u ↦ ν.quantile (1 - u)` recovers `ν`.
-/
lemma map_unitUniform_quantile_one_sub (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    unitUniformMeasure.map (fun u : ℝ ↦ ν.quantile (1 - u)) = ν := by
  rw [show (fun u : ℝ ↦ ν.quantile (1 - u)) = ν.quantile ∘ (1 - ·) from rfl,
    ← Measure.map_map (Measure.measurable_quantile ν) (by fun_prop),
    map_unitUniform_one_sub, map_unitUniform_quantile ν]

/-- Real `unitUniformMeasure` measure of an open subinterval `Set.Ioo a b ⊆ [0, 1]`. -/
lemma unitUniform_real_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitUniformMeasure.real (Set.Ioo a b) = b - a := by
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ioo,
    show Set.Ioo a b ∩ Set.Icc (0 : ℝ) 1 = Set.Ioo a b from Set.ext fun u ↦
      ⟨And.left, fun h ↦ ⟨h, ha.trans h.1.le, h.2.le.trans hb⟩⟩,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma unitUniform_real_Icc_unit {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitUniformMeasure.real (Set.Icc a b) = max (b - a) 0 := by
  rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Icc,
    show Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b from Set.ext fun u ↦
      ⟨And.left, fun h ↦ ⟨h, ha.trans h.1, h.2.trans hb⟩⟩, Real.volume_Icc]
  rcases le_total a b with hab | hab
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab), max_eq_left (sub_nonneg.mpr hab)]
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hab), ENNReal.toReal_zero,
      max_eq_right (sub_nonpos.mpr hab)]

/-- Two measurable sets with `A ⊆ B` and equal finite real measure are `μ`-a.e. equal. -/
lemma ae_eq_of_subset_of_measureReal_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Set Ω}
    (hAB : A ⊆ B) (hAm : MeasurableSet A) (hA : μ.real A = μ.real B) : (A : Set Ω) =ᵐ[μ] B := by
  have hdiff_null : μ (B \ A) = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    (by rw [measureReal_sdiff hAB hAm, hA, sub_self])
  have hAB_null : μ (A \ B) = 0 := by rw [Set.sdiff_eq_empty.mpr hAB, measure_empty]
  exact ae_iff.mpr (measure_mono_null (fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, not_iff] at hω; tauto)
    (measure_union_null hAB_null hdiff_null))

/-- Conditional expectation over `P[|A]` written as `(P.real A)⁻¹ * ∫ ω in A, f ω ∂P`.
-/
lemma integral_cond_eq_inv_mul_setIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Set Ω) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(P[|A]) = (P.real A)⁻¹ * ∫ ω in A, f ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    measureReal_def]

/-- Integrability under `P[|A]` when `P A ≠ 0` and the integrand is `P`-integrable. -/
lemma integrable_cond_of_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Set Ω} (hA : P A ≠ 0) {X : Ω → ℝ} (hX : Integrable X P) : Integrable X (P[|A]) := by
  rw [ProbabilityTheory.cond]; exact hX.restrict.smul_measure (ENNReal.inv_ne_top.mpr hA)

/-- Tail event `{S > varRisk P p S}` has nonzero probability when
`cdf (P.map S) (varRisk P p S) = p`. -/
lemma pos_Ioi_varRisk_of_cdf_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Ω → ℝ} (hS : Measurable S)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcdf : cdf (P.map S) (varRisk P p S) = p) :
    P (S ⁻¹' Set.Ioi (varRisk P p S)) ≠ 0 := fun h0 ↦ by
  have h1 : P.real (S ⁻¹' Set.Ioi (varRisk P p S)) = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [← map_measureReal_apply hS measurableSet_Ioi,
    Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf] at h1
  linarith [hp.2]

/-- Normalized set integral over `Set.Ioo a b ⊆ [0, 1]` under `unitUniformMeasure`. -/
lemma unitUniform_inv_mul_setIntegral_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) (f : ℝ → ℝ) :
    (unitUniformMeasure.real (Set.Ioo a b))⁻¹ * ∫ u in Set.Ioo a b, f u ∂unitUniformMeasure =
      (b - a)⁻¹ * ∫ u in Set.Ioo a b, f u := by
  rw [unitUniform_real_Ioo ha hab hb, unitUniformMeasure_eq_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb)]

/-- Antimonotone quantile MES formula `(1 - p)⁻¹ * ∫ u in Ioo 0 (1 - p), νX.quantile u`. -/
lemma mesRisk_antimonotone_quantile_eq {νX νS : Measure ℝ} [IsProbabilityMeasure νS]
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hcdf : cdf νS (νS.quantile p) = p) :
    mesRisk unitUniformMeasure p νX.quantile (fun u ↦ νS.quantile (1 - u)) =
      (1 - p)⁻¹ * ∫ u in Set.Ioo 0 (1 - p), νX.quantile u := by
  set s := νS.quantile p; let Sa : ℝ → ℝ := fun u ↦ νS.quantile (1 - u)
  have hvar : rvValueAtRisk unitUniformMeasure p Sa = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniform_quantile_one_sub νS]
  have hpre : (Sa ⁻¹' Set.Ioi s : Set ℝ) =ᵐ[unitUniformMeasure] Set.Ioo 0 (1 - p) := by
    simpa [Sa, s, hcdf] using preimage_quantile_one_sub_Ioi_ae_eq_Ioo νS p
  rw [mesRisk_apply, hvar, cond_congr_ae hpre, integral_cond_eq_inv_mul_setIntegral,
    unitUniform_inv_mul_setIntegral_Ioo le_rfl (sub_nonneg.mpr hp.2.le) (sub_le_self 1 hp.1.le),
    sub_zero]

private lemma measurable_map_cond {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    (PZ : Measure ΩZ) [IsProbabilityMeasure PZ]
    (g : ΩY → ΩZ → ℝ) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun y ↦ PZ.map (g y)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun y ↦ (PZ.map (g y)) s) =
      fun y ↦ ∫⁻ z, Set.indicator s (fun _ ↦ (1 : ℝ≥0∞)) (Function.uncurry g (y, z)) ∂PZ := by
    ext y; have hgy : Measurable (g y) := hg.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hgy hs, ← lintegral_indicator_one (hs.preimage hgy)]; congr 1
  rw [heq]; exact ((measurable_const.indicator hs).comp hg).lintegral_prod_right'

private lemma measurable_quantile_family {α : Type*} [MeasurableSpace α]
    (μ : α → Measure ℝ) (hμ : Measurable μ) (hprob : ∀ a, IsProbabilityMeasure (μ a)) :
    Measurable (fun q : α × ℝ ↦ (μ q.1).quantile q.2) := by
  have hcdf_meas : ∀ r : ℝ, Measurable (fun a : α ↦ cdf (μ a) r) := fun r ↦ by
    simp only [cdf_eq_real, Measure.real]
    exact ((Measure.measurable_coe measurableSet_Iic).comp hμ).ennreal_toReal
  have hq1 : Measurable (fun a : α ↦ (μ a).quantile 1) := by
    refine measurable_of_Iic fun x ↦ ?_
    have hiff : ∀ a : α, (μ a).quantile 1 ≤ x ↔ (if x < 0 then 1 ≤ cdf (μ a) x
        else (∀ n : ℕ, cdf (μ a) (n : ℝ) < 1) ∨ 1 ≤ cdf (μ a) x) := fun a ↦ by
      let S : Set ℝ := {z | 1 ≤ cdf (μ a) z}
      have hq_eq : (μ a).quantile 1 = sInf S := by rw [Measure.quantile_def]
      have hle_of : 1 ≤ cdf (μ a) x → (μ a).quantile 1 ≤ x :=
        fun hx ↦ hq_eq ▸ csInf_le (Measure.bddBelow_setOf_le_cdf (μ a) zero_lt_one) hx
      have hof_le : (μ a).quantile 1 ≤ x → (S = ∅ ∧ 0 ≤ x) ∨ 1 ≤ cdf (μ a) x := fun hq ↦ by
        by_cases hS : S = ∅
        · exact Or.inl ⟨hS, by rw [hq_eq, hS, Real.sInf_empty] at hq; exact hq⟩
        · refine Or.inr (ge_of_tendsto (((cdf (μ a)).right_continuous x).mono_left
            (nhdsWithin_mono x Set.Ioi_subset_Ici_self)) ?_)
          filter_upwards [self_mem_nhdsWithin] with r (hr : x < r)
          obtain ⟨z, hz, hzr⟩ := exists_lt_of_csInf_lt (Set.nonempty_iff_ne_empty.mpr hS)
            ((hq_eq ▸ hq).trans_lt hr)
          exact hz.trans (monotone_cdf (μ a) hzr.le)
      have hS_empty : S = ∅ ↔ ∀ n : ℕ, cdf (μ a) (n : ℝ) < 1 := by
        refine ⟨fun h n ↦ ?_, fun h ↦ Set.eq_empty_of_forall_notMem fun z hz ↦ ?_⟩
        · by_contra hge; push Not at hge; have hm : (n : ℝ) ∈ S := hge; rw [h] at hm; exact hm
        · obtain ⟨n, hn⟩ := exists_nat_ge z; exact (hz.trans (monotone_cdf (μ a) hn)).not_gt (h n)
      split_ifs
      · exact ⟨fun hq ↦ (hof_le hq).elim (fun ⟨_, h0⟩ ↦ False.elim (by linarith)) id, hle_of⟩
      · refine ⟨fun hq ↦ (hof_le hq).elim (fun ⟨hS, _⟩ ↦ Or.inl (hS_empty.mp hS)) Or.inr, ?_⟩
        rintro (h | h); · rw [hq_eq, hS_empty.mpr h, Real.sInf_empty]; linarith
        · exact hle_of h
    rw [show (fun a : α ↦ (μ a).quantile 1) ⁻¹' Set.Iic x = if x < 0 then {a | 1 ≤ cdf (μ a) x}
        else (⋂ n : ℕ, {a | cdf (μ a) (n : ℝ) < 1}) ∪ {a | 1 ≤ cdf (μ a) x} from by
      ext a; simp only [Set.mem_preimage, Set.mem_Iic, hiff a]; split_ifs <;> simp]
    split_ifs
    · exact measurableSet_le measurable_const (hcdf_meas x)
    · exact (MeasurableSet.iInter fun n : ℕ ↦
        measurableSet_lt (hcdf_meas (n : ℝ)) measurable_const).union
        (measurableSet_le measurable_const (hcdf_meas x))
  refine measurable_of_Iic fun x ↦ ?_
  have hz : Measurable fun _ : α × ℝ ↦ (0 : ℝ) := measurable_const
  rw [show (fun q : α × ℝ ↦ (μ q.1).quantile q.2) ⁻¹' Set.Iic x =
      ({q : α × ℝ | q.2 ≤ 0 ∧ 0 ≤ x} ∪ {q : α × ℝ | 1 < q.2 ∧ 0 ≤ x}) ∪
      ({q : α × ℝ | q.2 = 1 ∧ (μ q.1).quantile 1 ≤ x} ∪
       {q : α × ℝ | q.2 ∈ Set.Ioo 0 1 ∧ q.2 ≤ cdf (μ q.1) x}) from by
    ext ⟨a, u⟩
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioo]
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [Measure.quantile_of_nonpos (μ a) hu0]
      exact ⟨fun hx ↦ Or.inl (Or.inl ⟨hu0, hx⟩),
        by rintro ((⟨_, hx⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨⟨_, _⟩, _⟩)) <;> first | exact hx | linarith⟩
    · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
      · rw [Measure.quantile_le_iff (μ a) hu0 hu1]
        exact ⟨fun hx ↦ Or.inr (Or.inr ⟨⟨hu0, hu1⟩, hx⟩),
          by rintro ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _⟩ | ⟨_, hx⟩)) <;> first | exact hx | linarith⟩
      · exact ⟨fun hx ↦ Or.inr (Or.inl ⟨rfl, hx⟩),
          by rintro ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, hx⟩ | ⟨⟨_, _⟩, _⟩)) <;> first | exact hx | linarith⟩
      · rw [Measure.quantile_of_one_lt (μ a) hu1]
        exact ⟨fun hx ↦ Or.inl (Or.inr ⟨hu1, hx⟩),
          by rintro ((⟨_, _⟩ | ⟨_, hx⟩) | (⟨_, _⟩ | ⟨⟨_, _⟩, _⟩)) <;> first | exact hx | linarith⟩]
  exact (((measurableSet_le measurable_snd measurable_const).inter
      (measurableSet_le hz measurable_const)).union
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le hz measurable_const))).union
    (((measurableSet_eq_fun measurable_snd measurable_const).inter
      (measurableSet_le (hq1.comp measurable_fst) measurable_const)).union
    ((measurableSet_Ioo.preimage measurable_snd).inter
      (measurableSet_le measurable_snd ((hcdf_meas x).comp measurable_fst))))

private lemma prod_prod_apply_fst_snd {ΩY ΩZ ΩU : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    [MeasurableSpace ΩU] (PY : Measure ΩY) (PZ : Measure ΩZ) (PU : Measure ΩU)
    [IsProbabilityMeasure PZ] [SFinite PU] {B : Set (ΩY × ΩU)} (hB : MeasurableSet B) :
    ((PY.prod PZ).prod PU) {ω : (ΩY × ΩZ) × ΩU | (ω.1.1, ω.2) ∈ B} =
      ∫⁻ y, PU {u | (y, u) ∈ B} ∂PY := by
  have hA : MeasurableSet {ω : (ΩY × ΩZ) × ΩU | (ω.1.1, ω.2) ∈ B} :=
    hB.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  rw [Measure.prod_apply hA, lintegral_prod _ (measurable_measure_prodMk_left hA).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  change ∫⁻ _z, PU {u | (y, u) ∈ B} ∂PZ = PU {u | (y, u) ∈ B}
  simp only [lintegral_const, measure_univ, mul_one]

private lemma prod_prod_apply_fst {ΩY ΩZ ΩU : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    [MeasurableSpace ΩU] (PY : Measure ΩY) (PZ : Measure ΩZ) (PU : Measure ΩU)
    [SFinite PZ] [IsProbabilityMeasure PU] {C : Set (ΩY × ΩZ)} (hC : MeasurableSet C) :
    ((PY.prod PZ).prod PU) {ω : (ΩY × ΩZ) × ΩU | ω.1 ∈ C} =
      ∫⁻ y, PZ {z | (y, z) ∈ C} ∂PY := by
  have hA : MeasurableSet {ω : (ΩY × ΩZ) × ΩU | ω.1 ∈ C} := hC.preimage measurable_fst
  rw [Measure.prod_apply hA, lintegral_prod _ (measurable_measure_prodMk_left hA).aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  have hC' : MeasurableSet {z | (y, z) ∈ C} := hC.preimage (measurable_const.prodMk measurable_id)
  rw [← lintegral_indicator_one hC']; refine lintegral_congr fun z ↦ ?_
  change PU {u | (y, z) ∈ C} = _; by_cases hyz : (y, z) ∈ C <;> simp [hyz]

private lemma map_condQuantile_comp_eq {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    (PY : Measure ΩY) (PZ : Measure ΩZ) [IsProbabilityMeasure PZ]
    (g : ΩY → ΩZ → ℝ) (hg : Measurable (Function.uncurry g))
    (τ : ℝ → ℝ) (hτ_m : Measurable τ) (hτ_map : unitUniformMeasure.map τ = unitUniformMeasure) :
    ((PY.prod PZ).prod unitUniformMeasure).map
        (fun ω : (ΩY × ΩZ) × ℝ ↦ (PZ.map (g ω.1.1)).quantile (τ ω.2)) =
      ((PY.prod PZ).prod unitUniformMeasure).map (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.1.1 ω.1.2) := by
  have hq_fam := measurable_quantile_family _ (measurable_map_cond PZ g hg) fun y ↦
    (Measure.isProbabilityMeasure_map_iff
      (hg.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  have hq_meas : Measurable (fun ω : (ΩY × ΩZ) × ℝ ↦ (PZ.map (g ω.1.1)).quantile (τ ω.2)) :=
    hq_fam.comp ((measurable_fst.comp measurable_fst).prodMk (hτ_m.comp measurable_snd))
  have hg_meas : Measurable (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.1.1 ω.1.2) := hg.comp measurable_fst
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hq_meas hs, Measure.map_apply hg_meas hs]
  have hB : MeasurableSet {q : ΩY × ℝ | (PZ.map (g q.1)).quantile (τ q.2) ∈ s} :=
    hs.preimage (hq_fam.comp (measurable_fst.prodMk (hτ_m.comp measurable_snd)))
  change ((PY.prod PZ).prod unitUniformMeasure)
      {ω : (ΩY × ΩZ) × ℝ | (ω.1.1, ω.2) ∈ {q : ΩY × ℝ | (PZ.map (g q.1)).quantile (τ q.2) ∈ s}} =
    ((PY.prod PZ).prod unitUniformMeasure)
      {ω : (ΩY × ΩZ) × ℝ | ω.1 ∈ {p : ΩY × ΩZ | g p.1 p.2 ∈ s}}
  rw [prod_prod_apply_fst_snd PY PZ unitUniformMeasure hB,
    show {p : ΩY × ΩZ | g p.1 p.2 ∈ s} = Function.uncurry g ⁻¹' s from rfl,
    prod_prod_apply_fst PY PZ unitUniformMeasure (hs.preimage hg)]
  refine lintegral_congr fun y ↦ ?_
  have hgy : Measurable (g y) := hg.comp (measurable_const.prodMk measurable_id)
  have hq_comp : Measurable (fun u : ℝ ↦ (PZ.map (g y)).quantile (τ u)) :=
    (Measure.measurable_quantile _).comp hτ_m
  have h1 : unitUniformMeasure {u | (y, u) ∈ {q : ΩY × ℝ | (PZ.map (g q.1)).quantile (τ q.2) ∈ s}} =
      (unitUniformMeasure.map (fun u : ℝ ↦ (PZ.map (g y)).quantile (τ u))) s := by
    rw [Measure.map_apply hq_comp hs]; rfl
  have hcomp : (fun u : ℝ ↦ (PZ.map (g y)).quantile (τ u)) = (PZ.map (g y)).quantile ∘ τ := rfl
  rw [h1, hcomp, ← Measure.map_map (Measure.measurable_quantile _) hτ_m, hτ_map,
    map_unitUniform_quantile (PZ.map (g y)), Measure.map_apply hgy hs]; rfl

/-- Integrability transfers across equal pushforward laws `P.map Y = P.map X`. -/
lemma integrable_of_map_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X P) (hYm : Measurable Y) (hmap : P.map Y = P.map X) :
    Integrable Y P :=
  integrable_of_map_eq_id hYm hmap
    ((integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX)

/-- Stochastic-dominance comparison of `mesRisk` from joint-CDF domination at
`varRisk P p S₁`. -/
lemma mesRisk_le_of_joint_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X₁ S₁ X₂ S₂ : Ω → ℝ}
    (hX₁m : Measurable X₁) (hS₁m : Measurable S₁) (hX₂m : Measurable X₂) (hS₂m : Measurable S₂)
    (hX₁int : Integrable X₁ P) (hX₂int : Integrable X₂ P)
    (hmapX : P.map X₁ = P.map X₂) (hmapS : P.map S₁ = P.map S₂)
    (hpos : P (S₁ ⁻¹' Set.Ioi (varRisk P p S₁)) ≠ 0)
    (hjoint : ∀ t : ℝ, P.real {ω | X₁ ω ≤ t ∧ S₁ ω ≤ varRisk P p S₁} ≤
      P.real {ω | X₂ ω ≤ t ∧ S₂ ω ≤ varRisk P p S₁}) :
    mesRisk P p X₁ S₁ ≤ mesRisk P p X₂ S₂ := by
  set s := varRisk P p S₁
  have hs₁ : rvValueAtRisk P p S₁ = s := rfl
  have hs₂ : rvValueAtRisk P p S₂ = s := by
    rw [← varRisk_def, varRisk_apply, ← hmapS, ← varRisk_apply]
  have hpos₂ : P (S₂ ⁻¹' Set.Ioi s) ≠ 0 := by
    rwa [← Measure.map_apply hS₂m measurableSet_Ioi, ← hmapS,
      Measure.map_apply hS₁m measurableSet_Ioi]
  have hreal₁ : 0 < P.real (S₁ ⁻¹' Set.Ioi s) := ENNReal.toReal_pos hpos (measure_ne_top P _)
  have hreal_eq : P.real (S₂ ⁻¹' Set.Ioi s) = P.real (S₁ ⁻¹' Set.Ioi s) := by
    rw [← map_measureReal_apply hS₂m measurableSet_Ioi, ← hmapS,
      map_measureReal_apply hS₁m measurableSet_Ioi]
  have : IsProbabilityMeasure (P[| S₁ ⁻¹' Set.Ioi s]) := cond_isProbabilityMeasure hpos
  have : IsProbabilityMeasure (P[| S₂ ⁻¹' Set.Ioi s]) := cond_isProbabilityMeasure hpos₂
  rw [mesRisk_apply, mesRisk_apply, hs₁, hs₂]
  refine integral_le_of_cdf_le (integrable_cond_of_integrable hpos hX₁int)
    (integrable_cond_of_integrable hpos₂ hX₂int) fun t ↦ ?_
  rw [cdf_cond_Ioi_eq hX₂m hS₂m s (hreal_eq ▸ hreal₁) t,
    cdf_cond_Ioi_eq hX₁m hS₁m s hreal₁ t, hreal_eq, ← hmapX]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (hjoint t) (cdf (P.map X₁) t)) hreal₁.le

private lemma mesRisk_map_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Fin d → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (j : Fin d) (p : ℝ) :
    let Φ : Ω → (Fin d → ℝ) × ℝ := fun ω ↦ (fun i ↦ X i ω, Y ω)
    let P₀ : Measure ((Fin d → ℝ) × ℝ) := P.map Φ
    let X₀ : Fin d → (Fin d → ℝ) × ℝ → ℝ := fun i z ↦ z.1 i
    mesRisk P₀ p (X₀ j) (aggRisk X₀) = mesRisk P p (X j) (aggRisk X) := by
  intro Φ P₀ X₀
  have hΦ : Measurable Φ := (measurable_pi_iff.mpr hX).prodMk hY
  have hX₀ : ∀ i, Measurable (X₀ i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hS₀ : Measurable (aggRisk X₀) := measurable_aggRisk hX₀
  have hmapS : P₀.map (aggRisk X₀) = P.map (aggRisk X) := by rw [Measure.map_map hS₀ hΦ]; congr 1
  have hvar : rvValueAtRisk P₀ p (aggRisk X₀) = rvValueAtRisk P p (aggRisk X) := by
    rw [← varRisk_def, ← varRisk_def, varRisk_apply, varRisk_apply, hmapS]
  set s := rvValueAtRisk P p (aggRisk X)
  have hpre : Φ ⁻¹' (aggRisk X₀ ⁻¹' Set.Ioi s) = aggRisk X ⁻¹' Set.Ioi s := by
    ext ω; simp [aggRisk_apply, X₀, Φ]
  rw [mesRisk_apply, mesRisk_apply, hvar, integral_cond_eq_inv_mul_setIntegral,
    integral_cond_eq_inv_mul_setIntegral,
    show P₀.real (aggRisk X₀ ⁻¹' Set.Ioi s) = P.real (aggRisk X ⁻¹' Set.Ioi s) from by
      rw [map_measureReal_apply hΦ (measurableSet_Ioi.preimage hS₀), hpre]]
  congr 1; rw [setIntegral_map (measurableSet_Ioi.preimage hS₀) (hX₀ j).aestronglyMeasurable
    hΦ.aemeasurable, hpre]

private lemma factorLaw_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : Fin d → Ω → ℝ} {Y : Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : Measurable Y) (p : ℝ) :
    let Φ : Ω → (Fin d → ℝ) × ℝ := fun ω ↦ (fun i ↦ X i ω, Y ω)
    let X₀ : Fin d → (Fin d → ℝ) × ℝ → ℝ := fun i z ↦ z.1 i
    (∀ i, (P.map Φ).map (fun z ↦ (X₀ i z, z.2)) = P.map (fun ω ↦ (X i ω, Y ω))) ∧
    (P.map Φ).map (aggRisk X₀) = P.map (aggRisk X) ∧
    varRisk (P.map Φ) p (aggRisk X₀) = varRisk P p (aggRisk X) ∧
    ((P.map Φ) (aggRisk X₀ ⁻¹' Set.Ioi (varRisk (P.map Φ) p (aggRisk X₀))) ≠ 0 ↔
      P (aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X))) ≠ 0) := by
  intro Φ X₀
  have hΦ : Measurable Φ := (measurable_pi_iff.mpr hX).prodMk hY
  have hX₀ : ∀ i, Measurable (X₀ i) := fun i ↦ (measurable_pi_apply i).comp measurable_fst
  have hS₀ : Measurable (aggRisk X₀) := measurable_aggRisk hX₀
  have hmapS : (P.map Φ).map (aggRisk X₀) = P.map (aggRisk X) := by
    rw [Measure.map_map hS₀ hΦ]; congr 1
  have hvar : varRisk (P.map Φ) p (aggRisk X₀) = varRisk P p (aggRisk X) := by
    rw [varRisk_apply, varRisk_apply, hmapS]
  refine ⟨fun i ↦ ?_, hmapS, hvar, ?_⟩
  · rw [Measure.map_map ((hX₀ i).prodMk measurable_snd) hΦ]; rfl
  · rw [hvar, Measure.map_apply hΦ (measurableSet_Ioi.preimage hS₀),
      show Φ ⁻¹' (aggRisk X₀ ⁻¹' Set.Ioi (varRisk P p (aggRisk X))) =
        aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X)) from by ext ω; simp [aggRisk_apply, X₀, Φ]]

private lemma mem_factorContMesSet_of_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : Fin d → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (j : Fin d) {p : ℝ} (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p) :
    mesRisk P p (X j) (aggRisk X) ∈
      factorContMesSet (fun i ↦ P.map (fun ω ↦ (X i ω, Y ω))) j p := by
  let Φ : Ω → (Fin d → ℝ) × ℝ := fun ω ↦ (fun i ↦ X i ω, Y ω)
  have hP₀ : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_iff.mpr hX).prodMk hY).aemeasurable).mpr inferInstance
  obtain ⟨hH, hmapS, hvar, _⟩ := factorLaw_map hX hY p
  have hvar' : rvValueAtRisk (P.map Φ) p (aggRisk fun i z ↦ z.1 i) = varRisk P p (aggRisk X) := hvar
  refine ⟨(Fin d → ℝ) × ℝ, inferInstance, P.map Φ, hP₀, fun i z ↦ z.1 i, fun z ↦ z.2,
    fun i ↦ (measurable_pi_apply i).comp measurable_fst, measurable_snd,
    hH, by rwa [hmapS, hvar'], (mesRisk_map_coord hX hY j p).symm⟩

private lemma mem_factorMesSet_of_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : Fin d → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (j : Fin d) {p : ℝ} (hpos : P (aggRisk X ⁻¹' Set.Ioi (varRisk P p (aggRisk X))) ≠ 0) :
    mesRisk P p (X j) (aggRisk X) ∈
      factorMesSet (fun i ↦ P.map (fun ω ↦ (X i ω, Y ω))) j p := by
  let Φ : Ω → (Fin d → ℝ) × ℝ := fun ω ↦ (fun i ↦ X i ω, Y ω)
  have hP₀ : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_iff.mpr hX).prodMk hY).aemeasurable).mpr inferInstance
  obtain ⟨hH, _, _, hpos_iff⟩ := factorLaw_map hX hY p
  refine ⟨(Fin d → ℝ) × ℝ, inferInstance, P.map Φ, hP₀, fun i z ↦ z.1 i, fun z ↦ z.2,
    fun i ↦ (measurable_pi_apply i).comp measurable_fst, measurable_snd,
    hH, hpos_iff.mpr hpos, (mesRisk_map_coord hX hY j p).symm⟩

/-- Membership of realized `mesRisk` in `unconstrainedContMesSet` when aggregate VaR is
continuous. -/
lemma mem_unconstrainedContMesSet_of_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : Fin d → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (j : Fin d) {p : ℝ}
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p) :
    mesRisk P p (X j) (aggRisk X) ∈ unconstrainedContMesSet (fun i ↦ P.map (X i)) j p := by
  have h := factorContMesSet_subset_unconstrainedContMesSet
    (fun i ↦ P.map (fun ω ↦ (X i ω, (0 : ℝ)))) j p
    (mem_factorContMesSet_of_law hX measurable_const j hcdf)
  rwa [show (fun i ↦ (P.map (fun ω ↦ (X i ω, (0 : ℝ)))).fst) = fun i ↦ P.map (X i) from
    funext fun i ↦ fst_map_prodMk P (hX i) measurable_const] at h

end Helpers

/-! ### 2. Unconstrained and Factor-Constrained Risk Bounds -/

section UnconstrainedAndFactorBounds

/-- Product disintegration of the joint tail probability under `(PY.prod PZ).prod
unitUniformMeasure`. -/
lemma real_cond_joint_eq_integral {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    (PY : Measure ΩY) (PZ : Measure ΩZ) [IsProbabilityMeasure PY] [IsProbabilityMeasure PZ]
    {g₁ g₂ : ΩY → ΩZ → ℝ}
    (hg₁ : Measurable (Function.uncurry g₁)) (hg₂ : Measurable (Function.uncurry g₂)) (t s : ℝ) :
    ((PY.prod PZ).prod unitUniformMeasure).real
        {ω : (ΩY × ΩZ) × ℝ | g₁ ω.1.1 ω.1.2 ≤ t ∧ g₂ ω.1.1 ω.1.2 ≤ s} =
      ∫ y, PZ.real {z | g₁ y z ≤ t ∧ g₂ y z ≤ s} ∂PY := by
  have hC : MeasurableSet {p : ΩY × ΩZ | g₁ p.1 p.2 ≤ t ∧ g₂ p.1 p.2 ≤ s} :=
    (measurableSet_le hg₁ measurable_const).inter (measurableSet_le hg₂ measurable_const)
  have hint : Integrable (fun y : ΩY ↦ PZ.real {z | g₁ y z ≤ t ∧ g₂ y z ≤ s}) PY :=
    Integrable.of_bound (measurable_measure_prodMk_left hC).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all PY fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [measureReal_def]
  change (((PY.prod PZ).prod unitUniformMeasure)
      {ω : (ΩY × ΩZ) × ℝ | ω.1 ∈ {p : ΩY × ΩZ | g₁ p.1 p.2 ≤ t ∧ g₂ p.1 p.2 ≤ s}}).toReal = _
  rw [prod_prod_apply_fst PY PZ unitUniformMeasure hC,
    show (∫⁻ y, PZ {z | (y, z) ∈ {p : ΩY × ΩZ | g₁ p.1 p.2 ≤ t ∧ g₂ p.1 p.2 ≤ s}} ∂PY) =
      ENNReal.ofReal (∫ y, PZ.real {z | g₁ y z ≤ t ∧ g₂ y z ≤ s} ∂PY) from by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all PY fun _ ↦ measureReal_nonneg)]
      refine lintegral_congr fun y ↦ ?_; rw [ofReal_measureReal]; rfl]
  exact ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)

private lemma integrable_cdf_cond {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    (PY : Measure ΩY) (PZ : Measure ΩZ) [IsProbabilityMeasure PY] [IsProbabilityMeasure PZ]
    {g : ΩY → ΩZ → ℝ} (hg : Measurable (Function.uncurry g)) (t : ℝ) :
    Integrable (fun y : ΩY ↦ cdf (PZ.map (g y)) t) PY := by
  have hcm : Measurable (fun y : ΩY ↦ cdf (PZ.map (g y)) t) := by
    have heq : (fun y : ΩY ↦ cdf (PZ.map (g y)) t) = fun y ↦ (PZ {z | g y z ≤ t}).toReal := by
      ext y; have hgy : Measurable (g y) := hg.comp (measurable_const.prodMk measurable_id)
      rw [cdf_eq_real, map_measureReal_apply hgy measurableSet_Iic, measureReal_def]; rfl
    rw [heq]
    exact (measurable_measure_prodMk_left (measurableSet_le hg measurable_const)).ennreal_toReal
  exact Integrable.of_bound hcm.aestronglyMeasurable 1 (ae_of_all PY fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ t)]; exact cdf_le_one _ t)

private lemma integral_cdf_cond_eq {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    (PY : Measure ΩY) (PZ : Measure ΩZ) [IsProbabilityMeasure PY] [IsProbabilityMeasure PZ]
    {g : ΩY → ΩZ → ℝ} (hg : Measurable (Function.uncurry g)) (t : ℝ) :
    ∫ y, cdf (PZ.map (g y)) t ∂PY =
      cdf (((PY.prod PZ).prod unitUniformMeasure).map
        (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.1.1 ω.1.2)) t := by
  have hg_meas : Measurable (fun ω : (ΩY × ΩZ) × ℝ ↦ g ω.1.1 ω.1.2) := hg.comp measurable_fst
  rw [cdf_eq_real, map_measureReal_apply hg_meas measurableSet_Iic, measureReal_def]
  have hC : MeasurableSet {p : ΩY × ΩZ | g p.1 p.2 ≤ t} := measurableSet_le hg measurable_const
  change _ = (((PY.prod PZ).prod unitUniformMeasure)
    {ω : (ΩY × ΩZ) × ℝ | ω.1 ∈ {p : ΩY × ΩZ | g p.1 p.2 ≤ t}}).toReal
  rw [prod_prod_apply_fst PY PZ unitUniformMeasure hC,
    show (∫⁻ y, PZ {z | (y, z) ∈ {p : ΩY × ΩZ | g p.1 p.2 ≤ t}} ∂PY) =
      ENNReal.ofReal (∫ y, cdf (PZ.map (g y)) t ∂PY) from by
      rw [ofReal_integral_eq_lintegral_ofReal (integrable_cdf_cond PY PZ hg t)
        (ae_of_all PY fun _ ↦ cdf_nonneg _ t)]
      refine lintegral_congr fun y ↦ ?_
      have hgy : Measurable (g y) := hg.comp (measurable_const.prodMk measurable_id)
      rw [cdf_eq_real, map_measureReal_apply hgy measurableSet_Iic, ofReal_measureReal]; rfl]
  exact (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ cdf_nonneg _ t)).symm

private lemma real_joint_quantile_antimonotone (νX νS : Measure ℝ) (t s : ℝ) :
    unitUniformMeasure.real {u | νX.quantile u ≤ t ∧ νS.quantile (1 - u) ≤ s} =
      max (cdf νX t + cdf νS s - 1) 0 := by
  have hae : ({u | νX.quantile u ≤ t ∧ νS.quantile (1 - u) ≤ s} : Set ℝ) =ᵐ[unitUniformMeasure]
      Set.Icc (1 - cdf νS s) (cdf νX t) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩
    simp only [Set.mem_Icc]
    rw [Measure.quantile_le_iff νX hu.1 hu.2, Measure.quantile_le_iff νS hu'.1 hu'.2]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩⟩
  rw [measureReal_congr hae,
    unitUniform_real_Icc_unit (sub_nonneg.mpr (cdf_le_one νS s)) (cdf_le_one νX t)]
  congr 1; ring

private lemma real_joint_quantile_comonotone (νX νS : Measure ℝ) (t s : ℝ) :
    unitUniformMeasure.real {u | νX.quantile u ≤ t ∧ νS.quantile u ≤ s} =
      min (cdf νX t) (cdf νS s) := by
  have hae : ({u | νX.quantile u ≤ t ∧ νS.quantile u ≤ s} : Set ℝ) =ᵐ[unitUniformMeasure]
      Set.Iic (min (cdf νX t) (cdf νS s)) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
    simp only [Set.mem_Iic, le_min_iff]
    rw [Measure.quantile_le_iff νX hu.1 hu.2, Measure.quantile_le_iff νS hu.1 hu.2]
  rw [measureReal_congr hae,
    measureReal_Iic_unitUniformMeasure_of_mem_Icc
      ⟨le_min (cdf_nonneg νX t) (cdf_nonneg νS s), min_le_of_left_le (cdf_le_one νX t)⟩]

private lemma real_condQuantile_joint_eq {ΩY ΩZ : Type*} [MeasurableSpace ΩY]
    [MeasurableSpace ΩZ] (PY : Measure ΩY) (PZ : Measure ΩZ) [IsProbabilityMeasure PZ]
    {g₁ g₂ : ΩY → ΩZ → ℝ}
    (hg₁ : Measurable (Function.uncurry g₁)) (hg₂ : Measurable (Function.uncurry g₂))
    (τ : ℝ → ℝ) (hτ : Measurable τ) (t s : ℝ) (Φ : ΩY → ℝ)
    (hint : Integrable Φ PY) (hnn : ∀ y, 0 ≤ Φ y)
    (hΦ : ∀ y : ΩY, unitUniformMeasure.real
      {u | (PZ.map (g₁ y)).quantile u ≤ t ∧ (PZ.map (g₂ y)).quantile (τ u) ≤ s} = Φ y) :
    ((PY.prod PZ).prod unitUniformMeasure).real
        {ω : (ΩY × ΩZ) × ℝ |
          (PZ.map (g₁ ω.1.1)).quantile ω.2 ≤ t ∧
          (PZ.map (g₂ ω.1.1)).quantile (τ ω.2) ≤ s} =
      ∫ y, Φ y ∂PY := by
  have hprob₁ : ∀ y, IsProbabilityMeasure (PZ.map (g₁ y)) := fun y ↦
    (Measure.isProbabilityMeasure_map_iff
      (hg₁.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  have hprob₂ : ∀ y, IsProbabilityMeasure (PZ.map (g₂ y)) := fun y ↦
    (Measure.isProbabilityMeasure_map_iff
      (hg₂.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  have hB : MeasurableSet {q : ΩY × ℝ |
      (PZ.map (g₁ q.1)).quantile q.2 ≤ t ∧ (PZ.map (g₂ q.1)).quantile (τ q.2) ≤ s} :=
    (measurableSet_le (measurable_quantile_family _ (measurable_map_cond PZ g₁ hg₁) hprob₁)
      measurable_const).inter
      (measurableSet_le ((measurable_quantile_family _ (measurable_map_cond PZ g₂ hg₂) hprob₂).comp
        (measurable_fst.prodMk (hτ.comp measurable_snd))) measurable_const)
  rw [measureReal_def]
  change (((PY.prod PZ).prod unitUniformMeasure) {ω : (ΩY × ΩZ) × ℝ | (ω.1.1, ω.2) ∈
      {q : ΩY × ℝ | (PZ.map (g₁ q.1)).quantile q.2 ≤ t ∧
        (PZ.map (g₂ q.1)).quantile (τ q.2) ≤ s}}).toReal = _
  rw [prod_prod_apply_fst_snd PY PZ unitUniformMeasure hB,
    show (∫⁻ y, unitUniformMeasure {u | (y, u) ∈ {q : ΩY × ℝ |
        (PZ.map (g₁ q.1)).quantile q.2 ≤ t ∧
          (PZ.map (g₂ q.1)).quantile (τ q.2) ≤ s}} ∂PY) =
      ENNReal.ofReal (∫ y, Φ y ∂PY) from by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all PY hnn)]
      refine lintegral_congr fun y ↦ ?_; rw [← hΦ y, ofReal_measureReal]; rfl]
  exact ENNReal.toReal_ofReal (integral_nonneg hnn)

/-- Joint tail probability formula for `(condComonotoneCoord PZ f j, condAntimonotoneAgg PZ f)`. -/
lemma real_condQuantile_anti_eq {ΩY ΩZ : Type*} [MeasurableSpace ΩY]
    [MeasurableSpace ΩZ] (PY : Measure ΩY) (PZ : Measure ΩZ)
    [IsProbabilityMeasure PY] [IsProbabilityMeasure PZ]
    {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ) (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (j : Fin d) (t s : ℝ) :
    ((PY.prod PZ).prod unitUniformMeasure).real
        {ω | condComonotoneCoord PZ f j ω ≤ t ∧ condAntimonotoneAgg PZ f ω ≤ s} =
      ∫ y, max (cdf (PZ.map (f j y)) t + cdf (PZ.map (condAgg f y)) s - 1) 0 ∂PY := by
  have hca_m : Measurable (Function.uncurry (condAgg f)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hf i
  exact real_condQuantile_joint_eq PY PZ (hf j) hca_m (fun u ↦ 1 - u) (by fun_prop) t s _
    (((integrable_cdf_cond PY PZ (hf j) t).add (integrable_cdf_cond PY PZ hca_m s) |>.sub
      (integrable_const 1)).sup (integrable_const 0)) (fun _ ↦ le_max_right _ _)
    fun y ↦ real_joint_quantile_antimonotone (PZ.map (f j y)) (PZ.map (condAgg f y)) t s

/-- Measurability and marginal law preservation for conditional comonotone and antimonotone
couplings. -/
lemma condQuantile_meas_and_map {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    (PY : Measure ΩY) (PZ : Measure ΩZ) [IsProbabilityMeasure PZ]
    {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ) (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (j : Fin d) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
    Measurable (condComonotoneCoord PZ f j) ∧
    Measurable (condComonotoneAgg PZ f) ∧
    Measurable (condAntimonotoneAgg PZ f) ∧
    Pext.map (condComonotoneCoord PZ f j) = Pext.map (Xext j) ∧
    Pext.map (condComonotoneAgg PZ f) = Pext.map (aggRisk Xext) ∧
    Pext.map (condAntimonotoneAgg PZ f) = Pext.map (aggRisk Xext) := by
  have hca_m : Measurable (Function.uncurry (condAgg f)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hf i
  have hprob_j : ∀ y, IsProbabilityMeasure (PZ.map (f j y)) := fun y ↦
    (Measure.isProbabilityMeasure_map_iff
      ((hf j).comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  have hprob_S : ∀ y, IsProbabilityMeasure (PZ.map (condAgg f y)) := fun y ↦
    (Measure.isProbabilityMeasure_map_iff
      (hca_m.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [condComonotoneCoord_def]
    exact (measurable_quantile_family _ (measurable_map_cond PZ (f j) (hf j)) hprob_j).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  · rw [condComonotoneAgg_def]
    exact (measurable_quantile_family _ (measurable_map_cond PZ (condAgg f) hca_m) hprob_S).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  · rw [condAntimonotoneAgg_def]
    exact (measurable_quantile_family _ (measurable_map_cond PZ (condAgg f) hca_m) hprob_S).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_const.sub measurable_snd))
  · exact condComonotoneCoord_def PZ f j ▸
      map_condQuantile_comp_eq PY PZ (f j) (hf j) id measurable_id Measure.map_id
  · exact condComonotoneAgg_def PZ f ▸
      map_condQuantile_comp_eq PY PZ (condAgg f) hca_m id measurable_id Measure.map_id
  · exact condAntimonotoneAgg_def PZ f ▸
      map_condQuantile_comp_eq PY PZ (condAgg f) hca_m (fun u ↦ 1 - u) (by fun_prop)
        map_unitUniform_one_sub

/-- **rearrangement stochastic-dominance chain**:
for any factor-model tuple `X_i = f_i(Y, Z_i)` on `(ΩY × ΩZ) × ℝ` with independent uniform
source `U`, `MES_p(X_j^c, S^a) ≤ MES_p(X_{j|Y}^c, S_Y^a) ≤ MES_p(X_j, S) ≤
MES_p(X_{j|Y}^c, S_Y^c) ≤ MES_p(X_j^c, S^c)`. -/
theorem upper_bound_rearrangement_chain
    {ΩY ΩZ : Type*} [MeasurableSpace ΩY] [MeasurableSpace ΩZ]
    (PY : Measure ΩY) (PZ : Measure ΩZ) [IsProbabilityMeasure PY] [IsProbabilityMeasure PZ]
    {d : ℕ} (f : Fin d → ΩY → ΩZ → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (j : Fin d) {p : ℝ}
    (hInt : Integrable (fun ω : (ΩY × ΩZ) × ℝ ↦ f j ω.1.1 ω.1.2)
      ((PY.prod PZ).prod unitUniformMeasure))
    (hpos : ((PY.prod PZ).prod unitUniformMeasure)
      (aggRisk (fun i (ω : (ΩY × ΩZ) × ℝ) ↦ f i ω.1.1 ω.1.2) ⁻¹'
        Set.Ioi (varRisk ((PY.prod PZ).prod unitUniformMeasure) p
          (aggRisk (fun i (ω : (ΩY × ΩZ) × ℝ) ↦ f i ω.1.1 ω.1.2)))) ≠ 0) :
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ΩY × ΩZ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
    let Sext := aggRisk Xext
    let Uext : (ΩY × ΩZ) × ℝ → ℝ := fun ω ↦ ω.2
    mesRisk Pext p (comonotoneCoord Pext (Xext j) Uext) (antimonotoneAgg Pext Sext Uext) ≤
      mesRisk Pext p (condComonotoneCoord PZ f j) (condAntimonotoneAgg PZ f) ∧
    mesRisk Pext p (condComonotoneCoord PZ f j) (condAntimonotoneAgg PZ f) ≤
      mesRisk Pext p (Xext j) Sext ∧
    mesRisk Pext p (Xext j) Sext ≤
      mesRisk Pext p (condComonotoneCoord PZ f j) (condComonotoneAgg PZ f) ∧
    mesRisk Pext p (condComonotoneCoord PZ f j) (condComonotoneAgg PZ f) ≤
      mesRisk Pext p (comonotoneCoord Pext (Xext j) Uext) (comonotoneAgg Pext Sext Uext) := by
  intro Pext Xext Sext Uext
  have hXj_m : Measurable (Xext j) := (hf j).comp measurable_fst
  have hca_m : Measurable (Function.uncurry (condAgg f)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ hf i
  have hS_m : Measurable Sext := hca_m.comp measurable_fst
  have hU_m : Measurable Uext := measurable_snd
  obtain ⟨hYjc_m, hSYc_m, hSYa_m, hmap_Yjc, hmap_SYc, hmap_SYa⟩ :=
    condQuantile_meas_and_map PY PZ f hf j
  have hXc_m : Measurable (comonotoneCoord Pext (Xext j) Uext) := by
    rw [show comonotoneCoord Pext (Xext j) Uext = fun ω ↦ (Pext.map (Xext j)).quantile (Uext ω)
      from funext (comonotoneCoord_apply Pext (Xext j) Uext)]
    exact (Measure.measurable_quantile _).comp hU_m
  have hSc_m : Measurable (comonotoneAgg Pext Sext Uext) := by
    rw [comonotoneAgg_def]; exact (Measure.measurable_quantile _).comp hU_m
  have hSa_m : Measurable (antimonotoneAgg Pext Sext Uext) := by
    rw [antimonotoneAgg_def]; exact (Measure.measurable_quantile _).comp (measurable_const.sub hU_m)
  have hU_law : Pext.map Uext = unitUniformMeasure := by
    change ((PY.prod PZ).prod unitUniformMeasure).map Prod.snd = unitUniformMeasure; simp
  have : IsProbabilityMeasure (Pext.map (Xext j)) :=
    (Measure.isProbabilityMeasure_map_iff hXj_m.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Pext.map Sext) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have hmap_Xc : Pext.map (comonotoneCoord Pext (Xext j) Uext) = Pext.map (Xext j) := by
    rw [show comonotoneCoord Pext (Xext j) Uext = (Pext.map (Xext j)).quantile ∘ Uext
      from funext (comonotoneCoord_apply Pext (Xext j) Uext),
      ← Measure.map_map (Measure.measurable_quantile _) hU_m, hU_law, map_unitUniform_quantile]
  have hmap_Sc : Pext.map (comonotoneAgg Pext Sext Uext) = Pext.map Sext := by
    rw [comonotoneAgg_def, show (fun ω ↦ (Pext.map Sext).quantile (Uext ω)) =
      (Pext.map Sext).quantile ∘ Uext from rfl,
      ← Measure.map_map (Measure.measurable_quantile _) hU_m, hU_law, map_unitUniform_quantile]
  have hmap_Sa : Pext.map (antimonotoneAgg Pext Sext Uext) = Pext.map Sext := by
    have hq_sub : Measurable (fun u : ℝ ↦ (Pext.map Sext).quantile (1 - u)) :=
      (Measure.measurable_quantile _).comp (measurable_const.sub measurable_id)
    rw [antimonotoneAgg_def, show (fun ω ↦ (Pext.map Sext).quantile (1 - Uext ω)) =
      (fun u : ℝ ↦ (Pext.map Sext).quantile (1 - u)) ∘ Uext from rfl,
      ← Measure.map_map hq_sub hU_m, hU_law, map_unitUniform_quantile_one_sub]
  have hXc_int := integrable_of_map_eq hInt hXc_m hmap_Xc
  have hYjc_int := integrable_of_map_eq hInt hYjc_m hmap_Yjc
  set s := varRisk Pext p Sext
  have hpos_of : ∀ S' : (ΩY × ΩZ) × ℝ → ℝ, Measurable S' → Pext.map S' = Pext.map Sext →
      Pext (S' ⁻¹' Set.Ioi (varRisk Pext p S')) ≠ 0 := fun S' hS'm hmap' ↦ by
    have hvar : varRisk Pext p S' = s := by rw [varRisk_apply, hmap', ← varRisk_apply]
    rwa [hvar, ← Measure.map_apply hS'm measurableSet_Ioi, hmap',
      Measure.map_apply hS_m measurableSet_Ioi]
  have hreal_int : ∀ t : ℝ, Integrable (fun y : ΩY ↦
      PZ.real {z | f j y z ≤ t ∧ condAgg f y z ≤ s}) PY := fun t ↦
    Integrable.of_bound (measurable_measure_prodMk_left
      ((measurableSet_le (hf j) measurable_const).inter
        (measurableSet_le hca_m measurable_const))).ennreal_toReal.aestronglyMeasurable
      1 (ae_of_all PY fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hcdf_S_eq : (∫ y, cdf (PZ.map (condAgg f y)) s ∂PY) = cdf (Pext.map Sext) s :=
    integral_cdf_cond_eq PY PZ hca_m s
  have hcond_como : ∀ t : ℝ, Pext.real {ω | condComonotoneCoord PZ f j ω ≤ t ∧
      condComonotoneAgg PZ f ω ≤ s} =
      ∫ y, min (cdf (PZ.map (f j y)) t) (cdf (PZ.map (condAgg f y)) s) ∂PY := fun t ↦
    real_condQuantile_joint_eq PY PZ (hf j) hca_m id measurable_id t s _
      ((integrable_cdf_cond PY PZ (hf j) t).inf (integrable_cdf_cond PY PZ hca_m s))
      (fun _ ↦ le_min (cdf_nonneg _ t) (cdf_nonneg _ s))
      fun y ↦ real_joint_quantile_comonotone (PZ.map (f j y)) (PZ.map (condAgg f y)) t s
  have hpre_pair : ∀ (g : ℝ → ℝ) (t : ℝ), Measurable g →
      Pext.real {ω | comonotoneCoord Pext (Xext j) Uext ω ≤ t ∧ g (Uext ω) ≤ s} =
        unitUniformMeasure.real {u | (Pext.map (Xext j)).quantile u ≤ t ∧ g u ≤ s} := by
    intro g t hg; let A : Set ℝ := {u | (Pext.map (Xext j)).quantile u ≤ t ∧ g u ≤ s}
    have hm : MeasurableSet A :=
      (measurableSet_le (Measure.measurable_quantile _) measurable_const).inter
        (measurableSet_le hg measurable_const)
    rw [show {ω | comonotoneCoord Pext (Xext j) Uext ω ≤ t ∧ g (Uext ω) ≤ s} = Uext ⁻¹' A from by
        ext ω; simp [A, comonotoneCoord_apply],
      ← map_measureReal_apply hU_m hm, hU_law]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine mesRisk_le_of_joint_le hXc_m hSa_m hYjc_m hSYa_m hXc_int hYjc_int
      (hmap_Xc.trans hmap_Yjc.symm) (hmap_Sa.trans hmap_SYa.symm)
      (hpos_of _ hSa_m hmap_Sa) fun t ↦ ?_
    have hp1 := hpre_pair (fun u ↦ (Pext.map Sext).quantile (1 - u)) t
      ((Measure.measurable_quantile _).comp (measurable_const.sub measurable_id))
    simp only [← antimonotoneAgg_apply] at hp1
    rw [show varRisk Pext p (antimonotoneAgg Pext Sext Uext) = s from by
        rw [varRisk_apply, hmap_Sa, ← varRisk_apply],
      real_condQuantile_anti_eq PY PZ f hf j t s, hp1,
      real_joint_quantile_antimonotone (Pext.map (Xext j)) (Pext.map Sext) t s,
      ← integral_cdf_cond_eq PY PZ (hf j) t, ← hcdf_S_eq]
    exact max_integral_le_integral_max (integrable_cdf_cond PY PZ (hf j) t)
      (integrable_cdf_cond PY PZ hca_m s)
  · refine mesRisk_le_of_joint_le hYjc_m hSYa_m hXj_m hS_m hYjc_int hInt
      hmap_Yjc hmap_SYa (hpos_of _ hSYa_m hmap_SYa) fun t ↦ ?_
    rw [show varRisk Pext p (condAntimonotoneAgg PZ f) = s from by
        rw [varRisk_apply, hmap_SYa, ← varRisk_apply],
      real_condQuantile_anti_eq PY PZ f hf j t s,
      show Pext.real {ω | Xext j ω ≤ t ∧ Sext ω ≤ s} =
        ((PY.prod PZ).prod unitUniformMeasure).real
          {ω | f j ω.1.1 ω.1.2 ≤ t ∧ condAgg f ω.1.1 ω.1.2 ≤ s} from rfl,
      real_cond_joint_eq_integral PY PZ (hf j) hca_m t s]
    exact integral_mono (((integrable_cdf_cond PY PZ (hf j) t).add
      (integrable_cdf_cond PY PZ hca_m s) |>.sub (integrable_const 1)).sup (integrable_const 0))
      (hreal_int t) fun y ↦ frechetHoeffding_le_joint
        ((hf j).comp (measurable_const.prodMk measurable_id))
        (hca_m.comp (measurable_const.prodMk measurable_id)) t s
  · refine mesRisk_le_of_joint_le hXj_m hS_m hYjc_m hSYc_m hInt hYjc_int
      hmap_Yjc.symm hmap_SYc.symm hpos fun t ↦ ?_
    rw [hcond_como t, show Pext.real {ω | Xext j ω ≤ t ∧ Sext ω ≤ varRisk Pext p Sext} =
        ((PY.prod PZ).prod unitUniformMeasure).real
          {ω | f j ω.1.1 ω.1.2 ≤ t ∧ condAgg f ω.1.1 ω.1.2 ≤ s} from rfl,
      real_cond_joint_eq_integral PY PZ (hf j) hca_m t s]
    exact integral_mono (hreal_int t)
      ((integrable_cdf_cond PY PZ (hf j) t).inf (integrable_cdf_cond PY PZ hca_m s)) fun y ↦
      frechetHoeffding_joint_le ((hf j).comp (measurable_const.prodMk measurable_id))
        (hca_m.comp (measurable_const.prodMk measurable_id)) t s
  · refine mesRisk_le_of_joint_le hYjc_m hSYc_m hXc_m hSc_m hYjc_int hXc_int
      (hmap_Yjc.trans hmap_Xc.symm) (hmap_SYc.trans hmap_Sc.symm)
      (hpos_of _ hSYc_m hmap_SYc) fun t ↦ ?_
    have hp1 := hpre_pair (Pext.map Sext).quantile t (Measure.measurable_quantile _)
    simp only [← comonotoneAgg_apply] at hp1
    rw [show varRisk Pext p (condComonotoneAgg PZ f) = s from by
        rw [varRisk_apply, hmap_SYc, ← varRisk_apply],
      hcond_como t, hp1, real_joint_quantile_comonotone (Pext.map (Xext j)) (Pext.map Sext) t s,
      ← integral_cdf_cond_eq PY PZ (hf j) t, ← hcdf_S_eq]
    exact integral_min_le_min_integral (integrable_cdf_cond PY PZ (hf j) t)
      (integrable_cdf_cond PY PZ hca_m s)

/-- Antimonotone quantile integral lower bound for `mesRisk` when `F_S(VaR_p(S)) = p`. -/
lemma inv_one_sub_mul_integral_quantile_le_mesRisk_of_cdf_eq {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map S) (varRisk P p S) = p) :
    (1 - p)⁻¹ * ∫ u in Set.Ioo 0 (1 - p), (P.map X).quantile u ≤ mesRisk P p X S := by
  have hle := marginalExpectedShortfall_antimonotone_le hX hS
    (pos_Ioi_varRisk_of_cdf_eq hS hp hcdf)
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have heq := mesRisk_antimonotone_quantile_eq (νX := P.map X) (νS := P.map S) hp
    (by simpa only [varRisk_apply] using hcdf)
  rw [mesRisk_def] at heq; rwa [heq, ← mesRisk_def] at hle

/-- **Upper bound `MES_p(X, S) ≤ ES_p(X)`** when `F_S(VaR_p(S)) = p`. -/
theorem mesRisk_le_esRisk_of_cdf_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X S : Ω → ℝ}
    (hX : Integrable X P) (hS : Measurable S) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hcdf : cdf (P.map S) (varRisk P p S) = p) :
    mesRisk P p X S ≤ esRisk P p X := by
  have hle := le_marginalExpectedShortfall_comonotone hX hS
    (pos_Ioi_varRisk_of_cdf_eq hS hp hcdf)
  set νS := P.map S; set s := νS.quantile p
  have hcdf' : cdf νS s = p := by simpa only [varRisk_apply] using hcdf
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hvar : rvValueAtRisk unitUniformMeasure p νS.quantile = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniform_quantile νS]
  have hpre : (νS.quantile ⁻¹' Set.Ioi s : Set ℝ) =ᵐ[unitUniformMeasure] Set.Ioo p 1 := by
    simpa [s, hcdf'] using preimage_quantile_Ioi_ae_eq_Ioo νS p
  have heq : marginalExpectedShortfall unitUniformMeasure p (P.map X).quantile νS.quantile =
      esRisk P p X := by
    rw [marginalExpectedShortfall_apply, hvar, cond_congr_ae hpre,
      integral_cond_eq_inv_mul_setIntegral,
      unitUniform_inv_mul_setIntegral_Ioo hp.1.le hp.2.le le_rfl, esRisk_apply]
  rwa [heq, ← mesRisk_def] at hle

/-- The continuous-VaR unconstrained feasible set `unconstrainedContMesSet F j p` is bounded below
whenever `F j` has finite first moment and `p ∈ Set.Ioo 0 1`. -/
theorem unconstrainedContMesSet_bddBelow {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (F j)) :
    BddBelow (unconstrainedContMesSet F j p) := by
  refine ⟨(1 - p)⁻¹ * ∫ u in Set.Ioo 0 (1 - p), (F j).quantile u, ?_⟩
  rintro r ⟨Ω, _, P, hP, X, hX, hmap, hcdf, rfl⟩
  have hle := inv_one_sub_mul_integral_quantile_le_mesRisk_of_cdf_eq
    (integrable_of_map_eq_id (hX j) (hmap j) hInt) (measurable_aggRisk hX) hp hcdf
  rwa [hmap j] at hle

/-- The continuous-VaR unconstrained feasible set `unconstrainedContMesSet F j p` is bounded above
whenever `F j` has finite first moment and `p ∈ Set.Ioo 0 1`. -/
theorem unconstrainedContMesSet_bddAbove {d : ℕ} (F : Fin d → Measure ℝ) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (F j)) :
    BddAbove (unconstrainedContMesSet F j p) := by
  refine ⟨(1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u, ?_⟩
  rintro r ⟨Ω, _, P, hP, X, hX, hmap, hcdf, rfl⟩
  have hle := mesRisk_le_esRisk_of_cdf_eq
    (integrable_of_map_eq_id (hX j) (hmap j) hInt) (measurable_aggRisk hX) hp hcdf
  rwa [esRisk_apply, hmap j] at hle

/-- The continuous-VaR factor-constrained feasible set `factorContMesSet H j p` is bounded below
whenever `(H j).fst` has finite first moment and `p ∈ Set.Ioo 0 1`. -/
theorem factorContMesSet_bddBelow {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (H j).fst) :
    BddBelow (factorContMesSet H j p) :=
  (unconstrainedContMesSet_bddBelow (fun i ↦ (H i).fst) j hp hInt).mono
    (factorContMesSet_subset_unconstrainedContMesSet H j p)

/-- The continuous-VaR factor-constrained feasible set `factorContMesSet H j p` is bounded above
whenever `(H j).fst` has finite first moment and `p ∈ Set.Ioo 0 1`. -/
theorem factorContMesSet_bddAbove {d : ℕ} (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (H j).fst) :
    BddAbove (factorContMesSet H j p) :=
  (unconstrainedContMesSet_bddAbove (fun i ↦ (H i).fst) j hp hInt).mono
    (factorContMesSet_subset_unconstrainedContMesSet H j p)

/-- Unconstrained continuous-VaR lower bound is at most the factor-constrained lower bound. -/
theorem unconstrainedContLowerBound_le_factorContLowerBound {d : ℕ}
    (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hInt : Integrable id (H j).fst) (hne : (factorContMesSet H j p).Nonempty) :
    unconstrainedContLowerBound (fun i ↦ (H i).fst) j p ≤ factorContLowerBound H j p :=
  csInf_le_csInf (unconstrainedContMesSet_bddBelow (fun i ↦ (H i).fst) j hp hInt) hne
    (factorContMesSet_subset_unconstrainedContMesSet H j p)

/-- Factor-constrained continuous-VaR lower bound is at most the realized `MES_p(X_j, S)`. -/
theorem factorContLowerBound_le_mesRisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (X : Fin d → Ω → ℝ) (Y : Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable (X j) P)
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p) :
    factorContLowerBound (fun i ↦ P.map (fun ω ↦ (X i ω, Y ω))) j p ≤
      mesRisk P p (X j) (aggRisk X) :=
  csInf_le (factorContMesSet_bddBelow _ j hp (by
    rw [fst_map_prodMk P (hX j) hY]
    exact (integrable_map_measure aestronglyMeasurable_id (hX j).aemeasurable).mpr hInt))
    (mem_factorContMesSet_of_law hX hY j hcdf)

/-- Realized `MES_p(X_j, S)` is at most the factor-constrained continuous-VaR upper bound. -/
theorem mesRisk_le_factorContUpperBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    (X : Fin d → Ω → ℝ) (Y : Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hY : Measurable Y)
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable (X j) P)
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p) :
    mesRisk P p (X j) (aggRisk X) ≤
      factorContUpperBound (fun i ↦ P.map (fun ω ↦ (X i ω, Y ω))) j p :=
  le_csSup (factorContMesSet_bddAbove _ j hp (by
    rw [fst_map_prodMk P (hX j) hY]
    exact (integrable_map_measure aestronglyMeasurable_id (hX j).aemeasurable).mpr hInt))
    (mem_factorContMesSet_of_law hX hY j hcdf)

/-- Factor-constrained continuous-VaR upper bound is at most the unconstrained upper bound. -/
theorem factorContUpperBound_le_unconstrainedContUpperBound {d : ℕ}
    (H : Fin d → Measure (ℝ × ℝ)) (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hInt : Integrable id (H j).fst) (hne : (factorContMesSet H j p).Nonempty) :
    factorContUpperBound H j p ≤ unconstrainedContUpperBound (fun i ↦ (H i).fst) j p :=
  csSup_le_csSup (unconstrainedContMesSet_bddAbove (fun i ↦ (H i).fst) j hp hInt) hne
    (factorContMesSet_subset_unconstrainedContMesSet H j p)

/-- Valid lower cross-link of Theorem 2.1: whenever `F_S(VaR_p(S)) = p`, the antimonotone
rearrangement `MES_p(X_j^c, S^a)` lies below `unconstrainedContLowerBound F j p`. -/
theorem mesRisk_antimonotone_le_unconstrainedContLowerBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = F i)
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (F j))
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p) :
    mesRisk unitUniformMeasure p (fun u ↦ (P.map (X j)).quantile u)
        (fun u ↦ (P.map (aggRisk X)).quantile (1 - u)) ≤
      unconstrainedContLowerBound F j p := by
  have hS : Measurable (aggRisk X) := measurable_aggRisk hX
  have : IsProbabilityMeasure (P.map (aggRisk X)) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have heq : mesRisk unitUniformMeasure p (fun u ↦ (P.map (X j)).quantile u)
        (fun u ↦ (P.map (aggRisk X)).quantile (1 - u)) =
      (1 - p)⁻¹ * ∫ u in Set.Ioo 0 (1 - p), (F j).quantile u := by
    have h := mesRisk_antimonotone_quantile_eq (νX := P.map (X j)) (νS := P.map (aggRisk X)) hp
      (by simpa only [varRisk_apply] using hcdf)
    simpa [hmap j] using h
  have hmem : mesRisk P p (X j) (aggRisk X) ∈ unconstrainedContMesSet F j p := by
    have h := mem_unconstrainedContMesSet_of_law hX j hcdf
    rwa [show (fun i ↦ P.map (X i)) = F from funext hmap] at h
  rw [heq, unconstrainedContLowerBound_def]
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro r ⟨Ω', _, P', hP', X', hX', hmap', hcdf', rfl⟩
  have hle := inv_one_sub_mul_integral_quantile_le_mesRisk_of_cdf_eq
    (integrable_of_map_eq_id (hX' j) (hmap' j) hInt) (measurable_aggRisk hX') hp hcdf'
  rwa [hmap' j] at hle

/-- Valid upper cross-link of Theorem 2.1: whenever `F_S(VaR_p(S)) = p`, the unconstrained
continuous-VaR upper bound is bounded above by the comonotone rearrangement `MES_p(X_j^c, S^c)`. -/
theorem unconstrainedContUpperBound_le_mesRisk_comonotone {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {F : Fin d → Measure ℝ}
    {X : Fin d → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hmap : ∀ i, P.map (X i) = F i)
    (j : Fin d) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hInt : Integrable id (F j))
    (hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p) :
    unconstrainedContUpperBound F j p ≤
      mesRisk unitUniformMeasure p (fun u ↦ (P.map (X j)).quantile u)
        (fun u ↦ (P.map (aggRisk X)).quantile u) := by
  have hS : Measurable (aggRisk X) := measurable_aggRisk hX
  set νS := P.map (aggRisk X)
  set s := νS.quantile p
  have : IsProbabilityMeasure νS :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hcdf' : cdf νS s = p := by simpa only [varRisk_apply] using hcdf
  have hvar : rvValueAtRisk unitUniformMeasure p νS.quantile = s := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, map_unitUniform_quantile νS]
  have hpre : (νS.quantile ⁻¹' Set.Ioi s : Set ℝ) =ᵐ[unitUniformMeasure] Set.Ioo p 1 := by
    simpa [s, hcdf'] using preimage_quantile_Ioi_ae_eq_Ioo νS p
  have heq : mesRisk unitUniformMeasure p (fun u ↦ (P.map (X j)).quantile u)
        (fun u ↦ νS.quantile u) =
      (1 - p)⁻¹ * ∫ u in Set.Ioo p 1, (F j).quantile u := by
    rw [mesRisk_apply]
    change ∫ u, (P.map (X j)).quantile u ∂(unitUniformMeasure[|
      νS.quantile ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure p νS.quantile)]) = _
    rw [hvar, cond_congr_ae hpre, integral_cond_eq_inv_mul_setIntegral,
      unitUniform_inv_mul_setIntegral_Ioo hp.1.le hp.2.le le_rfl, hmap j]
  have hmem : mesRisk P p (X j) (aggRisk X) ∈ unconstrainedContMesSet F j p := by
    have h := mem_unconstrainedContMesSet_of_law hX j hcdf
    rwa [show (fun i ↦ P.map (X i)) = F from funext hmap] at h
  rw [heq, unconstrainedContUpperBound_def]
  refine csSup_le ⟨_, hmem⟩ ?_
  rintro r ⟨Ω', _, P', hP', X', hX', hmap', hcdf', rfl⟩
  have hle := mesRisk_le_esRisk_of_cdf_eq
    (integrable_of_map_eq_id (hX' j) (hmap' j) hInt) (measurable_aggRisk hX') hp hcdf'
  rwa [esRisk_apply, hmap' j] at hle

/-- **Unboundedness of the unrestricted feasible set**: without the regularity condition
`F_S(VaR_p(S)) = p`, the unrestricted set `unconstrainedMesSet` for two standard normal risks at
`p = 1 / 2` is not bounded above, since creating a point mass of `S` at `0` on `[-t, t]` forces
`VaR_{1/2}(S) = 0` and `MES_{1/2}(X_0, S) = E[X_0 | X_0 > t] ≥ t → ∞`. -/
theorem not_bddAbove_unconstrainedMesSet_gaussian :
    ¬ BddAbove (unconstrainedMesSet (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 (1 / 2)) := by
  rintro ⟨M, hM⟩
  set t : ℝ := max M 0 + 1
  have ht_pos : 0 < t := by positivity
  have hMt : M < t := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
  let P : Measure ℝ := gaussianReal 0 1
  let X : Fin 2 → ℝ → ℝ := ![id, fun x ↦ if |x| ≤ t then -x else x]
  have hA_m : MeasurableSet {x : ℝ | |x| ≤ t} :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    fin_cases i
    · exact measurable_id
    · exact Measurable.ite hA_m measurable_neg measurable_id
  have hmap0 : P.map (X 0) = P := Measure.map_id
  have hmap1 : P.map (X 1) = P := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply (hX_m 1) hB]
    set A : Set ℝ := {x : ℝ | |x| ≤ t}
    have hsplit : X 1 ⁻¹' B = ((fun x ↦ -x) ⁻¹' (B ∩ A)) ∪ (B ∩ Aᶜ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq, X, A, Matrix.cons_val_one, Matrix.cons_val_zero]
      by_cases hx : |x| ≤ t
      · simp [hx, abs_neg]
      · simp [hx]
    have hdisj : Disjoint ((fun x ↦ -x) ⁻¹' (B ∩ A)) (B ∩ Aᶜ) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ h2.2 (by simpa [A, abs_neg] using h1.2)
    have hneg_eq : P ((fun x ↦ -x) ⁻¹' (B ∩ A)) = P (B ∩ A) := by
      rw [← Measure.map_apply measurable_neg (hB.inter hA_m)]
      have hsym : P.map (fun x ↦ -x) = P := by
        simpa [P] using gaussianReal_map_neg (μ := 0) (v := 1)
      rw [hsym]
    rw [hsplit, measure_union hdisj (hB.inter hA_m.compl), hneg_eq, ← Set.sdiff_eq,
      measure_inter_add_sdiff B hA_m]
  have hmap : ∀ i : Fin 2, P.map (X i) = gaussianReal 0 1 := fun i ↦ by
    fin_cases i
    · exact hmap0
    · exact hmap1
  have hS_eq : ∀ x : ℝ, aggRisk X x = if |x| ≤ t then 0 else 2 * x := fun x ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      id_eq]
    split_ifs <;> ring
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX_m
  have : IsProbabilityMeasure (P.map (aggRisk X)) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have hpos_Ioc : 0 < P.real (Set.Ioc 0 t) := by
    have hne : P (Set.Ioc 0 t) ≠ 0 := by
      rw [gaussianReal_apply 0 one_ne_zero]
      intro hzero
      rw [lintegral_eq_zero_iff (by fun_prop)] at hzero
      have hvol : volume (Set.Ioc (0 : ℝ) t) ≠ 0 := by
        rw [Real.volume_Ioc, sub_zero]; simp [ht_pos]
      have hne_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), gaussianPDF 0 1 x ≠ 0 :=
        ae_of_all _ fun x ↦ (gaussianPDF_pos 0 one_ne_zero x).ne'
      have hfalse : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) t)), False := by
        filter_upwards [hzero, hne_ae] with x h1 h2; exact h2 h1
      have h0 : volume.restrict (Set.Ioc (0 : ℝ) t) Set.univ = 0 := by
        simpa using ae_iff.mp hfalse
      rw [Measure.restrict_apply_univ] at h0
      exact hvol h0
    exact ENNReal.toReal_pos hne (measure_ne_top P _)
  have hpos_Ioi : P (Set.Ioi t) ≠ 0 := by
    rw [gaussianReal_apply 0 one_ne_zero]
    intro hzero
    rw [lintegral_eq_zero_iff (by fun_prop)] at hzero
    have hvol : volume (Set.Ioi t) ≠ 0 := by rw [Real.volume_Ioi]; simp
    have hne_ae : ∀ᵐ x ∂(volume.restrict (Set.Ioi t)), gaussianPDF 0 1 x ≠ 0 :=
      ae_of_all _ fun x ↦ (gaussianPDF_pos 0 one_ne_zero x).ne'
    have hfalse : ∀ᵐ x ∂(volume.restrict (Set.Ioi t)), False := by
      filter_upwards [hzero, hne_ae] with x h1 h2; exact h2 h1
    have h0 : volume.restrict (Set.Ioi t) Set.univ = 0 := by
      simpa using ae_iff.mp hfalse
    rw [Measure.restrict_apply_univ] at h0
    exact hvol h0
  have hcdf_0 : (1 / 2 : ℝ) < cdf P t := by
    have hzero : cdf P 0 = 1 / 2 := by simp [P]
    have hsplit : Set.Iic t = Set.Iic 0 ∪ Set.Ioc 0 t := (Set.Iic_union_Ioc_eq_Iic ht_pos.le).symm
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (Set.mem_Iic.mp h1).not_gt h2.1
    rw [cdf_eq_real, hsplit, measureReal_union hdisj measurableSet_Ioc]
    rw [← cdf_eq_real, hzero]; linarith
  have hpre0 : aggRisk X ⁻¹' Set.Iic 0 = Set.Iic t := by
    ext x; simp only [Set.mem_preimage, Set.mem_Iic, hS_eq]
    split_ifs with hx
    · exact ⟨fun _ ↦ (abs_le.mp hx).2, fun _ ↦ le_rfl⟩
    · constructor
      · intro h; linarith
      · intro h; have hlt : x < -t := by
          rcases lt_or_ge x (-t) with h1 | h1; · exact h1
          · exact absurd (abs_le.mpr ⟨h1, h⟩) hx
        linarith
  have hpre_Ioi0 : aggRisk X ⁻¹' Set.Ioi 0 = Set.Ioi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioi, hS_eq]
    split_ifs with hx
    · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd (abs_le.mp hx).2 h.not_ge⟩
    · constructor
      · intro h
        by_contra hle; push Not at hle
        exact hx (abs_le.mpr ⟨by linarith, hle⟩)
      · intro h; linarith
  have hvar : varRisk P (1 / 2) (aggRisk X) = 0 := by
    rw [varRisk_apply, Measure.quantile_def]
    refine le_antisymm
      (csInf_le (Measure.bddBelow_setOf_le_cdf _ (by norm_num)) (by
        rw [Set.mem_ofPred_eq, cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, hpre0,
          ← cdf_eq_real]
        exact hcdf_0.le))
      (le_csInf (Measure.nonempty_setOf_le_cdf _ (by norm_num)) fun y hy ↦ ?_)
    by_contra hlt; push Not at hlt
    have hsub : aggRisk X ⁻¹' Set.Iic y ⊆ Set.Iio (-t) := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_Iic, hS_eq] at hx
      split_ifs at hx with h
      · linarith
      · rcases lt_or_ge x (-t) with h1 | h1
        · exact h1
        · have : t < x := by
            by_contra h2; push Not at h2; exact h (abs_le.mpr ⟨h1, h2⟩)
          linarith
    have hneg_Iio : P.real (Set.Iio (-t)) = 1 - cdf P t := by
      have hsym : P.map (fun x ↦ -x) = P := by
        simpa [P] using gaussianReal_map_neg (μ := 0) (v := 1)
      have hpre_neg : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi t = Set.Iio (-t) := by
        ext x; simp [lt_neg]
      rw [← hpre_neg, ← map_measureReal_apply measurable_neg measurableSet_Ioi, hsym,
        Measure.measureReal_Ioi_eq_one_sub_cdf]
    have hcy : cdf (P.map (aggRisk X)) y ≤ 1 - cdf P t := by
      rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, ← hneg_Iio]
      exact measureReal_mono hsub
    rw [Set.mem_ofPred_eq] at hy
    linarith
  have hpos_S : P (aggRisk X ⁻¹' Set.Ioi (varRisk P (1 / 2) (aggRisk X))) ≠ 0 := by
    rwa [hvar, hpre_Ioi0]
  have hmem : mesRisk P (1 / 2) (X 0) (aggRisk X) ∈
      unconstrainedMesSet (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 (1 / 2) :=
    ⟨ℝ, inferInstance, P, inferInstance, X, hX_m, hmap, hpos_S, rfl⟩
  have hge_t : t ≤ mesRisk P (1 / 2) (X 0) (aggRisk X) := by
    rw [mesRisk_apply, ← varRisk_def, hvar, hpre_Ioi0]
    have : IsProbabilityMeasure (P[|Set.Ioi t]) := cond_isProbabilityMeasure hpos_Ioi
    have hint_id : Integrable (X 0) (P[|Set.Ioi t]) :=
      integrable_cond_of_integrable hpos_Ioi ((memLp_id_gaussianReal 1).integrable le_rfl)
    have hae_ge : ∀ᵐ x ∂(P[|Set.Ioi t]), t ≤ X 0 x :=
      (ae_cond_mem measurableSet_Ioi).mono fun x hx ↦ hx.le
    calc
      t = ∫ _x, t ∂(P[|Set.Ioi t]) := by simp [integral_const, probReal_univ]
      _ ≤ ∫ x, X 0 x ∂(P[|Set.Ioi t]) := integral_mono_ae (integrable_const t) hint_id hae_ge
  linarith [hM hmem]

end UnconstrainedAndFactorBounds


end Papers.arxiv_2504_19953
