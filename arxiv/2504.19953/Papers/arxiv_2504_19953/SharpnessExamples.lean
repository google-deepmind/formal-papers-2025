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

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Lower-Bound Sharpness Examples and Cross-Link Counterexamples

Formalization of Examples 2.1 and 2.4 (Section 2.3) and continuous-law counterexamples to the
three interleaved cross-links in Theorem 2.1 (Eq. (2.2)) of Chen, Furman, and Lin
(`arXiv:2504.19953v2`), under standard Lean axioms.

## Main declarations

* `exists_factor_unconstrainedContLowerBound_gt_condAntimonotone`,
  `exists_factor_factorContUpperBound_gt_condComonotone`,
  `exists_factor_condAntimonotone_gt_factorContLowerBound`: Theorem 2.1 cross-link counterexamples.
* `unifFin5`, `discreteExX₁`, `discreteExX₂`, `example21_discrete_bounds`: Example 2.1 on `Fin 5`.
* `example24_part1_antimonotone_mesRisk`, `example24_part1_condAntimonotone_lt`,
  `example24GaussianFactor`, `example24_part2_gaussian_mesRisk`: Example 2.4 Parts (1) and (2).

## Source correspondence

* Section 2.1 (`\label{upper bound}`), Section 2.3.1 (Example 2.1), and Section 2.3.2 (Example
  2.4, `\label{cond com not upper}`) of `MES_under_dependence_uncertainty_v4.tex`
  (`arXiv:2504.19953v2`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Theorem 2.1 Cross-Link Counterexamples -/

section CrossLinkCounterexamples

private lemma indicator_pair_congr {A : Set (ℝ × ℝ)} {B : Set ℝ} {φ : ℝ × ℝ → ℝ} {ψ : ℝ → ℝ}
    {v z : ℝ} (hiff : (v, z) ∈ A ↔ v ∈ B) (hfg : v ∈ B → φ (v, z) = ψ v) :
    A.indicator φ (v, z) = B.indicator ψ v := by
  by_cases h : v ∈ B
  · simp [Set.indicator, h, hiff.mpr h, hfg h]
  · simp [Set.indicator, h, mt hiff.mp h]

private lemma quantile_unitUniform_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    unitUniformMeasure.quantile u = u := eq_of_forall_ge_iff fun x ↦ by
  rw [Measure.quantile_le_iff unitUniformMeasure hu.1 hu.2, cdf_unitUniformMeasure, le_max_iff,
    or_iff_right (not_le.mpr hu.1), le_min_iff, and_iff_left hu.2.le]

private lemma quantile_dirac_of_mem_Ioo (c : ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (Measure.dirac c).quantile u = c := by
  rw [Measure.quantile_def]; refine le_antisymm (csInf_le (Measure.bddBelow_setOf_le_cdf _ hu.1) ?_)
    (le_csInf (Measure.nonempty_setOf_le_cdf _ hu.2) fun x hx ↦ by
      by_contra hlt; push Not at hlt
      rw [Set.mem_ofPred_eq, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
        at hx
      simp [hlt] at hx; linarith [hu.1])
  rw [Set.mem_ofPred_eq, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
  simp [hu.2.le]

private lemma nullSingletonClass_map_unitUniform_of_inj {g : ℝ → ℝ} (hg : Measurable g)
    (hinj : Function.Injective g) : NullSingletonClass (unitUniformMeasure.map g) := ⟨fun y ↦ by
  rw [Measure.map_apply hg (measurableSet_singleton y)]
  have hsub : (g ⁻¹' {y}).Subsingleton :=
    fun _ (hu : g _ = y) _ (hv : g _ = y) ↦ hinj (hu.trans hv.symm)
  exact hsub.measure_zero unitUniformMeasure⟩

private lemma integrable_of_ae_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Measurable g) (C : ℝ) (h : ∀ᵐ ω ∂P, |g ω| ≤ C) :
    Integrable g P :=
  Integrable.mono' (integrable_const C) hg.aestronglyMeasurable
    (h.mono fun _ hω ↦ by rwa [Real.norm_eq_abs])

private lemma mesRisk_congr_ae_pair {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    {X₁ X₂ S₁ S₂ : Ω → ℝ} (hX : X₁ =ᵐ[P] X₂) (hS : S₁ =ᵐ[P] S₂) :
    mesRisk P p X₁ S₁ = mesRisk P p X₂ S₂ := by
  simp only [mesRisk_def]; exact marginalExpectedShortfall_congr_ae hX hS

private lemma mesRisk_comp_hasLaw {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {π : Ω → Ω'} (hπ : Measurable π) (hlaw : P.map π = Q)
    (g h : Ω' → ℝ) (hg : Measurable g) (hh : Measurable h) (p : ℝ) :
    mesRisk P p (g ∘ π) (h ∘ π) = mesRisk Q p g h := by
  have hl : HasLaw π Q P := ⟨hπ.aemeasurable, hlaw⟩
  have hvar : rvValueAtRisk P p (h ∘ π) = rvValueAtRisk Q p h := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, ← Measure.map_map hh hπ, hlaw,
      ← valueAtRisk_apply, ← rvValueAtRisk_apply]
  have hcond := hl.cond (s := h ⁻¹' Set.Ioi (rvValueAtRisk Q p h)) (hh measurableSet_Ioi)
  rw [mesRisk_apply, mesRisk_apply, hvar, show (h ∘ π) ⁻¹' Set.Ioi (rvValueAtRisk Q p h) =
    π ⁻¹' (h ⁻¹' Set.Ioi (rvValueAtRisk Q p h)) from rfl, ← hcond.map_eq,
    integral_map hcond.aemeasurable hg.aestronglyMeasurable]; rfl

private lemma ae_snd_mem_Ioo_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] : ∀ᵐ ω ∂(P.prod unitUniformMeasure), ω.2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ae_of_ae_map measurable_snd.aemeasurable
    (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact ae_mem_Ioo_unitUniformMeasure)

private lemma ae_mem_Ioo_u2 : ∀ᵐ p ∂(unitUniformMeasure.prod unitUniformMeasure),
    p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
  (ae_of_ae_map measurable_fst.aemeasurable (by
    rw [Measure.map_fst_prod, measure_univ, one_smul]; exact ae_mem_Ioo_unitUniformMeasure)).and
    ae_snd_mem_Ioo_prod

private lemma measureReal_le_of_ae_imp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Set Ω} (hB : MeasurableSet B) (h : ∀ᵐ ω ∂P, ω ∈ A → ω ∈ B) :
    P.real A ≤ P.real B := by
  have h0 : P.real (A \ B) = 0 := by
    rw [measureReal_def, measure_mono_null (t := {ω | ¬ (ω ∈ A → ω ∈ B)})
      (fun ω (hω : ω ∈ A \ B) hi ↦ hω.2 (hi hω.1)) (ae_iff.mp h), ENNReal.toReal_zero]
  linarith [measureReal_sdiff_add_inter hB (measure_ne_top P A),
    measureReal_mono (μ := P) (Set.inter_subset_right (s := A) (t := B))]

private lemma u2_real_Iic_slice {S : ℝ × ℝ → ℝ} (hS : Measurable S) (r : ℝ) {g : ℝ → ℝ}
    (hg : Measurable g) (hg0 : ∀ z ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g z)
    (hslice : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      unitUniformMeasure {v : ℝ | S (v, z) ≤ r} = ENNReal.ofReal (g z)) :
    (unitUniformMeasure.prod unitUniformMeasure).real (S ⁻¹' Set.Iic r) =
      ∫ z in Set.Ioo (0 : ℝ) 1, g z := by
  have hslice' : ∀ᵐ z ∂unitUniformMeasure,
      unitUniformMeasure (Prod.mk z ⁻¹' (Prod.swap ⁻¹' (S ⁻¹' Set.Iic r))) =
        ENNReal.ofReal (g z) := ae_mem_Ioo_unitUniformMeasure.mono fun z hz ↦ by
    rw [show (Prod.mk z ⁻¹' (Prod.swap ⁻¹' (S ⁻¹' Set.Iic r))) = {v : ℝ | S (v, z) ≤ r} from rfl]
    exact hslice z hz
  rw [measureReal_def, ← Measure.prod_swap (μ := unitUniformMeasure) (ν := unitUniformMeasure),
    Measure.map_apply measurable_swap (hS measurableSet_Iic),
    Measure.prod_apply (measurable_swap (hS measurableSet_Iic)), lintegral_congr_ae hslice',
    ← integral_toReal hg.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    unitUniformMeasure_eq_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ENNReal.toReal_ofReal (hg0 z hz)

private lemma u2_real_Iic_linear_slice {c : ℝ} (hc : 0 < c) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (r : ℝ) : (unitUniformMeasure.prod unitUniformMeasure).real
      ((fun p : ℝ × ℝ ↦ c * p.1 + ψ p.2) ⁻¹' Set.Iic r) =
      ∫ z in Set.Ioo (0 : ℝ) 1, max 0 (min ((r - ψ z) / c) 1) :=
  u2_real_Iic_slice (by fun_prop) r (by fun_prop) (fun _ _ ↦ le_max_left _ _) fun z _ ↦ by
    have hae : ({v : ℝ | c * v + ψ z ≤ r} : Set ℝ) = Set.Iic ((r - ψ z) / c) := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      exact ⟨fun h ↦ (le_div_iff₀ hc).mpr (by linarith),
        fun h ↦ by linarith [(le_div_iff₀ hc).mp h]⟩
    rw [hae, ← ofReal_measureReal, ← cdf_eq_real, cdf_unitUniformMeasure]

private lemma u2_setIntegral_slice {A : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (hA : MeasurableSet A)
    (hφ : Measurable φ) (C : ℝ)
    (hbdd : ∀ v ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Ioo (0 : ℝ) 1, |φ (v, z)| ≤ C) {g : ℝ → ℝ}
    (hslice : ∀ᵐ z ∂unitUniformMeasure, ∫ v, A.indicator φ (v, z) ∂unitUniformMeasure = g z) :
    ∫ p in A, φ p ∂(unitUniformMeasure.prod unitUniformMeasure) =
      ∫ z, g z ∂unitUniformMeasure := by
  have hint := integrable_of_ae_abs_le (hφ.indicator hA) (max C 0)
    (ae_mem_Ioo_u2.mono fun p hp ↦ by
      by_cases hm : p ∈ A
      · rw [Set.indicator_of_mem hm]; exact (hbdd p.1 hp.1 p.2 hp.2).trans (le_max_left _ _)
      · simp [Set.indicator_of_notMem hm])
  rw [← integral_indicator hA, integral_prod_symm _ hint]; exact integral_congr_ae hslice

private lemma quantile_map_unitUniform_mul_pos {c u : ℝ} (hc : 0 < c)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (unitUniformMeasure.map (fun z : ℝ ↦ c * z)).quantile u = c * u :=
  (Measure.quantile_map_of_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc.le) (by fun_prop)
    hu.1 hu.2).trans (congrArg _ (quantile_unitUniform_Ioo hu))

private lemma map_pext_pair_eq (μ : Measure ℝ) {φ₁ φ₂ : ℝ → ℝ} (h₁ : Measurable φ₁)
    (h₂ : Measurable φ₂) (hp₁ : unitUniformMeasure.map φ₁ = unitUniformMeasure)
    (hp₂ : unitUniformMeasure.map φ₂ = unitUniformMeasure) {h : ℝ × ℝ → ℝ} (hh : Measurable h) :
    (μ.prod unitUniformMeasure).map (fun p ↦ (h (p.1, φ₁ p.2), p.1)) =
      ((μ.prod unitUniformMeasure).prod unitUniformMeasure).map
        (fun ω ↦ (h (ω.1.1, φ₂ ω.1.2), ω.1.1)) := by
  have hmap (φ : ℝ → ℝ) (hφ : Measurable φ) (hp : unitUniformMeasure.map φ = unitUniformMeasure) :
      (μ.prod unitUniformMeasure).map (fun p : ℝ × ℝ ↦ (h (p.1, φ p.2), p.1)) =
        (μ.prod unitUniformMeasure).map (fun p : ℝ × ℝ ↦ (h p, p.1)) := by
    calc (μ.prod unitUniformMeasure).map ((fun p : ℝ × ℝ ↦ (h p, p.1)) ∘ Prod.map id φ)
        = ((μ.prod unitUniformMeasure).map (Prod.map id φ)).map (fun p : ℝ × ℝ ↦ (h p, p.1)) :=
          (Measure.map_map (hh.prodMk measurable_fst) (measurable_id.prodMap hφ)).symm
      _ = _ := by rw [← Measure.map_prod_map _ _ measurable_id hφ, Measure.map_id, hp]
  have hm₂ : Measurable (fun p : ℝ × ℝ ↦ (h (p.1, φ₂ p.2), p.1)) :=
    (hh.comp (measurable_fst.prodMk (h₂.comp measurable_snd))).prodMk measurable_fst
  change _ = ((μ.prod unitUniformMeasure).prod unitUniformMeasure).map
    ((fun p : ℝ × ℝ ↦ (h (p.1, φ₂ p.2), p.1)) ∘ Prod.fst)
  rw [← Measure.map_map hm₂ measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    hmap φ₁ h₁ hp₁, hmap φ₂ h₂ hp₂]

private lemma u4_prod_linear_mesRisk (a : ℝ) {b : ℝ} (hb : |b| ≤ 2) :
    let PY := unitUniformMeasure.map (fun v : ℝ ↦ 4 * v); let Q := PY.prod unitUniformMeasure
    let Sq : ℝ × ℝ → ℝ := fun p ↦ p.1 + a + b * p.2
    IsProbabilityMeasure PY ∧ cdf (Q.map Sq) (varRisk Q (1 / 2) Sq) = 1 / 2 ∧
    mesRisk Q (1 / 2) Prod.snd Sq = 1 / 2 + b / 24 := by
  intro PY Q Sq; let U2 := unitUniformMeasure.prod unitUniformMeasure
  let S : ℝ × ℝ → ℝ := fun p ↦ 4 * p.1 + a + b * p.2; set s : ℝ := 2 + a + b / 2
  have hPY : IsProbabilityMeasure PY := (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun v : ℝ ↦ 4 * v).aemeasurable).mpr inferInstance
  have hQ : Q = U2.map (Prod.map (fun v : ℝ ↦ 4 * v) id) := by
    rw [← Measure.map_prod_map _ _ (by fun_prop : Measurable fun v : ℝ ↦ 4 * v) measurable_id,
      Measure.map_id]
  have hS_m : Measurable S := by fun_prop
  have : IsProbabilityMeasure (U2.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have hbound {r z : ℝ} (hrs : |r - s| < 1) (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
      0 < (r - a - b * z) / 4 ∧ (r - a - b * z) / 4 < 1 := by
    have hbw : |b * (1 / 2 - z)| < 1 := by
      have hz12 : |1 / 2 - z| < 1 / 2 := abs_lt.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rw [abs_mul]
      calc |b| * |1 / 2 - z| ≤ 2 * |1 / 2 - z| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
        _ < 2 * (1 / 2) := by linarith
        _ = 1 := by norm_num
    obtain ⟨_, _⟩ := abs_lt.mp hrs; obtain ⟨_, _⟩ := abs_lt.mp hbw
    have hid : r - a - b * z = 2 + (r - s) + b * (1 / 2 - z) := by dsimp only [s]; ring
    exact ⟨by rw [hid]; linarith, by rw [hid]; linarith⟩
  have hcdf_near {r : ℝ} (hrs : |r - s| < 1) : cdf (U2.map S) r = (r - s) / 4 + 1 / 2 := by
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic,
      show S = fun p : ℝ × ℝ ↦ 4 * p.1 + (a + b * p.2) from by ext; ring,
      u2_real_Iic_linear_slice (c := 4) (ψ := fun z : ℝ ↦ a + b * z) (by norm_num) (by fun_prop) r,
      setIntegral_congr_fun measurableSet_Ioo (g := fun z ↦ (r - a) / 4 - (b / 4) * z)
        fun z hz ↦ by
          obtain ⟨h0, h1⟩ := hbound hrs hz
          have hsub : (r - (a + b * z)) / 4 = (r - a - b * z) / 4 := by ring
          rw [hsub, min_eq_left (by linarith), max_eq_right (by linarith)]; ring,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegral.intervalIntegrable_id.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    dsimp only [s]; norm_num; ring
  have hcdf_s : cdf (U2.map S) s = 1 / 2 := by simpa using hcdf_near (by simp : |s - s| < 1)
  have hvar : varRisk U2 (1 / 2) S = s := by
    rw [varRisk_apply]
    refine le_antisymm ((Measure.quantile_le_iff _ (by norm_num) (by norm_num)).mpr hcdf_s.ge)
      (le_of_not_gt fun hq ↦ ?_)
    set r := max ((U2.map S).quantile (1 / 2)) (s - 1 / 2)
    have hrs : |r - s| < 1 := abs_lt.mpr
      ⟨by linarith [le_max_right ((U2.map S).quantile (1 / 2)) (s - 1 / 2)],
       by linarith [max_lt hq (by linarith : s - 1 / 2 < s)]⟩
    linarith [max_lt hq (by linarith : s - 1 / 2 < s), Measure.le_cdf_quantile (U2.map S)
      (by norm_num : (1 / 2 : ℝ) < 1), monotone_cdf (U2.map S)
      (le_max_left ((U2.map S).quantile (1 / 2)) (s - 1 / 2)), hcdf_near hrs]
  have hmes_U2 : mesRisk U2 (1 / 2) Prod.snd S = 1 / 2 + b / 24 := by
    rw [mesRisk_apply, ← varRisk_def, hvar, integral_cond_eq_inv_mul_setIntegral,
      show U2.real (S ⁻¹' Set.Ioi s) = 1 / 2 from by
        rw [← map_measureReal_apply hS_m measurableSet_Ioi,
          Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_s]; norm_num,
      u2_setIntegral_slice (hS_m measurableSet_Ioi) measurable_snd 1
        (fun _ _ _ hz ↦ by rw [abs_of_pos hz.1]; exact hz.2.le)
        (g := fun z ↦ (1 - (s - a - b * z) / 4) * z)
        (ae_mem_Ioo_unitUniformMeasure.mono fun z hz ↦ by
          obtain ⟨h0, h1⟩ := hbound (by simp : |s - s| < 1) hz
          have hae_v : (fun v : ℝ ↦ (S ⁻¹' Set.Ioi s).indicator Prod.snd (v, z)) =ᵐ[
              unitUniformMeasure] (Set.Ioo ((s - a - b * z) / 4) 1).indicator (fun _ ↦ z) :=
            ae_mem_Ioo_unitUniformMeasure.mono fun v hv ↦ indicator_pair_congr
              ⟨fun hgt ↦ ⟨by change s < 4 * v + a + b * z at hgt; linarith, hv.2⟩,
               fun ⟨hlt, _⟩ ↦ by change s < 4 * v + a + b * z; linarith⟩ fun _ ↦ rfl
          rw [integral_congr_ae hae_v, integral_indicator measurableSet_Ioo, setIntegral_const,
            unitUniform_real_Ioo h0.le h1.le le_rfl, smul_eq_mul]),
      unitUniformMeasure_eq_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      show (fun z : ℝ ↦ (1 - (s - a - b * z) / 4) * z) =
        fun z ↦ (1 / 2 - b / 8) * z + (b / 4) * z ^ 2 from by ext z; dsimp only [s]; ring,
      intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_id.const_mul _)
        ((intervalIntegral.intervalIntegrable_pow 2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]; norm_num; ring
  have h1 := mesRisk_comp_hasLaw
    (Measurable.prodMap (by fun_prop : Measurable fun v : ℝ ↦ 4 * v) measurable_id) hQ.symm
    Prod.snd Sq measurable_snd (by fun_prop) (1 / 2)
  exact ⟨hPY, by
      rw [varRisk_apply, show Q.map Sq = U2.map S from by
        rw [hQ, Measure.map_map (by fun_prop) (Measurable.prodMap (by fun_prop) measurable_id)]
        rfl, ← varRisk_apply, hvar, hcdf_s],
    h1.symm.trans hmes_U2⟩

private lemma factor_u4_const_condAgg {d : ℕ} (j : Fin d) (c : ℝ) (f : Fin d → ℝ → ℝ → ℝ)
    (hfj : ∀ y, unitUniformMeasure.map (f j y) = unitUniformMeasure)
    (hca : ∀ y z, condAgg f y z = y + c) :
    let PY := unitUniformMeasure.map (fun v : ℝ ↦ 4 * v); let PZ := unitUniformMeasure
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin d → (ℝ × ℝ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
    IsProbabilityMeasure PY ∧
    cdf (Pext.map (aggRisk Xext)) (varRisk Pext (1 / 2) (aggRisk Xext)) = 1 / 2 ∧
    mesRisk Pext (1 / 2) (condComonotoneCoord PZ f j) (condComonotoneAgg PZ f) = 1 / 2 ∧
    mesRisk Pext (1 / 2) (condComonotoneCoord PZ f j) (condAntimonotoneAgg PZ f) = 1 / 2 := by
  intro PY PZ Pext Xext
  obtain ⟨hPY, hcdf0, hmes0⟩ := u4_prod_linear_mesRisk c (b := 0) (by norm_num)
  let π : (ℝ × ℝ) × ℝ → ℝ × ℝ := Prod.map Prod.fst id
  have hπ_law : Pext.map π = PY.prod PZ := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_S : Pext.map (aggRisk Xext) =
      (PY.prod PZ).map (fun p : ℝ × ℝ ↦ p.1 + c + 0 * p.2) := by
    rw [show aggRisk Xext = (fun p : ℝ × ℝ ↦ p.1 + c + 0 * p.2) ∘ π from by
        ext ω; rw [aggRisk_apply, ← condAgg_apply, hca]; simp [π],
      ← Measure.map_map (by fun_prop) (Measurable.prodMap measurable_fst measurable_id), hπ_law]
  have hbase : mesRisk Pext (1 / 2) Prod.snd (fun ω ↦ ω.1.1 + c) = 1 / 2 := by
    have h1 := mesRisk_comp_hasLaw (Measurable.prodMap measurable_fst measurable_id) hπ_law
      Prod.snd (fun p : ℝ × ℝ ↦ p.1 + c + 0 * p.2) measurable_snd (by fun_prop) (1 / 2)
    simpa [Function.comp_def, π] using h1.trans hmes0
  have hc1 : condComonotoneCoord PZ f j =ᵐ[Pext] Prod.snd := ae_snd_mem_Ioo_prod.mono
    fun ω hω ↦ by rw [condComonotoneCoord_apply, hfj, quantile_unitUniform_Ioo hω]
  refine ⟨hPY, by simpa [varRisk_apply, hmap_S] using hcdf0,
    (mesRisk_congr_ae_pair hc1 (ae_snd_mem_Ioo_prod.mono fun ω hω ↦ ?_)).trans hbase,
    (mesRisk_congr_ae_pair hc1 (ae_snd_mem_Ioo_prod.mono fun ω hω ↦ ?_)).trans hbase⟩
  · rw [condComonotoneAgg_apply, funext (hca ω.1.1), Measure.map_const, measure_univ, one_smul,
      quantile_dirac_of_mem_Ioo _ hω]
  · rw [condAntimonotoneAgg_apply, funext (hca ω.1.1), Measure.map_const, measure_univ, one_smul,
      quantile_dirac_of_mem_Ioo _ ⟨sub_pos.mpr hω.2, sub_lt_self 1 hω.1⟩]

/-- **Counterexample to $m_j(p) \le \mathrm{MES}_p(X_{j\mid Y}^c, S_Y^a)$ in Theorem 2.1**:
for $X_1 = Z \sim \mathrm{Unif}[0, 1]$ and $X_2 = 4Z \sim \mathrm{Unif}[0, 4]$ independent of
$Y \sim \mathrm{Unif}[0, 1]$ at $p = 3 / 4$, $\mathrm{MES}_{3/4}(X_{2\mid Y}^c, S_Y^a) = 1 / 2 < 2
\le m_2^{\mathrm{cont}}(3 / 4)$. -/
theorem exists_factor_unconstrainedContLowerBound_gt_condAntimonotone :
    let PY := unitUniformMeasure; let PZ := unitUniformMeasure
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun _ z ↦ z, fun _ z ↦ 4 * z]
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin 2 → (ℝ × ℝ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
    let F : Fin 2 → Measure ℝ := fun i ↦ Pext.map (Xext i)
    cdf (Pext.map (aggRisk Xext)) (varRisk Pext (3 / 4) (aggRisk Xext)) = 3 / 4 ∧
    mesRisk Pext (3 / 4) (condComonotoneCoord PZ f 1) (condAntimonotoneAgg PZ f) = 1 / 2 ∧
    2 ≤ unconstrainedContLowerBound F 1 (3 / 4) ∧
    mesRisk Pext (3 / 4) (condComonotoneCoord PZ f 1) (condAntimonotoneAgg PZ f) <
      unconstrainedContLowerBound F 1 (3 / 4) := by
  intro PY PZ f Pext Xext F
  have hZ_m : Measurable (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) := measurable_snd.comp measurable_fst
  have hZ_law : Pext.map (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) = unitUniformMeasure := by
    change Pext.map (Prod.snd ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hX_m (i : Fin 2) : Measurable (Xext i) := by fin_cases i <;> dsimp [Xext, f] <;> fun_prop
  have hF1 : F 1 = unitUniformMeasure.map (fun z : ℝ ↦ 4 * z) := by
    change Pext.map ((fun z : ℝ ↦ 4 * z) ∘ fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) = _
    rw [← Measure.map_map (by fun_prop) hZ_m, hZ_law]
  have hS_map : Pext.map (aggRisk Xext) = unitUniformMeasure.map (fun z : ℝ ↦ 5 * z) := by
    rw [show aggRisk Xext = (fun z : ℝ ↦ 5 * z) ∘ (fun ω : (ℝ × ℝ) × ℝ ↦ ω.1.2) from by
        ext ω; simp [aggRisk_apply, Fin.sum_univ_two, Xext, f]; ring,
      ← Measure.map_map (by fun_prop) hZ_m, hZ_law]
  have : IsProbabilityMeasure (Pext.map (aggRisk Xext)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_aggRisk hX_m).aemeasurable).mpr inferInstance
  have hcdf_S : cdf (Pext.map (aggRisk Xext)) (varRisk Pext (3 / 4) (aggRisk Xext)) = 3 / 4 := by
    have : NullSingletonClass (Pext.map (aggRisk Xext)) := hS_map ▸
      nullSingletonClass_map_unitUniform_of_inj (by fun_prop) fun _ _ h ↦ by linarith
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _)
      (by norm_num)
  have hmes_anti :
      mesRisk Pext (3 / 4) (condComonotoneCoord PZ f 1) (condAntimonotoneAgg PZ f) = 1 / 2 := by
    rw [show condComonotoneCoord PZ f 1 = (F 1).quantile ∘ Prod.snd from by
        ext ω; simp [condComonotoneCoord_apply, f, hF1, PZ],
      show condAntimonotoneAgg PZ f =
        (fun u ↦ (Pext.map (aggRisk Xext)).quantile (1 - u)) ∘ Prod.snd from by
        ext ω; rw [Function.comp_apply, condAntimonotoneAgg_apply, hS_map, show condAgg f ω.1.1 =
          fun z : ℝ ↦ 5 * z from by ext z; simp [condAgg_apply, Fin.sum_univ_two, f]; ring],
      mesRisk_comp_hasLaw (Q := unitUniformMeasure) measurable_snd
        (by rw [Measure.map_snd_prod, measure_univ, one_smul]) (F 1).quantile
        (fun u ↦ (Pext.map (aggRisk Xext)).quantile (1 - u)) (Measure.measurable_quantile _)
        ((Measure.measurable_quantile _).comp (by fun_prop)),
      mesRisk_antimonotone_quantile_eq (by norm_num) (by simpa only [varRisk_apply] using hcdf_S),
      setIntegral_congr_fun measurableSet_Ioo (g := fun u ↦ 4 * u) fun u hu ↦ by
        rw [hF1]; exact quantile_map_unitUniform_mul_pos (by norm_num) ⟨hu.1, by linarith [hu.2]⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_const_mul, integral_id]; norm_num
  have hlow : 2 ≤ unconstrainedContLowerBound F 1 (3 / 4) := by
    rw [unconstrainedContLowerBound_def]
    refine le_csInf ⟨_, ⟨(ℝ × ℝ) × ℝ, inferInstance, Pext, inferInstance, Xext, hX_m,
      fun _ ↦ rfl, by rwa [← varRisk_def], rfl⟩⟩ fun r ⟨Ω', mΩ', P', hP', X', hX'_m, hmap',
        hcdf', hr⟩ ↦ ?_; subst hr
    have hae0 : ∀ᵐ ω ∂P', X' 0 ω ∈ Set.Icc (0 : ℝ) 1 := ae_of_ae_map (hX'_m 0).aemeasurable
      (by rw [hmap' 0, show F 0 = _ from hZ_law]; exact ae_mem_Icc_unitUniformMeasure)
    have hae1 : ∀ᵐ ω ∂P', X' 1 ω ∈ Set.Icc (0 : ℝ) 4 := ae_of_ae_map (hX'_m 1).aemeasurable (by
      rw [hmap' 1, hF1]; exact (ae_map_iff (by fun_prop : Measurable fun z : ℝ ↦ 4 * z).aemeasurable
        measurableSet_Icc).mpr (ae_mem_Icc_unitUniformMeasure.mono fun _ hz ↦
          ⟨by linarith [hz.1], by linarith [hz.2]⟩))
    set s := rvValueAtRisk P' (3 / 4) (aggRisk X')
    have hs_ge : 3 ≤ s := by
      by_contra! hs_lt
      have hprob_le := measureReal_le_of_ae_imp (P := P') (A := aggRisk X' ⁻¹' Set.Iic s)
        ((hX'_m 1) measurableSet_Iic) (hae0.mono fun ω hω hle ↦ by
          rw [Set.mem_preimage, Set.mem_Iic, aggRisk_apply, Fin.sum_univ_two] at hle
          exact Set.mem_preimage.mpr (Set.mem_Iic.mpr (by linarith [hω.1])))
      rw [← map_measureReal_apply (measurable_aggRisk hX'_m) measurableSet_Iic, ← cdf_eq_real,
        hcdf', ← map_measureReal_apply (hX'_m 1) measurableSet_Iic, hmap' 1, hF1,
        map_measureReal_apply (by fun_prop) measurableSet_Iic] at hprob_le
      have hle_m := measureReal_mono (μ := unitUniformMeasure)
        (show ((fun z : ℝ ↦ 4 * z) ⁻¹' Set.Iic s : Set ℝ) ⊆ Set.Iic (s / 4) from fun _ hz ↦ by
          simp only [Set.mem_preimage, Set.mem_Iic] at hz ⊢; linarith)
      rw [← cdf_eq_real, cdf_unitUniformMeasure] at hle_m
      rcases le_or_gt (s / 4) 0 with hs0 | hs0 <;>
        [rw [min_eq_left (by linarith), max_eq_left hs0] at hle_m;
         rw [min_eq_left (by linarith), max_eq_right hs0.le] at hle_m] <;> linarith
    let E : Set Ω' := aggRisk X' ⁻¹' Set.Ioi s
    have hE_real : P'.real E = 1 / 4 := by
      rw [← map_measureReal_apply (measurable_aggRisk hX'_m) measurableSet_Ioi,
        Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf']; norm_num
    rw [marginalExpectedShortfall_apply, integral_cond_eq_inv_mul_setIntegral, hE_real]
    have hle := setIntegral_mono_ae_restrict (integrableOn_const (C := (2 : ℝ))
      (measure_ne_top P' E)) (integrable_of_ae_abs_le (hX'_m 1) 4
        (hae1.mono fun _ h ↦ by rw [abs_of_nonneg h.1]; exact h.2)).integrableOn
      ((ae_restrict_iff' ((measurable_aggRisk hX'_m) measurableSet_Ioi)).mpr
        (hae0.mono fun ω h0 hE ↦ by
          simp only [Set.mem_preimage, Set.mem_Ioi, aggRisk_apply, Fin.sum_univ_two] at hE
          linarith [h0.2]))
    rw [setIntegral_const, hE_real, smul_eq_mul] at hle; linarith
  exact ⟨hcdf_S, hmes_anti, hlow, by linarith⟩

/-- **Counterexample to $M_j^f(p) = \mathrm{MES}_p(X_{j\mid Y}^c, S_Y^c)$ in Theorem 2.1**:
for $Y \sim \mathrm{Unif}[0, 4]$, $Z \sim \mathrm{Unif}[0, 1]$ independent of $Y$, $X_1 = Y + Z$,
and $X_2 = 1 - Z$ at $p = 1 / 2$, $\mathrm{MES}_{1/2}(X_{2\mid Y}^c, S_Y^c) = 1 / 2 < 7 / 12 \le
M_2^f(1 / 2)$. -/
theorem exists_factor_factorContUpperBound_gt_condComonotone :
    let PY := unitUniformMeasure.map (fun v : ℝ ↦ 4 * v); let PZ := unitUniformMeasure
    let f : Fin 2 → ℝ → ℝ → ℝ := ![fun y z ↦ y + z, fun _ z ↦ 1 - z]
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin 2 → (ℝ × ℝ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
    let Yext : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.1.1
    let H : Fin 2 → Measure (ℝ × ℝ) := fun i ↦ Pext.map (fun ω ↦ (Xext i ω, Yext ω))
    let g : Fin 2 → ℝ → ℝ → ℝ := ![fun y z ↦ y + z, fun _ z ↦ z]
    cdf (Pext.map (aggRisk Xext)) (varRisk Pext (1 / 2) (aggRisk Xext)) = 1 / 2 ∧
    mesRisk Pext (1 / 2) (condComonotoneCoord PZ f 1) (condComonotoneAgg PZ f) = 1 / 2 ∧
    mesRisk (PY.prod PZ) (1 / 2) (fun ω ↦ g 1 ω.1 ω.2) (aggRisk fun i ω ↦ g i ω.1 ω.2) =
      7 / 12 ∧
    mesRisk Pext (1 / 2) (condComonotoneCoord PZ f 1) (condComonotoneAgg PZ f) <
      factorContUpperBound H 1 (1 / 2) := by
  intro PY PZ f Pext Xext Yext H g
  obtain ⟨hPY, hcdf_S, hmes_como, _⟩ := factor_u4_const_condAgg 1 1 f
    (fun _ ↦ map_unitUniform_one_sub) (fun y z ↦ by simp [condAgg_apply, Fin.sum_univ_two, f])
  let Xg : Fin 2 → ℝ × ℝ → ℝ := fun i p ↦ g i p.1 p.2
  have hXg_m (i : Fin 2) : Measurable (Xg i) := by fin_cases i <;> dsimp [Xg, g] <;> fun_prop
  obtain ⟨_, hcdf_q, hmes_q⟩ := u4_prod_linear_mesRisk 0 (b := 2) (by norm_num)
  have hSg : aggRisk Xg = fun p : ℝ × ℝ ↦ p.1 + 0 + 2 * p.2 := by
    ext p; simp [aggRisk_apply, Fin.sum_univ_two, Xg, g]; ring
  have hmes_g : mesRisk (PY.prod PZ) (1 / 2) (Xg 1) (aggRisk Xg) = 7 / 12 := by
    rw [show Xg 1 = Prod.snd from rfl, hSg]; exact hmes_q.trans (by norm_num)
  have hH_eq : (fun i : Fin 2 ↦ (PY.prod PZ).map (fun p ↦ (Xg i p, p.1))) = H := by
    ext1 i; fin_cases i
    · exact map_pext_pair_eq PY measurable_id measurable_id Measure.map_id Measure.map_id
        (measurable_fst.add measurable_snd)
    · exact map_pext_pair_eq PY measurable_id (by fun_prop) Measure.map_id map_unitUniform_one_sub
        measurable_snd
  have hle_up := mesRisk_le_factorContUpperBound (p := 1 / 2) Xg Prod.fst hXg_m measurable_fst 1
    (by norm_num) (integrable_of_ae_abs_le (hXg_m 1) 1 (ae_snd_mem_Ioo_prod.mono fun _ hp ↦ by
      simp [Xg, g, abs_of_pos hp.1, hp.2.le])) (by rwa [hSg])
  rw [hH_eq, hmes_g] at hle_up; exact ⟨hcdf_S, hmes_como, hmes_g, by linarith⟩

/-- **Counterexample to $\mathrm{MES}_p(X_{j\mid Y}^c, S_Y^a) \le m_j^f(p)$ in Theorem 2.1**:
for $Y \sim \mathrm{Unif}[0, 4]$, $Z \sim \mathrm{Unif}[0, 1]$ independent of $Y$, $d = 3$, and
`f` built from `uniformMixingCopula`, $m_2^f(1 / 2) \le 11 / 24 < 1 / 2 =
\mathrm{MES}_{1/2}(X_{2\mid Y}^c, S_Y^a)$. -/
theorem exists_factor_condAntimonotone_gt_factorContLowerBound :
    let PY := unitUniformMeasure.map (fun v : ℝ ↦ 4 * v); let PZ := unitUniformMeasure
    let f : Fin 3 → ℝ → ℝ → ℝ := ![fun y z ↦ y + uniformMixingCopula 0 z,
      fun _ z ↦ uniformMixingCopula 1 z, fun _ z ↦ uniformMixingCopula 2 z]
    let Pext := (PY.prod PZ).prod unitUniformMeasure
    let Xext : Fin 3 → (ℝ × ℝ) × ℝ → ℝ := fun i ω ↦ f i ω.1.1 ω.1.2
    let Yext : (ℝ × ℝ) × ℝ → ℝ := fun ω ↦ ω.1.1
    let H : Fin 3 → Measure (ℝ × ℝ) := fun i ↦ Pext.map (fun ω ↦ (Xext i ω, Yext ω))
    let g : Fin 3 → ℝ → ℝ → ℝ := ![fun y z ↦ y + (1 - z), fun _ z ↦ z, fun _ z ↦ 1 - z]
    cdf (Pext.map (aggRisk Xext)) (varRisk Pext (1 / 2) (aggRisk Xext)) = 1 / 2 ∧
    mesRisk Pext (1 / 2) (condComonotoneCoord PZ f 1) (condAntimonotoneAgg PZ f) = 1 / 2 ∧
    mesRisk (PY.prod PZ) (1 / 2) (fun ω ↦ g 1 ω.1 ω.2) (aggRisk fun i ω ↦ g i ω.1 ω.2) =
      11 / 24 ∧
    factorContLowerBound H 1 (1 / 2) <
      mesRisk Pext (1 / 2) (condComonotoneCoord PZ f 1) (condAntimonotoneAgg PZ f) := by
  intro PY PZ f Pext Xext Yext H g
  obtain ⟨hPY, hcdf_S, _, hmes_anti⟩ := factor_u4_const_condAgg 1 (3 / 2) f
    (fun _ ↦ uniformMixingCopula_map_eq 1) (fun y z ↦ by
      have hsum := uniformMixingCopula_sum_eq z; rw [aggRisk_apply, Fin.sum_univ_three] at hsum
      simp only [condAgg_apply, Fin.sum_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; linarith)
  let Xg : Fin 3 → ℝ × ℝ → ℝ := fun i p ↦ g i p.1 p.2
  have hXg_m (i : Fin 3) : Measurable (Xg i) := by fin_cases i <;> dsimp [Xg, g] <;> fun_prop
  obtain ⟨_, hcdf_q, hmes_q⟩ := u4_prod_linear_mesRisk 2 (b := -1) (by norm_num)
  have hSg : aggRisk Xg = fun p : ℝ × ℝ ↦ p.1 + 2 + (-1) * p.2 := by
    ext p; simp [aggRisk_apply, Fin.sum_univ_three, Xg, g]; ring
  have hmes_g : mesRisk (PY.prod PZ) (1 / 2) (Xg 1) (aggRisk Xg) = 11 / 24 := by
    rw [show Xg 1 = Prod.snd from rfl, hSg]; exact hmes_q.trans (by norm_num)
  have hH_eq : (fun i : Fin 3 ↦ (PY.prod PZ).map (fun p ↦ (Xg i p, p.1))) = H := by
    ext1 i; let um := uniformMixingCopula_measurable; let umap := uniformMixingCopula_map_eq
    fin_cases i
    · exact map_pext_pair_eq PY (by fun_prop) (um 0) map_unitUniform_one_sub (umap 0)
        (measurable_fst.add measurable_snd)
    · exact map_pext_pair_eq PY measurable_id (um 1) Measure.map_id (umap 1) measurable_snd
    · exact map_pext_pair_eq PY (by fun_prop) (um 2) map_unitUniform_one_sub (umap 2)
        measurable_snd
  have hle_low := factorContLowerBound_le_mesRisk (p := 1 / 2) Xg Prod.fst hXg_m measurable_fst 1
    (by norm_num) (integrable_of_ae_abs_le (hXg_m 1) 1 (ae_snd_mem_Ioo_prod.mono fun _ hp ↦ by
      simp [Xg, g, abs_of_pos hp.1, hp.2.le])) (by rwa [hSg])
  rw [hH_eq, hmes_g] at hle_low; exact ⟨hcdf_S, hmes_anti, hmes_g, by linarith⟩

end CrossLinkCounterexamples

/-! ### 2. Example 2.1: Discrete Uniform Risks on `Fin 5` -/

section DiscreteExample21

/-- Uniform probability measure on `Fin 5`, assigning mass `1 / 5` to each state. -/
def unifFin5 : Measure (Fin 5) := (5 : ℝ≥0∞)⁻¹ • Measure.count
lemma unifFin5_def : unifFin5 = (5 : ℝ≥0∞)⁻¹ • Measure.count := rfl

/-- First discrete uniform risk $X_1(k) = 2 - k \in \{2, 1, 0, -1, -2\}$ in Example 2.1. -/
def discreteExX₁ (k : Fin 5) : ℝ := 2 - (k : ℝ)
@[simp] lemma discreteExX₁_apply (k : Fin 5) : discreteExX₁ k = 2 - (k : ℝ) := rfl

/-- Second discrete uniform risk $X_2(k) = -1 + 2k \in \{-1, 1, 3, 5, 7\}$ in Example 2.1. -/
def discreteExX₂ (k : Fin 5) : ℝ := -1 + 2 * (k : ℝ)
@[simp] lemma discreteExX₂_apply (k : Fin 5) : discreteExX₂ k = -1 + 2 * (k : ℝ) := rfl

local instance instIsProbabilityMeasureUnifFin5 : IsProbabilityMeasure unifFin5 := ⟨by
  rw [unifFin5_def, smul_apply, smul_eq_mul,
    Measure.count_apply_finite _ (Set.finite_univ (α := Fin 5)), Set.Finite.toFinset_univ,
    Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    ENNReal.inv_mul_cancel (by norm_num) (by simp)]⟩

private lemma integral_unifFin5 (g : Fin 5 → ℝ) :
    ∫ k, g k ∂unifFin5 = ∑ k : Fin 5, (1 / 5 : ℝ) * g k := by
  rw [integral_fintype Integrable.of_finite]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_def, unifFin5_def, smul_apply,
    Measure.count_singleton' MeasurableSet.of_discrete, smul_eq_mul]; norm_num

private lemma unifFin5_real_set (s : Set (Fin 5)) :
    unifFin5.real s = ∑ k : Fin 5, (1 / 5 : ℝ) * s.indicator 1 k := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_unifFin5]

private lemma cdf_map_unifFin5 (g : Fin 5 → ℝ) (x : ℝ) :
    cdf (unifFin5.map g) x = ((if g 0 ≤ x then 1 else 0) + (if g 1 ≤ x then 1 else 0) +
      (if g 2 ≤ x then 1 else 0) + (if g 3 ≤ x then 1 else 0) +
      (if g 4 ≤ x then 1 else 0)) / 5 := by
  rw [cdf_eq_real, map_measureReal_apply Measurable.of_discrete measurableSet_Iic,
    unifFin5_real_set, Fin.sum_univ_five]
  have h (k : Fin 5) : (1 / 5 : ℝ) * (g ⁻¹' Set.Iic x).indicator 1 k =
      (if g k ≤ x then (1 : ℝ) else 0) / 5 := by by_cases hk : g k ≤ x <;> simp [hk]
  simp only [h]; ring

private abbrev ltCount5 (g : Fin 5 → ℝ) (v : ℝ) : ℝ :=
  ((if g 0 < v then 1 else 0) + (if g 1 < v then 1 else 0) + (if g 2 < v then 1 else 0) +
    (if g 3 < v then 1 else 0) + (if g 4 < v then 1 else 0)) / 5

private lemma quantile_map_unifFin5_eq (g : Fin 5 → ℝ) {u v : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hle : u ≤ cdf (unifFin5.map g) v) (hlt : ltCount5 g v < u) :
    (unifFin5.map g).quantile u = v := by
  have : IsProbabilityMeasure (unifFin5.map g) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine le_antisymm ((Measure.quantile_le_iff _ hu.1 hu.2).mpr hle) (le_of_not_gt fun hq ↦ ?_)
  have h1 := Measure.le_cdf_quantile (unifFin5.map g) hu.2; rw [cdf_map_unifFin5] at h1
  have hstep (k : Fin 5) : (if g k ≤ (unifFin5.map g).quantile u then (1 : ℝ) else 0) ≤
      if g k < v then 1 else 0 := by split_ifs <;> linarith
  dsimp only [ltCount5] at hlt; linarith [hstep 0, hstep 1, hstep 2, hstep 3, hstep 4]

private lemma setIntegral_Ioo_two_step {a m b c₁ c₂ : ℝ} (ham : a < m) (hmb : m < b) {f : ℝ → ℝ}
    (h1 : ∀ u ∈ Set.Ioo a m, f u = c₁) (h2 : ∀ u ∈ Set.Ioo m b, f u = c₂) :
    ∫ u in Set.Ioo a b, f u = c₁ * (m - a) + c₂ * (b - m) := by
  have hi1 : IntegrableOn f (Set.Ioc a m) :=
    ((integrableOn_const (C := c₁) (by simp : volume (Set.Ioo a m) ≠ ⊤)).congr_fun
      (fun u hu ↦ (h1 u hu).symm) measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hi2 : IntegrableOn f (Set.Ioo m b) :=
    (integrableOn_const (C := c₂) (by simp : volume (Set.Ioo m b) ≠ ⊤)).congr_fun
      (fun u hu ↦ (h2 u hu).symm) measurableSet_Ioo
  rw [← Set.Ioc_union_Ioo_eq_Ioo ham.le hmb,
    setIntegral_union (Set.disjoint_left.mpr
      fun _ (hx : _ ∈ Set.Ioc a m) (hy : _ ∈ Set.Ioo m b) ↦ not_lt_of_ge hx.2 hy.1)
      measurableSet_Ioo hi1 hi2, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo h1, setIntegral_congr_fun measurableSet_Ioo h2,
    setIntegral_const, setIntegral_const, Measure.real, Measure.real, Real.volume_Ioo,
    Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ham.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hmb.le)]; ring

private lemma unifFin5_map_eq_of_perm {g₁ g₂ : Fin 5 → ℝ}
    (h : g₁ 0 = g₂ 2 ∧ g₁ 1 = g₂ 1 ∧ g₁ 2 = g₂ 4 ∧ g₁ 3 = g₂ 0 ∧ g₁ 4 = g₂ 3 ∨
         g₁ 0 = g₂ 0 ∧ g₁ 1 = g₂ 1 ∧ g₁ 2 = g₂ 3 ∧ g₁ 3 = g₂ 2 ∧ g₁ 4 = g₂ 4) :
    unifFin5.map g₁ = unifFin5.map g₂ := by
  have : IsProbabilityMeasure (unifFin5.map g₁) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (unifFin5.map g₂) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_map_unifFin5, cdf_map_unifFin5]
  rcases h with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩ <;>
    rw [h0, h1, h2, h3, h4] <;> ring

private lemma unifFin5_var3_mes {g x₂ : Fin 5 → ℝ} (hc : cdf (unifFin5.map g) 3 = 3 / 5)
    (hl : ltCount5 g 3 < 3 / 5) :
    cdf (unifFin5.map g) (varRisk unifFin5 (3 / 5) g) = 3 / 5 ∧
    mesRisk unifFin5 (3 / 5) x₂ g = (unifFin5.real (g ⁻¹' Set.Ioi 3))⁻¹ *
      ∑ k : Fin 5, (1 / 5 : ℝ) * (g ⁻¹' Set.Ioi 3).indicator x₂ k := by
  have hv : varRisk unifFin5 (3 / 5) g = 3 := by
    rw [varRisk_apply]; exact quantile_map_unifFin5_eq g (by norm_num) hc.ge hl
  refine ⟨by rw [hv, hc], ?_⟩
  rw [mesRisk_apply, ← varRisk_def, hv, integral_cond_eq_inv_mul_setIntegral,
    ← integral_indicator MeasurableSet.of_discrete, integral_unifFin5]

/-- **Example 2.1 (Discrete uniform risks at $p = 3 / 5$)**:
for $X_1 \sim \mathrm{Unif}\{-2, -1, 0, 1, 2\}$ and $X_2 \sim \mathrm{Unif}\{-1, 1, 3, 5, 7\}$,
$\mathrm{MES}_{3/5}(X_2^c, S^a) = 0$, $M_2^{\mathrm{cont}}(3 / 5) = 6$, and re-pairing to
$X_1' = (0, 1, -2, 2, -1)$, $X_2' = (-1, 1, 5, 3, 7)$ achieves $m_2^{\mathrm{cont}}(3 / 5) = 5$.
-/
theorem example21_discrete_bounds :
    let F : Fin 2 → Measure ℝ := ![unifFin5.map discreteExX₁, unifFin5.map discreteExX₂]
    let S := aggRisk ![discreteExX₁, discreteExX₂]
    let X₁' : Fin 5 → ℝ := ![0, 1, -2, 2, -1]; let X₂' : Fin 5 → ℝ := ![-1, 1, 5, 3, 7]
    let S' := aggRisk ![X₁', X₂']
    cdf (unifFin5.map S) (varRisk unifFin5 (3 / 5) S) = 3 / 5 ∧
    mesRisk unitUniformMeasure (3 / 5) (F 1).quantile
      (fun u ↦ (unifFin5.map S).quantile (1 - u)) = 0 ∧
    mesRisk unifFin5 (3 / 5) discreteExX₂ S = 6 ∧ unconstrainedContUpperBound F 1 (3 / 5) = 6 ∧
    unifFin5.map X₁' = F 0 ∧ unifFin5.map X₂' = F 1 ∧
    cdf (unifFin5.map S') (varRisk unifFin5 (3 / 5) S') = 3 / 5 ∧
    mesRisk unifFin5 (3 / 5) X₂' S' = 5 ∧ unconstrainedContLowerBound F 1 (3 / 5) = 5 := by
  intro F S X₁' X₂' S'
  have : ∀ i : Fin 2, IsProbabilityMeasure (F i) := fun i ↦ by
    fin_cases i <;> exact (Measure.isProbabilityMeasure_map_iff
      Measurable.of_discrete.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (unifFin5.map S) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  obtain ⟨hcdf_S, hmes6_raw⟩ := unifFin5_var3_mes (g := S) (x₂ := discreteExX₂)
    (by rw [cdf_map_unifFin5]; norm_num [S, aggRisk_apply, Fin.sum_univ_two, discreteExX₁_apply,
        discreteExX₂_apply])
    (by norm_num [ltCount5, S, aggRisk_apply, Fin.sum_univ_two, discreteExX₁_apply,
        discreteExX₂_apply])
  have hmes6 : mesRisk unifFin5 (3 / 5) discreteExX₂ S = 6 := by
    rw [hmes6_raw, unifFin5_real_set, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [Set.indicator_apply, S, aggRisk_apply, Fin.sum_univ_two, discreteExX₁_apply,
      discreteExX₂_apply]
  have hqX₂ (v : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
      (hle : b ≤ cdf (unifFin5.map discreteExX₂) v) (hlt : ltCount5 discreteExX₂ v ≤ a) :
      ∀ u ∈ Set.Ioo a b, (unifFin5.map discreteExX₂).quantile u = v :=
    fun _ hu ↦ quantile_map_unifFin5_eq discreteExX₂
      ⟨ha.trans_lt hu.1, hu.2.trans_le hb⟩ (hu.2.le.trans hle) (hlt.trans_lt hu.1)
  have hF1_eq : F 1 = unifFin5.map discreteExX₂ := rfl
  have hF1_int : Integrable id (F 1) := (integrable_map_measure aestronglyMeasurable_id
    Measurable.of_discrete.aemeasurable).mpr Integrable.of_finite
  have hanti0 : mesRisk unitUniformMeasure (3 / 5) (F 1).quantile
      (fun u ↦ (unifFin5.map S).quantile (1 - u)) = 0 := by
    rw [mesRisk_antimonotone_quantile_eq (by norm_num)
        (by simpa only [varRisk_apply] using hcdf_S), hF1_eq,
      show (1 - 3 / 5 : ℝ) = 2 / 5 by norm_num, setIntegral_Ioo_two_step (m := 1 / 5)
        (by norm_num) (by norm_num) (hqX₂ (-1) le_rfl (by norm_num)
          (by rw [cdf_map_unifFin5]; norm_num [discreteExX₂_apply])
          (by norm_num [ltCount5, discreteExX₂_apply]))
        (hqX₂ 1 (by norm_num) (by norm_num)
          (by rw [cdf_map_unifFin5]; norm_num [discreteExX₂_apply])
          (by norm_num [ltCount5, discreteExX₂_apply]))]; norm_num
  have hup6 : unconstrainedContUpperBound F 1 (3 / 5) = 6 := by
    have hmem6 : (6 : ℝ) ∈ unconstrainedContMesSet F 1 (3 / 5) :=
      ⟨Fin 5, inferInstance, unifFin5, inferInstance, ![discreteExX₁, discreteExX₂],
        fun _ ↦ Measurable.of_discrete, fun i ↦ by fin_cases i <;> rfl, by rwa [← varRisk_def],
        hmes6.symm.trans (mesRisk_def _ _ _ _)⟩
    have hes6 : (1 - (3 / 5 : ℝ))⁻¹ * ∫ u in Set.Ioo (3 / 5) 1, (F 1).quantile u = 6 := by
      rw [hF1_eq, setIntegral_Ioo_two_step (m := 4 / 5) (by norm_num) (by norm_num)
        (hqX₂ 5 (by norm_num) (by norm_num)
          (by rw [cdf_map_unifFin5]; norm_num [discreteExX₂_apply])
          (by norm_num [ltCount5, discreteExX₂_apply]))
        (hqX₂ 7 (by norm_num) le_rfl (by rw [cdf_map_unifFin5]; norm_num [discreteExX₂_apply])
          (by norm_num [ltCount5, discreteExX₂_apply]))]; norm_num
    rw [unconstrainedContUpperBound_def]
    refine le_antisymm (csSup_le ⟨6, hmem6⟩ fun r ⟨Ω, mΩ, P, hP, X, hX, hmap, hcdf, hr⟩ ↦ ?_)
      (le_csSup (unconstrainedContMesSet_bddAbove F 1 (by norm_num) hF1_int) hmem6); subst hr
    have hle := mesRisk_le_esRisk_of_cdf_eq (integrable_of_map_eq_id (hX 1) (hmap 1) hF1_int)
      (measurable_aggRisk hX) (by norm_num) hcdf
    rwa [esRisk_apply, hmap 1, hes6, mesRisk_def] at hle
  have hlaw1' : unifFin5.map X₁' = F 0 := unifFin5_map_eq_of_perm
    (Or.inl ⟨by norm_num [X₁'], by norm_num [X₁'], by norm_num [X₁'], by norm_num [X₁'],
      by norm_num [X₁']⟩)
  have hlaw2' : unifFin5.map X₂' = F 1 := unifFin5_map_eq_of_perm
    (Or.inr ⟨by norm_num [X₂'], by norm_num [X₂'], by norm_num [X₂'], by norm_num [X₂'],
      by norm_num [X₂']⟩)
  obtain ⟨hcdf_S', hmes5_raw⟩ := unifFin5_var3_mes (g := S') (x₂ := X₂')
    (by rw [cdf_map_unifFin5]; norm_num [S', aggRisk_apply, Fin.sum_univ_two, X₁', X₂'])
    (by norm_num [ltCount5, S', aggRisk_apply, Fin.sum_univ_two, X₁', X₂'])
  have hmes5 : mesRisk unifFin5 (3 / 5) X₂' S' = 5 := by
    rw [hmes5_raw, unifFin5_real_set, Fin.sum_univ_five, Fin.sum_univ_five]
    norm_num [Set.indicator_apply, S', aggRisk_apply, Fin.sum_univ_two, X₁', X₂']
  have hlow5 : unconstrainedContLowerBound F 1 (3 / 5) = 5 := by
    have hmem5 : (5 : ℝ) ∈ unconstrainedContMesSet F 1 (3 / 5) :=
      ⟨Fin 5, inferInstance, unifFin5, inferInstance, ![X₁', X₂'], fun _ ↦ Measurable.of_discrete,
        fun i ↦ by fin_cases i; · exact hlaw1'
                   · exact hlaw2',
        by rwa [← varRisk_def], hmes5.symm.trans (mesRisk_def _ _ _ _)⟩
    rw [unconstrainedContLowerBound_def]
    refine le_antisymm
      (csInf_le (unconstrainedContMesSet_bddBelow F 1 (by norm_num) hF1_int) hmem5)
      (le_csInf ⟨5, hmem5⟩ fun r ⟨Ω, mΩ, P, hP, X, hX, hmap, hcdf, hr⟩ ↦ ?_); subst hr
    have hae0 : ∀ᵐ ω ∂P, X 0 ω ∈ Set.Icc (-2 : ℝ) 2 := ae_of_ae_map (hX 0).aemeasurable (by
      rw [hmap 0, show F 0 = unifFin5.map discreteExX₁ from rfl]
      exact (ae_map_iff Measurable.of_discrete.aemeasurable measurableSet_Icc).mpr
        (ae_of_all _ fun k ↦ by fin_cases k <;> norm_num [discreteExX₁_apply]))
    let supp : Set ℝ := {-1, 1, 3, 5, 7}
    have hae1 : ∀ᵐ ω ∂P, X 1 ω ∈ supp := ae_of_ae_map (hX 1).aemeasurable (by
      rw [hmap 1, hF1_eq]; exact (ae_map_iff Measurable.of_discrete.aemeasurable
        (by simp [supp] : MeasurableSet supp)).mpr
          (ae_of_all _ fun k ↦ by fin_cases k <;> simp [discreteExX₂_apply] <;> norm_num))
    have hX1_int : Integrable (X 1) P := integrable_of_map_eq_id (hX 1) (hmap 1) hF1_int
    set s := rvValueAtRisk P (3 / 5) (aggRisk X); let E : Set Ω := aggRisk X ⁻¹' Set.Ioi s
    have hE_m : MeasurableSet E := (measurable_aggRisk hX) measurableSet_Ioi
    have hE_real : P.real E = 2 / 5 := by
      rw [← map_measureReal_apply (measurable_aggRisk hX) measurableSet_Ioi,
        Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf]; norm_num
    have hprob (A : Set ℝ) (hA : MeasurableSet A) :
        P.real (X 1 ⁻¹' A) = ∑ k : Fin 5, (1 / 5 : ℝ) * (discreteExX₂ ⁻¹' A).indicator 1 k := by
      rw [← map_measureReal_apply (hX 1) hA, hmap 1, hF1_eq,
        map_measureReal_apply Measurable.of_discrete hA, unifFin5_real_set]
    have hprob7 : P.real (X 1 ⁻¹' {(7 : ℝ)}) = 1 / 5 := by
      rw [hprob _ (measurableSet_singleton 7), Fin.sum_univ_five]
      norm_num [Set.indicator_apply, discreteExX₂_apply]
    have hprob57 : P.real (X 1 ⁻¹' Set.Ici (5 : ℝ)) = 2 / 5 := by
      rw [hprob _ measurableSet_Ici, Fin.sum_univ_five]
      norm_num [Set.indicator_apply, discreteExX₂_apply]
    rw [marginalExpectedShortfall_apply, integral_cond_eq_inv_mul_setIntegral, hE_real]
    suffices hset : 2 ≤ ∫ ω in E, X 1 ω ∂P by linarith
    rcases lt_or_ge s 3 with hs3 | hs3
    · let B : Set Ω := X 1 ⁻¹' Set.Ici (5 : ℝ) ∩ X 0 ⁻¹' Set.Icc (-2 : ℝ) 2
      have hB_ae : (B : Set Ω) =ᵐ[P] X 1 ⁻¹' Set.Ici (5 : ℝ) :=
        hae0.mono fun _ h0 ↦ ⟨And.left, fun h5 ↦ ⟨h5, h0⟩⟩
      rw [Measure.restrict_congr_set ((ae_eq_of_subset_of_measureReal_eq (A := B)
        (fun _ ⟨h5, h0⟩ ↦ by
          simp only [E, Set.mem_preimage, Set.mem_Ioi, aggRisk_apply, Fin.sum_univ_two]
          simp only [Set.mem_preimage, Set.mem_Ici] at h5; linarith [h0.1])
        (((hX 1) measurableSet_Ici).inter ((hX 0) measurableSet_Icc))
        ((measureReal_congr hB_ae).trans (hprob57.trans hE_real.symm))).symm.trans hB_ae)]
      have hle := setIntegral_mono_on (integrableOn_const (C := (5 : ℝ)) (measure_ne_top P _))
        hX1_int.integrableOn ((hX 1) measurableSet_Ici) fun _ hω ↦ hω
      rw [setIntegral_const, hprob57, smul_eq_mul] at hle; linarith
    · rcases lt_or_ge s 5 with hs5 | hs5
      · let A7 : Set Ω := X 1 ⁻¹' {(7 : ℝ)}
        have hA7_m : MeasurableSet A7 := (hX 1) (measurableSet_singleton 7)
        have hX1_sub_int : Integrable (fun ω ↦ X 1 ω - 3) P :=
          hX1_int.sub (integrable_const 3)
        have hle := integral_mono_ae ((integrable_const (4 : ℝ)).indicator hA7_m)
          (hX1_sub_int.indicator hE_m) (by
            filter_upwards [hae0, hae1] with ω h0 h1
            simp only [supp, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            by_cases h7 : ω ∈ A7
            · have hωE : ω ∈ E := by
                simp only [E, A7, Set.mem_preimage, Set.mem_Ioi, Set.mem_singleton_iff,
                  aggRisk_apply, Fin.sum_univ_two] at h7 ⊢; linarith [h0.1]
              simp only [Set.indicator_of_mem h7, Set.indicator_of_mem hωE]
              simp only [A7, Set.mem_preimage, Set.mem_singleton_iff] at h7; linarith
            · simp only [Set.indicator_of_notMem h7]; by_cases hωE : ω ∈ E
              · simp only [Set.indicator_of_mem hωE]
                simp only [E, Set.mem_preimage, Set.mem_Ioi, aggRisk_apply,
                  Fin.sum_univ_two] at hωE
                rcases h1 with h | h | h | h | h <;> linarith [h0.2]
              · simp [Set.indicator_of_notMem hωE])
        rw [integral_indicator hA7_m, setIntegral_const, smul_eq_mul, hprob7,
          integral_indicator hE_m, integral_sub hX1_int.integrableOn
            (integrableOn_const (C := (3 : ℝ)) (measure_ne_top P E)),
          setIntegral_const, smul_eq_mul, hE_real] at hle; linarith
      · have hle := setIntegral_mono_ae_restrict (integrableOn_const (C := (5 : ℝ))
          (measure_ne_top P E)) hX1_int.integrableOn ((ae_restrict_iff' hE_m).mpr (by
            filter_upwards [hae0, hae1] with ω h0 h1 hωE
            simp only [E, Set.mem_preimage, Set.mem_Ioi, aggRisk_apply, Fin.sum_univ_two] at hωE
            simp only [supp, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            rcases h1 with h | h | h | h | h <;> linarith [h0.2]))
        rw [setIntegral_const, hE_real, smul_eq_mul] at hle; linarith
  exact ⟨hcdf_S, hanti0, hmes6, hup6, hlaw1', hlaw2', hcdf_S', hmes5, hlow5⟩

end DiscreteExample21

/-! ### 3. Example 2.4: Factor-Model Conditional Lower Bound Examples -/

section Example24

/-- **Example 2.4 Part (1) (antimonotonic shock benchmark)**: for $P = \mathrm{Unif}[0, 1]^2$,
$X_0(y, u) = y + u$, $X_1(y, u) = y + (1 - u)$, and $p \in (0, 1)$, $F_S(\mathrm{VaR}_p(S)) = p$
and $\mathrm{MES}_p(X_j, S) = (1 + p) / 2 + 1 / 2$. -/
theorem example24_part1_antimonotone_mesRisk (j : Fin 2) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := unitUniformMeasure.prod unitUniformMeasure
    let X : Fin 2 → ℝ × ℝ → ℝ := ![fun ω ↦ ω.1 + ω.2, fun ω ↦ ω.1 + (1 - ω.2)]
    cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p ∧
    mesRisk P p (X j) (aggRisk X) = (1 + p) / 2 + 1 / 2 := by
  intro P X
  have hS_eq : aggRisk X = (fun y : ℝ ↦ 2 * y + 1) ∘ Prod.fst := by
    ext ω; simp [aggRisk_apply, Fin.sum_univ_two, X]; ring
  have hS_map : P.map (aggRisk X) = unitUniformMeasure.map (fun y : ℝ ↦ 2 * y + 1) := by
    rw [hS_eq, ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  have hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p := by
    have : NullSingletonClass (P.map (aggRisk X)) := hS_map ▸
      nullSingletonClass_map_unitUniform_of_inj (by fun_prop) fun _ _ h ↦ by linarith
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hvar : rvValueAtRisk P p (aggRisk X) = 2 * p + 1 := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, hS_map, Measure.quantile_map_of_monotone
      (fun _ _ h ↦ by linarith) (by fun_prop) hp.1 hp.2, quantile_unitUniform_Ioo hp]
  have hXj_m : Measurable (X j) := by fin_cases j <;> dsimp [X] <;> fun_prop
  have hpre : (aggRisk X ⁻¹' Set.Ioi (2 * p + 1) : Set (ℝ × ℝ)) =ᵐ[P] Set.Ioo p 1 ×ˢ Set.univ :=
    ae_mem_Ioo_u2.mono fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true,
        hS_eq, Function.comp_apply]
      exact ⟨fun h ↦ ⟨by linarith, hω.1.2⟩, fun ⟨h, _⟩ ↦ by linarith⟩
  have hX_int : IntegrableOn (X j) (Set.Ioo p 1 ×ˢ Set.univ) P :=
    (integrable_of_ae_abs_le hXj_m 2 (ae_mem_Ioo_u2.mono fun ω hω ↦ by
      fin_cases j <;> dsimp [X] <;> [rw [abs_of_nonneg (by linarith [hω.1.1, hω.2.1])];
        rw [abs_of_nonneg (by linarith [hω.1.1, hω.2.2])]] <;>
        linarith [hω.1.2, hω.2.1, hω.2.2])).integrableOn
  have hinner (y : ℝ) : ∫ u in Set.univ, X j (y, u) ∂unitUniformMeasure = y + 1 / 2 := by
    rw [Measure.restrict_univ]; fin_cases j <;> dsimp [X]
    · rw [integral_add (integrable_const y) (by rw [unitUniformMeasure_def]; exact
          continuous_id.continuousOn.integrableOn_Icc), integral_const,
        integral_unitUniformMeasure, integral_id]; norm_num
    · have h := integral_map (μ := unitUniformMeasure)
        (by fun_prop : Measurable fun u : ℝ ↦ 1 - u).aemeasurable
        (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
      rw [map_unitUniform_one_sub] at h
      rw [integral_add (integrable_const y) (by rw [unitUniformMeasure_def]; exact
          (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc),
        integral_const, ← h, integral_unitUniformMeasure, integral_id]; simp
  refine ⟨hcdf, ?_⟩
  rw [mesRisk_apply, hvar, cond_congr_ae hpre, integral_cond_eq_inv_mul_setIntegral,
    show P.real (Set.Ioo p 1 ×ˢ Set.univ) = 1 - p from by
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def,
        unitUniform_real_Ioo hp.1.le hp.2.le le_rfl],
    setIntegral_prod (X j) hX_int, setIntegral_congr_fun measurableSet_Ioo (fun y _ ↦ hinner y),
    unitUniformMeasure_eq_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hp.1.le le_rfl), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hp.2.le,
    intervalIntegral.integral_add intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    integral_id, intervalIntegral.integral_const]
  simp only [one_pow, smul_eq_mul]; field_simp [sub_ne_zero.mpr hp.2.ne']; ring

/-- **Example 2.4 Part (1) (strict gap for independent shocks for all $p \in (0, 1)$)**: for
independent $Y \sim \mathrm{Unif}[0, 1]$ and $Z \sim \mathrm{Unif}[0, 1]^2$ with
$f_0(y, z) = y + z_1$, $f_1(y, z) = y + z_2$,
$\mathrm{MES}_p(X_{j\mid Y}^c, S_Y^a) < (1 + p) / 2 + 1 / 2$. -/
theorem example24_part1_condAntimonotone_lt (j : Fin 2) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let PZ := unitUniformMeasure.prod unitUniformMeasure
    let f : Fin 2 → ℝ → ℝ × ℝ → ℝ := ![fun y z ↦ y + z.1, fun y z ↦ y + z.2]
    let Pext := (unitUniformMeasure.prod PZ).prod unitUniformMeasure
    mesRisk Pext p (condComonotoneCoord PZ f j) (condAntimonotoneAgg PZ f) <
      (1 + p) / 2 + 1 / 2 := by
  intro PZ f Pext; let U2 := unitUniformMeasure.prod unitUniformMeasure
  let νT := U2.map (fun z : ℝ × ℝ ↦ z.1 + z.2)
  have hsum_m : Measurable (fun z : ℝ × ℝ ↦ z.1 + z.2) := measurable_fst.add measurable_snd
  have : IsProbabilityMeasure νT :=
    (Measure.isProbabilityMeasure_map_iff hsum_m.aemeasurable).mpr inferInstance
  let q : ℝ → ℝ := νT.quantile; have hq_m : Measurable q := Measure.measurable_quantile νT
  let Sa : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + q (1 - p.2); have hSa_m : Measurable Sa := by fun_prop
  have : IsProbabilityMeasure (U2.map Sa) :=
    (Measure.isProbabilityMeasure_map_iff hSa_m.aemeasurable).mpr inferInstance
  have hns_unit (x : ℝ) : unitUniformMeasure {x} = 0 := by
    rw [unitUniformMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have : NullSingletonClass (U2.map Sa) := ⟨fun r ↦ by
    dsimp only [U2]
    rw [Measure.map_apply hSa_m (measurableSet_singleton r),
      ← Measure.prod_swap (μ := unitUniformMeasure) (ν := unitUniformMeasure),
      Measure.map_apply measurable_swap (hSa_m (measurableSet_singleton r)),
      Measure.prod_apply (measurable_swap (hSa_m (measurableSet_singleton r)))]
    have hzero : ∀ u : ℝ,
        unitUniformMeasure (Prod.mk u ⁻¹' (Prod.swap ⁻¹' (Sa ⁻¹' {r}))) = 0 := fun u ↦ by
      have hset : Prod.mk u ⁻¹' (Prod.swap ⁻¹' (Sa ⁻¹' {r})) = {(r - q (1 - u)) / 2} := by
        ext y; simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_singleton_iff, Sa]
        constructor <;> intro h <;> linarith
      rw [hset, hns_unit]
    simp_rw [hzero]; simp⟩
  set v := rvValueAtRisk U2 p Sa
  have hcdf_v : cdf (U2.map Sa) v = p :=
    cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hpos_Sa : U2 (Sa ⁻¹' Set.Ioi v) ≠ 0 := pos_Ioi_varRisk_of_cdf_eq hSa_m hp hcdf_v
  have hv_real : U2.real (Sa ⁻¹' Set.Ioi v) = 1 - p := by
    rw [← map_measureReal_apply hSa_m measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf_v]
  let πU : (ℝ × (ℝ × ℝ)) × ℝ → ℝ × ℝ := Prod.map Prod.fst id
  have hπU_law : Pext.map πU = U2 := by
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hae_coord : condComonotoneCoord PZ f j =ᵐ[Pext] (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ πU :=
    ae_snd_mem_Ioo_prod.mono fun ω hω ↦ by
      have hmap_j : PZ.map (f j ω.1.1) = unitUniformMeasure.map (fun w : ℝ ↦ ω.1.1 + w) := by
        fin_cases j <;> [change PZ.map ((fun w : ℝ ↦ ω.1.1 + w) ∘ Prod.fst) = _;
          change PZ.map ((fun w : ℝ ↦ ω.1.1 + w) ∘ Prod.snd) = _] <;>
          [rw [← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod];
           rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod]] <;>
          rw [measure_univ, one_smul]
      rw [condComonotoneCoord_apply, hmap_j, Measure.quantile_map_of_monotone
        (fun _ _ h ↦ by linarith) (by fun_prop) hω.1 hω.2, quantile_unitUniform_Ioo hω]; rfl
  have hae_agg : condAntimonotoneAgg PZ f =ᵐ[Pext] Sa ∘ πU :=
    ae_snd_mem_Ioo_prod.mono fun ω hω ↦ by
      rw [condAntimonotoneAgg_apply, show PZ.map (condAgg f ω.1.1) =
          νT.map (fun w : ℝ ↦ 2 * ω.1.1 + w) from by
          rw [show condAgg f ω.1.1 = (fun w : ℝ ↦ 2 * ω.1.1 + w) ∘ (fun z : ℝ × ℝ ↦ z.1 + z.2)
              from by ext z; simp [condAgg_apply, Fin.sum_univ_two, f]; ring,
            ← Measure.map_map (by fun_prop) hsum_m],
        Measure.quantile_map_of_monotone (fun _ _ h ↦ by linarith) (by fun_prop)
          (sub_pos.mpr hω.2) (sub_lt_self 1 hω.1)]; rfl
  rw [mesRisk_congr_ae_pair hae_coord hae_agg,
    mesRisk_comp_hasLaw (Measurable.prodMap measurable_fst measurable_id) hπU_law
      (fun p : ℝ × ℝ ↦ p.1 + p.2) Sa (by fun_prop) hSa_m]
  have h1_int : Integrable (Prod.fst : ℝ × ℝ → ℝ) U2 :=
    integrable_of_ae_abs_le measurable_fst 1 (ae_mem_Ioo_u2.mono fun z hz ↦ by
      rw [abs_of_pos hz.1.1]; exact hz.1.2.le)
  have h2_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) U2 :=
    integrable_of_ae_abs_le measurable_snd 1 (ae_mem_Ioo_u2.mono fun z hz ↦ by
      rw [abs_of_pos hz.2.1]; exact hz.2.2.le)
  have hsplit : mesRisk U2 p (fun p : ℝ × ℝ ↦ p.1 + p.2) Sa =
      mesRisk U2 p Prod.fst Sa + mesRisk U2 p Prod.snd Sa := by
    simpa only [mesRisk_def] using marginalExpectedShortfall_add h1_int h2_int hpos_Sa
  have hfst_law : U2.map (Prod.fst : ℝ × ℝ → ℝ) = unitUniformMeasure := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h1_le : mesRisk U2 p Prod.fst Sa ≤ (1 + p) / 2 := by
    have h := mesRisk_le_esRisk_of_cdf_eq h1_int hSa_m hp hcdf_v
    rwa [esRisk_apply, hfst_law, ← Measure.map_id (μ := unitUniformMeasure),
      ← esRisk_apply, esRisk_unitUniformMeasure hp] at h
  suffices h2_lt : mesRisk U2 p Prod.snd Sa < 1 / 2 by linarith
  rw [mesRisk_apply, show rvValueAtRisk U2 p Sa = v from rfl,
    integral_cond_eq_inv_mul_setIntegral, hv_real]
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  rw [inv_mul_lt_iff₀ h1p_pos]
  let E : Set (ℝ × ℝ) := Sa ⁻¹' Set.Ioi v
  have hE_m : MeasurableSet E := hSa_m measurableSet_Ioi
  let A (y : ℝ) : Set ℝ := {u ∈ Set.Ioo (0 : ℝ) 1 | v < 2 * y + q (1 - u)}
  have hA_m (y : ℝ) : MeasurableSet (A y) :=
    measurableSet_Ioo.inter ((by fun_prop : Measurable fun u : ℝ ↦ 2 * y + q (1 - u))
      measurableSet_Ioi)
  let a (y : ℝ) : ℝ := unitUniformMeasure.real (A y)
  have ha_bounds (y : ℝ) : 0 ≤ a y ∧ a y ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have ha_mono : Monotone a := fun y₁ y₂ hy ↦ measureReal_mono fun u ⟨hu, hlt⟩ ↦ ⟨hu, by linarith⟩
  have hA_down (y : ℝ) {u u' : ℝ} (hu : u ∈ A y) (hu' : u' ∈ Set.Ioo (0 : ℝ) 1) (hle : u' ≤ u) :
      u' ∈ A y := by
    have hq_le : q (1 - u) ≤ q (1 - u') := Measure.monotoneOn_quantile νT
      ⟨sub_pos.mpr hu.1.2, sub_lt_self 1 hu.1.1⟩ ⟨sub_pos.mpr hu'.2, sub_lt_self 1 hu'.1⟩
      (by linarith)
    exact ⟨hu', by linarith [hu.2]⟩
  have hA_interval (y : ℝ) : Set.Ioo 0 (a y) ⊆ A y ∧ A y ⊆ Set.Ioc 0 (a y) := by
    have hsub : A y ⊆ Set.Ioc 0 (a y) := fun u hu ↦ ⟨hu.1.1, by
      have hIoo : Set.Ioo 0 u ⊆ A y := fun u' hu' ↦
        hA_down y hu ⟨hu'.1, hu'.2.trans hu.1.2⟩ hu'.2.le
      have hr := measureReal_mono (μ := unitUniformMeasure) hIoo
      rwa [unitUniform_real_Ioo le_rfl hu.1.1.le hu.1.2.le, sub_zero] at hr⟩
    refine ⟨fun u hu ↦ ?_, hsub⟩
    by_contra hu_not
    have hlt_sub : A y ⊆ Set.Ioo 0 u := fun w hw ↦ ⟨hw.1.1, lt_of_not_ge fun huw ↦
      hu_not (hA_down y hw ⟨hu.1, hu.2.trans_le (ha_bounds y).2⟩ huw)⟩
    have hr := measureReal_mono (μ := unitUniformMeasure) hlt_sub
    rw [unitUniform_real_Ioo le_rfl hu.1.le (hu.2.le.trans (ha_bounds y).2), sub_zero] at hr
    linarith [hu.2]
  have hA_ae (y : ℝ) : (A y : Set ℝ) =ᵐ[unitUniformMeasure] Set.Ioo 0 (a y) := by
    have hsdiff : unitUniformMeasure (A y \ Set.Ioo 0 (a y)) = 0 :=
      measure_mono_null (fun u ⟨hu, hnot⟩ ↦ by
        have hIoc := (hA_interval y).2 hu
        simp only [Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt] at hIoc hnot
        exact le_antisymm hIoc.2 (hnot hIoc.1)) (hns_unit (a y))
    have hIoo_null : unitUniformMeasure (Set.Ioo 0 (a y) \ A y) = 0 := by
      rw [Set.sdiff_eq_empty.mpr (hA_interval y).1, measure_empty]
    exact ae_iff.mpr (measure_mono_null (fun u hu ↦ by
      simp only [Set.mem_ofPred_eq, not_iff] at hu; tauto)
      (measure_union_null hsdiff hIoo_null))
  have hslice_1 : ∀ y : ℝ,
      ∫ u, E.indicator (1 : ℝ × ℝ → ℝ) (y, u) ∂unitUniformMeasure = a y := fun y ↦ by
    have hae : (fun u : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ) (y, u)) =ᵐ[unitUniformMeasure]
        (A y).indicator 1 := ae_mem_Ioo_unitUniformMeasure.mono fun u hu ↦ by
      by_cases hE : (y, u) ∈ E
      · have hA : u ∈ A y := ⟨hu, hE⟩; simp [hE, hA]
      · have hA : u ∉ A y := fun h ↦ hE h.2; simp [hE, hA]
    rw [integral_congr_ae hae, integral_indicator_one (hA_m y)]
  have hslice_2 : ∀ y : ℝ,
      ∫ u, E.indicator Prod.snd (y, u) ∂unitUniformMeasure = (a y) ^ 2 / 2 := fun y ↦ by
    have hae : (fun u : ℝ ↦ E.indicator Prod.snd (y, u)) =ᵐ[unitUniformMeasure]
        (A y).indicator id := ae_mem_Ioo_unitUniformMeasure.mono fun u hu ↦ by
      by_cases hE : (y, u) ∈ E
      · have hA : u ∈ A y := ⟨hu, hE⟩; simp [hE, hA]
      · have hA : u ∉ A y := fun h ↦ hE h.2; simp [hE, hA]
    rw [integral_congr_ae hae, integral_indicator (hA_m y), setIntegral_congr_set (hA_ae y),
      unitUniformMeasure_eq_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (ha_bounds y).2),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (ha_bounds y).1]
    simp only [id_eq]
    rw [integral_id, zero_pow two_ne_zero, sub_zero]
  have hint_E1 : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) U2 :=
    (integrable_const (1 : ℝ)).indicator hE_m
  have hint_E2 : Integrable (E.indicator Prod.snd) U2 := h2_int.indicator hE_m
  have ha_int : Integrable a unitUniformMeasure := by
    simpa [hslice_1] using hint_E1.integral_prod_left
  have ha2_int : Integrable (fun y ↦ (a y) ^ 2 / 2) unitUniformMeasure := by
    simpa [hslice_2] using hint_E2.integral_prod_left
  have ha_mean : ∫ y, a y ∂unitUniformMeasure = 1 - p := by
    have hfub := integral_prod _ hint_E1
    simp_rw [hslice_1] at hfub
    rw [← hfub, integral_indicator_one hE_m, hv_real]
  have ha2_mean : ∫ y, (a y) ^ 2 / 2 ∂unitUniformMeasure = ∫ z in E, z.2 ∂U2 := by
    have hfub := integral_prod _ hint_E2
    simp_rw [hslice_2] at hfub
    rw [← hfub, integral_indicator hE_m]
  have hdiff_nn : ∀ y, 0 ≤ a y / 2 - (a y) ^ 2 / 2 := fun y ↦ by
    nlinarith [(ha_bounds y).1, (ha_bounds y).2]
  by_contra hge
  push Not at hge
  have hdiff_le0 : ∫ y, (a y / 2 - (a y) ^ 2 / 2) ∂unitUniformMeasure ≤ 0 := by
    rw [integral_sub (ha_int.div_const 2) ha2_int, integral_div, ha_mean, ha2_mean]
    linarith
  have hdiff_zero : ∫ y, (a y / 2 - (a y) ^ 2 / 2) ∂unitUniformMeasure = 0 :=
    le_antisymm hdiff_le0 (integral_nonneg hdiff_nn)
  have hae_01 : ∀ᵐ y ∂unitUniformMeasure, a y = 0 ∨ a y = 1 := by
    have h0 := (integral_eq_zero_iff_of_nonneg hdiff_nn ((ha_int.div_const 2).sub ha2_int)).mp
      hdiff_zero
    filter_upwards [h0] with y hy
    simp only [Pi.zero_apply] at hy
    rcases mul_eq_zero.mp (show a y * (1 - a y) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let S₀ : Set ℝ := {y ∈ Set.Ioo (0 : ℝ) 1 | a y = 0}
  have hS₀_ne : S₀.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hae_1 : ∀ᵐ y ∂unitUniformMeasure, a y = 1 := by
      filter_upwards [ae_mem_Ioo_unitUniformMeasure, hae_01] with y hy h01
      refine h01.elim (fun h0 ↦ False.elim ?_) id
      have hmem : y ∈ S₀ := ⟨hy, h0⟩
      rw [hemp] at hmem; exact hmem
    have h1 : ∫ y, a y ∂unitUniformMeasure = 1 := by
      rw [integral_congr_ae hae_1, integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith [hp.1]
  let y₀ : ℝ := sSup S₀
  have hS₀_bdd : BddAbove S₀ := ⟨1, fun _ h ↦ h.1.2.le⟩
  have hy₀_bounds : 0 ≤ y₀ ∧ y₀ ≤ 1 := by
    obtain ⟨y₁, hy₁⟩ := hS₀_ne
    have hy₁' : y₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ a y₁ = 0 := hy₁
    exact ⟨hy₁'.1.1.le.trans (le_csSup hS₀_bdd hy₁), csSup_le ⟨y₁, hy₁⟩ fun _ h ↦ h.1.2.le⟩
  have ha_lt : ∀ y ∈ Set.Ioo 0 y₀, a y = 0 := fun y hy ↦ by
    obtain ⟨y', hy'S, hyy'⟩ := (lt_csSup_iff hS₀_bdd hS₀_ne).mp hy.2
    have hy'S' : y' ∈ Set.Ioo (0 : ℝ) 1 ∧ a y' = 0 := hy'S
    exact le_antisymm ((ha_mono hyy'.le).trans hy'S'.2.le) (ha_bounds y).1
  have ha_gt : ∀ y ∈ Set.Ioo y₀ 1, a y = 1 := fun y hy ↦ by
    have hne : unitUniformMeasure (Set.Ioo y₀ y) ≠ 0 := fun h0 ↦ by
      have hr := unitUniform_real_Ioo hy₀_bounds.1 hy.1.le hy.2.le
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hr; linarith [hy.1]
    have hex : ∃ y' ∈ Set.Ioo y₀ y, a y' = 0 ∨ a y' = 1 := by
      by_contra hno; push Not at hno
      exact hne (measure_mono_null (fun y' hy' ↦ by simpa using hno y' hy') (ae_iff.mp hae_01))
    obtain ⟨y', hy', h01⟩ := hex
    have hy'1 : a y' = 1 := h01.elim (fun h0 ↦ False.elim (by
      have hmem : y' ∈ S₀ := ⟨⟨hy₀_bounds.1.trans_lt hy'.1, hy'.2.trans hy.2⟩, h0⟩
      exact hy'.1.not_ge (le_csSup hS₀_bdd hmem))) id
    exact le_antisymm (ha_bounds y).2 (hy'1 ▸ ha_mono hy'.2.le)
  have ha_ind : a =ᵐ[unitUniformMeasure] (Set.Ioo y₀ 1).indicator (1 : ℝ → ℝ) := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure, unitUniformMeasure.ae_ne y₀] with y hy hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ha_lt y ⟨hy.1, hlt⟩,
        Set.indicator_of_notMem (fun (h : y ∈ Set.Ioo y₀ 1) ↦ hlt.not_ge h.1.le)]
    · rw [ha_gt y ⟨hgt, hy.2⟩, Set.indicator_of_mem (⟨hgt, hy.2⟩ : y ∈ Set.Ioo y₀ 1),
        Pi.one_apply]
  have hy₀_eq : y₀ = p := by
    have hi : ∫ y, a y ∂unitUniformMeasure = 1 - y₀ := by
      rw [integral_congr_ae ha_ind, integral_indicator_one measurableSet_Ioo,
        unitUniform_real_Ioo hy₀_bounds.1 hy₀_bounds.2 le_rfl]
    linarith
  set ε : ℝ := min (min p (1 - p) / 2) (1 / 16)
  have hε_pos : 0 < ε := lt_min (half_pos (lt_min hp.1 h1p_pos)) (by norm_num)
  have hε_le : 4 * ε ≤ 1 / 4 := by linarith [min_le_right (min p (1 - p) / 2) (1 / 16)]
  have hε_p : 0 < p - ε ∧ p + ε < 1 :=
    ⟨by linarith [min_le_left (min p (1 - p) / 2) (1 / 16), min_le_left p (1 - p)],
     by linarith [min_le_left (min p (1 - p) / 2) (1 / 16), min_le_right p (1 - p)]⟩
  have ha_lo : a (p - ε) = 0 := ha_lt (p - ε) ⟨hε_p.1, by linarith [hy₀_eq]⟩
  have ha_hi : a (p + ε) = 1 := ha_gt (p + ε) ⟨by linarith [hy₀_eq], hε_p.2⟩
  have hex_u1 : ∃ u₁ ∈ Set.Ioo (0 : ℝ) (1 / 4), u₁ ∉ A (p - ε) := by
    have hA0 : unitUniformMeasure (A (p - ε)) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ha_lo
    have hne : unitUniformMeasure (Set.Ioo (0 : ℝ) (1 / 4)) ≠ 0 := fun h0 ↦ by
      have hr := unitUniform_real_Ioo (a := 0) (b := 1 / 4) le_rfl (by norm_num) (by norm_num)
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hr; norm_num at hr
    by_contra hno; push Not at hno
    exact hne (measure_mono_null hno hA0)
  have hex_u2 : ∃ u₂ ∈ Set.Ioo (3 / 4 : ℝ) 1, u₂ ∈ A (p + ε) := by
    have hcompl0 : unitUniformMeasure (Set.Ioo (0 : ℝ) 1 \ A (p + ε)) = 0 := by
      refine (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ?_
      have hs := measureReal_sdiff (μ := unitUniformMeasure) (s₁ := Set.Ioo (0 : ℝ) 1)
        (s₂ := A (p + ε)) (fun _ (h : _ ∈ A (p + ε)) ↦ h.1) (hA_m (p + ε))
      rw [unitUniform_real_Ioo le_rfl zero_le_one le_rfl, sub_zero,
        show unitUniformMeasure.real (A (p + ε)) = 1 from ha_hi] at hs; linarith
    have hne : unitUniformMeasure (Set.Ioo (3 / 4 : ℝ) 1) ≠ 0 := fun h0 ↦ by
      have hr := unitUniform_real_Ioo (a := 3 / 4) (b := 1) (by norm_num) (by norm_num) le_rfl
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hr; norm_num at hr
    by_contra hno; push Not at hno
    exact hne (measure_mono_null (s := Set.Ioo (3 / 4 : ℝ) 1)
      (fun u hu ↦ show u ∈ Set.Ioo (0 : ℝ) 1 \ A (p + ε) from
        ⟨⟨by linarith [hu.1], hu.2⟩, hno u hu⟩) hcompl0)
  obtain ⟨u₁, hu₁, hu₁_not⟩ := hex_u1
  obtain ⟨u₂, hu₂, hu₂_in⟩ := hex_u2
  have hv_le1 : 2 * (p - ε) + q (1 - u₁) ≤ v := by
    by_contra! hlt
    exact hu₁_not ⟨⟨hu₁.1, by linarith [hu₁.2]⟩, hlt⟩
  have hv_lt2 : v < 2 * (p + ε) + q (1 - u₂) := hu₂_in.2
  have hq_gap_lt : q (3 / 4) - q (1 / 4) < 1 / 4 := by
    have hq_hi : q (3 / 4) ≤ q (1 - u₁) :=
      Measure.monotoneOn_quantile νT ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hu₁.2], by linarith [hu₁.1]⟩ (by linarith [hu₁.2])
    have hq_lo : q (1 - u₂) ≤ q (1 / 4) :=
      Measure.monotoneOn_quantile νT ⟨by linarith [hu₂.2], by linarith [hu₂.1]⟩
        ⟨by norm_num, by norm_num⟩ (by linarith [hu₂.1])
    linarith
  have hcdf_1 : cdf νT 1 = 1 / 2 := by
    rw [cdf_eq_real, map_measureReal_apply hsum_m measurableSet_Iic,
      show (fun z : ℝ × ℝ ↦ z.1 + z.2) = fun z ↦ 1 * z.1 + id z.2 from by ext; simp,
      u2_real_Iic_linear_slice (c := 1) one_pos measurable_id 1,
      setIntegral_congr_fun measurableSet_Ioo (g := fun z ↦ 1 - z) fun z hz ↦ by
        simp only [id_eq, div_one]
        rw [min_eq_left (by linarith [hz.1]), max_eq_right (by linarith [hz.2])],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, integral_id]
    norm_num
  have hq34_gt : 1 < q (3 / 4) :=
    (Measure.lt_quantile_iff νT (x := 1) (t := 3 / 4) (by norm_num) (by norm_num)).mpr
      (by rw [hcdf_1]; norm_num)
  have hcdf_34 : 9 / 32 ≤ cdf νT (3 / 4) := by
    rw [cdf_eq_real, map_measureReal_apply hsum_m measurableSet_Iic,
      show (fun z : ℝ × ℝ ↦ z.1 + z.2) = fun z ↦ 1 * z.1 + id z.2 from by ext; simp,
      u2_real_Iic_linear_slice (c := 1) one_pos measurable_id (3 / 4)]
    have hlow : ∫ z in Set.Ioo (0 : ℝ) 1,
          (Set.Ioo (0 : ℝ) (3 / 4)).indicator (fun z ↦ 3 / 4 - z) z ≤
        ∫ z in Set.Ioo (0 : ℝ) 1, max 0 (min ((3 / 4 - id z) / 1) 1) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun z ↦ by
          by_cases hz : z ∈ Set.Ioo (0 : ℝ) (3 / 4)
          · simp [hz]; linarith [hz.2]
          · simp [hz])
        (integrable_of_ae_abs_le (by fun_prop) 1 (ae_of_all _ fun z ↦ by
          rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_right _ _)))
        (ae_of_all _ fun z ↦ by
          by_cases hz : z ∈ Set.Ioo (0 : ℝ) (3 / 4)
          · simp only [Set.indicator_of_mem hz, id_eq, div_one]
            rw [min_eq_left (by linarith [hz.1]), max_eq_right (by linarith [hz.2])]
          · simp [hz])
    have hint_val : ∫ z in Set.Ioo (0 : ℝ) 1,
        (Set.Ioo (0 : ℝ) (3 / 4)).indicator (fun z ↦ 3 / 4 - z) z = 9 / 32 := by
      rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo le_rfl (by norm_num)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_sub intervalIntegrable_const
          intervalIntegral.intervalIntegrable_id,
        intervalIntegral.integral_const, integral_id]
      norm_num
    linarith
  have hq14_le : q (1 / 4) ≤ 3 / 4 :=
    (Measure.quantile_le_iff νT (t := 1 / 4) (x := 3 / 4) (by norm_num) (by norm_num)).mpr
      (by linarith)
  linarith

/-- Three-risk Gaussian factor model from Example 2.4 Part (2):
$(X_1, X_2, X_3) = Y(-1, 1, 1) + (\Phi^{-1}(1 - U), \Phi^{-1}(U), \Phi^{-1}(1 - U))$. -/
def example24GaussianFactor : Fin 3 → ℝ → ℝ → ℝ
  | 0, y, u => -y + (gaussianReal 0 1).quantile (1 - u)
  | 1, y, u => y + (gaussianReal 0 1).quantile u
  | 2, y, u => y + (gaussianReal 0 1).quantile (1 - u)

@[simp] lemma example24GaussianFactor_zero (y u : ℝ) :
    example24GaussianFactor 0 y u = -y + (gaussianReal 0 1).quantile (1 - u) := rfl
@[simp] lemma example24GaussianFactor_one (y u : ℝ) :
    example24GaussianFactor 1 y u = y + (gaussianReal 0 1).quantile u := rfl
@[simp] lemma example24GaussianFactor_two (y u : ℝ) :
    example24GaussianFactor 2 y u = y + (gaussianReal 0 1).quantile (1 - u) := rfl

private lemma quantile_gaussianReal_one_sub {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).quantile (1 - u) = -(gaussianReal 0 1).quantile u := by
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
    TauCeti.Probability.quantile_gaussianReal_zero_one hu,
    show 2 * (1 - u) - 1 = -(2 * u - 1) from by ring, Real.erfInv_neg, mul_neg]

/-- **Example 2.4 Part (2) (conditional antimonotonicity and zero $\mathrm{MES}_p$)**:
on $P = N(0, 1) \otimes \mathrm{Unif}[0, 1]$ with `example24GaussianFactor`, each coordinate has
law $N(0, 2)$, the aggregate equals $\omega_1 - \Phi^{-1}(\omega_2)$ a.s.,
$(f_1(y, \cdot), \mathrm{condAgg}\, f\, y)$ is countermonotone, and $\mathrm{MES}_p(X_2, S) = 0$.
-/
theorem example24_part2_gaussian_mesRisk {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let PY := gaussianReal 0 1; let PZ := unitUniformMeasure; let P := PY.prod PZ
    let f := example24GaussianFactor
    (∀ i : Fin 3, P.map (fun ω ↦ f i ω.1 ω.2) = gaussianReal 0 2) ∧
    (aggRisk (fun i ω ↦ f i ω.1 ω.2) =ᵐ[P] fun ω ↦ ω.1 - (gaussianReal 0 1).quantile ω.2) ∧
    cdf (P.map (aggRisk fun i ω ↦ f i ω.1 ω.2))
      (varRisk P p (aggRisk fun i ω ↦ f i ω.1 ω.2)) = p ∧
    (∀ y : ℝ, IsCountermonotone PZ (f 1 y) (condAgg f y)) ∧
    (∀ᵐ y ∂PY, IsCountermonotone PZ (f 1 y) (condAgg f y)) ∧
    mesRisk P p (fun ω ↦ f 1 ω.1 ω.2) (aggRisk fun i ω ↦ f i ω.1 ω.2) = 0 := by
  intro PY PZ P f
  have hneg_N01 : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hq_m : Measurable (gaussianReal 0 1).quantile := Measure.measurable_quantile _
  have hq1_m : Measurable (fun u : ℝ ↦ (gaussianReal 0 1).quantile (1 - u)) := by fun_prop
  have hsum_law (g₁ g₂ : ℝ → ℝ) (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
      (hl₁ : PY.map g₁ = gaussianReal 0 1) (hl₂ : PZ.map g₂ = gaussianReal 0 1) :
      P.map (fun ω : ℝ × ℝ ↦ g₁ ω.1 + g₂ ω.2) = gaussianReal 0 2 :=
    (gaussianReal_add_gaussianReal_of_indepFun (P := P) (m₁ := 0) (v₁ := 1) (m₂ := 0) (v₂ := 1)
      (indepFun_prod hg₁ hg₂)
      ⟨(hg₁.comp measurable_fst).aemeasurable, by
        rw [show (fun ω : ℝ × ℝ ↦ g₁ ω.1) = g₁ ∘ Prod.fst from rfl, ← Measure.map_map hg₁
          measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, hl₁]⟩
      ⟨(hg₂.comp measurable_snd).aemeasurable, by
        rw [show (fun ω : ℝ × ℝ ↦ g₂ ω.2) = g₂ ∘ Prod.snd from rfl, ← Measure.map_map hg₂
          measurable_snd, Measure.map_snd_prod, measure_univ, one_smul, hl₂]⟩
    ).trans (by congr 1 <;> norm_num)
  have hlaw_coords (i : Fin 3) : P.map (fun ω ↦ f i ω.1 ω.2) = gaussianReal 0 2 := by
    fin_cases i
    · exact hsum_law _ _ measurable_neg hq1_m hneg_N01 (map_unitUniform_quantile_one_sub _)
    · exact hsum_law _ _ measurable_id hq_m Measure.map_id (map_unitUniform_quantile _)
    · exact hsum_law _ _ measurable_id hq1_m Measure.map_id (map_unitUniform_quantile_one_sub _)
  have hae_agg : aggRisk (fun i ω ↦ f i ω.1 ω.2) =ᵐ[P]
      fun ω ↦ ω.1 - (gaussianReal 0 1).quantile ω.2 := ae_snd_mem_Ioo_prod.mono fun ω hω ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_three, f, example24GaussianFactor_zero,
      example24GaussianFactor_one, example24GaussianFactor_two, quantile_gaussianReal_one_sub hω]
    ring
  have hlaw_S : P.map (aggRisk fun i ω ↦ f i ω.1 ω.2) = gaussianReal 0 2 := by
    rw [Measure.map_congr hae_agg, show (fun ω : ℝ × ℝ ↦ ω.1 - (gaussianReal 0 1).quantile ω.2) =
      fun ω ↦ ω.1 + (-(gaussianReal 0 1).quantile ω.2) from by ext; ring]
    exact hsum_law id (fun u ↦ -(gaussianReal 0 1).quantile u) measurable_id hq_m.neg
      Measure.map_id (by
        rw [show (fun u : ℝ ↦ -(gaussianReal 0 1).quantile u) = (fun x ↦ -x) ∘
              (gaussianReal 0 1).quantile from rfl, ← Measure.map_map measurable_neg hq_m,
            map_unitUniform_quantile, hneg_N01])
  have hcdf_S : cdf (P.map (aggRisk fun i ω ↦ f i ω.1 ω.2))
      (varRisk P p (aggRisk fun i ω ↦ f i ω.1 ω.2)) = p := by
    have : NullSingletonClass (P.map (aggRisk fun i ω ↦ f i ω.1 ω.2)) := ⟨fun x ↦ by
      rw [hlaw_S, gaussianReal_apply 0 (by norm_num),
        Measure.restrict_eq_zero.mpr (measure_singleton x), lintegral_zero_measure]⟩
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hcm_all (y : ℝ) : IsCountermonotone PZ (f 1 y) (condAgg f y) := by
    rw [isCountermonotone_iff]
    refine ⟨gaussianReal 0 1, inferInstance, fun z ↦ y + z, fun z ↦ y - z,
      fun _ _ h ↦ by linarith, fun _ _ h ↦ by linarith, ?_⟩
    rw [Measure.map_congr (ae_mem_Ioo_unitUniformMeasure.mono fun u hu ↦ by
        simp only [condAgg_apply, Fin.sum_univ_three, f, example24GaussianFactor_zero,
          example24GaussianFactor_one, example24GaussianFactor_two,
          quantile_gaussianReal_one_sub hu]; ext <;> simp; ring :
        (fun u : ℝ ↦ (f 1 y u, condAgg f y u)) =ᵐ[PZ]
          (fun z : ℝ ↦ (y + z, y - z)) ∘ (gaussianReal 0 1).quantile),
      ← Measure.map_map (by fun_prop : Measurable fun z : ℝ ↦ (y + z, y - z)) hq_m,
      map_unitUniform_quantile]
  have hmes0 : mesRisk P p (fun ω ↦ f 1 ω.1 ω.2) (aggRisk fun i ω ↦ f i ω.1 ω.2) = 0 := by
    let Q := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let πQ : ℝ × ℝ → ℝ × ℝ := Prod.map id (gaussianReal 0 1).quantile
    have hπQ_law : P.map πQ = Q := by
      rw [← Measure.map_prod_map _ _ measurable_id hq_m, Measure.map_id, map_unitUniform_quantile]
    rw [mesRisk_congr_ae_pair EventuallyEq.rfl hae_agg,
      show (fun ω : ℝ × ℝ ↦ f 1 ω.1 ω.2) = (fun z : ℝ × ℝ ↦ z.1 + z.2) ∘ πQ from rfl,
      show (fun ω : ℝ × ℝ ↦ ω.1 - (gaussianReal 0 1).quantile ω.2) =
        (fun z : ℝ × ℝ ↦ z.1 - z.2) ∘ πQ from rfl,
      mesRisk_comp_hasLaw (Measurable.prodMap measurable_id hq_m) hπQ_law
        (fun z : ℝ × ℝ ↦ z.1 + z.2) (fun z : ℝ × ℝ ↦ z.1 - z.2) (by fun_prop) (by fun_prop)]
    set E : Set (ℝ × ℝ) :=
      (fun z : ℝ × ℝ ↦ z.1 - z.2) ⁻¹' Set.Ioi (rvValueAtRisk Q p (fun z ↦ z.1 - z.2))
    let τ : ℝ × ℝ → ℝ × ℝ := fun z ↦ (-z.2, -z.1)
    have hQ_τ : Q.map τ = Q := by
      calc Q.map τ = (Q.map (Prod.map (fun x : ℝ ↦ -x) (fun x : ℝ ↦ -x))).map Prod.swap := by
            rw [Measure.map_map measurable_swap
              (Measurable.prodMap measurable_neg measurable_neg)]; rfl
        _ = Q := by rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg, hneg_N01,
            Measure.prod_swap]
    have hτ_E : τ ⁻¹' E = E := Set.ext fun _ ↦
      ⟨fun h ↦ by simp only [E, Set.mem_preimage, Set.mem_Ioi, τ] at h ⊢; linarith,
       fun h ↦ by simp only [E, Set.mem_preimage, Set.mem_Ioi, τ] at h ⊢; linarith⟩
    have hcond_τ : (Q[|E]).map τ = Q[|E] := by
      have hsub_m : Measurable (fun z : ℝ × ℝ ↦ z.1 - z.2) := measurable_fst.sub measurable_snd
      have hcond := HasLaw.cond ⟨(by fun_prop : Measurable τ).aemeasurable, hQ_τ⟩
        (hsub_m (measurableSet_Ioi (a := rvValueAtRisk Q p (fun z ↦ z.1 - z.2))))
      exact (congrArg (fun S ↦ (Q[|S]).map τ) hτ_E).symm.trans hcond.map_eq
    rw [mesRisk_apply]; set I := ∫ z : ℝ × ℝ, (z.1 + z.2) ∂(Q[|E])
    have hI_neg : I = -I := by
      calc I = ∫ z : ℝ × ℝ, (z.1 + z.2) ∂((Q[|E]).map τ) := by rw [hcond_τ]
        _ = ∫ z : ℝ × ℝ, -(z.1 + z.2) ∂(Q[|E]) := by
            rw [integral_map (by fun_prop : Measurable τ).aemeasurable (by fun_prop)]
            exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp [τ]; ring)
        _ = -I := integral_neg _
    linarith
  exact ⟨hlaw_coords, hae_agg, hcdf_S, hcm_all, ae_of_all PY hcm_all, hmes0⟩

end Example24

end Papers.arxiv_2504_19953
