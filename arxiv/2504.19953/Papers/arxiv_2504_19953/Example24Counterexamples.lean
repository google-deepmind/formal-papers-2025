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

public import Papers.arxiv_2504_19953.SharpnessExamples

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Example 2.4 Factor-Constrained Lower-Bound Counterexamples

Formalization of constructive refutations of the factor-constrained lower-bound formulas
$m_j^f(p) = (1 + p) / 2 + 1 / 2$ (Example 2.4 Part (1)) and $m_2^f(p) = 0$ (Example 2.4
Part (2)) in Section 2.3.2 (`\label{cond com not upper}`) of
`MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`), strictly under standard Lean
axioms.

## Main declarations

* `example24_part1_factorContLowerBound_lt`: at `p = 71 / 72`, a piecewise shock coupling of
  independent `Unif[0, 1]` factor `Y` and `Unif[0, 1]` idiosyncratic shocks gives
  `factorContLowerBound H j (71 / 72) ≤ 11 / 9 < (1 + 71 / 72) / 2 + 1 / 2`.
* `example24_part2_factorContLowerBound_neg`: at `p = 1 / 2`, a `Y`-dependent regime-switching
  Gaussian factor coupling (`Z_2 = Z` on `Y < -4` and `Z_2 = -Z` on `Y ≥ -4`) gives
  `factorContLowerBound H 1 (1 / 2) < 0`.

## Source correspondence

* Section 2.3.2 (Example 2.4 Parts (1) and (2), `\label{cond com not upper}`) of
  `MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2504_19953

/-! ### 1. Example 2.4 Part (1) Counterexample at `p = 71 / 72` -/

section Example24Part1Counterexample

private def ex24PiecewiseShock (u : ℝ) : ℝ :=
  if u ≤ 1 / 3 then 2 / 3 + u else 1 - u

private lemma measurable_ex24PiecewiseShock : Measurable ex24PiecewiseShock :=
  Measurable.ite measurableSet_Iic (measurable_const.add measurable_id)
    (measurable_const.sub measurable_id)

private lemma map_unitUniform_ex24PiecewiseShock :
    unitUniformMeasure.map ex24PiecewiseShock = unitUniformMeasure := by
  let _ : IsProbabilityMeasure (unitUniformMeasure.map ex24PiecewiseShock) :=
    (Measure.isProbabilityMeasure_map_iff measurable_ex24PiecewiseShock.aemeasurable).mpr
      inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, map_measureReal_apply measurable_ex24PiecewiseShock measurableSet_Iic,
    cdf_unitUniformMeasure, measureReal_def, unitUniformMeasure_eq_Ioo,
    Measure.restrict_apply' measurableSet_Ioo]
  let Sx : Set ℝ := ex24PiecewiseShock ⁻¹' Set.Iic x ∩ Set.Ioo 0 1
  change (volume Sx).toReal = max 0 (min x 1)
  rcases le_or_gt x 0 with hx0 | hx0
  · have h : Sx = ∅ := by
      ext u; simp only [Sx, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
        Set.mem_empty_iff_false, iff_false, not_and, ex24PiecewiseShock]
      intro hle hu1 hu2; split_ifs at hle <;> linarith
    rw [h, measure_empty, ENNReal.toReal_zero, max_eq_left (min_le_of_left_le hx0)]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have h : Sx = Set.Ioo 0 1 := by
        ext u; simp only [Sx, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
          and_iff_right_iff_imp, ex24PiecewiseShock]
        intro hu; split_ifs <;> linarith [hu.1, hu.2]
      rw [h, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal zero_le_one, min_eq_right hx1,
        max_eq_right zero_le_one]
    · rcases le_or_gt x (2 / 3) with hx23 | hx23
      · have h1 : Set.Ioo (1 - x) 1 ⊆ Sx := fun u hu ↦ by
          have hnot : ¬ u ≤ 1 / 3 := by linarith [hu.1]
          refine ⟨?_, ⟨by linarith [hu.1], hu.2⟩⟩
          simp only [Set.mem_preimage, Set.mem_Iic, ex24PiecewiseShock,
            ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)]
          linarith [hu.1]
        have h2 : Sx ⊆ Set.Ico (1 - x) 1 := fun u ⟨hle, hu⟩ ↦ by
          simp only [Set.mem_preimage, Set.mem_Iic, ex24PiecewiseShock] at hle
          split_ifs at hle with h
          · linarith [hu.1]
          · exact ⟨by linarith, hu.2⟩
        have hvol : volume Sx = volume (Set.Ioo (1 - x) 1) :=
          le_antisymm ((measure_mono h2).trans (by rw [Real.volume_Ico, Real.volume_Ioo]))
            (measure_mono h1)
        rw [hvol, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), min_eq_left hx1.le,
          max_eq_right hx0.le]
        ring
      · have hsplit : Sx = Set.Ioc 0 (x - 2 / 3) ∪ Set.Ioo (1 / 3) 1 := by
          ext u; simp only [Sx, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo,
            Set.mem_union, Set.mem_Ioc, ex24PiecewiseShock]
          split_ifs <;> grind
        have hdisj : Disjoint (Set.Ioc 0 (x - 2 / 3)) (Set.Ioo (1 / 3) 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
        rw [hsplit, measure_union hdisj measurableSet_Ioo, Real.volume_Ioc, Real.volume_Ioo,
          ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by norm_num), min_eq_left hx1.le, max_eq_right hx0.le]
        ring

private lemma nullSingletonClass_u2_of_linear_fst {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    NullSingletonClass
      ((unitUniformMeasure.prod unitUniformMeasure).map (fun p : ℝ × ℝ ↦ 2 * p.1 + ψ p.2)) :=
  ⟨fun r ↦ by
    have hns_unit (x : ℝ) : unitUniformMeasure {x} = 0 := by
      rw [unitUniformMeasure_def, Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    let S : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 + ψ p.2
    have hS_m : Measurable S := by fun_prop
    rw [Measure.map_apply hS_m (measurableSet_singleton r),
      ← Measure.prod_swap (μ := unitUniformMeasure) (ν := unitUniformMeasure),
      Measure.map_apply measurable_swap (hS_m (measurableSet_singleton r)),
      Measure.prod_apply (measurable_swap (hS_m (measurableSet_singleton r)))]
    have hzero : ∀ u : ℝ,
        unitUniformMeasure (Prod.mk u ⁻¹' (Prod.swap ⁻¹' (S ⁻¹' {r}))) = 0 := fun u ↦ by
      have hset : Prod.mk u ⁻¹' (Prod.swap ⁻¹' (S ⁻¹' {r})) = {(r - ψ u) / 2} := by
        ext y; simp only [Set.mem_preimage, Prod.swap_prod_mk, Set.mem_singleton_iff, S]
        constructor <;> intro h <;> linarith
      rw [hset, hns_unit]
    simp_rw [hzero]; simp⟩

private lemma map_u2_pair_eq {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ_law : unitUniformMeasure.map φ = unitUniformMeasure) :
    (unitUniformMeasure.prod unitUniformMeasure).map (fun ω : ℝ × ℝ ↦ (ω.1 + φ ω.2, ω.1)) =
      (unitUniformMeasure.prod unitUniformMeasure).map (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1)) := by
  have hprod : (unitUniformMeasure.prod unitUniformMeasure).map (Prod.map id φ) =
      unitUniformMeasure.prod unitUniformMeasure := by
    rw [← Measure.map_prod_map _ _ measurable_id hφ, Measure.map_id, hφ_law]
  rw [show (fun ω : ℝ × ℝ ↦ (ω.1 + φ ω.2, ω.1)) =
      (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1)) ∘ Prod.map id φ from rfl,
    ← Measure.map_map (by fun_prop : Measurable fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1))
      (measurable_id.prodMap hφ), hprod]

/-- **Counterexample to $m_j^f(p) = (1 + p) / 2 + 1 / 2$ in Example 2.4 Part (1)**:
for factor $Y \sim \mathrm{Unif}[0, 1]$ and bivariate marginals
$H_i = \mathrm{Law}(Y + Z_i, Y)$ with $Z_i \sim \mathrm{Unif}[0, 1]$ independent of $Y$,
at $p = 71 / 72$ a piecewise uniform shock coupling $(Z_1, Z_2)$ gives
$m_j^{f,\mathrm{cont}}(71 / 72) \le 11 / 9 < (1 + 71 / 72) / 2 + 1 / 2$ for every `j : Fin 2`. -/
theorem example24_part1_factorContLowerBound_lt (j : Fin 2) :
    let H : Fin 2 → Measure (ℝ × ℝ) :=
      fun _ ↦ (unitUniformMeasure.prod unitUniformMeasure).map
        (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1))
    factorContLowerBound H j (71 / 72) ≤ 11 / 9 ∧
    (11 / 9 : ℝ) < (1 + 71 / 72) / 2 + 1 / 2 ∧
    factorContLowerBound H j (71 / 72) < (1 + 71 / 72) / 2 + 1 / 2 := by
  intro H
  let P := unitUniformMeasure.prod unitUniformMeasure
  let X₀ : ℝ × ℝ → ℝ := fun ω ↦ ω.1 + ω.2
  let X₁ : ℝ × ℝ → ℝ := fun ω ↦ ω.1 + ex24PiecewiseShock ω.2
  let X : Fin 2 → ℝ × ℝ → ℝ := if j = 0 then ![X₀, X₁] else ![X₁, X₀]
  have hX₀_m : Measurable X₀ := measurable_fst.add measurable_snd
  have hX₁_m : Measurable X₁ :=
    measurable_fst.add (measurable_ex24PiecewiseShock.comp measurable_snd)
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    fin_cases j <;> fin_cases i <;> simpa [X] using (by first | exact hX₀_m | exact hX₁_m)
  have hXj_eq : X j = X₀ := by fin_cases j <;> simp [X]
  have hS_eq : aggRisk X = fun ω ↦ 2 * ω.1 + (ω.2 + ex24PiecewiseShock ω.2) := by
    ext ω; fin_cases j <;> simp [X, X₀, X₁, aggRisk_apply, Fin.sum_univ_two] <;> ring
  let S : ℝ × ℝ → ℝ := fun ω ↦ 2 * ω.1 + (ω.2 + ex24PiecewiseShock ω.2)
  have hS_m : Measurable S := by
    have hψ : Measurable (fun u : ℝ ↦ u + ex24PiecewiseShock u) :=
      measurable_id.add measurable_ex24PiecewiseShock
    exact (measurable_const.mul measurable_fst).add (hψ.comp measurable_snd)
  have hS_agg : aggRisk X = S := hS_eq
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have : NullSingletonClass (P.map S) := nullSingletonClass_u2_of_linear_fst
    (measurable_id.add measurable_ex24PiecewiseShock)
  have hH_law : ∀ i : Fin 2, P.map (fun ω ↦ (X i ω, ω.1)) = H i := fun i ↦ by
    fin_cases j <;> fin_cases i <;> simp only [X, Fin.zero_eta, Fin.mk_one, Fin.isValue, H]
    · exact rfl
    · exact map_u2_pair_eq measurable_ex24PiecewiseShock map_unitUniform_ex24PiecewiseShock
    · exact map_u2_pair_eq measurable_ex24PiecewiseShock map_unitUniform_ex24PiecewiseShock
    · exact rfl
  have hae_u2 : ∀ᵐ ω ∂P, ω.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ ω.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (ae_of_ae_map measurable_fst.aemeasurable (by
      rw [Measure.map_fst_prod, measure_univ, one_smul]; exact ae_mem_Ioo_unitUniformMeasure)).and
      (ae_of_ae_map measurable_snd.aemeasurable (by
        rw [Measure.map_snd_prod, measure_univ, one_smul]; exact ae_mem_Ioo_unitUniformMeasure))
  have hS_gt3_iff : ∀ y ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≠ 1 / 3 →
      (3 < S (y, u) ↔ 5 / 6 < y ∧ u ∈ Set.Ioo (7 / 6 - y) (1 / 3)) := by
    intro y hy u hu hne
    dsimp only [S, ex24PiecewiseShock]
    split_ifs with h
    · have hlt : u < 1 / 3 := lt_of_le_of_ne h hne
      constructor
      · intro hgt; exact ⟨by linarith, by linarith, hlt⟩
      · rintro ⟨_, h1, _⟩; linarith
    · constructor
      · intro hgt; linarith [hy.2]
      · rintro ⟨_, _, h2⟩; linarith
  let E : Set (ℝ × ℝ) := S ⁻¹' Set.Ioi 3
  have hE_m : MeasurableSet E := hS_m measurableSet_Ioi
  have hslice_prob : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u, E.indicator (1 : ℝ × ℝ → ℝ) (y, u) ∂unitUniformMeasure =
        (Set.Ioo (5 / 6 : ℝ) 1).indicator (fun y ↦ y - 5 / 6) y := fun y hy ↦ by
    by_cases hy56 : 5 / 6 < y
    · have hae : (fun u : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ) (y, u)) =ᵐ[unitUniformMeasure]
          (Set.Ioo (7 / 6 - y) (1 / 3)).indicator (1 : ℝ → ℝ) := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure, unitUniformMeasure.ae_ne (1 / 3)] with
          u hu hne
        have hiff := hS_gt3_iff y hy u hu hne
        by_cases hE : (y, u) ∈ E
        · have hmem : u ∈ Set.Ioo (7 / 6 - y) (1 / 3) := (hiff.mp hE).2
          rw [Set.indicator_of_mem hE, Set.indicator_of_mem hmem]; rfl
        · have hnot : u ∉ Set.Ioo (7 / 6 - y) (1 / 3) := fun h ↦ hE (hiff.mpr ⟨hy56, h⟩)
          rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem hnot]
      rw [integral_congr_ae hae, integral_indicator_one measurableSet_Ioo,
        unitUniform_real_Ioo (by linarith [hy.2]) (by linarith) (by norm_num),
        Set.indicator_of_mem (⟨hy56, hy.2⟩ : y ∈ Set.Ioo (5 / 6 : ℝ) 1)]
      ring
    · have hae : (fun u : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ) (y, u)) =ᵐ[unitUniformMeasure]
          fun _ ↦ 0 := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure, unitUniformMeasure.ae_ne (1 / 3)] with
          u hu hne
        have hnot : (y, u) ∉ E := fun h ↦ hy56 ((hS_gt3_iff y hy u hu hne).mp h).1
        rw [Set.indicator_of_notMem hnot]
      rw [integral_congr_ae hae, integral_zero,
        Set.indicator_of_notMem fun (h : y ∈ Set.Ioo (5 / 6 : ℝ) 1) ↦ hy56 h.1]
  have hE_real : P.real E = 1 / 72 := by
    have hint1 : Integrable (E.indicator (1 : ℝ × ℝ → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator hE_m
    rw [← integral_indicator_one hE_m, integral_prod _ hint1]
    have hae_y : (fun y : ℝ ↦ ∫ u, E.indicator (1 : ℝ × ℝ → ℝ) (y, u) ∂unitUniformMeasure) =ᵐ[
        unitUniformMeasure] (Set.Ioo (5 / 6 : ℝ) 1).indicator (fun y ↦ y - 5 / 6) :=
      ae_mem_Ioo_unitUniformMeasure.mono hslice_prob
    rw [integral_congr_ae hae_y, integral_indicator measurableSet_Ioo, unitUniformMeasure_eq_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]
    norm_num
  have hcdf_3 : cdf (P.map S) 3 = 71 / 72 := by
    have hsub : 1 - cdf (P.map S) 3 = 1 / 72 := by
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, map_measureReal_apply hS_m measurableSet_Ioi]
      exact hE_real
    linarith
  have hvar_3 : varRisk P (71 / 72) S = 3 := by
    rw [varRisk_apply]
    refine le_antisymm ((Measure.quantile_le_iff _ (by norm_num) (by norm_num)).mpr hcdf_3.ge)
      (le_of_not_gt fun hq ↦ ?_)
    set q := (P.map S).quantile (71 / 72)
    have hle_q := Measure.le_cdf_quantile (P.map S) (by norm_num : (71 / 72 : ℝ) < 1)
    set a := max (0 : ℝ) ((q - 1) / 2)
    have ha_bounds : 0 ≤ a ∧ a < 1 :=
      ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
    let B : Set (ℝ × ℝ) := Set.Ioo a 1 ×ˢ Set.Ioo (1 / 3) 1
    have hB_m : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
    have hB_sub : B ⊆ S ⁻¹' Set.Ioi q ∩ S ⁻¹' Set.Iic 3 := fun ⟨y, u⟩ ⟨hy, hu⟩ ↦ by
      have hS_val : S (y, u) = 2 * y + 1 := by
        dsimp only [S, ex24PiecewiseShock]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu.1)]; ring
      have ha_le : (q - 1) / 2 ≤ a := le_max_right _ _
      exact ⟨by simp only [Set.mem_preimage, Set.mem_Ioi, hS_val]; linarith [hy.1],
        by simp only [Set.mem_preimage, Set.mem_Iic, hS_val]; linarith [hy.2]⟩
    have hdisj : Disjoint (S ⁻¹' Set.Iic q) B := Set.disjoint_left.mpr fun ω h1 h2 ↦
      not_lt_of_ge h1 (hB_sub h2).1
    have hunion : S ⁻¹' Set.Iic q ∪ B ⊆ S ⁻¹' Set.Iic 3 :=
      Set.union_subset (fun ω h ↦ le_trans h hq.le) fun ω h ↦ (hB_sub h).2
    have hmeas_sum := measureReal_mono (μ := P) hunion
    rw [measureReal_union hdisj hB_m, ← map_measureReal_apply hS_m measurableSet_Iic, ← cdf_eq_real,
      ← map_measureReal_apply hS_m measurableSet_Iic, ← cdf_eq_real, hcdf_3] at hmeas_sum
    have hB_pos : 0 < P.real B := by
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, unitUniform_real_Ioo ha_bounds.1 ha_bounds.2.le le_rfl,
        unitUniform_real_Ioo (by norm_num) (by norm_num) le_rfl]
      exact mul_pos (sub_pos.mpr ha_bounds.2) (by norm_num)
    linarith
  have hX₀_int : Integrable X₀ P := by
    refine Integrable.mono' (integrable_const (2 : ℝ)) hX₀_m.aestronglyMeasurable
      (hae_u2.mono fun ω hω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (add_pos hω.1.1 hω.2.1)]
    linarith [hω.1.2, hω.2.2]
  have hslice_int : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u, E.indicator X₀ (y, u) ∂unitUniformMeasure =
        (Set.Ioo (5 / 6 : ℝ) 1).indicator (fun y ↦ y ^ 2 / 2 + y / 3 - 5 / 8) y := fun y hy ↦ by
    by_cases hy56 : 5 / 6 < y
    · have hae : (fun u : ℝ ↦ E.indicator X₀ (y, u)) =ᵐ[unitUniformMeasure]
          (Set.Ioo (7 / 6 - y) (1 / 3)).indicator (fun u ↦ y + u) := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure, unitUniformMeasure.ae_ne (1 / 3)] with
          u hu hne
        have hiff := hS_gt3_iff y hy u hu hne
        by_cases hE : (y, u) ∈ E
        · have hmem : u ∈ Set.Ioo (7 / 6 - y) (1 / 3) := (hiff.mp hE).2
          rw [Set.indicator_of_mem hE, Set.indicator_of_mem hmem]
        · have hnot : u ∉ Set.Ioo (7 / 6 - y) (1 / 3) := fun h ↦ hE (hiff.mpr ⟨hy56, h⟩)
          rw [Set.indicator_of_notMem hE, Set.indicator_of_notMem hnot]
      rw [integral_congr_ae hae, integral_indicator measurableSet_Ioo, unitUniformMeasure_eq_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by linarith [hy.2]) (by norm_num)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_add intervalIntegrable_const
          intervalIntegral.intervalIntegrable_id,
        intervalIntegral.integral_const, integral_id,
        Set.indicator_of_mem (⟨hy56, hy.2⟩ : y ∈ Set.Ioo (5 / 6 : ℝ) 1)]
      simp only [smul_eq_mul]; ring
    · have hae : (fun u : ℝ ↦ E.indicator X₀ (y, u)) =ᵐ[unitUniformMeasure] fun _ ↦ 0 := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure, unitUniformMeasure.ae_ne (1 / 3)] with
          u hu hne
        have hnot : (y, u) ∉ E := fun h ↦ hy56 ((hS_gt3_iff y hy u hu hne).mp h).1
        rw [Set.indicator_of_notMem hnot]
      rw [integral_congr_ae hae, integral_zero,
        Set.indicator_of_notMem fun (h : y ∈ Set.Ioo (5 / 6 : ℝ) 1) ↦ hy56 h.1]
  have hE_int : ∫ ω in E, X₀ ω ∂P = 11 / 648 := by
    have hint2 : Integrable (E.indicator X₀) P := hX₀_int.indicator hE_m
    rw [← integral_indicator hE_m, integral_prod _ hint2]
    have hae_y : (fun y : ℝ ↦ ∫ u, E.indicator X₀ (y, u) ∂unitUniformMeasure) =ᵐ[
        unitUniformMeasure]
        (Set.Ioo (5 / 6 : ℝ) 1).indicator (fun y ↦ y ^ 2 / 2 + y / 3 - 5 / 8) :=
      ae_mem_Ioo_unitUniformMeasure.mono hslice_int
    have hfun : (fun y : ℝ ↦ y ^ 2 / 2 + y / 3 - 5 / 8) =
        fun y ↦ (1 / 2 : ℝ) * y ^ 2 + (1 / 3 : ℝ) * y - 5 / 8 := by ext y; ring
    rw [integral_congr_ae hae_y, integral_indicator measurableSet_Ioo, unitUniformMeasure_eq_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    simp_rw [hfun]
    rw [intervalIntegral.integral_sub
        (((intervalIntegral.intervalIntegrable_pow 2).const_mul (1 / 2)).add
          (intervalIntegral.intervalIntegrable_id.const_mul (1 / 3)))
        intervalIntegrable_const,
      intervalIntegral.integral_add
        ((intervalIntegral.intervalIntegrable_pow 2).const_mul (1 / 2))
        (intervalIntegral.intervalIntegrable_id.const_mul (1 / 3)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_id, intervalIntegral.integral_const]
    norm_num
  have hmes_eq : mesRisk P (71 / 72) (X j) (aggRisk X) = 11 / 9 := by
    rw [hXj_eq, hS_agg, mesRisk_apply, show rvValueAtRisk P (71 / 72) S = 3 from hvar_3,
      integral_cond_eq_inv_mul_setIntegral, hE_real, hE_int]
    norm_num
  have hlb : factorContLowerBound H j (71 / 72) ≤ 11 / 9 := by
    have hX_int : Integrable (X j) P := hXj_eq ▸ hX₀_int
    have hle := factorContLowerBound_le_mesRisk X Prod.fst hX_m measurable_fst j (p := 71 / 72)
      (by norm_num) hX_int (by rwa [hS_agg, hvar_3])
    rw [show (fun i ↦ P.map (fun ω ↦ (X i ω, ω.1))) = H from funext hH_law, hmes_eq] at hle
    exact hle
  have hnum : (11 / 9 : ℝ) < (1 + 71 / 72) / 2 + 1 / 2 := by norm_num
  exact ⟨hlb, hnum, hlb.trans_lt hnum⟩

end Example24Part1Counterexample

/-! ### 2. Example 2.4 Part (2) Counterexample at `p = 1 / 2` -/

section Example24Part2Counterexample

private lemma integrable_id_gaussian01 : Integrable id (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl

private lemma integrable_mul_gaussianPDFReal01 :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := id)).mp integrable_id_gaussian01
  simpa only [smul_eq_mul, mul_comm, id_eq] using h

private lemma tendsto_gaussianPDFReal01_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have heq : gaussianPDFReal 0 1 = fun z : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)) :=
    funext TauCeti.Probability.gaussianPDFReal_zero_one
  rw [heq]
  have hpow : Tendsto (fun z : ℝ ↦ -(z ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num)).atTop_div_const zero_lt_two)
  simpa using (Real.tendsto_exp_atBot.comp hpow).const_mul (√(2 * π))⁻¹

private lemma continuous_gaussianPDFReal01 : Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).continuousAt

private lemma integral_Ioi_mul_gaussianPDFReal01 (a : ℝ) :
    ∫ z in Set.Ioi a, z * gaussianPDFReal 0 1 z = gaussianPDFReal 0 1 a := by
  have hderiv : ∀ z ∈ Set.Ici a,
      HasDerivAt (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) (z * gaussianPDFReal 0 1 z) z :=
    fun z _ ↦ by
      convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).neg using 1
      simp only [sub_zero, NNReal.coe_one, div_one]; ring
  have hlim : Tendsto (fun x : ℝ ↦ -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal01_atTop.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    integrable_mul_gaussianPDFReal01.integrableOn hlim
  linarith

private lemma setIntegral_Ioi_gaussian01_mul (a : ℝ) {g : ℝ → ℝ}
    (_hg : IntegrableOn g (Set.Ioi a) (gaussianReal 0 1)) :
    ∫ z in Set.Ioi a, g z ∂(gaussianReal 0 1) = ∫ z in Set.Ioi a, g z * gaussianPDFReal 0 1 z := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  rw [toReal_gaussianPDF, smul_eq_mul, mul_comm]

private lemma integral_Ioi_add_gaussian01 (y a : ℝ) :
    ∫ z in Set.Ioi a, (y + z) ∂(gaussianReal 0 1) =
      y * cdf (gaussianReal 0 1) (-a) + gaussianPDFReal 0 1 a := by
  have hint_c : IntegrableOn (fun _ : ℝ ↦ y) (Set.Ioi a) (gaussianReal 0 1) :=
    integrableOn_const (measure_ne_top _ _)
  have hint_id : IntegrableOn (fun z : ℝ ↦ z) (Set.Ioi a) (gaussianReal 0 1) :=
    integrable_id_gaussian01.integrableOn
  rw [integral_add hint_c hint_id, setIntegral_const,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero a,
    setIntegral_Ioi_gaussian01_mul a hint_id, integral_Ioi_mul_gaussianPDFReal01 a]
  simp [smul_eq_mul, mul_comm]

private lemma integral_Ioi_sub_gaussian01 (y a : ℝ) :
    ∫ z in Set.Ioi a, (y - z) ∂(gaussianReal 0 1) =
      y * cdf (gaussianReal 0 1) (-a) - gaussianPDFReal 0 1 a := by
  have hint_c : IntegrableOn (fun _ : ℝ ↦ y) (Set.Ioi a) (gaussianReal 0 1) :=
    integrableOn_const (measure_ne_top _ _)
  have hint_id : IntegrableOn (fun z : ℝ ↦ z) (Set.Ioi a) (gaussianReal 0 1) :=
    integrable_id_gaussian01.integrableOn
  rw [integral_sub hint_c hint_id, setIntegral_const,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero a,
    setIntegral_Ioi_gaussian01_mul a hint_id, integral_Ioi_mul_gaussianPDFReal01 a]
  simp [smul_eq_mul, mul_comm]

private lemma gaussian01_tail_diff_neg {y v : ℝ} (hy : y < -4) (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    (∫ z in Set.Ioi ((v - y) / 3), (y + z) ∂(gaussianReal 0 1)) -
      (∫ z in Set.Ioi (v - y), (y - z) ∂(gaussianReal 0 1)) ≤
      -(1 / 24 : ℝ) * gaussianPDFReal 0 1 ((v - y) / 3) := by
  set φ : ℝ → ℝ := gaussianPDFReal 0 1
  set Φ : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x
  set a : ℝ := (v - y) / 3
  have ha_gt : 4 / 3 < a := by dsimp only [a]; linarith
  have ha_pos : 0 < a := by linarith
  have hy_bound : (21 / 8 : ℝ) * a ≤ -y := by
    have : -y = 3 * a - v := by dsimp only [a]; ring
    linarith
  have hrew : (∫ z in Set.Ioi a, (y + z) ∂(gaussianReal 0 1)) -
      (∫ z in Set.Ioi (3 * a), (y - z) ∂(gaussianReal 0 1)) =
      -((-y) * (Φ (3 * a) - Φ a)) + φ a + φ (3 * a) := by
    rw [integral_Ioi_add_gaussian01 y a, integral_Ioi_sub_gaussian01 y (3 * a)]
    dsimp only [Φ]
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg a,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg (3 * a)]
    ring
  rw [show v - y = 3 * a by dsimp only [a]; ring, hrew]
  have hc_ge : (2 / (3 * a)) * (φ a - φ (3 * a / 2)) ≤ Φ (3 * a) - Φ a := by
    have hftc_phi : Φ (3 * a) - Φ a = ∫ z in a..(3 * a), φ z := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦
        TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z) ?_).symm
      exact continuous_gaussianPDFReal01.intervalIntegrable _ _
    have hftc_sub : Φ (3 * a / 2) - Φ a = ∫ z in a..(3 * a / 2), φ z := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦
        TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero z) ?_).symm
      exact continuous_gaussianPDFReal01.intervalIntegrable _ _
    have hmono_phi : Φ (3 * a / 2) ≤ Φ (3 * a) :=
      monotone_cdf (gaussianReal 0 1) (by linarith)
    have hint_mul : ∫ z in a..(3 * a / 2), z * φ z = φ a - φ (3 * a / 2) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := 3 * a / 2)
        (f := fun z ↦ -φ z) (f' := fun z ↦ z * φ z)
        (fun z _ ↦ by
          convert (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 z).neg using 1
          simp only [sub_zero, NNReal.coe_one, div_one]; ring)
        ((continuous_id.mul continuous_gaussianPDFReal01).intervalIntegrable _ _)
      linarith
    have hlow_int : ∫ z in a..(3 * a / 2), (2 / (3 * a)) * (z * φ z) ≤
        ∫ z in a..(3 * a / 2), φ z := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (((continuous_id.mul continuous_gaussianPDFReal01).intervalIntegrable _ _).const_mul _)
        (continuous_gaussianPDFReal01.intervalIntegrable _ _)
        fun z hz ↦ ?_
      have hφ_nn : 0 ≤ φ z := (gaussianPDFReal_pos 0 1 z one_ne_zero).le
      have hratio : (2 / (3 * a)) * z ≤ 1 := by
        calc (2 / (3 * a)) * z ≤ (2 / (3 * a)) * (3 * a / 2) :=
              mul_le_mul_of_nonneg_left hz.2 (by positivity)
          _ = 1 := by field_simp [ha_pos.ne']
      calc (2 / (3 * a)) * (z * φ z) = ((2 / (3 * a)) * z) * φ z := by ring
        _ ≤ 1 * φ z := mul_le_mul_of_nonneg_right hratio hφ_nn
        _ = φ z := one_mul _
    rw [intervalIntegral.integral_const_mul, hint_mul] at hlow_int
    linarith [hftc_sub]
  have hy_diff_ge : (7 / 4 : ℝ) * (φ a - φ (3 * a / 2)) ≤ (-y) * (Φ (3 * a) - Φ a) := by
    have hdiff_nn : 0 ≤ φ a - φ (3 * a / 2) :=
      sub_nonneg.mpr (TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 ha_pos.le
        (Set.mem_Ici.mpr (by linarith)) (by linarith))
    have hcoeff : 7 / 4 ≤ (-y) * (2 / (3 * a)) := by
      have : (21 / 8 : ℝ) * a * (2 / (3 * a)) = 7 / 4 := by field_simp [ha_pos.ne']; ring
      nlinarith [div_pos zero_lt_two (by linarith : 0 < 3 * a)]
    calc (7 / 4 : ℝ) * (φ a - φ (3 * a / 2))
        ≤ ((-y) * (2 / (3 * a))) * (φ a - φ (3 * a / 2)) :=
          mul_le_mul_of_nonneg_right hcoeff hdiff_nn
      _ = (-y) * ((2 / (3 * a)) * (φ a - φ (3 * a / 2))) := by ring
      _ ≤ (-y) * (Φ (3 * a) - Φ a) := mul_le_mul_of_nonneg_left hc_ge (by linarith)
  have hφ_mid : φ (3 * a / 2) ≤ (1 / 3 : ℝ) * φ a := by
    have hexp_ge : (3 : ℝ) ≤ Real.exp (10 / 9) := by
      have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 / 9 by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at hsum
      norm_num at hsum
      linarith
    have ha2 : 10 / 9 ≤ 5 / 8 * a ^ 2 := by nlinarith
    have hexp_le : Real.exp (-(5 / 8 * a ^ 2)) ≤ 1 / 3 := by
      calc Real.exp (-(5 / 8 * a ^ 2)) = (Real.exp (5 / 8 * a ^ 2))⁻¹ := Real.exp_neg _
        _ ≤ (Real.exp (10 / 9))⁻¹ := inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ha2)
        _ ≤ 3⁻¹ := inv_anti₀ (by norm_num) hexp_ge
        _ = 1 / 3 := (one_div (3 : ℝ)).symm
    have hsqrt_nn : 0 ≤ (√(2 * π))⁻¹ := by positivity
    calc φ (3 * a / 2)
        = (√(2 * π))⁻¹ * Real.exp (-((3 * a / 2) ^ 2 / 2)) :=
          TauCeti.Probability.gaussianPDFReal_zero_one _
      _ = (√(2 * π))⁻¹ * Real.exp (-(a ^ 2 / 2) + -(5 / 8 * a ^ 2)) := by ring_nf
      _ = φ a * Real.exp (-(5 / 8 * a ^ 2)) := by
          rw [Real.exp_add]; dsimp only [φ]
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
      _ ≤ φ a * (1 / 3) :=
          mul_le_mul_of_nonneg_left hexp_le (gaussianPDFReal_pos 0 1 a one_ne_zero).le
      _ = (1 / 3 : ℝ) * φ a := mul_comm _ _
  have hφ_tail : φ (3 * a) ≤ (1 / 8 : ℝ) * φ a := by
    have ha2 : 7 ≤ 4 * a ^ 2 := by nlinarith
    have hexp_ge : (8 : ℝ) ≤ Real.exp 7 := by linarith [Real.add_one_le_exp (7 : ℝ)]
    have hexp_le : Real.exp (-(4 * a ^ 2)) ≤ 1 / 8 := by
      calc Real.exp (-(4 * a ^ 2)) = (Real.exp (4 * a ^ 2))⁻¹ := Real.exp_neg _
        _ ≤ (Real.exp 7)⁻¹ := inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ha2)
        _ ≤ 8⁻¹ := inv_anti₀ (by norm_num) hexp_ge
        _ = 1 / 8 := (one_div (8 : ℝ)).symm
    calc φ (3 * a)
        = (√(2 * π))⁻¹ * Real.exp (-((3 * a) ^ 2 / 2)) :=
          TauCeti.Probability.gaussianPDFReal_zero_one _
      _ = (√(2 * π))⁻¹ * Real.exp (-(a ^ 2 / 2) + -(4 * a ^ 2)) := by ring_nf
      _ = φ a * Real.exp (-(4 * a ^ 2)) := by
          rw [Real.exp_add]; dsimp only [φ]
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
      _ ≤ φ a * (1 / 8) :=
          mul_le_mul_of_nonneg_left hexp_le (gaussianPDFReal_pos 0 1 a one_ne_zero).le
      _ = (1 / 8 : ℝ) * φ a := mul_comm _ _
  linarith

/-- **Counterexample to $m_2^f(p) = 0$ in Example 2.4 Part (2)**:
with `H i` being the marginal laws of `(example24GaussianFactor i Y U, Y)` under
`Y ~ N(0, 1)` independent of `U ~ Unif[0, 1]`, at `p = 1 / 2` the `Y`-dependent coupling
`X₀ = -Y + Z`, `X₁ = Y + 1_{Y < -4} Z - 1_{Y ≥ -4} Z`, `X₂ = Y + Z` (`Z ~ N(0, 1)` independent
of `Y`) satisfies `(X_i, Y) ~ H_i` and `F_S(VaR_{1/2}(S)) = 1 / 2`, yet
`MES_{1/2}(X_1, S) < 0`, so `factorContLowerBound H 1 (1 / 2) < 0`. -/
theorem example24_part2_factorContLowerBound_neg :
    let H : Fin 3 → Measure (ℝ × ℝ) := fun i ↦
      ((gaussianReal 0 1).prod unitUniformMeasure).map
        (fun ω : ℝ × ℝ ↦ (example24GaussianFactor i ω.1 ω.2, ω.1))
    factorContLowerBound H 1 (1 / 2) < 0 := by
  intro H
  let PY : Measure ℝ := gaussianReal 0 1
  let PZ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := PY.prod PZ
  let X : Fin 3 → ℝ × ℝ → ℝ :=
    ![fun ω ↦ -ω.1 + ω.2, fun ω ↦ ω.1 + if ω.1 < -4 then ω.2 else -ω.2, fun ω ↦ ω.1 + ω.2]
  have hX_m : ∀ i : Fin 3, Measurable (X i) := fun i ↦ by
    fin_cases i <;> dsimp [X]
    · exact measurable_fst.neg.add measurable_snd
    · exact measurable_fst.add
        (Measurable.ite (measurableSet_Iio.preimage measurable_fst) measurable_snd
          measurable_snd.neg)
    · exact measurable_fst.add measurable_snd
  have hneg_N01 : PZ.map (fun z : ℝ ↦ -z) = PZ := by
    simpa [PZ] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hq_m : Measurable (gaussianReal 0 1).quantile := Measure.measurable_quantile _
  have hq1_m : Measurable (fun u : ℝ ↦ (gaussianReal 0 1).quantile (1 - u)) := by fun_prop
  have hP_from_U (g : ℝ → ℝ) (hg : Measurable g) (hlaw : unitUniformMeasure.map g = PZ) :
      (PY.prod unitUniformMeasure).map (Prod.map id g) = P := by
    rw [← Measure.map_prod_map PY unitUniformMeasure measurable_id hg, Measure.map_id, hlaw]
  have hsw_inv : P.map (fun ω : ℝ × ℝ ↦ (ω.1, if ω.1 < -4 then ω.2 else -ω.2)) = P := by
    let φ : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1, if ω.1 < -4 then ω.2 else -ω.2)
    have hφ_m : Measurable φ := measurable_fst.prodMk
      (Measurable.ite (measurableSet_Iio.preimage measurable_fst) measurable_snd measurable_snd.neg)
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hφ_m hs, Measure.prod_apply (hs.preimage hφ_m), Measure.prod_apply hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y < -4
    · have hpre : Prod.mk y ⁻¹' (φ ⁻¹' s) = Prod.mk y ⁻¹' s := by
        ext z; simp [φ, hy]
      rw [hpre]
    · have hs_y : MeasurableSet (Prod.mk y ⁻¹' s) :=
        hs.preimage (measurable_const.prodMk measurable_id)
      have hpre : Prod.mk y ⁻¹' (φ ⁻¹' s) = (fun z : ℝ ↦ -z) ⁻¹' (Prod.mk y ⁻¹' s) := by
        ext z; simp [φ, hy]
      rw [hpre, ← Measure.map_apply measurable_neg hs_y, hneg_N01]
  have hH_law : ∀ i : Fin 3, P.map (fun ω ↦ (X i ω, ω.1)) = H i := fun i ↦ by
    fin_cases i
    · have hmap := hP_from_U _ hq1_m (map_unitUniform_quantile_one_sub _)
      change P.map (fun ω ↦ (X 0 ω, ω.1)) = H 0
      rw [show H 0 = ((PY.prod unitUniformMeasure).map (fun ω ↦ (-ω.1 + (gaussianReal 0 1).quantile
          (1 - ω.2), ω.1))) from rfl,
        show (fun ω : ℝ × ℝ ↦ (-ω.1 + (gaussianReal 0 1).quantile (1 - ω.2), ω.1)) =
          (fun ω : ℝ × ℝ ↦ (X 0 ω, ω.1)) ∘ Prod.map id (fun u ↦ (gaussianReal 0 1).quantile
            (1 - u)) from rfl,
        ← Measure.map_map ((hX_m 0).prodMk measurable_fst) (measurable_id.prodMap hq1_m), hmap]
    · have hmap := hP_from_U _ hq_m (map_unitUniform_quantile _)
      change P.map (fun ω ↦ (X 1 ω, ω.1)) = H 1
      have h1 : H 1 = P.map (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1)) := by
        rw [show H 1 = (PY.prod unitUniformMeasure).map
            (fun ω : ℝ × ℝ ↦ (ω.1 + (gaussianReal 0 1).quantile ω.2, ω.1)) from rfl,
          show (fun ω : ℝ × ℝ ↦ (ω.1 + (gaussianReal 0 1).quantile ω.2, ω.1)) =
            (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1)) ∘ Prod.map id (gaussianReal 0 1).quantile from rfl,
          ← Measure.map_map (by fun_prop) (measurable_id.prodMap hq_m), hmap]
      have hφ_m : Measurable (fun ω : ℝ × ℝ ↦ (ω.1, if ω.1 < -4 then ω.2 else -ω.2)) :=
        measurable_fst.prodMk (Measurable.ite (measurableSet_Iio.preimage measurable_fst)
          measurable_snd measurable_snd.neg)
      rw [h1, show (fun ω : ℝ × ℝ ↦ (X 1 ω, ω.1)) =
          (fun ω : ℝ × ℝ ↦ (ω.1 + ω.2, ω.1)) ∘
            (fun ω : ℝ × ℝ ↦ (ω.1, if ω.1 < -4 then ω.2 else -ω.2)) from by
            ext ω <;> simp [X],
        ← Measure.map_map (by fun_prop) hφ_m, hsw_inv]
    · have hmap := hP_from_U _ hq1_m (map_unitUniform_quantile_one_sub _)
      change P.map (fun ω ↦ (X 2 ω, ω.1)) = H 2
      rw [show H 2 = ((PY.prod unitUniformMeasure).map (fun ω ↦ (ω.1 + (gaussianReal 0 1).quantile
          (1 - ω.2), ω.1))) from rfl,
        show (fun ω : ℝ × ℝ ↦ (ω.1 + (gaussianReal 0 1).quantile (1 - ω.2), ω.1)) =
          (fun ω : ℝ × ℝ ↦ (X 2 ω, ω.1)) ∘ Prod.map id (fun u ↦ (gaussianReal 0 1).quantile
            (1 - u)) from rfl,
        ← Measure.map_map ((hX_m 2).prodMk measurable_fst) (measurable_id.prodMap hq1_m), hmap]
  let S : ℝ × ℝ → ℝ := aggRisk X
  have hS_m : Measurable S := measurable_aggRisk hX_m
  have hS_eq : ∀ ω : ℝ × ℝ, S ω = if ω.1 < -4 then ω.1 + 3 * ω.2 else ω.1 + ω.2 := fun ω ↦ by
    simp only [S, aggRisk_apply, Fin.sum_univ_three, X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    split_ifs <;> ring
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hS_m.aemeasurable).mpr inferInstance
  have hns_01 : NullSingletonClass PZ := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have : NullSingletonClass (P.map S) := ⟨fun r ↦ by
    rw [Measure.map_apply hS_m (measurableSet_singleton r),
      Measure.prod_apply (hS_m (measurableSet_singleton r))]
    have hzero : ∀ y : ℝ, PZ (Prod.mk y ⁻¹' (S ⁻¹' {r})) = 0 := fun y ↦ by
      have hset : Prod.mk y ⁻¹' (S ⁻¹' {r}) = {if y < -4 then (r - y) / 3 else r - y} := by
        ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, hS_eq]
        split_ifs <;> constructor <;> intro h <;> linarith
      rw [hset, measure_singleton]
    simp_rw [hzero]; simp⟩
  set v : ℝ := varRisk P (1 / 2) S
  have hcdf_v : cdf (P.map S) v = 1 / 2 :=
    cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _)
      ⟨by norm_num, by norm_num⟩
  have hsum_law : P.map (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) = gaussianReal 0 2 := by
    have h := gaussianReal_add_gaussianReal_of_indepFun (P := P) (m₁ := 0) (v₁ := 1) (m₂ := 0)
      (v₂ := 1) (indepFun_prod measurable_id measurable_id)
      ⟨measurable_fst.aemeasurable, by
        change P.map Prod.fst = gaussianReal 0 1
        rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
      ⟨measurable_snd.aemeasurable, by
        change P.map Prod.snd = gaussianReal 0 1
        rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
    exact h.trans (by congr 1 <;> norm_num)
  have hv_pos : 0 < v := by
    have hcdf_sum0 : P.real {ω : ℝ × ℝ | ω.1 + ω.2 ≤ 0} = 1 / 2 := by
      rw [show {ω : ℝ × ℝ | ω.1 + ω.2 ≤ 0} = (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) ⁻¹' Set.Iic 0 from rfl,
        ← map_measureReal_apply (by fun_prop : Measurable fun ω : ℝ × ℝ ↦ ω.1 + ω.2)
          measurableSet_Iic,
        hsum_law, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 (by norm_num)]
    let B : Set (ℝ × ℝ) := Set.Ioo (-8) (-4) ×ˢ Set.Ioo (8 / 3) 4
    have hB_m : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
    have hB_sub : B ⊆ {ω : ℝ × ℝ | ω.1 + ω.2 ≤ 0} ∧ Disjoint B (S ⁻¹' Set.Iic 0) := by
      refine ⟨fun ⟨y, z⟩ ⟨hy, hz⟩ ↦ show y + z ≤ 0 by linarith [hy.2, hz.2],
        Set.disjoint_left.mpr fun ⟨y, z⟩ ⟨hy, hz⟩ hS0 ↦ ?_⟩
      simp only [Set.mem_preimage, Set.mem_Iic, hS_eq] at hS0
      dsimp only at hy hz
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy.2 h] at hS0
      linarith [hy.1, hz.1]
    have hsub_S0 : S ⁻¹' Set.Iic 0 ⊆ {ω : ℝ × ℝ | ω.1 + ω.2 ≤ 0} := fun ⟨y, z⟩ h ↦ by
      simp only [Set.mem_preimage, Set.mem_Iic, hS_eq] at h
      split_ifs at h with hy
      · change y + z ≤ 0; linarith [hy]
      · exact h
    have hdisj_union : S ⁻¹' Set.Iic 0 ∪ B ⊆ {ω : ℝ × ℝ | ω.1 + ω.2 ≤ 0} :=
      Set.union_subset hsub_S0 hB_sub.1
    have hsum_le := measureReal_mono (μ := P) hdisj_union
    rw [measureReal_union hB_sub.2.symm hB_m, ← map_measureReal_apply hS_m measurableSet_Iic,
      ← cdf_eq_real, hcdf_sum0] at hsum_le
    have hB_pos : 0 < P.real B := by
      have h1 : 0 < PY.real (Set.Ioo (-8) (-4)) :=
        TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
          (l := ((-8 : ℝ) : EReal)) (r := ((-4 : ℝ) : EReal)) (by norm_num)
          fun _ hx ↦ ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
      have h2 : 0 < PZ.real (Set.Ioo (8 / 3) 4) :=
        TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
          (l := ((8 / 3 : ℝ) : EReal)) (r := ((4 : ℝ) : EReal)) (by norm_num)
          fun _ hx ↦ ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
      exact mul_pos h1 h2
    have hcdf0_lt : cdf (P.map S) 0 < cdf (P.map S) v := by linarith
    by_contra! hle
    exact hcdf0_lt.not_ge (monotone_cdf (P.map S) hle)
  have hv_le : v ≤ 1 / 2 := by
    have hint_pdf01 : Integrable (gaussianPDFReal 0 1) := by
      have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)
      simpa only [smul_eq_mul, mul_one] using h
    have htail_Y : PY.real (Set.Iio (-4)) ≤ 1 / 72 := by
      have heq_Iic : PY.real (Set.Iio (-4)) = cdf PY (-4) := by
        rw [cdf_eq_real]
        exact measureReal_congr (Iio_ae_eq_Iic' (measure_singleton (-4)))
      have hint_ge : 4 * cdf PY (-4) ≤ ∫ t in Set.Ioi 4, t * gaussianPDFReal 0 1 t := by
        have hid4 : cdf PY (-4) = ∫ t in Set.Ioi 4, gaussianPDFReal 0 1 t := by
          simpa using (TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero 4).symm
        rw [hid4, ← integral_const_mul]
        refine setIntegral_mono_on (hint_pdf01.integrableOn.const_mul 4)
          integrable_mul_gaussianPDFReal01.integrableOn measurableSet_Ioi fun t ht ↦ ?_
        have hnn : 0 ≤ gaussianPDFReal 0 1 t := (gaussianPDFReal_pos 0 1 t one_ne_zero).le
        nlinarith [ht.out]
      have hpdf4_le : gaussianPDFReal 0 1 4 ≤ 1 / 18 := by
        rw [TauCeti.Probability.gaussianPDFReal_zero_one]
        have hsqrt_ge : (2 : ℝ) ≤ √(2 * π) := by
          nth_rw 1 [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
        have hinv_le : (√(2 * π))⁻¹ ≤ 1 / 2 := by
          simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hsqrt_ge
        have hexp_le : Real.exp (-(4 ^ 2 / 2 : ℝ)) ≤ 1 / 9 := by
          rw [show -(4 ^ 2 / 2 : ℝ) = -8 by norm_num, Real.exp_neg]
          simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 9)
            (by linarith [Real.add_one_le_exp (8 : ℝ)])
        have hinv_nn : 0 ≤ (√(2 * π))⁻¹ := by positivity
        have hexp_nn : 0 ≤ Real.exp (-(4 ^ 2 / 2 : ℝ)) := (Real.exp_pos _).le
        nlinarith
      rw [heq_Iic]
      linarith [integral_Ioi_mul_gaussianPDFReal01 4]
    have hsum_tail : P.real {ω : ℝ × ℝ | 1 / 2 < ω.1 + ω.2} ≤ 1 / 2 - 17 / 162 := by
      have hprob_eq : P.real {ω : ℝ × ℝ | 1 / 2 < ω.1 + ω.2} =
          1 - cdf (gaussianReal 0 1) (1 / (2 * √2)) := by
        rw [show {ω : ℝ × ℝ | 1 / 2 < ω.1 + ω.2} =
            (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) ⁻¹' Set.Ioi (1 / 2) from rfl,
          ← map_measureReal_apply (by fun_prop : Measurable fun ω : ℝ × ℝ ↦ ω.1 + ω.2)
            measurableSet_Ioi,
          hsum_law, Measure.measureReal_Ioi_eq_one_sub_cdf,
          TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 (by norm_num) (1 / 2)]
        simp only [sub_zero, NNReal.coe_ofNat, div_div]
      have hinv_gt : 1 / 3 < 1 / (2 * √2) := by
        have hsq : 2 * √2 < 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3),
            show 2 * √2 = √(2 ^ 2) * √2 by rw [Real.sqrt_sq (by norm_num)],
            ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact one_div_lt_one_div_of_lt (by positivity) hsq
      have hcdf_13 : 1 / 2 + 17 / 162 ≤ cdf (gaussianReal 0 1) (1 / 3) := by
        have hftc : cdf (gaussianReal 0 1) (1 / 3) - 1 / 2 =
            ∫ t in (0 : ℝ)..(1 / 3), gaussianPDFReal 0 1 t := by
          rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
            TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
            (continuous_gaussianPDFReal01.intervalIntegrable _ _)).symm
        have hlow : (1 / 3 : ℝ) * gaussianPDFReal 0 1 (1 / 3) ≤
            ∫ t in (0 : ℝ)..(1 / 3), gaussianPDFReal 0 1 t := by
          have hconst : (1 / 3 : ℝ) * gaussianPDFReal 0 1 (1 / 3) =
              ∫ _t in (0 : ℝ)..(1 / 3), gaussianPDFReal 0 1 (1 / 3) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          rw [hconst]
          exact intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
            (continuous_gaussianPDFReal01.intervalIntegrable _ _)
            fun t ht ↦ TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 ht.1
              (by norm_num) ht.2
        have hpdf_13 : 17 / 54 ≤ gaussianPDFReal 0 1 (1 / 3) := by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          have hsqrt_le : √(2 * π) ≤ 3 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
            exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
          have hinv_ge : 1 / 3 ≤ (√(2 * π))⁻¹ := by
            simpa [one_div] using inv_anti₀ (by positivity) hsqrt_le
          have hexp_ge : 17 / 18 ≤ Real.exp (-((1 / 3 : ℝ) ^ 2 / 2)) := by
            linarith [Real.add_one_le_exp (-((1 / 3 : ℝ) ^ 2 / 2))]
          nlinarith
        linarith
      linarith [monotone_cdf (gaussianReal 0 1) hinv_gt.le]
    have hsub : S ⁻¹' Set.Ioi (1 / 2) ⊆
        {ω : ℝ × ℝ | 1 / 2 < ω.1 + ω.2} ∪ (Set.Iio (-4) ×ˢ Set.univ) := by
      intro ⟨y, z⟩ hSgt
      simp only [Set.mem_preimage, Set.mem_Ioi, hS_eq] at hSgt
      by_cases hy : y < -4
      · exact Or.inr ⟨hy, Set.mem_univ z⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)] at hSgt
        exact Or.inl hSgt
    have hmeas_Ioi : P.real (S ⁻¹' Set.Ioi (1 / 2)) ≤
        P.real {ω : ℝ × ℝ | 1 / 2 < ω.1 + ω.2} + P.real (Set.Iio (-4) ×ˢ Set.univ) :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hprod_Y : P.real (Set.Iio (-4) ×ˢ Set.univ) = PY.real (Set.Iio (-4)) := by
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    have hcdf_12 : 1 / 2 < cdf (P.map S) (1 / 2) := by
      have h1 : 1 - cdf (P.map S) (1 / 2) = P.real (S ⁻¹' Set.Ioi (1 / 2)) := by
        rw [← map_measureReal_apply hS_m measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf]
      linarith
    by_contra! hlt
    exact hcdf_12.not_ge ((monotone_cdf (P.map S) hlt.le).trans hcdf_v.le)
  have hX1_int : Integrable (X 1) P := by
    have hnorm : Integrable (fun ω : ℝ × ℝ ↦ |ω.1| + |ω.2|) P :=
      (integrable_id_gaussian01.abs.comp_fst (ν := PZ)).add
        (integrable_id_gaussian01.abs.comp_snd (μ := PY))
    refine Integrable.mono' hnorm (hX_m 1).aestronglyMeasurable (ae_of_all P fun ⟨y, z⟩ ↦ ?_)
    rw [Real.norm_eq_abs]
    simp only [X, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs
    · exact abs_add_le y z
    · simpa only [abs_neg] using abs_add_le y (-z)
  have hdiff_int : Integrable (fun ω : ℝ × ℝ ↦ ω.1 - ω.2) P :=
    (integrable_id_gaussian01.comp_fst (ν := PZ)).sub
      (integrable_id_gaussian01.comp_snd (μ := PY))
  let E : Set (ℝ × ℝ) := S ⁻¹' Set.Ioi v
  let E₀ : Set (ℝ × ℝ) := (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) ⁻¹' Set.Ioi v
  have hE_m : MeasurableSet E := hS_m measurableSet_Ioi
  have hE₀_m : MeasurableSet E₀ := (measurable_fst.add measurable_snd) measurableSet_Ioi
  have hE₀_zero : ∫ ω in E₀, (ω.1 - ω.2) ∂P = 0 := by
    let I : ℝ := ∫ ω, E₀.indicator (fun ω : ℝ × ℝ ↦ ω.1 - ω.2) ω ∂P
    have hswap : P.map Prod.swap = P := Measure.prod_swap
    have hI_neg : I = -I := by
      calc I = ∫ ω, E₀.indicator (fun ω : ℝ × ℝ ↦ ω.1 - ω.2) ω ∂(P.map Prod.swap) := by
              rw [hswap]
        _ = ∫ ω, E₀.indicator (fun ω : ℝ × ℝ ↦ ω.1 - ω.2) (Prod.swap ω) ∂P :=
              integral_map measurable_swap.aemeasurable (by
                rw [hswap]; exact (hdiff_int.indicator hE₀_m).aestronglyMeasurable)
        _ = ∫ ω, -(E₀.indicator (fun ω : ℝ × ℝ ↦ ω.1 - ω.2) ω) ∂P := by
              refine integral_congr_ae (ae_of_all P fun ⟨y, z⟩ ↦ ?_)
              have hmem : (z, y) ∈ E₀ ↔ (y, z) ∈ E₀ := by
                simp only [E₀, Set.mem_preimage, Set.mem_Ioi]; constructor <;> intro h <;> linarith
              by_cases h : (y, z) ∈ E₀
              · simp [h, hmem.mpr h]
              · simp [h, mt hmem.mp h]
        _ = -I := integral_neg _
    rw [← integral_indicator hE₀_m]
    linarith
  let g : ℝ × ℝ → ℝ := fun ω ↦ E.indicator (X 1) ω - E₀.indicator (fun ω ↦ ω.1 - ω.2) ω
  have hg_int : Integrable g P := (hX1_int.indicator hE_m).sub (hdiff_int.indicator hE₀_m)
  have hslice_g : ∀ y : ℝ, ∫ z, g (y, z) ∂PZ =
      if y < -4 then (∫ z in Set.Ioi ((v - y) / 3), (y + z) ∂PZ) -
        (∫ z in Set.Ioi (v - y), (y - z) ∂PZ) else 0 := fun y ↦ by
    by_cases hy : y < -4
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hy h]
      have h1 : (fun z : ℝ ↦ E.indicator (X 1) (y, z)) =
          (Set.Ioi ((v - y) / 3)).indicator (fun z ↦ y + z) := by
        ext z
        have hiff : (y, z) ∈ E ↔ (v - y) / 3 < z := by
          simp only [E, Set.mem_preimage, Set.mem_Ioi, hS_eq, hy, ↓reduceIte]
          constructor <;> intro h <;> linarith
        by_cases hz : (v - y) / 3 < z
        · simp [hiff.mpr hz, hz, X, hy]
        · simp [mt hiff.mp hz, hz]
      have h2 : (fun z : ℝ ↦ E₀.indicator (fun ω : ℝ × ℝ ↦ ω.1 - ω.2) (y, z)) =
          (Set.Ioi (v - y)).indicator (fun z ↦ y - z) := by
        ext z
        have hiff : (y, z) ∈ E₀ ↔ v - y < z := by
          simp only [E₀, Set.mem_preimage, Set.mem_Ioi]
          constructor <;> intro h <;> linarith
        by_cases hz : v - y < z
        · simp [hiff.mpr hz, hz]
        · simp [mt hiff.mp hz, hz]
      have hint1 : Integrable (fun z : ℝ ↦ E.indicator (X 1) (y, z)) PZ := by
        rw [h1]
        exact ((integrable_const y).add integrable_id_gaussian01).indicator measurableSet_Ioi
      have hint2 : Integrable (fun z : ℝ ↦ E₀.indicator (fun ω : ℝ × ℝ ↦ ω.1 - ω.2) (y, z)) PZ := by
        rw [h2]
        exact ((integrable_const y).sub integrable_id_gaussian01).indicator measurableSet_Ioi
      dsimp only [g]
      rw [integral_sub hint1 hint2, h1, h2, integral_indicator measurableSet_Ioi,
        integral_indicator measurableSet_Ioi]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy]
      have hzero : ∀ z : ℝ, g (y, z) = 0 := fun z ↦ by
        have hmem : (y, z) ∈ E ↔ (y, z) ∈ E₀ := by
          simp only [E, E₀, Set.mem_preimage, Set.mem_Ioi, hS_eq, hy, ↓reduceIte]
        by_cases hz : (y, z) ∈ E₀
        · simp [g, hmem.mpr hz, hz, X, hy]
        · simp [g, mt hmem.mp hz, hz]
      simp_rw [hzero]; simp
  have hint_E : ∫ ω in E, X 1 ω ∂P < 0 := by
    have heq_g : ∫ ω in E, X 1 ω ∂P = ∫ y, (∫ z, g (y, z) ∂PZ) ∂PY := by
      rw [← integral_indicator hE_m, ← sub_zero (∫ ω, E.indicator (X 1) ω ∂P), ← hE₀_zero,
        ← integral_indicator hE₀_m, ← integral_sub (hX1_int.indicator hE_m)
          (hdiff_int.indicator hE₀_m)]
      exact integral_prod g hg_int
    let b : ℝ → ℝ :=
      (Set.Ioo (-5 : ℝ) (-4)).indicator (fun _ ↦ -(1 / 24 : ℝ) * gaussianPDFReal 0 1 (11 / 6))
    have hb_int : Integrable b PY :=
      (integrable_const (-(1 / 24 : ℝ) * gaussianPDFReal 0 1 (11 / 6))).indicator
        measurableSet_Ioo
    have hle_b : ∀ y : ℝ, (∫ z, g (y, z) ∂PZ) ≤ b y := fun y ↦ by
      rw [hslice_g y]
      split_ifs with hy
      · have hneg := gaussian01_tail_diff_neg hy hv_pos.le hv_le
        have hpos_g : 0 < gaussianPDFReal 0 1 ((v - y) / 3) :=
          gaussianPDFReal_pos 0 1 _ one_ne_zero
        by_cases hy54 : y ∈ Set.Ioo (-5 : ℝ) (-4)
        · rw [show b y = -(1 / 24 : ℝ) * gaussianPDFReal 0 1 (11 / 6) from
              Set.indicator_of_mem hy54 _]
          have hanti : gaussianPDFReal 0 1 (11 / 6) ≤ gaussianPDFReal 0 1 ((v - y) / 3) :=
            TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
              (show (0 : ℝ) ≤ (v - y) / 3 by linarith [hv_pos, hy54.2])
              (by norm_num) (by linarith [hv_le, hy54.1])
          linarith
        · rw [show b y = 0 from Set.indicator_of_notMem hy54 _]
          linarith
      · by_cases hy54 : y ∈ Set.Ioo (-5 : ℝ) (-4)
        · exact False.elim (hy hy54.2)
        · rw [show b y = 0 from Set.indicator_of_notMem hy54 _]
    have hb_val : ∫ y, b y ∂PY =
        -(1 / 24 : ℝ) * gaussianPDFReal 0 1 (11 / 6) * PY.real (Set.Ioo (-5) (-4)) := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_comm]
    have hpos_meas : 0 < PY.real (Set.Ioo (-5) (-4)) :=
      TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
        (l := ((-5 : ℝ) : EReal)) (r := ((-4 : ℝ) : EReal)) (by norm_num)
        fun _ hx ↦ ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
    have hpos_pdf : 0 < gaussianPDFReal 0 1 (11 / 6) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hmono := integral_mono hg_int.integral_prod_left hb_int hle_b
    rw [← heq_g, hb_val] at hmono
    nlinarith
  have hE_real : P.real E = 1 / 2 := by
    rw [← map_measureReal_apply hS_m measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf,
      hcdf_v]
    norm_num
  have hmes_neg : mesRisk P (1 / 2) (X 1) S < 0 := by
    rw [mesRisk_apply, show rvValueAtRisk P (1 / 2) S = v from rfl,
      integral_cond_eq_inv_mul_setIntegral, hE_real]
    linarith
  have hlb := factorContLowerBound_le_mesRisk X Prod.fst hX_m measurable_fst 1 (p := 1 / 2)
    ⟨by norm_num, by norm_num⟩ hX1_int hcdf_v
  rw [show (fun i ↦ P.map (fun ω ↦ (X i ω, ω.1))) = H from funext hH_law] at hlb
  exact hlb.trans_lt hmes_neg

end Example24Part2Counterexample

end Papers.arxiv_2504_19953
