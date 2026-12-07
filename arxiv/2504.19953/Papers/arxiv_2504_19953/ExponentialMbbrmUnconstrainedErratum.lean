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

public import Papers.arxiv_2504_19953.ExponentialMbbrmExample

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Real

/-!
# Example 3.3 Unconstrained Lower-Bound Erratum and Log-Integral Slice Helpers

Constructive refutation of the unconstrained lower-bound formula $m_j(p)$ in Example 3.3
(`\label{exponential example}`) of Chen, Furman, and Lin, *Static marginal expected shortfall:
Systemic risk measurement under dependence uncertainty* (`arXiv:2504.19953v2`), together with
reusable slice and logarithmic integral lemmas on `unitUniformMeasure`, strictly under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19953».example33_unconstrainedContLowerBound_lt_paper`:
  explicit two-piece coupling at `r₀ = r = 1`, `p = 20 / 31` refuting the paper's unconstrained
  lower-bound formula `m_j(p)`.
* `Papers.«arxiv-2504.19953».setIntegral_Ioo_01_split3`,
  `Papers.«arxiv-2504.19953».setIntegral_Ioo_01_split4`,
  `Papers.«arxiv-2504.19953».prod_unitUniform_setIntegral`,
  `Papers.«arxiv-2504.19953».log_div_bounds`,
  `Papers.«arxiv-2504.19953».inner_lower_tail_slice`,
  `Papers.«arxiv-2504.19953».inner_upper_tail_slice`,
  `Papers.«arxiv-2504.19953».integral_lower_tail_outer`,
  `Papers.«arxiv-2504.19953».integral_upper_tail_outer`:
  product-measure slice decomposition and exponential tail integral helpers used by
  `ExponentialMbbrmFactorErratum`.

## Source correspondence

* Section 3.3 (`\label{MBBRM}`, Example `\label{exponential example}`) of
  `MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Refutation of the Paper's Unconstrained Lower Bound `m_j(p)` -/

section UnconstrainedCounterexample

/-- **Erratum refuting the paper's `m_j(p)` formula in Example 3.3**:
at `r₀ = r = 1` (so `X_i ~ Exp(2)`) and `p = 20 / 31`, the two-piece coupling
`V(u) = if u ≤ 25 / 31 then 1 - u else u - 25 / 31` has `X₀, X₁ ~ Exp(2)`,
`VaR_{20/31}(S) = -log (150 / 961) / 2`, `F_S(VaR_{20/31}(S)) = 20 / 31`, and
`mesRisk < paper_mj`, proving `unconstrainedContLowerBound < paper_mj`. -/
theorem example33_unconstrainedContLowerBound_lt_paper :
    let p : ℝ := 20 / 31
    let V : ℝ → ℝ := fun u ↦ if u ≤ 25 / 31 then 1 - u else u - 25 / 31
    let X : Fin 2 → ℝ → ℝ := ![fun u ↦ -Real.log (1 - u) / 2, fun u ↦ -Real.log (1 - V u) / 2]
    let v₀ : ℝ := -Real.log (150 / 961) / 2
    let paper_mj : ℝ :=
      mesRisk unitUniformMeasure p (fun u ↦ -Real.log (1 - u) / 2)
        (fun u ↦ -Real.log (u * (1 - u)) / 2)
    (∀ i, unitUniformMeasure.map (X i) = expMeasure 2) ∧
    varRisk unitUniformMeasure p (aggRisk X) = v₀ ∧
    cdf (unitUniformMeasure.map (aggRisk X)) v₀ = p ∧
    mesRisk unitUniformMeasure p (X 0) (aggRisk X) =
      (31 / 22) * (11 / 31 + (25 / 31) * Real.log (25 / 31) - (5 / 31) * Real.log (5 / 31)) ∧
    mesRisk unitUniformMeasure p (X 0) (aggRisk X) ∈
      unconstrainedContMesSet (fun _ : Fin 2 ↦ expMeasure 2) 0 p ∧
    mesRisk unitUniformMeasure p (X 0) (aggRisk X) < paper_mj ∧
    unconstrainedContLowerBound (fun _ : Fin 2 ↦ expMeasure 2) 0 p < paper_mj := by
  intro p V X v₀ paper_mj
  have _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure zero_lt_two
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hV_m : Measurable V :=
    Measurable.ite measurableSet_Iic (measurable_const.sub measurable_id)
      (measurable_id.sub_const _)
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · exact (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg.div_const 2
    · exact (Real.measurable_log.comp (measurable_const.sub hV_m)).neg.div_const 2
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX_m
  have hX_map : ∀ i : Fin 2, unitUniformMeasure.map (X i) = expMeasure 2 := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · exact unitUniform_map_neg_log_div zero_lt_two
    · have hcomp : X 1 = X 0 ∘ V := rfl
      rw [hcomp, ← Measure.map_map (hX_m 0) hV_m, unitUniform_map_twoPiece]
      exact unitUniform_map_neg_log_div zero_lt_two
  have hS_piece1_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1, u ≤ 25 / 31 →
      aggRisk X u = -Real.log (u * (1 - u)) / 2 := fun u hu hu25 ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one, V]
    split_ifs
    · rw [sub_sub_cancel, Real.log_mul hu.1.ne' (sub_pos.mpr hu.2).ne']; ring
  have hS_piece2 : ∀ u ∈ Set.Ioo (25 / 31 : ℝ) 1,
      aggRisk X u = -Real.log ((1 - u) * (56 / 31 - u)) / 2 := fun u hu ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one, V]
    split_ifs with h
    · exact absurd h (not_le.mpr hu.1)
    · have hsub : 1 - (u - 25 / 31) = 56 / 31 - u := by ring
      rw [hsub, Real.log_mul (by linarith [hu.2]) (by linarith [hu.2])]
      ring
  have hpre_v : aggRisk X ⁻¹' Set.Iic v₀ ∩ Set.Ioo (0 : ℝ) 1 = Set.Icc (6 / 31) (26 / 31) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioo, Set.mem_Icc]
    constructor
    · rintro ⟨hle, hu⟩
      rcases le_or_gt u (25 / 31) with hu25 | hu25
      · rw [hS_piece1_le u hu hu25] at hle
        have h1 : Real.log (150 / 961) ≤ Real.log (u * (1 - u)) := by
          dsimp only [v₀] at hle; linarith
        have h2 : 150 / 961 ≤ u * (1 - u) :=
          (Real.log_le_log_iff (by norm_num) (mul_pos hu.1 (sub_pos.mpr hu.2))).mp h1
        have hfac : 0 ≤ (u - 6 / 31) * (25 / 31 - u) := by linarith
        rcases mul_nonneg_iff.mp hfac with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact ⟨by linarith, by linarith⟩
        · linarith
      · rw [hS_piece2 u ⟨hu25, hu.2⟩] at hle
        have h1 : Real.log (150 / 961) ≤ Real.log ((1 - u) * (56 / 31 - u)) := by
          dsimp only [v₀] at hle; linarith
        have h2 : 150 / 961 ≤ (1 - u) * (56 / 31 - u) :=
          (Real.log_le_log_iff (by norm_num)
            (mul_pos (by linarith [hu.2]) (by linarith [hu.2]))).mp h1
        have hfac : 0 ≤ (26 / 31 - u) * (61 / 31 - u) := by linarith
        rcases mul_nonneg_iff.mp hfac with ⟨h1', _⟩ | ⟨_, h2'⟩
        · exact ⟨by linarith, by linarith⟩
        · linarith [hu.2]
    · intro ⟨h1, h2⟩
      have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨?_, hu⟩
      rcases le_or_gt u (25 / 31) with hu25 | hu25
      · rw [hS_piece1_le u hu hu25]
        have hfac : 0 ≤ (u - 6 / 31) * (25 / 31 - u) := mul_nonneg (by linarith) (by linarith)
        have hle : 150 / 961 ≤ u * (1 - u) := by linarith
        have hlog := Real.log_le_log (by norm_num) hle
        dsimp only [v₀]; linarith
      · rw [hS_piece2 u ⟨hu25, hu.2⟩]
        have hfac : 0 ≤ (26 / 31 - u) * (61 / 31 - u) := mul_nonneg (by linarith) (by linarith)
        have hle : 150 / 961 ≤ (1 - u) * (56 / 31 - u) := by linarith
        have hlog := Real.log_le_log (by norm_num) hle
        dsimp only [v₀]; linarith
  let S₀ : ℝ → ℝ := fun u ↦ -Real.log (u * (1 - u)) / 2
  have hcont_S₀ : ContinuousAt S₀ (6 / 31) := by
    have hmul_ne : (6 / 31 : ℝ) * (1 - 6 / 31) ≠ 0 := by norm_num
    have hm1 : ContinuousAt (fun u : ℝ ↦ u * (1 - u)) (6 / 31) :=
      continuousAt_id.mul (continuousAt_const.sub continuousAt_id)
    exact ((Real.continuousAt_log hmul_ne).comp
      (f := fun u : ℝ ↦ u * (1 - u)) hm1).neg.div_const 2
  have ⟨hcdf_v, hvar⟩ := unitUniform_varRisk_eq_of_Icc hS_m hp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 31) (by norm_num) hpre_v
    (by dsimp only [p]; norm_num) hcont_S₀ (by simp only [S₀, v₀]; norm_num) fun u hu ↦
      hS_piece1_le u ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu.2])
  have hpre_tail : (aggRisk X ⁻¹' Set.Ioi (rvValueAtRisk unitUniformMeasure p (aggRisk X)) :
      Set ℝ) =ᵐ[unitUniformMeasure] (Set.Ioo 0 (6 / 31) ∪ Set.Ioo (26 / 31) 1) := by
    rw [← varRisk_def, hvar]
    exact unitUniform_Ioi_ae_eq_of_Icc hpre_v
  have hreal_tail : unitUniformMeasure.real (Set.Ioo (0 : ℝ) (6 / 31) ∪ Set.Ioo (26 / 31) 1) =
      1 - p := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (6 / 31)) (Set.Ioo (26 / 31) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    rw [measureReal_union hdisj measurableSet_Ioo,
      unitUniform_real_Ioo le_rfl (by norm_num) (by norm_num),
      unitUniform_real_Ioo (by norm_num) (by norm_num) le_rfl]
    dsimp only [p]; norm_num
  have h_int_exp2 : Integrable id (expMeasure 2) :=
    (TauCeti.Probability.memLp_id_expMeasure zero_lt_two).integrable one_le_two
  have hmes_eq : mesRisk unitUniformMeasure p (X 0) (aggRisk X) =
      (31 / 22) * (11 / 31 + (25 / 31) * Real.log (25 / 31) - (5 / 31) * Real.log (5 / 31)) := by
    rw [mesRisk_apply, cond_congr_ae hpre_tail, integral_cond_eq_inv_mul_setIntegral, hreal_tail]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (6 / 31)) (Set.Ioo (26 / 31) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
    have hIoo_sub : Set.Ioo (0 : ℝ) (6 / 31) ∪ Set.Ioo (26 / 31) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
      Set.union_subset (Set.Ioo_subset_Ioo le_rfl (by norm_num))
        (Set.Ioo_subset_Ioo (by norm_num) le_rfl)
    have h_int_X0 : Integrable (X 0) unitUniformMeasure :=
      integrable_of_map_eq_id (hX_m 0) (hX_map 0) h_int_exp2
    have h_int_u1 : IntegrableOn (fun u ↦ -Real.log (1 - u) / 2) (Set.Ioo 0 (6 / 31)) :=
      integrableOn_volume_Ioo_of_unitUniform le_rfl (by norm_num) h_int_X0
    have h_int_u2 : IntegrableOn (fun u ↦ -Real.log (1 - u) / 2) (Set.Ioo (26 / 31) 1) :=
      integrableOn_volume_Ioo_of_unitUniform (by norm_num) le_rfl h_int_X0
    rw [unitUniformMeasure_eq_Ioo, Measure.restrict_restrict
        (measurableSet_Ioo.union measurableSet_Ioo), Set.inter_eq_left.mpr hIoo_sub]
    change (1 - p)⁻¹ *
      ∫ u in Set.Ioo 0 (6 / 31) ∪ Set.Ioo (26 / 31) 1, -Real.log (1 - u) / 2 = _
    rw [setIntegral_union hdisj measurableSet_Ioo h_int_u1 h_int_u2]
    simp only [div_eq_mul_inv, integral_mul_const]
    rw [integral_neg_log_one_sub_Ioo (by norm_num), integral_neg_log_one_sub_Ioo (by norm_num)]
    dsimp only [p]
    norm_num
    ring
  have hmem : mesRisk unitUniformMeasure p (X 0) (aggRisk X) ∈
      unconstrainedContMesSet (fun _ : Fin 2 ↦ expMeasure 2) 0 p := by
    have h := mem_unconstrainedContMesSet_of_law hX_m 0 (by rwa [hvar])
    rwa [show (fun i : Fin 2 ↦ unitUniformMeasure.map (X i)) = fun _ ↦ expMeasure 2 from
      funext hX_map] at h
  have hpaper :=
    (example33_paper_unconstrained_antimonotone_eq zero_lt_one zero_lt_one hp).2.2.2.2.1
  have hpaper_val : paper_mj =
      (31 / 22) * (11 / 31 + (51 / 62) * Real.log (51 / 62) - (11 / 62) * Real.log (11 / 62)) := by
    simp only [Matrix.cons_val_zero] at hpaper
    dsimp only [paper_mj, p] at hpaper ⊢
    rw [show (1 + 1 : ℝ) = 2 by norm_num] at hpaper
    rw [hpaper]
    norm_num
    ring
  let g : ℝ → ℝ := fun x ↦ (x + 20 / 31) * Real.log (x + 20 / 31) - x * Real.log x
  have hg_mono : StrictMonoOn g (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · refine ContinuousOn.sub ?_ ?_
      · exact (continuous_id.add continuous_const).continuousOn.mul
          (ContinuousOn.log (continuous_id.add continuous_const).continuousOn
            fun x hx ↦ by linarith [Set.mem_Ioi.mp hx])
      · exact continuous_id.continuousOn.mul
          (ContinuousOn.log continuous_id.continuousOn fun x hx ↦ (Set.mem_Ioi.mp hx).ne')
    · intro x hx
      rw [interior_Ioi] at hx
      have hx_pos : 0 < x := Set.mem_Ioi.mp hx
      have hx20 : 0 < x + 20 / 31 := by linarith
      have hlin : HasDerivAt (fun t : ℝ ↦ t + 20 / 31) 1 x := by
        simpa using (hasDerivAt_id x).add_const (20 / 31 : ℝ)
      have hd1 : HasDerivAt (fun t : ℝ ↦ (t + 20 / 31) * Real.log (t + 20 / 31))
          (1 * Real.log (x + 20 / 31) + (x + 20 / 31) * (1 / (x + 20 / 31))) x :=
        hlin.mul (hlin.log hx20.ne')
      have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * (1 / x)) x :=
        (hasDerivAt_id x).mul ((hasDerivAt_id x).log hx_pos.ne')
      have hd : HasDerivAt g (Real.log (x + 20 / 31) - Real.log x) x := by
        convert hd1.sub hd2 using 1
        field_simp [hx20.ne', hx_pos.ne']
        ring
      rw [hd.deriv, sub_pos]
      exact Real.log_lt_log hx_pos (by linarith)
  have hg_lt : g (10 / 62) < g (11 / 62) :=
    hg_mono (Set.mem_Ioi.mpr (by norm_num)) (Set.mem_Ioi.mpr (by norm_num)) (by norm_num)
  have hlt_paper : mesRisk unitUniformMeasure p (X 0) (aggRisk X) < paper_mj := by
    rw [hmes_eq, hpaper_val]
    have h1 : (25 / 31 : ℝ) * Real.log (25 / 31) - (5 / 31 : ℝ) * Real.log (5 / 31) =
        g (10 / 62) := by
      dsimp only [g]; norm_num
    have h2 : (51 / 62 : ℝ) * Real.log (51 / 62) - (11 / 62 : ℝ) * Real.log (11 / 62) =
        g (11 / 62) := by
      dsimp only [g]; norm_num
    linarith
  have hinf_le : unconstrainedContLowerBound (fun _ : Fin 2 ↦ expMeasure 2) 0 p ≤
      mesRisk unitUniformMeasure p (X 0) (aggRisk X) :=
    csInf_le (unconstrainedContMesSet_bddBelow _ 0 hp h_int_exp2) hmem
  exact ⟨hX_map, hvar, hcdf_v, hmes_eq, hmem, hlt_paper, hinf_le.trans_lt hlt_paper⟩

end UnconstrainedCounterexample

/-! ### 2. Product-Measure Slice and Logarithmic Tail Integral Helpers -/

section SliceAndIntegralHelpers

private lemma intervalIntegrable_of_integrableOn_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ioo a b) volume) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hf.congr_set_ae Ioo_ae_eq_Ioc.symm)

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf_ab : IntervalIntegrable f volume a b) (hf_bc : IntervalIntegrable f volume b c) :
    ∫ u in Set.Ioo a c, f u = (∫ u in Set.Ioo a b, f u) + ∫ u in Set.Ioo b c, f u := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab.trans hbc),
    ← intervalIntegral.integral_add_adjacent_intervals hf_ab hf_bc,
    intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hbc,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

lemma setIntegral_Ioo_01_split3 {f : ℝ → ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) :
    ∫ u in Set.Ioo (0 : ℝ) 1, f u =
      (∫ u in Set.Ioo (0 : ℝ) a, f u) + (∫ u in Set.Ioo a b, f u) +
        ∫ u in Set.Ioo b 1, f u := by
  have hi1 := intervalIntegrable_of_integrableOn_Ioo ha0
    (hf.mono_set (Set.Ioo_subset_Ioo le_rfl (hab.trans hb1)))
  have hi2 := intervalIntegrable_of_integrableOn_Ioo hab
    (hf.mono_set (Set.Ioo_subset_Ioo ha0 hb1))
  have hi3 := intervalIntegrable_of_integrableOn_Ioo hb1
    (hf.mono_set (Set.Ioo_subset_Ioo (ha0.trans hab) le_rfl))
  rw [setIntegral_Ioo_split (ha0.trans hab) hb1 (hi1.trans hi2) hi3,
    setIntegral_Ioo_split ha0 hab hi1 hi2]

lemma setIntegral_Ioo_01_split4 {f : ℝ → ℝ} {a b c : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc1 : c ≤ 1)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) :
    ∫ u in Set.Ioo (0 : ℝ) 1, f u =
      (∫ u in Set.Ioo (0 : ℝ) a, f u) + (∫ u in Set.Ioo a b, f u) +
        (∫ u in Set.Ioo b c, f u) + ∫ u in Set.Ioo c 1, f u := by
  have hi_ab := intervalIntegrable_of_integrableOn_Ioo hab
    (hf.mono_set (Set.Ioo_subset_Ioo ha0 (hbc.trans hc1)))
  have hi_bc := intervalIntegrable_of_integrableOn_Ioo hbc
    (hf.mono_set (Set.Ioo_subset_Ioo (ha0.trans hab) hc1))
  rw [setIntegral_Ioo_01_split3 ha0 (hab.trans hbc) hc1 hf,
    setIntegral_Ioo_split hab hbc hi_ab hi_bc]
  ring

lemma prod_unitUniform_setIntegral {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (unitUniformMeasure.prod unitUniformMeasure))
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (∫ ω in E, f ω ∂(unitUniformMeasure.prod unitUniformMeasure) =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∫ u₁ in Set.Ioo (0 : ℝ) 1, E.indicator f (u₁, u)) ∧
    IntegrableOn
      (fun u ↦ ∫ u₁ in Set.Ioo (0 : ℝ) 1, E.indicator f (u₁, u))
      (Set.Ioo (0 : ℝ) 1) volume := by
  let P := unitUniformMeasure.prod unitUniformMeasure
  have hint_ind : Integrable (E.indicator f) P := hf.indicator hE
  have h1 : ∫ ω in E, f ω ∂P =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∫ u₁ in Set.Ioo (0 : ℝ) 1, E.indicator f (u₁, u) := by
    calc
      ∫ ω in E, f ω ∂P = ∫ ω, E.indicator f ω ∂P := (integral_indicator hE).symm
      _ = ∫ u, (∫ u₁, E.indicator f (u₁, u) ∂unitUniformMeasure) ∂unitUniformMeasure :=
          integral_prod_symm _ hint_ind
      _ = ∫ u in Set.Ioo (0 : ℝ) 1, ∫ u₁ in Set.Ioo (0 : ℝ) 1, E.indicator f (u₁, u) := by
          rw [unitUniformMeasure_eq_Ioo]
  have h2 : IntegrableOn (fun u ↦ ∫ u₁ in Set.Ioo (0 : ℝ) 1, E.indicator f (u₁, u))
      (Set.Ioo (0 : ℝ) 1) volume := by
    have hprod := hint_ind.integral_prod_right
    rwa [unitUniformMeasure_eq_Ioo] at hprod
  exact ⟨h1, h2⟩

private lemma ftc_Ioo {F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hderiv : ∀ u ∈ Set.Icc a b, HasDerivAt F (f u) u) (hcont : ContinuousOn f (Set.Icc a b)) :
    ∫ u in Set.Ioo a b, f u = F b - F a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu; exact hderiv u hu)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self))

private lemma integral_inv_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∫ u in Set.Ioo c 1, u⁻¹ = -Real.log c := by
  have h := ftc_Ioo hc1 (F := Real.log) (f := Inv.inv)
    (fun u hu ↦ Real.hasDerivAt_log (hc0.trans_le hu.1).ne')
    (continuousOn_id.inv₀ fun u hu ↦ (hc0.trans_le hu.1).ne')
  simpa [Real.log_one] using h

private lemma integral_log_div_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∫ u in Set.Ioo c 1, Real.log u / u = -(Real.log c) ^ 2 / 2 := by
  have h := ftc_Ioo hc1 (F := fun u ↦ (Real.log u) ^ 2 / 2) (f := fun u ↦ Real.log u / u)
    (fun u (hu : u ∈ Set.Icc c 1) ↦ by
      have hd := ((Real.hasDerivAt_log (hc0.trans_le hu.1).ne').pow 2).div_const 2
      convert hd using 1; simp [div_eq_mul_inv]; ring)
    ((ContinuousOn.log continuousOn_id fun u (hu : u ∈ Set.Icc c 1) ↦
        (hc0.trans_le hu.1).ne').div
      continuousOn_id fun u (hu : u ∈ Set.Icc c 1) ↦ (hc0.trans_le hu.1).ne')
  rw [h]; simp [Real.log_one]; ring

private lemma integral_neg_log_one_sub_div_Ioo {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    ∫ u in Set.Ioo a b, -Real.log (1 - u) / (1 - u) =
      ((Real.log (1 - b)) ^ 2 - (Real.log (1 - a)) ^ 2) / 2 := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ 1 - t) (Set.Icc a b) :=
    (continuousOn_const (c := (1 : ℝ))).sub continuousOn_id
  have h := ftc_Ioo hab (F := fun u ↦ (Real.log (1 - u)) ^ 2 / 2)
    (f := fun u ↦ -Real.log (1 - u) / (1 - u))
    (fun u (hu : u ∈ Set.Icc a b) ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hd := ((hlin.log (by linarith [hu.2])).pow 2).div_const 2
      convert hd using 1
      simp [div_eq_mul_inv]; ring)
    ((hc1.log fun u hu ↦ by linarith [hu.2]).neg.div hc1 fun u hu ↦ by linarith [hu.2])
  rw [h]; ring

private lemma integral_inv_one_sub_Ioo {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    ∫ u in Set.Ioo a b, (1 - u)⁻¹ = Real.log ((1 - a) / (1 - b)) := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ 1 - t) (Set.Icc a b) :=
    (continuousOn_const (c := (1 : ℝ))).sub continuousOn_id
  have h := ftc_Ioo hab (F := fun u ↦ -Real.log (1 - u)) (f := fun u ↦ (1 - u)⁻¹)
    (fun u (hu : u ∈ Set.Icc a b) ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      convert (hlin.log (by linarith [hu.2])).neg using 1
      simp only [neg_div, neg_neg, one_div])
    (hc1.inv₀ fun u hu ↦ by linarith [hu.2])
  rw [h, Real.log_div (by linarith) (by linarith)]
  ring

private lemma integral_sub_one_Ioo {c : ℝ} (hc1 : c ≤ 1) :
    ∫ u in Set.Ioo c 1, (u - 1 : ℝ) = -(1 - c) ^ 2 / 2 := by
  have h := ftc_Ioo hc1 (F := fun u ↦ (u - 1) ^ 2 / 2) (f := fun u ↦ u - 1)
    (fun u _ ↦ by
      have hd := (((hasDerivAt_id' u).sub_const 1).pow 2).div_const 2
      convert hd using 1; norm_num)
    (continuousOn_id.sub (continuousOn_const (c := (1 : ℝ))))
  rw [h]; ring

lemma log_div_bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    2 * (y - x) / (x + y) ≤ Real.log (y / x) ∧
      Real.log (y / x) ≤ (y - x) * (x⁻¹ + y⁻¹) / 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.log (t / x) - 2 * (t - x) / (t + x)
  let g : ℝ → ℝ := fun t ↦ (t - x) * (x⁻¹ + t⁻¹) / 2 - Real.log (t / x)
  have hf_cont : ContinuousOn f (Set.Ici x) :=
    ((continuousOn_id.div_const x).log fun t ht ↦
        div_ne_zero (hx.trans_le (Set.mem_Ici.mp ht)).ne' hx.ne').sub
      (((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div
        (continuousOn_id.add (continuousOn_const (c := x)))) fun t ht ↦ by
          dsimp; linarith [Set.mem_Ici.mp ht])
  have hg_cont : ContinuousOn g (Set.Ici x) :=
    (((continuousOn_id.sub continuousOn_const).mul (continuousOn_const.add
        (continuousOn_id.inv₀ fun t ht ↦ (hx.trans_le (Set.mem_Ici.mp ht)).ne'))).div_const 2).sub
      ((continuousOn_id.div_const x).log fun t ht ↦
        div_ne_zero (hx.trans_le (Set.mem_Ici.mp ht)).ne' hx.ne')
  have hf_deriv : ∀ t ∈ interior (Set.Ici x),
      HasDerivAt f ((t - x) ^ 2 / (t * (t + x) ^ 2)) t := fun t ht ↦ by
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := hx.trans (Set.mem_Ioi.mp ht)
    have htx : 0 < t + x := by linarith
    have hd1 := ((hasDerivAt_id' t).div_const x).log (div_pos ht_pos hx).ne'
    have hd2 := (((hasDerivAt_id' t).sub_const x).const_mul 2).div
      ((hasDerivAt_id' t).add_const x) htx.ne'
    convert hd1.sub hd2 using 1
    field_simp [hx.ne', ht_pos.ne', htx.ne']; ring
  have hg_deriv : ∀ t ∈ interior (Set.Ici x),
      HasDerivAt g ((t - x) ^ 2 / (2 * x * t ^ 2)) t := fun t ht ↦ by
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := hx.trans (Set.mem_Ioi.mp ht)
    have hd1 := (((hasDerivAt_id' t).sub_const x).mul
      ((hasDerivAt_inv ht_pos.ne').const_add x⁻¹)).div_const 2
    have hd2 := ((hasDerivAt_id' t).div_const x).log (div_pos ht_pos hx).ne'
    convert hd1.sub hd2 using 1
    field_simp [hx.ne', ht_pos.ne']; ring
  have hmf : MonotoneOn f (Set.Ici x) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x) hf_cont
      (fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_pos : 0 < t := hx.trans (by simpa [interior_Ici] using ht)
        rw [(hf_deriv t ht).deriv]; positivity)
  have hmg : MonotoneOn g (Set.Ici x) :=
    monotoneOn_of_deriv_nonneg (convex_Ici x) hg_cont
      (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_pos : 0 < t := hx.trans (by simpa [interior_Ici] using ht)
        rw [(hg_deriv t ht).deriv]; positivity)
  have hf := hmf Set.self_mem_Ici hxy hxy
  have hg := hmg Set.self_mem_Ici hxy hxy
  simp only [f, g, div_self hx.ne', Real.log_one, sub_self, mul_zero, zero_mul, zero_div] at hf hg
  rw [add_comm y x] at hf
  exact ⟨by linarith, by linarith⟩

private lemma inner_tail_iff_Ioo {b c s : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hcb : c < b) (hs : 0 < s) (hbc : b * c < s) (hs_sq : s < b ^ 2) :
    ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1,
      -Real.log s < min (-Real.log (1 - u₁)) (-Real.log b) +
        min (-Real.log (1 - u₁)) (-Real.log c) ↔ u₁ ∈ Set.Ioo (1 - s / b) 1 := fun u₁ hu₁ ↦ by
  have h1u₁ : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
  have hsb : s / b < b := (div_lt_iff₀ hb).mpr (by rwa [sq] at hs_sq)
  have hZ_lt : -Real.log b < -Real.log c := neg_lt_neg (Real.log_lt_log hc hcb)
  constructor
  · intro hgt
    refine ⟨?_, hu₁.2⟩
    by_contra! hle
    have hsb_le : s / b ≤ 1 - u₁ := by linarith
    rcases le_or_gt b (1 - u₁) with hle1 | hlt1
    · have hY_le : -Real.log (1 - u₁) ≤ -Real.log b := neg_le_neg (Real.log_le_log hb hle1)
      have hS_le : min (-Real.log (1 - u₁)) (-Real.log b) +
          min (-Real.log (1 - u₁)) (-Real.log c) ≤ -Real.log (b ^ 2) := by
        rw [min_eq_left hY_le, min_eq_left (hY_le.trans hZ_lt.le), sq, Real.log_mul hb.ne' hb.ne']
        linarith
      linarith [neg_lt_neg (Real.log_lt_log hs hs_sq)]
    · have hS_le : min (-Real.log (1 - u₁)) (-Real.log b) +
          min (-Real.log (1 - u₁)) (-Real.log c) ≤ -Real.log b + -Real.log (1 - u₁) := by
        rw [min_eq_right (neg_lt_neg (Real.log_lt_log h1u₁ hlt1)).le]
        gcongr; exact min_le_left _ _
      have hmul_ge : s ≤ b * (1 - u₁) := by
        calc s = b * (s / b) := by field_simp [hb.ne']
          _ ≤ b * (1 - u₁) := mul_le_mul_of_nonneg_left hsb_le hb.le
      have hlog_le : -Real.log b + -Real.log (1 - u₁) ≤ -Real.log s := by
        rw [← neg_add, ← Real.log_mul hb.ne' h1u₁.ne']
        exact neg_le_neg (Real.log_le_log hs hmul_ge)
      linarith
  · intro ha
    have hsb_gt : 1 - u₁ < s / b := by linarith [ha.1]
    have hY_gt : -Real.log b < -Real.log (1 - u₁) :=
      neg_lt_neg (Real.log_lt_log h1u₁ (hsb_gt.trans hsb))
    have h1 : -Real.log s < -Real.log b + -Real.log (1 - u₁) := by
      rw [← neg_add, ← Real.log_mul hb.ne' h1u₁.ne']
      exact neg_lt_neg (Real.log_lt_log (mul_pos hb h1u₁) ((lt_div_iff₀' hb).mp hsb_gt))
    have h2 : -Real.log s < -Real.log b + -Real.log c := by
      rw [← neg_add, ← Real.log_mul hb.ne' hc.ne']
      exact neg_lt_neg (Real.log_lt_log (mul_pos hb hc) hbc)
    rw [min_eq_right hY_gt.le, add_min]
    exact lt_min h1 h2

private lemma setIntegral_Ioo_ite_Ioo_right {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {P : ℝ → Prop} [DecidablePred P] {g : ℝ → ℝ}
    (hiff : ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, P u₁ ↔ u₁ ∈ Set.Ioo a 1)
    (hg : IntegrableOn g (Set.Ioo a 1) volume) :
    ∫ u₁ in Set.Ioo (0 : ℝ) 1, (if P u₁ then g u₁ else 0) = ∫ u₁ in Set.Ioo a 1, g u₁ := by
  let f := fun u₁ ↦ if P u₁ then g u₁ else 0
  have h0a : IntegrableOn f (Set.Ioo 0 a) volume :=
    (integrableOn_zero (μ := volume) (s := Set.Ioo (0 : ℝ) a)).congr_fun (fun u₁ hu₁ ↦ by
      have hnot : ¬ P u₁ := by
        rw [hiff u₁ ⟨hu₁.1, hu₁.2.trans_le ha1⟩]; exact fun h ↦ h.1.not_ge hu₁.2.le
      simp [f, hnot]) measurableSet_Ioo
  have ha1_int : IntegrableOn f (Set.Ioo a 1) volume := hg.congr_fun (fun u₁ hu₁ ↦ by
    have hin : P u₁ := (hiff u₁ ⟨ha0.trans_lt hu₁.1, hu₁.2⟩).mpr hu₁
    simp [f, hin]) measurableSet_Ioo
  rw [setIntegral_Ioo_split ha0 ha1 (intervalIntegrable_of_integrableOn_Ioo ha0 h0a)
    (intervalIntegrable_of_integrableOn_Ioo ha1 ha1_int)]
  have hi0 : ∫ u₁ in Set.Ioo (0 : ℝ) a, f u₁ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun u₁ hu₁ ↦ by
      have hnot : ¬ P u₁ := by
        rw [hiff u₁ ⟨hu₁.1, hu₁.2.trans_le ha1⟩]; exact fun h ↦ h.1.not_ge hu₁.2.le
      simp [f, hnot]
  rw [hi0, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioo fun u₁ hu₁ ↦ ?_
  have hin : P u₁ := (hiff u₁ ⟨ha0.trans_lt hu₁.1, hu₁.2⟩).mpr hu₁
  simp [f, hin]

private lemma setIntegral_Ioo_ite_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {P : ℝ → Prop} [DecidablePred P]
    (hiff : ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, P u₁ ↔ u₁ ∈ Set.Ioo a 1) :
    ∫ u₁ in Set.Ioo (0 : ℝ) 1, (if P u₁ then (1 : ℝ) else 0) = 1 - a := by
  rw [setIntegral_Ioo_ite_Ioo_right ha0 ha1 hiff
    (integrableOn_const (hs := by rw [Real.volume_Ioo]; simp)),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha1)]

lemma inner_lower_tail_slice {u w s : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hw : 0 < w) (hs : 0 < s) (hw_lt : w < 1 - u) (hwu : w * (1 - u) < s)
    (hs_sq : s < (1 - u) ^ 2) :
    let S₁ : ℝ → ℝ := fun u₁ ↦
      min (-Real.log (1 - u₁)) (-Real.log (1 - u)) + min (-Real.log (1 - u₁)) (-Real.log w)
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, (if -Real.log s < S₁ u₁ then (1 : ℝ) else 0)) = s / (1 - u) ∧
    (∫ u₁ in Set.Ioo (0 : ℝ) 1,
      (if -Real.log s < S₁ u₁ then min (-Real.log (1 - u₁)) (-Real.log (1 - u)) else 0)) =
        (s / (1 - u)) * (-Real.log (1 - u)) := by
  intro S₁
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hsu : s / (1 - u) < 1 - u := (div_lt_iff₀ h1u).mpr (by rwa [sq] at hs_sq)
  set a : ℝ := 1 - s / (1 - u)
  have ha0 : 0 < a := sub_pos.mpr (hsu.trans (sub_lt_self 1 hu.1))
  have ha1 : a < 1 := sub_lt_self 1 (div_pos hs h1u)
  have hiff := inner_tail_iff_Ioo h1u hw hw_lt hs (by rwa [mul_comm]) hs_sq
  have h1 : ∫ u₁ in Set.Ioo (0 : ℝ) 1, (if -Real.log s < S₁ u₁ then (1 : ℝ) else 0) =
      s / (1 - u) := by
    rw [setIntegral_Ioo_ite_one ha0.le ha1.le hiff]; simp [a]
  have h2 : ∫ u₁ in Set.Ioo (0 : ℝ) 1,
      (if -Real.log s < S₁ u₁ then min (-Real.log (1 - u₁)) (-Real.log (1 - u)) else 0) =
        (s / (1 - u)) * (-Real.log (1 - u)) := by
    have hconst_int : IntegrableOn (fun u₁ ↦ min (-Real.log (1 - u₁)) (-Real.log (1 - u)))
        (Set.Ioo a 1) volume :=
      (integrableOn_const (C := -Real.log (1 - u))
        (hs := by rw [Real.volume_Ioo]; simp)).congr_fun (fun u₁ hu₁ ↦ by
          have hlt : 1 - u₁ < 1 - u := by dsimp only [a] at hu₁; linarith [hu₁.1, hsu]
          exact (min_eq_right
            (neg_lt_neg (Real.log_lt_log (sub_pos.mpr hu₁.2) hlt)).le).symm)
        measurableSet_Ioo
    rw [setIntegral_Ioo_ite_Ioo_right ha0.le ha1.le hiff hconst_int,
      setIntegral_congr_fun measurableSet_Ioo fun u₁ hu₁ ↦ by
        have hlt : 1 - u₁ < 1 - u := by dsimp only [a] at hu₁; linarith [hu₁.1, hsu]
        exact min_eq_right (neg_lt_neg (Real.log_lt_log (sub_pos.mpr hu₁.2) hlt)).le,
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha1.le)]
    simp [a]
  exact ⟨h1, h2⟩

lemma inner_upper_tail_slice {u s : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hs : 0 < s) (hu_gt : 1 - u < u) (huu : (1 - u) * u < s) (hs_sq : s < u ^ 2) :
    let S₁ : ℝ → ℝ := fun u₁ ↦
      min (-Real.log (1 - u₁)) (-Real.log (1 - u)) + min (-Real.log (1 - u₁)) (-Real.log u)
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, (if -Real.log s < S₁ u₁ then (1 : ℝ) else 0)) = s / u ∧
    (∫ u₁ in Set.Ioo (0 : ℝ) 1,
      (if -Real.log s < S₁ u₁ then min (-Real.log (1 - u₁)) (-Real.log (1 - u)) else 0)) =
        s * (-Real.log s + Real.log u) / u + s / u + (u - 1) := by
  intro S₁
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hsu : s / u < u := (div_lt_iff₀ hu.1).mpr (by rwa [sq] at hs_sq)
  have h1u_lt_su : 1 - u < s / u := (lt_div_iff₀ hu.1).mpr huu
  set a : ℝ := 1 - s / u
  have ha0 : 0 < a := sub_pos.mpr (hsu.trans hu.2)
  have hau : a < u := by dsimp only [a]; linarith
  have ha1 : a < 1 := hau.trans hu.2
  have hiff : ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1, -Real.log s < S₁ u₁ ↔ u₁ ∈ Set.Ioo a 1 := fun u₁ hu₁ ↦ by
    have h := inner_tail_iff_Ioo hu.1 h1u hu_gt hs (by rwa [mul_comm]) hs_sq u₁ hu₁
    simpa [S₁, add_comm] using h
  have h1 : ∫ u₁ in Set.Ioo (0 : ℝ) 1, (if -Real.log s < S₁ u₁ then (1 : ℝ) else 0) = s / u := by
    rw [setIntegral_Ioo_ite_one ha0.le ha1.le hiff]; simp [a]
  have h2 : ∫ u₁ in Set.Ioo (0 : ℝ) 1,
      (if -Real.log s < S₁ u₁ then min (-Real.log (1 - u₁)) (-Real.log (1 - u)) else 0) =
        s * (-Real.log s + Real.log u) / u + s / u + (u - 1) := by
    let g : ℝ → ℝ := fun u₁ ↦ min (-Real.log (1 - u₁)) (-Real.log (1 - u))
    have hc1 : ContinuousOn (fun u₁ : ℝ ↦ 1 - u₁) (Set.Icc a u) :=
      (continuousOn_const (c := (1 : ℝ))).sub continuousOn_id
    have h_au : ∀ u₁ ∈ Set.Ioo a u, g u₁ = -Real.log (1 - u₁) := fun u₁ hu₁ ↦
      min_eq_left (neg_le_neg (Real.log_le_log h1u (by linarith [hu₁.2])))
    have h_u1 : ∀ u₁ ∈ Set.Ioo u 1, g u₁ = -Real.log (1 - u) := fun u₁ hu₁ ↦
      min_eq_right (neg_le_neg (Real.log_le_log (sub_pos.mpr hu₁.2) (by linarith [hu₁.1])))
    have hg_au : IntegrableOn g (Set.Ioo a u) volume :=
      ((hc1.log fun u₁ hu₁ ↦ by linarith [hu₁.2, h1u]).neg.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).congr_fun (fun u₁ hu₁ ↦ (h_au u₁ hu₁).symm) measurableSet_Ioo
    have hg_u1 : IntegrableOn g (Set.Ioo u 1) volume :=
      (integrableOn_const (C := -Real.log (1 - u))
        (hs := by rw [Real.volume_Ioo]; simp)).congr_fun
        (fun u₁ hu₁ ↦ (h_u1 u₁ hu₁).symm) measurableSet_Ioo
    have hi_au := intervalIntegrable_of_integrableOn_Ioo hau.le hg_au
    have hi_u1 := intervalIntegrable_of_integrableOn_Ioo hu.2.le hg_u1
    have hg_a1 : IntegrableOn g (Set.Ioo a 1) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).mp
        (hi_au.trans hi_u1)).congr_set_ae Ioo_ae_eq_Ioc
    rw [setIntegral_Ioo_ite_Ioo_right ha0.le ha1.le hiff hg_a1]
    change ∫ u₁ in Set.Ioo a 1, g u₁ = _
    rw [setIntegral_Ioo_split hau.le hu.2.le hi_au hi_u1,
      setIntegral_congr_fun measurableSet_Ioo h_au, setIntegral_congr_fun measurableSet_Ioo h_u1,
      integral_neg_log_one_sub_Ioo hau.le, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hu.2.le)]
    have h1a : 1 - a = s / u := by simp [a]
    rw [h1a, Real.log_div hs.ne' hu.1.ne']; ring
  exact ⟨h1, h2⟩

lemma integral_lower_tail_outer {a b s : ℝ} (hab : a ≤ b) (hb : b < 1) :
    (∫ u in Set.Ioo a b, s / (1 - u) = s * Real.log ((1 - a) / (1 - b))) ∧
    (∫ u in Set.Ioo a b, (s / (1 - u)) * (-Real.log (1 - u)) =
      s * ((Real.log (1 - b)) ^ 2 - (Real.log (1 - a)) ^ 2) / 2) := by
  have h1 : ∫ u in Set.Ioo a b, s / (1 - u) = s * Real.log ((1 - a) / (1 - b)) := by
    have hfun : (fun u : ℝ ↦ s / (1 - u)) = fun u ↦ s * (1 - u)⁻¹ :=
      funext fun u ↦ div_eq_mul_inv _ _
    rw [hfun, integral_const_mul, integral_inv_one_sub_Ioo hab hb]
  have h2 : ∫ u in Set.Ioo a b, (s / (1 - u)) * (-Real.log (1 - u)) =
      s * ((Real.log (1 - b)) ^ 2 - (Real.log (1 - a)) ^ 2) / 2 := by
    have hfun : (fun u : ℝ ↦ (s / (1 - u)) * (-Real.log (1 - u))) =
        fun u ↦ s * (-Real.log (1 - u) / (1 - u)) := funext fun u ↦ by ring
    rw [hfun, integral_const_mul, integral_neg_log_one_sub_div_Ioo hab hb]
    ring
  exact ⟨h1, h2⟩

lemma integral_upper_tail_outer {c s : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (∫ u in Set.Ioo c 1, s / u = -s * Real.log c) ∧
    (∫ u in Set.Ioo c 1, s * (-Real.log s + Real.log u) / u + s / u + (u - 1) =
      s * (-Real.log s) * (-Real.log c) - s * (Real.log c) ^ 2 / 2 - s * Real.log c -
        (1 - c) ^ 2 / 2) := by
  have h1 : ∫ u in Set.Ioo c 1, s / u = -s * Real.log c := by
    have hfun : (fun u : ℝ ↦ s / u) = fun u ↦ s * u⁻¹ := funext fun u ↦ div_eq_mul_inv _ _
    rw [hfun, integral_const_mul, integral_inv_Ioo hc0 hc1]; ring
  have h_inv_int : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Ioo c 1) volume :=
    (continuousOn_id.inv₀ fun u (hu : u ∈ Set.Icc c 1) ↦
      (hc0.trans_le hu.1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h_log_int : IntegrableOn (fun u : ℝ ↦ Real.log u / u) (Set.Ioo c 1) volume :=
    ((ContinuousOn.log continuousOn_id fun u (hu : u ∈ Set.Icc c 1) ↦
        (hc0.trans_le hu.1).ne').div
      continuousOn_id fun u (hu : u ∈ Set.Icc c 1) ↦
        (hc0.trans_le hu.1).ne').integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have h_lin_int : IntegrableOn (fun u : ℝ ↦ u - 1) (Set.Ioo c 1) volume :=
    (continuousOn_id.sub (continuousOn_const (c := (1 : ℝ)))).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have h2 : ∫ u in Set.Ioo c 1, s * (-Real.log s + Real.log u) / u + s / u + (u - 1) =
      s * (-Real.log s) * (-Real.log c) - s * (Real.log c) ^ 2 / 2 - s * Real.log c -
        (1 - c) ^ 2 / 2 := by
    have hcongr : (fun u : ℝ ↦ s * (-Real.log s + Real.log u) / u + s / u + (u - 1)) =
        fun u ↦ (s * (1 - Real.log s) * u⁻¹ + s * (Real.log u / u)) + (u - 1) :=
      funext fun u ↦ by ring
    rw [hcongr,
      integral_add (f := fun u ↦ s * (1 - Real.log s) * u⁻¹ + s * (Real.log u / u))
        (g := fun u ↦ u - 1)
        ((h_inv_int.const_mul _).add (h_log_int.const_mul _)) h_lin_int,
      integral_add (f := fun u ↦ s * (1 - Real.log s) * u⁻¹) (g := fun u ↦ s * (Real.log u / u))
        (h_inv_int.const_mul _) (h_log_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_inv_Ioo hc0 hc1,
      integral_log_div_Ioo hc0 hc1, integral_sub_one_Ioo hc1]
    ring
  exact ⟨h1, h2⟩

end SliceAndIntegralHelpers

end Papers.arxiv_2504_19953
