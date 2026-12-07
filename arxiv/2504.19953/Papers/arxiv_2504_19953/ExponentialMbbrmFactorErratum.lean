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

public import Papers.arxiv_2504_19953.ExponentialMbbrmUnconstrainedErratum

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Real

/-!
# Example 3.3 Factor-Constrained Lower-Bound Erratum

Constructive refutation of the factor-constrained lower-bound formula $m_j^f(p)$ in Example 3.3
(`\label{exponential example}`) of Chen, Furman, and Lin, *Static marginal expected shortfall:
Systemic risk measurement under dependence uncertainty* (`arXiv:2504.19953v2`), strictly under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19953».example33_factorContLowerBound_lt_paper`:
  explicit three-piece conditional coupling at `r₀ = r = 1` and threshold `v₀ = log (81 / 8)`
  refuting the paper's factor-constrained lower-bound formula `m_j^f(p)`.

## Source correspondence

* Section 3.3 (`\label{MBBRM}`, Example `\label{exponential example}`) of
  `MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Three-Piece Conditional Coupling Setup and Factor Marginals -/

section FactorCounterexample

private def ex33P : Measure (ℝ × ℝ) := unitUniformMeasure.prod unitUniformMeasure

private def ex33Y : ℝ → ℝ := fun u₁ ↦ -Real.log (1 - u₁)

private def ex33T : ℝ → ℝ := fun u ↦
  if u < 31 / 100 then 81 / 100 - u else if u < 1 / 2 then 131 / 100 - u else 1 - u

private def ex33Z : Fin 2 → ℝ → ℝ :=
  ![fun u ↦ -Real.log (1 - u), fun u ↦ -Real.log (1 - ex33T u)]

private def ex33X : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ mbbrmRisk ex33Y ex33Z i ω.1 ω.2

private def ex33H : Fin 2 → Measure (ℝ × ℝ) :=
  fun _ ↦ ((expMeasure 1).prod (expMeasure 1)).map (fun yz ↦ (min yz.1 yz.2, yz.1))

private def ex33s₀ : ℝ := 8 / 81

private def ex33v₀ : ℝ := Real.log (81 / 8)

private def ex33p₀ : ℝ := cdf (ex33P.map (aggRisk ex33X)) ex33v₀

private def ex33Z_paper : Fin 2 → ℝ → ℝ := ![fun u ↦ -Real.log (1 - u), fun u ↦ -Real.log u]

private def ex33X_paper : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ mbbrmRisk ex33Y ex33Z_paper i ω.1 ω.2

private def ex33E₀ : Set (ℝ × ℝ) := aggRisk ex33X ⁻¹' Set.Ioi ex33v₀

private def ex33s₂ : ℝ := 51 / 400

private def ex33v₂ : ℝ := Real.log (400 / 51)

private def ex33E₂ : Set (ℝ × ℝ) := aggRisk ex33X_paper ⁻¹' Set.Ioi ex33v₂

private lemma ex33_prob_exp1 : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_one

private lemma ex33_prob_exp2 : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure zero_lt_two

private lemma ex33_prob_P : IsProbabilityMeasure ex33P :=
  show IsProbabilityMeasure (unitUniformMeasure.prod unitUniformMeasure) from inferInstance

private lemma ex33_int_exp2 : Integrable id (expMeasure 2) :=
  have _ := ex33_prob_exp2
  (TauCeti.Probability.memLp_id_expMeasure zero_lt_two).integrable one_le_two

private lemma ex33Y_measurable : Measurable ex33Y :=
  (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg

private lemma ex33T_measurable : Measurable ex33T :=
  Measurable.ite measurableSet_Iio (measurable_const.sub measurable_id)
    (Measurable.ite measurableSet_Iio (measurable_const.sub measurable_id)
      (measurable_const.sub measurable_id))

private lemma ex33Z_measurable (i : Fin 2) : Measurable (ex33Z i) := by
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · exact ex33Y_measurable
  · exact ex33Y_measurable.comp ex33T_measurable

private lemma ex33X_measurable (i : Fin 2) : Measurable (ex33X i) :=
  (ex33Y_measurable.comp measurable_fst).min ((ex33Z_measurable i).comp measurable_snd)

private lemma ex33S_measurable : Measurable (aggRisk ex33X) := measurable_aggRisk ex33X_measurable

private lemma ex33Y_map : unitUniformMeasure.map ex33Y = expMeasure 1 := by
  have heq : ex33Y = fun u ↦ -Real.log (1 - u) / 1 := by ext u; simp [ex33Y]
  rw [heq]
  exact unitUniform_map_neg_log_div zero_lt_one

private lemma ex33Z_map (i : Fin 2) : unitUniformMeasure.map (ex33Z i) = expMeasure 1 := by
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · exact ex33Y_map
  · have hcomp : ex33Z 1 = ex33Y ∘ ex33T := rfl
    have hT_map : unitUniformMeasure.map ex33T = unitUniformMeasure := unitUniform_map_threePiece
    rw [hcomp, ← Measure.map_map ex33Y_measurable ex33T_measurable, hT_map, ex33Y_map]

private lemma ex33_H_eq (i : Fin 2) :
    ex33P.map (fun ω ↦ (ex33X i ω, ex33Y ω.1)) = ex33H i := by
  have hprod_map : ex33P.map (Prod.map ex33Y (ex33Z i)) = (expMeasure 1).prod (expMeasure 1) := by
    rw [ex33P, ← Measure.map_prod_map unitUniformMeasure unitUniformMeasure ex33Y_measurable
      (ex33Z_measurable i), ex33Y_map, ex33Z_map i]
  have hcomp : (fun ω : ℝ × ℝ ↦ (ex33X i ω, ex33Y ω.1)) =
      (fun yz : ℝ × ℝ ↦ (min yz.1 yz.2, yz.1)) ∘ Prod.map ex33Y (ex33Z i) := by
    ext ω <;> simp [ex33X, mbbrmRisk_apply]
  rw [hcomp, ← Measure.map_map ((measurable_fst.min measurable_snd).prodMk measurable_fst)
    (ex33Y_measurable.prodMap (ex33Z_measurable i)), hprod_map]
  rfl

private lemma ex33_H_fst : (ex33H 0).fst = expMeasure 2 := by
  have _ := ex33_prob_exp1
  change (((expMeasure 1).prod (expMeasure 1)).map
    (fun yz : ℝ × ℝ ↦ (min yz.1 yz.2, yz.1))).fst = expMeasure 2
  rw [fst_map_prodMk _ (measurable_fst.min measurable_snd) measurable_fst,
    mbbrm_expMeasure_law zero_lt_one zero_lt_one]
  norm_num

private lemma ex33_X0_map : ex33P.map (ex33X 0) = expMeasure 2 := by
  have h1 := congrArg Measure.fst (ex33_H_eq 0)
  change (ex33P.map (fun ω ↦ (ex33X 0 ω, (ex33Y ∘ Prod.fst) ω))).fst = (ex33H 0).fst at h1
  rwa [fst_map_prodMk ex33P (ex33X_measurable 0) (ex33Y_measurable.comp measurable_fst),
    ex33_H_fst] at h1

private lemma ex33_int_X0 : Integrable (ex33X 0) ex33P :=
  integrable_of_map_eq_id (ex33X_measurable 0) ex33_X0_map ex33_int_exp2

private lemma ex33_nullSingleton : NullSingletonClass (ex33P.map (aggRisk ex33X)) := by
  have hquad : ∀ s : ℝ,
      unitUniformMeasure {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ ex33Z 0 u + ex33Z 1 u = s} = 0 :=
    fun s ↦ by
      have hsub : {u : ℝ | u ∈ Set.Ioo (0 : ℝ) 1 ∧ ex33Z 0 u + ex33Z 1 u = s} ⊆
          ({31 / 100} ∪ {u : ℝ | u ^ 2 + (-81 / 100) * u = 19 / 100 - Real.exp (-s)}) ∪
          ({u : ℝ | u ^ 2 + (-131 / 100) * u = -(31 / 100 + Real.exp (-s))} ∪
           {u : ℝ | u ^ 2 + (-1) * u = -Real.exp (-s)}) := by
        intro u ⟨hu, hsum⟩
        simp only [ex33Z, Matrix.cons_val_zero, Matrix.cons_val_one, ex33T] at hsum
        have h1u : 0 < 1 - u := sub_pos.mpr hu.2
        split_ifs at hsum with h1 h2
        · left; right
          have hpos : 0 < 1 - (81 / 100 - u) := by linarith [hu.1]
          have hlog : Real.log ((1 - u) * (1 - (81 / 100 - u))) = -s := by
            rw [Real.log_mul h1u.ne' hpos.ne']; linarith
          have hexp := congrArg Real.exp hlog
          rw [Real.exp_log (mul_pos h1u hpos)] at hexp
          simp only [Set.mem_ofPred_eq]; linarith
        · by_cases hu31 : u = 31 / 100
          · left; left; exact hu31
          · right; left
            have h31_lt : 31 / 100 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hu31)
            have hpos : 0 < 1 - (131 / 100 - u) := by linarith
            have hlog : Real.log ((1 - u) * (1 - (131 / 100 - u))) = -s := by
              rw [Real.log_mul h1u.ne' hpos.ne']; linarith
            have hexp := congrArg Real.exp hlog
            rw [Real.exp_log (mul_pos h1u hpos)] at hexp
            simp only [Set.mem_ofPred_eq]; linarith
        · right; right
          have hpos : 0 < 1 - (1 - u) := by linarith [hu.1]
          have hlog : Real.log ((1 - u) * (1 - (1 - u))) = -s := by
            rw [Real.log_mul h1u.ne' hpos.ne']; linarith
          have hexp := congrArg Real.exp hlog
          rw [Real.exp_log (mul_pos h1u hpos)] at hexp
          simp only [Set.mem_ofPred_eq]; linarith
      have _ : NullSingletonClass unitUniformMeasure := inferInstance
      exact measure_mono_null hsub
        (measure_union_null (measure_union_null (measure_singleton _)
            (unitUniform_quadratic_eq_null _ _))
          (measure_union_null (unitUniform_quadratic_eq_null _ _)
            (unitUniform_quadratic_eq_null _ _)))
  have hX_eq : ex33X = fun i ω ↦
      mbbrmRisk (fun u₁ ↦ -Real.log (1 - u₁) / 1) ![ex33Z 0, ex33Z 1] i ω.1 ω.2 := by
    ext i ω; fin_cases i <;> simp [ex33X, ex33Y, mbbrmRisk_apply]
  change NullSingletonClass ((unitUniformMeasure.prod unitUniformMeasure).map (aggRisk ex33X))
  rw [hX_eq]
  exact prod_unitUniform_nullSingleton_of_piecewise_quad zero_lt_one
    (ex33Z_measurable 0) (ex33Z_measurable 1) hquad

/-! ### 2. Tail Probability, VaR Threshold, and Integral of the Three-Piece Coupling -/

private lemma ex33v₀_eq : ex33v₀ = -Real.log ex33s₀ := by
  dsimp only [ex33v₀, ex33s₀]; rw [← Real.log_inv]; norm_num

private lemma ex33E₀_measurable : MeasurableSet ex33E₀ :=
  measurableSet_Ioi.preimage ex33S_measurable

private lemma ex33E₀_split {f : ℝ × ℝ → ℝ} (hf : Integrable f ex33P) :
    ∫ ω in ex33E₀, f ω ∂ex33P =
      (∫ u in Set.Ioo (0 : ℝ) (31 / 100),
        ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator f (u₁, u)) +
      (∫ u in Set.Ioo (31 / 100) (1 / 2),
        ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator f (u₁, u)) +
      (∫ u in Set.Ioo (1 / 2) (8 / 9),
        ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator f (u₁, u)) +
      ∫ u in Set.Ioo (8 / 9) 1, ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator f (u₁, u) := by
  have hp := prod_unitUniform_setIntegral hf ex33E₀_measurable
  change ∫ ω in ex33E₀, f ω ∂(unitUniformMeasure.prod unitUniformMeasure) = _
  rw [hp.1, setIntegral_Ioo_01_split4 (a := 31 / 100) (b := 1 / 2) (c := 8 / 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp.2]

private lemma ex33E₀_zero1 (f : ℝ × ℝ → ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (31 / 100)) :
    ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator f (u₁, u) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun u₁ _ ↦ by
    have hT : ex33T u = 81 / 100 - u := by
      dsimp only [ex33T]; split_ifs <;> first | rfl | linarith [hu.2]
    have hle : aggRisk ex33X (u₁, u) ≤ ex33v₀ := by
      simp only [aggRisk_apply, Fin.sum_univ_two, ex33X, mbbrmRisk_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ex33Z, ex33Y, hT]
      have hmin := add_le_add (min_le_right (-Real.log (1 - u₁)) (-Real.log (1 - u)))
        (min_le_right (-Real.log (1 - u₁)) (-Real.log (1 - (81 / 100 - u))))
      have hpos1 : 0 < 1 - u := by linarith [hu.2]
      have hpos2 : 0 < 1 - (81 / 100 - u) := by linarith [hu.1]
      have hmul : ex33s₀ ≤ (1 - u) * (1 - (81 / 100 - u)) := by
        dsimp only [ex33s₀]; nlinarith [hu.1, hu.2]
      have hlog : -Real.log ((1 - u) * (1 - (81 / 100 - u))) ≤ ex33v₀ := by
        rw [ex33v₀_eq]; exact neg_le_neg (Real.log_le_log (by norm_num [ex33s₀]) hmul)
      rw [Real.log_mul hpos1.ne' hpos2.ne'] at hlog
      linarith
    exact Set.indicator_of_notMem (not_lt.mpr hle) _

private lemma ex33E₀_zero3 (f : ℝ × ℝ → ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2 : ℝ) (8 / 9)) :
    ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator f (u₁, u) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun u₁ _ ↦ by
    have hT : ex33T u = 1 - u := by
      dsimp only [ex33T]; split_ifs <;> first | rfl | linarith [hu.1]
    have hle : aggRisk ex33X (u₁, u) ≤ ex33v₀ := by
      simp only [aggRisk_apply, Fin.sum_univ_two, ex33X, mbbrmRisk_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ex33Z, ex33Y, hT, sub_sub_cancel]
      have hmin := add_le_add (min_le_right (-Real.log (1 - u₁)) (-Real.log (1 - u)))
        (min_le_right (-Real.log (1 - u₁)) (-Real.log u))
      have hpos1 : 0 < 1 - u := by linarith [hu.2]
      have hpos2 : 0 < u := by linarith [hu.1]
      have hmul : ex33s₀ ≤ (1 - u) * u := by dsimp only [ex33s₀]; nlinarith [hu.1, hu.2]
      have hlog : -Real.log ((1 - u) * u) ≤ ex33v₀ := by
        rw [ex33v₀_eq]; exact neg_le_neg (Real.log_le_log (by norm_num [ex33s₀]) hmul)
      rw [Real.log_mul hpos1.ne' hpos2.ne'] at hlog
      linarith
    exact Set.indicator_of_notMem (not_lt.mpr hle) _

private lemma ex33E₀_sl2 {u : ℝ} (hu : u ∈ Set.Ioo (31 / 100 : ℝ) (1 / 2)) :
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator (fun _ ↦ (1 : ℝ)) (u₁, u)) = ex33s₀ / (1 - u) ∧
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator (ex33X 0) (u₁, u)) =
      (ex33s₀ / (1 - u)) * (-Real.log (1 - u)) := by
  have hT : ex33T u = 131 / 100 - u := by
    dsimp only [ex33T]; split_ifs <;> first | rfl | linarith [hu.1, hu.2]
  have hsl := inner_lower_tail_slice (u := u) (w := u - 31 / 100) (s := ex33s₀)
    ⟨by linarith [hu.1], by linarith [hu.2]⟩ (by linarith [hu.1]) (by norm_num [ex33s₀])
    (by linarith [hu.2])
    (by dsimp only [ex33s₀]; nlinarith [show (31 / 200 : ℝ) < 131 / 200 - u by linarith [hu.2]])
    (by dsimp only [ex33s₀]; nlinarith [hu.2])
  have heqS : ∀ u₁, aggRisk ex33X (u₁, u) =
      min (-Real.log (1 - u₁)) (-Real.log (1 - u)) +
        min (-Real.log (1 - u₁)) (-Real.log (u - 31 / 100)) := fun u₁ ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, ex33X, mbbrmRisk_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ex33Z, ex33Y, hT]
    ring_nf
  have hX0_eq : ∀ u₁, ex33X 0 (u₁, u) = min (-Real.log (1 - u₁)) (-Real.log (1 - u)) :=
    fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hsl.1]
    exact setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      by_cases hmem : -Real.log ex33s₀ <
          min (-Real.log (1 - u₁)) (-Real.log (1 - u)) +
            min (-Real.log (1 - u₁)) (-Real.log (u - 31 / 100))
      · have hm : (u₁, u) ∈ ex33E₀ := by
          simp only [ex33E₀, Set.mem_preimage, Set.mem_Ioi, ex33v₀_eq, heqS]; exact hmem
        rw [Set.indicator_of_mem hm]; simp only [hmem, ↓reduceIte]
      · have hm : (u₁, u) ∉ ex33E₀ := by
          simp only [ex33E₀, Set.mem_preimage, Set.mem_Ioi, ex33v₀_eq, heqS]; exact hmem
        rw [Set.indicator_of_notMem hm]; simp only [hmem, ↓reduceIte]
  · rw [← hsl.2]
    exact setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      by_cases hmem : -Real.log ex33s₀ <
          min (-Real.log (1 - u₁)) (-Real.log (1 - u)) +
            min (-Real.log (1 - u₁)) (-Real.log (u - 31 / 100))
      · have hm : (u₁, u) ∈ ex33E₀ := by
          simp only [ex33E₀, Set.mem_preimage, Set.mem_Ioi, ex33v₀_eq, heqS]; exact hmem
        rw [Set.indicator_of_mem hm, hX0_eq]; simp only [hmem, ↓reduceIte]
      · have hm : (u₁, u) ∉ ex33E₀ := by
          simp only [ex33E₀, Set.mem_preimage, Set.mem_Ioi, ex33v₀_eq, heqS]; exact hmem
        rw [Set.indicator_of_notMem hm]; simp only [hmem, ↓reduceIte]

private lemma ex33E₀_sl4 {u : ℝ} (hu : u ∈ Set.Ioo (8 / 9 : ℝ) 1) :
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator (fun _ ↦ (1 : ℝ)) (u₁, u)) = ex33s₀ / u ∧
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₀.indicator (ex33X 0) (u₁, u)) =
      ex33s₀ * (-Real.log ex33s₀ + Real.log u) / u + ex33s₀ / u + (u - 1) := by
  have hT : ex33T u = 1 - u := by
    dsimp only [ex33T]; split_ifs <;> first | rfl | linarith [hu.1]
  have hsl := inner_upper_tail_slice (u := u) (s := ex33s₀)
    ⟨by linarith [hu.1], hu.2⟩ (by norm_num [ex33s₀]) (by linarith [hu.1])
    (by dsimp only [ex33s₀]; nlinarith [hu.1, hu.2]) (by dsimp only [ex33s₀]; nlinarith [hu.1])
  have heqS : ∀ u₁, aggRisk ex33X (u₁, u) =
      min (-Real.log (1 - u₁)) (-Real.log (1 - u)) +
        min (-Real.log (1 - u₁)) (-Real.log u) := fun u₁ ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, ex33X, mbbrmRisk_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ex33Z, ex33Y, hT, sub_sub_cancel]
  have hX0_eq : ∀ u₁, ex33X 0 (u₁, u) = min (-Real.log (1 - u₁)) (-Real.log (1 - u)) :=
    fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hsl.1]
    exact setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      by_cases hmem : -Real.log ex33s₀ <
          min (-Real.log (1 - u₁)) (-Real.log (1 - u)) + min (-Real.log (1 - u₁)) (-Real.log u)
      · have hm : (u₁, u) ∈ ex33E₀ := by
          simp only [ex33E₀, Set.mem_preimage, Set.mem_Ioi, ex33v₀_eq, heqS]; exact hmem
        rw [Set.indicator_of_mem hm]; simp only [hmem, ↓reduceIte]
      · have hm : (u₁, u) ∉ ex33E₀ := by
          simp only [ex33E₀, Set.mem_preimage, Set.mem_Ioi, ex33v₀_eq, heqS]; exact hmem
        rw [Set.indicator_of_notMem hm]; simp only [hmem, ↓reduceIte]
  · rw [← hsl.2]
    exact setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      by_cases hmem : -Real.log ex33s₀ <
          min (-Real.log (1 - u₁)) (-Real.log (1 - u)) + min (-Real.log (1 - u₁)) (-Real.log u)
      · have hm : (u₁, u) ∈ ex33E₀ := by
          simp only [ex33E₀, Set.mem_preimage, Set.mem_Ioi, ex33v₀_eq, heqS]; exact hmem
        rw [Set.indicator_of_mem hm, hX0_eq]; simp only [hmem, ↓reduceIte]
      · have hm : (u₁, u) ∉ ex33E₀ := by
          simp only [ex33E₀, Set.mem_preimage, Set.mem_Ioi, ex33v₀_eq, heqS]; exact hmem
        rw [Set.indicator_of_notMem hm]; simp only [hmem, ↓reduceIte]

private lemma ex33_tail_prob : ex33P.real ex33E₀ = (8 / 81) * Real.log (621 / 400) := by
  have _ := ex33_prob_P
  have hreal : ex33P.real ex33E₀ = ∫ ω in ex33E₀, (1 : ℝ) ∂ex33P := by
    rw [← integral_indicator_one ex33E₀_measurable, integral_indicator ex33E₀_measurable]
    rfl
  rw [hreal, ex33E₀_split (integrable_const 1),
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ ex33E₀_zero1 _ hu),
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ ex33E₀_zero3 _ hu),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (ex33E₀_sl2 hu).1),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (ex33E₀_sl4 hu).1),
    (integral_lower_tail_outer (a := 31 / 100) (b := 1 / 2) (s := ex33s₀)
      (by norm_num) (by norm_num)).1,
    (integral_upper_tail_outer (c := 8 / 9) (s := ex33s₀) (by norm_num) (by norm_num)).1]
  have hlog_mul : Real.log (69 / 50) + Real.log (9 / 8) = Real.log (621 / 400) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog98 : -Real.log (8 / 9 : ℝ) = Real.log (9 / 8) := by
    rw [← Real.log_inv]; norm_num
  have hsimp : (1 - 31 / 100 : ℝ) / (1 - 1 / 2) = 69 / 50 := by norm_num
  rw [hsimp, zero_add, add_zero]
  dsimp only [ex33s₀]
  linarith [hlog_mul, hlog98]

private lemma ex33_one_sub_p₀ : 1 - ex33p₀ = (8 / 81) * Real.log (621 / 400) := by
  have _ := ex33_prob_P
  have hcomp : ex33P.real ex33E₀ = 1 - ex33p₀ := by
    have hm_prob : IsProbabilityMeasure (ex33P.map (aggRisk ex33X)) :=
      (Measure.isProbabilityMeasure_map_iff ex33S_measurable.aemeasurable).mpr inferInstance
    dsimp only [ex33p₀, ex33E₀]
    rw [cdf_eq_real, ← map_measureReal_apply ex33S_measurable measurableSet_Ioi,
      Set.compl_Iic.symm, measureReal_compl measurableSet_Iic, probReal_univ]
  exact hcomp.symm.trans ex33_tail_prob

private lemma ex33_p₀_mem : ex33p₀ ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1m := ex33_one_sub_p₀
  have hlog_pos : 0 < Real.log (621 / 400) := Real.log_pos (by norm_num)
  have hlog_le : Real.log (621 / 400) ≤ 621 / 400 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma ex33_varRisk : varRisk ex33P ex33p₀ (aggRisk ex33X) = ex33v₀ := by
  have _ := ex33_prob_P
  rw [varRisk_apply, Measure.quantile_def]
  refine le_antisymm
    (csInf_le (Measure.bddBelow_setOf_le_cdf _ ex33_p₀_mem.1) (by change ex33p₀ ≤ ex33p₀; rfl))
    (le_csInf (Measure.nonempty_setOf_le_cdf _ ex33_p₀_mem.2) fun t ht ↦ ?_)
  by_contra! hlt
  change ex33p₀ ≤ cdf (ex33P.map (aggRisk ex33X)) t at ht
  let φ : ℝ × ℝ → ℝ := fun ω ↦ -Real.log ((1 - ω.1) * ω.2)
  let ω₀ : ℝ × ℝ := (137 / 153, 17 / 18)
  have hcont_φ : ContinuousAt φ ω₀ := by
    have hm : ContinuousAt (fun ω : ℝ × ℝ ↦ (1 - ω.1) * ω.2) ω₀ :=
      (continuousAt_const.sub continuousAt_fst).mul continuousAt_snd
    exact ((Real.continuousAt_log (by norm_num : (1 - ω₀.1) * ω₀.2 ≠ 0)).comp
      (f := fun ω : ℝ × ℝ ↦ (1 - ω.1) * ω.2) hm).neg
  have hφ_ω₀ : φ ω₀ = ex33v₀ := by dsimp only [φ, ω₀, ex33v₀]; rw [← Real.log_inv]; norm_num
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp hcont_φ (ex33v₀ - t)
    (sub_pos.mpr (hφ_ω₀ ▸ hlt))
  set δ : ℝ := min (ε / 2) (1 / 100)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_100 : δ ≤ 1 / 100 := min_le_right _ _
  set B : Set (ℝ × ℝ) := Set.Ioo (137 / 153 - δ) (137 / 153) ×ˢ Set.Ioo (17 / 18) (17 / 18 + δ)
  have hB_m : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hB_in : ∀ ω ∈ B, t < aggRisk ex33X ω ∧ aggRisk ex33X ω ≤ ex33v₀ := fun ω hω ↦ by
    have h1_lt : ω.1 < 137 / 153 := hω.1.2
    have h1_gt : 137 / 153 - 1 / 100 < ω.1 := by linarith [hω.1.1]
    have h2_gt : 17 / 18 < ω.2 := hω.2.1
    have h2_lt : ω.2 < 17 / 18 + 1 / 100 := by linarith [hω.2.2]
    have hT : ex33T ω.2 = 1 - ω.2 := by dsimp only [ex33T]; split_ifs <;> first | rfl | linarith
    have hagg : aggRisk ex33X ω = φ ω := by
      simp only [aggRisk_apply, Fin.sum_univ_two, ex33X, mbbrmRisk_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, ex33Z, ex33Y, hT, sub_sub_cancel, φ]
      have hpos1 : 0 < 1 - ω.1 := by linarith
      have hpos2 : 0 < 1 - ω.2 := by linarith
      have hpos3 : 0 < ω.2 := by linarith
      have hmin1 : min (-Real.log (1 - ω.1)) (-Real.log (1 - ω.2)) = -Real.log (1 - ω.1) :=
        min_eq_left (neg_le_neg (Real.log_le_log hpos2 (by linarith)))
      have hmin2 : min (-Real.log (1 - ω.1)) (-Real.log ω.2) = -Real.log ω.2 :=
        min_eq_right (neg_le_neg (Real.log_le_log hpos1 (by linarith)))
      rw [hmin1, hmin2, Real.log_mul hpos1.ne' hpos3.ne']; ring
    have hprod_gt : 8 / 81 ≤ (1 - ω.1) * ω.2 := by nlinarith
    have hdist : dist ω ω₀ < ε := by
      rw [Prod.dist_eq, max_lt_iff]
      dsimp only [ω₀]
      refine ⟨?_, ?_⟩ <;> rw [Real.dist_eq, abs_lt] <;> constructor <;>
        linarith [hω.1.1, hω.1.2, hω.2.1, hω.2.2]
    have hball' := hball hdist
    rw [Real.dist_eq, hφ_ω₀, abs_lt] at hball'
    rw [hagg]
    exact ⟨by linarith, by
      rw [ex33v₀_eq]; dsimp only [φ, ex33s₀]
      exact neg_le_neg (Real.log_le_log (by norm_num) hprod_gt)⟩
  have hdisj : Disjoint (aggRisk ex33X ⁻¹' Set.Iic t) B :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ (hB_in ω h2).1.not_ge h1
  have hsub : (aggRisk ex33X ⁻¹' Set.Iic t) ∪ B ⊆ aggRisk ex33X ⁻¹' Set.Iic ex33v₀ := by
    rintro ω (h1 | h2)
    · exact h1.trans hlt.le
    · exact (hB_in ω h2).2
  have hB_pos : 0 < ex33P.real B := by
    have hB_eq : ex33P.real B = δ * δ := by
      dsimp only [ex33P, B]
      rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def, unitUniform_real_Ioo (by linarith) (by linarith) (by linarith),
        unitUniform_real_Ioo (by linarith) (by linarith) (by linarith)]
      ring
    rw [hB_eq]; positivity
  have hmono := measureReal_mono (μ := ex33P) hsub
  rw [measureReal_union hdisj hB_m] at hmono
  rw [cdf_eq_real, map_measureReal_apply ex33S_measurable measurableSet_Iic] at ht
  have hv₀_real : ex33P.real (aggRisk ex33X ⁻¹' Set.Iic ex33v₀) = ex33p₀ := by
    dsimp only [ex33p₀]; rw [cdf_eq_real, map_measureReal_apply ex33S_measurable measurableSet_Iic]
  linarith

private lemma ex33_mem : mesRisk ex33P ex33p₀ (ex33X 0) (aggRisk ex33X) ∈
    factorContMesSet ex33H 0 ex33p₀ := by
  have _ := ex33_prob_P
  refine mem_factorContMesSet_iff.mpr
    ⟨ℝ × ℝ, inferInstance, ex33P, inferInstance, ex33X, fun ω ↦ ex33Y ω.1, ex33X_measurable,
      ex33Y_measurable.comp measurable_fst, ex33_H_eq, ?_, by rw [mesRisk_def]⟩
  change cdf (ex33P.map (aggRisk ex33X)) (rvValueAtRisk ex33P ex33p₀ (aggRisk ex33X)) = ex33p₀
  rw [← varRisk_def, ex33_varRisk]
  rfl

private lemma ex33_I3_val : (∫ ω in ex33E₀, ex33X 0 ω ∂ex33P) =
    (4 / 81) * Real.log (69 / 50) * (Real.log 2 + Real.log (100 / 69)) +
      (8 / 81) * Real.log (81 / 8) * Real.log (9 / 8) -
      (4 / 81) * (Real.log (9 / 8)) ^ 2 + (8 / 81) * Real.log (9 / 8) - 1 / 162 := by
  rw [ex33E₀_split ex33_int_X0,
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ ex33E₀_zero1 _ hu),
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ ex33E₀_zero3 _ hu),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (ex33E₀_sl2 hu).2),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (ex33E₀_sl4 hu).2),
    (integral_lower_tail_outer (a := 31 / 100) (b := 1 / 2) (s := ex33s₀)
      (by norm_num) (by norm_num)).2,
    (integral_upper_tail_outer (c := 8 / 9) (s := ex33s₀) (by norm_num) (by norm_num)).2]
  have hsub_log : (Real.log (1 / 2 : ℝ)) ^ 2 - (Real.log (1 - 31 / 100 : ℝ)) ^ 2 =
      Real.log (69 / 50) * (Real.log 2 + Real.log (100 / 69)) := by
    have h1 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    have h2 : Real.log (1 - 31 / 100 : ℝ) = -Real.log (100 / 69) := by
      rw [← Real.log_inv]; norm_num
    have h3 : Real.log 2 - Real.log (100 / 69) = Real.log (69 / 50) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    rw [h1, h2, neg_sq, neg_sq, sq_sub_sq, h3, mul_comm]
  have hlog81 : -Real.log ex33s₀ = Real.log (81 / 8) := by
    dsimp only [ex33s₀]; rw [← Real.log_inv]; norm_num
  have hlog98 : Real.log (8 / 9 : ℝ) = -Real.log (9 / 8) := by
    rw [← Real.log_inv]; norm_num
  have h19 : (1 - 8 / 9 : ℝ) = 1 / 9 := by norm_num
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, hsub_log, hlog81, hlog98, h19, zero_add, add_zero]
  dsimp only [ex33s₀]; ring

/-! ### 3. Comparison with the Paper's Antimonotone Coupling `X_paper` -/

private lemma ex33Zp_measurable (i : Fin 2) : Measurable (ex33Z_paper i) := by
  rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
  · exact ex33Y_measurable
  · exact Real.measurable_log.comp measurable_id |>.neg

private lemma ex33Xp_measurable (i : Fin 2) : Measurable (ex33X_paper i) :=
  (ex33Y_measurable.comp measurable_fst).min ((ex33Zp_measurable i).comp measurable_snd)

private lemma ex33Sp_measurable : Measurable (aggRisk ex33X_paper) :=
  measurable_aggRisk ex33Xp_measurable

private lemma ex33_Xp_eq : ex33X_paper = fun i ω ↦
    mbbrmRisk (fun u₁ ↦ -Real.log (1 - u₁) / 1)
      ![fun u ↦ -Real.log (1 - u) / 1, fun u ↦ -Real.log u / 1] i ω.1 ω.2 := by
  ext i ω; fin_cases i <;> simp [ex33X_paper, ex33Y, ex33Z_paper, mbbrmRisk_apply]

private lemma ex33_Xp0_map : ex33P.map (ex33X_paper 0) = expMeasure 2 := by
  have _ := ex33_prob_exp1
  have hprod_map : ex33P.map (Prod.map ex33Y (ex33Z_paper 0)) =
      (expMeasure 1).prod (expMeasure 1) := by
    rw [ex33P, ← Measure.map_prod_map unitUniformMeasure unitUniformMeasure ex33Y_measurable
      (ex33Zp_measurable 0), ex33Y_map]
    have hZ0 : ex33Z_paper 0 = ex33Y := rfl
    rw [hZ0, ex33Y_map]
  have hcomp : ex33X_paper 0 = (fun yz : ℝ × ℝ ↦ min yz.1 yz.2) ∘
      Prod.map ex33Y (ex33Z_paper 0) := by
    ext ω; simp [ex33X_paper, mbbrmRisk_apply]
  rw [hcomp, ← Measure.map_map (measurable_fst.min measurable_snd)
    (ex33Y_measurable.prodMap (ex33Zp_measurable 0)), hprod_map,
    mbbrm_expMeasure_law zero_lt_one zero_lt_one]
  norm_num

private lemma ex33_int_Xp0 : Integrable (ex33X_paper 0) ex33P :=
  integrable_of_map_eq_id (ex33Xp_measurable 0) ex33_Xp0_map ex33_int_exp2

private lemma ex33v₂_eq : ex33v₂ = -Real.log ex33s₂ := by
  dsimp only [ex33v₂, ex33s₂]; rw [← Real.log_inv]; norm_num

private lemma ex33E₂_measurable : MeasurableSet ex33E₂ :=
  measurableSet_Ioi.preimage ex33Sp_measurable

private lemma ex33E₂_split {f : ℝ × ℝ → ℝ} (hf : Integrable f ex33P) :
    ∫ ω in ex33E₂, f ω ∂ex33P =
      (∫ u in Set.Ioo (0 : ℝ) (3 / 20),
        ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₂.indicator f (u₁, u)) +
      (∫ u in Set.Ioo (3 / 20) (17 / 20),
        ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₂.indicator f (u₁, u)) +
      ∫ u in Set.Ioo (17 / 20) 1, ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₂.indicator f (u₁, u) := by
  have hp := prod_unitUniform_setIntegral hf ex33E₂_measurable
  change ∫ ω in ex33E₂, f ω ∂(unitUniformMeasure.prod unitUniformMeasure) = _
  rw [hp.1, setIntegral_Ioo_01_split3 (a := 3 / 20) (b := 17 / 20)
    (by norm_num) (by norm_num) (by norm_num) hp.2]

private lemma ex33E₂_zero2 (f : ℝ × ℝ → ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (3 / 20 : ℝ) (17 / 20)) :
    ∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₂.indicator f (u₁, u) = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun u₁ _ ↦ by
    have hle : aggRisk ex33X_paper (u₁, u) ≤ ex33v₂ := by
      simp only [aggRisk_apply, Fin.sum_univ_two, ex33X_paper, mbbrmRisk_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, ex33Z_paper, ex33Y]
      have hmin := add_le_add (min_le_right (-Real.log (1 - u₁)) (-Real.log (1 - u)))
        (min_le_right (-Real.log (1 - u₁)) (-Real.log u))
      have hpos1 : 0 < 1 - u := by linarith [hu.2]
      have hpos2 : 0 < u := by linarith [hu.1]
      have hmul : ex33s₂ ≤ (1 - u) * u := by dsimp only [ex33s₂]; nlinarith [hu.1, hu.2]
      have hlog : -Real.log ((1 - u) * u) ≤ ex33v₂ := by
        rw [ex33v₂_eq]; exact neg_le_neg (Real.log_le_log (by norm_num [ex33s₂]) hmul)
      rw [Real.log_mul hpos1.ne' hpos2.ne'] at hlog
      linarith
    exact Set.indicator_of_notMem (not_lt.mpr hle) _

private lemma ex33E₂_sl1 {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (3 / 20)) :
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₂.indicator (fun _ ↦ (1 : ℝ)) (u₁, u)) = ex33s₂ / (1 - u) ∧
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₂.indicator (ex33X_paper 0) (u₁, u)) =
      (ex33s₂ / (1 - u)) * (-Real.log (1 - u)) := by
  have hsl := inner_lower_tail_slice (u := u) (w := u) (s := ex33s₂)
    ⟨hu.1, by linarith [hu.2]⟩ hu.1 (by norm_num [ex33s₂]) (by linarith [hu.2])
    (by dsimp only [ex33s₂]; nlinarith [hu.1, hu.2]) (by dsimp only [ex33s₂]; nlinarith [hu.2])
  have heqS : ∀ u₁, aggRisk ex33X_paper (u₁, u) =
      min (-Real.log (1 - u₁)) (-Real.log (1 - u)) +
        min (-Real.log (1 - u₁)) (-Real.log u) := fun u₁ ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, ex33X_paper, mbbrmRisk_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ex33Z_paper, ex33Y]
  have hX0_eq : ∀ u₁, ex33X_paper 0 (u₁, u) = min (-Real.log (1 - u₁)) (-Real.log (1 - u)) :=
    fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hsl.1]
    exact setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      by_cases hmem : -Real.log ex33s₂ <
          min (-Real.log (1 - u₁)) (-Real.log (1 - u)) + min (-Real.log (1 - u₁)) (-Real.log u)
      · have hm : (u₁, u) ∈ ex33E₂ := by
          simp only [ex33E₂, Set.mem_preimage, Set.mem_Ioi, ex33v₂_eq, heqS]; exact hmem
        rw [Set.indicator_of_mem hm]; simp only [hmem, ↓reduceIte]
      · have hm : (u₁, u) ∉ ex33E₂ := by
          simp only [ex33E₂, Set.mem_preimage, Set.mem_Ioi, ex33v₂_eq, heqS]; exact hmem
        rw [Set.indicator_of_notMem hm]; simp only [hmem, ↓reduceIte]
  · rw [← hsl.2]
    exact setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      by_cases hmem : -Real.log ex33s₂ <
          min (-Real.log (1 - u₁)) (-Real.log (1 - u)) + min (-Real.log (1 - u₁)) (-Real.log u)
      · have hm : (u₁, u) ∈ ex33E₂ := by
          simp only [ex33E₂, Set.mem_preimage, Set.mem_Ioi, ex33v₂_eq, heqS]; exact hmem
        rw [Set.indicator_of_mem hm, hX0_eq]; simp only [hmem, ↓reduceIte]
      · have hm : (u₁, u) ∉ ex33E₂ := by
          simp only [ex33E₂, Set.mem_preimage, Set.mem_Ioi, ex33v₂_eq, heqS]; exact hmem
        rw [Set.indicator_of_notMem hm]; simp only [hmem, ↓reduceIte]

private lemma ex33E₂_sl3 {u : ℝ} (hu : u ∈ Set.Ioo (17 / 20 : ℝ) 1) :
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₂.indicator (fun _ ↦ (1 : ℝ)) (u₁, u)) = ex33s₂ / u ∧
    (∫ u₁ in Set.Ioo (0 : ℝ) 1, ex33E₂.indicator (ex33X_paper 0) (u₁, u)) =
      ex33s₂ * (-Real.log ex33s₂ + Real.log u) / u + ex33s₂ / u + (u - 1) := by
  have hsl := inner_upper_tail_slice (u := u) (s := ex33s₂)
    ⟨by linarith [hu.1], hu.2⟩ (by norm_num [ex33s₂]) (by linarith [hu.1])
    (by dsimp only [ex33s₂]; nlinarith [hu.1, hu.2]) (by dsimp only [ex33s₂]; nlinarith [hu.1])
  have heqS : ∀ u₁, aggRisk ex33X_paper (u₁, u) =
      min (-Real.log (1 - u₁)) (-Real.log (1 - u)) +
        min (-Real.log (1 - u₁)) (-Real.log u) := fun u₁ ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, ex33X_paper, mbbrmRisk_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ex33Z_paper, ex33Y]
  have hX0_eq : ∀ u₁, ex33X_paper 0 (u₁, u) = min (-Real.log (1 - u₁)) (-Real.log (1 - u)) :=
    fun _ ↦ rfl
  refine ⟨?_, ?_⟩
  · rw [← hsl.1]
    exact setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      by_cases hmem : -Real.log ex33s₂ <
          min (-Real.log (1 - u₁)) (-Real.log (1 - u)) + min (-Real.log (1 - u₁)) (-Real.log u)
      · have hm : (u₁, u) ∈ ex33E₂ := by
          simp only [ex33E₂, Set.mem_preimage, Set.mem_Ioi, ex33v₂_eq, heqS]; exact hmem
        rw [Set.indicator_of_mem hm]; simp only [hmem, ↓reduceIte]
      · have hm : (u₁, u) ∉ ex33E₂ := by
          simp only [ex33E₂, Set.mem_preimage, Set.mem_Ioi, ex33v₂_eq, heqS]; exact hmem
        rw [Set.indicator_of_notMem hm]; simp only [hmem, ↓reduceIte]
  · rw [← hsl.2]
    exact setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      by_cases hmem : -Real.log ex33s₂ <
          min (-Real.log (1 - u₁)) (-Real.log (1 - u)) + min (-Real.log (1 - u₁)) (-Real.log u)
      · have hm : (u₁, u) ∈ ex33E₂ := by
          simp only [ex33E₂, Set.mem_preimage, Set.mem_Ioi, ex33v₂_eq, heqS]; exact hmem
        rw [Set.indicator_of_mem hm, hX0_eq]; simp only [hmem, ↓reduceIte]
      · have hm : (u₁, u) ∉ ex33E₂ := by
          simp only [ex33E₂, Set.mem_preimage, Set.mem_Ioi, ex33v₂_eq, heqS]; exact hmem
        rw [Set.indicator_of_notMem hm]; simp only [hmem, ↓reduceIte]

private lemma ex33E₂_prob : ex33P.real ex33E₂ = (51 / 200) * Real.log (20 / 17) := by
  have _ := ex33_prob_P
  have hreal : ex33P.real ex33E₂ = ∫ ω in ex33E₂, (1 : ℝ) ∂ex33P := by
    rw [← integral_indicator_one ex33E₂_measurable, integral_indicator ex33E₂_measurable]
    rfl
  rw [hreal, ex33E₂_split (integrable_const 1),
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ ex33E₂_zero2 _ hu),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (ex33E₂_sl1 hu).1),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (ex33E₂_sl3 hu).1),
    (integral_lower_tail_outer (a := 0) (b := 3 / 20) (s := ex33s₂)
      (by norm_num) (by norm_num)).1,
    (integral_upper_tail_outer (c := 17 / 20) (s := ex33s₂) (by norm_num) (by norm_num)).1]
  have hlog17 : -Real.log (17 / 20 : ℝ) = Real.log (20 / 17) := by
    rw [← Real.log_inv]; norm_num
  have hsimp1 : (1 - 0 : ℝ) / (1 - 3 / 20) = 20 / 17 := by norm_num
  rw [hsimp1, add_zero]
  dsimp only [ex33s₂]; linarith [hlog17]

private lemma ex33_Ip_val : (∫ ω in ex33E₂, ex33X_paper 0 ω ∂ex33P) =
    (51 / 400) * Real.log (400 / 51) * Real.log (20 / 17) +
      (51 / 400) * Real.log (20 / 17) - 9 / 800 := by
  rw [ex33E₂_split ex33_int_Xp0,
    setIntegral_eq_zero_of_forall_eq_zero (fun u hu ↦ ex33E₂_zero2 _ hu),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (ex33E₂_sl1 hu).2),
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ (ex33E₂_sl3 hu).2),
    (integral_lower_tail_outer (a := 0) (b := 3 / 20) (s := ex33s₂)
      (by norm_num) (by norm_num)).2,
    (integral_upper_tail_outer (c := 17 / 20) (s := ex33s₂) (by norm_num) (by norm_num)).2]
  have h17 : (Real.log (1 - 3 / 20 : ℝ)) ^ 2 = (Real.log (20 / 17)) ^ 2 := by
    have h : Real.log (1 - 3 / 20 : ℝ) = -Real.log (20 / 17) := by
      rw [← Real.log_inv]; norm_num
    rw [h]; ring
  have h17' : Real.log (17 / 20 : ℝ) = -Real.log (20 / 17) := by
    rw [← Real.log_inv]; norm_num
  have hs₂_log : -Real.log ex33s₂ = Real.log (400 / 51) := by
    dsimp only [ex33s₂]; rw [← Real.log_inv]; norm_num
  have h0 : (1 - 0 : ℝ) = 1 := by norm_num
  rw [h17, h17', hs₂_log, h0, Real.log_one, add_zero]
  dsimp only [ex33s₂]; ring

private lemma ex33_tail_prob_lt : ex33P.real ex33E₂ < 1 - ex33p₀ := by
  have hb20 := log_div_bounds (x := 17) (y := 20) (by norm_num) (by norm_num)
  have hb621 := log_div_bounds (x := 400) (y := 621) (by norm_num) (by norm_num)
  norm_num at hb20 hb621
  rw [ex33E₂_prob, ex33_one_sub_p₀]
  linarith

private lemma ex33_I_lt :
    ∫ ω in ex33E₀, ex33X 0 ω ∂ex33P < ∫ ω in ex33E₂, ex33X_paper 0 ω ∂ex33P := by
  have hb20 := log_div_bounds (x := 17) (y := 20) (by norm_num) (by norm_num)
  have hb45 := log_div_bounds (x := 4) (y := 5) (by norm_num) (by norm_num)
  have hb34 := log_div_bounds (x := 3) (y := 4) (by norm_num) (by norm_num)
  have hb23 := log_div_bounds (x := 2) (y := 3) (by norm_num) (by norm_num)
  have hb89 := log_div_bounds (x := 8) (y := 9) (by norm_num) (by norm_num)
  have hb5069 := log_div_bounds (x := 50) (y := 69) (by norm_num) (by norm_num)
  have hb69100 := log_div_bounds (x := 69) (y := 100) (by norm_num) (by norm_num)
  have hlog2 : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hlog81 : Real.log (81 / 8) = 4 * Real.log (3 / 2) + Real.log 2 := by
    rw [show (81 / 8 : ℝ) = (3 / 2) ^ 4 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; norm_num
  have hlog400 : Real.log (400 / 51) =
      Real.log (20 / 17) + Real.log (5 / 4) + 3 * Real.log (4 / 3) + 2 * Real.log (3 / 2) := by
    rw [show (400 / 51 : ℝ) = (20 / 17) * (5 / 4) * (4 / 3) ^ 3 * (3 / 2) ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; ring
  have hp1 : Real.log (69 / 50) * (Real.log 2 + Real.log (100 / 69)) ≤
      ((69 - 50) * ((50 : ℝ)⁻¹ + 69⁻¹) / 2) *
        (((4 - 3) * ((3 : ℝ)⁻¹ + 4⁻¹) / 2 + (3 - 2) * ((2 : ℝ)⁻¹ + 3⁻¹) / 2) +
          (100 - 69) * ((69 : ℝ)⁻¹ + 100⁻¹) / 2) :=
    mul_le_mul hb5069.2 (add_le_add (hlog2.symm ▸ add_le_add hb34.2 hb23.2) hb69100.2)
      (add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))) (by norm_num)
  have hp2 : Real.log (81 / 8) * Real.log (9 / 8) ≤
      (4 * ((3 - 2) * ((2 : ℝ)⁻¹ + 3⁻¹) / 2) +
          ((4 - 3) * ((3 : ℝ)⁻¹ + 4⁻¹) / 2 + (3 - 2) * ((2 : ℝ)⁻¹ + 3⁻¹) / 2)) *
        ((9 - 8) * ((8 : ℝ)⁻¹ + 9⁻¹) / 2) :=
    mul_le_mul (hlog81.symm ▸ add_le_add (mul_le_mul_of_nonneg_left hb23.2 (by norm_num))
      (hlog2.symm ▸ add_le_add hb34.2 hb23.2)) hb89.2 (Real.log_nonneg (by norm_num)) (by norm_num)
  have hp3 : ((2 * (20 - 17) / (17 + 20) + 2 * (5 - 4) / (4 + 5) +
        3 * (2 * (4 - 3) / (3 + 4)) + 2 * (2 * (3 - 2) / (2 + 3))) : ℝ) *
        (2 * (20 - 17) / (17 + 20)) ≤ Real.log (400 / 51) * Real.log (20 / 17) :=
    mul_le_mul
      (hlog400.symm ▸ add_le_add
        (add_le_add (add_le_add hb20.1 hb45.1) (mul_le_mul_of_nonneg_left hb34.1 (by norm_num)))
        (mul_le_mul_of_nonneg_left hb23.1 (by norm_num)))
      hb20.1 (by norm_num) (Real.log_nonneg (by norm_num))
  norm_num at hb20 hb45 hb34 hb23 hb89 hb5069 hb69100 hp1 hp2 hp3
  have hsq98 : 0 ≤ (Real.log (9 / 8)) ^ 2 := sq_nonneg _
  rw [ex33_I3_val, ex33_Ip_val]; linarith

private lemma ex33_mes_lt :
    mesRisk ex33P ex33p₀ (ex33X 0) (aggRisk ex33X) <
      mesRisk ex33P ex33p₀ (ex33X_paper 0) (aggRisk ex33X_paper) := by
  have _ := ex33_prob_P
  obtain ⟨_, _, hcdf_p, _⟩ :=
    example33_paper_condAntimonotone_eq zero_lt_one zero_lt_one ex33_p₀_mem
  have hvar_p_le : varRisk ex33P ex33p₀ (aggRisk ex33X_paper) ≤ ex33v₂ := by
    have hm_prob : IsProbabilityMeasure (ex33P.map (aggRisk ex33X_paper)) :=
      (Measure.isProbabilityMeasure_map_iff ex33Sp_measurable.aemeasurable).mpr inferInstance
    have hcdf_v₂ : ex33p₀ ≤ cdf (ex33P.map (aggRisk ex33X_paper)) ex33v₂ := by
      have h1 : 1 - cdf (ex33P.map (aggRisk ex33X_paper)) ex33v₂ = ex33P.real ex33E₂ := by
        dsimp only [ex33E₂]
        rw [cdf_eq_real, ← map_measureReal_apply ex33Sp_measurable measurableSet_Ioi,
          Set.compl_Iic.symm, measureReal_compl measurableSet_Iic, probReal_univ]
      linarith [ex33_tail_prob_lt]
    rw [varRisk_apply, Measure.quantile_def]
    exact csInf_le (Measure.bddBelow_setOf_le_cdf _ ex33_p₀_mem.1) hcdf_v₂
  have hE₂_sub : ex33E₂ ⊆
      aggRisk ex33X_paper ⁻¹' Set.Ioi (rvValueAtRisk ex33P ex33p₀ (aggRisk ex33X_paper)) :=
    fun ω hω ↦ hvar_p_le.trans_lt hω
  have hXp_nonneg : 0 ≤ᵐ[ex33P] ex33X_paper 0 := by
    have h1 : ∀ᵐ ω ∂ex33P, ω.1 ∈ Set.Ioo (0 : ℝ) 1 :=
      ae_of_ae_map measurable_fst.aemeasurable
        (by
          rw [ex33P, Measure.map_fst_prod, measure_univ, one_smul]
          exact ae_mem_Ioo_unitUniformMeasure)
    have h2 : ∀ᵐ ω ∂ex33P, ω.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      ae_of_ae_map measurable_snd.aemeasurable
        (by
          rw [ex33P, Measure.map_snd_prod, measure_univ, one_smul]
          exact ae_mem_Ioo_unitUniformMeasure)
    filter_upwards [h1, h2] with ω h1' h2'
    simp only [ex33X_paper, mbbrmRisk_apply, Matrix.cons_val_zero, ex33Z_paper, ex33Y]
    exact le_min (neg_nonneg.mpr (Real.log_nonpos (by linarith [h1'.2]) (by linarith [h1'.1])))
      (neg_nonneg.mpr (Real.log_nonpos (by linarith [h2'.2]) (by linarith [h2'.1])))
  have hI_le : ∫ ω in ex33E₂, ex33X_paper 0 ω ∂ex33P ≤
      ∫ ω in aggRisk ex33X_paper ⁻¹' Set.Ioi (rvValueAtRisk ex33P ex33p₀ (aggRisk ex33X_paper)),
        ex33X_paper 0 ω ∂ex33P :=
    setIntegral_mono_set ex33_int_Xp0.integrableOn (ae_restrict_of_ae hXp_nonneg)
      (Filter.Eventually.of_forall hE₂_sub)
  have hmes3 : mesRisk ex33P ex33p₀ (ex33X 0) (aggRisk ex33X) =
      (1 - ex33p₀)⁻¹ * ∫ ω in ex33E₀, ex33X 0 ω ∂ex33P := by
    rw [mesRisk_apply, ← varRisk_def, ex33_varRisk, integral_cond_eq_inv_mul_setIntegral,
      show aggRisk ex33X ⁻¹' Set.Ioi ex33v₀ = ex33E₀ from rfl, ex33_tail_prob, ex33_one_sub_p₀]
  have hmes_p : mesRisk ex33P ex33p₀ (ex33X_paper 0) (aggRisk ex33X_paper) =
      (1 - ex33p₀)⁻¹ *
        ∫ ω in aggRisk ex33X_paper ⁻¹' Set.Ioi (rvValueAtRisk ex33P ex33p₀ (aggRisk ex33X_paper)),
          ex33X_paper 0 ω ∂ex33P := by
    have htail_p : ex33P.real
        (aggRisk ex33X_paper ⁻¹' Set.Ioi (rvValueAtRisk ex33P ex33p₀ (aggRisk ex33X_paper))) =
        1 - ex33p₀ := by
      have hm_prob : IsProbabilityMeasure (ex33P.map (aggRisk ex33X_paper)) :=
        (Measure.isProbabilityMeasure_map_iff ex33Sp_measurable.aemeasurable).mpr inferInstance
      rw [← map_measureReal_apply ex33Sp_measurable measurableSet_Ioi,
        Set.compl_Iic.symm, measureReal_compl measurableSet_Iic, probReal_univ,
        ← cdf_eq_real]
      have hcdf_p' :
          cdf (ex33P.map (aggRisk ex33X_paper))
            (rvValueAtRisk ex33P ex33p₀ (aggRisk ex33X_paper)) = ex33p₀ := by
        rw [ex33_Xp_eq, ← varRisk_def]
        exact hcdf_p
      rw [hcdf_p']
    rw [mesRisk_apply, integral_cond_eq_inv_mul_setIntegral, htail_p]
  rw [hmes3, hmes_p]
  exact mul_lt_mul_of_pos_left (ex33_I_lt.trans_le hI_le) (inv_pos.mpr (sub_pos.mpr ex33_p₀_mem.2))

/-- **Erratum refuting the paper's `m_j^f(p)` formula in Example 3.3**:
at `r₀ = r = 1` (so `Y, Z_i ~ Exp(1)` and `X_i = min Y Z_i ~ Exp(2)`), the three-piece
conditional coupling `T` at threshold `v₀ = log (81 / 8)` gives `p₀ = cdf (P.map S) v₀ ∈ (0, 1)`,
`varRisk P p₀ S = v₀`, `mesRisk P p₀ (X 0) S ∈ factorContMesSet H 0 p₀`, and
`mesRisk P p₀ (X 0) S < mesRisk_paper`, proving `factorContLowerBound H 0 p₀ < mesRisk_paper`. -/
theorem example33_factorContLowerBound_lt_paper :
    let P := unitUniformMeasure.prod unitUniformMeasure
    let Y : ℝ → ℝ := fun u₁ ↦ -Real.log (1 - u₁)
    let T : ℝ → ℝ := fun u ↦
      if u < 31 / 100 then 81 / 100 - u else if u < 1 / 2 then 131 / 100 - u else 1 - u
    let Z : Fin 2 → ℝ → ℝ := ![fun u ↦ -Real.log (1 - u), fun u ↦ -Real.log (1 - T u)]
    let X : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ mbbrmRisk Y Z i ω.1 ω.2
    let H : Fin 2 → Measure (ℝ × ℝ) :=
      fun _ ↦ ((expMeasure 1).prod (expMeasure 1)).map (fun yz ↦ (min yz.1 yz.2, yz.1))
    let v₀ : ℝ := Real.log (81 / 8)
    let p₀ : ℝ := cdf (P.map (aggRisk X)) v₀
    let Z_paper : Fin 2 → ℝ → ℝ := ![fun u ↦ -Real.log (1 - u), fun u ↦ -Real.log u]
    let X_paper : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ mbbrmRisk Y Z_paper i ω.1 ω.2
    (∀ i, P.map (fun ω ↦ (X i ω, Y ω.1)) = H i) ∧
    NullSingletonClass (P.map (aggRisk X)) ∧
    p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 - p₀ = (8 / 81) * Real.log (621 / 400) ∧
    varRisk P p₀ (aggRisk X) = v₀ ∧
    mesRisk P p₀ (X 0) (aggRisk X) ∈ factorContMesSet H 0 p₀ ∧
    mesRisk P p₀ (X 0) (aggRisk X) < mesRisk P p₀ (X_paper 0) (aggRisk X_paper) ∧
    factorContLowerBound H 0 p₀ < mesRisk P p₀ (X_paper 0) (aggRisk X_paper) := by
  change (∀ i, ex33P.map (fun ω ↦ (ex33X i ω, ex33Y ω.1)) = ex33H i) ∧
    NullSingletonClass (ex33P.map (aggRisk ex33X)) ∧
    ex33p₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    1 - ex33p₀ = (8 / 81) * Real.log (621 / 400) ∧
    varRisk ex33P ex33p₀ (aggRisk ex33X) = ex33v₀ ∧
    mesRisk ex33P ex33p₀ (ex33X 0) (aggRisk ex33X) ∈ factorContMesSet ex33H 0 ex33p₀ ∧
    mesRisk ex33P ex33p₀ (ex33X 0) (aggRisk ex33X) <
      mesRisk ex33P ex33p₀ (ex33X_paper 0) (aggRisk ex33X_paper) ∧
    factorContLowerBound ex33H 0 ex33p₀ <
      mesRisk ex33P ex33p₀ (ex33X_paper 0) (aggRisk ex33X_paper)
  have _ := ex33_prob_exp2
  have hinf_le : factorContLowerBound ex33H 0 ex33p₀ ≤
      mesRisk ex33P ex33p₀ (ex33X 0) (aggRisk ex33X) :=
    csInf_le
      (factorContMesSet_bddBelow ex33H 0 ex33_p₀_mem (by rw [ex33_H_fst]; exact ex33_int_exp2))
      ex33_mem
  exact ⟨ex33_H_eq, ex33_nullSingleton, ex33_p₀_mem, ex33_one_sub_p₀, ex33_varRisk, ex33_mem,
    ex33_mes_lt, hinf_le.trans_lt ex33_mes_lt⟩

end FactorCounterexample

end Papers.arxiv_2504_19953
