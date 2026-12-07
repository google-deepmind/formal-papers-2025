module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lazaros Kanellopoulos, "Some continuity
   estimates for ruin probability and other ruin-related quantities", arXiv:2511.12218,
   https://arxiv.org/abs/2511.12218. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2511_12218.Deficit.Continuity

import PaperLib.Probability.Renewal.IntegratedTail.Basic
import PaperLib.Probability.Renewal.PollaczekKhinchine.Volterra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Deficit Continuity Counterexample and Benchmark Distributions

This module formalizes the genuine atomless counterexample at `y = 1`
(`exists_counterexample_unedited_deficit_bound`) and the `Erlang(3, 3)`, `Exp(1)`, and
hyperexponential benchmark evaluations (`erlang33Law`, `hyperexpDeficitLaw`,
`deficitTail_unitMean_benchmark_bound`, `tailTruncDist_erlang33Law_expMeasure_of_two_le`,
Example 2, and Remark 2) in Section 3.2 of
Lazaros Kanellopoulos, *"Some continuity estimates for ruin probability and other ruin-related
quantities"* (`arXiv:2511.12218v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.12218».exists_counterexample_unedited_deficit_bound`.
* `Papers.«arxiv-2511.12218».erlang33Law`, `Papers.«arxiv-2511.12218».hyperexpDeficitLaw`,
  `Papers.«arxiv-2511.12218».deficitTail_unitMean_benchmark_bound`,
  `Papers.«arxiv-2511.12218».tailTruncDist_erlang33Law_expMeasure_of_two_le`.

## Source correspondence

* Section 3.2, Theorem 2 (eq. 18), Example 2 (Table 2), and Remark 2 (lines 360–368, 423–608):
  `exists_counterexample_unedited_deficit_bound`, `erlang33Law`, `hyperexpDeficitLaw`,
  `deficitTail_unitMean_benchmark_bound`, `tailTruncDist_erlang33Law_expMeasure_of_two_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory.Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_12218

/-! ### Section 5: Genuine Atomless Counterexample at `y = 1` -/

private lemma exists_canonical_cramerLundberg (lam : ℝ) (hlam : 0 < lam) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : ℝ → Ω → ℕ) (T_arr : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ),
      (∀ k, Measurable (T_arr k)) ∧
      (∀ ω, T_arr 0 ω = 0) ∧
      iIndepFun (fun k ω ↦ T_arr (k + 1) ω - T_arr k ω) P ∧
      (∀ k, HasLaw (fun ω ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P) ∧
      (∀ t ω, N t ω = sSup {k : ℕ | T_arr k ω ≤ t}) ∧
      (∀ i, Measurable (X i)) ∧
      iIndepFun X P ∧
      (∀ i, HasLaw (X i) μ P) ∧
      IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P := by
  let Ω₁ := ℕ → ℝ
  let Ω₂ := ℕ → ℝ
  let P₁ : Measure Ω₁ := Measure.infinitePi fun _ : ℕ ↦ expMeasure lam
  let P₂ : Measure Ω₂ := Measure.infinitePi fun _ : ℕ ↦ μ
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let P : Measure (Ω₁ × Ω₂) := P₁.prod P₂
  let T_arr : ℕ → Ω₁ × Ω₂ → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, ω.1 j
  let X : ℕ → Ω₁ × Ω₂ → ℝ := fun i ω ↦ ω.2 i
  let N : ℝ → Ω₁ × Ω₂ → ℕ := fun t ω ↦ sSup {k : ℕ | T_arr k ω ≤ t}
  have hT_meas : ∀ k, Measurable (T_arr k) := fun k ↦
    Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_fst
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hΔ_eq : (fun k (ω : Ω₁ × Ω₂) ↦ T_arr (k + 1) ω - T_arr k ω) = fun k ω ↦ ω.1 k := by
    ext k ω; simp [T_arr, Finset.sum_range_succ]
  have h_mp_fst : MeasurePreserving Prod.fst P P₁ := measurePreserving_fst
  have h_mp_snd : MeasurePreserving Prod.snd P P₂ := measurePreserving_snd
  have hΔ_indep : iIndepFun (fun k (ω : Ω₁ × Ω₂) ↦ T_arr (k + 1) ω - T_arr k ω) P := by
    rw [hΔ_eq, iIndepFun_iff_map_fun_eq_infinitePi_map
      (X := fun k (ω : Ω₁ × Ω₂) ↦ ω.1 k) (fun k ↦ (measurable_pi_apply k).comp measurable_fst)]
    have h_map1 : P.map (fun ω : Ω₁ × Ω₂ ↦ ω.1) = P₁ := h_mp_fst.map_eq
    rw [h_map1]
    refine (congr_arg Measure.infinitePi (funext fun i ↦ ?_)).symm
    rw [show (fun ω : Ω₁ × Ω₂ ↦ ω.1 i) = (fun z : Ω₁ ↦ z i) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_fst, h_mp_fst.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure lam) i).map_eq]
  have hX_indep : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := X) hX_meas]
    have h_map2 : P.map (fun ω i ↦ X i ω) = P₂ := h_mp_snd.map_eq
    rw [h_map2]
    refine (congr_arg Measure.infinitePi (funext fun i ↦ ?_)).symm
    rw [show X i = (fun z : Ω₂ ↦ z i) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply i) measurable_snd, h_mp_snd.map_eq,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).map_eq]
  have hΔ_law : ∀ k, HasLaw (fun ω : Ω₁ × Ω₂ ↦ T_arr (k + 1) ω - T_arr k ω) (expMeasure lam) P :=
    fun k ↦ by
      have hk : (fun ω : Ω₁ × Ω₂ ↦ T_arr (k + 1) ω - T_arr k ω) = fun ω ↦ ω.1 k :=
        funext fun ω ↦ congrFun (congrFun hΔ_eq k) ω
      rw [hk]
      exact ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure lam) k).comp
        h_mp_fst).hasLaw
  have hX_law : ∀ i, HasLaw (X i) μ P := fun i ↦
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).comp h_mp_snd).hasLaw
  have h_indep : IndepFun (fun ω k ↦ T_arr (k + 1) ω - T_arr k ω) (fun ω i ↦ X i ω) P := by
    have heq_f : (fun (ω : Ω₁ × Ω₂) k ↦ T_arr (k + 1) ω - T_arr k ω) = Prod.fst := by
      ext ω k; simp [T_arr, Finset.sum_range_succ]
    rw [heq_f, show (fun (ω : Ω₁ × Ω₂) i ↦ X i ω) = Prod.snd from rfl]
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    rw [h_mp_fst.map_eq, h_mp_snd.map_eq]
    exact Measure.map_id
  exact ⟨Ω₁ × Ω₂, inferInstance, P, inferInstance, N, T_arr, X, hT_meas,
    fun _ ↦ by simp [T_arr], hΔ_indep, hΔ_law, fun _ _ ↦ rfl, hX_meas, hX_indep, hX_law, h_indep⟩

private def counterexampleClaimLaw1 : Measure ℝ :=
  (ENNReal.ofReal (1 : ℝ)) • volume.restrict (Set.Ioo (1 / 2 : ℝ) 1) +
    (ENNReal.ofReal (1 / 4 : ℝ)) • volume.restrict (Set.Ioo (1 : ℝ) 3)

private def counterexampleClaimLaw2 : Measure ℝ :=
  (ENNReal.ofReal (1 : ℝ)) • volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)) +
    (ENNReal.ofReal (1 / 4 : ℝ)) • volume.restrict (Set.Ioo (1 : ℝ) 3)

private lemma counterexampleClaimLaw_props :
    IsProbabilityMeasure counterexampleClaimLaw1 ∧
    IsProbabilityMeasure counterexampleClaimLaw2 ∧
    NullSingletonClass counterexampleClaimLaw1 ∧
    NullSingletonClass counterexampleClaimLaw2 ∧
    counterexampleClaimLaw1 (Set.Iic 0) = 0 ∧
    counterexampleClaimLaw2 (Set.Iic 0) = 0 ∧
    Integrable (fun x : ℝ ↦ |x|) counterexampleClaimLaw1 ∧
    Integrable (fun x : ℝ ↦ |x|) counterexampleClaimLaw2 ∧
    (∫ x, x ∂counterexampleClaimLaw1) = 11 / 8 ∧
    (∫ x, x ∂counterexampleClaimLaw2) = 9 / 8 ∧
    tailTruncDist 1 counterexampleClaimLaw1 counterexampleClaimLaw2 = 0 ∧
    (∀ t : ℝ, counterexampleClaimLaw2.real (Set.Ioi t) ≤
      counterexampleClaimLaw1.real (Set.Ioi t)) ∧
    (∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4),
      1 / 4 ≤ counterexampleClaimLaw1.real (Set.Ioi t) -
        counterexampleClaimLaw2.real (Set.Ioi t)) ∧
    (∀ t ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2),
      1 / 8 ≤ counterexampleClaimLaw1.real (Set.Ioi t)) := by
  have hp1 : IsProbabilityMeasure counterexampleClaimLaw1 := by
    constructor
    simp only [counterexampleClaimLaw1, add_apply, smul_apply,
      Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hp2 : IsProbabilityMeasure counterexampleClaimLaw2 := by
    constructor
    simp only [counterexampleClaimLaw2, add_apply, smul_apply,
      Measure.restrict_apply_univ, Real.volume_Ioo, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let _ := hp1
  let _ := hp2
  have hn1 : NullSingletonClass counterexampleClaimLaw1 := by
    constructor; intro x
    simp [counterexampleClaimLaw1, Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null Set.inter_subset_left (measure_singleton x)]
  have hn2 : NullSingletonClass counterexampleClaimLaw2 := by
    constructor; intro x
    simp [counterexampleClaimLaw2, Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null Set.inter_subset_left (measure_singleton x)]
  have hs1 : counterexampleClaimLaw1 (Set.Iic 0) = 0 := by
    have h_e1 : Set.Iic (0 : ℝ) ∩ Set.Ioo (1 / 2) 1 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        have h1 : z ≤ 0 := hz.1
        have h2 : (1 / 2 : ℝ) < z := hz.2.1
        linarith
    have h_e2 : Set.Iic (0 : ℝ) ∩ Set.Ioo (1 : ℝ) 3 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        have h1 : z ≤ 0 := hz.1
        have h2 : (1 : ℝ) < z := hz.2.1
        linarith
    simp only [counterexampleClaimLaw1, add_apply, smul_apply,
      Measure.restrict_apply measurableSet_Iic, h_e1, h_e2, measure_empty, smul_zero, add_zero]
  have hs2 : counterexampleClaimLaw2 (Set.Iic 0) = 0 := by
    have h_e1 : Set.Iic (0 : ℝ) ∩ Set.Ioo (0 : ℝ) (1 / 2) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        have h1 : z ≤ 0 := hz.1
        have h2 : (0 : ℝ) < z := hz.2.1
        linarith
    have h_e2 : Set.Iic (0 : ℝ) ∩ Set.Ioo (1 : ℝ) 3 = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        have h1 : z ≤ 0 := hz.1
        have h2 : (1 : ℝ) < z := hz.2.1
        linarith
    simp only [counterexampleClaimLaw2, add_apply, smul_apply,
      Measure.restrict_apply measurableSet_Iic, h_e1, h_e2, measure_empty, smul_zero, add_zero]
  have hint_ioo : ∀ a b : ℝ, Integrable (fun x : ℝ ↦ |x|) (volume.restrict (Set.Ioo a b)) :=
    fun a b ↦ continuous_abs.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Set.Ioo_subset_Icc_self
  have hi1 : Integrable (fun x : ℝ ↦ |x|) counterexampleClaimLaw1 :=
    ((hint_ioo (1 / 2) 1).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hint_ioo 1 3).smul_measure ENNReal.ofReal_ne_top)
  have hi2 : Integrable (fun x : ℝ ↦ |x|) counterexampleClaimLaw2 :=
    ((hint_ioo 0 (1 / 2)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((hint_ioo 1 3).smul_measure ENNReal.ofReal_ne_top)
  have hint_id_ioo : ∀ a b : ℝ, Integrable (fun x : ℝ ↦ x) (volume.restrict (Set.Ioo a b)) :=
    fun a b ↦ continuous_id.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set
      Set.Ioo_subset_Icc_self
  have h_ioo_int : ∀ a b : ℝ, a ≤ b → ∫ x in Set.Ioo a b, x = (b ^ 2 - a ^ 2) / 2 :=
    fun a b hab ↦ by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab, integral_id]
  have hm1 : (∫ x, x ∂counterexampleClaimLaw1) = 11 / 8 := by
    rw [counterexampleClaimLaw1, integral_add_measure
        ((hint_id_ioo (1 / 2) 1).smul_measure ENNReal.ofReal_ne_top)
        ((hint_id_ioo 1 3).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      h_ioo_int (1 / 2) 1 (by norm_num), h_ioo_int 1 3 (by norm_num)]
    simp; norm_num
  have hm2 : (∫ x, x ∂counterexampleClaimLaw2) = 9 / 8 := by
    rw [counterexampleClaimLaw2, integral_add_measure
        ((hint_id_ioo 0 (1 / 2)).smul_measure ENNReal.ofReal_ne_top)
        ((hint_id_ioo 1 3).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      h_ioo_int 0 (1 / 2) (by norm_num), h_ioo_int 1 3 (by norm_num)]
    simp; norm_num
  have h_tail_formula : ∀ (a b t : ℝ), a < b →
      ((ENNReal.ofReal (1 : ℝ)) • volume.restrict (Set.Ioo a b) +
        (ENNReal.ofReal (1 / 4 : ℝ)) • volume.restrict (Set.Ioo (1 : ℝ) 3)).real (Set.Ioi t) =
      max 0 (b - max t a) + (1 / 4) * max 0 (3 - max t 1) := fun a b t _ ↦ by
    rw [measureReal_def, add_apply, smul_apply, smul_apply,
      Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
      Set.Ioi_inter_Ioo, Set.Ioi_inter_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      smul_eq_mul, smul_eq_mul, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
    simp only [max_def]
    split_ifs <;> linarith
  have hQ1 : tailTruncDist 1 counterexampleClaimLaw1 counterexampleClaimLaw2 = 0 := by
    rw [tailTruncDist_apply]
    refine (setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ (0 : ℝ)) fun t (ht : 1 < t) ↦
      ?_).trans (integral_zero _ _)
    change |counterexampleClaimLaw1.real (Set.Ioi t) -
      counterexampleClaimLaw2.real (Set.Ioi t)| = 0
    rw [counterexampleClaimLaw1, counterexampleClaimLaw2,
      h_tail_formula (1 / 2) 1 t (by norm_num), h_tail_formula 0 (1 / 2) t (by norm_num),
      max_eq_left (by linarith : (1 / 2 : ℝ) ≤ t), max_eq_left (by linarith : (0 : ℝ) ≤ t),
      max_eq_left (by linarith : 1 - t ≤ 0), max_eq_left (by linarith : 1 / 2 - t ≤ 0),
      sub_self, abs_zero]
  have h_dom : ∀ t : ℝ, counterexampleClaimLaw2.real (Set.Ioi t) ≤
      counterexampleClaimLaw1.real (Set.Ioi t) := fun t ↦ by
    rw [counterexampleClaimLaw1, counterexampleClaimLaw2,
      h_tail_formula (1 / 2) 1 t (by norm_num), h_tail_formula 0 (1 / 2) t (by norm_num)]
    have h_piece : max 0 (1 / 2 - max t 0) ≤ max 0 (1 - max t (1 / 2)) := by
      rcases le_or_gt t 0 with ht0 | ht0
      · rw [max_eq_right ht0, max_eq_right (by linarith : t ≤ 1 / 2)]; norm_num
      · rcases le_or_gt t (1 / 2) with hth | hth
        · rw [max_eq_left ht0.le, max_eq_right hth,
            max_eq_right (by linarith : 0 ≤ 1 / 2 - t)]; norm_num; linarith
        · rw [max_eq_left ht0.le, max_eq_left (by linarith : 1 / 2 - t ≤ 0)]
          exact le_max_left 0 _
    linarith
  have h_gap : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4),
      1 / 4 ≤ counterexampleClaimLaw1.real (Set.Ioi t) -
        counterexampleClaimLaw2.real (Set.Ioi t) := fun t ht ↦ by
    rw [counterexampleClaimLaw1, counterexampleClaimLaw2,
      h_tail_formula (1 / 2) 1 t (by norm_num), h_tail_formula 0 (1 / 2) t (by norm_num),
      max_eq_left ht.1.le, max_eq_left (by linarith [ht.1] : (0 : ℝ) ≤ t),
      max_eq_right (by linarith [ht.2] : 0 ≤ 1 - t),
      max_eq_left (by linarith [ht.1] : 1 / 2 - t ≤ 0)]
    linarith [ht.2]
  have h_tail_lb : ∀ t ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2),
      1 / 8 ≤ counterexampleClaimLaw1.real (Set.Ioi t) := fun t ht ↦ by
    rw [counterexampleClaimLaw1, h_tail_formula (1 / 2) 1 t (by norm_num),
      max_eq_left (by linarith [ht.1] : (1 : ℝ) ≤ t),
      max_eq_right (by linarith [ht.2] : 0 ≤ 3 - t)]
    have hnn : 0 ≤ max 0 (1 - max t (1 / 2)) := le_max_left 0 _
    linarith [ht.2]
  exact ⟨hp1, hp2, hn1, hn2, hs1, hs2, hi1, hi2, hm1, hm2, hQ1, h_dom, h_gap, h_tail_lb⟩

/-- **Genuine atomless counterexample to the unedited Theorem 2 formula at `y = 1`**: there exist
two classical Cramér–Lundberg risk models with identical arrival rate `lam = 1`, premium rate
`c = 2`, and atomless positive claim laws `μ₁, μ₂` satisfying the net-profit conditions
`claimLoadRatio 1 μ₁ 2 = 11 / 16 < 1` and `claimLoadRatio 1 μ₂ 2 = 9 / 16 < 1`, whose survival
tails are identical on `(1, ∞)` (`tailTruncDist 1 μ₁ μ₂ = 0`, so the unedited bound at `y = 1`
evaluates to `0`), yet `|deficitTail P₁ 1 1 2 N₁ X₁ - deficitTail P₂ 1 1 2 N₂ X₂| ≥ 1 / 512 > 0`
(and therefore `supDist > 0`). -/
theorem exists_counterexample_unedited_deficit_bound :
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂)
      (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (_ : IsProbabilityMeasure P₁)
      (_ : IsProbabilityMeasure P₂)
      (N₁ : ℝ → Ω₁ → ℕ) (T₁ : ℕ → Ω₁ → ℝ) (X₁ : ℕ → Ω₁ → ℝ)
      (N₂ : ℝ → Ω₂ → ℕ) (T₂ : ℕ → Ω₂ → ℝ) (X₂ : ℕ → Ω₂ → ℝ)
      (μ₁ μ₂ : Measure ℝ),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      NullSingletonClass μ₁ ∧ NullSingletonClass μ₂ ∧
      (∀ k, Measurable (T₁ k)) ∧ (∀ ω, T₁ 0 ω = 0) ∧
      iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁ ∧
      (∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure 1) P₁) ∧
      (∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t}) ∧
      (∀ i, Measurable (X₁ i)) ∧ iIndepFun X₁ P₁ ∧ (∀ i, HasLaw (X₁ i) μ₁ P₁) ∧
      IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁ ∧
      (∀ k, Measurable (T₂ k)) ∧ (∀ ω, T₂ 0 ω = 0) ∧
      iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂ ∧
      (∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure 1) P₂) ∧
      (∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t}) ∧
      (∀ i, Measurable (X₂ i)) ∧ iIndepFun X₂ P₂ ∧ (∀ i, HasLaw (X₂ i) μ₂ P₂) ∧
      IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂ ∧
      μ₁ (Set.Iic 0) = 0 ∧ μ₂ (Set.Iic 0) = 0 ∧
      Integrable (fun x : ℝ ↦ |x|) μ₁ ∧ Integrable (fun x : ℝ ↦ |x|) μ₂ ∧
      claimLoadRatio 1 μ₁ 2 < 1 ∧ claimLoadRatio 1 μ₂ 2 < 1 ∧
      (1 / (2 - 1 * ∫ x, x ∂μ₁)) *
        (1 * tailTruncDist 1 μ₁ μ₂ + |(1 : ℝ) - 1| * ∫ x, x ∂μ₂) = 0 ∧
      (1 / 512 : ℝ) ≤ |deficitTail P₁ 1 1 2 N₁ X₁ - deficitTail P₂ 1 1 2 N₂ X₂| ∧
      (1 / (2 - 1 * ∫ x, x ∂μ₁)) *
        (1 * tailTruncDist 1 μ₁ μ₂ + |(1 : ℝ) - 1| * ∫ x, x ∂μ₂) <
        supDist (fun u ↦ deficitTail P₁ u 1 2 N₁ X₁)
          (fun u ↦ deficitTail P₂ u 1 2 N₂ X₂) := by
  obtain ⟨hp1, hp2, hn1, hn2, hs1, hs2, hi1, hi2, hm1, hm2, hQ1, h_dom, h_gap, h_tail_lb⟩ :=
    counterexampleClaimLaw_props
  let _ := hp1
  let _ := hp2
  obtain ⟨Ω₁, mΩ₁, P₁, hP₁, N₁, T₁, X₁, hT₁_m, h0₁, hΔ₁_i, hΔ₁_l, hN₁, hX₁_m, hX₁_i, hX₁_l,
    hind₁⟩ := exists_canonical_cramerLundberg 1 one_pos counterexampleClaimLaw1
  obtain ⟨Ω₂, mΩ₂, P₂, hP₂, N₂, T₂, X₂, hT₂_m, h0₂, hΔ₂_i, hΔ₂_l, hN₂, hX₂_m, hX₂_i, hX₂_l,
    hind₂⟩ := exists_canonical_cramerLundberg 1 one_pos counterexampleClaimLaw2
  have hnet1 : claimLoadRatio 1 counterexampleClaimLaw1 2 < 1 := by
    rw [claimLoadRatio_apply, hm1]; norm_num
  have hnet2 : claimLoadRatio 1 counterexampleClaimLaw2 2 < 1 := by
    rw [claimLoadRatio_apply, hm2]; norm_num
  have h_unedited_zero :
      (1 / (2 - 1 * ∫ x, x ∂counterexampleClaimLaw1)) *
        (1 * tailTruncDist 1 counterexampleClaimLaw1 counterexampleClaimLaw2 +
          |(1 : ℝ) - 1| * ∫ x, x ∂counterexampleClaimLaw2) = 0 := by
    rw [hQ1, sub_self, abs_zero]; ring
  set ψ₁ := stepDeficitTail 1 counterexampleClaimLaw1 2 1
  set ψ₂ := stepDeficitTail 1 counterexampleClaimLaw2 2 1
  have hm_ψ₁ : Measurable ψ₁ := measurable_stepDeficitTail one_pos _ 2 1
  have hm_ψ₂ : Measurable ψ₂ := measurable_stepDeficitTail one_pos _ 2 1
  have hb_ψ₁ := stepDeficitTail_bounds one_pos counterexampleClaimLaw1 2 1
  have hb_ψ₂ := stepDeficitTail_bounds one_pos counterexampleClaimLaw2 2 1
  have h_ren₁ : ∀ u ≥ 0, ψ₁ u = (1 / 2 : ℝ) *
      ((∫ t in Set.Ioc 0 u, ψ₁ (u - t) * counterexampleClaimLaw1.real (Set.Ioi t)) +
        ∫ t in Set.Ioi (u + 1), counterexampleClaimLaw1.real (Set.Ioi t)) :=
    fun u hu ↦ stepDeficitTail_eq_renewal hs1 hi1 one_pos two_pos hnet1 hu zero_le_one
  have h_ren₂ : ∀ u ≥ 0, ψ₂ u = (1 / 2 : ℝ) *
      ((∫ t in Set.Ioc 0 u, ψ₂ (u - t) * counterexampleClaimLaw2.real (Set.Ioi t)) +
        ∫ t in Set.Ioi (u + 1), counterexampleClaimLaw2.real (Set.Ioi t)) :=
    fun u hu ↦ stepDeficitTail_eq_renewal hs2 hi2 one_pos two_pos hnet2 hu zero_le_one
  have ht₁_int : ∀ a : ℝ,
      IntegrableOn (fun s ↦ counterexampleClaimLaw1.real (Set.Ioi s)) (Set.Ioi a) :=
    fun a ↦ integrableOn_Ioi_measureReal_Ioi hi1 a
  have ht₂_int : ∀ a : ℝ,
      IntegrableOn (fun s ↦ counterexampleClaimLaw2.real (Set.Ioi s)) (Set.Ioi a) :=
    fun a ↦ integrableOn_Ioi_measureReal_Ioi hi2 a
  have hm_tail₁ : Measurable fun s : ℝ ↦ counterexampleClaimLaw1.real (Set.Ioi s) :=
    (Antitone.measurable (f := fun s : ℝ ↦ counterexampleClaimLaw1 (Set.Ioi s)) fun _ _ hab ↦
      measure_mono (Set.Ioi_subset_Ioi hab)).ennreal_toReal
  have hm_tail₂ : Measurable fun s : ℝ ↦ counterexampleClaimLaw2.real (Set.Ioi s) :=
    (Antitone.measurable (f := fun s : ℝ ↦ counterexampleClaimLaw2 (Set.Ioi s)) fun _ _ hab ↦
      measure_mono (Set.Ioi_subset_Ioi hab)).ennreal_toReal
  have hc_int₁ : ∀ u : ℝ,
      IntegrableOn (fun t ↦ ψ₁ (u - t) * counterexampleClaimLaw1.real (Set.Ioi t))
        (Set.Ioc 0 u) := fun u ↦
    ((ht₁_int 0).mono_set Set.Ioc_subset_Ioi_self).mono'
      (((hm_ψ₁.comp (measurable_const.sub measurable_id)).mul hm_tail₁).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hb_ψ₁ (u - t)).1 measureReal_nonneg)]
        exact mul_le_of_le_one_left measureReal_nonneg (hb_ψ₁ (u - t)).2)
  have hc_int₂ : ∀ u : ℝ,
      IntegrableOn (fun t ↦ ψ₂ (u - t) * counterexampleClaimLaw2.real (Set.Ioi t))
        (Set.Ioc 0 u) := fun u ↦
    ((ht₂_int 0).mono_set Set.Ioc_subset_Ioi_self).mono'
      (((hm_ψ₂.comp (measurable_const.sub measurable_id)).mul hm_tail₂).aestronglyMeasurable)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hb_ψ₂ (u - t)).1 measureReal_nonneg)]
        exact mul_le_of_le_one_left measureReal_nonneg (hb_ψ₂ (u - t)).2)
  have h_ψ₂_le_ψ₁ : ∀ u ≥ 0, ψ₂ u ≤ ψ₁ u := by
    let S : Set ℝ := (fun v : ℝ ↦ ψ₂ v - ψ₁ v) '' Set.Ici 0
    have hS_bdd : BddAbove S := by
      refine ⟨1, ?_⟩
      rintro _ ⟨v, _, rfl⟩
      linarith [(hb_ψ₂ v).2, (hb_ψ₁ v).1]
    set M := max 0 (sSup S)
    have hM_nn : 0 ≤ M := le_max_left 0 _
    have h_le_M : ∀ v ≥ 0, ψ₂ v - ψ₁ v ≤ M := fun v hv ↦
      (le_csSup hS_bdd ⟨v, hv, rfl⟩).trans (le_max_right 0 _)
    have h_step_M : ∀ u ≥ 0, ψ₂ u - ψ₁ u ≤ (9 / 16 : ℝ) * M := fun u hu ↦ by
      have h_tail_sub_nonpos : (∫ t in Set.Ioi (u + 1),
            counterexampleClaimLaw2.real (Set.Ioi t)) -
          (∫ t in Set.Ioi (u + 1), counterexampleClaimLaw1.real (Set.Ioi t)) ≤ 0 :=
        sub_nonpos.mpr (setIntegral_mono (ht₂_int (u + 1)) (ht₁_int (u + 1)) h_dom)
      have h_conv_sub_le : (∫ t in Set.Ioc 0 u,
            ψ₂ (u - t) * counterexampleClaimLaw2.real (Set.Ioi t)) -
          (∫ t in Set.Ioc 0 u, ψ₁ (u - t) * counterexampleClaimLaw1.real (Set.Ioi t)) ≤
          M * ∫ t in Set.Ioc 0 u, counterexampleClaimLaw2.real (Set.Ioi t) := by
        rw [← integral_sub (hc_int₂ u) (hc_int₁ u), ← integral_const_mul]
        exact setIntegral_mono_on ((hc_int₂ u).sub (hc_int₁ u))
          (((ht₂_int 0).mono_set Set.Ioc_subset_Ioi_self).const_mul M)
          measurableSet_Ioc fun t ht_mem ↦ by
            have h1 : ψ₁ (u - t) * counterexampleClaimLaw2.real (Set.Ioi t) ≤
                ψ₁ (u - t) * counterexampleClaimLaw1.real (Set.Ioi t) :=
              mul_le_mul_of_nonneg_left (h_dom t) (hb_ψ₁ (u - t)).1
            have h2 : (ψ₂ (u - t) - ψ₁ (u - t)) * counterexampleClaimLaw2.real (Set.Ioi t) ≤
                M * counterexampleClaimLaw2.real (Set.Ioi t) :=
              mul_le_mul_of_nonneg_right (h_le_M (u - t) (sub_nonneg.mpr ht_mem.2))
                measureReal_nonneg
            linarith
      have h_ioc_le_mean : (∫ t in Set.Ioc 0 u, counterexampleClaimLaw2.real (Set.Ioi t)) ≤
          9 / 8 := by
        calc (∫ t in Set.Ioc 0 u, counterexampleClaimLaw2.real (Set.Ioi t))
            ≤ ∫ t in Set.Ioi (0 : ℝ), counterexampleClaimLaw2.real (Set.Ioi t) :=
              setIntegral_mono_set (ht₂_int 0) (ae_of_all _ fun _ ↦ measureReal_nonneg)
                (Eventually.of_forall fun _ ht ↦ Set.Ioc_subset_Ioi_self ht)
          _ = 9 / 8 := by
              rw [setIntegral_Ioi_zero_measureReal_Ioi
                (measure_mono_null Set.Iio_subset_Iic_self hs2) hi2, hm2]
      rw [h_ren₂ u hu, h_ren₁ u hu]
      nlinarith
    have hsSup_le : sSup S ≤ (9 / 16 : ℝ) * M := by
      refine csSup_le ⟨ψ₂ 0 - ψ₁ 0, 0, le_rfl, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact h_step_M u hu
    have hM_zero : M ≤ 0 := by
      by_contra! hM_pos
      have hsSup_nn : 0 ≤ sSup S := by
        by_contra! h_neg
        have hM0 : M = 0 := max_eq_left h_neg.le
        exact absurd hM0.symm (ne_of_lt hM_pos)
      have hM_eq : M = sSup S := max_eq_right hsSup_nn
      linarith
    intro u hu
    linarith [h_le_M u hu]
  have h_ψ₁_lb : ∀ v ∈ Set.Icc (0 : ℝ) (1 / 2), 1 / 16 ≤ ψ₁ v := fun v hv ↦ by
    rw [h_ren₁ v hv.1]
    have h_conv_nn : 0 ≤ ∫ t in Set.Ioc 0 v,
        ψ₁ (v - t) * counterexampleClaimLaw1.real (Set.Ioi t) :=
      setIntegral_nonneg measurableSet_Ioc fun t _ ↦ mul_nonneg (hb_ψ₁ _).1 measureReal_nonneg
    have h_tail_ge : (1 / 8 : ℝ) ≤ ∫ t in Set.Ioi (v + 1),
        counterexampleClaimLaw1.real (Set.Ioi t) := by
      have h_sub : Set.Ioo (3 / 2 : ℝ) (5 / 2) ⊆ Set.Ioi (v + 1) :=
        fun t ht ↦ show v + 1 < t by linarith [hv.2, ht.1]
      calc (1 / 8 : ℝ)
          = ∫ _ in Set.Ioo (3 / 2 : ℝ) (5 / 2), (1 / 8 : ℝ) := by
              rw [setIntegral_const, measureReal_def, Real.volume_Ioo]; norm_num
        _ ≤ ∫ t in Set.Ioo (3 / 2 : ℝ) (5 / 2), counterexampleClaimLaw1.real (Set.Ioi t) :=
              setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
                ((ht₁_int (v + 1)).mono_set h_sub) measurableSet_Ioo h_tail_lb
        _ ≤ ∫ t in Set.Ioi (v + 1), counterexampleClaimLaw1.real (Set.Ioi t) :=
              setIntegral_mono_set (ht₁_int (v + 1)) (ae_of_all _ fun _ ↦ measureReal_nonneg)
                (Eventually.of_forall fun _ ht ↦ h_sub ht)
    linarith
  have h_diff_1 : 1 / 512 ≤ ψ₁ 1 - ψ₂ 1 := by
    rw [h_ren₁ 1 zero_le_one, h_ren₂ 1 zero_le_one]
    have h_tail_eq : (∫ t in Set.Ioi ((1 : ℝ) + 1), counterexampleClaimLaw1.real (Set.Ioi t)) =
        ∫ t in Set.Ioi ((1 : ℝ) + 1), counterexampleClaimLaw2.real (Set.Ioi t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 + 1 < t) ↦ ?_
      have he1 : Set.Ioi t ∩ Set.Ioo (1 / 2 : ℝ) 1 = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          have h1 : t < z := hz.1
          have h2 : z < 1 := hz.2.2
          linarith
      have he2 : Set.Ioi t ∩ Set.Ioo (0 : ℝ) (1 / 2) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
          have h1 : t < z := hz.1
          have h2 : z < 1 / 2 := hz.2.2
          linarith
      simp only [counterexampleClaimLaw1, counterexampleClaimLaw2, measureReal_def, add_apply,
        smul_apply, Measure.restrict_apply measurableSet_Ioi, he1, he2, measure_empty, smul_zero,
        zero_add]
    have h_conv_lb : 1 / 256 ≤
        (∫ t in Set.Ioc (0 : ℝ) 1, ψ₁ (1 - t) * counterexampleClaimLaw1.real (Set.Ioi t)) -
          ∫ t in Set.Ioc (0 : ℝ) 1, ψ₂ (1 - t) * counterexampleClaimLaw2.real (Set.Ioi t) := by
      rw [← integral_sub (hc_int₁ 1) (hc_int₂ 1)]
      have hf_nn : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          0 ≤ ψ₁ (1 - t) * counterexampleClaimLaw1.real (Set.Ioi t) -
            ψ₂ (1 - t) * counterexampleClaimLaw2.real (Set.Ioi t) := fun t ht ↦ by
        have h1 : ψ₂ (1 - t) * counterexampleClaimLaw2.real (Set.Ioi t) ≤
            ψ₁ (1 - t) * counterexampleClaimLaw2.real (Set.Ioi t) :=
          mul_le_mul_of_nonneg_right (h_ψ₂_le_ψ₁ (1 - t) (sub_nonneg.mpr ht.2)) measureReal_nonneg
        have h2 : ψ₁ (1 - t) * counterexampleClaimLaw2.real (Set.Ioi t) ≤
            ψ₁ (1 - t) * counterexampleClaimLaw1.real (Set.Ioi t) :=
          mul_le_mul_of_nonneg_left (h_dom t) (hb_ψ₁ (1 - t)).1
        linarith
      have h_sub_ivl : Set.Ioo (1 / 2 : ℝ) (3 / 4) ⊆ Set.Ioc 0 1 :=
        fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      calc (1 / 256 : ℝ)
          = ∫ _ in Set.Ioo (1 / 2 : ℝ) (3 / 4), (1 / 64 : ℝ) := by
              rw [setIntegral_const, measureReal_def, Real.volume_Ioo]; norm_num
        _ ≤ ∫ t in Set.Ioo (1 / 2 : ℝ) (3 / 4),
              (ψ₁ (1 - t) * counterexampleClaimLaw1.real (Set.Ioi t) -
                ψ₂ (1 - t) * counterexampleClaimLaw2.real (Set.Ioi t)) :=
              setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
                (((hc_int₁ 1).sub (hc_int₂ 1)).mono_set h_sub_ivl)
                measurableSet_Ioo fun t ht ↦ by
                  have h_p1 : 1 / 16 ≤ ψ₁ (1 - t) :=
                    h_ψ₁_lb (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
                  have h_g : 1 / 4 ≤ counterexampleClaimLaw1.real (Set.Ioi t) -
                      counterexampleClaimLaw2.real (Set.Ioi t) := h_gap t ht
                  have h_p2 : ψ₂ (1 - t) ≤ ψ₁ (1 - t) :=
                    h_ψ₂_le_ψ₁ (1 - t) (by linarith [ht.2])
                  have h_t2_nn : 0 ≤ counterexampleClaimLaw2.real (Set.Ioi t) := measureReal_nonneg
                  nlinarith
        _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
              (ψ₁ (1 - t) * counterexampleClaimLaw1.real (Set.Ioi t) -
                ψ₂ (1 - t) * counterexampleClaimLaw2.real (Set.Ioi t)) :=
              setIntegral_mono_set ((hc_int₁ 1).sub (hc_int₂ 1))
                (ae_restrict_mem measurableSet_Ioc |>.mono hf_nn)
                (Eventually.of_forall fun _ ht ↦ h_sub_ivl ht)
    rw [h_tail_eq]
    linarith
  have hb₁_eq : ∀ u, deficitTail P₁ u 1 2 N₁ X₁ = ψ₁ u := fun u ↦
    deficitTail_eq_stepDeficitTail u 1 2 one_pos hT₁_m h0₁ hΔ₁_i hΔ₁_l hN₁ hX₁_m hX₁_i hX₁_l
      hind₁ (by norm_num)
  have hb₂_eq : ∀ u, deficitTail P₂ u 1 2 N₂ X₂ = ψ₂ u := fun u ↦
    deficitTail_eq_stepDeficitTail u 1 2 one_pos hT₂_m h0₂ hΔ₂_i hΔ₂_l hN₂ hX₂_m hX₂_i hX₂_l
      hind₂ (by norm_num)
  have h_abs_1 : (1 / 512 : ℝ) ≤ |deficitTail P₁ 1 1 2 N₁ X₁ - deficitTail P₂ 1 1 2 N₂ X₂| := by
    rw [hb₁_eq 1, hb₂_eq 1, abs_of_nonneg (by linarith)]
    exact h_diff_1
  have h_sup_gt : (1 / (2 - 1 * ∫ x, x ∂counterexampleClaimLaw1)) *
        (1 * tailTruncDist 1 counterexampleClaimLaw1 counterexampleClaimLaw2 +
          |(1 : ℝ) - 1| * ∫ x, x ∂counterexampleClaimLaw2) <
      supDist (fun u ↦ deficitTail P₁ u 1 2 N₁ X₁)
        (fun u ↦ deficitTail P₂ u 1 2 N₂ X₂) := by
    rw [h_unedited_zero]
    have h_bdd : BddAbove
        ((fun v : ℝ ↦ |deficitTail P₁ v 1 2 N₁ X₁ - deficitTail P₂ v 1 2 N₂ X₂|) '' Set.Ici 0) :=
      bddAbove_abs_sub_of_unitInterval
        (fun u _ ↦ by rw [hb₁_eq u]; exact hb_ψ₁ u)
        (fun u _ ↦ by rw [hb₂_eq u]; exact hb_ψ₂ u)
    have h_le_sup := abs_sub_le_supDist (u := 1) zero_le_one h_bdd
    linarith
  exact ⟨Ω₁, Ω₂, mΩ₁, mΩ₂, P₁, P₂, hP₁, hP₂, N₁, T₁, X₁, N₂, T₂, X₂,
    counterexampleClaimLaw1, counterexampleClaimLaw2, hp1, hp2, hn1, hn2,
    hT₁_m, h0₁, hΔ₁_i, hΔ₁_l, hN₁, hX₁_m, hX₁_i, hX₁_l, hind₁,
    hT₂_m, h0₂, hΔ₂_i, hΔ₂_l, hN₂, hX₂_m, hX₂_i, hX₂_l, hind₂,
    hs1, hs2, hi1, hi2, hnet1, hnet2, h_unedited_zero, h_abs_1, h_sup_gt⟩

/-! ### Section 6: Benchmark Distributions (`Erlang(3, 3)`, `Exp(1)`, Hyperexponential) -/

/-- The `Erlang(3, 3)` claim distribution (`gammaMeasure 3 3`) with unit mean. -/
def erlang33Law : Measure ℝ :=
  gammaMeasure 3 3

/-- Unfolding of `erlang33Law`. -/
theorem erlang33Law_def : erlang33Law = gammaMeasure 3 3 := (rfl)

/-- `erlang33Law` is a probability measure. -/
scoped instance isProbabilityMeasure_erlang33Law : IsProbabilityMeasure erlang33Law :=
  isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

/-- `erlang33Law` has zero mass on `(-∞, 0]`. -/
theorem erlang33Law_Iic_zero : erlang33Law (Set.Iic 0) = 0 := by
  rw [← measureReal_eq_zero_iff, erlang33Law_def,
    TauCeti.Probability.measureReal_Iic_gammaMeasure (by norm_num) (by norm_num) 0, mul_zero,
    TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]

/-- Closed-form survival tail `(erlang33Law).real (Set.Ioi t) = e^{-3t}(1 + 3t + \frac{9}{2}t^2)`
for `0 ≤ t` (and `1` for `t < 0`). -/
theorem measureReal_Ioi_erlang33Law (t : ℝ) :
    erlang33Law.real (Set.Ioi t) =
      if 0 ≤ t then Real.exp (-(3 * t)) * (1 + 3 * t + (9 / 2 : ℝ) * t ^ 2) else 1 := by
  rw [erlang33Law_def, TauCeti.Probability.measureReal_Ioi_gammaMeasure (by norm_num) (by norm_num)]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht]
    have h3t : 0 ≤ 3 * t := by linarith
    have h_reg := TauCeti.regularizedGamma_natCast (n := 3) (by decide) h3t
    norm_num [Finset.sum_range_succ, Nat.factorial] at h_reg
    rw [h_reg]
    ring
  · rw [ite_eq_right ht,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ (by linarith : 3 * t ≤ 0), sub_zero]

/-- Integrability of `x ↦ |x|` under `erlang33Law`. -/
theorem integrable_abs_erlang33Law : Integrable (fun x : ℝ ↦ |x|) erlang33Law := by
  have h_id : Integrable (fun x : ℝ ↦ x) (gammaMeasure 3 3) := by
    simpa using (TauCeti.Probability.integrable_rpow_gammaMeasure_iff
      (a := 3) (r := 3) (by norm_num) (by norm_num) 1).mpr (by norm_num)
  exact h_id.norm

/-- Mean `∫ x, x ∂erlang33Law = 1`. -/
@[simp]
theorem integral_id_erlang33Law : (∫ x, x ∂erlang33Law) = 1 := by
  rw [erlang33Law_def, TauCeti.Probability.integral_id_gammaMeasure (by norm_num) (by norm_num)]
  norm_num

/-- Two-component hyperexponential claim law with survival tail
`\frac{1}{2} e^{-5t/4} + \frac{1}{2} e^{-5t/6}` for `t ≥ 0` and unit mean. -/
def hyperexpDeficitLaw : Measure ℝ :=
  (ENNReal.ofReal (1 / 2 : ℝ)) • expMeasure (5 / 4 : ℝ) +
    (ENNReal.ofReal (1 / 2 : ℝ)) • expMeasure (5 / 6 : ℝ)

/-- Unfolding of `hyperexpDeficitLaw`. -/
theorem hyperexpDeficitLaw_def :
    hyperexpDeficitLaw =
      (ENNReal.ofReal (1 / 2 : ℝ)) • expMeasure (5 / 4 : ℝ) +
        (ENNReal.ofReal (1 / 2 : ℝ)) • expMeasure (5 / 6 : ℝ) := (rfl)

/-- `hyperexpDeficitLaw` is a probability measure. -/
scoped instance isProbabilityMeasure_hyperexpDeficitLaw :
    IsProbabilityMeasure hyperexpDeficitLaw := by
  let _ : IsProbabilityMeasure (expMeasure (5 / 4 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (5 / 6 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  constructor
  simp only [hyperexpDeficitLaw_def, add_apply, smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `hyperexpDeficitLaw` assigns zero mass to `(-∞, 0]`. -/
theorem hyperexpDeficitLaw_Iic_zero : hyperexpDeficitLaw (Set.Iic 0) = 0 := by
  let _ : IsProbabilityMeasure (expMeasure (5 / 4 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (5 / 6 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have h_iic : ∀ {r : ℝ}, 0 < r → expMeasure r (Set.Iic 0) = 0 := fun {r} hr ↦ by
    let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    rw [← measureReal_eq_zero_iff, ← cdf_eq_real, cdf_expMeasure_eq hr 0,
      ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, sub_self]
  simp [hyperexpDeficitLaw_def, h_iic (by norm_num : (0 : ℝ) < 5 / 4),
    h_iic (by norm_num : (0 : ℝ) < 5 / 6)]

/-- Closed-form survival tail
`hyperexpDeficitLaw.real (Set.Ioi t) = \frac{1}{2} e^{-5t/4} + \frac{1}{2} e^{-5t/6}` for `0 ≤ t`
(and `1` for `t < 0`). -/
theorem measureReal_Ioi_hyperexpDeficitLaw (t : ℝ) :
    hyperexpDeficitLaw.real (Set.Ioi t) =
      if 0 ≤ t then (1 / 2 : ℝ) * Real.exp (-(5 / 4 * t)) +
        (1 / 2 : ℝ) * Real.exp (-(5 / 6 * t))
      else 1 := by
  let _ : IsProbabilityMeasure (expMeasure (5 / 4 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (5 / 6 : ℝ)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  rw [hyperexpDeficitLaw_def, measureReal_def, add_apply, smul_apply,
    smul_apply, TauCeti.Probability.measure_Ioi_expMeasure (by norm_num),
    TauCeti.Probability.measure_Ioi_expMeasure (by norm_num), smul_eq_mul, smul_eq_mul]
  by_cases ht : 0 ≤ t
  · rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
  · rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- Integrability of `x ↦ |x|` under `hyperexpDeficitLaw`. -/
theorem integrable_abs_hyperexpDeficitLaw : Integrable (fun x : ℝ ↦ |x|) hyperexpDeficitLaw := by
  have hi : ∀ {r : ℝ}, 0 < r → Integrable (fun x : ℝ ↦ |x|) (expMeasure r) := fun {r} hr ↦ by
    have h1 : Integrable (fun x : ℝ ↦ x ^ (1 : ℕ)) (gammaMeasure 1 r) := by
      simpa using (TauCeti.Probability.integrable_rpow_gammaMeasure_iff
        (a := 1) (r := r) one_pos hr 1).mpr (by norm_num)
    simpa [expMeasure] using h1.norm
  exact ((hi (by norm_num : (0 : ℝ) < 5 / 4)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((hi (by norm_num : (0 : ℝ) < 5 / 6)).smul_measure ENNReal.ofReal_ne_top)

/-- Mean `∫ x, x ∂hyperexpDeficitLaw = 1`. -/
@[simp]
theorem integral_id_hyperexpDeficitLaw : (∫ x, x ∂hyperexpDeficitLaw) = 1 := by
  have hi : ∀ {r : ℝ}, 0 < r → Integrable (fun x : ℝ ↦ x) (expMeasure r) := fun {r} hr ↦ by
    simpa [expMeasure] using (TauCeti.Probability.integrable_rpow_gammaMeasure_iff
      (a := 1) (r := r) one_pos hr 1).mpr (by norm_num)
  have hm : ∀ {r : ℝ}, 0 < r → (∫ x, x ∂expMeasure r) = 1 / r := fun {r} hr ↦ by
    change (∫ x, x ∂gammaMeasure 1 r) = 1 / r
    exact TauCeti.Probability.integral_id_gammaMeasure one_pos hr
  rw [hyperexpDeficitLaw_def, integral_add_measure
      ((hi (by norm_num)).smul_measure ENNReal.ofReal_ne_top)
      ((hi (by norm_num)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    hm (by norm_num : (0 : ℝ) < 5 / 4), hm (by norm_num : (0 : ℝ) < 5 / 6)]
  simp; norm_num

/-- **Pointwise and uniform continuity bounds for the three unit-mean benchmark models**
(`erlang33Law`, `expMeasure 1`, `hyperexpDeficitLaw`) at common arrival rate `lam > 0` and relative
security loading `θ > 0` (`c = (1 + θ) * lam`), covering Remark 2 (uniformity in initial surplus
`u ≥ 0` implies every pointwise bound `|deficitTail P₁ u y c N₁ X₁ - deficitTail P₂ u y c N₂ X₂|`)
with prefactor `1 / θ`. -/
theorem deficitTail_unitMean_benchmark_bound {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {N₁ : ℝ → Ω₁ → ℕ} {T₁ : ℕ → Ω₁ → ℝ} {X₁ : ℕ → Ω₁ → ℝ}
    {N₂ : ℝ → Ω₂ → ℕ} {T₂ : ℕ → Ω₂ → ℝ} {X₂ : ℕ → Ω₂ → ℝ}
    {lam θ u y : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hlam : 0 < lam) (hθ : 0 < θ)
    (hT₁_meas : ∀ k, Measurable (T₁ k)) (h0₁ : ∀ ω, T₁ 0 ω = 0)
    (hΔ₁_indep : iIndepFun (fun k ω ↦ T₁ (k + 1) ω - T₁ k ω) P₁)
    (hΔ₁_law : ∀ k, HasLaw (fun ω ↦ T₁ (k + 1) ω - T₁ k ω) (expMeasure lam) P₁)
    (hN₁ : ∀ t ω, N₁ t ω = sSup {k : ℕ | T₁ k ω ≤ t})
    (hX₁_meas : ∀ i, Measurable (X₁ i)) (hX₁_indep : iIndepFun X₁ P₁)
    (hX₁_law : ∀ i, HasLaw (X₁ i) μ₁ P₁)
    (h_indep₁ : IndepFun (fun ω k ↦ T₁ (k + 1) ω - T₁ k ω) (fun ω i ↦ X₁ i ω) P₁)
    (hT₂_meas : ∀ k, Measurable (T₂ k)) (h0₂ : ∀ ω, T₂ 0 ω = 0)
    (hΔ₂_indep : iIndepFun (fun k ω ↦ T₂ (k + 1) ω - T₂ k ω) P₂)
    (hΔ₂_law : ∀ k, HasLaw (fun ω ↦ T₂ (k + 1) ω - T₂ k ω) (expMeasure lam) P₂)
    (hN₂ : ∀ t ω, N₂ t ω = sSup {k : ℕ | T₂ k ω ≤ t})
    (hX₂_meas : ∀ i, Measurable (X₂ i)) (hX₂_indep : iIndepFun X₂ P₂)
    (hX₂_law : ∀ i, HasLaw (X₂ i) μ₂ P₂)
    (h_indep₂ : IndepFun (fun ω k ↦ T₂ (k + 1) ω - T₂ k ω) (fun ω i ↦ X₂ i ω) P₂)
    (h_supp₁ : μ₁ (Set.Iic 0) = 0) (h_supp₂ : μ₂ (Set.Iic 0) = 0)
    (h_int₁ : Integrable (fun s : ℝ ↦ |s|) μ₁) (h_int₂ : Integrable (fun s : ℝ ↦ |s|) μ₂)
    (h_mean₁ : ∫ s, s ∂μ₁ = 1) (h_mean₂ : ∫ s, s ∂μ₂ = 1)
    (hu : 0 ≤ u) (hy : 0 ≤ y) :
    let c := (1 + θ) * lam
    |deficitTail P₁ u y c N₁ X₁ - deficitTail P₂ u y c N₂ X₂| ≤
        supDist (fun v ↦ deficitTail P₁ v y c N₁ X₁) (fun v ↦ deficitTail P₂ v y c N₂ X₂) ∧
      supDist (fun v ↦ deficitTail P₁ v y c N₁ X₁) (fun v ↦ deficitTail P₂ v y c N₂ X₂) ≤
        (1 / θ) * tailTruncDist 0 μ₁ μ₂ := by
  intro c
  have hc : 0 < c := mul_pos (by linarith) hlam
  have h_net₁ : claimLoadRatio lam μ₁ c < 1 := by
    rw [claimLoadRatio_apply, h_mean₁, mul_one, div_lt_one hc]
    dsimp [c]; nlinarith
  have h_net₂ : claimLoadRatio lam μ₂ c < 1 := by
    rw [claimLoadRatio_apply, h_mean₂, mul_one, div_lt_one hc]
    dsimp [c]; nlinarith
  let _ : IsProbabilityMeasure μ₁ := (hX₁_law 0).isProbabilityMeasure_iff.mp inferInstance
  let _ : IsProbabilityMeasure μ₂ := (hX₂_law 0).isProbabilityMeasure_iff.mp inferInstance
  have h_bdd : BddAbove
      ((fun v : ℝ ↦ |deficitTail P₁ v y c N₁ X₁ - deficitTail P₂ v y c N₂ X₂|) '' Set.Ici 0) :=
    bddAbove_abs_sub_of_unitInterval
      (fun v _ ↦ by
        have hb := deficitTail_bounds v y c hlam hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁ hX₁_meas hc.le
        rw [strictRuinProb_apply] at hb
        exact ⟨hb.1, hb.2.trans measureReal_le_one⟩)
      (fun v _ ↦ by
        have hb := deficitTail_bounds v y c hlam hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂ hX₂_meas hc.le
        rw [strictRuinProb_apply] at hb
        exact ⟨hb.1, hb.2.trans measureReal_le_one⟩)
  refine ⟨abs_sub_le_supDist hu h_bdd, ?_⟩
  have h_main := supDist_deficitTail_le hlam hT₁_meas h0₁ hΔ₁_indep hΔ₁_law hN₁ hX₁_meas
    hX₁_indep hX₁_law h_indep₁ hlam hT₂_meas h0₂ hΔ₂_indep hΔ₂_law hN₂ hX₂_meas hX₂_indep hX₂_law
    h_indep₂ h_supp₁ h_supp₂ h_int₁ h_int₂ hc h_net₁ h_net₂ hy
  have h_rhs_eq : (1 / (c - lam * ∫ s, s ∂μ₁)) *
      (lam * tailTruncDist 0 μ₁ μ₂ + |lam - lam| * ∫ s, s ∂μ₂) =
      (1 / θ) * tailTruncDist 0 μ₁ μ₂ := by
    rw [h_mean₁, sub_self, abs_zero, zero_mul, add_zero]
    dsimp [c]
    field_simp [hθ.ne', hlam.ne']
    ring
  rwa [h_rhs_eq] at h_main

/-- Closed-form evaluation of `tailTruncDist y erlang33Law (expMeasure 1)` for `y ≥ 2`: on
`[2, ∞)`, `e^{-3t}(1 + 3t + \frac{9}{2}t^2) ≤ e^{-t}` pointwise, so
`\mathcal{Q}_y(\mathrm{Erlang}(3, 3), \mathrm{Exp}(1)) = e^{-y} - e^{-3y}(1 + 2y + \frac{3}{2}y^2)`
(in particular at `y = 2`, `\mathcal{Q}_2 = e^{-2} - 11 e^{-6} ≈ 0.1081`, vs the printed entry
`0.1905` in Table 2(a)). -/
theorem tailTruncDist_erlang33Law_expMeasure_of_two_le {y : ℝ} (hy : 2 ≤ y) :
    tailTruncDist y erlang33Law (expMeasure 1) =
      Real.exp (-y) - Real.exp (-(3 * y)) * (1 + 2 * y + (3 / 2 : ℝ) * y ^ 2) := by
  have hy0 : 0 ≤ y := by linarith
  have h_dom_t : ∀ t ≥ (2 : ℝ),
      Real.exp (-(3 * t)) * (1 + 3 * t + (9 / 2 : ℝ) * t ^ 2) ≤ Real.exp (-t) := fun t ht ↦ by
    have h_poly_le : 1 + 3 * t + (9 / 2 : ℝ) * t ^ 2 ≤ Real.exp (2 * t) := by
      have h_sum := Real.sum_le_exp_of_nonneg (x := 2 * t) (by linarith) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h_sum
      have ht3 : (0 : ℝ) ≤ (t - 2) * (16 * t ^ 2 + 5 * t + 10) := by nlinarith
      have ht4 : 0 ≤ t ^ 4 := by positivity
      nlinarith
    calc Real.exp (-(3 * t)) * (1 + 3 * t + (9 / 2 : ℝ) * t ^ 2)
        ≤ Real.exp (-(3 * t)) * Real.exp (2 * t) :=
          mul_le_mul_of_nonneg_left h_poly_le (Real.exp_pos _).le
      _ = Real.exp (-t) := by rw [← Real.exp_add]; congr 1; ring
  have h_congr : EqOn (fun t : ℝ ↦ |erlang33Law.real (Set.Ioi t) - (expMeasure 1).real (Set.Ioi t)|)
      (fun t ↦ Real.exp (-t) - Real.exp (-(3 * t)) * (1 + 3 * t + (9 / 2 : ℝ) * t ^ 2))
      (Set.Ioi y) := fun t (ht : y < t) ↦ by
    have ht0 : 0 ≤ t := by linarith
    dsimp only
    rw [measureReal_Ioi_erlang33Law t, TauCeti.Probability.measureReal_Ioi_expMeasure one_pos t,
      ite_eq_left ht0, ite_eq_left ht0, one_mul, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (h_dom_t t (by linarith)))]
  rw [tailTruncDist_apply, setIntegral_congr_fun measurableSet_Ioi h_congr]
  let F : ℝ → ℝ := fun t ↦
    Real.exp (-(3 * t)) * (1 + 2 * t + (3 / 2 : ℝ) * t ^ 2) - Real.exp (-t)
  have hF_deriv : ∀ t ∈ Set.Ici y,
      HasDerivAt F (Real.exp (-t) - Real.exp (-(3 * t)) * (1 + 3 * t + (9 / 2 : ℝ) * t ^ 2)) t :=
    fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(3 * s)))
          ((-3 : ℝ) * Real.exp (-(3 * t))) t := by
        simpa [mul_comm] using (((hasDerivAt_id t).const_mul 3).neg).exp
      have hd2 : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s + (3 / 2 : ℝ) * s ^ 2)
          (2 + 3 * t) t := by
        have h_lin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) 2 t := by
          simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
        have h_quad : HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s ^ 2) ((3 / 2 : ℝ) * (2 * t ^ 1)) t :=
          (hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ)
        convert h_lin.add h_quad using 1; ring
      have hd3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      convert (hd1.mul hd2).sub hd3 using 1
      ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have h_e1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h_p0 : Tendsto (fun t : ℝ ↦ Real.exp (-(3 * t))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 3 (by norm_num))
    have h_p1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-(3 * t))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 3 (by norm_num))
    have h_p2 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.exp (-(3 * t))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 3 (by norm_num))
    have h_comb : Tendsto (fun t : ℝ ↦
        Real.exp (-(3 * t)) + 2 * (t * Real.exp (-(3 * t))) +
          (3 / 2 : ℝ) * (t ^ 2 * Real.exp (-(3 * t))) - Real.exp (-t)) atTop (𝓝 0) := by
      have h01 := h_p0.add (h_p1.const_mul 2)
      have h012 := h01.add (h_p2.const_mul (3 / 2 : ℝ))
      simpa using h012.sub h_e1
    exact h_comb.congr fun t ↦ by dsimp [F]; ring
  have h_int_rhs : IntegrableOn
      (fun t ↦ Real.exp (-t) - Real.exp (-(3 * t)) * (1 + 3 * t + (9 / 2 : ℝ) * t ^ 2))
      (Set.Ioi y) := by
    have hi_exp1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi y) := by
      simpa [neg_mul] using integrableOn_exp_mul_Ioi (a := -1) (by norm_num) y
    have hi_erlang : IntegrableOn (fun t : ℝ ↦ erlang33Law.real (Set.Ioi t)) (Set.Ioi y) :=
      integrableOn_Ioi_measureReal_Ioi integrable_abs_erlang33Law y
    have hi_erlang' : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-(3 * t)) * (1 + 3 * t + (9 / 2 : ℝ) * t ^ 2)) (Set.Ioi y) :=
      hi_erlang.congr_fun (fun t (ht : y < t) ↦ by
        dsimp only; rw [measureReal_Ioi_erlang33Law t, ite_eq_left (by linarith)]) measurableSet_Ioi
    exact hi_exp1.sub hi_erlang'
  have h_ftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv h_int_rhs hF_tendsto
  rw [h_ftc]
  dsimp [F]
  ring

end Papers.arxiv_2511_12218

end
