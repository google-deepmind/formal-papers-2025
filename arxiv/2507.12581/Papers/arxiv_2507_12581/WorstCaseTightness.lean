module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juraj Bodik, Yaxuan Huang, Bin Yu,
   "Cross-World Assumption and Refining Prediction Intervals for Individual Treatment Effects",
   arXiv:2507.12581 (v2), https://arxiv.org/abs/2507.12581. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12581.WorstCaseCorr

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Worst-Case Correlation Counterexamples, Tightness, and Ultra-Tightness

Counterexamples for Theorem 4 Conditions 4 and 5, tightness constructions under
$\rho = -1$, and Example 1 (`example_for_ultra_tighness`) from Appendix B of Bodik, Huang,
and Yu (`arXiv:2507.12581v2`):
* `theorem_sum_bullet4_counterexample`, `theorem_sum_bullet5_counterexample`: counterexamples to the
  un-repaired Conditions 4 and 5 of Theorem 4 (`sections/Theorem_sum.tex:33-38, 68-88`).
* `theorem_sum_tightness_all_conditions`, `theorem_sum_tightness_three_point`: simultaneous
  4-condition tightness and the 3-stratum $X \in \{-1, 0, 1\}$ tightness construction
  (`sections/Appendix_B_theory.tex:34-37`, `sections/Theorem_sum.tex:90-118`).
* `ultraTightMeasure`, `ultraTightMeasure_def`, `example_for_ultra_tightness_repaired`,
  `example_for_ultra_tightness_literal_typo`: Example 1 (`sections/counterexamples.tex:1-18`).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2507_12581

/-! ### 1. Shared Discrete-Product Disintegration and Unit-Interval Uniform Helpers -/

section ProductAndUniformHelpers

private lemma eq_of_ae_of_singleton_ne_zero {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → β} (hae : f =ᵐ[μ] g) {a : α} (ha : μ {a} ≠ 0) : f a = g a := by
  by_contra hne; exact ha (measure_mono_null
    (fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact hne) (ae_iff.mp hae))

private lemma condDistrib_prod_discrete {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ] (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure β) [IsProbabilityMeasure ν] {g : α × β → γ} (hg : Measurable g) {a : α}
    (ha : μ {a} ≠ 0) : condDistrib g Prod.fst (μ.prod ν) a = ν.map (fun b ↦ g (a, b)) := by
  let κ : Kernel α γ := (Kernel.deterministic id measurable_id ×ₖ Kernel.const α ν).map g
  have hκ : ∀ x : α, κ x = ν.map (fun b ↦ g (x, b)) := fun x ↦ by
    dsimp only [κ]
    rw [Kernel.map_apply _ hg, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply]
    have hdir : (Measure.dirac x).prod ν = ν.map (Prod.mk x) := Measure.ext fun s hs ↦ by
      rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
        Measure.map_apply measurable_prodMk_left hs]
    dsimp only [id_eq]; rw [hdir, Measure.map_map hg measurable_prodMk_left]; rfl
  have hfst : (μ.prod ν).map Prod.fst = μ := by simp [Measure.map_fst_prod]
  have hcomp : (μ.prod ν).map (fun ω ↦ (ω.1, g ω)) = (μ.prod ν).map Prod.fst ⊗ₘ κ := by
    rw [hfst]; refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply (measurable_fst.prodMk hg) hs, Measure.compProd_apply hs,
      Measure.prod_apply ((measurable_fst.prodMk hg) hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [hκ x, Measure.map_apply (f := fun b ↦ g (x, b)) (hg.comp measurable_prodMk_left)
      (measurable_prodMk_left hs)]; rfl
  have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable hg.aemeasurable
    hcomp
  rw [hfst] at hae; exact (eq_of_ae_of_singleton_ne_zero hae ha).trans (hκ a)

private lemma pearsonCorr_map_neg_scale {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} {c₀ c₁ : ℝ} (hf : Measurable f) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (hvar : 0 < Var[f; ν]) :
    pearsonCorr Prod.fst Prod.snd (ν.map (fun ω ↦ (-c₀ * f ω, c₁ * f ω))) = -1 := by
  have hmp : Measurable (fun ω ↦ (-c₀ * f ω, c₁ * f ω)) :=
    (measurable_const.mul hf).prodMk (measurable_const.mul hf)
  have hflp := memLp_two_of_variance_ne_zero hf.aestronglyMeasurable hvar.ne'
  have hfst : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 (ν.map (fun ω ↦ (-c₀ * f ω, c₁ * f ω))) :=
    (memLp_map_measure_iff measurable_fst.aestronglyMeasurable hmp.aemeasurable).mpr
      (hflp.const_mul (-c₀))
  have hsnd : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 (ν.map (fun ω ↦ (-c₀ * f ω, c₁ * f ω))) :=
    (memLp_map_measure_iff measurable_snd.aestronglyMeasurable hmp.aemeasurable).mpr
      (hflp.const_mul c₁)
  have hvfst : 0 < Var[(Prod.fst : ℝ × ℝ → ℝ); ν.map (fun ω ↦ (-c₀ * f ω, c₁ * f ω))] := by
    rw [variance_map measurable_fst.aemeasurable hmp.aemeasurable]
    change 0 < Var[fun ω ↦ -c₀ * f ω; ν]; rw [variance_const_mul, neg_sq]; positivity
  have hvsnd : 0 < Var[(Prod.snd : ℝ × ℝ → ℝ); ν.map (fun ω ↦ (-c₀ * f ω, c₁ * f ω))] := by
    rw [variance_map measurable_snd.aemeasurable hmp.aemeasurable]
    change 0 < Var[fun ω ↦ c₁ * f ω; ν]; rw [variance_const_mul]; positivity
  refine (pearsonCorr_eq_neg_one_iff hfst hsnd hvfst hvsnd).mpr
    ⟨-(c₁ / c₀), neg_lt_zero.mpr (div_pos hc₁ hc₀), 0, ?_⟩
  refine (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun measurable_snd
    ((measurable_fst.const_mul _).add_const 0))).mpr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; have := hc₀.ne'; field_simp; ring

private def threeDiracMeasure {α : Type*} [MeasurableSpace α] (w₁ w₂ w₃ : ℝ) (a₁ a₂ a₃ : α) :
    Measure α :=
  ENNReal.ofReal w₁ • Measure.dirac a₁ + ENNReal.ofReal w₂ • Measure.dirac a₂ +
    ENNReal.ofReal w₃ • Measure.dirac a₃

private lemma isProb_threeDirac {α : Type*} [MeasurableSpace α] (w₁ w₂ w₃ : ℝ) (a₁ a₂ a₃ : α)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    IsProbabilityMeasure (threeDiracMeasure w₁ w₂ w₃ a₁ a₂ a₃) := by
  refine ⟨?_⟩
  simp only [threeDiracMeasure, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hw₁ hw₂, ← ENNReal.ofReal_add (add_nonneg hw₁ hw₂) hw₃, hsum,
    ENNReal.ofReal_one]

private lemma threeDirac_prod_real {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (w₁ w₂ w₃ : ℝ) (a₁ a₂ a₃ : α) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (ν : Measure β) [IsProbabilityMeasure ν] (E : Set (α × β)) (hE : MeasurableSet E) :
    ((threeDiracMeasure w₁ w₂ w₃ a₁ a₂ a₃).prod ν).real E =
      w₁ * ν.real (Prod.mk a₁ ⁻¹' E) + w₂ * ν.real (Prod.mk a₂ ⁻¹' E) +
        w₃ * ν.real (Prod.mk a₃ ⁻¹' E) := by
  have : IsFiniteMeasure (threeDiracMeasure w₁ w₂ w₃ a₁ a₂ a₃) := by
    refine ⟨?_⟩; simp only [threeDiracMeasure, add_apply, smul_apply, smul_eq_mul]; finiteness
  rw [measureReal_def, Measure.prod_apply hE]
  have hm := measurable_measure_prodMk_left (ν := ν) hE
  simp only [threeDiracMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm, smul_eq_mul]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂,
    ENNReal.toReal_ofReal hw₃]; rfl

private def unitUniform : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private instance instIsProbabilityMeasureUnitUniform : IsProbabilityMeasure unitUniform := by
  refine ⟨?_⟩; rw [unitUniform, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num

private lemma unitUniform_real_le (t : ℝ) :
    unitUniform.real {u | u ≤ t} = max 0 (min 1 t) := by
  rw [unitUniform, measureReal_def, Measure.restrict_apply' measurableSet_Icc]
  have heq : {u : ℝ | u ≤ t} ∩ Set.Icc 0 1 = Set.Icc 0 (min 1 t) := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Icc, le_min_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩⟩
  rw [heq, Real.volume_Icc, sub_zero]
  rcases le_total 0 (min 1 t) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

private lemma unitUniform_real_ge_of_mem {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    unitUniform.real {u | t ≤ u} = 1 - t := by
  rw [unitUniform, measureReal_def, Measure.restrict_apply' measurableSet_Icc]
  have heq : {u : ℝ | t ≤ u} ∩ Set.Icc 0 1 = Set.Icc t 1 := by
    ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Icc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht0.trans h1, h2⟩⟩
  rw [heq, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1)]

private lemma quantile_unitUniform {q : ℝ} (hq : q ∈ Set.Ioo 0 1) :
    unitUniform.quantile q = q := by
  have hle_iff : ∀ x : ℝ, unitUniform.quantile q ≤ x ↔ q ≤ x := fun x ↦ by
    rw [Measure.quantile_le_iff unitUniform hq.1 hq.2, cdf_eq_real]
    change q ≤ unitUniform.real {u | u ≤ x} ↔ q ≤ x; rw [unitUniform_real_le]
    refine ⟨fun h ↦ ?_, fun h ↦ le_max_of_le_right (le_min hq.2.le h)⟩
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [min_eq_right (by linarith), max_eq_left hx0] at h; linarith [hq.1]
    · rcases le_or_gt x 1 with hx1 | hx1
      · rwa [min_eq_right hx1, max_eq_right hx0.le] at h
      · linarith [hq.2]
  exact le_antisymm ((hle_iff q).mpr le_rfl) ((hle_iff _).mp le_rfl)

private lemma memLp_id_unitUniform : MemLp (id : ℝ → ℝ) 2 unitUniform := by
  refine MemLp.of_bound aemeasurable_id.aestronglyMeasurable 1 ?_
  rw [unitUniform, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun u ⟨hu0, hu1⟩ ↦ by
    rw [Real.norm_eq_abs, id_eq, abs_of_nonneg hu0]; exact hu1

private lemma nonempty_inter_pos_real {s : Set ℝ} {p : ℝ → Prop}
    (hs : 0 < unitUniform.real s) (hp : ∀ᵐ u ∂unitUniform, p u) :
    (s ∩ {u | p u}).Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsub : s ⊆ {u | ¬p u} := fun u hu hpu ↦ Set.eq_empty_iff_forall_notMem.mp hemp u ⟨hu, hpu⟩
  have h0 : unitUniform.real s = 0 := by
    rw [measureReal_def, measure_mono_null hsub (ae_iff.mp hp), ENNReal.toReal_zero]
  linarith

private lemma variance_id_unitUniform_pos : 0 < Var[(id : ℝ → ℝ); unitUniform] := by
  refine (variance_nonneg id unitUniform).lt_of_ne' fun h0 ↦ ?_
  have hae := ae_eq_integral_of_variance_eq_zero memLp_id_unitUniform h0
  obtain ⟨u₁, hu₁, hc₁⟩ := nonempty_inter_pos_real
    (s := {u | u ≤ 1 / 4}) (by rw [unitUniform_real_le]; norm_num) hae
  obtain ⟨u₂, hu₂, hc₂⟩ := nonempty_inter_pos_real (s := {u | 3 / 4 ≤ u})
    (by rw [unitUniform_real_ge_of_mem (by norm_num) (by norm_num)]; norm_num) hae
  change u₁ ≤ 1 / 4 at hu₁; change u₁ = _ at hc₁
  change 3 / 4 ≤ u₂ at hu₂; change u₂ = _ at hc₂; linarith

private lemma fairBool_prod_real (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (E : Set (Bool × ℝ)) (hE : MeasurableSet E) :
    (fairBoolMeasure.prod ν).real E =
      (ν.real (Prod.mk false ⁻¹' E) + ν.real (Prod.mk true ⁻¹' E)) / 2 := by
  rw [show fairBoolMeasure = threeDiracMeasure (1 / 2) (1 / 2) 0 false true true by
    rw [fairBoolMeasure_def, threeDiracMeasure]; ext s _
    simp only [add_apply, smul_apply, smul_eq_mul, ENNReal.ofReal_zero, zero_mul, add_zero]
    rw [show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat], mul_add],
    threeDirac_prod_real (1 / 2) (1 / 2) 0 false true true
      (by norm_num) (by norm_num) le_rfl ν E hE]; ring

private lemma map_real_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} (f : α → β) (hf : Measurable f) (s : Set β) (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs, ← measureReal_def]

private lemma fairBool_real_eq (s : Set Bool) [DecidablePred (· ∈ s)] :
    fairBoolMeasure.real s =
      ((if false ∈ s then (1 : ℝ) else 0) + (if true ∈ s then 1 else 0)) / 2 := by
  rw [measureReal_def, fairBoolMeasure_def, smul_apply, add_apply,
    Measure.dirac_apply' _ .of_discrete, Measure.dirac_apply' _ .of_discrete]
  simp only [smul_eq_mul, Set.indicator_apply, Pi.one_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; split_ifs <;> norm_num

private lemma naiveITEInterval_Icc {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) :
    naiveITEInterval (Set.Icc a₀ b₀) (Set.Icc a₁ b₁) = Set.Icc (a₁ - b₀) (b₁ - a₀) := by
  have h1 := cwInterval_neg_one_eq_naiveITEInterval (μHat₀ := (a₀ + b₀) / 2)
    (μHat₁ := (a₁ + b₁) / 2) (l₀ := (b₀ - a₀) / 2) (u₀ := (b₀ - a₀) / 2)
    (l₁ := (b₁ - a₁) / 2) (u₁ := (b₁ - a₁) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have h2 := cwInterval_neg_one_eq (μHat₀ := (a₀ + b₀) / 2) (μHat₁ := (a₁ + b₁) / 2)
    (l₀ := (b₀ - a₀) / 2) (u₀ := (b₀ - a₀) / 2) (l₁ := (b₁ - a₁) / 2) (u₁ := (b₁ - a₁) / 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show Set.Icc a₀ b₀ =
      Set.Icc ((a₀ + b₀) / 2 - (b₀ - a₀) / 2) ((a₀ + b₀) / 2 + (b₀ - a₀) / 2) by congr 1 <;> ring,
    show Set.Icc a₁ b₁ =
      Set.Icc ((a₁ + b₁) / 2 - (b₁ - a₁) / 2) ((a₁ + b₁) / 2 + (b₁ - a₁) / 2) by congr 1 <;> ring,
    ← h1, h2]
  congr 1 <;> ring

end ProductAndUniformHelpers

/-! ### 2. Counterexamples for Theorem 4 Conditions 4 and 5 -/

section TheoremSumCounterexamples

/-- **Counterexample to un-repaired Theorem 4, Bullet 4 (`sections/Appendix_B_theory.tex:28-32`,
`sections/Theorem_sum.tex:33-37, 68-77`)**: on `Bool × ℝ` with `fairBoolMeasure.prod unitUniform`,
`crossWorldCorr = -1` everywhere, centered Uniform conditional laws (affine/convex quantiles on
`[81 / 100, 1)`), `μHat₀ = μHat₁ = 0`, `l₀, u₁ > 0`, and exact `9 / 10` marginal validity, yet
`b false = 100 ≠ 1 / 100 = b true` and `cwUpper (-1)` has coverage `8199 / 10100 < 9 / 10`. -/
theorem theorem_sum_bullet4_counterexample :
    ∃ (P : Measure (Bool × ℝ)) (_ : IsProbabilityMeasure P)
      (X : Bool × ℝ → Bool) (Y₀ Y₁ : Bool × ℝ → ℝ) (μHat₀ μHat₁ l₀ u₁ : Bool → ℝ),
      Measurable X ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ (∀ b, 0 < l₀ b ∧ 0 < u₁ b) ∧
      (∀ b, crossWorldCorr P X Y₀ Y₁ b = -1) ∧
      (∀ b, 81 / 100 ≤ (condDistrib Y₀ X P b).real {y | μHat₀ b - l₀ b ≤ y} ∧
        81 / 100 ≤ (condDistrib Y₁ X P b).real {y | y ≤ μHat₁ b + u₁ b}) ∧
      (∀ b, ConvexOn ℝ (Set.Ico (81 / 100) 1) (condDistrib (-Y₀) X P b).quantile ∧
        ConvexOn ℝ (Set.Ico (81 / 100) 1) (condDistrib Y₁ X P b).quantile) ∧
      P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} = 9 / 10 ∧
      P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} = 9 / 10 ∧
      √Var[(id : ℝ → ℝ); condDistrib Y₁ X P false] /
        √Var[(id : ℝ → ℝ); condDistrib Y₀ X P false] = 100 ∧
      √Var[(id : ℝ → ℝ); condDistrib Y₁ X P true] /
        √Var[(id : ℝ → ℝ); condDistrib Y₀ X P true] = 1 / 100 ∧
      P.real {ω | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} = 8199 / 10100 ∧
      (8199 / 10100 : ℝ) < 9 / 10 := by
  let P : Measure (Bool × ℝ) := fairBoolMeasure.prod unitUniform
  let s₀ : Bool → ℝ := fun b ↦ if b then 100 else 1
  let s₁ : Bool → ℝ := fun b ↦ if b then 1 else 100
  let X : Bool × ℝ → Bool := Prod.fst
  let Y₀ : Bool × ℝ → ℝ := fun ω ↦ -s₀ ω.1 * (ω.2 - 1 / 2)
  let Y₁ : Bool × ℝ → ℝ := fun ω ↦ s₁ ω.1 * (ω.2 - 1 / 2)
  let zf : Bool → ℝ := fun _ ↦ 0
  let l₀ : Bool → ℝ := fun b ↦ if b then 31 else 49 / 100
  let u₁ : Bool → ℝ := fun b ↦ if b then 49 / 100 else 31
  have hfb_ne : ∀ b : Bool, fairBoolMeasure {b} ≠ 0 := fun b ↦ by
    rw [fairBoolMeasure_def]; cases b <;> simp
  have hY₀_m : Measurable Y₀ :=
    ((measurable_of_countable s₀).neg.comp measurable_fst).mul (measurable_snd.sub_const _)
  have hY₁_m : Measurable Y₁ :=
    ((measurable_of_countable s₁).comp measurable_fst).mul (measurable_snd.sub_const _)
  have hs₀_pos : ∀ b, 0 < s₀ b := fun b ↦ by cases b <;> norm_num [s₀]
  have hs₁_pos : ∀ b, 0 < s₁ b := fun b ↦ by cases b <;> norm_num [s₁]
  have hcd_Y₀ : ∀ b, condDistrib Y₀ X P b = unitUniform.map (fun u ↦ -s₀ b * (u - 1 / 2)) :=
    fun b ↦ condDistrib_prod_discrete fairBoolMeasure unitUniform hY₀_m (hfb_ne b)
  have hcd_negY₀ : ∀ b, condDistrib (-Y₀) X P b = unitUniform.map (fun u ↦ s₀ b * (u - 1 / 2)) :=
    fun b ↦ by
      convert condDistrib_prod_discrete fairBoolMeasure unitUniform hY₀_m.neg (hfb_ne b) using 2
      ext u; dsimp only [Pi.neg_apply, Y₀]; ring
  have hcd_Y₁ : ∀ b, condDistrib Y₁ X P b = unitUniform.map (fun u ↦ s₁ b * (u - 1 / 2)) :=
    fun b ↦ condDistrib_prod_discrete fairBoolMeasure unitUniform hY₁_m (hfb_ne b)
  have hsd_ratio : ∀ b : Bool, √Var[(id : ℝ → ℝ); condDistrib Y₁ X P b] /
      √Var[(id : ℝ → ℝ); condDistrib Y₀ X P b] = |s₁ b| / |(-s₀ b)| := fun b ↦ by
    have hvar_scale : ∀ c : ℝ, Var[(id : ℝ → ℝ); unitUniform.map (fun u ↦ c * (u - 1 / 2))] =
        c ^ 2 * Var[(id : ℝ → ℝ); unitUniform] := fun c ↦ by
      have hm : Measurable (fun u : ℝ ↦ c * (u - 1 / 2)) :=
        measurable_const.mul (measurable_id.sub_const _)
      rw [variance_map aemeasurable_id hm.aemeasurable]
      have hc : ((id : ℝ → ℝ) ∘ fun u : ℝ ↦ c * (u - 1 / 2)) =
          fun u ↦ c * id u + (-c / 2) := by ext u; dsimp only [Function.comp_apply, id_eq]; ring
      rw [hc, variance_add_const (memLp_id_unitUniform.const_mul c).aestronglyMeasurable,
        variance_const_mul]
    rw [hcd_Y₁ b, hcd_Y₀ b, hvar_scale, hvar_scale, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
      mul_div_mul_right _ _ (Real.sqrt_pos.mpr variance_id_unitUniform_pos).ne']
  have hconv_scale : ∀ (c : ℝ), 0 < c →
      ConvexOn ℝ (Set.Ico (81 / 100) 1) (unitUniform.map (fun u ↦ c * (u - 1 / 2))).quantile := by
    intro c hc
    have hq_eq : EqOn (unitUniform.map (fun u ↦ c * (u - 1 / 2))).quantile
        (fun q ↦ -c / 2 + c * q) (Set.Ico (81 / 100) 1) := fun q hq ↦ by
      have hq' : q ∈ Set.Ioo 0 1 := ⟨by linarith [hq.1], hq.2⟩
      have hae : (fun u : ℝ ↦ c * (u - 1 / 2)) =ᵐ[unitUniform] fun u ↦ -c / 2 + c * id u :=
        Filter.Eventually.of_forall fun u ↦ by dsimp only [id_eq]; ring
      rw [quantile_map_affine_pos aemeasurable_id hc hae hq', Measure.map_id,
        quantile_unitUniform hq']
    exact (((convexOn_const (-c / 2) (convex_Ico _ _)).add
      ((convexOn_id (convex_Ico _ _)).smul hc.le))).congr fun q hq ↦ (hq_eq hq).symm
  have hpre₀ : ∀ b : Bool, (Prod.mk b ⁻¹' {ω : Bool × ℝ | zf (X ω) - l₀ (X ω) ≤ Y₀ ω}) =
      {u | u ≤ if b then 81 / 100 else 99 / 100} := fun b ↦ by
    ext u; cases b <;> (simp only [X, Y₀, s₀, zf, l₀, Bool.false_eq_true, ↓reduceIte,
      Set.mem_preimage, Set.mem_ofPred]; constructor <;> intro h <;> linarith)
  have hpre₁ : ∀ b : Bool, (Prod.mk b ⁻¹' {ω : Bool × ℝ | Y₁ ω ≤ zf (X ω) + u₁ (X ω)}) =
      {u | u ≤ if b then 99 / 100 else 81 / 100} := fun b ↦ by
    ext u; cases b <;> (simp only [X, Y₁, s₁, zf, u₁, Bool.false_eq_true, ↓reduceIte,
      Set.mem_preimage, Set.mem_ofPred]; constructor <;> intro h <;> linarith)
  refine ⟨P, inferInstance, X, Y₀, Y₁, zf, zf, l₀, u₁, measurable_fst, hY₀_m, hY₁_m,
    fun b ↦ by cases b <;> norm_num [l₀, u₁], fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_,
    ?_, ?_, by rw [hsd_ratio]; norm_num [s₀, s₁], by rw [hsd_ratio]; norm_num [s₀, s₁],
    ?_, by norm_num⟩
  · rw [crossWorldCorr_apply,
      condDistrib_prod_discrete fairBoolMeasure unitUniform (hY₀_m.prodMk hY₁_m) (hfb_ne b)]
    have hv_sub : 0 < Var[fun u : ℝ ↦ u - 1 / 2; unitUniform] := by
      rw [show (fun u : ℝ ↦ u - 1 / 2) = fun u ↦ id u + (-1 / 2) by
        ext u; dsimp only [id_eq]; ring,
        variance_add_const memLp_id_unitUniform.aestronglyMeasurable]
      exact variance_id_unitUniform_pos
    exact pearsonCorr_map_neg_scale (measurable_id.sub_const _) (hs₀_pos b) (hs₁_pos b) hv_sub
  · rw [hcd_Y₀ b, hcd_Y₁ b,
      map_real_apply (fun u ↦ -s₀ b * (u - 1 / 2))
        (measurable_const.mul (measurable_id.sub_const _)) {y | zf b - l₀ b ≤ y} measurableSet_Ici,
      map_real_apply (fun u ↦ s₁ b * (u - 1 / 2))
        (measurable_const.mul (measurable_id.sub_const _)) {y | y ≤ zf b + u₁ b} measurableSet_Iic]
    change 81 / 100 ≤ unitUniform.real (Prod.mk b ⁻¹' {ω | zf (X ω) - l₀ (X ω) ≤ Y₀ ω}) ∧
      81 / 100 ≤ unitUniform.real (Prod.mk b ⁻¹' {ω | Y₁ ω ≤ zf (X ω) + u₁ (X ω)})
    rw [hpre₀ b, hpre₁ b, unitUniform_real_le, unitUniform_real_le]; cases b <;> norm_num
  · rw [hcd_negY₀ b, hcd_Y₁ b]
    exact ⟨hconv_scale (s₀ b) (hs₀_pos b), hconv_scale (s₁ b) (hs₁_pos b)⟩
  · rw [fairBool_prod_real unitUniform {ω | zf (X ω) - l₀ (X ω) ≤ Y₀ ω}
      (measurableSet_le ((measurable_of_countable fun b ↦ zf b - l₀ b).comp measurable_fst) hY₀_m),
      hpre₀ false, hpre₀ true, unitUniform_real_le, unitUniform_real_le]; norm_num
  · rw [fairBool_prod_real unitUniform {ω | Y₁ ω ≤ zf (X ω) + u₁ (X ω)}
      (measurableSet_le hY₁_m ((measurable_of_countable fun b ↦ zf b + u₁ b).comp measurable_fst)),
      hpre₁ false, hpre₁ true, unitUniform_real_le, unitUniform_real_le]; norm_num
  · have hcweq : ∀ b : Bool, cwUpper (-1) (zf b - zf b) (l₀ b) (u₁ b) = 3149 / 100 := fun b ↦ by
      rw [cwUpper_eq, corrAdjEuclidDist_neg_one (by cases b <;> norm_num [l₀, u₁])]
      cases b <;> norm_num [zf, l₀, u₁]
    simp_rw [hcweq]
    rw [fairBool_prod_real unitUniform {ω | Y₁ ω - Y₀ ω ≤ 3149 / 100}
      (measurableSet_le (hY₁_m.sub hY₀_m) measurable_const)]
    have hpre : ∀ b : Bool, (Prod.mk b ⁻¹' {ω : Bool × ℝ | Y₁ ω - Y₀ ω ≤ 3149 / 100}) =
        {u | u ≤ 8199 / 10100} := fun b ↦ by
      ext u; cases b <;> (simp only [Y₀, Y₁, s₀, s₁, Bool.false_eq_true, ↓reduceIte,
        Set.mem_preimage, Set.mem_ofPred]; constructor <;> intro h <;> linarith)
    rw [hpre false, hpre true, unitUniform_real_le]; norm_num

/-- **Counterexample to un-repaired Theorem 4, Bullet 5 (`sections/Theorem_sum.tex:38, 79-88`)**:
on a 3-stratum finite probability space `Fin 3 × Bool`, `crossWorldCorr = 1` and conditional
standard-deviation ratio `b_x = 1` hold everywhere, `l₀ = u₁ = 1 > 0`, and both separate bounds
achieve exact marginal `9 / 10` validity, yet `cwUpper (-1)` has marginal coverage
`4 / 5 < 9 / 10`. -/
theorem theorem_sum_bullet5_counterexample :
    ∃ (P : Measure (Fin 3 × Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 3 × Bool → Fin 3) (Y₀ Y₁ : Fin 3 × Bool → ℝ) (μHat₀ μHat₁ l₀ u₁ : Fin 3 → ℝ),
      Measurable X ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ (∀ i, 0 < l₀ i ∧ 0 < u₁ i) ∧
      (∀ i, crossWorldCorr P X Y₀ Y₁ i = 1) ∧
      (∀ i, √Var[(id : ℝ → ℝ); condDistrib Y₁ X P i] /
        √Var[(id : ℝ → ℝ); condDistrib Y₀ X P i] = 1) ∧
      P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} = 9 / 10 ∧
      P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} = 9 / 10 ∧
      P.real {ω | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} = 4 / 5 ∧
      (4 / 5 : ℝ) < 9 / 10 := by
  classical
  let μ₃ : Measure (Fin 3) := threeDiracMeasure (4 / 5) (1 / 10) (1 / 10) 0 1 2
  have hprob₃ : IsProbabilityMeasure μ₃ :=
    isProb_threeDirac (4 / 5) (1 / 10) (1 / 10) 0 1 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let P : Measure (Fin 3 × Bool) := μ₃.prod fairBoolMeasure
  let X : Fin 3 × Bool → Fin 3 := Prod.fst
  let Y₀ : Fin 3 × Bool → ℝ := fun ω ↦ rademacherBool ω.2
  let Y₁ : Fin 3 × Bool → ℝ := fun ω ↦ rademacherBool ω.2
  let μHat₀ : Fin 3 → ℝ := ![(-1 : ℝ), 3, 0]
  let μHat₁ : Fin 3 → ℝ := ![(1 : ℝ), 0, -3]
  let onf : Fin 3 → ℝ := fun _ ↦ 1
  have hμ₃_ne : ∀ i : Fin 3, μ₃ {i} ≠ 0 := fun i ↦ by fin_cases i <;> simp [μ₃, threeDiracMeasure]
  have hY_m : Measurable Y₀ := (measurable_of_countable rademacherBool).comp measurable_snd
  have hP_real : ∀ E : Set (Fin 3 × Bool), P.real E =
      4 / 5 * fairBoolMeasure.real (Prod.mk 0 ⁻¹' E) +
        1 / 10 * fairBoolMeasure.real (Prod.mk 1 ⁻¹' E) +
        1 / 10 * fairBoolMeasure.real (Prod.mk 2 ⁻¹' E) := fun E ↦
    threeDirac_prod_real (4 / 5) (1 / 10) (1 / 10) 0 1 2 (by norm_num) (by norm_num)
      (by norm_num) fairBoolMeasure E .of_discrete
  have hcwu : ∀ i : Fin 3, cwUpper (-1) (μHat₁ i - μHat₀ i) (onf i) (onf i) =
      μHat₁ i - μHat₀ i + 2 := fun i ↦ by
    dsimp only [onf]
    rw [cwUpper_eq, corrAdjEuclidDist_neg_one (by norm_num : (0 : ℝ) ≤ 1 + 1)]; ring
  refine ⟨P, inferInstance, X, Y₀, Y₁, μHat₀, μHat₁, onf, onf, measurable_fst, hY_m, hY_m,
    fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_, by norm_num⟩
  · rw [crossWorldCorr_eq_one_iff,
      condDistrib_prod_discrete μ₃ fairBoolMeasure (hY_m.prodMk hY_m) (hμ₃_ne i)]
    have hmp : Measurable (fun b : Bool ↦ (rademacherBool b, rademacherBool b)) :=
      measurable_of_countable _
    refine ⟨?_, 0, 1, zero_lt_one, ?_⟩
    · rw [variance_map measurable_fst.aemeasurable hmp.aemeasurable]
      simpa only [Function.comp_def, variance_rademacherBool] using variance_rademacherBool_pos
    · exact (ae_map_iff hmp.aemeasurable (measurableSet_eq_fun measurable_snd
        ((measurable_fst.const_mul 1).const_add 0))).mpr
        (Filter.Eventually.of_forall fun b ↦ by dsimp only; ring)
  · change √Var[id; condDistrib Y₀ X P i] / √Var[id; condDistrib Y₀ X P i] = 1
    rw [condDistrib_prod_discrete μ₃ fairBoolMeasure hY_m (hμ₃_ne i),
      variance_map aemeasurable_id (measurable_of_countable _).aemeasurable]
    have hv : Var[(id : ℝ → ℝ) ∘ rademacherBool; fairBoolMeasure] = 1 := variance_rademacherBool
    rw [hv, Real.sqrt_one, div_one]
  · rw [hP_real, fairBool_real_eq, fairBool_real_eq, fairBool_real_eq]
    simp only [Set.mem_preimage, Set.mem_ofPred, X, Y₀, μHat₀, onf, rademacherBool_false,
      rademacherBool_true]; norm_num
  · rw [hP_real, fairBool_real_eq, fairBool_real_eq, fairBool_real_eq]
    simp only [Set.mem_preimage, Set.mem_ofPred, X, Y₁, μHat₁, onf, rademacherBool_false,
      rademacherBool_true]; norm_num
  · simp_rw [hcwu]; rw [hP_real, fairBool_real_eq, fairBool_real_eq, fairBool_real_eq]
    simp only [Set.mem_preimage, Set.mem_ofPred, X, Y₀, Y₁, μHat₀, μHat₁]; norm_num

end TheoremSumCounterexamples

/-! ### 3. Tightness of $CW(-1)$ and Example 1 (`example_for_ultra_tighness`) -/

section TightnessAndUltraTightness

/-- **Simultaneous 4-Condition Tightness of Theorem 4 (`sections/Appendix_B_theory.tex:34-37`,
`sections/Theorem_sum.tex:40-43`)**: there exists a probability model with `crossWorldCorr = -1`
everywhere, constant conditional std-dev ratio `b = 1`, and Conditions 1 (`95 / 100 ≥ 9 / 10`),
2 (equal conditional coverages), 3 (`95 / 100` marginal validity), and 4 (convex quantile tails on
`[95 / 100, 1)`) all holding simultaneously, yet subtracting any `ε > 0` gives coverage `0`. -/
theorem theorem_sum_tightness_all_conditions :
    ∃ (P : Measure (Unit × ℝ)) (_ : IsProbabilityMeasure P)
      (X : Unit × ℝ → Unit) (Y₀ Y₁ : Unit × ℝ → ℝ) (μHat₀ μHat₁ l₀ u₁ : Unit → ℝ),
      Measurable X ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ (∀ x, 0 ≤ l₀ x ∧ 0 ≤ u₁ x) ∧
      (∀ x, crossWorldCorr P X Y₀ Y₁ x = -1) ∧
      (∀ x, √Var[(id : ℝ → ℝ); condDistrib Y₁ X P x] /
        √Var[(id : ℝ → ℝ); condDistrib Y₀ X P x] = 1) ∧
      (∀ x, (condDistrib Y₀ X P x).real {y | μHat₀ x - l₀ x ≤ y} = 95 / 100 ∧
        (condDistrib Y₁ X P x).real {y | y ≤ μHat₁ x + u₁ x} = 95 / 100) ∧
      P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} = 95 / 100 ∧
      P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} = 95 / 100 ∧
      (∀ x, ConvexOn ℝ (Set.Ico (95 / 100) 1) (condDistrib (-Y₀) X P x).quantile ∧
        ConvexOn ℝ (Set.Ico (95 / 100) 1) (condDistrib Y₀ X P x).quantile ∧
        ConvexOn ℝ (Set.Ico (95 / 100) 1) (condDistrib Y₁ X P x).quantile) ∧
      (∀ ε > 0, P.real {ω | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω)) - ε} = 0) := by
  let P : Measure (Unit × ℝ) := (Measure.dirac ()).prod unitUniform
  let Z : ℝ → ℝ := fun u ↦ max 0 (20 * (u - 19 / 20))
  let X : Unit × ℝ → Unit := Prod.fst
  let Y₀ : Unit × ℝ → ℝ := fun ω ↦ -Z ω.2
  let Y₁ : Unit × ℝ → ℝ := fun ω ↦ Z ω.2
  let zf : Unit → ℝ := fun _ ↦ 0
  have hZ_m : Measurable Z :=
    measurable_const.max (measurable_const.mul (measurable_id.sub_const _))
  have hY₀_m : Measurable Y₀ := hZ_m.neg.comp measurable_snd
  have hY₁_m : Measurable Y₁ := hZ_m.comp measurable_snd
  have hdir_ne : ∀ x : Unit, (Measure.dirac () : Measure Unit) {x} ≠ 0 := fun x ↦ by cases x; simp
  have hZ_lp : MemLp Z 2 unitUniform := MemLp.of_bound hZ_m.aestronglyMeasurable 1 <|
    (ae_restrict_iff' measurableSet_Icc).mpr <| Filter.Eventually.of_forall fun u ⟨_, hu1⟩ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (by linarith)
  have hZ_var : 0 < Var[Z; unitUniform] := by
    refine (variance_nonneg Z unitUniform).lt_of_ne' fun h0 ↦ ?_
    have hae := ae_eq_integral_of_variance_eq_zero hZ_lp h0
    obtain ⟨u₁, hu₁, hc₁⟩ := nonempty_inter_pos_real (s := {u | u ≤ 19 / 20})
      (by rw [unitUniform_real_le]; norm_num) hae
    obtain ⟨u₂, hu₂, hc₂⟩ := nonempty_inter_pos_real (s := {u | 39 / 40 ≤ u})
      (by rw [unitUniform_real_ge_of_mem (by norm_num) (by norm_num)]; norm_num) hae
    change u₁ ≤ 19 / 20 at hu₁; change Z u₁ = _ at hc₁
    change 39 / 40 ≤ u₂ at hu₂; change Z u₂ = _ at hc₂
    linarith [max_eq_left (by linarith : 20 * (u₁ - 19 / 20) ≤ 0),
      le_max_of_le_right (b := (0 : ℝ)) (by linarith : 1 / 2 ≤ 20 * (u₂ - 19 / 20))]
  have hcd_Y₀ : ∀ x, condDistrib Y₀ X P x = unitUniform.map (-Z) :=
    fun x ↦ condDistrib_prod_discrete _ unitUniform hY₀_m (hdir_ne x)
  have hcd_negY₀ : ∀ x, condDistrib (-Y₀) X P x = unitUniform.map Z := fun x ↦ by
    convert condDistrib_prod_discrete (Measure.dirac ()) unitUniform hY₀_m.neg (hdir_ne x) using 2
    ext u; dsimp only [Pi.neg_apply, Y₀]; ring
  have hcd_Y₁ : ∀ x, condDistrib Y₁ X P x = unitUniform.map Z := fun x ↦
    condDistrib_prod_discrete _ unitUniform hY₁_m (hdir_ne x)
  have hconv_Z : ConvexOn ℝ (Set.Ico (95 / 100) 1) (unitUniform.map Z).quantile := by
    have hq_eq : EqOn (unitUniform.map Z).quantile (fun q ↦ -19 + 20 * q)
        (Set.Ico (95 / 100) 1) := fun q hq ↦ by
      have hq' : q ∈ Set.Ioo 0 1 := ⟨by linarith [hq.1], hq.2⟩
      have hle : ∀ y : ℝ, (unitUniform.map Z).quantile q ≤ y ↔ -19 + 20 * q ≤ y := fun y ↦ by
        rw [Measure.quantile_le_iff _ hq'.1 hq'.2, Measure.cdf_map _ Z hZ_m.aemeasurable y]
        rcases lt_or_ge y 0 with hy0 | hy0
        · rw [show Z ⁻¹' Set.Iic y = ∅ by
            ext u; simp only [Z, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
            intro h; linarith [le_max_left 0 (20 * (u - 19 / 20))], measureReal_empty]
          exact ⟨fun h ↦ by linarith [hq.1], fun h ↦ by linarith [hq.1]⟩
        · rw [show Z ⁻¹' Set.Iic y = {u | u ≤ 19 / 20 + y / 20} by
            ext u; simp only [Z, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred, max_le_iff]
            exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨hy0, by linarith⟩⟩,
            unitUniform_real_le, max_eq_right (le_min zero_le_one (by linarith))]
          exact ⟨fun h ↦ by linarith [le_min_iff.mp h], fun h ↦ le_min hq'.2.le (by linarith)⟩
      exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)
    exact (((convexOn_const (-19) (convex_Ico _ _)).add
      ((convexOn_id (convex_Ico _ _)).smul (by norm_num : (0 : ℝ) ≤ 20)))).congr fun q hq ↦
        (hq_eq hq).symm
  have hconv_negZ : ConvexOn ℝ (Set.Ico (95 / 100) 1) (unitUniform.map (-Z)).quantile := by
    have hq_eq : EqOn (unitUniform.map (-Z)).quantile (fun _ ↦ 0)
        (Set.Ico (95 / 100) 1) := fun q hq ↦ by
      have hq' : q ∈ Set.Ioo 0 1 := ⟨by linarith [hq.1], hq.2⟩
      have hle : ∀ y : ℝ, (unitUniform.map (-Z)).quantile q ≤ y ↔ 0 ≤ y := fun y ↦ by
        rw [Measure.quantile_le_iff _ hq'.1 hq'.2, Measure.cdf_map _ (-Z) hZ_m.neg.aemeasurable y]
        rcases lt_or_ge y 0 with hy0 | hy0
        · have hsub : ((-Z) ⁻¹' Set.Iic y) ⊆ {u | 19 / 20 ≤ u} := fun u hu ↦ by
            simp only [Z, Pi.neg_apply, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred] at hu ⊢
            rcases le_or_gt (19 / 20) u with hge | hlt
            · exact hge
            · exfalso; rw [max_eq_left (by linarith)] at hu; linarith
          have hub : unitUniform.real ((-Z) ⁻¹' Set.Iic y) ≤ 1 / 20 :=
            (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)).trans_eq <| by
              rw [← measureReal_def, unitUniform_real_ge_of_mem (by norm_num) (by norm_num)]
              norm_num
          exact ⟨fun h ↦ by linarith [hq.1], fun h ↦ by linarith⟩
        · rw [show (-Z) ⁻¹' Set.Iic y = Set.univ by
            ext u; simp only [Z, Pi.neg_apply, Set.mem_preimage, Set.mem_Iic, Set.mem_univ,
              iff_true]; linarith [le_max_left 0 (20 * (u - 19 / 20))], probReal_univ]
          exact ⟨fun _ ↦ hy0, fun _ ↦ hq'.2.le⟩
      exact le_antisymm ((hle 0).mpr le_rfl) ((hle _).mp le_rfl)
    exact (convexOn_const 0 (convex_Ico _ _)).congr fun q hq ↦ (hq_eq hq).symm
  have hprob_dirac : ∀ (E : Set (Unit × ℝ)), MeasurableSet E →
      P.real E = unitUniform.real (Prod.mk () ⁻¹' E) := fun E hE ↦ by
    rw [show P = (Measure.dirac ()).prod unitUniform from rfl,
      show (Measure.dirac () : Measure Unit) = threeDiracMeasure 1 0 0 () () () by
        ext s _; simp [threeDiracMeasure],
      threeDirac_prod_real 1 0 0 () () () zero_le_one le_rfl le_rfl unitUniform E hE]; ring
  have hZ_le_zero : ∀ u : ℝ, Z u ≤ 0 ↔ u ≤ 19 / 20 := fun u ↦ by
    simp only [Z, max_le_iff]; exact ⟨fun ⟨_, h⟩ ↦ by linarith, fun h ↦ ⟨le_rfl, by linarith⟩⟩
  refine ⟨P, inferInstance, X, Y₀, Y₁, zf, zf, zf, zf, measurable_fst, hY₀_m, hY₁_m,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, fun x ↦ ?_,
    fun ε hε ↦ ?_⟩
  · have hcd_pair : condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x =
        unitUniform.map (fun u ↦ (-1 * Z u, 1 * Z u)) := by
      convert condDistrib_prod_discrete (Measure.dirac ()) unitUniform (hY₀_m.prodMk hY₁_m)
        (hdir_ne x) using 2; ext u <;> simp [Y₀, Y₁]
    rw [crossWorldCorr_apply, hcd_pair]
    exact pearsonCorr_map_neg_scale hZ_m zero_lt_one zero_lt_one hZ_var
  · rw [hcd_Y₁ x, hcd_Y₀ x, variance_map aemeasurable_id hZ_m.aemeasurable,
      variance_map aemeasurable_id hZ_m.neg.aemeasurable]
    change √Var[Z; unitUniform] / √Var[-Z; unitUniform] = 1
    rw [variance_neg, div_self (Real.sqrt_pos.mpr hZ_var).ne']
  · rw [hcd_Y₀ x, hcd_Y₁ x, map_real_apply (-Z) hZ_m.neg {y | zf x - zf x ≤ y} measurableSet_Ici,
      map_real_apply Z hZ_m {y | y ≤ zf x + zf x} measurableSet_Iic,
      show (-Z) ⁻¹' {y | zf x - zf x ≤ y} = {u | u ≤ 19 / 20} by
        ext u; simp only [zf, Pi.neg_apply, Set.mem_preimage, Set.mem_ofPred, sub_self,
          ← hZ_le_zero u]; constructor <;> intro h <;> linarith,
      show Z ⁻¹' {y | y ≤ zf x + zf x} = {u | u ≤ 19 / 20} by
        ext u; simp only [zf, Set.mem_preimage, Set.mem_ofPred, add_zero, hZ_le_zero u],
      unitUniform_real_le]; norm_num
  · rw [hprob_dirac {ω | zf (X ω) - zf (X ω) ≤ Y₀ ω}
      (measurableSet_le (measurable_const.sub measurable_const) hY₀_m),
      show Prod.mk () ⁻¹' {ω : Unit × ℝ | zf (X ω) - zf (X ω) ≤ Y₀ ω} = {u | u ≤ 19 / 20} by
        ext u; simp only [Y₀, zf, Set.mem_preimage, Set.mem_ofPred, sub_self, ← hZ_le_zero u]
        constructor <;> intro h <;> linarith, unitUniform_real_le]; norm_num
  · rw [hprob_dirac {ω | Y₁ ω ≤ zf (X ω) + zf (X ω)}
      (measurableSet_le hY₁_m (measurable_const.add measurable_const)),
      show Prod.mk () ⁻¹' {ω : Unit × ℝ | Y₁ ω ≤ zf (X ω) + zf (X ω)} = {u | u ≤ 19 / 20} by
        ext u; simp only [Y₁, zf, Set.mem_preimage, Set.mem_ofPred, add_zero, hZ_le_zero u],
      unitUniform_real_le]; norm_num
  · rw [hcd_negY₀ x, hcd_Y₀ x, hcd_Y₁ x]; exact ⟨hconv_Z, hconv_negZ, hconv_Z⟩
  · have hc0 : cwUpper (-1) (0 - 0) 0 0 = 0 := by
      rw [cwUpper_eq, corrAdjEuclidDist_neg_one (by norm_num)]; ring
    rw [show {ω : Unit × ℝ | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (zf (X ω) - zf (X ω)) (zf (X ω)) (zf (X ω)) - ε} = ∅ by
      ext ω; dsimp only [zf]; rw [hc0]
      simp only [Y₀, Y₁, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      intro h; linarith [le_max_left 0 (20 * (ω.2 - 19 / 20))], measureReal_empty]

/-- **3-Point Tightness Construction (`sections/Theorem_sum.tex:90-118`)**: on $X \in \{-1, 0, 1\}$
with weights $(1 / 20, 1 / 20, 9 / 10)$ and continuous bounded conditional laws,
`crossWorldCorr = -1` on `{-1, 0, 1}` (`P.map X`-a.e.), separate bounds have `95 / 100` coverage,
`cwUpper (-1)` has exact `9 / 10` coverage, and subtracting any `ε > 0` gives `< 9 / 10`. -/
theorem theorem_sum_tightness_three_point :
    ∃ (P : Measure (ℤ × ℝ)) (_ : IsProbabilityMeasure P)
      (X : ℤ × ℝ → ℤ) (Y₀ Y₁ : ℤ × ℝ → ℝ) (μHat₀ μHat₁ l₀ u₁ : ℤ → ℝ),
      Measurable X ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ (∀ x, 0 ≤ l₀ x ∧ 0 ≤ u₁ x) ∧
      P.real {ω | X ω = -1} = 1 / 20 ∧ P.real {ω | X ω = 0} = 1 / 20 ∧
      P.real {ω | X ω = 1} = 9 / 10 ∧
      (∀ x ∈ ({-1, 0, 1} : Set ℤ), crossWorldCorr P X Y₀ Y₁ x = -1) ∧
      (∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = -1) ∧
      P.real {ω | μHat₀ (X ω) - l₀ (X ω) ≤ Y₀ ω} = 95 / 100 ∧
      P.real {ω | Y₁ ω ≤ μHat₁ (X ω) + u₁ (X ω)} = 95 / 100 ∧
      P.real {ω | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω))} = 9 / 10 ∧
      (∀ ε > 0, P.real {ω | Y₁ ω - Y₀ ω ≤
        cwUpper (-1) (μHat₁ (X ω) - μHat₀ (X ω)) (l₀ (X ω)) (u₁ (X ω)) - ε} < 9 / 10) := by
  let μ₃ : Measure ℤ := threeDiracMeasure (1 / 20) (1 / 20) (9 / 10) (-1) 0 1
  have hprob₃ : IsProbabilityMeasure μ₃ := isProb_threeDirac (1 / 20) (1 / 20) (9 / 10) (-1) 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let P : Measure (ℤ × ℝ) := μ₃.prod unitUniform
  let X : ℤ × ℝ → ℤ := Prod.fst
  let g : ℤ → ℝ → ℝ := fun x u ↦ if x = 1 then u else (19 + u) / 2
  let Y₁ : ℤ × ℝ → ℝ := fun ω ↦ g ω.1 ω.2
  let Y₀ : ℤ × ℝ → ℝ := fun ω ↦ -Y₁ ω
  let zf : ℤ → ℝ := fun _ ↦ 0
  let l₀ : ℤ → ℝ := fun x ↦ if x = -1 then 10 else if x = 0 then 9 else 1
  let u₁ : ℤ → ℝ := fun x ↦ if x = -1 then 9 else if x = 0 then 10 else 1
  have hY₁_m : Measurable Y₁ := Measurable.ite
    (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd
    ((measurable_const.add measurable_snd).div_const 2)
  have hP_real : ∀ (E : Set (ℤ × ℝ)), MeasurableSet E → P.real E =
      1 / 20 * unitUniform.real (Prod.mk (-1) ⁻¹' E) +
        1 / 20 * unitUniform.real (Prod.mk 0 ⁻¹' E) +
        9 / 10 * unitUniform.real (Prod.mk 1 ⁻¹' E) := fun E hE ↦
    threeDirac_prod_real (1 / 20) (1 / 20) (9 / 10) (-1) 0 1 (by norm_num) (by norm_num)
      (by norm_num) unitUniform E hE
  have hcov : ∀ b : ℤ → ℝ, P.real {ω | Y₁ ω ≤ b ω.1} =
      1 / 20 * max 0 (min 1 (2 * b (-1) - 19)) + 1 / 20 * max 0 (min 1 (2 * b 0 - 19)) +
        9 / 10 * max 0 (min 1 (b 1)) := fun b ↦ by
    rw [hP_real {ω | Y₁ ω ≤ b ω.1}
      (measurableSet_le hY₁_m ((measurable_of_countable b).comp measurable_fst))]
    have hs : ∀ x : ℤ, x ≠ 1 → Prod.mk x ⁻¹' {ω : ℤ × ℝ | Y₁ ω ≤ b ω.1} =
        {u | u ≤ 2 * b x - 19} := fun x hx ↦ by
      ext u; simp only [Y₁, g, hx, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred]
      constructor <;> intro h <;> linarith
    rw [hs (-1) (by decide), hs 0 (by decide),
      show Prod.mk (1 : ℤ) ⁻¹' {ω : ℤ × ℝ | Y₁ ω ≤ b ω.1} = {u | u ≤ b 1} by ext u; simp [Y₁, g],
      unitUniform_real_le, unitUniform_real_le, unitUniform_real_le]
  have hμ₃_ne : ∀ x ∈ ({-1, 0, 1} : Set ℤ), μ₃ {x} ≠ 0 := fun x hx ↦ by
    rcases hx with rfl | rfl | rfl <;> simp [μ₃, threeDiracMeasure]
  have hρ_mem : ∀ x ∈ ({-1, 0, 1} : Set ℤ), crossWorldCorr P X Y₀ Y₁ x = -1 := fun x hx ↦ by
    have hcd : condDistrib (fun ω ↦ (Y₀ ω, Y₁ ω)) X P x =
        unitUniform.map (fun u ↦ (-1 * g x u, 1 * g x u)) := by
      convert condDistrib_prod_discrete μ₃ unitUniform (hY₁_m.neg.prodMk hY₁_m) (hμ₃_ne x hx)
        using 2; ext u <;> simp [Y₁]
    have hgx_m : Measurable (g x) := by
      by_cases hx1 : x = 1 <;> simp only [g, hx1, ↓reduceIte]
      exacts [measurable_id, (measurable_const.add measurable_id).div_const 2]
    have hgx_var : 0 < Var[g x; unitUniform] := by
      by_cases hx1 : x = 1
      · rw [show g x = id by ext u; simp [g, hx1]]; exact variance_id_unitUniform_pos
      · rw [show g x = fun u ↦ (1 / 2 : ℝ) * id u + 19 / 2 by
            ext u; simp only [g, hx1, ↓reduceIte, id_eq]; ring,
          variance_add_const (memLp_id_unitUniform.const_mul _).aestronglyMeasurable,
          variance_const_mul]; have := variance_id_unitUniform_pos; positivity
    rw [crossWorldCorr_apply, hcd]
    exact pearsonCorr_map_neg_scale hgx_m zero_lt_one zero_lt_one hgx_var
  have hρ_ae : ∀ᵐ x ∂P.map X, crossWorldCorr P X Y₀ Y₁ x = -1 := by
    rw [show P.map X = μ₃ by simp [P, X, Measure.map_fst_prod], ae_iff]
    exact measure_mono_null (t := ({-1, 0, 1} : Set ℤ)ᶜ) (fun x hx hmem ↦ hx (hρ_mem x hmem))
      (by simp [μ₃, threeDiracMeasure])
  have hcwu : ∀ x ∈ ({-1, 0, 1} : Set ℤ),
      cwUpper (-1) (zf x - zf x) (l₀ x) (u₁ x) = if x = 1 then 2 else 19 := fun x hx ↦ by
    rw [cwUpper_eq, corrAdjEuclidDist_neg_one (by dsimp only [l₀, u₁]; split_ifs <;> norm_num)]
    rcases hx with rfl | rfl | rfl <;> norm_num [zf, l₀, u₁]
  have hdiff_set : ∀ c : ℤ → ℝ, {ω : ℤ × ℝ | Y₁ ω - Y₀ ω ≤ c (X ω)} = {ω | Y₁ ω ≤ c ω.1 / 2} :=
    fun c ↦ by ext ω; simp only [X, Y₀, Set.mem_ofPred, sub_neg_eq_add, ← two_mul,
      le_div_iff₀ (zero_lt_two' ℝ), mul_comm (2 : ℝ)]
  refine ⟨P, inferInstance, X, Y₀, Y₁, zf, zf, l₀, u₁, measurable_fst, hY₁_m.neg, hY₁_m,
    fun x ↦ by dsimp only [l₀, u₁]; split_ifs <;> norm_num,
    ?_, ?_, ?_, hρ_mem, hρ_ae, ?_, ?_, ?_, fun ε hε ↦ ?_⟩
  · rw [hP_real {ω | X ω = -1} (measurableSet_eq_fun measurable_fst measurable_const)]; simp [X]
  · rw [hP_real {ω | X ω = 0} (measurableSet_eq_fun measurable_fst measurable_const)]; simp [X]
  · rw [hP_real {ω | X ω = 1} (measurableSet_eq_fun measurable_fst measurable_const)]; simp [X]
  · rw [show {ω : ℤ × ℝ | zf (X ω) - l₀ (X ω) ≤ Y₀ ω} = {ω | Y₁ ω ≤ l₀ ω.1} by
        ext ω; simp only [X, Y₀, zf, Set.mem_ofPred]; constructor <;> intro h <;> linarith,
      hcov l₀]; norm_num [l₀]
  · rw [show {ω : ℤ × ℝ | Y₁ ω ≤ zf (X ω) + u₁ (X ω)} = {ω | Y₁ ω ≤ u₁ ω.1} by ext ω; simp [X, zf],
      hcov u₁]; norm_num [u₁]
  · rw [hdiff_set (fun x ↦ cwUpper (-1) (zf x - zf x) (l₀ x) (u₁ x)),
      hcov (fun x ↦ cwUpper (-1) (zf x - zf x) (l₀ x) (u₁ x) / 2),
      hcwu (-1) (by simp), hcwu 0 (by simp), hcwu 1 (by simp)]; norm_num
  · rw [hdiff_set (fun x ↦ cwUpper (-1) (zf x - zf x) (l₀ x) (u₁ x) - ε),
      hcov (fun x ↦ (cwUpper (-1) (zf x - zf x) (l₀ x) (u₁ x) - ε) / 2),
      hcwu (-1) (by simp), hcwu 0 (by simp), hcwu 1 (by simp)]
    simp only [Int.reduceEq, ↓reduceIte]
    rw [show 2 * ((19 - ε) / 2) - 19 = -ε by ring, show (2 - ε) / 2 = 1 - ε / 2 by ring,
      max_eq_left (min_le_of_right_le (by linarith : -ε ≤ 0))]
    have hlt1 : max 0 (min 1 (1 - ε / 2)) < 1 :=
      max_lt zero_lt_one (min_lt_of_right_lt (by linarith))
    linarith

/-- The 3-point distribution of $Y(1) \in \{-1, 0, 1\}$ with weights
$(1 / 20 + \varepsilon,\, 9 / 10 - \varepsilon,\, 1 / 20)$ (`example_for_ultra_tighness`,
`sections/counterexamples.tex:8-15`). -/
def ultraTightMeasure (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 20 + ε) • Measure.dirac (-1 : ℝ) +
    ENNReal.ofReal (9 / 10 - ε) • Measure.dirac (0 : ℝ) +
    ENNReal.ofReal (1 / 20) • Measure.dirac (1 : ℝ)

/-- Definitional unfolding of `ultraTightMeasure`. -/
theorem ultraTightMeasure_def (ε : ℝ) : ultraTightMeasure ε =
    ENNReal.ofReal (1 / 20 + ε) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (9 / 10 - ε) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / 20) • Measure.dirac (1 : ℝ) := by rfl

private lemma ultraTightMeasure_real_eq {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (9 / 10))
    (s : Set ℝ) (hs : MeasurableSet s) [DecidablePred (· ∈ s)] :
    (ultraTightMeasure ε).real s = (if (-1 : ℝ) ∈ s then 1 / 20 + ε else 0) +
      (if (0 : ℝ) ∈ s then 9 / 10 - ε else 0) + (if (1 : ℝ) ∈ s then 1 / 20 else 0) := by
  rw [measureReal_def, ultraTightMeasure_def, add_apply, add_apply, smul_apply, smul_apply,
    smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  simp only [smul_eq_mul, Set.indicator_apply, Pi.one_apply]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith [hε.1]),
    ENNReal.toReal_ofReal (by linarith [hε.2]), ENNReal.toReal_ofReal (by norm_num)]
  split_ifs <;> simp

/-- **Example 1 — Repaired Naive Tightness (`example_for_ultra_tighness`,
`sections/counterexamples.tex:1-18`)**: for `ε ∈ (0, 9 / 10)` and `P = ultraTightMeasure ε` with
`Y₁ = id`, `Y₀ = -Y₁`, `pearsonCorr Y₀ Y₁ P = -1`, and with `C₀ = C₁ = [-1, 0]`, coverages are
`19 / 20` and `19 / 20 - ε`, `naiveITEInterval C₀ C₁ = [-1, 1]`, and ITE coverage is `9 / 10 - ε`.
-/
theorem example_for_ultra_tightness_repaired {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (9 / 10)) :
    let P := ultraTightMeasure ε
    IsProbabilityMeasure P ∧ pearsonCorr (fun y : ℝ ↦ -y) id P = -1 ∧
      P.real {y | y ∈ Set.Icc (-1) 0} = 19 / 20 ∧ P.real {y | -y ∈ Set.Icc (-1) 0} = 19 / 20 - ε ∧
      naiveITEInterval (Set.Icc (-1) 0) (Set.Icc (-1) 0) = Set.Icc (-1) 1 ∧
      P.real {y | y - (-y) ∈ naiveITEInterval (Set.Icc (-1) 0) (Set.Icc (-1) 0)} = 9 / 10 - ε ∧
      9 / 10 - ε < 9 / 10 := by
  classical
  have hprob : IsProbabilityMeasure (ultraTightMeasure ε) := isProb_threeDirac (1 / 20 + ε)
    (9 / 10 - ε) (1 / 20) (-1) 0 1 (by linarith [hε.1]) (by linarith [hε.2]) (by norm_num) (by ring)
  have hnaive : naiveITEInterval (Set.Icc (-1) 0) (Set.Icc (-1) 0) = Set.Icc (-1) 1 := by
    rw [naiveITEInterval_Icc (by norm_num) (by norm_num)]; norm_num
  refine ⟨hprob, ?_, ?_, ?_, hnaive, ?_, by linarith [hε.1]⟩
  · have hlp : MemLp (id : ℝ → ℝ) 2 (ultraTightMeasure ε) :=
      MemLp.of_bound aemeasurable_id.aestronglyMeasurable 1 (ae_iff.mpr <|
        measure_mono_null (t := ({-1, 0, 1} : Set ℝ)ᶜ)
          (fun y hy hmem ↦ hy (by rcases hmem with rfl | rfl | rfl <;> norm_num))
          (by simp [ultraTightMeasure_def]))
    have hne : ∀ a : ℝ, 0 < (ultraTightMeasure ε).real {a} → (ultraTightMeasure ε) {a} ≠ 0 :=
      fun a hpos h0 ↦ by simp [measureReal_def, h0] at hpos
    have hvar : 0 < Var[(id : ℝ → ℝ); ultraTightMeasure ε] := by
      refine (variance_nonneg id _).lt_of_ne' fun h0 ↦ ?_
      have hae : (id : ℝ → ℝ) =ᵐ[ultraTightMeasure ε] fun _ ↦ (ultraTightMeasure ε)[id] :=
        ae_eq_integral_of_variance_eq_zero hlp h0
      have hm1 := eq_of_ae_of_singleton_ne_zero hae (a := -1) <| hne (-1) <| by
        rw [ultraTightMeasure_real_eq hε {-1} (measurableSet_singleton _)]; norm_num
        linarith [hε.1]
      have hp1 := eq_of_ae_of_singleton_ne_zero hae (a := 1) <| hne 1 <| by
        rw [ultraTightMeasure_real_eq hε {1} (measurableSet_singleton _)]; norm_num
      dsimp only [id_eq] at hm1 hp1; linarith
    change pearsonCorr (-id) id (ultraTightMeasure ε) = -1
    rw [pearsonCorr_neg_left, pearsonCorr_self hlp hvar]
  · rw [ultraTightMeasure_real_eq hε {y | y ∈ Set.Icc (-1) 0} measurableSet_Icc]; norm_num
  · rw [ultraTightMeasure_real_eq hε {y | -y ∈ Set.Icc (-1) 0} (measurable_neg measurableSet_Icc)]
    norm_num; ring
  · rw [hnaive, ultraTightMeasure_real_eq hε {y | y - -y ∈ Set.Icc (-1) 1}
      ((measurable_id.sub measurable_neg) measurableSet_Icc)]; norm_num

/-- **Example 1 — Literal Typo Verification (`sections/counterexamples.tex:16`)**: for the literal
`C₀ = [0, 1]` printed in `counterexamples.tex:16` alongside `C₁ = [-1, 0]`, `P(Y₀ ∈ C₀) = 19 / 20 ≠
19 / 20 - ε`, `naiveITEInterval C₀ C₁ = [-2, 0]`, and ITE coverage is `19 / 20 ≥ 9 / 10`. -/
theorem example_for_ultra_tightness_literal_typo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (9 / 10)) :
    let P := ultraTightMeasure ε
    P.real {y | -y ∈ Set.Icc 0 1} = 19 / 20 ∧ P.real {y | -y ∈ Set.Icc 0 1} ≠ 19 / 20 - ε ∧
      naiveITEInterval (Set.Icc 0 1) (Set.Icc (-1) 0) = Set.Icc (-2) 0 ∧
      P.real {y | y - (-y) ∈ naiveITEInterval (Set.Icc 0 1) (Set.Icc (-1) 0)} = 19 / 20 ∧
      9 / 10 ≤ P.real {y | y - (-y) ∈ naiveITEInterval (Set.Icc 0 1) (Set.Icc (-1) 0)} := by
  classical
  have hnaive : naiveITEInterval (Set.Icc 0 1) (Set.Icc (-1) 0) = Set.Icc (-2) 0 := by
    rw [naiveITEInterval_Icc (by norm_num) (by norm_num)]; norm_num
  have hp0 : (ultraTightMeasure ε).real {y | -y ∈ Set.Icc 0 1} = 19 / 20 := by
    rw [ultraTightMeasure_real_eq hε {y | -y ∈ Set.Icc 0 1} (measurable_neg measurableSet_Icc)]
    norm_num
  have hp_ite : (ultraTightMeasure ε).real
      {y | y - (-y) ∈ naiveITEInterval (Set.Icc 0 1) (Set.Icc (-1) 0)} = 19 / 20 := by
    rw [hnaive, ultraTightMeasure_real_eq hε {y | y - -y ∈ Set.Icc (-2) 0}
      ((measurable_id.sub measurable_neg) measurableSet_Icc)]; norm_num
  exact ⟨hp0, by rw [hp0]; linarith [hε.1], hnaive, hp_ite, by rw [hp_ite]; norm_num⟩

end TightnessAndUltraTightness

end Papers.arxiv_2507_12581
