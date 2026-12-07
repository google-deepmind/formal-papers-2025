module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Guyon, Thibault Jeannin, Benjamin
   Jourdain, "On the surjectivity of the conditional expectation given a real random variable",
   arXiv:2508.02416 (v2), https://arxiv.org/abs/2508.02416v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02416.Defs
public import Mathlib.Data.EReal.Operations
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Accumulation Points, Gap Partitions, and Countable-Closure Conditional Mass Reduction

Accumulation points, right and left accumulation points, extended-real extrema, right gap
endpoints `L_x`, and the countable-closure conditional probability reduction for subsets of `ℝ`.

## Main declarations

* `Papers.arxiv_2508_02416.IsAccumPoint`, `IsRightAccumPoint`, `IsLeftAccumPoint`: accumulation,
  right-accumulation, and left-accumulation points of a subset of `ℝ`.
* `Papers.arxiv_2508_02416.nonRightAccumSet`, `erealInf`, `erealSup`, `nextGapPoint`: the set
  `𝒳̃` of closure points that are not right accumulation points, the extended-real infimum and
  supremum of `𝒳`, and the right gap endpoint `L_x = inf {y ∈ 𝒳 | x < y}`.
* `Papers.arxiv_2508_02416.closure_inter_lt_erealInf_eq_empty`,
  `closure_inter_gt_erealSup_eq_empty`, `nextGapPoint_spec`: disjointness of `closure 𝒳` from
  the exterior rays and right gap intervals.
* `Papers.arxiv_2508_02416.ae_condY_compl_gt_erealSup_pos`,
  `ae_condY_compl_lt_erealInf_pos`, `ae_condY_compl_Ioo_nextGapPoint_pos`,
  `ae_condY_compl_singleton_pos`: positive conditional mass outside each partition piece.
* `Papers.arxiv_2508_02416.exists_subset_condY_lt_one_of_countable_closure`: given `𝒳 ⊆ ℝ`
  with countable closure such that `π_{Y=y}` has an interior CDF value in `𝒳` on `B`, there exists
  a measurable subset `A ⊆ Ã` of positive `π.fst`-measure with `π_{Y=y}(A) < 1` `π.snd`-a.e. on
  `B`.

## Source correspondence

Corresponds to Definition `\label{13}`, Lemma `\label{lemdisj}`, Lemma `\label{rrrrrrr}`, and
Proposition `\label{hhhhhhh}` (Section `\ref{sec:hhhhhhh}`) of `arXiv:2508.02416v2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section AccumulationDefs

/-- `x ∈ ℝ` is an accumulation point of `X` if every open neighborhood `(x - ε, x + ε)` contains
infinitely many points of `X`. -/
def IsAccumPoint (X : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, (X ∩ Ioo (x - ε) (x + ε)).Infinite

lemma isAccumPoint_def (X : Set ℝ) (x : ℝ) :
    IsAccumPoint X x ↔ ∀ ε > 0, (X ∩ Ioo (x - ε) (x + ε)).Infinite := Iff.rfl

/-- `x ∈ ℝ` is a right accumulation point of `X` if every half-open interval `[x, x + ε)`
contains infinitely many points of `X`. -/
def IsRightAccumPoint (X : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, (X ∩ Ico x (x + ε)).Infinite

lemma isRightAccumPoint_def (X : Set ℝ) (x : ℝ) :
    IsRightAccumPoint X x ↔ ∀ ε > 0, (X ∩ Ico x (x + ε)).Infinite := Iff.rfl

/-- `x ∈ ℝ` is a left accumulation point of `X` if every half-open interval `(x - ε, x]`
contains infinitely many points of `X`. -/
def IsLeftAccumPoint (X : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, (X ∩ Ioc (x - ε) x).Infinite

lemma isLeftAccumPoint_def (X : Set ℝ) (x : ℝ) :
    IsLeftAccumPoint X x ↔ ∀ ε > 0, (X ∩ Ioc (x - ε) x).Infinite := Iff.rfl

/-- The set `𝒳̃ = {x ∈ closure X | ¬ IsRightAccumPoint X x}` of closure points of `X` that are
not right accumulation points of `X`. -/
def nonRightAccumSet (X : Set ℝ) : Set ℝ :=
  {x ∈ closure X | ¬ IsRightAccumPoint X x}

@[simp]
lemma mem_nonRightAccumSet_iff (X : Set ℝ) {x : ℝ} :
    x ∈ nonRightAccumSet X ↔ x ∈ closure X ∧ ¬ IsRightAccumPoint X x := Iff.rfl

/-- The infimum of `X ⊆ ℝ` viewed in `EReal`. -/
noncomputable def erealInf (X : Set ℝ) : EReal :=
  sInf ((↑) '' X : Set EReal)

lemma erealInf_def (X : Set ℝ) : erealInf X = sInf ((↑) '' X : Set EReal) := by
  rw [erealInf]

/-- The supremum of `X ⊆ ℝ` viewed in `EReal`. -/
noncomputable def erealSup (X : Set ℝ) : EReal :=
  sSup ((↑) '' X : Set EReal)

lemma erealSup_def (X : Set ℝ) : erealSup X = sSup ((↑) '' X : Set EReal) := by
  rw [erealSup]

/-- The right gap endpoint `L_x = inf {y ∈ X | x < y}` for `x ∈ ℝ`. -/
noncomputable def nextGapPoint (X : Set ℝ) (x : ℝ) : ℝ :=
  sInf {y ∈ X | x < y}

lemma nextGapPoint_def (X : Set ℝ) (x : ℝ) : nextGapPoint X x = sInf {y ∈ X | x < y} := by
  rw [nextGapPoint]

end AccumulationDefs

section DisjointnessLemma

/-- The closure of `X` is disjoint from `(-∞, inf X)`. -/
theorem closure_inter_lt_erealInf_eq_empty (X : Set ℝ) :
    closure X ∩ {z : ℝ | (z : EReal) < erealInf X} = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hz hlt
  have hopen : IsOpen {u : ℝ | (u : EReal) < erealInf X} :=
    isOpen_Iio.preimage continuous_coe_real_ereal
  obtain ⟨y, hy_lt, hyX⟩ := mem_closure_iff.mp hz _ hopen hlt
  rw [mem_ofPred_eq, erealInf_def] at hy_lt
  exact not_le_of_gt hy_lt (sInf_le (mem_image_of_mem _ hyX))

/-- The closure of `X` is disjoint from `(sup X, +∞)`. -/
theorem closure_inter_gt_erealSup_eq_empty (X : Set ℝ) :
    closure X ∩ {z : ℝ | erealSup X < (z : EReal)} = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro hz hgt
  have hopen : IsOpen {u : ℝ | erealSup X < (u : EReal)} :=
    isOpen_Ioi.preimage continuous_coe_real_ereal
  obtain ⟨y, hy_gt, hyX⟩ := mem_closure_iff.mp hz _ hopen hgt
  rw [mem_ofPred_eq, erealSup_def] at hy_gt
  exact not_le_of_gt hy_gt (le_sSup (mem_image_of_mem _ hyX))

/-- If `x < sup X` and `x` is not a right accumulation point of `X`, then `x < L_x`,
`L_x ∈ closure X`, and `(x, L_x) ∩ closure X = ∅`. -/
theorem nextGapPoint_spec {X : Set ℝ} {x : ℝ} (hx_lt : (x : EReal) < erealSup X)
    (hx_nr : ¬ IsRightAccumPoint X x) :
    x < nextGapPoint X x ∧ nextGapPoint X x ∈ closure X ∧
      Ioo x (nextGapPoint X x) ∩ closure X = ∅ := by
  set S : Set ℝ := {y ∈ X | x < y}
  have hS_ne : S.Nonempty := by
    rw [erealSup_def, lt_sSup_iff] at hx_lt
    obtain ⟨u, ⟨y, hyX, rfl⟩, hxy⟩ := hx_lt
    exact ⟨y, hyX, EReal.coe_lt_coe_iff.mp hxy⟩
  have hS_bdd : BddBelow S := ⟨x, fun y hy ↦ hy.2.le⟩
  have hx_lt_L : x < nextGapPoint X x := by
    rw [isRightAccumPoint_def] at hx_nr
    simp only [Set.Infinite, not_forall, not_not] at hx_nr
    obtain ⟨ε, hε, hfin⟩ := hx_nr
    set F : Set ℝ := X ∩ Ioo x (x + ε)
    have hF_fin : F.Finite := hfin.subset (inter_subset_inter_right X Ioo_subset_Ico_self)
    rcases F.eq_empty_or_nonempty with hF_emp | hF_ne
    · have hle : x + ε ≤ nextGapPoint X x := by
        rw [nextGapPoint_def]
        refine le_csInf hS_ne fun y hy ↦ ?_
        by_contra hlt; push Not at hlt
        have hyF : y ∈ F := ⟨hy.1, hy.2, hlt⟩
        rw [hF_emp] at hyF
        exact hyF
      linarith
    · set m : ℝ := hF_fin.toFinset.min' (hF_fin.toFinset_nonempty.mpr hF_ne)
      have hmF : m ∈ F := hF_fin.mem_toFinset.mp (Finset.min'_mem _ _)
      have hm_le : m ≤ nextGapPoint X x := by
        rw [nextGapPoint_def]
        refine le_csInf hS_ne fun y hy ↦ ?_
        by_cases hlt : y < x + ε
        · exact Finset.min'_le _ y (hF_fin.mem_toFinset.mpr ⟨hy.1, hy.2, hlt⟩)
        · push Not at hlt; linarith [hmF.2.2]
      exact lt_of_lt_of_le hmF.2.1 hm_le
  have hL_mem : nextGapPoint X x ∈ closure X := by
    rw [nextGapPoint_def]
    exact closure_mono (sep_subset X (fun y ↦ x < y)) (csInf_mem_closure hS_ne hS_bdd)
  have hdisj : Ioo x (nextGapPoint X x) ∩ closure X = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hz hz_cl
    obtain ⟨y, hy_Ioo, hyX⟩ := mem_closure_iff.mp hz_cl _ isOpen_Ioo hz
    have hle : nextGapPoint X x ≤ y := by
      rw [nextGapPoint_def]
      exact csInf_le hS_bdd ⟨hyX, hy_Ioo.1⟩
    linarith [hy_Ioo.2]
  exact ⟨hx_lt_L, hL_mem, hdisj⟩

end DisjointnessLemma

section CondYComplementPositivity

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

private lemma condY_Iic_pos_of_cdf_pos {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {x : ℝ}
    (hx : 0 < ProbabilityTheory.cdf ρ x) : 0 < ρ (Iic x) := by
  rw [ProbabilityTheory.cdf_eq_real, Measure.real] at hx
  exact ENNReal.toReal_pos_iff.mp hx |>.1

private lemma condY_Ioi_pos_of_cdf_lt_one {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {x : ℝ}
    (hx : ProbabilityTheory.cdf ρ x < 1) : 0 < ρ (Ioi x) := by
  rw [ProbabilityTheory.cdf_eq_real, Measure.real] at hx
  have hlt : ρ (Iic x) < 1 := by
    have hne : ρ (Iic x) ≠ ⊤ := measure_ne_top ρ _
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hx
  have hcompl : (Iic x)ᶜ = Ioi x := compl_Iic
  rw [← hcompl, prob_compl_eq_one_sub measurableSet_Iic]
  exact tsub_pos_of_lt hlt

/-- For `π.snd`-a.e. `y ∈ B`, the conditional law `π_{Y=y}` puts positive mass outside
`(sup X, +∞)`. -/
theorem ae_condY_compl_gt_erealSup_pos (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {X : Set ℝ} {B : Set 𝒴}
    (hB : ∀ᵐ y ∂π.snd, y ∈ B →
      ∃ x ∈ X, 0 < ProbabilityTheory.cdf (condY π y) x ∧ ProbabilityTheory.cdf (condY π y) x < 1) :
    ∀ᵐ y ∂π.snd, y ∈ B → 0 < condY π y {z : ℝ | erealSup X < (z : EReal)}ᶜ := by
  filter_upwards [hB] with y hy hyB
  obtain ⟨x₀, hx₀X, hpos, _⟩ := hy hyB
  have hsub : Iic x₀ ⊆ {z : ℝ | erealSup X < (z : EReal)}ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, erealSup_def]
    exact (EReal.coe_le_coe_iff.mpr hz).trans (le_sSup (mem_image_of_mem _ hx₀X))
  exact lt_of_lt_of_le (condY_Iic_pos_of_cdf_pos hpos) (measure_mono hsub)

/-- For `π.snd`-a.e. `y ∈ B`, the conditional law `π_{Y=y}` puts positive mass outside
`(-∞, inf X)`. -/
theorem ae_condY_compl_lt_erealInf_pos (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {X : Set ℝ} {B : Set 𝒴}
    (hB : ∀ᵐ y ∂π.snd, y ∈ B →
      ∃ x ∈ X, 0 < ProbabilityTheory.cdf (condY π y) x ∧ ProbabilityTheory.cdf (condY π y) x < 1) :
    ∀ᵐ y ∂π.snd, y ∈ B → 0 < condY π y {z : ℝ | (z : EReal) < erealInf X}ᶜ := by
  filter_upwards [hB] with y hy hyB
  obtain ⟨x₀, hx₀X, _, hlt⟩ := hy hyB
  have hsub : Ioi x₀ ⊆ {z : ℝ | (z : EReal) < erealInf X}ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt, erealInf_def]
    exact (sInf_le (mem_image_of_mem _ hx₀X)).trans (EReal.coe_le_coe_iff.mpr hz.le)
  exact lt_of_lt_of_le (condY_Ioi_pos_of_cdf_lt_one hlt) (measure_mono hsub)

/-- For `x < sup X` not a right accumulation point of `X` and `π.snd`-a.e. `y ∈ B`, `π_{Y=y}`
puts positive mass outside `(x, L_x)`. -/
theorem ae_condY_compl_Ioo_nextGapPoint_pos (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {X : Set ℝ} {B : Set 𝒴} {x : ℝ} (hx_lt : (x : EReal) < erealSup X)
    (hx_nr : ¬ IsRightAccumPoint X x)
    (hB : ∀ᵐ y ∂π.snd, y ∈ B →
      ∃ x₀ ∈ X, 0 < ProbabilityTheory.cdf (condY π y) x₀ ∧
        ProbabilityTheory.cdf (condY π y) x₀ < 1) :
    ∀ᵐ y ∂π.snd, y ∈ B → 0 < condY π y (Ioo x (nextGapPoint X x))ᶜ := by
  have hdisj := (nextGapPoint_spec hx_lt hx_nr).2.2
  filter_upwards [hB] with y hy hyB
  obtain ⟨x₀, hx₀X, hpos, hlt⟩ := hy hyB
  have hnot_mem : x₀ ∉ Ioo x (nextGapPoint X x) := by
    intro hmem
    have : x₀ ∈ Ioo x (nextGapPoint X x) ∩ closure X := ⟨hmem, subset_closure hx₀X⟩
    rw [hdisj] at this
    exact this
  by_cases hle : x₀ ≤ x
  · have hsub : Iic x₀ ⊆ (Ioo x (nextGapPoint X x))ᶜ := by
      intro z hz hmem; linarith [mem_Iic.mp hz, hmem.1]
    exact lt_of_lt_of_le (condY_Iic_pos_of_cdf_pos hpos) (measure_mono hsub)
  · push Not at hle
    have hge : nextGapPoint X x ≤ x₀ := by
      by_contra hlt'; push Not at hlt'
      exact hnot_mem ⟨hle, hlt'⟩
    have hsub : Ioi x₀ ⊆ (Ioo x (nextGapPoint X x))ᶜ := by
      intro z hz hmem; linarith [mem_Ioi.mp hz, hmem.2]
    exact lt_of_lt_of_le (condY_Ioi_pos_of_cdf_lt_one hlt) (measure_mono hsub)

/-- For every `x ∈ ℝ` and `π.snd`-a.e. `y ∈ B`, `π_{Y=y}({x}ᶜ) > 0`. -/
theorem ae_condY_compl_singleton_pos (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {X : Set ℝ} {B : Set 𝒴} (x : ℝ)
    (hB : ∀ᵐ y ∂π.snd, y ∈ B →
      ∃ x₀ ∈ X, 0 < ProbabilityTheory.cdf (condY π y) x₀ ∧
        ProbabilityTheory.cdf (condY π y) x₀ < 1) :
    ∀ᵐ y ∂π.snd, y ∈ B → 0 < condY π y {x}ᶜ := by
  filter_upwards [hB] with y hy hyB
  obtain ⟨x₀, _, hpos, hlt⟩ := hy hyB
  by_cases hlt_x : x₀ < x
  · have hsub : Iic x₀ ⊆ ({x} : Set ℝ)ᶜ := by
      intro z hz heq; simp only [mem_singleton_iff] at heq; linarith [mem_Iic.mp hz]
    exact lt_of_lt_of_le (condY_Iic_pos_of_cdf_pos hpos) (measure_mono hsub)
  · push Not at hlt_x
    have hsub : Ioi x₀ ⊆ ({x} : Set ℝ)ᶜ := by
      intro z hz heq; simp only [mem_singleton_iff] at heq; linarith [mem_Ioi.mp hz]
    exact lt_of_lt_of_le (condY_Ioi_pos_of_cdf_lt_one hlt) (measure_mono hsub)

end CondYComplementPositivity

section CountableClosureProposition

variable {𝒴 : Type*} [MeasurableSpace 𝒴]

private lemma mem_closure_of_eq_erealInf {X : Set ℝ} {z : ℝ} (h : (z : EReal) = erealInf X) :
    z ∈ closure X := by
  rw [mem_closure_iff]
  intro U hU hzU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
  have hlt : erealInf X < ((z + ε / 2 : ℝ) : EReal) := by
    rw [← h, EReal.coe_lt_coe_iff]; linarith
  rw [erealInf_def, sInf_lt_iff] at hlt
  obtain ⟨u, ⟨y, hyX, rfl⟩, hy_lt⟩ := hlt
  have hzy : z ≤ y := by
    have : (z : EReal) ≤ (y : EReal) := h ▸ sInf_le (mem_image_of_mem _ hyX)
    exact EReal.coe_le_coe_iff.mp this
  have hy_lt' : y < z + ε / 2 := EReal.coe_lt_coe_iff.mp hy_lt
  refine ⟨y, hball ?_, hyX⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma mem_closure_of_eq_erealSup {X : Set ℝ} {z : ℝ} (h : (z : EReal) = erealSup X) :
    z ∈ closure X := by
  rw [mem_closure_iff]
  intro U hU hzU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z hzU
  have hlt : ((z - ε / 2 : ℝ) : EReal) < erealSup X := by
    rw [← h, EReal.coe_lt_coe_iff]; linarith
  rw [erealSup_def, lt_sSup_iff] at hlt
  obtain ⟨u, ⟨y, hyX, rfl⟩, hy_gt⟩ := hlt
  have hyz : y ≤ z := by
    have : (y : EReal) ≤ (z : EReal) := h ▸ le_sSup (mem_image_of_mem _ hyX)
    exact EReal.coe_le_coe_iff.mp this
  have hy_gt' : z - ε / 2 < y := EReal.coe_lt_coe_iff.mp hy_gt
  refine ⟨y, hball ?_, hyX⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma univ_eq_gap_partition (X : Set ℝ) :
    (univ : Set ℝ) =
      {z : ℝ | (z : EReal) < erealInf X} ∪
      {z : ℝ | erealSup X < (z : EReal)} ∪
      closure X ∪
      ⋃ x ∈ {x ∈ nonRightAccumSet X | (x : EReal) < erealSup X},
        Ioo x (nextGapPoint X x) := by
  ext z
  simp only [mem_univ, mem_union, mem_ofPred_eq, mem_iUnion, exists_prop, true_iff]
  by_cases hz_cl : z ∈ closure X
  · exact Or.inl (Or.inr hz_cl)
  by_cases hz_inf : (z : EReal) < erealInf X
  · exact Or.inl (Or.inl (Or.inl hz_inf))
  by_cases hz_sup : erealSup X < (z : EReal)
  · exact Or.inl (Or.inl (Or.inr hz_sup))
  right
  push Not at hz_inf hz_sup
  have hlt_inf : erealInf X < (z : EReal) :=
    lt_of_le_of_ne hz_inf fun heq ↦ hz_cl (mem_closure_of_eq_erealInf heq.symm)
  have hlt_sup : (z : EReal) < erealSup X :=
    lt_of_le_of_ne hz_sup fun heq ↦ hz_cl (mem_closure_of_eq_erealSup heq)
  set T : Set ℝ := {y ∈ X | y < z}
  have hT_ne : T.Nonempty := by
    rw [erealInf_def, sInf_lt_iff] at hlt_inf
    obtain ⟨u, ⟨y, hyX, rfl⟩, hyz⟩ := hlt_inf
    exact ⟨y, hyX, EReal.coe_lt_coe_iff.mp hyz⟩
  have hT_bdd : BddAbove T := ⟨z, fun y hy ↦ hy.2.le⟩
  set x0 : ℝ := sSup T
  have hx0_cl : x0 ∈ closure X :=
    closure_mono (sep_subset X (fun y ↦ y < z)) (csSup_mem_closure hT_ne hT_bdd)
  have hx0_le : x0 ≤ z := csSup_le hT_ne fun y hy ↦ hy.2.le
  have hx0_lt : x0 < z := lt_of_le_of_ne hx0_le fun heq ↦ hz_cl (heq ▸ hx0_cl)
  have hx0_sup : (x0 : EReal) < erealSup X :=
    lt_trans (EReal.coe_lt_coe_iff.mpr hx0_lt) hlt_sup
  have hgap_X : Ioo x0 z ∩ X = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro hy hyX
    linarith [le_csSup hT_bdd ⟨hyX, hy.2⟩]
  have hgap_cl : Ioc x0 z ∩ closure X = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
    intro hy hy_cl
    rcases lt_or_eq_of_le hy.2 with hlt | rfl
    · obtain ⟨w, hw_Ioo, hwX⟩ := mem_closure_iff.mp hy_cl _ isOpen_Ioo ⟨hy.1, hlt⟩
      have : w ∈ Ioo x0 z ∩ X := ⟨hw_Ioo, hwX⟩
      rw [hgap_X] at this
      exact this
    · exact hz_cl hy_cl
  have hx0_nr : ¬ IsRightAccumPoint X x0 := by
    rw [isRightAccumPoint_def]
    simp only [Set.Infinite, not_forall, not_not]
    refine ⟨z - x0, sub_pos.mpr hx0_lt, ?_⟩
    have hsub : X ∩ Ico x0 (x0 + (z - x0)) ⊆ {x0} := by
      intro y ⟨hyX, hy_ge, hy_lt⟩
      rw [add_sub_cancel] at hy_lt
      rcases eq_or_lt_of_le hy_ge with rfl | hgt
      · exact mem_singleton _
      · exfalso
        have : y ∈ Ioo x0 z ∩ X := ⟨⟨hgt, hy_lt⟩, hyX⟩
        rw [hgap_X] at this
        exact this
    exact (finite_singleton x0).subset hsub
  have hspec := nextGapPoint_spec hx0_sup hx0_nr
  have hz_lt_L : z < nextGapPoint X x0 := by
    by_contra hle; push Not at hle
    have : nextGapPoint X x0 ∈ Ioc x0 z ∩ closure X := ⟨⟨hspec.1, hle⟩, hspec.2.1⟩
    rw [hgap_cl] at this
    exact this
  exact ⟨x0, ⟨⟨hx0_cl, hx0_nr⟩, hx0_sup⟩, hx0_lt, hz_lt_L⟩

/-- If `X ⊆ ℝ` has countable closure and `π.snd`-a.e. on `B` there exists `x ∈ X` with
`cdf (condY π y) x ∈ (0, 1)`, then there exists a measurable subset `A ⊆ Atilde` of positive
`π.fst`-measure such that `condY π y A < 1` `π.snd`-a.e. on `B`. Strictly generalizes
Proposition `\label{hhhhhhh}` by dropping the unused `Atilde ⊆ C` and `B` measurability/subset
hypotheses (requiring only `[MeasurableSpace 𝒴]`). -/
theorem exists_subset_condY_lt_one_of_countable_closure
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {X : Set ℝ} (hX : (closure X).Countable)
    {Atilde : Set ℝ} (hAtilde_meas : MeasurableSet Atilde)
    (hAtilde_pos : 0 < π.fst Atilde) {B : Set 𝒴}
    (hB_cdf : ∀ᵐ y ∂π.snd, y ∈ B →
      ∃ x ∈ X, 0 < ProbabilityTheory.cdf (condY π y) x ∧ ProbabilityTheory.cdf (condY π y) x < 1) :
    ∃ A ⊆ Atilde, MeasurableSet A ∧ 0 < π.fst A ∧ ∀ᵐ y ∂π.snd, y ∈ B → condY π y A < 1 := by
  set I_inf : Set ℝ := {z : ℝ | (z : EReal) < erealInf X}
  set I_sup : Set ℝ := {z : ℝ | erealSup X < (z : EReal)}
  set G : Set ℝ := {x ∈ nonRightAccumSet X | (x : EReal) < erealSup X}
  have hI_inf_meas : MeasurableSet I_inf :=
    (isOpen_Iio.preimage continuous_coe_real_ereal).measurableSet
  have hI_sup_meas : MeasurableSet I_sup :=
    (isOpen_Ioi.preimage continuous_coe_real_ereal).measurableSet
  have hG_cnt : G.Countable := hX.mono fun x hx ↦ hx.1.1
  have hfin : ∀ {I : Set ℝ}, MeasurableSet I → 0 < π.fst (Atilde ∩ I) →
      (∀ᵐ y ∂π.snd, y ∈ B → 0 < condY π y Iᶜ) →
      ∃ A ⊆ Atilde, MeasurableSet A ∧ 0 < π.fst A ∧ ∀ᵐ y ∂π.snd, y ∈ B → condY π y A < 1 := by
    intro I hI_meas hI_pos hI_compl
    refine ⟨Atilde ∩ I, inter_subset_left, hAtilde_meas.inter hI_meas, hI_pos, ?_⟩
    filter_upwards [hI_compl] with y hy hyB
    have hIc : 0 < condY π y Iᶜ := hy hyB
    have hI_lt : condY π y I < 1 := by
      have h1 : condY π y I + condY π y Iᶜ = 1 := by
        rw [measure_add_measure_compl hI_meas, measure_univ]
      by_contra hge; push Not at hge
      have hI1 : condY π y I = 1 := le_antisymm prob_le_one hge
      rw [hI1] at h1
      have h0 : condY π y Iᶜ = 0 :=
        ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (by simpa using h1)
      exact hIc.ne' h0
    exact lt_of_le_of_lt (measure_mono inter_subset_right) hI_lt
  by_cases h1 : 0 < π.fst (Atilde ∩ I_inf)
  · exact hfin hI_inf_meas h1 (ae_condY_compl_lt_erealInf_pos π hB_cdf)
  by_cases h2 : 0 < π.fst (Atilde ∩ I_sup)
  · exact hfin hI_sup_meas h2 (ae_condY_compl_gt_erealSup_pos π hB_cdf)
  by_cases h3 : ∃ x ∈ closure X, 0 < π.fst (Atilde ∩ {x})
  · obtain ⟨x, _, hx_pos⟩ := h3
    exact hfin (measurableSet_singleton x) hx_pos (ae_condY_compl_singleton_pos π x hB_cdf)
  by_cases h4 : ∃ x ∈ G, 0 < π.fst (Atilde ∩ Ioo x (nextGapPoint X x))
  · obtain ⟨x, hxG, hx_pos⟩ := h4
    exact hfin measurableSet_Ioo hx_pos
      (ae_condY_compl_Ioo_nextGapPoint_pos π hxG.2 hxG.1.2 hB_cdf)
  exfalso
  push Not at h1 h2 h3 h4
  have h0_inf : π.fst (Atilde ∩ I_inf) = 0 := le_antisymm h1 zero_le
  have h0_sup : π.fst (Atilde ∩ I_sup) = 0 := le_antisymm h2 zero_le
  have h0_cl : π.fst (Atilde ∩ closure X) = 0 := by
    have heq : Atilde ∩ closure X = ⋃ x ∈ closure X, Atilde ∩ {x} := by ext z; simp
    rw [heq]
    exact (measure_biUnion_null_iff hX).mpr fun x hx ↦ le_antisymm (h3 x hx) zero_le
  have h0_gaps : π.fst (Atilde ∩ ⋃ x ∈ G, Ioo x (nextGapPoint X x)) = 0 := by
    rw [inter_iUnion₂]
    exact (measure_biUnion_null_iff hG_cnt).mpr fun x hx ↦ le_antisymm (h4 x hx) zero_le
  have hcov : Atilde ⊆ (Atilde ∩ I_inf) ∪ (Atilde ∩ I_sup) ∪ (Atilde ∩ closure X) ∪
      (Atilde ∩ ⋃ x ∈ G, Ioo x (nextGapPoint X x)) := by
    intro z hz
    have hmem : z ∈ (univ : Set ℝ) := mem_univ z
    rw [univ_eq_gap_partition X] at hmem
    rcases hmem with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl ⟨hz, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hz, h⟩))
    · exact Or.inl (Or.inr ⟨hz, h⟩)
    · exact Or.inr ⟨hz, h⟩
  have hzero : π.fst Atilde = 0 := by
    refine le_antisymm ((measure_mono hcov).trans ?_) zero_le
    calc π.fst ((Atilde ∩ I_inf) ∪ (Atilde ∩ I_sup) ∪ (Atilde ∩ closure X) ∪
            (Atilde ∩ ⋃ x ∈ G, Ioo x (nextGapPoint X x)))
        ≤ π.fst ((Atilde ∩ I_inf) ∪ (Atilde ∩ I_sup) ∪ (Atilde ∩ closure X)) +
            π.fst (Atilde ∩ ⋃ x ∈ G, Ioo x (nextGapPoint X x)) := measure_union_le _ _
      _ ≤ π.fst ((Atilde ∩ I_inf) ∪ (Atilde ∩ I_sup)) + π.fst (Atilde ∩ closure X) +
            π.fst (Atilde ∩ ⋃ x ∈ G, Ioo x (nextGapPoint X x)) := by
          gcongr; exact measure_union_le _ _
      _ ≤ π.fst (Atilde ∩ I_inf) + π.fst (Atilde ∩ I_sup) + π.fst (Atilde ∩ closure X) +
            π.fst (Atilde ∩ ⋃ x ∈ G, Ioo x (nextGapPoint X x)) := by
          gcongr; exact measure_union_le _ _
      _ = 0 := by rw [h0_inf, h0_sup, h0_cl, h0_gaps]; simp
  exact hAtilde_pos.ne' hzero

end CountableClosureProposition

end Papers.arxiv_2508_02416
