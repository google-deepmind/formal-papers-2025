module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Shao, Chuan Yang, Xinyang Ye,
   "Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
   Dinkelbach Iteration", arXiv:2506.23131v1, https://arxiv.org/abs/2506.23131v1, DOI:
   https://doi.org/10.1137/25m1772393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23131.Subdifferential

/-!
# Subdifferentials of Weighted Median Deviation and the Dinkelbach Objective

Weighted median sets `weightedMedians`, extreme/interior/active coordinate partitions
`maxPosCoords`, `maxNegCoords`, `strictInnerCoords`, and `medianCoords`, exact full-vector and
coordinate-interval characterizations of `vecSubdiff (weightedMedianDev W) x`, and concrete
`directedPath3` subdifferential witnesses for `weightedMedianDev` and `dinkelbachQ` in Sihong Shao,
Chuan Yang, and Xinyang Ye, *Conductance Estimation in Digraphs: Submodular Transformation, Lovász
Extension, and Dinkelbach Iteration* (`arXiv:2506.23131v1`,
`article.tex`, Section 3.1), developed in
`namespace Papers.arxiv_2506_23131` on top of `Papers.arxiv_2506_23131.Subdifferential`.

## Main declarations

- **Weighted medians and coordinate partitions**: `weightedMedians`, `mem_weightedMedians_iff`,
  `weightedMedians_nonempty`, `mem_weightedMedians_iff_forall_le`, `maxPosCoords`, `maxNegCoords`,
  `strictInnerCoords`, `medianCoords`,
  `maxPosCoords_union_maxNegCoords_union_strictInnerCoords`.
- **Subdifferential of `weightedMedianDev`**: `medianImbalanceA`, `medianWeightB`,
  `medianSubgradAL`, `medianSubgradAR`, `mem_weightedMedians_iff_abs_le`,
  `mem_vecSubdiff_weightedMedianDev_iff`, `medianSubgradAL_le_medianSubgradAR`,
  `image_apply_vecSubdiff_weightedMedianDev`.
- **Non-vacuity witnesses**: `image_apply_vecSubdiff_weightedMedianDev_directedPath3`,
  `directedPath3_dinkelbachQ_subdiff_witnesses`.

## Source correspondence

- `article.tex`:
  - Section 3.1, subgradient combination and concrete
    realizability on `directedPath3`: `mem_vecSubdiff_dinkelbachQ_of_components` and Section 2
    below.
  - Section 3.1, characterization of `∂N(x)`: Section 1 below.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2506_23131

/-! ### 1. Exact subdifferential characterization of `weightedMedianDev` -/

section WeightedMedianDevSubdiff
variable {V : Type*} [Fintype V]

private lemma exists_abs_le_one_mul_eq {r B : ℝ} (hB : 0 ≤ B) (hr : |r| ≤ B) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧ θ * B = r := by
  by_cases hB0 : B = 0
  · subst hB0
    have hr0 : r = 0 := abs_eq_zero.mp (le_antisymm hr (abs_nonneg r))
    exact ⟨0, by norm_num, by simp [hr0]⟩
  · have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    refine ⟨r / B, ?_, div_mul_cancel₀ r hB0⟩
    rw [abs_div, abs_of_pos hB_pos, div_le_one hB_pos]
    exact hr

omit [Fintype V] in
private lemma exists_pos_step_lt_abs (s : Finset V) (g : V → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ j ∈ s, g j ≠ 0 → 2 * t < |g j| := by
  let sne := s.filter fun j ↦ g j ≠ 0
  by_cases hne : sne.Nonempty
  · let m := sne.inf' hne fun j ↦ |g j|
    have hm : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j hj ↦
      abs_pos.mpr (Finset.mem_filter.mp hj).2
    refine ⟨m / 3, by positivity, fun j hjs hj0 ↦ ?_⟩
    have hle : m ≤ |g j| := Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hjs, hj0⟩)
    linarith
  · refine ⟨1, zero_lt_one,
      fun j hjs hj0 ↦ False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨hjs, hj0⟩⟩)⟩

/-- Set of weighted medians `{α : ℝ | ∑_i d_i |x_i - α| = weightedMedianDev W x}` attaining the
weighted median deviation infimum. -/
def weightedMedians (W : Matrix V V ℝ) (x : V → ℝ) : Set ℝ :=
  {α | (∑ i, totalDegree W i * |x i - α|) = weightedMedianDev W x}

theorem weightedMedians_def (W : Matrix V V ℝ) (x : V → ℝ) :
    weightedMedians W x =
      {α | (∑ i, totalDegree W i * |x i - α|) = weightedMedianDev W x} := by rfl

@[simp, grind =] theorem mem_weightedMedians_iff {W : Matrix V V ℝ} {x : V → ℝ} {α : ℝ} :
    α ∈ weightedMedians W x ↔ (∑ i, totalDegree W i * |x i - α|) = weightedMedianDev W x := by
  rfl

/-- For a nonnegative weight matrix `W`, `weightedMedians W x` is nonempty at every `x`. -/
theorem weightedMedians_nonempty {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (x : V → ℝ) :
    (weightedMedians W x).Nonempty := by
  obtain ⟨c, _, hc⟩ := exists_eq_weightedMedianDev hW x
  exact ⟨c, mem_weightedMedians_iff.mpr hc⟩

/-- Global optimality characterization of `weightedMedians W x` under `IsNonnegWeightMatrix`. -/
theorem mem_weightedMedians_iff_forall_le {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {x : V → ℝ} {α : ℝ} :
    α ∈ weightedMedians W x ↔
      ∀ β : ℝ, (∑ i, totalDegree W i * |x i - α|) ≤ ∑ i, totalDegree W i * |x i - β| := by
  rw [mem_weightedMedians_iff]
  refine ⟨fun hα β ↦ hα.trans_le (weightedMedianDev_le hW x β), fun h ↦
    le_antisymm ?_ (weightedMedianDev_le hW x α)⟩
  rw [weightedMedianDev_def]
  exact le_csInf (Set.univ_nonempty.image _) fun _ ⟨β, _, hβ⟩ ↦ hβ ▸ h β

/-- Positive extreme-coordinate set `S^+(x) = {i : V | x i = ‖x‖}`. -/
noncomputable def maxPosCoords (x : V → ℝ) : Finset V := Finset.univ.filter fun i ↦ x i = ‖x‖
theorem maxPosCoords_def (x : V → ℝ) :
    maxPosCoords x = Finset.univ.filter fun i ↦ x i = ‖x‖ := by rfl
@[simp, grind =] theorem mem_maxPosCoords_iff {x : V → ℝ} {i : V} :
    i ∈ maxPosCoords x ↔ x i = ‖x‖ := by
  simp only [maxPosCoords_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Negative extreme-coordinate set `S^-(x) = {i : V | x i = -‖x‖}`. -/
noncomputable def maxNegCoords (x : V → ℝ) : Finset V := Finset.univ.filter fun i ↦ x i = -‖x‖
theorem maxNegCoords_def (x : V → ℝ) :
    maxNegCoords x = Finset.univ.filter fun i ↦ x i = -‖x‖ := by rfl
@[simp, grind =] theorem mem_maxNegCoords_iff {x : V → ℝ} {i : V} :
    i ∈ maxNegCoords x ↔ x i = -‖x‖ := by
  simp only [maxNegCoords_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Strictly interior coordinate set `S^<(x) = {i : V | |x i| < ‖x‖}`. -/
noncomputable def strictInnerCoords (x : V → ℝ) : Finset V :=
  Finset.univ.filter fun i ↦ |x i| < ‖x‖
theorem strictInnerCoords_def (x : V → ℝ) :
    strictInnerCoords x = Finset.univ.filter fun i ↦ |x i| < ‖x‖ := by rfl
@[simp, grind =] theorem mem_strictInnerCoords_iff {x : V → ℝ} {i : V} :
    i ∈ strictInnerCoords x ↔ |x i| < ‖x‖ := by
  simp only [strictInnerCoords_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Active median-coordinate set `S^α(x) = {i : V | x i = α}`. -/
noncomputable def medianCoords (x : V → ℝ) (α : ℝ) : Finset V :=
  Finset.univ.filter fun i ↦ x i = α
theorem medianCoords_def (x : V → ℝ) (α : ℝ) :
    medianCoords x α = Finset.univ.filter fun i ↦ x i = α := by rfl
@[simp, grind =] theorem mem_medianCoords_iff {x : V → ℝ} {α : ℝ} {i : V} :
    i ∈ medianCoords x α ↔ x i = α := by
  simp only [medianCoords_def, Finset.mem_filter, Finset.mem_univ, true_and]

theorem disjoint_maxPosCoords_strictInnerCoords (x : V → ℝ) :
    Disjoint (maxPosCoords x) (strictInnerCoords x) :=
  Finset.disjoint_left.mpr fun i hp hi ↦ by
    have hp' := mem_maxPosCoords_iff.mp hp
    have hi' := mem_strictInnerCoords_iff.mp hi
    rw [hp', abs_of_nonneg (norm_nonneg x)] at hi'
    exact lt_irrefl _ hi'

theorem disjoint_maxNegCoords_strictInnerCoords (x : V → ℝ) :
    Disjoint (maxNegCoords x) (strictInnerCoords x) :=
  Finset.disjoint_left.mpr fun i hn hi ↦ by
    have hn' := mem_maxNegCoords_iff.mp hn
    have hi' := mem_strictInnerCoords_iff.mp hi
    rw [hn', abs_neg, abs_of_nonneg (norm_nonneg x)] at hi'
    exact lt_irrefl _ hi'

/-- When `0 < ‖x‖`, `maxPosCoords x` and `maxNegCoords x` are disjoint. -/
theorem disjoint_maxPosCoords_maxNegCoords {x : V → ℝ} (hx : 0 < ‖x‖) :
    Disjoint (maxPosCoords x) (maxNegCoords x) :=
  Finset.disjoint_left.mpr fun i hp hn ↦ by
    linarith [mem_maxPosCoords_iff.mp hp, mem_maxNegCoords_iff.mp hn]

/-- Every coordinate belongs to `maxPosCoords x`, `maxNegCoords x`, or `strictInnerCoords x`. -/
theorem mem_maxPosCoords_or_maxNegCoords_or_strictInnerCoords (x : V → ℝ) (i : V) :
    i ∈ maxPosCoords x ∨ i ∈ maxNegCoords x ∨ i ∈ strictInnerCoords x := by
  have hle : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inr (Or.inr (mem_strictInnerCoords_iff.mpr hlt))
  · rcases eq_or_eq_neg_of_abs_eq heq with hp | hn
    · exact Or.inl (mem_maxPosCoords_iff.mpr hp)
    · exact Or.inr (Or.inl (mem_maxNegCoords_iff.mpr hn))

/-- Covering identity `maxPosCoords x ∪ maxNegCoords x ∪ strictInnerCoords x = Finset.univ`. -/
theorem maxPosCoords_union_maxNegCoords_union_strictInnerCoords [DecidableEq V] (x : V → ℝ) :
    maxPosCoords x ∪ maxNegCoords x ∪ strictInnerCoords x = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true, or_assoc]
  exact mem_maxPosCoords_or_maxNegCoords_or_strictInnerCoords x i

/-- Strict degree imbalance `A = ∑_{x_i < α} d_i - ∑_{x_i > α} d_i` across threshold `α`. -/
noncomputable def medianImbalanceA (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i ↦ x i < α), totalDegree W i) -
    ∑ i ∈ Finset.univ.filter (fun i ↦ α < x i), totalDegree W i
theorem medianImbalanceA_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    medianImbalanceA W x α =
      (∑ i ∈ Finset.univ.filter (fun i ↦ x i < α), totalDegree W i) -
        ∑ i ∈ Finset.univ.filter (fun i ↦ α < x i), totalDegree W i := by rfl

/-- Total degree weight `B = ∑_{i ∈ medianCoords x α} d_i` on the active median coordinates. -/
noncomputable def medianWeightB (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) : ℝ :=
  ∑ i ∈ medianCoords x α, totalDegree W i
theorem medianWeightB_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    medianWeightB W x α = ∑ i ∈ medianCoords x α, totalDegree W i := by rfl
theorem medianWeightB_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (x : V → ℝ)
    (α : ℝ) : 0 ≤ medianWeightB W x α := by
  rw [medianWeightB_def]
  exact Finset.sum_nonneg fun i _ ↦ totalDegree_nonneg hW i

/-- Lower endpoint `a_i^L` of the `i`-th coordinate projection of
`vecSubdiff (weightedMedianDev W) x` with respect to a weighted median `α`. -/
noncomputable def medianSubgradAL (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (i : V) : ℝ := by
  classical
  exact if i ∈ medianCoords x α then
    if 2 ≤ (medianCoords x α).card then
      max (medianImbalanceA W x α - medianWeightB W x α + totalDegree W i) (-totalDegree W i)
    else medianImbalanceA W x α
  else totalDegree W i * posSign (x i - α)
theorem medianSubgradAL_def [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    medianSubgradAL W x α = fun i ↦
      if i ∈ medianCoords x α then
        if 2 ≤ (medianCoords x α).card then
          max (medianImbalanceA W x α - medianWeightB W x α + totalDegree W i) (-totalDegree W i)
        else medianImbalanceA W x α
      else totalDegree W i * posSign (x i - α) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[simp, grind =] theorem medianSubgradAL_apply [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ)
    (α : ℝ) (i : V) :
    medianSubgradAL W x α i =
      if i ∈ medianCoords x α then
        if 2 ≤ (medianCoords x α).card then
          max (medianImbalanceA W x α - medianWeightB W x α + totalDegree W i) (-totalDegree W i)
        else medianImbalanceA W x α
      else totalDegree W i * posSign (x i - α) :=
  congrFun (medianSubgradAL_def W x α) i

/-- Upper endpoint `a_i^R` of the `i`-th coordinate projection of
`vecSubdiff (weightedMedianDev W) x` with respect to a weighted median `α`. -/
noncomputable def medianSubgradAR (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (i : V) : ℝ := by
  classical
  exact if i ∈ medianCoords x α then
    if 2 ≤ (medianCoords x α).card then
      min (medianImbalanceA W x α + medianWeightB W x α - totalDegree W i) (totalDegree W i)
    else medianImbalanceA W x α
  else totalDegree W i * posSign (x i - α)
theorem medianSubgradAR_def [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    medianSubgradAR W x α = fun i ↦
      if i ∈ medianCoords x α then
        if 2 ≤ (medianCoords x α).card then
          min (medianImbalanceA W x α + medianWeightB W x α - totalDegree W i) (totalDegree W i)
        else medianImbalanceA W x α
      else totalDegree W i * posSign (x i - α) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[simp, grind =] theorem medianSubgradAR_apply [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ)
    (α : ℝ) (i : V) :
    medianSubgradAR W x α i =
      if i ∈ medianCoords x α then
        if 2 ≤ (medianCoords x α).card then
          min (medianImbalanceA W x α + medianWeightB W x α - totalDegree W i) (totalDegree W i)
        else medianImbalanceA W x α
      else totalDegree W i * posSign (x i - α) :=
  congrFun (medianSubgradAR_def W x α) i

private lemma sum_split_lt_eq_gt (x : V → ℝ) (α : ℝ) (f : V → ℝ) :
    (∑ i, f i) = (∑ i ∈ Finset.univ.filter (fun i ↦ x i < α), f i) +
      (∑ i ∈ medianCoords x α, f i) +
      ∑ i ∈ Finset.univ.filter (fun i ↦ α < x i), f i := by
  simp only [medianCoords_def, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (x i) α with h | h | h
  · have h1 : ¬ (x i = α) := h.ne
    have h2 : ¬ (α < x i) := not_lt.mpr h.le
    simp [h, h1, h2]
  · simp [h]
  · have h1 : ¬ (x i < α) := not_lt.mpr h.le
    have h2 : ¬ (x i = α) := h.ne'
    simp [h, h1, h2]

/-- Exact weighted-median criterion: for a nonnegative weight matrix `W`,
`α ∈ weightedMedians W x` if and only if `|medianImbalanceA W x α| ≤ medianWeightB W x α`. -/
theorem mem_weightedMedians_iff_abs_le {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {x : V → ℝ} {α : ℝ} :
    α ∈ weightedMedians W x ↔ |medianImbalanceA W x α| ≤ medianWeightB W x α := by
  rw [mem_weightedMedians_iff_forall_le hW]
  refine ⟨fun hmin ↦ ?_, fun habs β ↦ ?_⟩
  · obtain ⟨t, ht_pos, ht_lt⟩ := exists_pos_step_lt_abs Finset.univ (fun i ↦ x i - α)
    have hstep : ∀ δ : ℝ, |δ| = t →
        0 ≤ medianImbalanceA W x α * δ + medianWeightB W x α * t := fun δ hδ ↦ by
      have hle := sub_nonneg.mpr (hmin (α + δ))
      rw [← Finset.sum_sub_distrib,
        sum_split_lt_eq_gt x α
          (fun i ↦ totalDegree W i * |x i - (α + δ)| - totalDegree W i * |x i - α|)] at hle
      have hlt_sum : (∑ i ∈ Finset.univ.filter (fun i ↦ x i < α),
          (totalDegree W i * |x i - (α + δ)| - totalDegree W i * |x i - α|)) =
          (∑ i ∈ Finset.univ.filter (fun i ↦ x i < α), totalDegree W i) * δ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hxi : x i < α := (Finset.mem_filter.mp hi).2
        have hsmall : t < α - x i := by
          have h2 := ht_lt i (Finset.mem_univ i) (sub_ne_zero.mpr hxi.ne)
          rw [abs_of_neg (sub_neg.mpr hxi)] at h2
          linarith
        have hneg : x i - (α + δ) < 0 := by
          have hd := (abs_lt.mp (hδ.trans_lt hsmall)).1
          linarith
        rw [abs_of_neg hneg, abs_of_neg (sub_neg.mpr hxi)]; ring
      have heq_sum : (∑ i ∈ medianCoords x α,
          (totalDegree W i * |x i - (α + δ)| - totalDegree W i * |x i - α|)) =
          medianWeightB W x α * t := by
        rw [medianWeightB_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hxi : x i = α := mem_medianCoords_iff.mp hi
        have hsub : α - (α + δ) = -δ := by ring
        rw [hxi, sub_self, abs_zero, mul_zero, sub_zero, hsub, abs_neg, hδ]
      have hgt_sum : (∑ i ∈ Finset.univ.filter (fun i ↦ α < x i),
          (totalDegree W i * |x i - (α + δ)| - totalDegree W i * |x i - α|)) =
          (∑ i ∈ Finset.univ.filter (fun i ↦ α < x i), totalDegree W i) * (-δ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hxi : α < x i := (Finset.mem_filter.mp hi).2
        have hsmall : t < x i - α := by
          have h2 := ht_lt i (Finset.mem_univ i) (sub_ne_zero.mpr hxi.ne')
          rw [abs_of_pos (sub_pos.mpr hxi)] at h2
          linarith
        have hpos : 0 < x i - (α + δ) := by
          have hd := (abs_lt.mp (hδ.trans_lt hsmall)).2
          linarith
        rw [abs_of_pos hpos, abs_of_pos (sub_pos.mpr hxi)]; ring
      rw [hlt_sum, heq_sum, hgt_sum] at hle
      rw [medianImbalanceA_def]
      linarith
    have hp := hstep t (abs_of_pos ht_pos)
    have hm := hstep (-t) (by rw [abs_neg, abs_of_pos ht_pos])
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · let δ := β - α
    suffices hdiff : 0 ≤ ∑ i, (totalDegree W i * |x i - β| - totalDegree W i * |x i - α|) by
      rw [Finset.sum_sub_distrib] at hdiff; linarith
    rw [sum_split_lt_eq_gt x α]
    have hlt_ge : (∑ i ∈ Finset.univ.filter (fun i ↦ x i < α), totalDegree W i) * δ ≤
        ∑ i ∈ Finset.univ.filter (fun i ↦ x i < α),
          (totalDegree W i * |x i - β| - totalDegree W i * |x i - α|) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hxi : x i < α := (Finset.mem_filter.mp hi).2
      have h1 : δ ≤ |x i - β| - |x i - α| := by
        rw [abs_of_neg (sub_neg.mpr hxi)]
        have hn := neg_le_abs (x i - β)
        dsimp only [δ]; linarith
      exact (mul_le_mul_of_nonneg_left h1 (totalDegree_nonneg hW i)).trans_eq (mul_sub _ _ _)
    have heq_eq : (∑ i ∈ medianCoords x α,
        (totalDegree W i * |x i - β| - totalDegree W i * |x i - α|)) =
        medianWeightB W x α * |δ| := by
      rw [medianWeightB_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hxi : x i = α := mem_medianCoords_iff.mp hi
      rw [hxi, sub_self, abs_zero, mul_zero, sub_zero, abs_sub_comm]
    have hgt_ge : (∑ i ∈ Finset.univ.filter (fun i ↦ α < x i), totalDegree W i) * (-δ) ≤
        ∑ i ∈ Finset.univ.filter (fun i ↦ α < x i),
          (totalDegree W i * |x i - β| - totalDegree W i * |x i - α|) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hxi : α < x i := (Finset.mem_filter.mp hi).2
      have h1 : -δ ≤ |x i - β| - |x i - α| := by
        rw [abs_of_pos (sub_pos.mpr hxi)]
        have hp := le_abs_self (x i - β)
        dsimp only [δ]; linarith
      exact (mul_le_mul_of_nonneg_left h1 (totalDegree_nonneg hW i)).trans_eq (mul_sub _ _ _)
    have hprod : -medianImbalanceA W x α * δ ≤ medianWeightB W x α * |δ| := by
      calc
        -medianImbalanceA W x α * δ
            ≤ |-medianImbalanceA W x α| * |δ| := mul_le_abs_mul_abs _ _
        _ = |medianImbalanceA W x α| * |δ| := by rw [abs_neg]
        _ ≤ medianWeightB W x α * |δ| := mul_le_mul_of_nonneg_right habs (abs_nonneg δ)
    rw [heq_eq]
    have hA_mul : medianImbalanceA W x α * δ =
        (∑ i ∈ Finset.univ.filter (fun i ↦ x i < α), totalDegree W i) * δ +
          (∑ i ∈ Finset.univ.filter (fun i ↦ α < x i), totalDegree W i) * (-δ) := by
      rw [medianImbalanceA_def]; ring
    linarith

private lemma sum_eq_sub_medianImbalanceA {W : Matrix V V ℝ} {x v : V → ℝ} {α : ℝ}
    (hoff : ∀ i ∉ medianCoords x α, v i = totalDegree W i * posSign (x i - α)) :
    ∑ i, v i = (∑ i ∈ medianCoords x α, v i) - medianImbalanceA W x α := by
  rw [sum_split_lt_eq_gt x α v, medianImbalanceA_def]
  have hlt : (∑ i ∈ Finset.univ.filter (fun i ↦ x i < α), v i) =
      -∑ i ∈ Finset.univ.filter (fun i ↦ x i < α), totalDegree W i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hxi : x i < α := (Finset.mem_filter.mp hi).2
    have hni : i ∉ medianCoords x α := fun hm ↦ hxi.ne (mem_medianCoords_iff.mp hm)
    rw [hoff i hni, posSign_of_neg (sub_neg.mpr hxi), mul_neg_one]
  have hgt : (∑ i ∈ Finset.univ.filter (fun i ↦ α < x i), v i) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ α < x i), totalDegree W i :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hxi : α < x i := (Finset.mem_filter.mp hi).2
      have hni : i ∉ medianCoords x α := fun hm ↦ hxi.ne' (mem_medianCoords_iff.mp hm)
      rw [hoff i hni, posSign_of_pos (sub_pos.mpr hxi), mul_one]
  rw [hlt, hgt]; ring

/-- Exact full-vector characterization of `vecSubdiff (weightedMedianDev W) x` with respect to any
weighted median `α ∈ weightedMedians W x` under `IsNonnegWeightMatrix`. -/
theorem mem_vecSubdiff_weightedMedianDev_iff {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x) (v : V → ℝ) :
    v ∈ vecSubdiff (weightedMedianDev W) x ↔
      (∀ i ∉ medianCoords x α, v i = totalDegree W i * posSign (x i - α)) ∧
        (∀ i ∈ medianCoords x α, |v i| ≤ totalDegree W i) ∧
        ∑ i ∈ medianCoords x α, v i = medianImbalanceA W x α := by
  rw [mem_vecSubdiff_weightedMedianDev_iff_homog]
  refine ⟨fun ⟨hx, hle⟩ ↦ ?_, fun ⟨hoff, hmed, hsum⟩ ↦ ?_⟩
  · have hsum0 : ∑ i, v i = 0 := by
      have h1 := hle (fun _ ↦ 1)
      have h2 := hle (fun _ ↦ -1)
      rw [weightedMedianDev_const W 1, dotProduct] at h1
      rw [weightedMedianDev_const W (-1), dotProduct] at h2
      simp only [one_mul, neg_one_mul, Finset.sum_neg_distrib] at h1 h2
      linarith
    have habs_all : ∀ i, |v i| ≤ totalDegree W i := fun i ↦ by
      classical
      have hsign_le : ∀ s : ℝ, |s| = 1 → s * v i ≤ totalDegree W i := fun s hs ↦ by
        let y : V → ℝ := fun k ↦ if k = i then s else 0
        have hy := (hle y).trans (weightedMedianDev_le hW y 0)
        have hd : y ⬝ᵥ v = s * v i := by simp [y, dotProduct, ite_mul]
        have hr : (∑ k, totalDegree W k * |y k - 0|) = totalDegree W i := by
          have hterm : ∀ k, totalDegree W k * |y k - 0| = if k = i then totalDegree W k else 0 :=
            fun k ↦ by dsimp only [y]; split_ifs <;> simp [hs]
          simp_rw [hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        linarith
      exact abs_le.mpr ⟨by linarith [hsign_le (-1) (by norm_num)],
        by linarith [hsign_le 1 (by norm_num)]⟩
    have hdiff0 : ∑ i, (totalDegree W i * |x i - α| - (x i - α) * v i) = 0 := by
      rw [Finset.sum_sub_distrib, mem_weightedMedians_iff.mp hα]
      have hxv : (∑ i, (x i - α) * v i) = x ⬝ᵥ v - α * ∑ i, v i := by
        simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hxv, hx, hsum0, mul_zero, sub_zero, sub_self]
    have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset V),
        0 ≤ totalDegree W i * |x i - α| - (x i - α) * v i := fun i _ ↦ by
      have hprod : (x i - α) * v i ≤ totalDegree W i * |x i - α| := by
        calc
          (x i - α) * v i ≤ |x i - α| * |v i| := mul_le_abs_mul_abs _ _
          _ ≤ |x i - α| * totalDegree W i :=
              mul_le_mul_of_nonneg_left (habs_all i) (abs_nonneg _)
          _ = totalDegree W i * |x i - α| := mul_comm _ _
      linarith
    have hterm_eq : ∀ i, (x i - α) * v i = totalDegree W i * |x i - α| := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff0 i (Finset.mem_univ i)
      linarith
    have hoff : ∀ i ∉ medianCoords x α, v i = totalDegree W i * posSign (x i - α) :=
      fun i hi ↦ by
        have hne : x i - α ≠ 0 := sub_ne_zero.mpr (mt mem_medianCoords_iff.mpr hi)
        have heq := hterm_eq i
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [abs_of_neg hlt] at heq; rw [posSign_of_neg hlt]
          exact mul_left_cancel₀ hne (by linarith)
        · rw [abs_of_pos hgt] at heq; rw [posSign_of_pos hgt]
          exact mul_left_cancel₀ hne (by linarith)
    refine ⟨hoff, fun i _ ↦ habs_all i, ?_⟩
    have htot := sum_eq_sub_medianImbalanceA hoff
    linarith
  · have hsum0 : ∑ i, v i = 0 := by
      rw [sum_eq_sub_medianImbalanceA hoff, hsum, sub_self]
    have habs_all : ∀ i, |v i| ≤ totalDegree W i := fun i ↦ by
      by_cases hi : i ∈ medianCoords x α
      · exact hmed i hi
      · rw [hoff i hi, abs_mul, abs_posSign, mul_one, abs_of_nonneg (totalDegree_nonneg hW i)]
    refine ⟨?_, fun y ↦ ?_⟩
    · have hxv : x ⬝ᵥ v = ∑ i, (x i - α) * v i := by
        have hsplit : (∑ i, (x i - α) * v i) = x ⬝ᵥ v - α * ∑ i, v i := by
          simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsplit, hsum0, mul_zero, sub_zero]
      rw [hxv, ← mem_weightedMedians_iff.mp hα]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ medianCoords x α
      · rw [mem_medianCoords_iff.mp hi, sub_self, zero_mul, abs_zero, mul_zero]
      · rw [hoff i hi]
        calc
          (x i - α) * (totalDegree W i * posSign (x i - α))
              = totalDegree W i * ((x i - α) * posSign (x i - α)) := by ring
          _ = totalDegree W i * |x i - α| := by rw [mul_posSign_self]
    · obtain ⟨β, hβ⟩ := weightedMedians_nonempty hW y
      have hyv : y ⬝ᵥ v = ∑ i, (y i - β) * v i := by
        have hsplit : (∑ i, (y i - β) * v i) = y ⬝ᵥ v - β * ∑ i, v i := by
          simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsplit, hsum0, mul_zero, sub_zero]
      rw [hyv, ← mem_weightedMedians_iff.mp hβ]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        (y i - β) * v i ≤ |y i - β| * |v i| := mul_le_abs_mul_abs _ _
        _ ≤ |y i - β| * totalDegree W i :=
            mul_le_mul_of_nonneg_left (habs_all i) (abs_nonneg _)
        _ = totalDegree W i * |y i - β| := mul_comm _ _

/-- For any nonnegative weight matrix `W` and `α ∈ weightedMedians W x`,
`medianSubgradAL W x α i ≤ medianSubgradAR W x α i` at every coordinate `i`. -/
theorem medianSubgradAL_le_medianSubgradAR {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x) (i : V) :
    medianSubgradAL W x α i ≤ medianSubgradAR W x α i := by
  classical
  rw [medianSubgradAL_apply, medianSubgradAR_apply]
  split_ifs with hi hcard
  · have habs := (mem_weightedMedians_iff_abs_le hW).mp hα
    obtain ⟨hA_lo, hA_hi⟩ := abs_le.mp habs
    have hdi : 0 ≤ totalDegree W i := totalDegree_nonneg hW i
    have hB_erase : 0 ≤ medianWeightB W x α - totalDegree W i := by
      have hsplit : medianWeightB W x α =
          totalDegree W i + ∑ j ∈ (medianCoords x α).erase i, totalDegree W j := by
        rw [medianWeightB_def, Finset.add_sum_erase _ _ hi]
      have hrem : 0 ≤ ∑ j ∈ (medianCoords x α).erase i, totalDegree W j :=
        Finset.sum_nonneg fun j _ ↦ totalDegree_nonneg hW j
      linarith
    exact max_le (le_min (by linarith) (by linarith)) (le_min (by linarith) (by linarith))
  · exact le_rfl
  · exact le_rfl

/-- Exact coordinate projection of `vecSubdiff (weightedMedianDev W) x`: for any nonnegative weight
matrix `W` and weighted median `α ∈ weightedMedians W x`,
`(fun v ↦ v i) '' vecSubdiff (weightedMedianDev W) x =
Set.Icc (medianSubgradAL W x α i) (medianSubgradAR W x α i)`. -/
theorem image_apply_vecSubdiff_weightedMedianDev {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x) (i : V) :
    (fun v ↦ v i) '' vecSubdiff (weightedMedianDev W) x =
      Set.Icc (medianSubgradAL W x α i) (medianSubgradAR W x α i) := by
  classical
  have habs := (mem_weightedMedians_iff_abs_le hW).mp hα
  rw [medianSubgradAL_apply, medianSubgradAR_apply]
  split_ifs with hi hcard
  · refine Set.Subset.antisymm ?_ fun z hz ↦ ?_
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨_, hmed, hsum⟩ := (mem_vecSubdiff_weightedMedianDev_iff hW hα v).mp hv
      have hvi : -totalDegree W i ≤ v i ∧ v i ≤ totalDegree W i := abs_le.mp (hmed i hi)
      have hB_split : medianWeightB W x α - totalDegree W i =
          ∑ j ∈ (medianCoords x α).erase i, totalDegree W j := by
        have h := Finset.add_sum_erase (medianCoords x α) (totalDegree W) hi
        rw [← medianWeightB_def] at h; linarith
      have hrem_abs : |medianImbalanceA W x α - v i| ≤
          medianWeightB W x α - totalDegree W i := by
        have hsum_er : medianImbalanceA W x α - v i =
            ∑ j ∈ (medianCoords x α).erase i, v j := by
          have h := Finset.add_sum_erase (medianCoords x α) v hi
          linarith
        rw [hsum_er, hB_split]
        exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j hj ↦ hmed j (Finset.mem_of_mem_erase hj)
      obtain ⟨hr_lo, hr_hi⟩ := abs_le.mp hrem_abs
      exact ⟨max_le_iff.mpr ⟨by linarith, hvi.1⟩, le_min_iff.mpr ⟨by linarith, hvi.2⟩⟩
    · have hz_lo := max_le_iff.mp hz.1
      have hz_hi := le_min_iff.mp hz.2
      let B' : ℝ := ∑ j ∈ (medianCoords x α).erase i, totalDegree W j
      have hB_eq : medianWeightB W x α - totalDegree W i = B' := by
        have h := Finset.add_sum_erase (medianCoords x α) (totalDegree W) hi
        rw [← medianWeightB_def] at h; linarith
      have hB'_nonneg : 0 ≤ B' := Finset.sum_nonneg fun j _ ↦ totalDegree_nonneg hW j
      have hrem_le : |medianImbalanceA W x α - z| ≤ B' :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨θ, hθ, hθB⟩ := exists_abs_le_one_mul_eq hB'_nonneg hrem_le
      let v : V → ℝ := fun j ↦
        if j ∈ medianCoords x α then
          if j = i then z else θ * totalDegree W j
        else totalDegree W j * posSign (x j - α)
      refine ⟨v, (mem_vecSubdiff_weightedMedianDev_iff hW hα v).mpr ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j hj; dsimp only [v]; simp [hj]
      · intro j hj; dsimp only [v]; simp only [hj, ↓reduceIte]
        split_ifs with hji
        · subst hji; exact abs_le.mpr ⟨hz_lo.2, hz_hi.2⟩
        · rw [abs_mul, abs_of_nonneg (totalDegree_nonneg hW j)]
          exact (mul_le_mul_of_nonneg_right hθ (totalDegree_nonneg hW j)).trans_eq (one_mul _)
      · rw [← Finset.add_sum_erase _ v hi]
        have hvi : v i = z := by dsimp only [v]; simp [hi]
        have hver : ∑ j ∈ (medianCoords x α).erase i, v j = θ * B' := by
          dsimp only [B']; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_med : j ∈ medianCoords x α := Finset.mem_of_mem_erase hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          dsimp only [v]; simp [hj_med, hji]
        linarith
      · dsimp only [v]; simp [hi]
  · have hcard1 : (medianCoords x α).card = 1 := by
      have hpos : 0 < (medianCoords x α).card := Finset.card_pos.mpr ⟨i, hi⟩
      omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
    have hai : i = a := Finset.mem_singleton.mp (ha_eq ▸ hi)
    have hmed_eq : medianCoords x α = {i} := hai ▸ ha_eq
    rw [Set.Icc_self]
    ext z
    simp only [Set.mem_image, mem_vecSubdiff_weightedMedianDev_iff hW hα, hmed_eq,
      Finset.mem_singleton, Finset.sum_singleton, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨v, ⟨_, _, hsum⟩, rfl⟩; exact hsum
    · have hB_eq : medianWeightB W x α = totalDegree W i := by
        rw [medianWeightB_def, hmed_eq, Finset.sum_singleton]
      let v : V → ℝ := fun j ↦
        if j = i then medianImbalanceA W x α else totalDegree W j * posSign (x j - α)
      refine ⟨v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j hj; dsimp only [v]; simp [hj]
      · intro j hj; subst hj; dsimp only [v]; simp only [↓reduceIte]; exact hB_eq ▸ habs
      · dsimp only [v]; simp
      · dsimp only [v]; simp [hz]
  · rw [Set.Icc_self]
    ext z
    simp only [Set.mem_image, mem_vecSubdiff_weightedMedianDev_iff hW hα, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨v, ⟨hoff, _, _⟩, rfl⟩
      exact hoff i hi
    · obtain ⟨θ, hθ, hθB⟩ := exists_abs_le_one_mul_eq (medianWeightB_nonneg hW x α) habs
      let v : V → ℝ := fun j ↦
        if j ∈ medianCoords x α then θ * totalDegree W j
        else totalDegree W j * posSign (x j - α)
      refine ⟨v, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro j hj; dsimp only [v]; simp [hj]
      · intro j hj; dsimp only [v]; simp only [hj, ↓reduceIte]
        rw [abs_mul, abs_of_nonneg (totalDegree_nonneg hW j)]
        exact (mul_le_mul_of_nonneg_right hθ (totalDegree_nonneg hW j)).trans_eq (one_mul _)
      · have hsum_med : ∑ j ∈ medianCoords x α, v j = θ * medianWeightB W x α := by
          rw [medianWeightB_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp only [v]; simp [hj]
        exact hsum_med.trans hθB
      · dsimp only [v]; simp [hi, hz]

end WeightedMedianDevSubdiff

/-! ### 2. Concrete non-vacuity witnesses on `Fin 3` -/

section Witnesses

private lemma directedPath3_totalDegree_vals :
    totalDegree directedPath3 0 = 1 ∧ totalDegree directedPath3 1 = 2 ∧
      totalDegree directedPath3 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
      norm_num [directedPath3_apply]

/-- Nontrivial interval subdifferential witness for `weightedMedianDev` on `directedPath3`: at
`x = ![0, 0, 1]`, `0 ∈ weightedMedians directedPath3 x`, `1 ∉ weightedMedians directedPath3 x`,
and `(∂N(x))_0 = Set.Icc (-1) 1`. -/
theorem image_apply_vecSubdiff_weightedMedianDev_directedPath3 :
    (0 : ℝ) ∈ weightedMedians directedPath3 (![(0 : ℝ), 0, 1]) ∧
      (1 : ℝ) ∉ weightedMedians directedPath3 (![(0 : ℝ), 0, 1]) ∧
      (fun v ↦ v 0) '' vecSubdiff (weightedMedianDev directedPath3) (![(0 : ℝ), 0, 1]) =
        Set.Icc (-1) 1 := by
  obtain ⟨ht0, ht1, ht2⟩ := directedPath3_totalDegree_vals
  let x : Fin 3 → ℝ := ![(0 : ℝ), 0, 1]
  have hmed0 : medianCoords x 0 = {0, 1} := by ext j; fin_cases j <;> simp [x]
  have hA0 : medianImbalanceA directedPath3 x 0 = -1 := by
    rw [medianImbalanceA_def, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three,
      Fin.sum_univ_three, ht0, ht1, ht2]
    norm_num [x]
  have hB0 : medianWeightB directedPath3 x 0 = 3 := by
    rw [medianWeightB_def, hmed0, Finset.sum_pair (by decide), ht0, ht1]; norm_num
  have h0_mem : (0 : ℝ) ∈ weightedMedians directedPath3 x := by
    rw [mem_weightedMedians_iff_abs_le directedPath3_properties.1, hA0, hB0]
    norm_num
  have h1_notMem : (1 : ℝ) ∉ weightedMedians directedPath3 x := by
    rw [mem_weightedMedians_iff_abs_le directedPath3_properties.1]
    have hmed1 : medianCoords x 1 = {2} := by ext j; fin_cases j <;> simp [x]
    have hA1 : medianImbalanceA directedPath3 x 1 = 3 := by
      rw [medianImbalanceA_def, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three,
        Fin.sum_univ_three, ht0, ht1, ht2]
      norm_num [x]
    have hB1 : medianWeightB directedPath3 x 1 = 1 := by
      rw [medianWeightB_def, hmed1, Finset.sum_singleton, ht2]
    rw [hA1, hB1]; norm_num
  refine ⟨h0_mem, h1_notMem, ?_⟩
  rw [image_apply_vecSubdiff_weightedMedianDev directedPath3_properties.1 h0_mem 0]
  have hcard : (medianCoords x 0).card = 2 := by rw [hmed0]; decide
  have h0_in : (0 : Fin 3) ∈ medianCoords x 0 := by rw [hmed0]; simp
  rw [medianSubgradAL_apply, medianSubgradAR_apply]
  simp only [h0_in, hcard, le_refl, ↓reduceIte, hA0, hB0, ht0]
  norm_num

/-- Non-vacuity and separation witnesses for `vecSubdiff (dinkelbachQ directedPath3 1)` at
`x = ![0, 0, 1]`: exhibits two distinct subgradients in `vecSubdiff` and an explicit vector
outside `vecSubdiff`. -/
theorem directedPath3_dinkelbachQ_subdiff_witnesses :
    (∃ s₁ s₂ : Fin 3 → ℝ, s₁ ≠ s₂ ∧
      s₁ ∈ vecSubdiff (dinkelbachQ directedPath3 1) (![(0 : ℝ), 0, 1]) ∧
      s₂ ∈ vecSubdiff (dinkelbachQ directedPath3 1) (![(0 : ℝ), 0, 1])) ∧
      (fun _ : Fin 3 ↦ (2 : ℝ)) ∉
        vecSubdiff (dinkelbachQ directedPath3 1) (![(0 : ℝ), 0, 1]) := by
  obtain ⟨ht0, ht1, ht2⟩ := directedPath3_totalDegree_vals
  let x : Fin 3 → ℝ := ![(0 : ℝ), 0, 1]
  have hvol : digraphVol directedPath3 Finset.univ = 4 := by
    rw [digraphVol_def, Fin.sum_univ_three, ht0, ht1, ht2]; norm_num
  refine ⟨?_, fun hbad ↦ ?_⟩
  · have hu_img := image_apply_vecSubdiff_edgeSumAbs_directedPath3.2
    have hm1 : (-1 : ℝ) ∈ (fun u ↦ u 0) '' vecSubdiff (edgeSumAbs directedPath3) x := by
      rw [hu_img]; exact ⟨le_rfl, by norm_num⟩
    have hp1 : (1 : ℝ) ∈ (fun u ↦ u 0) '' vecSubdiff (edgeSumAbs directedPath3) x := by
      rw [hu_img]; exact ⟨by norm_num, le_rfl⟩
    obtain ⟨u₁, hu₁, hu₁0⟩ := hm1
    obtain ⟨u₂, hu₂, hu₂0⟩ := hp1
    have hy : posSign (netImbalance directedPath3 x) • deltaDegree directedPath3 ∈
        vecSubdiff (absNetImbalance directedPath3) x :=
      (mem_vecSubdiff_absNetImbalance_iff directedPath3 x _).mpr
        ⟨posSign (netImbalance directedPath3 x), posSign_mem_setSgn _, rfl⟩
    have hv_img := image_apply_vecSubdiff_weightedMedianDev_directedPath3.2.2
    have h0v : (0 : ℝ) ∈ (fun v ↦ v 0) '' vecSubdiff (weightedMedianDev directedPath3) x := by
      rw [hv_img]; exact ⟨by norm_num, by norm_num⟩
    obtain ⟨v₀, hv₀, hv₀0⟩ := h0v
    dsimp only at hu₁0 hu₂0 hv₀0
    let y₀ := posSign (netImbalance directedPath3 x) • deltaDegree directedPath3
    let s₁ : Fin 3 → ℝ := fun i ↦
      (u₁ i + y₀ i + 2 * 1 * v₀ i) / digraphVol directedPath3 Finset.univ
    let s₂ : Fin 3 → ℝ := fun i ↦
      (u₂ i + y₀ i + 2 * 1 * v₀ i) / digraphVol directedPath3 Finset.univ
    have hs₁ : s₁ ∈ vecSubdiff (dinkelbachQ directedPath3 1) x :=
      mem_vecSubdiff_dinkelbachQ_of_components zero_le_one
        (by rw [hvol]; norm_num) hu₁ hy hv₀
    have hs₂ : s₂ ∈ vecSubdiff (dinkelbachQ directedPath3 1) x :=
      mem_vecSubdiff_dinkelbachQ_of_components zero_le_one
        (by rw [hvol]; norm_num) hu₂ hy hv₀
    refine ⟨s₁, s₂, fun heq ↦ ?_, hs₁, hs₂⟩
    have h0eq := congrFun heq 0
    dsimp only [s₁, s₂] at h0eq
    rw [hu₁0, hu₂0, hv₀0, hvol] at h0eq
    linarith
  · have hle := dotProduct_le_dinkelbachQ hbad (fun _ ↦ 1)
    have hdot : ((fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ fun _ : Fin 3 ↦ (2 : ℝ)) = 6 := by
      rw [dotProduct, Fin.sum_univ_three]; norm_num
    have hQ : dinkelbachQ directedPath3 1 (fun _ ↦ 1) = 1 := by
      rw [dinkelbachQ_def, edgeSumAbs_const, absNetImbalance_const, weightedMedianDev_const, hvol]
      norm_num
    linarith

end Witnesses

end Papers.arxiv_2506_23131

end
