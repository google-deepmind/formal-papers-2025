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

public import Papers.arxiv_2506_23131.MedianSubdifferential

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Boundary Subgradient Indicators and Coordinate Bounds for Digraph Conductance

Boundary subgradient indicators `a`, `χ`, `b`, boundary-sorting permutations `IsBoundaryPerm`,
active boundary maximizer set `dsiBoundarySet`, and direct coordinate-interval bounds and sign
propagation for `vecSubdiff (dinkelbachQ W r) x` in Sihong Shao, Chuan Yang, and Xinyang Ye,
*Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and Dinkelbach
Iteration* (`arXiv:2506.23131v1`, `article.tex`, Section 3.1,
lines 818–893), developed in `namespace Papers.arxiv_2506_23131` on top of
`Papers.arxiv_2506_23131.MedianSubdifferential`.

## Main declarations

- **Boundary indicators and sets**: `dsiBoundaryAOf`, `dsiBoundaryA`, `dsiBoundaryChiOf`,
  `dsiBoundaryChi`, `dsiBoundaryBOf`, `dsiBoundaryB`, `IsBoundaryPerm`, `exists_isBoundaryPerm`,
  `isBoundaryPerm_singleArc2_witnesses`, `dsiBoundarySet`, `mem_dsiBoundarySet_iff`,
  `dsiBoundarySet_nonempty_iff`, `dsiBoundarySet_eq_empty_iff`.
- **Coordinate bounds and sign propagation**: `apply_mem_Icc_of_mem_vecSubdiff_dinkelbachQ`,
  `dsiBoundaryBOf_coord_bounds`, `pos_dsiBoundaryBOf_mul_chi_iff_notMem_setSgn`,
  `pos_mul_chi_and_notMem_setSgn_of_notMem_setSgn`,
  `notMem_setSgn_dsiBoundaryB_of_notMem_setSgn`.

## Source correspondence

- `article.tex`, Section 3.1:
  - Boundary quantities (`\label{eq:b}`, `\Sigma_{\vb}(\vx)`, lines 818–857): Section 1 below.
  - Coordinate intervals and boundary sign propagation (`\label{eq:desire_v}`, lines 845–893):
    Section 2 below.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2506_23131

/-! ### 1. Boundary quantities `a`, `χ`, `b`, `Σ_b(x)`, and `V_b` -/

section BoundaryQuantities
variable {V : Type*} [Fintype V]

/-- Boundary median-subgradient coordinate `a_i` parameterized by `r : ℝ`, selecting a boundary
endpoint of `[medianSubgradAL W x α i, medianSubgradAR W x α i]`. -/
noncomputable def dsiBoundaryAOf (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ) (i : V) : ℝ := by
  classical
  exact if i ∉ medianCoords x α then totalDegree W i * posSign (x i - α)
    else if (medianCoords x α).card ≤ 1 then medianImbalanceA W x α
    else if i ∈ maxPosCoords x then medianSubgradAL W x α i
    else if i ∈ maxNegCoords x then medianSubgradAR W x α i
    else
      let base :=
        if absNetImbalance W x ≠ 0 then edgeSubgradP W x i + imbalanceSubgradL W x i
        else edgeSubgradP W x i
      if |base + 2 * r * medianSubgradAR W x α i| ≤
          |base + 2 * r * medianSubgradAL W x α i| then
        medianSubgradAL W x α i
      else medianSubgradAR W x α i

/-- Boundary median-subgradient coordinate `a_i` evaluated at `r = dsiRatio W x`. -/
noncomputable abbrev dsiBoundaryA (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) : V → ℝ :=
  dsiBoundaryAOf W (dsiRatio W x) x α

theorem dsiBoundaryA_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    dsiBoundaryA W x α = dsiBoundaryAOf W (dsiRatio W x) x α := by rfl
theorem dsiBoundaryA_apply (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (i : V) :
    dsiBoundaryA W x α i = dsiBoundaryAOf W (dsiRatio W x) x α i := by rfl

theorem dsiBoundaryAOf_def [DecidableEq V] (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ) :
    dsiBoundaryAOf W r x α = fun i ↦
      if i ∉ medianCoords x α then totalDegree W i * posSign (x i - α)
      else if (medianCoords x α).card ≤ 1 then medianImbalanceA W x α
      else if i ∈ maxPosCoords x then medianSubgradAL W x α i
      else if i ∈ maxNegCoords x then medianSubgradAR W x α i
      else
        let base :=
          if absNetImbalance W x ≠ 0 then edgeSubgradP W x i + imbalanceSubgradL W x i
          else edgeSubgradP W x i
        if |base + 2 * r * medianSubgradAR W x α i| ≤
            |base + 2 * r * medianSubgradAL W x α i| then
          medianSubgradAL W x α i
        else medianSubgradAR W x α i := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

theorem dsiBoundaryAOf_apply [DecidableEq V] (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ)
    (i : V) :
    dsiBoundaryAOf W r x α i =
      if i ∉ medianCoords x α then totalDegree W i * posSign (x i - α)
      else if (medianCoords x α).card ≤ 1 then medianImbalanceA W x α
      else if i ∈ maxPosCoords x then medianSubgradAL W x α i
      else if i ∈ maxNegCoords x then medianSubgradAR W x α i
      else
        let base :=
          if absNetImbalance W x ≠ 0 then edgeSubgradP W x i + imbalanceSubgradL W x i
          else edgeSubgradP W x i
        if |base + 2 * r * medianSubgradAR W x α i| ≤
            |base + 2 * r * medianSubgradAL W x α i| then
          medianSubgradAL W x α i
        else medianSubgradAR W x α i :=
  congrFun (dsiBoundaryAOf_def W r x α) i

theorem dsiBoundaryAOf_of_notMem_medianCoords (W : Matrix V V ℝ) (r : ℝ) {x : V → ℝ} {α : ℝ}
    {i : V} (hi : i ∉ medianCoords x α) :
    dsiBoundaryAOf W r x α i = totalDegree W i * posSign (x i - α) := by
  classical simp [dsiBoundaryAOf_apply, hi]

theorem dsiBoundaryAOf_of_card_le_one (W : Matrix V V ℝ) (r : ℝ) {x : V → ℝ} {α : ℝ} {i : V}
    (hi : i ∈ medianCoords x α) (hcard : (medianCoords x α).card ≤ 1) :
    dsiBoundaryAOf W r x α i = medianImbalanceA W x α := by
  classical simp [dsiBoundaryAOf_apply, hi, hcard]

/-- At every coordinate `i`, `dsiBoundaryAOf W r x α i` equals either `medianSubgradAL W x α i`
or `medianSubgradAR W x α i`. -/
theorem dsiBoundaryAOf_eq_medianSubgradAL_or_AR (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ)
    (i : V) :
    dsiBoundaryAOf W r x α i = medianSubgradAL W x α i ∨
      dsiBoundaryAOf W r x α i = medianSubgradAR W x α i := by
  classical
  rw [dsiBoundaryAOf_apply]
  by_cases hmed : i ∈ medianCoords x α
  · simp only [hmed, not_true_eq_false, ↓reduceIte]
    by_cases hcard : (medianCoords x α).card ≤ 1
    · have hnot2 : ¬ 2 ≤ (medianCoords x α).card := by omega
      left; simp [medianSubgradAL_apply, hmed, hcard, hnot2]
    · simp only [hcard, ↓reduceIte]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
  · left; simp [medianSubgradAL_apply, hmed]

/-- Under `IsNonnegWeightMatrix` and `α ∈ weightedMedians W x`, `dsiBoundaryAOf W r x α i` belongs
to `Set.Icc (medianSubgradAL W x α i) (medianSubgradAR W x α i)` at every coordinate `i`. -/
theorem dsiBoundaryAOf_mem_Icc {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (r : ℝ)
    {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x) (i : V) :
    dsiBoundaryAOf W r x α i ∈ Set.Icc (medianSubgradAL W x α i) (medianSubgradAR W x α i) := by
  have hle := medianSubgradAL_le_medianSubgradAR hW hα i
  rcases dsiBoundaryAOf_eq_medianSubgradAL_or_AR W r x α i with hL | hR
  · rw [hL]; exact ⟨le_rfl, hle⟩
  · rw [hR]; exact ⟨hle, le_rfl⟩

/-- When `i ∈ maxPosCoords x`, `dsiBoundaryAOf W r x α i = medianSubgradAL W x α i`. -/
theorem dsiBoundaryAOf_eq_medianSubgradAL_of_mem_maxPosCoords (W : Matrix V V ℝ) (r : ℝ)
    {x : V → ℝ} (α : ℝ) {i : V} (hi : i ∈ maxPosCoords x) :
    dsiBoundaryAOf W r x α i = medianSubgradAL W x α i := by
  classical
  rw [dsiBoundaryAOf_apply]
  by_cases hmed : i ∈ medianCoords x α
  · by_cases hcard : (medianCoords x α).card ≤ 1
    · have hnot2 : ¬ 2 ≤ (medianCoords x α).card := by omega
      simp [medianSubgradAL_apply, hmed, hcard, hnot2]
    · simp [hmed, hcard, hi]
  · simp [medianSubgradAL_apply, hmed]

/-- When `0 < ‖x‖` and `i ∈ maxNegCoords x`, `dsiBoundaryAOf W r x α i` equals
`medianSubgradAR W x α i`. -/
theorem dsiBoundaryAOf_eq_medianSubgradAR_of_mem_maxNegCoords (W : Matrix V V ℝ) (r : ℝ)
    {x : V → ℝ} (hx : 0 < ‖x‖) (α : ℝ) {i : V} (hi : i ∈ maxNegCoords x) :
    dsiBoundaryAOf W r x α i = medianSubgradAR W x α i := by
  classical
  have hnot_pos : i ∉ maxPosCoords x :=
    Finset.disjoint_right.mp (disjoint_maxPosCoords_maxNegCoords hx) hi
  rw [dsiBoundaryAOf_apply]
  by_cases hmed : i ∈ medianCoords x α
  · by_cases hcard : (medianCoords x α).card ≤ 1
    · have hnot2 : ¬ 2 ≤ (medianCoords x α).card := by omega
      simp [medianSubgradAR_apply, hmed, hcard, hnot2]
    · simp [hmed, hcard, hnot_pos, hi]
  · simp [medianSubgradAR_apply, hmed]

/-- Boundary sign indicator `χ(i) ∈ {-1, 1}` parameterized by `r : ℝ`. -/
noncomputable def dsiBoundaryChiOf (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ) (i : V) :
    ℝ := by
  classical
  exact if i ∈ maxPosCoords x then -1
    else if i ∈ maxNegCoords x then 1
    else if absNetImbalance W x ≠ 0 then
      posSign (edgeSubgradP W x i + imbalanceSubgradL W x i + 2 * r * dsiBoundaryAOf W r x α i)
    else posSign (edgeSubgradP W x i + 2 * r * dsiBoundaryAOf W r x α i)

/-- Boundary sign indicator `χ(i)` evaluated at `r = dsiRatio W x`. -/
noncomputable abbrev dsiBoundaryChi (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) : V → ℝ :=
  dsiBoundaryChiOf W (dsiRatio W x) x α

theorem dsiBoundaryChi_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    dsiBoundaryChi W x α = dsiBoundaryChiOf W (dsiRatio W x) x α := by rfl
theorem dsiBoundaryChi_apply (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (i : V) :
    dsiBoundaryChi W x α i = dsiBoundaryChiOf W (dsiRatio W x) x α i := by rfl

theorem dsiBoundaryChiOf_def [DecidableEq V] (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ) :
    dsiBoundaryChiOf W r x α = fun i ↦
      if i ∈ maxPosCoords x then -1
      else if i ∈ maxNegCoords x then 1
      else if absNetImbalance W x ≠ 0 then
        posSign (edgeSubgradP W x i + imbalanceSubgradL W x i + 2 * r * dsiBoundaryAOf W r x α i)
      else posSign (edgeSubgradP W x i + 2 * r * dsiBoundaryAOf W r x α i) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

theorem dsiBoundaryChiOf_apply [DecidableEq V] (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ)
    (i : V) :
    dsiBoundaryChiOf W r x α i =
      if i ∈ maxPosCoords x then -1
      else if i ∈ maxNegCoords x then 1
      else if absNetImbalance W x ≠ 0 then
        posSign (edgeSubgradP W x i + imbalanceSubgradL W x i + 2 * r * dsiBoundaryAOf W r x α i)
      else posSign (edgeSubgradP W x i + 2 * r * dsiBoundaryAOf W r x α i) :=
  congrFun (dsiBoundaryChiOf_def W r x α) i

/-- Every coordinate of `dsiBoundaryChiOf W r x α` equals `1` or `-1`. -/
theorem dsiBoundaryChiOf_eq_one_or_neg_one (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ)
    (i : V) :
    dsiBoundaryChiOf W r x α i = 1 ∨ dsiBoundaryChiOf W r x α i = -1 := by
  classical
  rw [dsiBoundaryChiOf_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact posSign_eq_one_or_neg_one _
  · exact posSign_eq_one_or_neg_one _

@[simp, grind =] theorem abs_dsiBoundaryChiOf (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ)
    (i : V) : |dsiBoundaryChiOf W r x α i| = 1 := by
  rcases dsiBoundaryChiOf_eq_one_or_neg_one W r x α i with h | h <;> simp [h]

@[simp, grind =] theorem dsiBoundaryChiOf_mul_self (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ)
    (i : V) : dsiBoundaryChiOf W r x α i * dsiBoundaryChiOf W r x α i = 1 := by
  rcases dsiBoundaryChiOf_eq_one_or_neg_one W r x α i with h | h <;> simp [h]

/-- Boundary subgradient indicator `b_i` parameterized by `r : ℝ`. -/
noncomputable def dsiBoundaryBOf (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ) (i : V) : ℝ :=
  if absNetImbalance W x ≠ 0 then
    edgeSubgradP W x i + imbalanceSubgradL W x i + 2 * r * dsiBoundaryAOf W r x α i +
      dsiBoundaryChiOf W r x α i * edgeSubgradQ W x i
  else
    edgeSubgradP W x i + dsiBoundaryChiOf W r x α i * |deltaDegree W i| +
      2 * r * dsiBoundaryAOf W r x α i + dsiBoundaryChiOf W r x α i * edgeSubgradQ W x i

/-- Boundary subgradient indicator `b_i` evaluated at `r = dsiRatio W x`. -/
noncomputable abbrev dsiBoundaryB (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) : V → ℝ :=
  dsiBoundaryBOf W (dsiRatio W x) x α

theorem dsiBoundaryB_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    dsiBoundaryB W x α = dsiBoundaryBOf W (dsiRatio W x) x α := by rfl
theorem dsiBoundaryB_apply (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) (i : V) :
    dsiBoundaryB W x α i = dsiBoundaryBOf W (dsiRatio W x) x α i := by rfl

theorem dsiBoundaryBOf_def (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ) :
    dsiBoundaryBOf W r x α = fun i ↦
      if absNetImbalance W x ≠ 0 then
        edgeSubgradP W x i + imbalanceSubgradL W x i + 2 * r * dsiBoundaryAOf W r x α i +
          dsiBoundaryChiOf W r x α i * edgeSubgradQ W x i
      else
        edgeSubgradP W x i + dsiBoundaryChiOf W r x α i * |deltaDegree W i| +
          2 * r * dsiBoundaryAOf W r x α i + dsiBoundaryChiOf W r x α i * edgeSubgradQ W x i := by
  rfl
theorem dsiBoundaryBOf_apply (W : Matrix V V ℝ) (r : ℝ) (x : V → ℝ) (α : ℝ) (i : V) :
    dsiBoundaryBOf W r x α i =
      if absNetImbalance W x ≠ 0 then
        edgeSubgradP W x i + imbalanceSubgradL W x i + 2 * r * dsiBoundaryAOf W r x α i +
          dsiBoundaryChiOf W r x α i * edgeSubgradQ W x i
      else
        edgeSubgradP W x i + dsiBoundaryChiOf W r x α i * |deltaDegree W i| +
          2 * r * dsiBoundaryAOf W r x α i + dsiBoundaryChiOf W r x α i * edgeSubgradQ W x i := by
  rfl

/-- Predicate asserting that the bijection `σ : Fin (Fintype.card V) ≃ V` orders vertices in
nondecreasing order of `|dsiBoundaryB W x α (σ k)|`. -/
@[expose] def IsBoundaryPerm (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) : Prop :=
  Monotone fun k : Fin (Fintype.card V) ↦ |dsiBoundaryB W x α (σ k)|

theorem isBoundaryPerm_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ)
    (σ : Fin (Fintype.card V) ≃ V) :
    IsBoundaryPerm W x α σ = Monotone fun k ↦ |dsiBoundaryB W x α (σ k)| := by rfl
@[grind =] theorem isBoundaryPerm_iff {W : Matrix V V ℝ} {x : V → ℝ} {α : ℝ}
    {σ : Fin (Fintype.card V) ≃ V} :
    IsBoundaryPerm W x α σ ↔ Monotone fun k ↦ |dsiBoundaryB W x α (σ k)| := by rfl

/-- Existence of a boundary-sorting bijection `σ : Fin (Fintype.card V) ≃ V` satisfying
`IsBoundaryPerm W x α σ`. -/
theorem exists_isBoundaryPerm (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    ∃ σ : Fin (Fintype.card V) ≃ V, IsBoundaryPerm W x α σ := by
  let e := Fintype.equivFin V
  let f : Fin (Fintype.card V) → ℝ := fun k ↦ |dsiBoundaryB W x α (e.symm k)|
  exact ⟨(Tuple.sort f).trans e.symm, Tuple.monotone_sort f⟩

/-- Active boundary maximizer set `argmax_{i : b_i χ_i > 0} (b_i χ_i)`. -/
noncomputable def dsiBoundarySet (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) : Finset V :=
  let posSet := Finset.univ.filter fun i ↦ 0 < dsiBoundaryB W x α i * dsiBoundaryChi W x α i
  if h : posSet.Nonempty then
    posSet.filter fun i ↦
      dsiBoundaryB W x α i * dsiBoundaryChi W x α i =
        posSet.sup' h fun j ↦ dsiBoundaryB W x α j * dsiBoundaryChi W x α j
  else ∅

theorem dsiBoundarySet_def (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    dsiBoundarySet W x α =
      let posSet := Finset.univ.filter fun i ↦ 0 < dsiBoundaryB W x α i * dsiBoundaryChi W x α i
      if h : posSet.Nonempty then
        posSet.filter fun i ↦
          dsiBoundaryB W x α i * dsiBoundaryChi W x α i =
            posSet.sup' h fun j ↦ dsiBoundaryB W x α j * dsiBoundaryChi W x α j
      else ∅ := by
  rfl

/-- Exact membership criterion for `dsiBoundarySet W x α`: `i ∈ dsiBoundarySet W x α` iff
`0 < b_i χ_i` and `b_i χ_i` maximizes `b_j χ_j` over all `j : V`. -/
@[simp, grind =] theorem mem_dsiBoundarySet_iff {W : Matrix V V ℝ} {x : V → ℝ} {α : ℝ} {i : V} :
    i ∈ dsiBoundarySet W x α ↔
      0 < dsiBoundaryB W x α i * dsiBoundaryChi W x α i ∧
        ∀ j, dsiBoundaryB W x α j * dsiBoundaryChi W x α j ≤
          dsiBoundaryB W x α i * dsiBoundaryChi W x α i := by
  rw [dsiBoundarySet_def]; dsimp only
  set posSet := Finset.univ.filter fun k ↦ 0 < dsiBoundaryB W x α k * dsiBoundaryChi W x α k
  split_ifs with hne
  · simp only [Finset.mem_filter, posSet, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hpos, heq⟩ ↦ ⟨hpos, fun j ↦ ?_⟩, fun ⟨hpos, hmax⟩ ↦ ⟨hpos, ?_⟩⟩
    · by_cases hj : 0 < dsiBoundaryB W x α j * dsiBoundaryChi W x α j
      · exact heq ▸ Finset.le_sup'
          (f := fun k ↦ dsiBoundaryB W x α k * dsiBoundaryChi W x α k)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      · linarith
    · exact le_antisymm
        (Finset.le_sup' (f := fun k ↦ dsiBoundaryB W x α k * dsiBoundaryChi W x α k)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
        (Finset.sup'_le hne _ fun j _ ↦ hmax j)
  · simp only [Finset.notMem_empty, false_iff]
    exact fun ⟨hpos, _⟩ ↦ hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩⟩

theorem pos_of_mem_dsiBoundarySet {W : Matrix V V ℝ} {x : V → ℝ} {α : ℝ} {i : V}
    (hi : i ∈ dsiBoundarySet W x α) : 0 < dsiBoundaryB W x α i * dsiBoundaryChi W x α i :=
  (mem_dsiBoundarySet_iff.mp hi).1
theorem le_of_mem_dsiBoundarySet {W : Matrix V V ℝ} {x : V → ℝ} {α : ℝ} {i : V}
    (hi : i ∈ dsiBoundarySet W x α) (j : V) :
    dsiBoundaryB W x α j * dsiBoundaryChi W x α j ≤
      dsiBoundaryB W x α i * dsiBoundaryChi W x α i := (mem_dsiBoundarySet_iff.mp hi).2 j

/-- `dsiBoundarySet W x α` is nonempty if and only if some vertex `i` satisfies
`0 < dsiBoundaryB W x α i * dsiBoundaryChi W x α i`. -/
theorem dsiBoundarySet_nonempty_iff (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    (dsiBoundarySet W x α).Nonempty ↔
      ∃ i, 0 < dsiBoundaryB W x α i * dsiBoundaryChi W x α i := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i, pos_of_mem_dsiBoundarySet hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  let posSet := Finset.univ.filter fun k ↦ 0 < dsiBoundaryB W x α k * dsiBoundaryChi W x α k
  have hne : posSet.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀, hsup⟩ :=
    Finset.exists_mem_eq_sup' hne fun k ↦ dsiBoundaryB W x α k * dsiBoundaryChi W x α k
  refine ⟨i₀, mem_dsiBoundarySet_iff.mpr ⟨(Finset.mem_filter.mp hi₀).2, fun j ↦ ?_⟩⟩
  by_cases hj : 0 < dsiBoundaryB W x α j * dsiBoundaryChi W x α j
  · rw [← hsup]
    exact Finset.le_sup' (f := fun k ↦ dsiBoundaryB W x α k * dsiBoundaryChi W x α k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  · linarith [(Finset.mem_filter.mp hi₀).2]

/-- `dsiBoundarySet W x α` is empty if and only if
`dsiBoundaryB W x α i * dsiBoundaryChi W x α i ≤ 0` for all `i : V`. -/
theorem dsiBoundarySet_eq_empty_iff (W : Matrix V V ℝ) (x : V → ℝ) (α : ℝ) :
    dsiBoundarySet W x α = ∅ ↔
      ∀ i, dsiBoundaryB W x α i * dsiBoundaryChi W x α i ≤ 0 := by
  rw [← Finset.not_nonempty_iff_eq_empty, dsiBoundarySet_nonempty_iff]
  push Not; rfl

end BoundaryQuantities

section BoundaryWitness

/-- Positive and negative witnesses for `IsBoundaryPerm` on `singleArc2` at `![1, 0]`. -/
theorem isBoundaryPerm_singleArc2_witnesses :
    let σ₀ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := (Fin.castOrderIso (Fintype.card_fin 2)).toEquiv
    IsBoundaryPerm singleArc2 (![(1 : ℝ), 0]) 0 (σ₀.trans (Equiv.swap 0 1)) ∧
      ¬ IsBoundaryPerm singleArc2 (![(1 : ℝ), 0]) 0 σ₀ := by
  let x : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let σ₀ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := (Fin.castOrderIso (Fintype.card_fin 2)).toEquiv
  have hd : deltaDegree singleArc2 0 = 1 ∧ deltaDegree singleArc2 1 = -1 := by
    refine ⟨?_, ?_⟩ <;>
      · rw [deltaDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num [singleArc2_apply]
  have ht : totalDegree singleArc2 0 = 1 ∧ totalDegree singleArc2 1 = 1 := by
    refine ⟨?_, ?_⟩ <;>
      · rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]
        norm_num [singleArc2_apply]
  have hvol : digraphVol singleArc2 Finset.univ = 2 := by
    rw [digraphVol_def, Fin.sum_univ_two, ht.1, ht.2]; norm_num
  have hnorm : ‖x‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
      (Fin.forall_fin_two.mpr ⟨by norm_num [x], by norm_num [x]⟩))
    (by simpa only [Real.norm_eq_abs, x, Matrix.cons_val_zero, abs_one] using norm_le_pi_norm x 0)
  have hI : edgeSumAbs singleArc2 x = 1 := by
    rw [edgeSumAbs_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [singleArc2_apply, x]
  have hnet : netImbalance singleArc2 x = 1 := by
    rw [netImbalance_def, Fin.sum_univ_two, hd.1, hd.2]; norm_num [x]
  have hJ : absNetImbalance singleArc2 x = 1 := by rw [absNetImbalance_def, hnet]; norm_num
  have hr : dsiRatio singleArc2 x = 0 := by
    rw [dsiRatio_def, dsiNumerator_def, hvol, hnorm, hI, hJ]; norm_num
  have hp : edgeSubgradP singleArc2 x 0 = 1 ∧ edgeSubgradP singleArc2 x 1 = 1 := by
    refine ⟨?_, ?_⟩ <;>
      · rw [edgeSubgradP_eq_sum_ne_zero, Fin.sum_univ_two]
        norm_num [symWeight_apply, singleArc2_apply, x, posSign_of_pos zero_lt_one]
  have hq : edgeSubgradQ singleArc2 x 0 = 0 ∧ edgeSubgradQ singleArc2 x 1 = 0 := by
    refine ⟨?_, ?_⟩ <;>
      · rw [edgeSubgradQ_eq_sum_ite, Fin.sum_univ_two]
        norm_num [symWeight_apply, singleArc2_apply, x]
  have hl0 : imbalanceSubgradL singleArc2 x 0 = 1 := by
    rw [imbalanceSubgradL_apply, hnet, posSign_of_pos zero_lt_one, mul_one]; exact hd.1
  have hl1 : imbalanceSubgradL singleArc2 x 1 = -1 := by
    rw [imbalanceSubgradL_apply, hnet, posSign_of_pos zero_lt_one, mul_one]; exact hd.2
  have hJne : absNetImbalance singleArc2 x ≠ 0 := by rw [hJ]; exact one_ne_zero
  have hb0 : dsiBoundaryB singleArc2 x 0 0 = 2 := by
    rw [dsiBoundaryB_apply, dsiBoundaryBOf_apply]; split_ifs; rw [hr, hp.1, hl0, hq.1]; ring
  have hb1 : dsiBoundaryB singleArc2 x 0 1 = 0 := by
    rw [dsiBoundaryB_apply, dsiBoundaryBOf_apply]; split_ifs; rw [hr, hp.2, hl1, hq.2]; ring
  have hmono : Monotone fun k : Fin 2 ↦ |dsiBoundaryB singleArc2 x 0 (Equiv.swap 0 1 k)| :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨isBoundaryPerm_iff.mpr (hmono.comp (Fin.castOrderIso (Fintype.card_fin 2)).monotone),
    fun hbad ↦ ?_⟩
  have hle : |dsiBoundaryB singleArc2 x 0 (σ₀ ⟨0, by simp⟩)| ≤
      |dsiBoundaryB singleArc2 x 0 (σ₀ ⟨1, by simp⟩)| :=
    isBoundaryPerm_iff.mp hbad (Fin.mk_le_mk.mpr zero_le_one)
  rw [show σ₀ ⟨0, by simp⟩ = 0 from Fin.ext rfl,
    show σ₀ ⟨1, by simp⟩ = 1 from Fin.ext rfl, hb0, hb1] at hle
  norm_num at hle

end BoundaryWitness

/-! ### 2. Coordinate bounds for `∂Q_r(x)` and boundary sign propagation -/

section CoordinateBounds
variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma exists_pos_step_lt_abs_aux (s : Finset V) (g : V → ℝ) :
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

omit [Fintype V] in
private lemma abs_add_sub_abs_of_small_aux {a δ t : ℝ} (hδ : |δ| = t)
    (hsmall : a ≠ 0 → t < |a|) :
    |a + δ| - |a| = if a = 0 then t else posSign a * δ := by
  rcases lt_trichotomy 0 a with ha | rfl | ha
  · have ht : |δ| < a := by
      have h1 := hsmall ha.ne'
      rw [abs_of_pos ha] at h1; linarith
    simp only [ha.ne', ↓reduceIte, posSign_of_pos ha, one_mul, abs_of_pos ha,
      abs_of_pos (by linarith [(abs_lt.mp ht).1] : 0 < a + δ)]
    ring
  · simp [hδ]
  · have ht : |δ| < -a := by
      have h1 := hsmall ha.ne
      rw [abs_of_neg ha] at h1; linarith
    simp only [ha.ne, ↓reduceIte, posSign_of_neg ha, neg_one_mul, abs_of_neg ha,
      abs_of_neg (by linarith [(abs_lt.mp ht).2] : a + δ < 0)]
    ring

private lemma edgeSumAbs_coord_pert [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ) (i : V)
    {δ t : ℝ} (hδ : |δ| = t) (ht_lt : ∀ j, x i + x j ≠ 0 → 2 * t < |x i + x j|) :
    edgeSumAbs W (fun k ↦ if k = i then x i + δ else x k) - edgeSumAbs W x =
      edgeSubgradP W x i * δ + edgeSubgradQ W x i * t := by
  let y : V → ℝ := fun k ↦ if k = i then x i + δ else x k
  let term : V → ℝ := fun j ↦
    if x i + x j = 0 then symWeight W i j * t else symWeight W i j * posSign (x i + x j) * δ
  have hterm_diag : symWeight W i i * (|x i + x i + 2 * δ| - |x i + x i|) = 2 * term i := by
    have h2a : x i + x i + 2 * δ = 2 * (x i + δ) := by ring
    have h2b : x i + x i = 2 * x i := by ring
    have hsmall_i : x i ≠ 0 → t < |x i| := fun hxi ↦ by
      have hlt := ht_lt i fun h0 ↦ hxi (by linarith)
      have h2abs : |x i + x i| = 2 * |x i| := by
        rw [← two_mul, abs_mul, abs_of_nonneg zero_le_two]
      linarith
    have hsign : posSign (x i) = posSign (x i + x i) := by
      rcases le_or_gt 0 (x i) with h | h
      · rw [posSign_of_nonneg h, posSign_of_nonneg (by linarith)]
      · rw [posSign_of_neg h, posSign_of_neg (by linarith)]
    rw [h2a, h2b, abs_mul, abs_mul, abs_of_nonneg zero_le_two, ← mul_sub,
      abs_add_sub_abs_of_small_aux hδ hsmall_i, hsign]
    dsimp only [term]
    split_ifs with h0 h02 h02'
    · ring
    · exfalso; exact h02 (by linarith)
    · exfalso; exact h0 (by linarith)
    · ring
  have hterm_off : ∀ j, symWeight W i j * (|x i + x j + δ| - |x i + x j|) = term j := fun j ↦ by
    have hstep := abs_add_sub_abs_of_small_aux (a := x i + x j) hδ fun hj0 ↦ by
      have hpos_t : 0 ≤ t := hδ ▸ abs_nonneg δ
      linarith [ht_lt j hj0]
    rw [hstep]; dsimp only [term]; by_cases h0 : x i + x j = 0 <;> simp [h0, mul_assoc]
  have hcell : ∀ a b : V, symWeight W a b * (|y a + y b| - |x a + x b|) =
      (if a = i then term b else 0) + if b = i then term a else 0 := fun a b ↦ by
    dsimp only [y]
    by_cases hai : a = i <;> by_cases hbi : b = i
    · subst a; subst b; simp only [↓reduceIte]
      have h1 : x i + δ + (x i + δ) = x i + x i + 2 * δ := by ring
      rw [h1, hterm_diag]; ring
    · subst a; simp only [hbi, ↓reduceIte, add_zero]
      have h1 : x i + δ + x b = x i + x b + δ := by ring
      rw [h1, hterm_off b]
    · subst hbi; simp only [hai, ↓reduceIte, zero_add]
      have h1 : x a + (x b + δ) = x b + x a + δ := by ring
      rw [h1, add_comm (x a) (x b), symWeight_comm W a b, hterm_off a]
    · simp [hai, hbi]
  change edgeSumAbs W y - edgeSumAbs W x = _
  rw [edgeSumAbs_eq_half_sum_symWeight W y, edgeSumAbs_eq_half_sum_symWeight W x, ← sub_div]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, hcell, Finset.sum_add_distrib]
  have hsum1 : (∑ a, ∑ b, if a = i then term b else 0) = ∑ j, term j := by simp
  have hsum2 : (∑ a, ∑ b, if b = i then term a else 0) = ∑ j, term j := by simp
  rw [hsum1, hsum2, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero,
    edgeSubgradP_eq_sum_ne_zero W x i, edgeSubgradQ_eq_sum_ite W x i,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [term]; by_cases h0 : x i + x j = 0 <;> simp [h0]

private lemma absNetImbalance_coord_pert [DecidableEq V] (W : Matrix V V ℝ) (x : V → ℝ) (i : V)
    {δ t : ℝ} (hδ : |δ| = t)
    (ht_lt : netImbalance W x ≠ 0 → |deltaDegree W i| * t < |netImbalance W x|) :
    absNetImbalance W (fun k ↦ if k = i then x i + δ else x k) - absNetImbalance W x =
      if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i * δ else |deltaDegree W i| * t := by
  have hnet_diff : netImbalance W (fun k ↦ if k = i then x i + δ else x k) =
      netImbalance W x + deltaDegree W i * δ := by
    have hsub : netImbalance W (fun k ↦ if k = i then x i + δ else x k) - netImbalance W x =
        deltaDegree W i * δ := by
      rw [netImbalance_def, netImbalance_def, ← Finset.sum_sub_distrib]
      have hterm : ∀ k, deltaDegree W k * (if k = i then x i + δ else x k) -
          deltaDegree W k * x k = if k = i then deltaDegree W i * δ else 0 := fun k ↦ by
        split_ifs with hki
        · subst hki; ring
        · ring
      simp_rw [hterm]; simp
    linarith
  by_cases hnet0 : netImbalance W x = 0
  · have hJ0 : absNetImbalance W x = 0 := by rw [absNetImbalance_def, hnet0, abs_zero]
    rw [hJ0]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, sub_zero]
    rw [absNetImbalance_def, hnet_diff, hnet0, zero_add, abs_mul, hδ]
  · have hJ : absNetImbalance W x ≠ 0 := by
      rw [absNetImbalance_def, ne_eq, abs_eq_zero]; exact hnet0
    split_ifs
    rw [imbalanceSubgradL_apply, absNetImbalance_def, absNetImbalance_def, hnet_diff]
    have hsmall := abs_add_sub_abs_of_small_aux (a := netImbalance W x)
      (δ := deltaDegree W i * δ) (t := |deltaDegree W i| * t) (by rw [abs_mul, hδ])
      (fun _ ↦ ht_lt hnet0)
    simp only [hnet0, ↓reduceIte] at hsmall
    rw [hsmall]; ring

private lemma weightedMedianDev_coord_pert_le [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x) (i : V)
    {δ t : ℝ} (hδ : |δ| = t) (ht_lt : ∀ j, x j - α ≠ 0 → 2 * t < |x j - α|) :
    (δ = t → weightedMedianDev W (fun k ↦ if k = i then x i + δ else x k) -
        weightedMedianDev W x ≤ medianSubgradAR W x α i * t) ∧
      (δ = -t → weightedMedianDev W (fun k ↦ if k = i then x i + δ else x k) -
        weightedMedianDev W x ≤ -medianSubgradAL W x α i * t) := by
  let y : V → ℝ := fun k ↦ if k = i then x i + δ else x k
  change (δ = t → weightedMedianDev W y - weightedMedianDev W x ≤ medianSubgradAR W x α i * t) ∧
    (δ = -t → weightedMedianDev W y - weightedMedianDev W x ≤ -medianSubgradAL W x α i * t)
  have hN_eq : weightedMedianDev W x = ∑ k, totalDegree W k * |x k - α| :=
    (mem_weightedMedians_iff.mp hα).symm
  have hchoiceA : weightedMedianDev W y - weightedMedianDev W x ≤
      totalDegree W i * (|x i - α + δ| - |x i - α|) := by
    have hle := weightedMedianDev_le hW y α
    rw [hN_eq]
    have hdiff : (∑ k, totalDegree W k * |y k - α|) - (∑ k, totalDegree W k * |x k - α|) =
        totalDegree W i * (|x i - α + δ| - |x i - α|) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k, totalDegree W k * |y k - α| - totalDegree W k * |x k - α| =
          if k = i then totalDegree W i * (|x i - α + δ| - |x i - α|) else 0 := fun k ↦ by
        dsimp only [y]
        split_ifs with hki
        · subst hki; have h1 : x k + δ - α = x k - α + δ := by ring
          rw [h1, mul_sub]
        · ring
      simp_rw [hterm]; simp
    linarith
  by_cases hmed : i ∈ medianCoords x α
  · have hxi : x i = α := mem_medianCoords_iff.mp hmed
    have hchoiceA' : weightedMedianDev W y - weightedMedianDev W x ≤ totalDegree W i * t := by
      rw [hxi, sub_self, zero_add, abs_zero, sub_zero, hδ] at hchoiceA
      exact hchoiceA
    have hchoiceB : weightedMedianDev W y - weightedMedianDev W x ≤
        medianImbalanceA W x α * δ + (medianWeightB W x α - totalDegree W i) * t := by
      have hle := weightedMedianDev_le hW y (α + δ)
      rw [hN_eq]
      have hdiff : (∑ k, totalDegree W k * |y k - (α + δ)|) -
          (∑ k, totalDegree W k * |x k - α|) =
          medianImbalanceA W x α * δ + (medianWeightB W x α - totalDegree W i) * t := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ k, totalDegree W k * |y k - (α + δ)| - totalDegree W k * |x k - α| =
            (if k ∈ (medianCoords x α).erase i then totalDegree W k * t else 0) +
              (if x k < α then totalDegree W k * δ else 0) -
              (if α < x k then totalDegree W k * δ else 0) := fun k ↦ by
          dsimp only [y]
          by_cases hk_med : k ∈ medianCoords x α
          · have hxk : x k = α := mem_medianCoords_iff.mp hk_med
            have hnl : ¬ x k < α := by rw [hxk]; exact lt_irrefl _
            have hng : ¬ α < x k := by rw [hxk]; exact lt_irrefl _
            by_cases hki : k = i
            · subst hki
              have hner : k ∉ (medianCoords x α).erase k := Finset.notMem_erase k _
              simp [hner, hxk]
            · have her_mem : k ∈ (medianCoords x α).erase i :=
                Finset.mem_erase.mpr ⟨hki, hk_med⟩
              have hsub : x k - (α + δ) = -δ := by rw [hxk]; ring
              simp only [hki, her_mem, hnl, hng, ↓reduceIte, add_zero, sub_zero]
              rw [hsub, hxk, sub_self, abs_zero, mul_zero, sub_zero, abs_neg, hδ]
          · have hki : k ≠ i := fun heq ↦ hk_med (heq ▸ hmed)
            have hner : k ∉ (medianCoords x α).erase i :=
              fun he ↦ hk_med (Finset.mem_of_mem_erase he)
            have hxk_ne : x k - α ≠ 0 := sub_ne_zero.mpr (mt mem_medianCoords_iff.mpr hk_med)
            have hstep := abs_add_sub_abs_of_small_aux (a := x k - α) (δ := -δ) (t := t)
              (by rw [abs_neg, hδ]) (fun h0 ↦ by
                have ht0 : 0 ≤ t := hδ ▸ abs_nonneg δ
                linarith [ht_lt k h0])
            simp only [hxk_ne, ↓reduceIte] at hstep
            have hsub : x k - (α + δ) = x k - α + -δ := by ring
            simp only [hki, hner, ↓reduceIte, zero_add]
            rw [hsub, ← mul_sub, hstep]
            rcases lt_or_gt_of_ne hxk_ne with hlt | hgt
            · have hlt' : x k < α := by linarith
              have hng : ¬ α < x k := not_lt.mpr hlt'.le
              simp only [hlt', hng, ↓reduceIte, posSign_of_neg hlt]; ring
            · have hgt' : α < x k := by linarith
              have hnl : ¬ x k < α := not_lt.mpr hgt'.le
              simp only [hnl, hgt', ↓reduceIte, posSign_of_pos hgt]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have her : (∑ k, if k ∈ (medianCoords x α).erase i then totalDegree W k * t else 0) =
            (medianWeightB W x α - totalDegree W i) * t := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            ← Finset.sum_mul, medianWeightB_def, ← Finset.add_sum_erase _ _ hmed]; ring
        have hlt_s : (∑ k, if x k < α then totalDegree W k * δ else 0) =
            (∑ k ∈ Finset.univ.filter (fun k ↦ x k < α), totalDegree W k) * δ := by
          rw [← Finset.sum_filter, ← Finset.sum_mul]
        have hgt_s : (∑ k, if α < x k then totalDegree W k * δ else 0) =
            (∑ k ∈ Finset.univ.filter (fun k ↦ α < x k), totalDegree W k) * δ := by
          rw [← Finset.sum_filter, ← Finset.sum_mul]
        rw [her, hlt_s, hgt_s, medianImbalanceA_def]; ring
      linarith
    by_cases hcard : 2 ≤ (medianCoords x α).card
    · refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
      · simp only [medianSubgradAR_apply, hmed, hcard, ↓reduceIte]
        rcases min_choice (medianImbalanceA W x α + medianWeightB W x α - totalDegree W i)
          (totalDegree W i) with hmin | hmin <;> rw [hmin]
        · rw [hpos] at hchoiceB; linarith
        · exact hchoiceA'
      · simp only [medianSubgradAL_apply, hmed, hcard, ↓reduceIte]
        rcases max_choice (medianImbalanceA W x α - medianWeightB W x α + totalDegree W i)
          (-totalDegree W i) with hmax | hmax <;> rw [hmax]
        · rw [hneg] at hchoiceB; linarith
        · linarith
    · have hcard1 : (medianCoords x α).card = 1 := by
        have hpos_card : 0 < (medianCoords x α).card := Finset.card_pos.mpr ⟨i, hmed⟩
        omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hcard1
      have hai : i = a := Finset.mem_singleton.mp (ha_eq ▸ hmed)
      have hmed_eq : medianCoords x α = {i} := hai ▸ ha_eq
      have hB_eq : medianWeightB W x α = totalDegree W i := by
        rw [medianWeightB_def, hmed_eq, Finset.sum_singleton]
      rw [hB_eq, sub_self, zero_mul, add_zero] at hchoiceB
      refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
      · simp only [medianSubgradAR_apply, hmed, hcard, ↓reduceIte]
        rw [hpos] at hchoiceB; exact hchoiceB
      · simp only [medianSubgradAL_apply, hmed, hcard, ↓reduceIte]
        rw [hneg] at hchoiceB; linarith
  · have hxi_ne : x i - α ≠ 0 := sub_ne_zero.mpr (mt mem_medianCoords_iff.mpr hmed)
    have hstep := abs_add_sub_abs_of_small_aux (a := x i - α) hδ
      (fun h0 ↦ by
        have ht0 : 0 ≤ t := hδ ▸ abs_nonneg δ
        linarith [ht_lt i h0])
    simp only [hxi_ne, ↓reduceIte] at hstep
    rw [hstep] at hchoiceA
    refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
    · simp only [medianSubgradAR_apply, hmed, ↓reduceIte]
      rw [hpos] at hchoiceA; linarith
    · simp only [medianSubgradAL_apply, hmed, ↓reduceIte]
      rw [hneg] at hchoiceA; linarith

/-- Direct coordinate-interval bound for `vecSubdiff (dinkelbachQ W r) x`: for any nonnegative
weight matrix `W` with `0 < digraphVol W Finset.univ`, `0 ≤ r`, `α ∈ weightedMedians W x`, and
`s ∈ vecSubdiff (dinkelbachQ W r) x`, every coordinate `digraphVol W Finset.univ * s i` belongs to
the Minkowski-sum coordinate interval of `∂I^+(x) + ∂J(x) + 2 r ∂N(x)`. -/
theorem apply_mem_Icc_of_mem_vecSubdiff_dinkelbachQ {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hvol : 0 < digraphVol W Finset.univ) {r : ℝ} (hr : 0 ≤ r)
    {x : V → ℝ} {α : ℝ} (hα : α ∈ weightedMedians W x) {s : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (i : V) :
    let jL := if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i else -|deltaDegree W i|
    let jR := if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i else |deltaDegree W i|
    digraphVol W Finset.univ * s i ∈
      Set.Icc (edgeSubgradP W x i - edgeSubgradQ W x i + jL + 2 * r * medianSubgradAL W x α i)
        (edgeSubgradP W x i + edgeSubgradQ W x i + jR + 2 * r * medianSubgradAR W x α i) := by
  classical
  dsimp only
  set jL := if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i else -|deltaDegree W i|
  set jR := if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i else |deltaDegree W i|
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := exists_pos_step_lt_abs_aux Finset.univ (fun j ↦ x i + x j)
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ := exists_pos_step_lt_abs_aux Finset.univ (fun j ↦ x j - α)
  let ε₂ : ℝ :=
    if netImbalance W x ≠ 0 ∧ deltaDegree W i ≠ 0 then
      |netImbalance W x| / (2 * |deltaDegree W i|)
    else 1
  have hε₂_pos : 0 < ε₂ := by
    dsimp only [ε₂]
    split_ifs with h
    · exact div_pos (abs_pos.mpr h.1) (mul_pos zero_lt_two (abs_pos.mpr h.2))
    · exact zero_lt_one
  let ε := min ε₁ (min ε₂ ε₃)
  have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min hε₂_pos hε₃_pos)
  have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_le₂ : ε ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le₃ : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  have ht₁ : ∀ j, x i + x j ≠ 0 → 2 * ε < |x i + x j| := fun j hj ↦
    by linarith [hε₁ j (Finset.mem_univ j) hj]
  have ht₂ : netImbalance W x ≠ 0 → |deltaDegree W i| * ε < |netImbalance W x| := fun hnet ↦ by
    by_cases hd : deltaDegree W i = 0
    · rw [hd, abs_zero, zero_mul]; exact abs_pos.mpr hnet
    · have hε₂_eq : ε₂ = |netImbalance W x| / (2 * |deltaDegree W i|) := by
        dsimp only [ε₂]
        split_ifs with hc
        · rfl
        · exact False.elim (hc ⟨hnet, hd⟩)
      have hd_pos : 0 < |deltaDegree W i| := abs_pos.mpr hd
      have hmul : |deltaDegree W i| * ε₂ = |netImbalance W x| / 2 := by
        rw [hε₂_eq]; field_simp [hd_pos.ne']
      nlinarith [abs_pos.mpr hnet]
  have ht₃ : ∀ j, x j - α ≠ 0 → 2 * ε < |x j - α| := fun j hj ↦
    by linarith [hε₃ j (Finset.mem_univ j) hj]
  have hpert_base : ∀ δ : ℝ,
      δ * (digraphVol W Finset.univ * s i) ≤
        (edgeSumAbs W (fun k ↦ if k = i then x i + δ else x k) - edgeSumAbs W x) +
          (absNetImbalance W (fun k ↦ if k = i then x i + δ else x k) - absNetImbalance W x) +
          2 * r * (weightedMedianDev W (fun k ↦ if k = i then x i + δ else x k) -
            weightedMedianDev W x) := fun δ ↦ by
    let y : V → ℝ := fun k ↦ if k = i then x i + δ else x k
    have hdot : (y - x) ⬝ᵥ s = δ * s i := by
      have hsub : y - x = fun k ↦ if k = i then δ else 0 := by
        ext k; dsimp only [y, Pi.sub_apply]
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      rw [hsub, dotProduct]; simp [ite_mul]
    have hsubg := mem_vecSubdiff_iff.mp hs y
    rw [hdot] at hsubg
    have hsub_le : δ * s i ≤ dinkelbachQ W r y - dinkelbachQ W r x := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub_le hvol.le
    have hrhs : digraphVol W Finset.univ * (dinkelbachQ W r y - dinkelbachQ W r x) =
        (edgeSumAbs W y - edgeSumAbs W x) + (absNetImbalance W y - absNetImbalance W x) +
          2 * r * (weightedMedianDev W y - weightedMedianDev W x) := by
      rw [dinkelbachQ_def, dinkelbachQ_def]; field_simp [hvol.ne']; ring
    linarith
  have hhi : digraphVol W Finset.univ * s i ≤
      edgeSubgradP W x i + edgeSubgradQ W x i + jR + 2 * r * medianSubgradAR W x α i := by
    have hδ : |ε| = ε := abs_of_pos hε_pos
    have hb := hpert_base ε
    rw [edgeSumAbs_coord_pert W x i hδ ht₁, absNetImbalance_coord_pert W x i hδ ht₂] at hb
    have hN := (weightedMedianDev_coord_pert_le hW hα i hδ ht₃).1 rfl
    have h2rN : 2 * r *
        (weightedMedianDev W (fun k ↦ if k = i then x i + ε else x k) - weightedMedianDev W x) ≤
        2 * r * (medianSubgradAR W x α i * ε) :=
      mul_le_mul_of_nonneg_left hN (mul_nonneg zero_le_two hr)
    have hjR_eq : (if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i * ε
        else |deltaDegree W i| * ε) = jR * ε := by
      dsimp only [jR]; split_ifs <;> ring
    rw [hjR_eq] at hb
    nlinarith
  have hlo : edgeSubgradP W x i - edgeSubgradQ W x i + jL + 2 * r * medianSubgradAL W x α i ≤
      digraphVol W Finset.univ * s i := by
    have hδ : |-ε| = ε := by rw [abs_neg, abs_of_pos hε_pos]
    have hb := hpert_base (-ε)
    rw [edgeSumAbs_coord_pert W x i hδ ht₁, absNetImbalance_coord_pert W x i hδ ht₂] at hb
    have hN := (weightedMedianDev_coord_pert_le hW hα i hδ ht₃).2 rfl
    have h2rN : 2 * r *
        (weightedMedianDev W (fun k ↦ if k = i then x i + -ε else x k) - weightedMedianDev W x) ≤
        2 * r * (-medianSubgradAL W x α i * ε) :=
      mul_le_mul_of_nonneg_left hN (mul_nonneg zero_le_two hr)
    have hjL_eq : (if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i * -ε
        else |deltaDegree W i| * ε) = -jL * ε := by
      dsimp only [jL]; split_ifs <;> ring
    rw [hjL_eq] at hb
    nlinarith
  exact ⟨hlo, hhi⟩

/-- Coordinate domination of `s ∈ vecSubdiff (dinkelbachQ W r) x` by `dsiBoundaryBOf W r x α`
across `maxPosCoords x`, `maxNegCoords x`, and `strictInnerCoords x`. -/
theorem dsiBoundaryBOf_coord_bounds {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hvol : 0 < digraphVol W Finset.univ) {r : ℝ} (hr : 0 ≤ r) {x : V → ℝ} (hx : 0 < ‖x‖)
    {α : ℝ} (hα : α ∈ weightedMedians W x) {s : V → ℝ} (hs : s ∈ vecSubdiff (dinkelbachQ W r) x)
    (i : V) :
    (i ∈ maxPosCoords x → dsiBoundaryBOf W r x α i / digraphVol W Finset.univ ≤ s i) ∧
      (i ∈ maxNegCoords x → s i ≤ dsiBoundaryBOf W r x α i / digraphVol W Finset.univ) ∧
      (i ∈ strictInnerCoords x →
        |s i| ≤ |dsiBoundaryBOf W r x α i| / digraphVol W Finset.univ ∧
          dsiBoundaryBOf W r x α i * dsiBoundaryChiOf W r x α i =
            |dsiBoundaryBOf W r x α i|) := by
  classical
  obtain ⟨hlo, hhi⟩ := apply_mem_Icc_of_mem_vecSubdiff_dinkelbachQ hW hvol hr hα hs i
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, fun hinner ↦ ?_⟩
  · have hchi : dsiBoundaryChiOf W r x α i = -1 := by simp [dsiBoundaryChiOf_apply, hpos]
    have ha := dsiBoundaryAOf_eq_medianSubgradAL_of_mem_maxPosCoords W r α hpos
    have hb_eq : dsiBoundaryBOf W r x α i = edgeSubgradP W x i - edgeSubgradQ W x i +
        (if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i else -|deltaDegree W i|) +
        2 * r * medianSubgradAL W x α i := by
      rw [dsiBoundaryBOf_apply, hchi, ha]; split_ifs <;> ring
    rw [div_le_iff₀ hvol, mul_comm, hb_eq]
    exact hlo
  · have hnot_pos : i ∉ maxPosCoords x :=
      Finset.disjoint_right.mp (disjoint_maxPosCoords_maxNegCoords hx) hneg
    have hchi : dsiBoundaryChiOf W r x α i = 1 := by
      simp [dsiBoundaryChiOf_apply, hnot_pos, hneg]
    have ha := dsiBoundaryAOf_eq_medianSubgradAR_of_mem_maxNegCoords W r hx α hneg
    have hb_eq : dsiBoundaryBOf W r x α i = edgeSubgradP W x i + edgeSubgradQ W x i +
        (if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i else |deltaDegree W i|) +
        2 * r * medianSubgradAR W x α i := by
      rw [dsiBoundaryBOf_apply, hchi, ha]; split_ifs <;> ring
    rw [le_div_iff₀ hvol, mul_comm, hb_eq]
    exact hhi
  · have hnot_pos : i ∉ maxPosCoords x :=
      Finset.disjoint_right.mp (disjoint_maxPosCoords_strictInnerCoords x) hinner
    have hnot_neg : i ∉ maxNegCoords x :=
      Finset.disjoint_right.mp (disjoint_maxNegCoords_strictInnerCoords x) hinner
    let base :=
      if absNetImbalance W x ≠ 0 then edgeSubgradP W x i + imbalanceSubgradL W x i
      else edgeSubgradP W x i
    let Q :=
      if absNetImbalance W x ≠ 0 then edgeSubgradQ W x i
      else |deltaDegree W i| + edgeSubgradQ W x i
    have hQ_nonneg : 0 ≤ Q := by
      dsimp only [Q]
      split_ifs
      · exact edgeSubgradQ_nonneg hW x i
      · exact add_nonneg (abs_nonneg _) (edgeSubgradQ_nonneg hW x i)
    let M := base + 2 * r * dsiBoundaryAOf W r x α i
    have hchi : dsiBoundaryChiOf W r x α i = posSign M := by
      rw [dsiBoundaryChiOf_apply]
      simp only [hnot_pos, hnot_neg, ↓reduceIte]
      dsimp only [M, base]; split_ifs <;> rfl
    have hb_form : dsiBoundaryBOf W r x α i = M + posSign M * Q := by
      rw [dsiBoundaryBOf_apply, hchi]
      dsimp only [M, base, Q]; split_ifs <;> ring
    have hb_abs : |dsiBoundaryBOf W r x α i| = |M| + Q := by
      rw [hb_form]
      rcases le_or_gt 0 M with hM | hM
      · rw [posSign_of_nonneg hM, one_mul, abs_of_nonneg hM, abs_of_nonneg (by linarith)]
      · rw [posSign_of_neg hM, neg_one_mul, abs_of_neg hM, abs_of_neg (by linarith)]; ring
    have hb_chi : dsiBoundaryBOf W r x α i * dsiBoundaryChiOf W r x α i =
        |dsiBoundaryBOf W r x α i| := by
      have hsq : posSign M * posSign M = 1 := by
        rcases posSign_eq_one_or_neg_one M with hp | hp <;> simp [hp]
      rw [hb_abs, hb_form, hchi]
      calc
        (M + posSign M * Q) * posSign M = M * posSign M + (posSign M * posSign M) * Q := by ring
        _ = |M| + Q := by rw [mul_posSign_self, hsq, one_mul]
    have ha_max : |base + 2 * r * medianSubgradAL W x α i| ≤ |M| ∧
        |base + 2 * r * medianSubgradAR W x α i| ≤ |M| := by
      dsimp only [M]
      rw [dsiBoundaryAOf_apply]
      by_cases hmed : i ∈ medianCoords x α
      · by_cases hcard : (medianCoords x α).card ≤ 1
        · have hnot2 : ¬ 2 ≤ (medianCoords x α).card := by omega
          simp only [hmed, not_true_eq_false, hcard, ↓reduceIte]
          have hL : medianSubgradAL W x α i = medianImbalanceA W x α := by
            simp [medianSubgradAL_apply, hmed, hnot2]
          have hR : medianSubgradAR W x α i = medianImbalanceA W x α := by
            simp [medianSubgradAR_apply, hmed, hnot2]
          rw [hL, hR]; exact ⟨le_rfl, le_rfl⟩
        · simp only [hmed, not_true_eq_false, hcard, hnot_pos, hnot_neg, ↓reduceIte]
          change |base + 2 * r * medianSubgradAL W x α i| ≤
              |base + 2 * r *
                if |base + 2 * r * medianSubgradAR W x α i| ≤
                    |base + 2 * r * medianSubgradAL W x α i| then
                  medianSubgradAL W x α i
                else medianSubgradAR W x α i| ∧ _
          split_ifs with habs
          · exact ⟨le_rfl, habs⟩
          · exact ⟨(not_le.mp habs).le, le_rfl⟩
      · simp only [hmed, not_false_eq_true, ↓reduceIte]
        have hL : medianSubgradAL W x α i = totalDegree W i * posSign (x i - α) := by
          simp [medianSubgradAL_apply, hmed]
        have hR : medianSubgradAR W x α i = totalDegree W i * posSign (x i - α) := by
          simp [medianSubgradAR_apply, hmed]
        rw [hL, hR]; exact ⟨le_rfl, le_rfl⟩
    have hlo_eq : edgeSubgradP W x i - edgeSubgradQ W x i +
        (if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i else -|deltaDegree W i|) +
        2 * r * medianSubgradAL W x α i =
        base + 2 * r * medianSubgradAL W x α i - Q := by
      dsimp only [base, Q]; split_ifs <;> ring
    have hhi_eq : edgeSubgradP W x i + edgeSubgradQ W x i +
        (if absNetImbalance W x ≠ 0 then imbalanceSubgradL W x i else |deltaDegree W i|) +
        2 * r * medianSubgradAR W x α i =
        base + 2 * r * medianSubgradAR W x α i + Q := by
      dsimp only [base, Q]; split_ifs <;> ring
    rw [hlo_eq] at hlo
    rw [hhi_eq] at hhi
    have hvs_abs : |digraphVol W Finset.univ * s i| ≤ |dsiBoundaryBOf W r x α i| := by
      rw [hb_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (base + 2 * r * medianSubgradAL W x α i), ha_max.1],
        by linarith [le_abs_self (base + 2 * r * medianSubgradAR W x α i), ha_max.2]⟩
    refine ⟨?_, hb_chi⟩
    rw [le_div_iff₀ hvol, mul_comm, ← abs_of_pos hvol, ← abs_mul]
    exact hvs_abs

private lemma notMem_setSgn_coord_iff {x : V → ℝ} (hx : 0 < ‖x‖) {i : V} {t : ℝ} :
    x i / ‖x‖ ∉ setSgn t ↔
      (i ∈ maxPosCoords x ∧ t < 0) ∨ (i ∈ maxNegCoords x ∧ 0 < t) ∨
        (i ∈ strictInnerCoords x ∧ t ≠ 0) := by
  rcases mem_maxPosCoords_or_maxNegCoords_or_strictInnerCoords x i with hp | hn | hi
  · have hnot_n : i ∉ maxNegCoords x :=
      Finset.disjoint_left.mp (disjoint_maxPosCoords_maxNegCoords hx) hp
    have hnot_i : i ∉ strictInnerCoords x :=
      Finset.disjoint_left.mp (disjoint_maxPosCoords_strictInnerCoords x) hp
    have hdiv : x i / ‖x‖ = 1 := by rw [mem_maxPosCoords_iff.mp hp, div_self hx.ne']
    simp only [hp, hnot_n, hnot_i, true_and, false_and, or_false, hdiv]
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · rw [setSgn_of_pos ht]; simp [not_lt.mpr ht.le]
    · rw [setSgn_zero]; norm_num
    · rw [setSgn_of_neg ht]; simp [ht]; norm_num
  · have hnot_p : i ∉ maxPosCoords x :=
      Finset.disjoint_right.mp (disjoint_maxPosCoords_maxNegCoords hx) hn
    have hnot_i : i ∉ strictInnerCoords x :=
      Finset.disjoint_left.mp (disjoint_maxNegCoords_strictInnerCoords x) hn
    have hdiv : x i / ‖x‖ = -1 := by rw [mem_maxNegCoords_iff.mp hn, neg_div, div_self hx.ne']
    simp only [hnot_p, hn, hnot_i, true_and, false_and, false_or, or_false, hdiv]
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · rw [setSgn_of_pos ht]; simp [ht]; norm_num
    · rw [setSgn_zero]; norm_num
    · rw [setSgn_of_neg ht]; simp [not_lt.mpr ht.le]
  · have hnot_p : i ∉ maxPosCoords x :=
      Finset.disjoint_right.mp (disjoint_maxPosCoords_strictInnerCoords x) hi
    have hnot_n : i ∉ maxNegCoords x :=
      Finset.disjoint_right.mp (disjoint_maxNegCoords_strictInnerCoords x) hi
    have habs_lt : |x i / ‖x‖| < 1 := by
      rw [abs_div, abs_of_pos hx, div_lt_one hx]
      exact mem_strictInnerCoords_iff.mp hi
    obtain ⟨hgt_m1, hlt_1⟩ := abs_lt.mp habs_lt
    simp only [hnot_p, hnot_n, hi, true_and, false_and, false_or]
    rcases lt_trichotomy 0 t with ht | rfl | ht
    · rw [setSgn_of_pos ht]; simp [ht.ne', hlt_1.ne]
    · rw [setSgn_zero, Set.mem_Icc]; simp [hgt_m1.le, hlt_1.le]
    · rw [setSgn_of_neg ht]; simp [ht.ne, hgt_m1.ne']

/-- Exact equivalence `0 < b_i χ_i ↔ x_i / ‖x‖ ∉ setSgn(b_i)` for `dsiBoundaryBOf W r x α i` under
`IsNonnegWeightMatrix` and `0 < ‖x‖`. -/
theorem pos_dsiBoundaryBOf_mul_chi_iff_notMem_setSgn {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (r : ℝ) {x : V → ℝ} (hx : 0 < ‖x‖) (α : ℝ) (i : V) :
    0 < dsiBoundaryBOf W r x α i * dsiBoundaryChiOf W r x α i ↔
      x i / ‖x‖ ∉ setSgn (dsiBoundaryBOf W r x α i) := by
  classical
  rw [notMem_setSgn_coord_iff hx]
  rcases mem_maxPosCoords_or_maxNegCoords_or_strictInnerCoords x i with hp | hn | hi
  · have hnot_n : i ∉ maxNegCoords x :=
      Finset.disjoint_left.mp (disjoint_maxPosCoords_maxNegCoords hx) hp
    have hnot_i : i ∉ strictInnerCoords x :=
      Finset.disjoint_left.mp (disjoint_maxPosCoords_strictInnerCoords x) hp
    have hchi : dsiBoundaryChiOf W r x α i = -1 := by simp [dsiBoundaryChiOf_apply, hp]
    simp only [hp, hnot_n, hnot_i, true_and, false_and, or_false, hchi, mul_neg_one, neg_pos]
  · have hnot_p : i ∉ maxPosCoords x :=
      Finset.disjoint_right.mp (disjoint_maxPosCoords_maxNegCoords hx) hn
    have hnot_i : i ∉ strictInnerCoords x :=
      Finset.disjoint_left.mp (disjoint_maxNegCoords_strictInnerCoords x) hn
    have hchi : dsiBoundaryChiOf W r x α i = 1 := by
      simp [dsiBoundaryChiOf_apply, hnot_p, hn]
    simp only [hnot_p, hn, hnot_i, true_and, false_and, false_or, or_false, hchi, mul_one]
  · have hnot_p : i ∉ maxPosCoords x :=
      Finset.disjoint_right.mp (disjoint_maxPosCoords_strictInnerCoords x) hi
    have hnot_n : i ∉ maxNegCoords x :=
      Finset.disjoint_right.mp (disjoint_maxNegCoords_strictInnerCoords x) hi
    let M :=
      (if absNetImbalance W x ≠ 0 then edgeSubgradP W x i + imbalanceSubgradL W x i
        else edgeSubgradP W x i) + 2 * r * dsiBoundaryAOf W r x α i
    let Q :=
      if absNetImbalance W x ≠ 0 then edgeSubgradQ W x i
      else |deltaDegree W i| + edgeSubgradQ W x i
    have hQ_nonneg : 0 ≤ Q := by
      dsimp only [Q]
      split_ifs
      · exact edgeSubgradQ_nonneg hW x i
      · exact add_nonneg (abs_nonneg _) (edgeSubgradQ_nonneg hW x i)
    have hchi : dsiBoundaryChiOf W r x α i = posSign M := by
      rw [dsiBoundaryChiOf_apply]
      simp only [hnot_p, hnot_n, ↓reduceIte]
      dsimp only [M]; split_ifs <;> rfl
    have hb_form : dsiBoundaryBOf W r x α i = M + posSign M * Q := by
      rw [dsiBoundaryBOf_apply, hchi]
      dsimp only [M, Q]; split_ifs <;> ring
    have hb_abs : |dsiBoundaryBOf W r x α i| = |M| + Q := by
      rw [hb_form]
      rcases le_or_gt 0 M with hM | hM
      · rw [posSign_of_nonneg hM, one_mul, abs_of_nonneg hM, abs_of_nonneg (by linarith)]
      · rw [posSign_of_neg hM, neg_one_mul, abs_of_neg hM, abs_of_neg (by linarith)]; ring
    have hb_chi : dsiBoundaryBOf W r x α i * dsiBoundaryChiOf W r x α i =
        |dsiBoundaryBOf W r x α i| := by
      have hsq : posSign M * posSign M = 1 := by
        rcases posSign_eq_one_or_neg_one M with hp | hp <;> simp [hp]
      rw [hb_abs, hb_form, hchi]
      calc
        (M + posSign M * Q) * posSign M = M * posSign M + (posSign M * posSign M) * Q := by ring
        _ = |M| + Q := by rw [mul_posSign_self, hsq, one_mul]
    simp only [hnot_p, hnot_n, hi, true_and, false_and, false_or, hb_chi, abs_pos]

/-- Boundary sign-violation propagation: for any nonconstant vector `x`, weighted median
`α ∈ weightedMedians W x`, and subgradient `s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x`,
if `x i / ‖x‖ ∉ setSgn (s i)` at coordinate `i`, then
`0 < dsiBoundaryB W x α i * dsiBoundaryChi W x α i` and
`x i / ‖x‖ ∉ setSgn (dsiBoundaryB W x α i)`. -/
theorem pos_mul_chi_and_notMem_setSgn_of_notMem_setSgn {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hvol : 0 < digraphVol W Finset.univ) {x : V → ℝ}
    (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x) {s : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) {i : V}
    (hi : x i / ‖x‖ ∉ setSgn (s i)) :
    0 < dsiBoundaryB W x α i * dsiBoundaryChi W x α i ∧
      x i / ‖x‖ ∉ setSgn (dsiBoundaryB W x α i) := by
  have hr : 0 ≤ dsiRatio W x := by
    rw [dsiRatio_def]
    exact div_nonneg (dsiNumerator_nonneg hW x) (weightedMedianDev_nonneg hW x)
  have hnorm : 0 < ‖x‖ := hx.norm_pos
  have hdom := dsiBoundaryBOf_coord_bounds hW hvol hr hnorm hα hs i
  have hnot_b : x i / ‖x‖ ∉ setSgn (dsiBoundaryB W x α i) := by
    rw [notMem_setSgn_coord_iff hnorm] at hi ⊢
    rcases hi with ⟨hp, hsi⟩ | ⟨hn, hsi⟩ | ⟨hin, hsi⟩
    · left
      refine ⟨hp, ?_⟩
      have hle := hdom.1 hp
      have hdiv_neg : dsiBoundaryB W x α i / digraphVol W Finset.univ < 0 := hle.trans_lt hsi
      exact ((div_neg_iff.mp hdiv_neg).resolve_left fun ⟨_, hvn⟩ ↦ not_lt.mpr hvn.le hvol).1
    · right; left
      refine ⟨hn, ?_⟩
      have hle := hdom.2.1 hn
      have hdiv_pos : 0 < dsiBoundaryB W x α i / digraphVol W Finset.univ := hsi.trans_le hle
      exact ((div_pos_iff.mp hdiv_pos).resolve_right fun ⟨_, hvn⟩ ↦ not_lt.mpr hvn.le hvol).1
    · right; right
      refine ⟨hin, fun hb0 ↦ ?_⟩
      have habs_le : |s i| ≤ |dsiBoundaryB W x α i| / digraphVol W Finset.univ :=
        (hdom.2.2 hin).1
      rw [hb0, abs_zero, zero_div] at habs_le
      exact hsi (abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg _)))
  exact ⟨(pos_dsiBoundaryBOf_mul_chi_iff_notMem_setSgn hW (dsiRatio W x) hnorm α i).mpr hnot_b,
    hnot_b⟩

/-- Boundary sign-violation implication (`eq. (3.25)`): if `x i / ‖x‖ ∉ setSgn (s i)` for some
subgradient `s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x`, then
`x i / ‖x‖ ∉ setSgn (dsiBoundaryB W x α i)`. -/
theorem notMem_setSgn_dsiBoundaryB_of_notMem_setSgn {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hvol : 0 < digraphVol W Finset.univ) {x : V → ℝ}
    (hx : IsNonconstantVec x) {α : ℝ} (hα : α ∈ weightedMedians W x) {s : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) {i : V}
    (hi : x i / ‖x‖ ∉ setSgn (s i)) :
    x i / ‖x‖ ∉ setSgn (dsiBoundaryB W x α i) :=
  (pos_mul_chi_and_notMem_setSgn_of_notMem_setSgn hW hvol hx hα hs hi).2

end CoordinateBounds

end Papers.arxiv_2506_23131

end
