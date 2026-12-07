module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Mifrani, Dominikus Noll, "Linear
   programming for finite-horizon vector-valued Markov decision processes", arXiv:2502.13697,
   https://arxiv.org/abs/2502.13697v3, DOI: https://doi.org/10.61208/pjo-2025-028. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Logic.Relation
public import Papers.arxiv_2502_13697.VectorLP

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polyhedral Vertex Adjacency, Simplex Pivots, and Efficient-Vertex Graph Connectedness

This module develops the polyhedral edge and 1-skeleton geometry underlying Section 7 of Mifrani
and Noll's finite-horizon vector-valued Markov decision process (vMDP) paper:

1. **Geometric vertex adjacency (`IsAdjacentVertex`)**: two distinct extreme points `x, y` of
   `lpFeasibleSet A b` are adjacent iff `segment ℝ x y` is an extreme subset (edge) of
   `lpFeasibleSet A b`, characterized by 1-dimensionality of the active-zero nullspace
   `{w | A *ᵥ w = 0 ∧ ∀ j, x j = 0 → y j = 0 → w j = 0}` (`isExtreme_segment_lpFeasibleSet_iff`).
2. **Simplex pivot adjacency criterion**: if `x` and `x'` are basic feasible solutions for bases
   `B` and `B'` with `(B' \ B).card ≤ 1`, then `x = x'` or `IsAdjacentVertex A b x x'`
   (`isAdjacentVertex_or_eq_of_card_sdiff_le_one`), and under non-degeneracy distinct bases yield
   distinct vertices (`ne_of_isNonDegenerateBFS_of_ne_basis`).
3. **Coordinate-zero faces, optimal faces, and 1-skeleton connectedness**: every nonempty optimal
   face `optimalFace A b w` coincides with a coordinate-zero face `coordZeroFace A b Z` via
   strong LP duality (`exists_coordZeroFace_eq_optimalFace`), and the vertices of any bounded
   coordinate-zero or optimal face form a connected subgraph of the polyhedral 1-skeleton
   (`reflTransGen_isAdjacentVertex_coordZeroFace`, `reflTransGen_isAdjacentVertex_optimalFace`).
4. **Connectedness of efficient vertices (`IsEfficientVertex`)**: for any bounded standard-form
   vector LP `V-max {C *ᵥ x | A *ᵥ x = b, x ≥ 0}`, the efficient vertices form a connected
   subgraph of the polyhedral 1-skeleton via a positive-weight homotopy
   (`reflTransGen_isAdjacentVertex_isEfficientVertex`), so any non-unique efficient vertex has at
   least one adjacent efficient vertex (`exists_isAdjacentVertex_isEfficientVertex_of_exists_ne`).

## Main declarations

- `IsAdjacentVertex`, `isAdjacentVertex_def`, `isAdjacentVertex_iff`,
  `IsAdjacentVertex.left_mem`, `IsAdjacentVertex.right_mem`, `IsAdjacentVertex.ne`,
  `IsAdjacentVertex.isExtreme`, `IsAdjacentVertex.symm`, `isExtreme_segment_lpFeasibleSet_iff`.
- `isAdjacentVertex_or_eq_of_card_sdiff_le_one`, `ne_of_isNonDegenerateBFS_of_ne_basis`,
  `isAdjacentVertex_of_isNonDegenerateBFS`.
- `coordZeroFace`, `coordZeroFace_def`, `mem_coordZeroFace_iff`, `coordZeroFace_subset`,
  `isExtreme_coordZeroFace`, `extremePoints_coordZeroFace`.
- `optimalFace`, `optimalFace_def`, `mem_optimalFace_iff`, `optimalFace_subset`,
  `isExtreme_optimalFace`, `exists_coordZeroFace_eq_optimalFace`,
  `mem_optimalFace_iff_forall_extremePoints`.
- `reflTransGen_isAdjacentVertex_coordZeroFace`, `reflTransGen_isAdjacentVertex_optimalFace`.
- `IsEfficientVertex`, `isEfficientVertex_def`, `isEfficientVertex_iff`,
  `IsEfficientVertex.mem_extremePoints`, `IsEfficientVertex.isEfficientSol`,
  `reflTransGen_isAdjacentVertex_isEfficientVertex`,
  `exists_isAdjacentVertex_isEfficientVertex_of_exists_ne`,
  `isEfficientSol_of_mem_openSegment_isExtreme`, `isEfficientVertex_of_mem_openSegment_isExtreme`.

## Source correspondence

Corresponds to Section 7 (`\label{sect_algo}`, simplex pivot adjacency and efficient-vertex
connectedness underlying Proposition 7.5) of `pjo-sample_1_.tex`
(`arXiv:2502.13697`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2502_13697

/-! ### Private Helpers -/

private lemma exists_pos_step_nonneg {n : Type*} [Finite n] {x d : n → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hd : ∀ j, x j = 0 → 0 ≤ d j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, 0 ≤ x j + t * d j := by
  classical
  have := Fintype.ofFinite n
  let S : ℝ := ∑ j : n, if 0 < x j then |d j| / x j else 0
  have hterm : ∀ j : n, 0 ≤ (if 0 < x j then |d j| / x j else 0) := fun j ↦ by
    split_ifs with h
    · exact div_nonneg (abs_nonneg _) h.le
    · exact le_rfl
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ hterm j
  refine ⟨(1 + S)⁻¹, inv_pos.mpr (by linarith), fun j ↦ ?_⟩
  rcases (hx j).eq_or_lt with hxj | hxj
  · rw [← hxj, zero_add]; exact mul_nonneg (inv_nonneg.mpr (by linarith)) (hd j hxj.symm)
  · have hle : |d j| / x j ≤ S := by
      simpa [S, hxj] using Finset.single_le_sum (fun k _ ↦ hterm k) (Finset.mem_univ j)
    rw [div_le_iff₀ hxj] at hle
    have hmul : (1 + S)⁻¹ * |d j| ≤ x j := by
      rw [inv_mul_le_iff₀ (by linarith)]; nlinarith [hxj.le, abs_nonneg (d j)]
    have hneg : -(1 + S)⁻¹ * |d j| ≤ (1 + S)⁻¹ * d j := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (d j))
        (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 1 + S))
      linarith
    linarith

private lemma bddAbove_dotProduct_of_bounded {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : ∃ M : ℝ, ∀ y ∈ lpFeasibleSet A b, ∀ j, y j ≤ M) (w : n → ℝ) :
    BddAbove ((w ⬝ᵥ ·) '' lpFeasibleSet A b) := by
  obtain ⟨M, hM⟩ := hbdd
  let M₀ : ℝ := max M 0
  refine ⟨∑ j : n, |w j| * M₀, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  change w ⬝ᵥ y ≤ ∑ j : n, |w j| * M₀
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hy0 : 0 ≤ y j := (mem_lpFeasibleSet_iff.mp hy).2 j
  have hyM : y j ≤ M₀ := (hM y hy j).trans (le_max_left M 0)
  calc
    w j * y j ≤ |w j| * y j := mul_le_mul_of_nonneg_right (le_abs_self _) hy0
    _ ≤ |w j| * M₀ := mul_le_mul_of_nonneg_left hyM (abs_nonneg _)

private lemma reflTransGen_of_closed_cover_Icc {α : Type*}
    (S : Finset α) (I : α → Set ℝ)
    (hclosed : ∀ a ∈ S, IsClosed (I a))
    (hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ a ∈ S, I a)
    {a₀ a₁ : α} (ha₀ : a₀ ∈ S) (ha₁ : a₁ ∈ S)
    (h0 : (0 : ℝ) ∈ I a₀) (h1 : (1 : ℝ) ∈ I a₁) :
    Relation.ReflTransGen (fun x y ↦ x ∈ S ∧ y ∈ S ∧ (I x ∩ I y).Nonempty) a₀ a₁ := by
  classical
  let G : α → α → Prop := fun x y ↦ x ∈ S ∧ y ∈ S ∧ (I x ∩ I y).Nonempty
  let R : Finset α := S.filter fun z ↦ Relation.ReflTransGen G a₀ z
  have hmemR : ∀ z : α, z ∈ R ↔ z ∈ S ∧ Relation.ReflTransGen G a₀ z := fun z ↦ by
    dsimp only [R]; exact Finset.mem_filter
  let Aset : Set ℝ := ⋃ z ∈ R, I z
  let Bset : Set ℝ := ⋃ z ∈ S \ R, I z
  have hAclosed : IsClosed Aset :=
    isClosed_biUnion_finset fun z hz ↦ hclosed z ((hmemR z).mp hz).1
  have hBclosed : IsClosed Bset :=
    isClosed_biUnion_finset fun z hz ↦ hclosed z (Finset.mem_sdiff.mp hz).1
  have hunion : Set.Icc (0 : ℝ) 1 ⊆ Aset ∪ Bset := fun t ht ↦ by
    obtain ⟨z, hzS, hzt⟩ := Set.mem_iUnion₂.mp (hcov ht)
    by_cases hzR : z ∈ R
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨z, hzR, hzt⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hzS, hzR⟩, hzt⟩)
  have ha₀R : a₀ ∈ R := (hmemR a₀).mpr ⟨ha₀, Relation.ReflTransGen.refl⟩
  have h0A : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ Aset :=
    ⟨Set.left_mem_Icc.mpr zero_le_one, Set.mem_iUnion₂.mpr ⟨a₀, ha₀R, h0⟩⟩
  by_cases ha₁R : a₁ ∈ R
  · exact ((hmemR a₁).mp ha₁R).2
  · have h1B : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ Bset :=
      ⟨Set.right_mem_Icc.mpr zero_le_one,
        Set.mem_iUnion₂.mpr ⟨a₁, Finset.mem_sdiff.mpr ⟨ha₁, ha₁R⟩, h1⟩⟩
    obtain ⟨t, _, htA, htB⟩ :=
      isPreconnected_Icc_aux (0 : ℝ) 1 Aset Bset zero_le_one hAclosed hBclosed hunion h0A h1B
    obtain ⟨z₁, hz₁R, htz₁⟩ := Set.mem_iUnion₂.mp htA
    obtain ⟨z₂, hz₂SR, htz₂⟩ := Set.mem_iUnion₂.mp htB
    obtain ⟨hz₁S, hpath₁⟩ := (hmemR z₁).mp hz₁R
    obtain ⟨hz₂S, hz₂notR⟩ := Finset.mem_sdiff.mp hz₂SR
    have hG : G z₁ z₂ := ⟨hz₁S, hz₂S, ⟨t, htz₁, htz₂⟩⟩
    exact False.elim (hz₂notR ((hmemR z₂).mpr ⟨hz₂S, hpath₁.tail hG⟩))

/-! ### 1. Geometric Vertex Adjacency on `lpFeasibleSet A b` -/

section VertexAdjacency

variable {m n : Type*}

/-- Two distinct extreme points `x` and `y` of `lpFeasibleSet A b` are adjacent vertices if the
closed line segment joining them is an extreme subset (edge) of `lpFeasibleSet A b`. -/
def IsAdjacentVertex [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x y : n → ℝ) : Prop :=
  x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧
  y ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧
  x ≠ y ∧
  IsExtreme ℝ (lpFeasibleSet A b) (segment ℝ x y)

/-- Definitional equality for `IsAdjacentVertex`. -/
theorem isAdjacentVertex_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x y : n → ℝ) :
    IsAdjacentVertex A b x y =
      (x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧
        y ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧
        x ≠ y ∧
        IsExtreme ℝ (lpFeasibleSet A b) (segment ℝ x y)) := by rfl

/-- Characterization of `IsAdjacentVertex`. -/
theorem isAdjacentVertex_iff [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ} :
    IsAdjacentVertex A b x y ↔
      x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧
      y ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧
      x ≠ y ∧
      IsExtreme ℝ (lpFeasibleSet A b) (segment ℝ x y) := by rfl

/-- The left endpoint of an adjacent vertex pair is an extreme point of `lpFeasibleSet A b`. -/
theorem IsAdjacentVertex.left_mem [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ}
    (h : IsAdjacentVertex A b x y) : x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) :=
  h.1

/-- The right endpoint of an adjacent vertex pair is an extreme point of `lpFeasibleSet A b`. -/
theorem IsAdjacentVertex.right_mem [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ}
    (h : IsAdjacentVertex A b x y) : y ∈ Set.extremePoints ℝ (lpFeasibleSet A b) :=
  h.2.1

/-- Adjacent vertices are distinct. -/
theorem IsAdjacentVertex.ne [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ}
    (h : IsAdjacentVertex A b x y) : x ≠ y :=
  h.2.2.1

/-- The segment joining two adjacent vertices is an extreme subset of `lpFeasibleSet A b`. -/
theorem IsAdjacentVertex.isExtreme [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ}
    (h : IsAdjacentVertex A b x y) : IsExtreme ℝ (lpFeasibleSet A b) (segment ℝ x y) :=
  h.2.2.2

/-- Vertex adjacency is symmetric. -/
theorem IsAdjacentVertex.symm [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ}
    (h : IsAdjacentVertex A b x y) : IsAdjacentVertex A b y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, segment_symm ℝ x y ▸ h.2.2.2⟩

/-- For distinct extreme points `x ≠ y` of `lpFeasibleSet A b`, the segment joining `x` and `y`
is an extreme subset of `lpFeasibleSet A b` if and only if every null vector of `A` vanishing on
`{j | x j = 0 ∧ y j = 0}` is a scalar multiple of `y - x`. -/
theorem isExtreme_segment_lpFeasibleSet_iff [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x y : n → ℝ}
    (hx : x ∈ Set.extremePoints ℝ (lpFeasibleSet A b))
    (hy : y ∈ Set.extremePoints ℝ (lpFeasibleSet A b))
    (hne : x ≠ y) :
    IsExtreme ℝ (lpFeasibleSet A b) (segment ℝ x y) ↔
      ∀ w : n → ℝ, A *ᵥ w = 0 → (∀ j, x j = 0 → y j = 0 → w j = 0) →
        ∃ c : ℝ, w = c • (y - x) := by
  constructor
  · intro hext w hAw hsupp
    let m₀ : n → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hm₀_seg : m₀ ∈ segment ℝ x y :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm₀_feas : m₀ ∈ lpFeasibleSet A b := hext.subset hm₀_seg
    have hw0 : ∀ j, m₀ j = 0 → w j = 0 := fun j hm₀j ↦ by
      have hxj0 : 0 ≤ x j := (mem_lpFeasibleSet_iff.mp hx.1).2 j
      have hyj0 : 0 ≤ y j := (mem_lpFeasibleSet_iff.mp hy.1).2 j
      have heq : (1 / 2 : ℝ) * x j + (1 / 2 : ℝ) * y j = 0 := hm₀j
      exact hsupp j (by linarith) (by linarith)
    obtain ⟨t₁, ht₁, hpos₁⟩ :=
      exists_pos_step_nonneg (mem_lpFeasibleSet_iff.mp hm₀_feas).2 fun j hj ↦ (hw0 j hj).ge
    obtain ⟨t₂, ht₂, hpos₂⟩ :=
      exists_pos_step_nonneg (mem_lpFeasibleSet_iff.mp hm₀_feas).2 (d := -w) fun j hj ↦ by
        simp [hw0 j hj]
    let t : ℝ := min t₁ t₂
    have ht : 0 < t := lt_min ht₁ ht₂
    have hplus : m₀ + t • w ∈ lpFeasibleSet A b := by
      rw [mem_lpFeasibleSet_iff]
      refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul,
        (mem_lpFeasibleSet_iff.mp hm₀_feas).1, hAw, smul_zero, add_zero], fun j ↦ ?_⟩
      have h1 := hpos₁ j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hwj : 0 ≤ w j
      · exact add_nonneg ((mem_lpFeasibleSet_iff.mp hm₀_feas).2 j) (mul_nonneg ht.le hwj)
      · have hle : t₁ * w j ≤ t * w j :=
          mul_le_mul_of_nonpos_right (min_le_left t₁ t₂) (le_of_not_ge hwj)
        linarith
    have hminus : m₀ + (-t) • w ∈ lpFeasibleSet A b := by
      rw [mem_lpFeasibleSet_iff]
      refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul,
        (mem_lpFeasibleSet_iff.mp hm₀_feas).1, hAw, smul_zero, add_zero], fun j ↦ ?_⟩
      have h2 := hpos₂ j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg] at h2 ⊢
      by_cases hwj : 0 ≤ w j
      · have hle : t * w j ≤ t₂ * w j :=
          mul_le_mul_of_nonneg_right (min_le_right t₁ t₂) hwj
        linarith
      · have hnonneg : 0 ≤ (-t) * w j :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) (le_of_not_ge hwj)
        linarith [(mem_lpFeasibleSet_iff.mp hm₀_feas).2 j]
    have hm₀_open : m₀ ∈ openSegment ℝ (m₀ + t • w) (m₀ + (-t) • w) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring⟩
    obtain ⟨a, c, ha, hc, hac, hcomb⟩ :=
      hext.left_mem_of_mem_openSegment hplus hminus hm₀_seg hm₀_open
    refine ⟨(c - 1 / 2) / t, ?_⟩
    ext j
    have hcj := congrFun hcomb j
    simp only [m₀, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hcj ⊢
    have ha_eq : a = 1 - c := by linarith
    rw [ha_eq] at hcj
    have htw : t * w j = (c - 1 / 2) * (y j - x j) := by linarith
    calc
      w j = (t * w j) / t := by field_simp [ht.ne']
      _ = (c - 1 / 2) / t * (y j - x j) := by rw [htw]; ring
  · intro hspan
    refine ⟨(convex_lpFeasibleSet A b).segment_subset hx.1 hy.1, ?_⟩
    intro p₁ hp₁ p₂ hp₂ z hz_seg hz_open
    rw [← insert_endpoints_openSegment ℝ x y] at hz_seg
    rcases hz_seg with hzx | hzy | hz_xy
    · rw [hzx] at hz_open
      rw [hx.2 hp₁ hp₂ hz_open]
      exact left_mem_segment ℝ x y
    · rw [hzy] at hz_open
      rw [hy.2 hp₁ hp₂ hz_open]
      exact right_mem_segment ℝ x y
    · obtain ⟨a, c, ha, hc, _, hzac⟩ := hz_open
      obtain ⟨r, s, hr, hs, _, hzrs⟩ := hz_xy
      have hsupp : ∀ j, x j = 0 → y j = 0 → (p₁ - x) j = 0 := fun j hxj hyj ↦ by
        have hzj : z j = 0 := by
          have := congrFun hzrs j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hxj, hyj, mul_zero,
            add_zero] at this
          exact this.symm
        have hsum : a * p₁ j + c * p₂ j = 0 := by
          have := congrFun hzac j
          simpa [hzj] using this
        have hp₁0 : 0 ≤ p₁ j := (mem_lpFeasibleSet_iff.mp hp₁).2 j
        have hp₂0 : 0 ≤ p₂ j := (mem_lpFeasibleSet_iff.mp hp₂).2 j
        have hp₁_eq : p₁ j = 0 :=
          (mul_eq_zero.mp (by nlinarith)).resolve_left ha.ne'
        simp [hp₁_eq, hxj]
      have hAp₁ : A *ᵥ (p₁ - x) = 0 := by
        rw [Matrix.mulVec_sub, (mem_lpFeasibleSet_iff.mp hp₁).1,
          (mem_lpFeasibleSet_iff.mp hx.1).1, sub_self]
      obtain ⟨α, hα⟩ := hspan (p₁ - x) hAp₁ hsupp
      have hp₁_eq : p₁ = (1 - α) • x + α • y := by
        ext j
        have := congrFun hα j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith
      have hα0 : 0 ≤ α := by
        by_contra hlt
        push Not at hlt
        have hden : 0 < 1 - α := by linarith
        have hx_open : x ∈ openSegment ℝ p₁ y :=
          ⟨1 / (1 - α), (-α) / (1 - α), div_pos zero_lt_one hden,
            div_pos (neg_pos.mpr hlt) hden, by field_simp [hden.ne']; ring, by
            ext j
            rw [hp₁_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hden.ne']
            ring⟩
        have hp₁x : p₁ = x := hx.2 hp₁ hy.1 hx_open
        have hzero : α • (y - x) = 0 := by rw [← hα, hp₁x, sub_self]
        have hyx : y - x = 0 := (smul_eq_zero.mp hzero).resolve_left hlt.ne
        exact hne (sub_eq_zero.mp hyx).symm
      have hα1 : α ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hαpos : 0 < α := by linarith
        have hy_open : y ∈ openSegment ℝ x p₁ :=
          ⟨(α - 1) / α, 1 / α, div_pos (by linarith) hαpos, div_pos zero_lt_one hαpos,
            by field_simp [hαpos.ne']; ring, by
            ext j
            rw [hp₁_eq]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            field_simp [hαpos.ne']
            ring⟩
        have hxy : x = y := hy.2 hx.1 hp₁ hy_open
        exact hne hxy
      exact ⟨1 - α, α, sub_nonneg.mpr hα1, hα0, sub_add_cancel 1 α, hp₁_eq.symm⟩

end VertexAdjacency

/-! ### 2. Simplex Pivot Adjacency Criterion -/

section SimplexPivot

variable {m n : Type*}

/-- **Simplex pivot adjacency criterion**: if `x` and `x'` are basic feasible solutions of
`lpFeasibleSet A b` associated with bases `B` and `B'` such that `(B' \ B).card ≤ 1`, then either
`x = x'` (a degenerate pivot) or `x` and `x'` are adjacent vertices of `lpFeasibleSet A b`. -/
theorem isAdjacentVertex_or_eq_of_card_sdiff_le_one [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {B B' : Finset n} {x x' : n → ℝ}
    (hx : IsBasicFeasibleFor A b B x) (hx' : IsBasicFeasibleFor A b B' x')
    (hcard : let _ := Classical.decEq n; (B' \ B).card ≤ 1) :
    x = x' ∨ IsAdjacentVertex A b x x' := by
  classical
  have hcard' : (B' \ B).card ≤ 1 := by convert hcard
  have hx_ext : x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) :=
    (isBFS_iff.mpr ⟨B, hx⟩).mem_extremePoints
  have hx'_ext : x' ∈ Set.extremePoints ℝ (lpFeasibleSet A b) :=
    (isBFS_iff.mpr ⟨B', hx'⟩).mem_extremePoints
  by_cases heq : x = x'
  · exact Or.inl heq
  · refine Or.inr ⟨hx_ext, hx'_ext, heq,
      (isExtreme_segment_lpFeasibleSet_iff hx_ext hx'_ext heq).mpr ?_⟩
    obtain ⟨hB, hx_eq, _⟩ := isBasicFeasibleFor_iff.mp hx
    obtain ⟨hB', hx'_eq, _⟩ := isBasicFeasibleFor_iff.mp hx'
    have hx_notMem : ∀ j ∉ B, x j = 0 := fun j hj ↦ by
      rw [hx_eq]; exact basicSolution_apply_of_notMem hB b hj
    have hx'_notMem : ∀ j ∉ B', x' j = 0 := fun j hj ↦ by
      rw [hx'_eq]; exact basicSolution_apply_of_notMem hB' b hj
    have hAdiff : A *ᵥ (x' - x) = 0 := by
      rw [Matrix.mulVec_sub, hx'_eq, hx_eq, mulVec_basicSolution, mulVec_basicSolution, sub_self]
    have hdiff_ne : x' - x ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
    intro w hAw hsupp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard' with h0 | h1
    · have hsub : B' ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have hdiff0 : x' - x = basicSolution hB 0 :=
        eq_basicSolution_of_mulVec_eq_of_support_subset hB hAdiff fun j hj ↦ by
          simp [hx_notMem j hj, hx'_notMem j fun hj' ↦ hj (hsub hj')]
      have hzero : basicSolution hB 0 = 0 := by
        ext j; by_cases hj : j ∈ B <;> simp [hj]
      exact False.elim (hdiff_ne (hdiff0.trans hzero))
    · obtain ⟨j₀, hj₀_diff⟩ := Finset.card_eq_one.mp h1
      have hj₀B : j₀ ∉ B := (Finset.mem_sdiff.mp (hj₀_diff ▸ Finset.mem_singleton_self j₀)).2
      have hnotMem_ins : ∀ j ∉ insert j₀ B, j ∉ B ∧ j ∉ B' := fun j hj ↦ by
        rw [Finset.mem_insert, not_or] at hj
        refine ⟨hj.2, fun hjB' ↦ hj.1 ?_⟩
        have : j ∈ B' \ B := Finset.mem_sdiff.mpr ⟨hjB', hj.2⟩
        rw [hj₀_diff, Finset.mem_singleton] at this
        exact this
      have hdx₀ : (x' - x) j₀ ≠ 0 := by
        intro h0
        have hdiff0 : x' - x = basicSolution hB 0 :=
          eq_basicSolution_of_mulVec_eq_of_support_subset hB hAdiff fun j hj ↦ by
            by_cases hj_eq : j = j₀
            · subst hj_eq; exact h0
            · have h2 := hnotMem_ins j (by simp [hj_eq, hj])
              simp [hx_notMem j h2.1, hx'_notMem j h2.2]
        have hzero : basicSolution hB 0 = 0 := by
          ext j; by_cases hj : j ∈ B <;> simp [hj]
        exact hdiff_ne (hdiff0.trans hzero)
      let c : ℝ := w j₀ / (x' - x) j₀
      let u : n → ℝ := w - c • (x' - x)
      have hAu : A *ᵥ u = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAw, hAdiff, smul_zero, sub_zero]
      have hu_supp : ∀ j ∉ B, u j = 0 := fun j hj ↦ by
        by_cases hj_eq : j = j₀
        · subst hj_eq
          have hdx₀' : x' j - x j ≠ 0 := hdx₀
          simp only [u, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [div_mul_cancel₀ _ hdx₀', sub_self]
        · have h2 := hnotMem_ins j (by simp [hj_eq, hj])
          have hwj : w j = 0 := hsupp j (hx_notMem j h2.1) (hx'_notMem j h2.2)
          simp [u, hwj, hx_notMem j h2.1, hx'_notMem j h2.2]
      have hu0 : u = basicSolution hB 0 :=
        eq_basicSolution_of_mulVec_eq_of_support_subset hB hAu hu_supp
      have hzero : basicSolution hB 0 = 0 := by
        ext j; by_cases hj : j ∈ B <;> simp [hj]
      exact ⟨c, sub_eq_zero.mp (hu0.trans hzero)⟩

/-- Distinct LP bases produce distinct basic feasible solutions whenever one of them is
non-degenerate. -/
theorem ne_of_isNonDegenerateBFS_of_ne_basis [Fintype m]
    {A : Matrix m n ℝ} {b : m → ℝ} {B B' : Finset n} {x x' : n → ℝ}
    (hx : IsNonDegenerateBFS A b B x) (hx' : IsBasicFeasibleFor A b B' x')
    (hBB' : B ≠ B') :
    x ≠ x' := by
  intro heq
  obtain ⟨hx_bfs, hpos⟩ := isNonDegenerateBFS_iff.mp hx
  obtain ⟨hB, _, _⟩ := isBasicFeasibleFor_iff.mp hx_bfs
  obtain ⟨hB', hx'_eq, _⟩ := isBasicFeasibleFor_iff.mp hx'
  have hsub : B ⊆ B' := fun j hj ↦ by
    by_contra hjB'
    have hxj0 : x' j = 0 := by
      rw [hx'_eq]; exact basicSolution_apply_of_notMem hB' b hjB'
    rw [← heq] at hxj0
    exact (hpos j hj).ne' hxj0
  have hcardB := (isLPBasis_iff.mp hB).1
  have hcardB' := (isLPBasis_iff.mp hB').1
  exact hBB' (Finset.eq_of_subset_of_card_le hsub (by rw [hcardB, hcardB']))

/-- A single-column pivot from a non-degenerate basic feasible solution to a distinct basis
yields an adjacent vertex of `lpFeasibleSet A b`. -/
theorem isAdjacentVertex_of_isNonDegenerateBFS [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {B B' : Finset n} {x x' : n → ℝ}
    (hx : IsNonDegenerateBFS A b B x) (hx' : IsBasicFeasibleFor A b B' x')
    (hBB' : B ≠ B') (hcard : let _ := Classical.decEq n; (B' \ B).card ≤ 1) :
    IsAdjacentVertex A b x x' :=
  (isAdjacentVertex_or_eq_of_card_sdiff_le_one hx.isBasicFeasibleFor hx' hcard).resolve_left
    (ne_of_isNonDegenerateBFS_of_ne_basis hx hx' hBB')

end SimplexPivot

/-! ### 3. Coordinate-Zero Faces, Optimal Faces, and 1-Skeleton Connectedness -/

section FacesAndSkeleton

variable {m n : Type*}

/-- The coordinate-zero face `{x ∈ lpFeasibleSet A b | ∀ j ∈ Z, x j = 0}` cut out by setting all
coordinates in `Z` to zero. -/
def coordZeroFace [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (Z : Set n) : Set (n → ℝ) :=
  {x ∈ lpFeasibleSet A b | ∀ j ∈ Z, x j = 0}

/-- Definitional equality for `coordZeroFace`. -/
theorem coordZeroFace_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (Z : Set n) :
    coordZeroFace A b Z = {x ∈ lpFeasibleSet A b | ∀ j ∈ Z, x j = 0} := by rfl

/-- Membership characterization for `coordZeroFace`. -/
@[simp]
theorem mem_coordZeroFace_iff [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {Z : Set n}
    {x : n → ℝ} :
    x ∈ coordZeroFace A b Z ↔ x ∈ lpFeasibleSet A b ∧ ∀ j ∈ Z, x j = 0 := by rfl

/-- Every coordinate-zero face is a subset of `lpFeasibleSet A b`. -/
theorem coordZeroFace_subset [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (Z : Set n) :
    coordZeroFace A b Z ⊆ lpFeasibleSet A b :=
  fun _ hx ↦ hx.1

/-- Every coordinate-zero face `coordZeroFace A b Z` is an extreme subset of
`lpFeasibleSet A b`. -/
theorem isExtreme_coordZeroFace [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (Z : Set n) :
    IsExtreme ℝ (lpFeasibleSet A b) (coordZeroFace A b Z) := by
  refine ⟨coordZeroFace_subset A b Z, fun x₁ hx₁ x₂ hx₂ x hx hseg ↦ ⟨hx₁, fun j hj ↦ ?_⟩⟩
  obtain ⟨a, c, ha, hc, _, hzac⟩ := hseg
  have h0 : a * x₁ j + c * x₂ j = 0 := by
    have := congrFun hzac j
    simpa [hx.2 j hj] using this
  have h1 : 0 ≤ a * x₁ j := mul_nonneg ha.le ((mem_lpFeasibleSet_iff.mp hx₁).2 j)
  have h2 : 0 ≤ c * x₂ j := mul_nonneg hc.le ((mem_lpFeasibleSet_iff.mp hx₂).2 j)
  exact (mul_eq_zero.mp (by linarith)).resolve_left ha.ne'

/-- The extreme points of `coordZeroFace A b Z` are precisely the extreme points of
`lpFeasibleSet A b` belonging to `coordZeroFace A b Z`. -/
theorem extremePoints_coordZeroFace [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (Z : Set n) :
    Set.extremePoints ℝ (coordZeroFace A b Z) =
      Set.extremePoints ℝ (lpFeasibleSet A b) ∩ coordZeroFace A b Z := by
  rw [(isExtreme_coordZeroFace A b Z).extremePoints_eq, Set.inter_comm]

/-- The optimal face `{x ∈ lpFeasibleSet A b | ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x}` of
maximizers of `w ⬝ᵥ ·` over `lpFeasibleSet A b`. -/
def optimalFace [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (w : n → ℝ) : Set (n → ℝ) :=
  {x ∈ lpFeasibleSet A b | ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x}

/-- Definitional equality for `optimalFace`. -/
theorem optimalFace_def [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (w : n → ℝ) :
    optimalFace A b w = {x ∈ lpFeasibleSet A b | ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x} := by
  rfl

/-- Membership characterization for `optimalFace`. -/
@[simp]
theorem mem_optimalFace_iff [Fintype n] {A : Matrix m n ℝ} {b : m → ℝ} {w x : n → ℝ} :
    x ∈ optimalFace A b w ↔ x ∈ lpFeasibleSet A b ∧ ∀ y ∈ lpFeasibleSet A b, w ⬝ᵥ y ≤ w ⬝ᵥ x := by
  rfl

/-- Every optimal face is a subset of `lpFeasibleSet A b`. -/
theorem optimalFace_subset [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (w : n → ℝ) :
    optimalFace A b w ⊆ lpFeasibleSet A b :=
  fun _ hx ↦ hx.1

/-- Every optimal face `optimalFace A b w` is an extreme subset of `lpFeasibleSet A b`. -/
theorem isExtreme_optimalFace [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (w : n → ℝ) :
    IsExtreme ℝ (lpFeasibleSet A b) (optimalFace A b w) := by
  refine ⟨optimalFace_subset A b w, fun x₁ hx₁ x₂ hx₂ x hx hseg ↦ ⟨hx₁, fun y hy ↦ ?_⟩⟩
  obtain ⟨a, c, ha, hc, hac, hzac⟩ := hseg
  have hwx : w ⬝ᵥ x = a * (w ⬝ᵥ x₁) + c * (w ⬝ᵥ x₂) := by
    rw [← hzac, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : a * (w ⬝ᵥ x₁) ≤ a * (w ⬝ᵥ x) := mul_le_mul_of_nonneg_left (hx.2 x₁ hx₁) ha.le
  have h2 : c * (w ⬝ᵥ x₂) ≤ c * (w ⬝ᵥ x) := mul_le_mul_of_nonneg_left (hx.2 x₂ hx₂) hc.le
  have hsum : a * (w ⬝ᵥ x) + c * (w ⬝ᵥ x) = w ⬝ᵥ x := by
    rw [← add_mul, hac, one_mul]
  have heq : a * (w ⬝ᵥ x₁) = a * (w ⬝ᵥ x) := by linarith
  exact (mul_left_cancel₀ ha.ne' heq) ▸ hx.2 y hy

/-- Every nonempty optimal face of `lpFeasibleSet A b` coincides with a coordinate-zero face
`coordZeroFace A b Z` via strong linear programming duality (complementary slackness). -/
theorem exists_coordZeroFace_eq_optimalFace [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {w : n → ℝ}
    (hne : (optimalFace A b w).Nonempty) :
    ∃ Z : Set n, coordZeroFace A b Z = optimalFace A b w := by
  have := Fintype.ofFinite m
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_opt : LinearProgramming.IsPrimalOptimal A b (-w) x₀ := by
    refine ⟨?_, fun y hy ↦ ?_⟩
    · have h0 := hx₀.1
      rwa [lpFeasibleSet_def, Set.mem_ofPred_eq] at h0
    · rw [neg_dotProduct, neg_dotProduct]
      have hy' : y ∈ lpFeasibleSet A b := by rwa [lpFeasibleSet_def, Set.mem_ofPred_eq]
      exact neg_le_neg (hx₀.2 y hy')
  obtain ⟨u, hu, hdualeq⟩ := LinearProgramming.exists_isDualFeasible_of_isPrimalOptimal hx₀_opt
  let s : n → ℝ := fun j ↦ -w j - (Aᵀ *ᵥ u) j
  have hs_nonneg : ∀ j, 0 ≤ s j := fun j ↦ by
    have := hu j
    simp only [Pi.neg_apply] at this
    dsimp only [s]; linarith
  have hs_dot : ∀ x ∈ lpFeasibleSet A b, s ⬝ᵥ x = -(w ⬝ᵥ x) - b ⬝ᵥ u := fun x hx ↦ by
    have hAu : (Aᵀ *ᵥ u) ⬝ᵥ x = b ⬝ᵥ u := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        (mem_lpFeasibleSet_iff.mp hx).1, dotProduct_comm]
    calc
      s ⬝ᵥ x = ∑ j : n, (-w j - (Aᵀ *ᵥ u) j) * x j := rfl
      _ = -(∑ j : n, w j * x j) - (Aᵀ *ᵥ u) ⬝ᵥ x := by
        simp only [sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, dotProduct]
      _ = -(w ⬝ᵥ x) - b ⬝ᵥ u := by rw [hAu]; rfl
  have hsx₀ : s ⬝ᵥ x₀ = 0 := by
    rw [hs_dot x₀ hx₀.1, hdualeq, neg_dotProduct]; ring
  refine ⟨{j | s j ≠ 0}, ?_⟩
  ext x
  simp only [mem_coordZeroFace_iff, Set.mem_ofPred_eq, mem_optimalFace_iff]
  refine and_congr_right fun hx ↦ ?_
  constructor
  · intro hxZ
    have hsx : s ⬝ᵥ x = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hsj : s j = 0
      · simp [hsj]
      · simp [hxZ j hsj]
    rw [hs_dot x hx] at hsx
    intro y hy
    have hsy : 0 ≤ s ⬝ᵥ y :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs_nonneg j) ((mem_lpFeasibleSet_iff.mp hy).2 j)
    rw [hs_dot y hy] at hsy
    linarith
  · intro hmax
    have hwx : w ⬝ᵥ x = w ⬝ᵥ x₀ := le_antisymm (hx₀.2 x hx) (hmax x₀ hx₀.1)
    have hsx : s ⬝ᵥ x = 0 := by
      rw [hs_dot x hx, hwx, ← hs_dot x₀ hx₀.1, hsx₀]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hs_nonneg j) ((mem_lpFeasibleSet_iff.mp hx).2 j)).mp hsx
    intro j hsj
    exact (mul_eq_zero.mp (hall j (Finset.mem_univ j))).resolve_left hsj

/-- For a bounded standard-form LP polyhedron `lpFeasibleSet A b`, a feasible point `x` belongs to
`optimalFace A b w` if and only if `w ⬝ᵥ z ≤ w ⬝ᵥ x` for every extreme point `z` of
`lpFeasibleSet A b`. -/
theorem mem_optimalFace_iff_forall_extremePoints [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {w x : n → ℝ}
    (hbdd : ∃ M : ℝ, ∀ y ∈ lpFeasibleSet A b, ∀ j, y j ≤ M) :
    x ∈ optimalFace A b w ↔
      x ∈ lpFeasibleSet A b ∧ ∀ z ∈ Set.extremePoints ℝ (lpFeasibleSet A b), w ⬝ᵥ z ≤ w ⬝ᵥ x := by
  refine ⟨fun hx ↦ ⟨hx.1, fun z hz ↦ hx.2 z hz.1⟩, fun ⟨hx, hvert⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩⟩
  obtain ⟨x₀, hx₀, hmax₀⟩ :=
    exists_isMaxOn_of_bddAbove ⟨x, hx⟩ (bddAbove_dotProduct_of_bounded hbdd w)
  obtain ⟨z, hz, hmaxz⟩ := exists_extremePoint_maximizing_of_maximizing hx₀ hmax₀
  exact (hmaxz y hy).trans (hvert z hz)

/-- **1-skeleton connectedness of bounded coordinate-zero faces**: if `lpFeasibleSet A b` is
bounded, then any two vertices `u, v` of `coordZeroFace A b Z` are joined by a path of adjacent
vertices lying in `coordZeroFace A b Z`. -/
theorem reflTransGen_isAdjacentVertex_coordZeroFace [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : ∃ M : ℝ, ∀ x ∈ lpFeasibleSet A b, ∀ j, x j ≤ M)
    (Z : Set n) {u v : n → ℝ}
    (hu : u ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∩ coordZeroFace A b Z)
    (hv : v ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∩ coordZeroFace A b Z) :
    Relation.ReflTransGen
      (fun x y ↦ IsAdjacentVertex A b x y ∧ x ∈ coordZeroFace A b Z ∧ y ∈ coordZeroFace A b Z)
      u v := by
  classical
  let V : Finset (n → ℝ) := (finite_extremePoints_lpFeasibleSet A b).toFinset
  let φ : (n → ℝ) → ℝ := fun x ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ v j = 0), x j
  have hφ_add : ∀ x y : n → ℝ, φ (x + y) = φ x + φ y := fun x y ↦ by
    simp only [φ, Pi.add_apply, Finset.sum_add_distrib]
  have hφ_sub : ∀ x y : n → ℝ, φ (x - y) = φ x - φ y := fun x y ↦ by
    simp only [φ, Pi.sub_apply, Finset.sum_sub_distrib]
  have hφ_smul : ∀ (c : ℝ) (x : n → ℝ), φ (c • x) = c * φ x := fun c x ↦ by
    simp only [φ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hφ_nonneg : ∀ x : n → ℝ, x ∈ lpFeasibleSet A b → 0 ≤ φ x := fun _ hx ↦
    Finset.sum_nonneg fun j _ ↦ (mem_lpFeasibleSet_iff.mp hx).2 j
  have hφ_v : φ v = 0 :=
    Finset.sum_eq_zero fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hφ_eq_v : ∀ x : n → ℝ, x ∈ lpFeasibleSet A b → φ x = 0 → x = v := fun x hx hφx ↦ by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      (mem_lpFeasibleSet_iff.mp hx).2 j).mp hφx
    have hAdiff : A *ᵥ (x - v) = 0 := by
      rw [Matrix.mulVec_sub, (mem_lpFeasibleSet_iff.mp hx).1,
        (mem_lpFeasibleSet_iff.mp hv.1.1).1, sub_self]
    exact sub_eq_zero.mp ((mem_extremePoints_lpFeasibleSet_iff.mp hv.1).2 (x - v) hAdiff
      fun j hvj ↦ by
        have hxj : x j = 0 := hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩)
        simp [hxj, hvj])
  suffices hind : ∀ k : ℕ, ∀ u : n → ℝ,
      u ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∩ coordZeroFace A b Z →
      (V.filter fun w ↦ w ∈ coordZeroFace A b Z ∧ φ w < φ u).card = k →
      Relation.ReflTransGen
        (fun x y ↦ IsAdjacentVertex A b x y ∧ x ∈ coordZeroFace A b Z ∧ y ∈ coordZeroFace A b Z)
        u v from
    hind _ u hu rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u hu hcard
    by_cases huv : u = v
    · rw [huv]
    · have hφu_pos : 0 < φ u :=
        lt_of_le_of_ne (hφ_nonneg u hu.1.1) fun h0 ↦ huv (hφ_eq_v u hu.1.1 h0.symm)
      let ψ : (n → ℝ) → ℝ := fun d ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ u j = 0), d j
      have hψ_add : ∀ x y : n → ℝ, ψ (x + y) = ψ x + ψ y := fun x y ↦ by
        simp only [ψ, Pi.add_apply, Finset.sum_add_distrib]
      have hψ_sub : ∀ x y : n → ℝ, ψ (x - y) = ψ x - ψ y := fun x y ↦ by
        simp only [ψ, Pi.sub_apply, Finset.sum_sub_distrib]
      have hψ_smul : ∀ (c : ℝ) (x : n → ℝ), ψ (c • x) = c * ψ x := fun c x ↦ by
        simp only [ψ, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      let d₀ : n → ℝ := v - u
      have hAd₀ : A *ᵥ d₀ = 0 := by
        rw [Matrix.mulVec_sub, (mem_lpFeasibleSet_iff.mp hv.1.1).1,
          (mem_lpFeasibleSet_iff.mp hu.1.1).1, sub_self]
      have hZd₀ : ∀ j ∈ Z, d₀ j = 0 := fun j hj ↦ by
        simp [d₀, hv.2.2 j hj, hu.2.2 j hj]
      have hud₀ : ∀ j, u j = 0 → 0 ≤ d₀ j := fun j huj ↦ by
        simp [d₀, huj, (mem_lpFeasibleSet_iff.mp hv.1.1).2 j]
      have hψd₀_pos : 0 < ψ d₀ := by
        have hnonneg : 0 ≤ ψ d₀ :=
          Finset.sum_nonneg fun j hj ↦ hud₀ j (Finset.mem_filter.mp hj).2
        refine lt_of_le_of_ne hnonneg fun h0 ↦ ?_
        have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
          hud₀ j (Finset.mem_filter.mp hj).2).mp h0.symm
        have hd₀0 := (mem_extremePoints_lpFeasibleSet_iff.mp hu.1).2 d₀ hAd₀
          fun j huj ↦ hall j (by simp [huj])
        exact huv (sub_eq_zero.mp hd₀0).symm
      have hφd₀_neg : φ d₀ < 0 := by
        have : φ d₀ = φ v - φ u := hφ_sub v u
        linarith
      let d₁ : n → ℝ := (ψ d₀)⁻¹ • d₀
      have hedge_dir : ∃ dStar : n → ℝ,
          A *ᵥ dStar = 0 ∧
          (∀ j ∈ Z, dStar j = 0) ∧
          (∀ j, u j = 0 → 0 ≤ dStar j) ∧
          ψ dStar = 1 ∧
          φ dStar < 0 ∧
          ∀ w : n → ℝ, A *ᵥ w = 0 → (∀ j, u j = 0 → dStar j = 0 → w j = 0) →
            ∃ c : ℝ, w = c • dStar := by
        suffices hcone : ∀ s : ℕ, ∀ d : n → ℝ,
            (Finset.univ.filter fun j ↦ u j = 0 ∧ d j ≠ 0).card = s →
            A *ᵥ d = 0 →
            (∀ j ∈ Z, d j = 0) →
            (∀ j, u j = 0 → 0 ≤ d j) →
            ψ d = 1 →
            φ d < 0 →
            ∃ dStar : n → ℝ,
              A *ᵥ dStar = 0 ∧
              (∀ j ∈ Z, dStar j = 0) ∧
              (∀ j, u j = 0 → 0 ≤ dStar j) ∧
              ψ dStar = 1 ∧
              φ dStar < 0 ∧
              ∀ w : n → ℝ, A *ᵥ w = 0 → (∀ j, u j = 0 → dStar j = 0 → w j = 0) →
                ∃ c : ℝ, w = c • dStar from
          hcone _ d₁ rfl
            (by rw [Matrix.mulVec_smul, hAd₀, smul_zero])
            (fun j hj ↦ by simp [d₁, hZd₀ j hj])
            (fun j huj ↦ mul_nonneg (inv_nonneg.mpr hψd₀_pos.le) (hud₀ j huj))
            (by rw [hψ_smul, inv_mul_cancel₀ hψd₀_pos.ne'])
            (by rw [hφ_smul]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hψd₀_pos) hφd₀_neg)
        intro s
        induction s using Nat.strong_induction_on with
        | ind s ih_cone =>
          intro d hscard hAd hZd hud hψd hφd
          by_cases h1d : ∀ w : n → ℝ, A *ᵥ w = 0 → (∀ j, u j = 0 → d j = 0 → w j = 0) →
              ∃ c : ℝ, w = c • d
          · exact ⟨d, hAd, hZd, hud, hψd, hφd, h1d⟩
          · push Not at h1d
            obtain ⟨w₀, hAw₀, hsuppw₀, hnot_smul⟩ := h1d
            let w₁ : n → ℝ := w₀ - ψ w₀ • d
            have hAw₁ : A *ᵥ w₁ = 0 := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAw₀, hAd, smul_zero, sub_zero]
            have hsuppw₁ : ∀ j, u j = 0 → d j = 0 → w₁ j = 0 := fun j huj hdj ↦ by
              simp [w₁, hsuppw₀ j huj hdj, hdj]
            have hψw₁ : ψ w₁ = 0 := by
              rw [hψ_sub, hψ_smul, hψd, mul_one, sub_self]
            have hw₁_ne : w₁ ≠ 0 := fun h0 ↦
              hnot_smul (ψ w₀) (sub_eq_zero.mp h0)
            have hw₁_u : ∃ j₁, u j₁ = 0 ∧ w₁ j₁ ≠ 0 := by
              by_contra hall
              push Not at hall
              exact hw₁_ne ((mem_extremePoints_lpFeasibleSet_iff.mp hu.1).2 w₁ hAw₁ hall)
            obtain ⟨j₁, huj₁, hw₁j₁⟩ := hw₁_u
            let w : n → ℝ := if φ w₁ ≤ 0 then w₁ else -w₁
            have hAw : A *ᵥ w = 0 := by
              dsimp only [w]; split_ifs
              · exact hAw₁
              · rw [Matrix.mulVec_neg, hAw₁, neg_zero]
            have hsuppw : ∀ j, u j = 0 → d j = 0 → w j = 0 := fun j huj hdj ↦ by
              dsimp only [w]; split_ifs
              · exact hsuppw₁ j huj hdj
              · simp [hsuppw₁ j huj hdj]
            have hψw : ψ w = 0 := by
              dsimp only [w]; split_ifs
              · exact hψw₁
              · have : ψ (-w₁) = -ψ w₁ := by
                  simp only [ψ, Pi.neg_apply, Finset.sum_neg_distrib]
                rw [this, hψw₁, neg_zero]
            have hφw : φ w ≤ 0 := by
              dsimp only [w]; split_ifs with hle
              · exact hle
              · have : φ (-w₁) = -φ w₁ := by
                  simp only [φ, Pi.neg_apply, Finset.sum_neg_distrib]
                rw [this]; linarith
            have hwj₁ : w j₁ ≠ 0 := by
              dsimp only [w]; split_ifs
              · exact hw₁j₁
              · exact neg_ne_zero.mpr hw₁j₁
            have hex_neg : ∃ j, u j = 0 ∧ w j < 0 := by
              by_contra hall
              push Not at hall
              have hnonneg : ∀ j ∈ Finset.univ.filter (fun j ↦ u j = 0), 0 ≤ w j := fun j hj ↦
                hall j (Finset.mem_filter.mp hj).2
              have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hψw
              exact hwj₁ (hsum0 j₁ (by simp [huj₁]))
            let Sneg : Finset n := Finset.univ.filter fun j ↦ u j = 0 ∧ w j < 0
            obtain ⟨j₀, hj₀mem, hj₀min⟩ := Sneg.exists_min_image (fun j ↦ d j / (-w j))
              (by obtain ⟨j, huj, hwj⟩ := hex_neg; exact ⟨j, by simp [Sneg, huj, hwj]⟩)
            obtain ⟨huj₀, hwj₀⟩ := (Finset.mem_filter.mp hj₀mem).2
            have hdj₀_pos : 0 < d j₀ := by
              refine lt_of_le_of_ne (hud j₀ huj₀) fun h0 ↦ hwj₀.ne (hsuppw j₀ huj₀ h0.symm)
            have hnegw₀ : 0 < -w j₀ := neg_pos.mpr hwj₀
            let α : ℝ := d j₀ / (-w j₀)
            have hα_pos : 0 < α := div_pos hdj₀_pos hnegw₀
            let d' : n → ℝ := d + α • w
            have hAd' : A *ᵥ d' = 0 := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAd, hAw, smul_zero, add_zero]
            have hZd' : ∀ j ∈ Z, d' j = 0 := fun j hj ↦ by
              have hdj0 : d j = 0 := hZd j hj
              have hwj0 : w j = 0 := hsuppw j (hu.2.2 j hj) hdj0
              simp [d', hdj0, hwj0]
            have hud' : ∀ j, u j = 0 → 0 ≤ d' j := fun j huj ↦ by
              simp only [d', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              by_cases hwj : w j < 0
              · have hmul : α * (-w j) ≤ d j :=
                  (le_div_iff₀ (neg_pos.mpr hwj)).mp (hj₀min j (by simp [Sneg, huj, hwj]))
                linarith
              · exact add_nonneg (hud j huj) (mul_nonneg hα_pos.le (not_lt.mp hwj))
            have hψd' : ψ d' = 1 := by
              rw [hψ_add, hψ_smul, hψd, hψw, mul_zero, add_zero]
            have hφd' : φ d' < 0 := by
              rw [hφ_add, hφ_smul]
              nlinarith
            have hssub : (Finset.univ.filter fun j ↦ u j = 0 ∧ d' j ≠ 0) ⊂
                (Finset.univ.filter fun j ↦ u j = 0 ∧ d j ≠ 0) := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨j₀, by simp [huj₀, hdj₀_pos.ne'], ?_⟩
                have hd'j₀ : d' j₀ = 0 := by
                  simp only [d', α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                  field_simp [hwj₀.ne]
                  ring
                simp [hd'j₀]
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact ⟨hj.1, fun hdj ↦ hj.2 (by simp [d', hdj, hsuppw j hj.1 hdj])⟩
            exact ih_cone _ (hscard ▸ Finset.card_lt_card hssub) d' rfl hAd' hZd' hud' hψd' hφd'
      obtain ⟨dStar, hAdS, hZdS, hudS, hψdS, hφdS, h1dS⟩ := hedge_dir
      have hex_dS_neg : ∃ j, dStar j < 0 := by
        by_contra hall
        push Not at hall
        have hdS_ne : dStar ≠ 0 := fun h0 ↦ by
          have : ψ dStar = 0 := Finset.sum_eq_zero fun j _ ↦ by simp [h0]
          linarith
        obtain ⟨j₂, hj₂ne⟩ := Function.ne_iff.mp hdS_ne
        have hdSj₂ : 0 < dStar j₂ := lt_of_le_of_ne (hall j₂) hj₂ne.symm
        obtain ⟨M, hM⟩ := hbdd
        let t : ℝ := max 0 ((M - u j₂ + 1) / dStar j₂)
        have ht0 : 0 ≤ t := le_max_left _ _
        have hmem_t : u + t • dStar ∈ lpFeasibleSet A b := by
          rw [mem_lpFeasibleSet_iff]
          exact ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul,
              (mem_lpFeasibleSet_iff.mp hu.1.1).1, hAdS, smul_zero, add_zero],
            fun j ↦ add_nonneg ((mem_lpFeasibleSet_iff.mp hu.1.1).2 j)
              (mul_nonneg ht0 (hall j))⟩
        have hle_M := hM _ hmem_t j₂
        have ht_ge : (M - u j₂ + 1) / dStar j₂ ≤ t := le_max_right _ _
        have hmul_ge : M - u j₂ + 1 ≤ t * dStar j₂ := (div_le_iff₀ hdSj₂).mp ht_ge
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hle_M
        linarith
      let Tneg : Finset n := Finset.univ.filter fun j ↦ dStar j < 0
      obtain ⟨j₁, hj₁mem, hj₁min⟩ := Tneg.exists_min_image (fun j ↦ u j / (-dStar j))
        (by obtain ⟨j, hj⟩ := hex_dS_neg; exact ⟨j, by simp [Tneg, hj]⟩)
      have hdSj₁ : dStar j₁ < 0 := (Finset.mem_filter.mp hj₁mem).2
      have hnegdSj₁ : 0 < -dStar j₁ := neg_pos.mpr hdSj₁
      have huj₁_pos : 0 < u j₁ := by
        refine lt_of_le_of_ne ((mem_lpFeasibleSet_iff.mp hu.1.1).2 j₁) fun h0 ↦ ?_
        linarith [hudS j₁ h0.symm]
      let tStar : ℝ := u j₁ / (-dStar j₁)
      have htStar_pos : 0 < tStar := div_pos huj₁_pos hnegdSj₁
      let u' : n → ℝ := u + tStar • dStar
      have hu'_feas : u' ∈ lpFeasibleSet A b := by
        rw [mem_lpFeasibleSet_iff]
        refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_smul,
            (mem_lpFeasibleSet_iff.mp hu.1.1).1, hAdS, smul_zero, add_zero], fun j ↦ ?_⟩
        simp only [u', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hdj : dStar j < 0
        · have hmul : tStar * (-dStar j) ≤ u j :=
            (le_div_iff₀ (neg_pos.mpr hdj)).mp (hj₁min j (by simp [Tneg, hdj]))
          linarith
        · exact add_nonneg ((mem_lpFeasibleSet_iff.mp hu.1.1).2 j)
            (mul_nonneg htStar_pos.le (not_lt.mp hdj))
      have hu'_face : u' ∈ coordZeroFace A b Z :=
        ⟨hu'_feas, fun j hj ↦ by simp [u', hu.2.2 j hj, hZdS j hj]⟩
      have hu'j₁ : u' j₁ = 0 := by
        simp only [u', tStar, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hdSj₁.ne]
        ring
      have hu'_ne : u ≠ u' := fun h0 ↦ by
        have := congrFun h0 j₁
        linarith
      have hu'_ext : u' ∈ Set.extremePoints ℝ (lpFeasibleSet A b) := by
        rw [mem_extremePoints_lpFeasibleSet_iff]
        refine ⟨by rwa [lpFeasibleSet_def, Set.mem_ofPred_eq] at hu'_feas, fun w hAw hsuppw ↦ ?_⟩
        obtain ⟨c, hc⟩ := h1dS w hAw fun j huj hdj ↦
          hsuppw j (by simp [u', huj, hdj])
        have hwj₁ : w j₁ = 0 := hsuppw j₁ hu'j₁
        have hcj₁ : c * dStar j₁ = 0 := by
          have := congrFun hc j₁
          simpa [hwj₁] using this
        have hc0 : c = 0 := (mul_eq_zero.mp hcj₁).resolve_right hdSj₁.ne
        rw [hc, hc0, zero_smul]
      have hadj : IsAdjacentVertex A b u u' := by
        refine ⟨hu.1, hu'_ext, hu'_ne,
          (isExtreme_segment_lpFeasibleSet_iff hu.1 hu'_ext hu'_ne).mpr ?_⟩
        intro w hAw hsuppw
        obtain ⟨c, hc⟩ := h1dS w hAw fun j huj hdj ↦
          hsuppw j huj (by simp [u', huj, hdj])
        refine ⟨c * tStar⁻¹, ?_⟩
        ext j
        have hcj := congrFun hc j
        simp only [u', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hcj ⊢
        rw [hcj]
        have : u j + tStar * dStar j - u j = tStar * dStar j := by ring
        rw [this, mul_assoc, inv_mul_cancel_left₀ htStar_pos.ne']
      have hφu'_lt : φ u' < φ u := by
        have : φ u' = φ u + tStar * φ dStar := by
          rw [hφ_add, hφ_smul]
        nlinarith
      have hssub_V : (V.filter fun w ↦ w ∈ coordZeroFace A b Z ∧ φ w < φ u') ⊂
          (V.filter fun w ↦ w ∈ coordZeroFace A b Z ∧ φ w < φ u) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨u', ?_, ?_⟩
          · simp only [V, Set.Finite.mem_toFinset, Finset.mem_filter]
            exact ⟨hu'_ext, hu'_face, hφu'_lt⟩
          · simp only [Finset.mem_filter, lt_self_iff_false, and_false, not_false_eq_true]
        · intro w hw
          simp only [Finset.mem_filter] at hw ⊢
          exact ⟨hw.1, hw.2.1, hw.2.2.trans hφu'_lt⟩
      have hu'_mem : u' ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∩ coordZeroFace A b Z :=
        ⟨hu'_ext, hu'_face⟩
      have hrest := ih _ (hcard ▸ Finset.card_lt_card hssub_V) u' hu'_mem rfl
      exact Relation.ReflTransGen.head ⟨hadj, hu.2, hu'_face⟩ hrest

/-- **1-skeleton connectedness of bounded optimal faces**: if `lpFeasibleSet A b` is bounded, then
any two vertices `u, v` of `optimalFace A b w` are joined by a path of adjacent vertices lying in
`optimalFace A b w`. -/
theorem reflTransGen_isAdjacentVertex_optimalFace [Finite m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : ∃ M : ℝ, ∀ x ∈ lpFeasibleSet A b, ∀ j, x j ≤ M)
    (w : n → ℝ) {u v : n → ℝ}
    (hu : u ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∩ optimalFace A b w)
    (hv : v ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∩ optimalFace A b w) :
    Relation.ReflTransGen
      (fun x y ↦ IsAdjacentVertex A b x y ∧ x ∈ optimalFace A b w ∧ y ∈ optimalFace A b w)
      u v := by
  obtain ⟨Z, hZ⟩ := exists_coordZeroFace_eq_optimalFace ⟨u, hu.2⟩
  rw [← hZ] at hu hv ⊢
  exact reflTransGen_isAdjacentVertex_coordZeroFace hbdd Z hu hv

end FacesAndSkeleton

/-! ### 4. Connectedness of Efficient Vertices of a Bounded Standard-Form vLP -/

section EfficientVertexGraph

variable {m n : Type*}

/-- `x` is an efficient vertex of the standard-form vector LP `V-max {C *ᵥ x | A *ᵥ x = b, x ≥ 0}`
if `x` is an extreme point of `lpFeasibleSet A b` and an efficient solution of `C *ᵥ ·`. -/
def IsEfficientVertex [Fintype n] {k : ℕ} (A : Matrix m n ℝ) (b : m → ℝ)
    (C : Matrix (Fin k) n ℝ) (x : n → ℝ) : Prop :=
  x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧ IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x

/-- Definitional equality for `IsEfficientVertex`. -/
theorem isEfficientVertex_def [Fintype n] {k : ℕ} (A : Matrix m n ℝ) (b : m → ℝ)
    (C : Matrix (Fin k) n ℝ) (x : n → ℝ) :
    IsEfficientVertex A b C x =
      (x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧
        IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x) := by rfl

/-- Characterization of `IsEfficientVertex`. -/
@[simp]
theorem isEfficientVertex_iff [Fintype n] {k : ℕ} {A : Matrix m n ℝ} {b : m → ℝ}
    {C : Matrix (Fin k) n ℝ} {x : n → ℝ} :
    IsEfficientVertex A b C x ↔
      x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) ∧
        IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x := by rfl

/-- Every efficient vertex is an extreme point of `lpFeasibleSet A b`. -/
theorem IsEfficientVertex.mem_extremePoints [Fintype n] {k : ℕ} {A : Matrix m n ℝ} {b : m → ℝ}
    {C : Matrix (Fin k) n ℝ} {x : n → ℝ} (hx : IsEfficientVertex A b C x) :
    x ∈ Set.extremePoints ℝ (lpFeasibleSet A b) :=
  hx.1

/-- Every efficient vertex is an efficient solution over `lpFeasibleSet A b`. -/
theorem IsEfficientVertex.isEfficientSol [Fintype n] {k : ℕ} {A : Matrix m n ℝ} {b : m → ℝ}
    {C : Matrix (Fin k) n ℝ} {x : n → ℝ} (hx : IsEfficientVertex A b C x) :
    IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x :=
  hx.2

/-- **Connectedness of efficient vertices**: for any bounded standard-form vector LP
`V-max {C *ᵥ x | A *ᵥ x = b, x ≥ 0}`, any two efficient vertices `u` and `v` are joined by a
path of adjacent efficient vertices of `lpFeasibleSet A b`. -/
theorem reflTransGen_isAdjacentVertex_isEfficientVertex [Finite m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : ∃ M : ℝ, ∀ x ∈ lpFeasibleSet A b, ∀ j, x j ≤ M)
    (C : Matrix (Fin k) n ℝ) {u v : n → ℝ}
    (hu : IsEfficientVertex A b C u) (hv : IsEfficientVertex A b C v) :
    Relation.ReflTransGen
      (fun x y ↦ IsAdjacentVertex A b x y ∧ IsEfficientVertex A b C x ∧ IsEfficientVertex A b C y)
      u v := by
  classical
  obtain ⟨_, p₀, hp₀, hmax₀⟩ := isEfficientSol_vLP_iff_exists_pos_weight.mp hu.2
  obtain ⟨_, p₁, hp₁, hmax₁⟩ := isEfficientSol_vLP_iff_exists_pos_weight.mp hv.2
  let p : ℝ → Fin k → ℝ := fun t ↦ (1 - t) • p₀ + t • p₁
  let w : ℝ → n → ℝ := fun t ↦ Cᵀ *ᵥ p t
  have hp_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin k, 0 < p t i := fun t ht i ↦ by
    simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [hp₀ i]
    · have h1 : 0 ≤ (1 - t) * p₀ i := mul_nonneg (sub_nonneg.mpr ht.2) (hp₀ i).le
      have h2 : 0 < t * p₁ i := mul_pos ht_pos (hp₁ i)
      linarith
  have hw_aff : ∀ (t : ℝ) (z : n → ℝ),
      w t ⬝ᵥ z = (1 - t) * ((Cᵀ *ᵥ p₀) ⬝ᵥ z) + t * ((Cᵀ *ᵥ p₁) ⬝ᵥ z) := fun t z ↦ by
    simp only [w, p, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
  let V : Finset (n → ℝ) := (finite_extremePoints_lpFeasibleSet A b).toFinset
  let I : (n → ℝ) → Set ℝ := fun z ↦ {t ∈ Set.Icc (0 : ℝ) 1 | z ∈ optimalFace A b (w t)}
  have hclosed : ∀ z ∈ V, IsClosed (I z) := fun z hzV ↦ by
    have hz_ext : z ∈ Set.extremePoints ℝ (lpFeasibleSet A b) :=
      (Set.Finite.mem_toFinset _).mp hzV
    have hI_eq : I z = Set.Icc (0 : ℝ) 1 ∩ ⋂ z' ∈ V, {t : ℝ | w t ⬝ᵥ z' ≤ w t ⬝ᵥ z} := by
      ext t
      simp only [I, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        mem_optimalFace_iff_forall_extremePoints hbdd, hz_ext.1, true_and, V,
        Set.Finite.mem_toFinset]
    rw [hI_eq]
    refine isClosed_Icc.inter (isClosed_biInter fun z' _ ↦ isClosed_le ?_ ?_)
    · simp_rw [hw_aff _ z']; fun_prop
    · simp_rw [hw_aff _ z]; fun_prop
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ z ∈ V, I z := fun t ht ↦ by
    obtain ⟨x₀, hx₀, hmax_t⟩ :=
      exists_isMaxOn_of_bddAbove ⟨u, hu.1.1⟩ (bddAbove_dotProduct_of_bounded hbdd (w t))
    obtain ⟨z, hz, hmax_zt⟩ := exists_extremePoint_maximizing_of_maximizing hx₀ hmax_t
    exact Set.mem_iUnion₂.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr hz, ⟨ht, hz.1, hmax_zt⟩⟩
  have h0u : (0 : ℝ) ∈ I u := by
    refine ⟨Set.left_mem_Icc.mpr zero_le_one, hu.1.1, fun y hy ↦ ?_⟩
    have hw0 : w 0 = Cᵀ *ᵥ p₀ := by simp [w, p]
    rw [hw0]; exact hmax₀ y hy
  have h1v : (1 : ℝ) ∈ I v := by
    refine ⟨Set.right_mem_Icc.mpr zero_le_one, hv.1.1, fun y hy ↦ ?_⟩
    have hw1 : w 1 = Cᵀ *ᵥ p₁ := by simp [w, p]
    rw [hw1]; exact hmax₁ y hy
  have hcomp := reflTransGen_of_closed_cover_Icc V I hclosed hcov
    ((Set.Finite.mem_toFinset _).mpr hu.1) ((Set.Finite.mem_toFinset _).mpr hv.1) h0u h1v
  have hlift : ∀ {a b' : n → ℝ},
      Relation.ReflTransGen (fun x y ↦ x ∈ V ∧ y ∈ V ∧ (I x ∩ I y).Nonempty) a b' →
      Relation.ReflTransGen
        (fun x y ↦ IsAdjacentVertex A b x y ∧ IsEfficientVertex A b C x ∧
          IsEfficientVertex A b C y) a b' := by
    intro a b' hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨hxV, hyV, t, htx, hty⟩ := hstep
      have hx_ext : _ ∈ Set.extremePoints ℝ (lpFeasibleSet A b) :=
        (Set.Finite.mem_toFinset _).mp hxV
      have hy_ext : _ ∈ Set.extremePoints ℝ (lpFeasibleSet A b) :=
        (Set.Finite.mem_toFinset _).mp hyV
      have hface_path := reflTransGen_isAdjacentVertex_optimalFace hbdd (w t)
        ⟨hx_ext, htx.2⟩ ⟨hy_ext, hty.2⟩
      clear hy_ext hty hyV
      refine ih.trans ?_
      induction hface_path with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hadj_step ih_face =>
        refine ih_face.tail ⟨hadj_step.1, ?_, ?_⟩
        · exact ⟨hadj_step.1.left_mem,
            isEfficientSol_vLP_of_pos_weight hadj_step.2.1.1 (hp_pos t htx.1) hadj_step.2.1.2⟩
        · exact ⟨hadj_step.1.right_mem,
            isEfficientSol_vLP_of_pos_weight hadj_step.2.2.1 (hp_pos t htx.1) hadj_step.2.2.2⟩
  exact hlift hcomp

/-- **Existence of an adjacent efficient vertex**: if `lpFeasibleSet A b` is bounded and `u` is
not the unique efficient vertex of the standard-form vector LP, then `u` admits at least one
adjacent efficient vertex. -/
theorem exists_isAdjacentVertex_isEfficientVertex_of_exists_ne [Finite m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ}
    (hbdd : ∃ M : ℝ, ∀ x ∈ lpFeasibleSet A b, ∀ j, x j ≤ M)
    (C : Matrix (Fin k) n ℝ) {u : n → ℝ}
    (hu : IsEfficientVertex A b C u)
    (hex : ∃ v, IsEfficientVertex A b C v ∧ v ≠ u) :
    ∃ u', IsAdjacentVertex A b u u' ∧ IsEfficientVertex A b C u' := by
  obtain ⟨v, hv, hne⟩ := hex
  have hpath := reflTransGen_isAdjacentVertex_isEfficientVertex hbdd C hu hv
  cases Relation.ReflTransGen.cases_head hpath with
  | inl huv => exact False.elim (hne huv.symm)
  | inr h =>
    obtain ⟨u', hadj, hu'⟩ := h
    exact ⟨u', hadj.1, hadj.2.2⟩

/-- **Face relative-interior efficiency closure**: if `x` is an efficient solution of the
standard-form vector LP `V-max {C *ᵥ x | A *ᵥ x = b, x ≥ 0}` and lies in the open line segment
between two points `y, z` of an extreme subset `F` of `lpFeasibleSet A b`, then both `y` and `z`
are efficient solutions. -/
theorem isEfficientSol_of_mem_openSegment_isExtreme [Finite m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {C : Matrix (Fin k) n ℝ} {F : Set (n → ℝ)}
    (hF : IsExtreme ℝ (lpFeasibleSet A b) F) {x y z : n → ℝ}
    (hy : y ∈ F) (hz : z ∈ F) (hx_seg : x ∈ openSegment ℝ y z)
    (hx_eff : IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x) :
    IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) y ∧
      IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) z := by
  obtain ⟨a, b₀, ha, hb₀, hab₀, hcomb⟩ := hx_seg
  obtain ⟨_, p, hp, hmax⟩ := isEfficientSol_vLP_iff_exists_pos_weight.mp hx_eff
  let w : n → ℝ := Cᵀ *ᵥ p
  have hy_feas : y ∈ lpFeasibleSet A b := hF.subset hy
  have hz_feas : z ∈ lpFeasibleSet A b := hF.subset hz
  have hwx : w ⬝ᵥ x = a * (w ⬝ᵥ y) + b₀ * (w ⬝ᵥ z) := by
    rw [← hcomb, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 : a * (w ⬝ᵥ y) ≤ a * (w ⬝ᵥ x) := mul_le_mul_of_nonneg_left (hmax y hy_feas) ha.le
  have h2 : b₀ * (w ⬝ᵥ z) ≤ b₀ * (w ⬝ᵥ x) := mul_le_mul_of_nonneg_left (hmax z hz_feas) hb₀.le
  have hsum : a * (w ⬝ᵥ x) + b₀ * (w ⬝ᵥ x) = w ⬝ᵥ x := by
    rw [← add_mul, hab₀, one_mul]
  have heqy : w ⬝ᵥ y = w ⬝ᵥ x := mul_left_cancel₀ ha.ne' (by linarith)
  have heqz : w ⬝ᵥ z = w ⬝ᵥ x := mul_left_cancel₀ hb₀.ne' (by linarith)
  exact ⟨isEfficientSol_vLP_of_pos_weight hy_feas hp fun u hu ↦ by
    change w ⬝ᵥ u ≤ w ⬝ᵥ y; rw [heqy]; exact hmax u hu,
    isEfficientSol_vLP_of_pos_weight hz_feas hp fun u hu ↦ by
      change w ⬝ᵥ u ≤ w ⬝ᵥ z; rw [heqz]; exact hmax u hu⟩

/-- **Face vertex efficiency**: if `x` is an efficient solution lying in the open line segment
joining an extreme point `y` of a face `F` of `lpFeasibleSet A b` to another point `z ∈ F`, then
`y` is an efficient vertex of `lpFeasibleSet A b`. -/
theorem isEfficientVertex_of_mem_openSegment_isExtreme [Finite m] [Fintype n] {k : ℕ}
    {A : Matrix m n ℝ} {b : m → ℝ} {C : Matrix (Fin k) n ℝ} {F : Set (n → ℝ)}
    (hF : IsExtreme ℝ (lpFeasibleSet A b) F) {x y z : n → ℝ}
    (hy : y ∈ Set.extremePoints ℝ F) (hz : z ∈ F) (hx_seg : x ∈ openSegment ℝ y z)
    (hx_eff : IsEfficientSol (lpFeasibleSet A b) (C *ᵥ ·) x) :
    IsEfficientVertex A b C y := by
  have hy' : y ∈ F ∩ Set.extremePoints ℝ (lpFeasibleSet A b) := by
    rwa [hF.extremePoints_eq] at hy
  exact ⟨hy'.2, (isEfficientSol_of_mem_openSegment_isExtreme hF hy'.1 hz hx_seg hx_eff).1⟩

end EfficientVertexGraph

end Papers.arxiv_2502_13697
