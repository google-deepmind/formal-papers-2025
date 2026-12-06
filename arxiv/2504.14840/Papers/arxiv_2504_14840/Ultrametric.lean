module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Spectral Properties of the
Gramian of Finite Ultrametric Spaces", arXiv:2504.14840 (v1), https://arxiv.org/abs/2504.14840v1.
Original paper copyright (c) 2025 Gavin Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Finite Ultrametric Spaces, Coteries, Nondegeneracy, and Section 6 Example

Formalizes the intrinsic finite ultrametric structure, positive distance sequence, ball-level
equivalence relations, coteries, nondegenerate labellings, reordering, and Section 6 seven-point
ultrametric example from Gavin Robertson, *Spectral Properties Of The Gramian Of Finite Ultrametric
Spaces* (`arXiv:2504.14840v1`).

## Main declarations

- **Sorted nonzero distances and minimum nonzero distance**: `posDistFinset`,
  `posDistFinset_def`, `mem_posDistFinset`, `pos_of_mem_posDistFinset`,
  `posDistFinset_nonempty`, `numPosDists`, `numPosDists_def`,
  `numPosDists_pos`, `posDistSeq`, `posDistSeq_def`,
  `posDistSeq_strictMono`, `posDistSeq_pos`, `mem_range_posDistSeq_iff`,
  `existsUnique_posDistSeq_eq_of_ne`, `minPosDist`, `minPosDist_def`,
  `minPosDist_pos`, `posDistSeq_zero`, `minPosDist_le_dist_of_ne`,
  `exists_ne_dist_eq_minPosDist`, `dist_lt_minPosDist_iff`,
  `dist_le_minPosDist_iff`, `dist_lt_posDistSeq_one_iff`.
- **Ultrametric ball equivalence relations**: `ultraLtSetoid`, `ultraLeSetoid`,
  `isPartition_ball_setoid`, `isPartition_closedBall_setoid`.
- **Coteries and index sets**: `IsCoterie`, `isCoterie_def`,
  `IsCoterie.one_lt_ncard`, `IsCoterie.two_le_ncard`, `IsCoterie.nonempty`,
  `isCoterie_closedBall_iff`, `IsCoterie.eq_closedBall_of_mem`,
  `IsCoterie.dist_eq_minPosDist_of_ne`, `exists_isCoterie`,
  `IsCoterie.eq_or_disjoint`, `coteries`, `coteries_def`,
  `mem_coteries`, `coteries_nonempty`, `pairwiseDisjoint_coteries`,
  `nonCoterieSet`, `nonCoterieSet_def`, `mem_nonCoterieSet`,
  `mem_nonCoterieSet_iff_closedBall_eq_singleton`,
  `mem_nonCoterieSet_or_existsUnique_coterie`, `indexSet`, `indexSet_def`,
  `mem_indexSet`, `card_indexSet`, `disjoint_indexSet_of_disjoint`.
- **Degenerate and nondegenerate labellings**: `IsDegenerate`, `isDegenerate_def`,
  `IsNondegenerate`, `isNondegenerate_def`, `isNondegenerate_iff`,
  `IsNondegenerate.two_le`, `IsNondegenerate.three_le_card`,
  `isNondegenerate_of_mem_nonCoterieSet`, `IsNondegenerate.exists_coterie_pair_succ`,
  `exists_perm_isNondegenerate`.
- **Section 6 concrete 7-point ultrametric space**: `robertsonDistMatrix`,
  `RobertsonExample`, `robertsonLabelling`, `robertsonCoterie₁`,
  `robertsonCoterie₂`, `robertsonCoterie₃`, `minPosDist_robertsonExample`,
  `coteries_robertsonExample`, `nonCoterieSet_robertsonExample`,
  `robertsonLabelling_zero_mem_nonCoterieSet`, `isNondegenerate_robertsonLabelling`.

## Source correspondence

- `main.tex` (`arXiv:2504.14840v1`):
  - Section 3: Definition 3.3 (`IsCoterie`),
    line 170 (`minPosDist`), and line 173 (`exists_isCoterie`,
    `IsCoterie.eq_or_disjoint`).
  - Section 4: line 179 (`posDistFinset`,
    `numPosDists`, `posDistSeq`), Definition 4.4 (`IsDegenerate`,
    `IsNondegenerate`), Remark 4.5 (`exists_perm_isNondegenerate`), and
    line 246 (`IsNondegenerate.exists_coterie_pair_succ`).
  - Section 5: line 253 (`coteries`,
    `nonCoterieSet`, `indexSet`).
  - Section 6: lines 304–311 (`robertsonDistMatrix`,
    `RobertsonExample`, `robertsonLabelling`, `robertsonCoterie₁`,
    `robertsonCoterie₂`, `robertsonCoterie₃`, `minPosDist_robertsonExample`,
    `coteries_robertsonExample`, `nonCoterieSet_robertsonExample`,
    `robertsonLabelling_zero_mem_nonCoterieSet`,
    `isNondegenerate_robertsonLabelling`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14840

/-! ### 1. Sorted Nonzero Distances and Minimum Nonzero Distance -/

section PosDist

variable (X : Type*) [Fintype X] [MetricSpace X]

/-- The finite set of all nonzero pairwise distances in a finite metric space `X`. -/
@[expose]
noncomputable def posDistFinset : Finset ℝ := by
  classical
  exact (((Finset.univ : Finset X) ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2).image
    fun p ↦ dist p.1 p.2

/-- Explicit unfolding of `posDistFinset`. -/
theorem posDistFinset_def :
    posDistFinset X =
      by
        classical
        exact (((Finset.univ : Finset X) ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2).image
          fun p ↦ dist p.1 p.2 := by
  rfl

variable {X} in
/-- Membership characterization of `posDistFinset`. -/
@[simp, grind =]
theorem mem_posDistFinset {r : ℝ} :
    r ∈ posDistFinset X ↔ ∃ x y : X, x ≠ y ∧ dist x y = r := by
  classical
  simp [posDistFinset]

variable {X} in
/-- Every element of `posDistFinset X` is strictly positive. -/
theorem pos_of_mem_posDistFinset {r : ℝ} (hr : r ∈ posDistFinset X) : 0 < r := by
  obtain ⟨x, y, hxy, rfl⟩ := (mem_posDistFinset (X := X)).mp hr
  exact dist_pos.mpr hxy

/-- In a nontrivial finite metric space `X`, `posDistFinset X` is nonempty. -/
theorem posDistFinset_nonempty [Nontrivial X] : (posDistFinset X).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨dist x y, (mem_posDistFinset (X := X)).mpr ⟨x, y, hxy, rfl⟩⟩

/-- The number `ℓ` of distinct nonzero distances in a finite metric space `X`. -/
@[expose]
noncomputable def numPosDists : ℕ :=
  (posDistFinset X).card

/-- Explicit unfolding of `numPosDists`. -/
theorem numPosDists_def : numPosDists X = (posDistFinset X).card := by rfl

/-- A nontrivial finite metric space has at least one nonzero distance. -/
theorem numPosDists_pos [Nontrivial X] : 0 < numPosDists X :=
  Finset.card_pos.mpr (posDistFinset_nonempty X)

/-- The strictly increasing enumeration `α₁ < ⋯ < α_ℓ` of nonzero distances in `X`. -/
noncomputable def posDistSeq : Fin (numPosDists X) ↪o ℝ :=
  (posDistFinset X).orderEmbOfFin rfl

/-- Explicit unfolding of `posDistSeq`. -/
theorem posDistSeq_def : posDistSeq X = (posDistFinset X).orderEmbOfFin rfl := by rfl

/-- `posDistSeq X` is strictly monotone. -/
theorem posDistSeq_strictMono : StrictMono (posDistSeq X) :=
  (posDistSeq X).strictMono

/-- Every value `posDistSeq X m` is strictly positive. -/
theorem posDistSeq_pos (m : Fin (numPosDists X)) : 0 < posDistSeq X m :=
  pos_of_mem_posDistFinset (Finset.orderEmbOfFin_mem (posDistFinset X) rfl m)

variable {X} in
/-- Characterization of the range of `posDistSeq X`. -/
theorem mem_range_posDistSeq_iff {r : ℝ} :
    r ∈ Set.range (posDistSeq X) ↔ ∃ x y : X, x ≠ y ∧ dist x y = r := by
  have hr : Set.range (posDistSeq X) = (posDistFinset X : Set ℝ) := by
    rw [posDistSeq_def]
    exact Finset.range_orderEmbOfFin (posDistFinset X) rfl
  rw [hr, Finset.mem_coe, mem_posDistFinset]

variable {X} in
/-- Every nonzero distance `dist x y` between distinct points equals `posDistSeq X m` for a unique
index `m`. -/
theorem existsUnique_posDistSeq_eq_of_ne {x y : X} (hxy : x ≠ y) :
    ∃! m : Fin (numPosDists X), dist x y = posDistSeq X m := by
  have hmem : dist x y ∈ Set.range (posDistSeq X) :=
    (mem_range_posDistSeq_iff (X := X)).mpr ⟨x, y, hxy, rfl⟩
  obtain ⟨m, hm⟩ := hmem
  refine ⟨m, hm.symm, fun k hk ↦ ?_⟩
  exact (posDistSeq X).injective (hk.symm.trans hm.symm)

/-- The minimum nonzero distance `α₁` of a nontrivial finite metric space `X`. -/
noncomputable def minPosDist [Nontrivial X] : ℝ :=
  (posDistFinset X).min' (posDistFinset_nonempty X)

/-- Explicit unfolding of `minPosDist`. -/
theorem minPosDist_def [Nontrivial X] :
    minPosDist X = (posDistFinset X).min' (posDistFinset_nonempty X) := by
  rfl

/-- The minimum nonzero distance `minPosDist X` is strictly positive. -/
theorem minPosDist_pos [Nontrivial X] : 0 < minPosDist X :=
  pos_of_mem_posDistFinset (Finset.min'_mem (posDistFinset X) (posDistFinset_nonempty X))

/-- The initial entry `posDistSeq X 0` equals `minPosDist X`. -/
theorem posDistSeq_zero [Nontrivial X] :
    posDistSeq X ⟨0, numPosDists_pos X⟩ = minPosDist X := by
  rw [posDistSeq_def, minPosDist_def]
  exact Finset.orderEmbOfFin_zero (s := posDistFinset X) rfl (numPosDists_pos X)

variable {X} in
/-- Every distance between distinct points is at least `minPosDist X`. -/
theorem minPosDist_le_dist_of_ne [Nontrivial X] {x y : X} (h : x ≠ y) :
    minPosDist X ≤ dist x y :=
  Finset.min'_le (posDistFinset X) (dist x y) ((mem_posDistFinset (X := X)).mpr ⟨x, y, h, rfl⟩)

/-- There exists a pair of distinct points realizing `minPosDist X`. -/
theorem exists_ne_dist_eq_minPosDist [Nontrivial X] :
    ∃ x y : X, x ≠ y ∧ dist x y = minPosDist X :=
  (mem_posDistFinset (X := X)).mp (Finset.min'_mem (posDistFinset X) (posDistFinset_nonempty X))

variable {X} in
/-- Two points have distance strictly less than `minPosDist X` if and only if they are equal. -/
@[simp]
theorem dist_lt_minPosDist_iff [Nontrivial X] {x y : X} :
    dist x y < minPosDist X ↔ x = y := by
  refine ⟨fun hlt ↦ ?_, fun hxy ↦ ?_⟩
  · by_contra hne
    exact (minPosDist_le_dist_of_ne hne).not_gt hlt
  · subst hxy
    simpa [dist_self] using minPosDist_pos X

variable {X} in
/-- Two points have distance at most `minPosDist X` if and only if they are equal or at distance
`minPosDist X`. -/
theorem dist_le_minPosDist_iff [Nontrivial X] {x y : X} :
    dist x y ≤ minPosDist X ↔ x = y ∨ dist x y = minPosDist X := by
  rw [le_iff_lt_or_eq, dist_lt_minPosDist_iff]

variable {X} in
/-- When `X` has at least two nonzero distances, `dist x y < α₂` holds if and only if
`dist x y ≤ α₁`. -/
theorem dist_lt_posDistSeq_one_iff [Nontrivial X] {x y : X} (h : 1 < numPosDists X) :
    dist x y < posDistSeq X ⟨1, h⟩ ↔ dist x y ≤ minPosDist X := by
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy
      simpa [dist_self] using (minPosDist_pos X).le
    · obtain ⟨m, hm, _⟩ := existsUnique_posDistSeq_eq_of_ne hxy
      rw [hm] at hlt ⊢
      have hm_lt : m < ⟨1, h⟩ := (posDistSeq X).lt_iff_lt.mp hlt
      have hm0 : m = ⟨0, numPosDists_pos X⟩ := Fin.ext (Nat.lt_one_iff.mp hm_lt)
      rw [hm0, posDistSeq_zero]
  · refine hle.trans_lt ?_
    rw [← posDistSeq_zero]
    exact posDistSeq_strictMono X (by simp [Fin.lt_def])

end PosDist

/-! ### 2. Ultrametric Ball Equivalence Relations -/

section BallEquivalence

variable {X : Type*} [MetricSpace X] [IsUltrametricDist X]

/-- In an ultrametric space, for any `r > 0`, the relation `dist x y < r` is an equivalence
relation. -/
def ultraLtSetoid {r : ℝ} (hr : 0 < r) : Setoid X where
  r x y := dist x y < r
  iseqv :=
    ⟨fun x ↦ by simpa [dist_self] using hr,
     fun h ↦ by rwa [dist_comm],
     fun {x y z} hxy hyz ↦ (IsUltrametricDist.dist_triangle_max x y z).trans_lt (max_lt hxy hyz)⟩

/-- Explicit unfolding of `ultraLtSetoid`. -/
theorem ultraLtSetoid_r {r : ℝ} (hr : 0 < r) (x y : X) :
    (ultraLtSetoid (X := X) hr) x y ↔ dist x y < r :=
  Iff.rfl

/-- In an ultrametric space, for any `r > 0`, the relation `dist x y ≤ r` is an equivalence
relation. -/
def ultraLeSetoid {r : ℝ} (hr : 0 < r) : Setoid X where
  r x y := dist x y ≤ r
  iseqv :=
    ⟨fun x ↦ by simpa [dist_self] using hr.le,
     fun h ↦ by rwa [dist_comm],
     fun {x y z} hxy hyz ↦ (IsUltrametricDist.dist_triangle_max x y z).trans (max_le hxy hyz)⟩

/-- Explicit unfolding of `ultraLeSetoid`. -/
theorem ultraLeSetoid_r {r : ℝ} (hr : 0 < r) (x y : X) :
    (ultraLeSetoid (X := X) hr) x y ↔ dist x y ≤ r :=
  Iff.rfl

/-- The open balls `{Metric.ball z r | z : X}` are the equivalence classes of
`ultraLtSetoid hr` and form a partition of `X`. -/
theorem isPartition_ball_setoid {r : ℝ} (hr : 0 < r) :
    Setoid.IsPartition (Set.range fun z : X ↦ Metric.ball z r) := by
  have hclasses :
      (Set.range fun z : X ↦ Metric.ball z r) = (ultraLtSetoid (X := X) hr).classes := by
    ext s
    simp only [Set.mem_range, Setoid.classes, Set.mem_ofPred_eq]
    refine exists_congr fun z ↦ ?_
    have hset : Metric.ball z r = {x | (ultraLtSetoid hr) x z} := by
      ext x
      simp [Metric.mem_ball, ultraLtSetoid_r]
    rw [hset]
    exact eq_comm
  rw [hclasses]
  exact Setoid.isPartition_classes _

/-- The closed balls `{Metric.closedBall z r | z : X}` are the equivalence classes of
`ultraLeSetoid hr` and form a partition of `X`. -/
theorem isPartition_closedBall_setoid {r : ℝ} (hr : 0 < r) :
    Setoid.IsPartition (Set.range fun z : X ↦ Metric.closedBall z r) := by
  have hclasses :
      (Set.range fun z : X ↦ Metric.closedBall z r) = (ultraLeSetoid (X := X) hr).classes := by
    ext s
    simp only [Set.mem_range, Setoid.classes, Set.mem_ofPred_eq]
    refine exists_congr fun z ↦ ?_
    have hset : Metric.closedBall z r = {x | (ultraLeSetoid hr) x z} := by
      ext x
      simp [Metric.mem_closedBall, ultraLeSetoid_r]
    rw [hset]
    exact eq_comm
  rw [hclasses]
  exact Setoid.isPartition_classes _

end BallEquivalence

/-! ### 3. Coteries and Non-Coterie Points -/

section Coterie

section CoterieDef

variable {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X]

/-- A subset `B : Set X` is a *coterie* in `X` if `B = Metric.closedBall z (minPosDist X)` for some
`z : X` and `1 < B.ncard`. -/
@[expose]
def IsCoterie (B : Set X) : Prop :=
  ∃ z : X, B = Metric.closedBall z (minPosDist X) ∧ 1 < B.ncard

/-- Explicit unfolding of `IsCoterie`. -/
theorem isCoterie_def (B : Set X) :
    IsCoterie B = ∃ z : X, B = Metric.closedBall z (minPosDist X) ∧ 1 < B.ncard := by
  rfl

/-- Every coterie has cardinality strictly greater than `1`. -/
theorem IsCoterie.one_lt_ncard {B : Set X} (hB : IsCoterie B) : 1 < B.ncard :=
  hB.choose_spec.2

/-- Every coterie has at least two elements. -/
theorem IsCoterie.two_le_ncard {B : Set X} (hB : IsCoterie B) : 2 ≤ B.ncard :=
  hB.one_lt_ncard

/-- Every coterie is nonempty. -/
theorem IsCoterie.nonempty {B : Set X} (hB : IsCoterie B) : B.Nonempty :=
  (Set.ncard_pos (Set.toFinite B)).mp (zero_lt_one.trans hB.one_lt_ncard)

/-- Characterization of when a closed ball of radius `minPosDist X` is a coterie. -/
theorem isCoterie_closedBall_iff {z : X} :
    IsCoterie (Metric.closedBall z (minPosDist X)) ↔
      1 < (Metric.closedBall z (minPosDist X)).ncard := by
  refine ⟨fun h ↦ h.one_lt_ncard, fun hcard ↦ ⟨z, rfl, hcard⟩⟩

variable (X) in
/-- Every nontrivial finite metric space contains at least one coterie. -/
theorem exists_isCoterie : ∃ B : Set X, IsCoterie B := by
  obtain ⟨x, y, hxy, hdist⟩ := exists_ne_dist_eq_minPosDist X
  refine ⟨Metric.closedBall x (minPosDist X), x, rfl, ?_⟩
  rw [Set.one_lt_ncard_iff]
  refine ⟨x, y, Metric.mem_closedBall_self (minPosDist_pos X).le, ?_, hxy⟩
  rw [Metric.mem_closedBall, dist_comm, hdist]

variable (X) in
/-- The finite set of all distinct coteries in `X`. -/
noncomputable def coteries : Finset (Set X) := by
  classical
  exact Set.toFinset {B : Set X | IsCoterie B}

variable (X) in
/-- Explicit unfolding of `coteries`. -/
theorem coteries_def :
    coteries X =
      by
        classical
        exact Set.toFinset {B : Set X | IsCoterie B} := by
  rfl

/-- Membership characterization of `coteries X`. -/
@[simp, grind =]
theorem mem_coteries {B : Set X} : B ∈ coteries X ↔ IsCoterie B := by
  classical
  simp [coteries]

variable (X) in
/-- In a nontrivial finite metric space `X`, `coteries X` is nonempty. -/
theorem coteries_nonempty : (coteries X).Nonempty := by
  obtain ⟨B, hB⟩ := exists_isCoterie X
  exact ⟨B, (mem_coteries (X := X)).mpr hB⟩

variable (X) in
/-- The complement `X₀ = X \ ⋃ B ∈ coteries X, B` of the union of all coteries. -/
def nonCoterieSet : Set X :=
  Set.univ \ ⋃ B ∈ coteries X, B

variable (X) in
/-- Explicit unfolding of `nonCoterieSet`. -/
theorem nonCoterieSet_def :
    nonCoterieSet X = Set.univ \ ⋃ B ∈ coteries X, B := by
  rfl

/-- Membership characterization of `nonCoterieSet X`. -/
@[simp, grind =]
theorem mem_nonCoterieSet {z : X} :
    z ∈ nonCoterieSet X ↔ ∀ B : Set X, IsCoterie B → z ∉ B := by
  simp [nonCoterieSet]

end CoterieDef

section CoterieUltra

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X]

/-- Any member `z` of a coterie `B` serves as a center of `B` as a closed ball of radius
`minPosDist X`. -/
theorem IsCoterie.eq_closedBall_of_mem {B : Set X} (hB : IsCoterie B) {z : X} (hz : z ∈ B) :
    B = Metric.closedBall z (minPosDist X) := by
  obtain ⟨w, rfl, _⟩ := hB
  exact IsUltrametricDist.closedBall_eq_of_mem hz

/-- Distinct points in the same coterie have distance equal to `minPosDist X`. -/
theorem IsCoterie.dist_eq_minPosDist_of_ne {B : Set X} (hB : IsCoterie B) {x y : X}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) : dist x y = minPosDist X := by
  rw [hB.eq_closedBall_of_mem hx, Metric.mem_closedBall, dist_comm] at hy
  exact le_antisymm hy (minPosDist_le_dist_of_ne hxy)

/-- Any two coteries in `X` are either equal or disjoint. -/
theorem IsCoterie.eq_or_disjoint {B₁ B₂ : Set X} (h₁ : IsCoterie B₁) (h₂ : IsCoterie B₂) :
    B₁ = B₂ ∨ Disjoint B₁ B₂ := by
  obtain ⟨z₁, rfl, _⟩ := h₁
  obtain ⟨z₂, rfl, _⟩ := h₂
  exact IsUltrametricDist.closedBall_eq_or_disjoint z₁ z₂ (minPosDist X)

variable (X) in
/-- Distinct coteries in `coteries X` are pairwise disjoint. -/
theorem pairwiseDisjoint_coteries :
    (coteries X : Set (Set X)).PairwiseDisjoint id := by
  intro B₁ h₁ B₂ h₂ hne
  have hB₁ : IsCoterie B₁ := (mem_coteries (X := X)).mp (Finset.mem_coe.mp h₁)
  have hB₂ : IsCoterie B₂ := (mem_coteries (X := X)).mp (Finset.mem_coe.mp h₂)
  exact (hB₁.eq_or_disjoint hB₂).resolve_left hne

/-- A point `z` belongs to `nonCoterieSet X` if and only if its closed ball of radius
`minPosDist X` is the singleton `{z}`. -/
theorem mem_nonCoterieSet_iff_closedBall_eq_singleton {z : X} :
    z ∈ nonCoterieSet X ↔ Metric.closedBall z (minPosDist X) = {z} := by
  have hz_mem : z ∈ Metric.closedBall z (minPosDist X) :=
    Metric.mem_closedBall_self (minPosDist_pos X).le
  refine ⟨fun hz ↦ ?_, fun hball ↦ ?_⟩
  · rw [mem_nonCoterieSet] at hz
    have hcard_le : (Metric.closedBall z (minPosDist X)).ncard ≤ 1 := by
      by_contra hlt
      exact hz _ ((isCoterie_closedBall_iff).mpr (lt_of_not_ge hlt)) hz_mem
    exact (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hz_mem)
      (by simpa using hcard_le)).symm
  · rw [mem_nonCoterieSet]
    intro B hB hzB
    have hB_eq : B = {z} := (hB.eq_closedBall_of_mem hzB).trans hball
    have hcard : B.ncard = 1 := by simp [hB_eq]
    exact (by omega : ¬ 1 < B.ncard) hB.one_lt_ncard

variable (X) in
/-- Every point `z : X` either lies in `nonCoterieSet X` or belongs to a unique coterie. -/
theorem mem_nonCoterieSet_or_existsUnique_coterie (z : X) :
    z ∈ nonCoterieSet X ∨ ∃! B : Set X, IsCoterie B ∧ z ∈ B := by
  by_cases hz : z ∈ nonCoterieSet X
  · exact Or.inl hz
  · right
    have hnot : ¬ ∀ B : Set X, IsCoterie B → z ∉ B := by
      simpa [mem_nonCoterieSet] using hz
    push Not at hnot
    obtain ⟨B, hB, hzB⟩ := hnot
    refine ⟨B, ⟨hB, hzB⟩, fun B' ⟨hB', hzB'⟩ ↦ ?_⟩
    exact (hB'.eq_or_disjoint hB).resolve_right (Set.not_disjoint_iff.mpr ⟨z, hzB', hzB⟩)

end CoterieUltra

section IndexSet

variable {X : Type*}

/-- The finite index set `ℐ(Y) = {i : Fin (n + 1) | x i ∈ Y}` of a subset `Y ⊆ X` under a
labelling `x : Fin (n + 1) ≃ X`. -/
noncomputable def indexSet {n : ℕ} (x : Fin (n + 1) ≃ X) (Y : Set X) : Finset (Fin (n + 1)) := by
  classical
  exact Finset.univ.filter fun i ↦ x i ∈ Y

/-- Explicit unfolding of `indexSet`. -/
theorem indexSet_def {n : ℕ} (x : Fin (n + 1) ≃ X) (Y : Set X) :
    indexSet x Y =
      by
        classical
        exact Finset.univ.filter fun i ↦ x i ∈ Y := by
  rfl

/-- Membership characterization of `indexSet`. -/
@[simp, grind =]
theorem mem_indexSet {n : ℕ} {x : Fin (n + 1) ≃ X} {Y : Set X} {i : Fin (n + 1)} :
    i ∈ indexSet x Y ↔ x i ∈ Y := by
  classical
  simp [indexSet]

/-- The cardinality of `indexSet x Y` equals `Y.ncard`. -/
@[simp]
theorem card_indexSet {n : ℕ} (x : Fin (n + 1) ≃ X) (Y : Set X) :
    (indexSet x Y).card = Y.ncard := by
  classical
  have hbij : Set.BijOn (fun i : Fin (n + 1) ↦ x i) (indexSet x Y : Set (Fin (n + 1))) Y := by
    refine ⟨fun i hi ↦ mem_indexSet.mp (Finset.mem_coe.mp hi), ?_, fun y hy ↦ ?_⟩
    · intro i _ j _ hij
      exact x.injective hij
    · refine ⟨x.symm y, Finset.mem_coe.mpr (mem_indexSet.mpr ?_), x.apply_symm_apply y⟩
      simpa using hy
  have hcard : (indexSet x Y : Set (Fin (n + 1))).ncard = Y.ncard :=
    hbij.ncard_eq
  simpa only [Set.ncard_coe_finset] using hcard

/-- Disjoint subsets of `X` have disjoint `indexSet`s. -/
theorem disjoint_indexSet_of_disjoint {n : ℕ} (x : Fin (n + 1) ≃ X) {Y₁ Y₂ : Set X}
    (h : Disjoint Y₁ Y₂) : Disjoint (indexSet x Y₁) (indexSet x Y₂) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact Set.disjoint_left.mp h (mem_indexSet.mp hi₁) (mem_indexSet.mp hi₂)

end IndexSet

end Coterie

/-! ### 4. Degenerate and Nondegenerate Labellings and Reordering -/

section Nondegenerate

section NondegenerateGeneral

variable {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X]

/-- A labelling `x : Fin (n + 1) ≃ X` is *degenerate* if `X` has a unique coterie `B`, `|B| = 2`,
and `x 0 ∈ B`. -/
def IsDegenerate {n : ℕ} (x : Fin (n + 1) ≃ X) : Prop :=
  ∃ B : Set X, IsCoterie B ∧ (∀ B' : Set X, IsCoterie B' → B' = B) ∧ B.ncard = 2 ∧ x 0 ∈ B

/-- Explicit unfolding of `IsDegenerate`. -/
theorem isDegenerate_def {n : ℕ} (x : Fin (n + 1) ≃ X) :
    IsDegenerate x =
      (∃ B : Set X, IsCoterie B ∧ (∀ B' : Set X, IsCoterie B' → B' = B) ∧
        B.ncard = 2 ∧ x 0 ∈ B) := by
  rfl

/-- A labelling `x : Fin (n + 1) ≃ X` is *nondegenerate* if it is not degenerate. -/
def IsNondegenerate {n : ℕ} (x : Fin (n + 1) ≃ X) : Prop :=
  ¬ IsDegenerate x

/-- Explicit unfolding of `IsNondegenerate`. -/
theorem isNondegenerate_def {n : ℕ} (x : Fin (n + 1) ≃ X) :
    IsNondegenerate x = ¬ IsDegenerate x := by
  rfl

/-- Characterization of nondegeneracy of a labelling `x : Fin (n + 1) ≃ X`. -/
theorem isNondegenerate_iff {n : ℕ} (x : Fin (n + 1) ≃ X) :
    IsNondegenerate x ↔
      ∀ B : Set X, IsCoterie B → (∀ B' : Set X, IsCoterie B' → B' = B) → B.ncard = 2 → x 0 ∉ B := by
  simp only [IsNondegenerate, IsDegenerate, not_exists, not_and]

/-- Any labelling whose basepoint `x 0` lies outside all coteries is nondegenerate. -/
theorem isNondegenerate_of_mem_nonCoterieSet {n : ℕ} {x : Fin (n + 1) ≃ X}
    (h0 : x 0 ∈ nonCoterieSet X) : IsNondegenerate x := by
  rw [isNondegenerate_iff]
  intro B hB _ _
  exact (mem_nonCoterieSet.mp h0) B hB

/-- Whenever `2 ≤ n` (i.e., `|X| ≥ 3`), any labelling `x : Fin (n + 1) ≃ X` can be reordered by a
permutation `σ : Equiv.Perm (Fin (n + 1))` so that `σ.trans x` is nondegenerate. -/
theorem exists_perm_isNondegenerate {n : ℕ} {x : Fin (n + 1) ≃ X} (hn : 2 ≤ n) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), IsNondegenerate (σ.trans x) := by
  by_cases hx : IsNondegenerate x
  · exact ⟨Equiv.refl _, by simpa using hx⟩
  · have hdeg : IsDegenerate x := by simpa [IsNondegenerate] using hx
    obtain ⟨B, hB, huniq, hcard2, hx0⟩ := hdeg
    have hcard_eq_fin : Fintype.card X = n + 1 := by
      rw [← Fintype.card_fin (n + 1), Fintype.card_congr x]
    have hcardX : 3 ≤ Fintype.card X := by omega
    have hB_ne_univ : B ≠ Set.univ := by
      intro huniv
      have hcard_eq : B.ncard = Fintype.card X := by
        simp [huniv, Nat.card_eq_fintype_card]
      omega
    obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem B).mp hB_ne_univ
    refine ⟨Equiv.swap 0 (x.symm y), ?_⟩
    rw [isNondegenerate_iff]
    intro B' hB' _ _
    have hB'_eq : B' = B := huniq B' hB'
    subst hB'_eq
    simpa [Equiv.swap_apply_left] using hy

end NondegenerateGeneral

section NondegenerateUltra

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X]

/-- A nondegenerate labelling `x : Fin (n + 1) ≃ X` requires `2 ≤ n` (i.e. `3 ≤ |X|`). -/
theorem IsNondegenerate.two_le {n : ℕ} {x : Fin (n + 1) ≃ X} (h : IsNondegenerate x) :
    2 ≤ n := by
  by_contra hlt
  have hn_le : n ≤ 1 := by omega
  have hcard_eq_fin : Fintype.card X = n + 1 := by
    rw [← Fintype.card_fin (n + 1), Fintype.card_congr x]
  have hcard : Fintype.card X ≤ 2 := by omega
  have hcard_eq : Fintype.card X = 2 := le_antisymm hcard Fintype.one_lt_card
  obtain ⟨B, hB⟩ := exists_isCoterie X
  have hB_le : B.ncard ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card B
  have hB_card : B.ncard = 2 := by
    have h2 : 2 ≤ B.ncard := hB.two_le_ncard
    omega
  have hB_univ : B = Set.univ :=
    (Set.eq_univ_iff_ncard B).mpr (by simpa only [Nat.card_eq_fintype_card, hcard_eq] using hB_card)
  have huniq : ∀ B' : Set X, IsCoterie B' → B' = B := by
    intro B' hB'
    have hdisj := hB'.eq_or_disjoint hB
    refine hdisj.resolve_right fun hd ↦ ?_
    obtain ⟨y, hy⟩ := hB'.nonempty
    have hyB : y ∈ B := hB_univ ▸ Set.mem_univ y
    exact Set.disjoint_left.mp hd hy hyB
  have hx0 : x 0 ∈ B := hB_univ ▸ Set.mem_univ (x 0)
  exact h ⟨B, hB, huniq, hB_card, hx0⟩

/-- A space admitting a nondegenerate labelling has cardinality at least `3`. -/
theorem IsNondegenerate.three_le_card {n : ℕ} {x : Fin (n + 1) ≃ X} (h : IsNondegenerate x) :
    3 ≤ Fintype.card X := by
  have h2 := h.two_le
  have hcard_eq_fin : Fintype.card X = n + 1 := by
    rw [← Fintype.card_fin (n + 1), Fintype.card_congr x]
  omega

private lemma exists_succ_of_ne_base {X : Type*} {n : ℕ} (x : Fin (n + 1) ≃ X)
    {B : Set X} {a b : X} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b)
    (ha0 : a ≠ x 0) (hb0 : b ≠ x 0) :
    ∃ i j : Fin n, i ≠ j ∧ x i.succ ∈ B ∧ x j.succ ∈ B := by
  have hxa : x.symm a ≠ 0 := fun h0 ↦ ha0 (by simpa [h0] using (x.apply_symm_apply a).symm)
  have hxb : x.symm b ≠ 0 := fun h0 ↦ hb0 (by simpa [h0] using (x.apply_symm_apply b).symm)
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hxa
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hxb
  refine ⟨i, j, fun hij ↦ hab ?_, ?_, ?_⟩
  · have hs : x i.succ = x j.succ := congrArg (fun k ↦ x k.succ) hij
    rw [hi, hj] at hs
    simpa using hs
  · simpa [hi] using ha
  · simpa [hj] using hb

/-- Under a nondegenerate labelling `x : Fin (n + 1) ≃ X`, there exists a coterie `B` and two
distinct nonzero indices `i ≠ j` in `Fin n` such that `x i.succ ∈ B` and `x j.succ ∈ B`. -/
theorem IsNondegenerate.exists_coterie_pair_succ {n : ℕ} {x : Fin (n + 1) ≃ X}
    (h : IsNondegenerate x) :
    ∃ (B : Set X) (i j : Fin n), IsCoterie B ∧ i ≠ j ∧ x i.succ ∈ B ∧ x j.succ ∈ B := by
  obtain ⟨B, hB⟩ := exists_isCoterie X
  by_cases hx0 : x 0 ∈ B
  · have hcase : (∃ B' : Set X, IsCoterie B' ∧ B' ≠ B) ∨ 3 ≤ B.ncard := by
      by_contra hnot
      push Not at hnot
      have hle2 : B.ncard ≤ 2 := by omega
      exact h ⟨B, hB, hnot.1, le_antisymm hle2 hB.two_le_ncard, hx0⟩
    rcases hcase with ⟨B', hB', hne⟩ | hcard3
    · have hdisj : Disjoint B' B := (hB'.eq_or_disjoint hB).resolve_left hne
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff).mp hB'.one_lt_ncard
      obtain ⟨i, j, hij, hiB, hjB⟩ := exists_succ_of_ne_base x ha hb hab
        (fun hax ↦ Set.disjoint_left.mp hdisj ha (hax ▸ hx0))
        (fun hbx ↦ Set.disjoint_left.mp hdisj hb (hbx ▸ hx0))
      exact ⟨B', i, j, hB', hij, hiB, hjB⟩
    · have hcard_sdiff : (B \ {x 0}).ncard = B.ncard - 1 :=
        Set.ncard_sdiff_singleton_of_mem hx0
      have h1 : 1 < (B \ {x 0}).ncard := by omega
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff).mp h1
      obtain ⟨i, j, hij, hiB, hjB⟩ := exists_succ_of_ne_base x ha.1 hb.1 hab
        (by simpa using ha.2) (by simpa using hb.2)
      exact ⟨B, i, j, hB, hij, hiB, hjB⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff).mp hB.one_lt_ncard
    obtain ⟨i, j, hij, hiB, hjB⟩ := exists_succ_of_ne_base x ha hb hab
      (fun hax ↦ hx0 (hax ▸ ha)) (fun hbx ↦ hx0 (hbx ▸ hb))
    exact ⟨B, i, j, hB, hij, hiB, hjB⟩

/-- Under a nondegenerate labelling `x : Fin (n + 1) ≃ X`, there exist distinct nonzero indices
`i ≠ j` in `Fin n` realizing the minimum nonzero distance `dist (x i.succ) (x j.succ) =
minPosDist X`. -/
theorem IsNondegenerate.exists_dist_succ_eq_minPosDist {n : ℕ} {x : Fin (n + 1) ≃ X}
    (h : IsNondegenerate x) :
    ∃ i j : Fin n, i ≠ j ∧ dist (x i.succ) (x j.succ) = minPosDist X := by
  obtain ⟨B, i, j, hB, hij, hiB, hjB⟩ := h.exists_coterie_pair_succ
  exact ⟨i, j, hij, hB.dist_eq_minPosDist_of_ne hiB hjB fun heq ↦
    hij (Fin.succ_injective n (x.injective heq))⟩

end NondegenerateUltra

end Nondegenerate

/-! ### 5. Section 6 Concrete 7-Point Ultrametric Space -/

section RobertsonExample

/-- The $7 \times 7$ distance matrix from Section 6 of Robertson (`arXiv:2504.14840v1`). -/
def robertsonDistMatrix : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j ↦
    match i with
    | 0 => (![0, 3, 3, 4, 4, 4, 4] : Fin 7 → ℝ) j
    | 1 => (![3, 0, 1, 4, 4, 4, 4] : Fin 7 → ℝ) j
    | 2 => (![3, 1, 0, 4, 4, 4, 4] : Fin 7 → ℝ) j
    | 3 => (![4, 4, 4, 0, 1, 2, 2] : Fin 7 → ℝ) j
    | 4 => (![4, 4, 4, 1, 0, 2, 2] : Fin 7 → ℝ) j
    | 5 => (![4, 4, 4, 2, 2, 0, 1] : Fin 7 → ℝ) j
    | 6 => (![4, 4, 4, 2, 2, 1, 0] : Fin 7 → ℝ) j

/-- Explicit unfolding of `robertsonDistMatrix`. -/
theorem robertsonDistMatrix_def :
    robertsonDistMatrix =
      Matrix.of fun i j ↦
        match i with
        | 0 => (![0, 3, 3, 4, 4, 4, 4] : Fin 7 → ℝ) j
        | 1 => (![3, 0, 1, 4, 4, 4, 4] : Fin 7 → ℝ) j
        | 2 => (![3, 1, 0, 4, 4, 4, 4] : Fin 7 → ℝ) j
        | 3 => (![4, 4, 4, 0, 1, 2, 2] : Fin 7 → ℝ) j
        | 4 => (![4, 4, 4, 1, 0, 2, 2] : Fin 7 → ℝ) j
        | 5 => (![4, 4, 4, 2, 2, 0, 1] : Fin 7 → ℝ) j
        | 6 => (![4, 4, 4, 2, 2, 1, 0] : Fin 7 → ℝ) j := by
  rfl

private def robertsonSide (i : Fin 7) : Fin 2 :=
  if i.val < 3 then 0 else 1

private def robertsonPair (i : Fin 7) : Fin 4 :=
  if i.val = 0 then 0
  else if i.val < 3 then 1
  else if i.val < 5 then 2
  else 3

private def robertsonTreeDist (i j : Fin 7) : ℝ :=
  if i = j then 0
  else if robertsonPair i = robertsonPair j then 1
  else if robertsonSide i = robertsonSide j then
    if robertsonSide i = 0 then 3 else 2
  else 4

private lemma robertsonDistMatrix_eq_treeDist (i j : Fin 7) :
    robertsonDistMatrix i j = robertsonTreeDist i j := by
  fin_cases i <;> fin_cases j <;>
    simp [robertsonDistMatrix, robertsonTreeDist, robertsonPair, robertsonSide]

private lemma robertsonTreeDist_self (i : Fin 7) : robertsonTreeDist i i = 0 := by
  simp [robertsonTreeDist]

private lemma robertsonTreeDist_comm (i j : Fin 7) :
    robertsonTreeDist i j = robertsonTreeDist j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hp : robertsonPair i = robertsonPair j
    · dsimp [robertsonTreeDist]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hij)]
      simp [hp]
    · by_cases hs : robertsonSide i = robertsonSide j
      · dsimp [robertsonTreeDist]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hij),
          ite_eq_right_iff.mpr fun h ↦ absurd h hp,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hp)]
        simp [hs]
      · dsimp [robertsonTreeDist]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hij),
          ite_eq_right_iff.mpr fun h ↦ absurd h hp,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hp),
          ite_eq_right_iff.mpr fun h ↦ absurd h hs,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm hs)]

private lemma robertsonTreeDist_nonneg (i j : Fin 7) : 0 ≤ robertsonTreeDist i j := by
  dsimp [robertsonTreeDist]
  split_ifs <;> norm_num

private lemma robertsonTreeDist_eq_zero_iff (i j : Fin 7) :
    robertsonTreeDist i j = 0 ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ robertsonTreeDist_self i⟩
  by_contra hij
  dsimp [robertsonTreeDist] at h
  split_ifs at h <;> norm_num at h

private lemma robertsonPair_eq_imp_side_eq {i j : Fin 7}
    (h : robertsonPair i = robertsonPair j) : robertsonSide i = robertsonSide j := by
  dsimp [robertsonPair, robertsonSide] at h ⊢
  split_ifs at h ⊢ <;> simp_all

private lemma robertsonTreeDist_eq_four_of_side_ne {i j : Fin 7}
    (hs : robertsonSide i ≠ robertsonSide j) : robertsonTreeDist i j = 4 := by
  have hij : i ≠ j := fun h ↦ hs (h ▸ rfl)
  have hp : robertsonPair i ≠ robertsonPair j := fun h ↦ hs (robertsonPair_eq_imp_side_eq h)
  simp [robertsonTreeDist, hij, hp, hs]

private lemma robertsonTreeDist_triangle_max (i j k : Fin 7) :
    robertsonTreeDist i k ≤ max (robertsonTreeDist i j) (robertsonTreeDist j k) := by
  set M := max (robertsonTreeDist i j) (robertsonTreeDist j k)
  have hij_le : robertsonTreeDist i j ≤ M := le_max_left _ _
  have hjk_le : robertsonTreeDist j k ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := (robertsonTreeDist_nonneg i j).trans hij_le
  by_cases hik : i = k
  · subst hik; simpa [robertsonTreeDist_self] using hM0
  · by_cases hp : robertsonPair i = robertsonPair k
    · have hij_ne_or : i ≠ j ∨ j ≠ k := by
        by_contra h
        push Not at h
        exact hik (h.1.trans h.2)
      have h1_le : 1 ≤ M := by
        rcases hij_ne_or with hij | hjk
        · have hpos : 1 ≤ robertsonTreeDist i j := by
            dsimp [robertsonTreeDist]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
            split_ifs <;> norm_num
          exact hpos.trans hij_le
        · have hpos : 1 ≤ robertsonTreeDist j k := by
            dsimp [robertsonTreeDist]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
            split_ifs <;> norm_num
          exact hpos.trans hjk_le
      have hval : robertsonTreeDist i k = 1 := by simp [robertsonTreeDist, hik, hp]
      exact hval.symm ▸ h1_le
    · by_cases hs : robertsonSide i = robertsonSide k
      · have hval : robertsonTreeDist i k = if robertsonSide i = 0 then 3 else 2 := by
          simp [robertsonTreeDist, hik, hp, hs]
        have hle4 : (if robertsonSide i = 0 then (3 : ℝ) else 2) ≤ 4 := by
          split_ifs <;> norm_num
        rw [hval]
        by_cases hpij : robertsonPair i = robertsonPair j
        · have hpjk : robertsonPair j ≠ robertsonPair k := fun h ↦ hp (hpij.trans h)
          have hjkne : j ≠ k := fun h ↦ hpjk (h ▸ rfl)
          have hsij : robertsonSide i = robertsonSide j := robertsonPair_eq_imp_side_eq hpij
          have hsjk : robertsonSide j = robertsonSide k := hsij.symm.trans hs
          have hjk_eq : robertsonTreeDist j k = if robertsonSide i = 0 then 3 else 2 := by
            simp [robertsonTreeDist, hjkne, hpjk, hsjk, hsij]
          exact hjk_eq ▸ hjk_le
        · by_cases hsij : robertsonSide i = robertsonSide j
          · have hijne : i ≠ j := fun h ↦ hpij (h ▸ rfl)
            have hij_eq : robertsonTreeDist i j = if robertsonSide i = 0 then 3 else 2 := by
              simp [robertsonTreeDist, hijne, hpij, hsij]
            exact hij_eq ▸ hij_le
          · exact hle4.trans ((robertsonTreeDist_eq_four_of_side_ne hsij) ▸ hij_le)
      · have hval : robertsonTreeDist i k = 4 := by simp [robertsonTreeDist, hik, hp, hs]
        rw [hval]
        by_cases hsij : robertsonSide i = robertsonSide j
        · exact (robertsonTreeDist_eq_four_of_side_ne fun h ↦ hs (hsij.trans h)) ▸ hjk_le
        · exact (robertsonTreeDist_eq_four_of_side_ne hsij) ▸ hij_le

/-- The 7-point ultrametric space from Section 6 of Robertson (`arXiv:2504.14840v1`). -/
@[ext]
structure RobertsonExample where
  /-- Index in `Fin 7`. -/
  val : Fin 7
  deriving DecidableEq

namespace RobertsonExample

/-- Canonical `Fintype` instance on `RobertsonExample`. -/
instance instFintype : Fintype RobertsonExample :=
  Fintype.ofEquiv (Fin 7) ⟨RobertsonExample.mk, RobertsonExample.val, fun _ ↦ rfl, fun ⟨_⟩ ↦ rfl⟩

/-- `RobertsonExample` has at least two distinct points (`⟨0⟩ ≠ ⟨1⟩`). -/
instance instNontrivial : Nontrivial RobertsonExample :=
  ⟨⟨0⟩, ⟨1⟩, by decide⟩

/-- Canonical `MetricSpace` structure on `RobertsonExample` given by
`robertsonDistMatrix`. -/
instance instMetricSpace : MetricSpace RobertsonExample where
  dist a b := robertsonDistMatrix a.val b.val
  dist_self a := by
    rw [robertsonDistMatrix_eq_treeDist]
    exact robertsonTreeDist_self a.val
  dist_comm a b := by
    rw [robertsonDistMatrix_eq_treeDist, robertsonDistMatrix_eq_treeDist]
    exact robertsonTreeDist_comm a.val b.val
  dist_triangle a b c := by
    rw [robertsonDistMatrix_eq_treeDist, robertsonDistMatrix_eq_treeDist,
      robertsonDistMatrix_eq_treeDist]
    exact (robertsonTreeDist_triangle_max a.val b.val c.val).trans
      (max_le (le_add_of_nonneg_right (robertsonTreeDist_nonneg b.val c.val))
        (le_add_of_nonneg_left (robertsonTreeDist_nonneg a.val b.val)))
  eq_of_dist_eq_zero {a b} h := by
    rw [robertsonDistMatrix_eq_treeDist] at h
    exact RobertsonExample.ext ((robertsonTreeDist_eq_zero_iff a.val b.val).mp h)

/-- Definitional unfolding of distance in `RobertsonExample`. -/
theorem dist_eq (a b : RobertsonExample) : dist a b = robertsonDistMatrix a.val b.val := by rfl

/-- `RobertsonExample` satisfies the ultrametric inequality. -/
instance instIsUltrametricDist : IsUltrametricDist RobertsonExample where
  dist_triangle_max a b c := by
    rw [dist_eq, dist_eq, dist_eq, robertsonDistMatrix_eq_treeDist,
      robertsonDistMatrix_eq_treeDist, robertsonDistMatrix_eq_treeDist]
    exact robertsonTreeDist_triangle_max a.val b.val c.val

end RobertsonExample

/-- The canonical labelling `x₀, x₁, ..., x₆` of `RobertsonExample`. -/
def robertsonLabelling : Fin (6 + 1) ≃ RobertsonExample where
  toFun i := ⟨i⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem robertsonLabelling_apply (i : Fin 7) : robertsonLabelling i = ⟨i⟩ := by rfl

@[simp, grind =]
theorem robertsonLabelling_symm_apply (a : RobertsonExample) :
    robertsonLabelling.symm a = a.val := by rfl

/-- First coterie `B₁ = {x₁, x₂}` of `RobertsonExample`. -/
def robertsonCoterie₁ : Set RobertsonExample := {⟨1⟩, ⟨2⟩}

/-- Explicit unfolding of `robertsonCoterie₁`. -/
theorem robertsonCoterie₁_def :
    robertsonCoterie₁ = ({⟨1⟩, ⟨2⟩} : Set RobertsonExample) := by rfl

/-- Second coterie `B₂ = {x₃, x₄}` of `RobertsonExample`. -/
def robertsonCoterie₂ : Set RobertsonExample := {⟨3⟩, ⟨4⟩}

/-- Explicit unfolding of `robertsonCoterie₂`. -/
theorem robertsonCoterie₂_def :
    robertsonCoterie₂ = ({⟨3⟩, ⟨4⟩} : Set RobertsonExample) := by rfl

/-- Third coterie `B₃ = {x₅, x₆}` of `RobertsonExample`. -/
def robertsonCoterie₃ : Set RobertsonExample := {⟨5⟩, ⟨6⟩}

/-- Explicit unfolding of `robertsonCoterie₃`. -/
theorem robertsonCoterie₃_def :
    robertsonCoterie₃ = ({⟨5⟩, ⟨6⟩} : Set RobertsonExample) := by rfl

private lemma dist_robertsonExample_values (a b : RobertsonExample) (hab : a ≠ b) :
    1 ≤ dist a b := by
  have hne : a.val ≠ b.val := fun hv ↦ hab (RobertsonExample.ext hv)
  rw [RobertsonExample.dist_eq, robertsonDistMatrix_eq_treeDist]
  dsimp [robertsonTreeDist]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  split_ifs <;> norm_num

/-- The minimum nonzero distance of `RobertsonExample` is `1`. -/
theorem minPosDist_robertsonExample : minPosDist RobertsonExample = 1 := by
  apply le_antisymm
  · refine (minPosDist_le_dist_of_ne (x := (⟨1⟩ : RobertsonExample)) (y := ⟨2⟩)
      (by decide)).trans_eq ?_
    rw [RobertsonExample.dist_eq, robertsonDistMatrix_eq_treeDist]
    simp [robertsonTreeDist, robertsonPair]
  · obtain ⟨a, b, hab, hdist⟩ := exists_ne_dist_eq_minPosDist RobertsonExample
    exact hdist ▸ dist_robertsonExample_values a b hab

private lemma closedBall_one_robertsonExample (z : RobertsonExample) :
    Metric.closedBall z 1 =
      if z = ⟨0⟩ then {⟨0⟩}
      else if z = ⟨1⟩ ∨ z = ⟨2⟩ then robertsonCoterie₁
      else if z = ⟨3⟩ ∨ z = ⟨4⟩ then robertsonCoterie₂
      else robertsonCoterie₃ := by
  rcases z with ⟨i⟩
  fin_cases i <;>
  · ext ⟨j⟩
    fin_cases j <;>
      simp [Metric.mem_closedBall, RobertsonExample.dist_eq, robertsonDistMatrix_eq_treeDist,
        robertsonTreeDist, robertsonPair, robertsonSide, robertsonCoterie₁, robertsonCoterie₂,
        robertsonCoterie₃]

/-- The coteries of `RobertsonExample` are `{B₁, B₂, B₃}`. -/
theorem coteries_robertsonExample :
    coteries RobertsonExample = {robertsonCoterie₁, robertsonCoterie₂, robertsonCoterie₃} := by
  ext B
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · rw [mem_coteries] at hB
    obtain ⟨z, rfl, hcard⟩ := hB
    rw [minPosDist_robertsonExample, closedBall_one_robertsonExample] at hcard ⊢
    split_ifs at hcard ⊢ with h0 h12 h34
    · simp at hcard
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rw [mem_coteries]
    rcases hB with rfl | rfl | rfl
    · exact ⟨⟨1⟩, by rw [minPosDist_robertsonExample, closedBall_one_robertsonExample]; simp,
        by rw [robertsonCoterie₁, Set.ncard_pair (by decide)]; norm_num⟩
    · exact ⟨⟨3⟩, by rw [minPosDist_robertsonExample, closedBall_one_robertsonExample]; simp,
        by rw [robertsonCoterie₂, Set.ncard_pair (by decide)]; norm_num⟩
    · exact ⟨⟨5⟩, by rw [minPosDist_robertsonExample, closedBall_one_robertsonExample]; simp,
        by rw [robertsonCoterie₃, Set.ncard_pair (by decide)]; norm_num⟩

/-- The non-coterie complement `X₀` of `RobertsonExample` is `{x₀}`. -/
theorem nonCoterieSet_robertsonExample :
    nonCoterieSet RobertsonExample = {robertsonLabelling 0} := by
  ext ⟨i⟩
  rw [mem_nonCoterieSet, Set.mem_singleton_iff]
  simp_rw [← mem_coteries, coteries_robertsonExample, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  fin_cases i
  · simp [robertsonLabelling, robertsonCoterie₁, robertsonCoterie₂, robertsonCoterie₃]
  · simp [robertsonLabelling, robertsonCoterie₁]
  · simp [robertsonLabelling, robertsonCoterie₁]
  · simp [robertsonLabelling, robertsonCoterie₂]
  · simp [robertsonLabelling, robertsonCoterie₂]
  · simp [robertsonLabelling, robertsonCoterie₃]
  · simp [robertsonLabelling, robertsonCoterie₃]

/-- The basepoint `robertsonLabelling 0` lies in `nonCoterieSet RobertsonExample`. -/
theorem robertsonLabelling_zero_mem_nonCoterieSet :
    robertsonLabelling 0 ∈ nonCoterieSet RobertsonExample := by
  rw [nonCoterieSet_robertsonExample]
  exact Set.mem_singleton _

/-- `robertsonLabelling` is nondegenerate. -/
theorem isNondegenerate_robertsonLabelling : IsNondegenerate robertsonLabelling :=
  isNondegenerate_of_mem_nonCoterieSet robertsonLabelling_zero_mem_nonCoterieSet

end RobertsonExample

end Papers.arxiv_2504_14840
