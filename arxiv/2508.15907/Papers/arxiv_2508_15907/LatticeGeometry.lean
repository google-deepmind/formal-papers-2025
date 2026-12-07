module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Adhikari, Joscha Henheik, Marius Lemm,
   Tom Wessel, "Uniform-in-temperature locality estimates for weakly interacting quantum
   systems", arXiv:2508.15907 (v2), https://arxiv.org/abs/2508.15907v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Lattice Geometry and $R$-Connectedness on `ℤ^D`

Geometry of the integer lattice `ℤ^D` equipped with the `ℓ¹` metric, closed balls `B_R(x)`,
region interiors `Λ°`, relative closures `\overline{M}`, and $R$-connectedness / clusters,
matching Section 2.1 (`sec:setup`) and Section 3.3 (`sec:cluster`) of `arXiv:2508.15907v2`.

## Main declarations

* `Lattice`, `l1Dist`, `setDist`, `latticeBall`, `regionInterior`, `regionClosure`.
* `IsRConnectedPair`, `IsRConnectedSets`, `rConnGraph`, `IsRConnected`.
* Distance and boundary lemmas for $R$-connected clusters: `l1Dist_le_two_mul_R_mul_card_sub_one`,
  `setDist_le_two_mul_R_mul_card_sub_one`, `exists_mem_sdiff_of_mem_interior_sdiff`,
  `mem_regionInterior_sdiff_closure_iff`.

## Source correspondence

Formalizes `arXiv:2508.15907v2`:
* `sec:setup` (`ℤ^D`, `d`, `B_R(x)`, `def:connected-sets-setup`);
* `sec:analytic` (interior `Λ°` and relative closure `\overline{M}`);
* `sec:cluster` (`def:connected-to-each-other`, `def:connected-sets`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_15907

open Finset

/-! ### 1. Lattice `ℤ^D`, `ℓ¹` Metric, and Set Distance -/

section LatticeMetric

/-- The `D`-dimensional integer lattice `ℤ^D`. -/
abbrev Lattice (D : ℕ) : Type := Fin D → ℤ

variable {D : ℕ}

/-- The `ℓ¹` metric on `ℤ^D`. -/
def l1Dist (x y : Lattice D) : ℕ :=
  ∑ i : Fin D, (x i - y i).natAbs

/-- Definitional expansion of `l1Dist`. -/
theorem l1Dist_def (x y : Lattice D) :
    l1Dist x y = ∑ i : Fin D, (x i - y i).natAbs :=
  (rfl)

@[simp]
theorem l1Dist_self (x : Lattice D) : l1Dist x x = 0 := by
  simp [l1Dist]

/-- Symmetry of the `ℓ¹` distance. -/
theorem l1Dist_comm (x y : Lattice D) : l1Dist x y = l1Dist y x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.natAbs_neg, neg_sub]

@[simp]
theorem l1Dist_eq_zero {x y : Lattice D} : l1Dist x y = 0 ↔ x = y := by
  rw [l1Dist, Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (h i (Finset.mem_univ i)))
  · rintro rfl i _
    simp

/-- Each coordinate difference is bounded by the `ℓ¹` distance. -/
theorem l1Dist_coord_le (x y : Lattice D) (i : Fin D) :
    (x i - y i).natAbs ≤ l1Dist x y :=
  Finset.single_le_sum (f := fun j ↦ (x j - y j).natAbs) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)

/-- Triangle inequality for the `ℓ¹` distance. -/
theorem l1Dist_triangle (x y z : Lattice D) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  rw [l1Dist, l1Dist, l1Dist, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h]
  exact Int.natAbs_add_le _ _

/-- Translation invariance of the `ℓ¹` distance. -/
theorem l1Dist_add_right (x y z : Lattice D) : l1Dist (x + z) (y + z) = l1Dist x y := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- Subtraction invariance of the `ℓ¹` distance. -/
theorem l1Dist_sub_right (x y z : Lattice D) : l1Dist (x - z) (y - z) = l1Dist x y := by
  simpa [sub_eq_add_neg] using l1Dist_add_right x y (-z)

/-- The `ℓ¹` distance between two subsets of `ℤ^D`. -/
noncomputable def setDist (X Y : Set (Lattice D)) : ℕ :=
  sInf {d : ℕ | ∃ x ∈ X, ∃ y ∈ Y, l1Dist x y = d}

/-- Definitional expansion of `setDist`. -/
theorem setDist_def (X Y : Set (Lattice D)) :
    setDist X Y = sInf {d : ℕ | ∃ x ∈ X, ∃ y ∈ Y, l1Dist x y = d} :=
  (rfl)

/-- The set distance is bounded above by the distance between any pair of elements. -/
theorem setDist_le_l1Dist {X Y : Set (Lattice D)} {x y : Lattice D}
    (hx : x ∈ X) (hy : y ∈ Y) : setDist X Y ≤ l1Dist x y :=
  Nat.sInf_le ⟨x, hx, y, hy, rfl⟩

/-- Nonempty subsets of `ℤ^D` attain their `ℓ¹` set distance. -/
theorem exists_mem_l1Dist_eq_setDist {X Y : Set (Lattice D)}
    (hX : X.Nonempty) (hY : Y.Nonempty) :
    ∃ x ∈ X, ∃ y ∈ Y, l1Dist x y = setDist X Y := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  exact Nat.sInf_mem (s := {d : ℕ | ∃ x ∈ X, ∃ y ∈ Y, l1Dist x y = d})
    ⟨l1Dist x y, x, hx, y, hy, rfl⟩

/-- Symmetry of the set distance. -/
theorem setDist_comm (X Y : Set (Lattice D)) : setDist X Y = setDist Y X := by
  rw [setDist, setDist]
  congr 1
  ext d
  exact ⟨fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, (l1Dist_comm x y).symm.trans h⟩,
    fun ⟨y, hy, x, hx, h⟩ ↦ ⟨x, hx, y, hy, (l1Dist_comm y x).symm.trans h⟩⟩

/-- Antitonicity of the set distance in its right argument. -/
theorem setDist_mono_right {X Y₁ Y₂ : Set (Lattice D)}
    (hY₁ : Y₁.Nonempty) (hsub : Y₁ ⊆ Y₂) : setDist X Y₂ ≤ setDist X Y₁ := by
  by_cases hX : X.Nonempty
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_l1Dist_eq_setDist hX hY₁
    rw [← hxy]
    exact setDist_le_l1Dist hx (hsub hy)
  · rw [Set.not_nonempty_iff_eq_empty.mp hX]
    simp [setDist]

/-- Intersecting subsets have set distance zero. -/
theorem setDist_eq_zero_of_inter_nonempty {X Y : Set (Lattice D)}
    (h : (X ∩ Y).Nonempty) : setDist X Y = 0 := by
  obtain ⟨x, hxX, hxY⟩ := h
  exact Nat.eq_zero_of_le_zero (by simpa using setDist_le_l1Dist hxX hxY)

end LatticeMetric

/-! ### 2. Balls, Interiors, Relative Closures, and $R$-Connectedness -/

section LatticeBallsAndConnectedness

variable {D : ℕ}

/-- The closed `ℓ¹` ball of radius `R` centered at `x` in `ℤ^D`. -/
def latticeBall (R : ℕ) (x : Lattice D) : Finset (Lattice D) :=
  (Fintype.piFinset fun i : Fin D ↦ Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))).filter
    fun y ↦ l1Dist x y ≤ R

@[simp]
theorem mem_latticeBall {R : ℕ} {x y : Lattice D} :
    y ∈ latticeBall R x ↔ l1Dist x y ≤ R := by
  simp only [latticeBall, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h i
  have hi : (x i - y i).natAbs ≤ R := (l1Dist_coord_le x y i).trans h
  omega

/-- Every lattice point belongs to its own `R`-ball. -/
theorem self_mem_latticeBall (R : ℕ) (x : Lattice D) : x ∈ latticeBall R x := by
  simp

/-- Every `R`-ball is nonempty. -/
theorem latticeBall_nonempty (R : ℕ) (x : Lattice D) : (latticeBall R x).Nonempty :=
  ⟨x, self_mem_latticeBall R x⟩

/-- Membership in `R`-balls is symmetric. -/
theorem mem_latticeBall_comm {R : ℕ} {x y : Lattice D} :
    y ∈ latticeBall R x ↔ x ∈ latticeBall R y := by
  simp [l1Dist_comm]

/-- Translation invariance of the cardinality of `R`-balls. -/
theorem card_latticeBall_eq (R : ℕ) (x : Lattice D) :
    #(latticeBall R x) = #(latticeBall R (0 : Lattice D)) := by
  refine Finset.card_bij (fun y _ ↦ y - x) ?_ (fun _ _ _ _ h ↦ sub_left_inj.mp h) ?_
  · intro y hy
    rw [mem_latticeBall] at hy ⊢
    rwa [← sub_self x, l1Dist_sub_right]
  · intro z hz
    refine ⟨z + x, ?_, add_sub_cancel_right z x⟩
    rw [mem_latticeBall] at hz ⊢
    have h0 : l1Dist x (z + x) = l1Dist 0 z := by
      simpa using l1Dist_add_right (0 : Lattice D) z x
    rwa [h0]

/-- Every `R`-ball has strictly positive cardinality. -/
theorem card_latticeBall_pos (R : ℕ) (x : Lattice D) : 0 < #(latticeBall R x) :=
  Finset.card_pos.mpr (latticeBall_nonempty R x)

/-- Cube volume upper bound `#B_R(x) ≤ (2R + 1)^D`. -/
theorem card_latticeBall_le (R : ℕ) (x : Lattice D) :
    #(latticeBall R x) ≤ (2 * R + 1) ^ D := by
  calc #(latticeBall R x)
      ≤ #(Fintype.piFinset fun i : Fin D ↦ Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))) :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = ∏ i : Fin D, #(Finset.Icc (x i - (R : ℤ)) (x i + (R : ℤ))) := Fintype.card_piFinset _
    _ = (2 * R + 1) ^ D := by
        simp only [Int.card_Icc]
        have hcard : ∀ i : Fin D, (x i + (R : ℤ) + 1 - (x i - (R : ℤ))).toNat = 2 * R + 1 :=
          fun i ↦ by omega
        simp [hcard]

/-- Distinct lattice centers determine distinct `R`-balls. -/
theorem latticeBall_injective (R : ℕ) : Function.Injective (latticeBall (D := D) R) := by
  intro x y hxy
  funext i
  let u : Lattice D := fun j ↦ if j = i then x i + (R : ℤ) else x j
  let v : Lattice D := fun j ↦ if j = i then x i - (R : ℤ) else x j
  have hmem : ∀ (w : Lattice D) (hw : ∀ j, j ≠ i → w j = x j) (hwi : (x i - w i).natAbs = R),
      w ∈ latticeBall R y := fun w hw hwi ↦ by
    rw [← hxy, mem_latticeBall, l1Dist, Finset.sum_eq_single i]
    · omega
    · intro j _ hji; simp [hw j hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hu : (y i - (x i + (R : ℤ))).natAbs ≤ R := by
    have := hmem u (fun j hji ↦ by simp [u, hji]) (by simp [u])
    simpa [u] using (l1Dist_coord_le y u i).trans (mem_latticeBall.mp this)
  have hv : (y i - (x i - (R : ℤ))).natAbs ≤ R := by
    have := hmem v (fun j hji ↦ by simp [v, hji]) (by simp [v])
    simpa [v] using (l1Dist_coord_le y v i).trans (mem_latticeBall.mp this)
  omega

/-- The `R`-interior `Λ° = {x ∈ Λ | B_R(x) ⊆ Λ}` of a finite region `Λ ⊂ ℤ^D`. -/
def regionInterior (R : ℕ) (Λ : Finset (Lattice D)) : Finset (Lattice D) :=
  Λ.filter fun x ↦ latticeBall R x ⊆ Λ

@[simp]
theorem mem_regionInterior {R : ℕ} {Λ : Finset (Lattice D)} {x : Lattice D} :
    x ∈ regionInterior R Λ ↔ x ∈ Λ ∧ latticeBall R x ⊆ Λ := by
  simp [regionInterior]

/-- A site lies in `regionInterior R Λ` if and only if its `R`-ball is contained in `Λ`. -/
theorem mem_regionInterior_iff_ball_subset {R : ℕ} {Λ : Finset (Lattice D)} {x : Lattice D} :
    x ∈ regionInterior R Λ ↔ latticeBall R x ⊆ Λ :=
  ⟨fun h ↦ (mem_regionInterior.mp h).2,
    fun h ↦ mem_regionInterior.mpr ⟨h (self_mem_latticeBall R x), h⟩⟩

/-- The interior is a subset of the region. -/
theorem regionInterior_subset (R : ℕ) (Λ : Finset (Lattice D)) : regionInterior R Λ ⊆ Λ :=
  Finset.filter_subset _ _

/-- Monotonicity of `regionInterior` under region inclusion. -/
theorem regionInterior_mono (R : ℕ) {Λ₁ Λ₂ : Finset (Lattice D)} (h : Λ₁ ⊆ Λ₂) :
    regionInterior R Λ₁ ⊆ regionInterior R Λ₂ := fun _ hx ↦
  mem_regionInterior.mpr ⟨h (mem_regionInterior.mp hx).1, (mem_regionInterior.mp hx).2.trans h⟩

/-- A site in `Λ° \ (Λ')°` lies within `ℓ¹` distance `R` of `Λ \ Λ'`. -/
theorem exists_mem_sdiff_of_mem_interior_sdiff {R : ℕ} {Λ' Λ : Finset (Lattice D)}
    {w : Lattice D} (hw : w ∈ regionInterior R Λ \ regionInterior R Λ') :
    ∃ u ∈ Λ \ Λ', l1Dist w u ≤ R := by
  obtain ⟨hwΛ, hwnot⟩ := Finset.mem_sdiff.mp hw
  have hball : latticeBall R w ⊆ Λ := (mem_regionInterior.mp hwΛ).2
  have hnotball : ¬ latticeBall R w ⊆ Λ' := fun h ↦
    hwnot (mem_regionInterior_iff_ball_subset.mpr h)
  obtain ⟨u, huBall, huNot⟩ := Finset.not_subset.mp hnotball
  exact ⟨u, Finset.mem_sdiff.mpr ⟨hball huBall, huNot⟩, mem_latticeBall.mp huBall⟩

/-- The `R`-closure of `M` relative to `Λ`: `Λ ∩ ⋃_{x ∈ M} B_R(x)`. -/
def regionClosure (R : ℕ) (Λ M : Finset (Lattice D)) : Finset (Lattice D) :=
  Λ ∩ M.biUnion (latticeBall R)

@[simp]
theorem mem_regionClosure {R : ℕ} {Λ M : Finset (Lattice D)} {y : Lattice D} :
    y ∈ regionClosure R Λ M ↔ y ∈ Λ ∧ ∃ x ∈ M, y ∈ latticeBall R x := by
  simp [regionClosure]

/-- The relative closure is contained in the ambient region `Λ`. -/
theorem regionClosure_subset_left (R : ℕ) (Λ M : Finset (Lattice D)) :
    regionClosure R Λ M ⊆ Λ :=
  Finset.inter_subset_left

/-- For subsets of the interior `Λ°`, the relative closure equals the union of `R`-balls. -/
theorem regionClosure_eq_biUnion_of_subset_interior (R : ℕ)
    {Λ M : Finset (Lattice D)} (hM : M ⊆ regionInterior R Λ) :
    regionClosure R Λ M = M.biUnion (latticeBall R) := by
  ext y
  simp only [mem_regionClosure, Finset.mem_biUnion, and_iff_right_iff_imp]
  rintro ⟨x, hxM, hyx⟩
  exact (mem_regionInterior.mp (hM hxM)).2 hyx

/-- Any subset of `Λ` is contained in its relative closure. -/
theorem subset_regionClosure (R : ℕ) {Λ M : Finset (Lattice D)} (hM : M ⊆ Λ) :
    M ⊆ regionClosure R Λ M := fun x hx ↦
  mem_regionClosure.mpr ⟨hM hx, x, hx, self_mem_latticeBall R x⟩

/-- Relative closure distributes over union. -/
theorem regionClosure_union (R : ℕ) (Λ M₁ M₂ : Finset (Lattice D)) :
    regionClosure R Λ (M₁ ∪ M₂) = regionClosure R Λ M₁ ∪ regionClosure R Λ M₂ := by
  ext y
  simp only [mem_regionClosure, Finset.mem_union]
  constructor
  · rintro ⟨hΛ, x, hx | hx, h⟩
    · exact Or.inl ⟨hΛ, x, hx, h⟩
    · exact Or.inr ⟨hΛ, x, hx, h⟩
  · rintro (⟨hΛ, x, hx, h⟩ | ⟨hΛ, x, hx, h⟩)
    · exact ⟨hΛ, x, Or.inl hx, h⟩
    · exact ⟨hΛ, x, Or.inr hx, h⟩

@[simp]
theorem regionClosure_empty (R : ℕ) (Λ : Finset (Lattice D)) : regionClosure R Λ ∅ = ∅ := by
  simp [regionClosure]

/-- Cardinality bound `#(regionClosure R Λ M) ≤ (2R + 1)^D * #M`. -/
theorem card_regionClosure_le (R : ℕ) (Λ M : Finset (Lattice D)) :
    #(regionClosure R Λ M) ≤ (2 * R + 1) ^ D * #M := by
  calc #(regionClosure R Λ M)
      ≤ #(M.biUnion (latticeBall R)) := Finset.card_le_card Finset.inter_subset_right
    _ ≤ ∑ x ∈ M, #(latticeBall R x) := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ M, (2 * R + 1) ^ D := Finset.sum_le_sum fun x _ ↦ card_latticeBall_le R x
    _ = (2 * R + 1) ^ D * #M := by simp [mul_comm]

/-- Monotonicity of `regionClosure` in both arguments. -/
theorem regionClosure_mono (R : ℕ) {Λ₁ Λ₂ M₁ M₂ : Finset (Lattice D)}
    (hΛ : Λ₁ ⊆ Λ₂) (hM : M₁ ⊆ M₂) :
    regionClosure R Λ₁ M₁ ⊆ regionClosure R Λ₂ M₂ := fun _ hy ↦
  let ⟨hyΛ, x, hxM, hyx⟩ := mem_regionClosure.mp hy
  mem_regionClosure.mpr ⟨hΛ hyΛ, x, hM hxM, hyx⟩

/-- If `x ∈ M` and `B_R(x) ⊆ Λ`, then `B_R(x) ⊆ regionClosure R Λ M`. -/
theorem latticeBall_subset_regionClosure (R : ℕ) {Λ M : Finset (Lattice D)}
    {x : Lattice D} (hx : x ∈ M) (hball : latticeBall R x ⊆ Λ) :
    latticeBall R x ⊆ regionClosure R Λ M := fun _ hy ↦
  mem_regionClosure.mpr ⟨hball hy, x, hx, hy⟩

/-- Two lattice sites are `R`-connected when their `R`-balls intersect. -/
def IsRConnectedPair (R : ℕ) (x y : Lattice D) : Prop :=
  (latticeBall R x ∩ latticeBall R y).Nonempty

/-- Definitional expansion of `IsRConnectedPair`. -/
theorem isRConnectedPair_def (R : ℕ) (x y : Lattice D) :
    IsRConnectedPair R x y ↔ (latticeBall R x ∩ latticeBall R y).Nonempty :=
  Iff.rfl

private lemma exists_split_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) (k : ℕ)
    (hk : k ≤ ∑ i ∈ s, a i) :
    ∃ b : ι → ℕ, (∀ i ∈ s, b i ≤ a i) ∧ ∑ i ∈ s, b i = k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero (by simpa using hk)
    exact ⟨fun _ ↦ 0, by simp, by simp [hk0]⟩
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj] at hk
    let bj := min k (a j)
    obtain ⟨b', hb'le, hb'sum⟩ := ih (k - bj) (by omega)
    refine ⟨Function.update b' j bj, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | his
      · simp [bj]
      · have hij : i ≠ j := fun h ↦ hj (h ▸ his)
        simp [Function.update, hij, hb'le i his]
    · rw [Finset.sum_insert hj, Function.update_self]
      have hsum : ∑ i ∈ s, Function.update b' j bj i = ∑ i ∈ s, b' i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp [Function.update, hij]
      rw [hsum, hb'sum]
      omega

/-- Two sites are `R`-connected if and only if their `ℓ¹` distance is at most `2R`. -/
theorem isRConnectedPair_iff_l1Dist_le {R : ℕ} {x y : Lattice D} :
    IsRConnectedPair R x y ↔ l1Dist x y ≤ 2 * R := by
  constructor
  · rintro ⟨z, hz⟩
    rw [Finset.mem_inter, mem_latticeBall, mem_latticeBall] at hz
    calc l1Dist x y
        ≤ l1Dist x z + l1Dist z y := l1Dist_triangle x z y
      _ = l1Dist x z + l1Dist y z := by rw [l1Dist_comm z y]
      _ ≤ R + R := Nat.add_le_add hz.1 hz.2
      _ = 2 * R := by omega
  · intro hxy
    obtain ⟨b, hble, hbsum⟩ :=
      exists_split_le Finset.univ (fun i : Fin D ↦ (x i - y i).natAbs) (min R (l1Dist x y))
        (Nat.min_le_right _ _)
    let z : Lattice D := fun i ↦ if x i ≤ y i then x i + (b i : ℤ) else x i - (b i : ℤ)
    refine ⟨z, Finset.mem_inter.mpr ⟨mem_latticeBall.mpr ?_, mem_latticeBall.mpr ?_⟩⟩
    · have hxz : l1Dist x z = ∑ i : Fin D, b i :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp only [z]; split_ifs <;> omega
      rw [hxz, hbsum]
      exact Nat.min_le_left _ _
    · have hyz : l1Dist y z = ∑ i : Fin D, ((x i - y i).natAbs - b i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          have := hble i (Finset.mem_univ i); dsimp only [z]; split_ifs <;> omega
      have hadd :
          (∑ i : Fin D, ((x i - y i).natAbs - b i)) + ∑ i : Fin D, b i = l1Dist x y := by
        rw [← Finset.sum_add_distrib, l1Dist]
        exact Finset.sum_congr rfl fun i _ ↦ by have := hble i (Finset.mem_univ i); omega
      rw [hyz]
      omega

/-- Every site is `R`-connected to itself. -/
theorem isRConnectedPair_refl (R : ℕ) (x : Lattice D) : IsRConnectedPair R x x :=
  isRConnectedPair_iff_l1Dist_le.mpr (by simp)

/-- `R`-connectedness of pairs is symmetric. -/
theorem isRConnectedPair_symm {R : ℕ} {x y : Lattice D} (h : IsRConnectedPair R x y) :
    IsRConnectedPair R y x := by
  rwa [isRConnectedPair_iff_l1Dist_le, l1Dist_comm, ← isRConnectedPair_iff_l1Dist_le]

/-- Two finite sets are `R`-connected to each other if they contain an `R`-connected pair. -/
def IsRConnectedSets (R : ℕ) (I₁ I₂ : Finset (Lattice D)) : Prop :=
  ∃ x ∈ I₁, ∃ y ∈ I₂, IsRConnectedPair R x y

/-- Definitional expansion of `IsRConnectedSets`. -/
theorem isRConnectedSets_def (R : ℕ) (I₁ I₂ : Finset (Lattice D)) :
    IsRConnectedSets R I₁ I₂ ↔ ∃ x ∈ I₁, ∃ y ∈ I₂, IsRConnectedPair R x y :=
  Iff.rfl

/-- Symmetry of `R`-connectedness between sets. -/
theorem isRConnectedSets_comm {R : ℕ} {I₁ I₂ : Finset (Lattice D)} :
    IsRConnectedSets R I₁ I₂ ↔ IsRConnectedSets R I₂ I₁ :=
  ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, isRConnectedPair_symm hxy⟩,
    fun ⟨y, hy, x, hx, hyx⟩ ↦ ⟨x, hx, y, hy, isRConnectedPair_symm hyx⟩⟩

/-- Distance characterization of `IsRConnectedSets`. -/
theorem isRConnectedSets_iff_exists_l1Dist_le {R : ℕ} {I₁ I₂ : Finset (Lattice D)} :
    IsRConnectedSets R I₁ I₂ ↔ ∃ x ∈ I₁, ∃ y ∈ I₂, l1Dist x y ≤ 2 * R := by
  simp only [IsRConnectedSets, isRConnectedPair_iff_l1Dist_le]

/-- Characterization of `(Λ \ \overline{S₀})°`: sites in `Λ°` not `R`-connected to `S₀`. -/
theorem mem_regionInterior_sdiff_closure_iff {R : ℕ} {Λ S₀ : Finset (Lattice D)} {x : Lattice D} :
    x ∈ regionInterior R (Λ \ regionClosure R Λ S₀) ↔
      x ∈ regionInterior R Λ ∧ ¬ IsRConnectedSets R {x} S₀ := by
  rw [mem_regionInterior_iff_ball_subset, mem_regionInterior_iff_ball_subset]
  constructor
  · intro hsub
    refine ⟨fun z hz ↦ (Finset.mem_sdiff.mp (hsub hz)).1, ?_⟩
    rintro ⟨x', hx', y, hy, ⟨z, hz⟩⟩
    obtain rfl := Finset.mem_singleton.mp hx'
    obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hz
    have hzs := Finset.mem_sdiff.mp (hsub hzx)
    exact hzs.2 (mem_regionClosure.mpr ⟨hzs.1, y, hy, hzy⟩)
  · rintro ⟨hball, hnot⟩ z hzx
    refine Finset.mem_sdiff.mpr ⟨hball hzx, fun hcl ↦ ?_⟩
    obtain ⟨_, y, hy, hzy⟩ := mem_regionClosure.mp hcl
    exact hnot ⟨x, Finset.mem_singleton_self x, y, hy, ⟨z, Finset.mem_inter.mpr ⟨hzx, hzy⟩⟩⟩

/-- The simple graph on `ℤ^D` joining distinct sites at `ℓ¹` distance at most `2R`. -/
def rConnGraph (R : ℕ) : SimpleGraph (Lattice D) where
  Adj x y := x ≠ y ∧ l1Dist x y ≤ 2 * R
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [l1Dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem rConnGraph_adj {R : ℕ} {x y : Lattice D} :
    (rConnGraph R).Adj x y ↔ x ≠ y ∧ l1Dist x y ≤ 2 * R :=
  Iff.rfl

/-- A finite set `X ⊂ ℤ^D` is `R`-connected (a cluster) if every two points in `X` are joined
by a chain in `X` with steps of `ℓ¹` length at most `2R`. -/
def IsRConnected (R : ℕ) (X : Finset (Lattice D)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ l : List (Lattice D),
    (∀ z ∈ l, z ∈ X) ∧ List.IsChain (fun u v ↦ l1Dist u v ≤ 2 * R) (x :: l ++ [y])

/-- Definitional expansion of `IsRConnected`. -/
theorem isRConnected_def (R : ℕ) (X : Finset (Lattice D)) :
    IsRConnected R X ↔ ∀ x ∈ X, ∀ y ∈ X, ∃ l : List (Lattice D),
      (∀ z ∈ l, z ∈ X) ∧ List.IsChain (fun u v ↦ l1Dist u v ≤ 2 * R) (x :: l ++ [y]) :=
  Iff.rfl

/-- The empty set is vacuously `R`-connected. -/
theorem isRConnected_empty (R : ℕ) : IsRConnected (D := D) R ∅ :=
  fun _ hx ↦ absurd hx (Finset.notMem_empty _)

/-- Every singleton set is `R`-connected. -/
theorem isRConnected_singleton (R : ℕ) (x : Lattice D) : IsRConnected R {x} := by
  intro a ha b hb
  obtain rfl := Finset.mem_singleton.mp ha
  obtain rfl := Finset.mem_singleton.mp hb
  exact ⟨[], by simp, by simp [l1Dist_self]⟩

/-- Equivalence of `IsRConnected` with `R`-connected pair chains. -/
theorem isRConnected_iff_isRConnectedPair_chain {R : ℕ} {X : Finset (Lattice D)} :
    IsRConnected R X ↔ ∀ x ∈ X, ∀ y ∈ X, ∃ l : List (Lattice D),
      (∀ z ∈ l, z ∈ X) ∧ List.IsChain (IsRConnectedPair R) (x :: l ++ [y]) := by
  have hrel : (fun u v : Lattice D ↦ l1Dist u v ≤ 2 * R) = IsRConnectedPair R := by
    funext u v
    exact propext isRConnectedPair_iff_l1Dist_le.symm
  simp only [IsRConnected, hrel]

private lemma reachable_of_isChain {R : ℕ} {X : Finset (Lattice D)}
    (l : List (Lattice D)) (hl : ∀ z ∈ l, z ∈ X) {x y : Lattice D} (hx : x ∈ X) (hy : y ∈ X)
    (hc : List.IsChain (fun u v ↦ l1Dist u v ≤ 2 * R) (x :: l ++ [y])) :
    ((rConnGraph R).induce (X : Set (Lattice D))).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction l generalizing x with
  | nil =>
    rw [List.cons_append, List.nil_append, List.isChain_cons_cons] at hc
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨hxy, hc.1⟩
  | cons z l' ih =>
    have hz : z ∈ X := hl z (by simp)
    have hl' : ∀ w ∈ l', w ∈ X := fun w hw ↦ hl w (by simp [hw])
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
    have hstep : ((rConnGraph R).induce (X : Set (Lattice D))).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
      by_cases hxz : x = z
      · subst hxz; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ⟨hxz, hc.1⟩
    exact hstep.trans (ih hl' hz hc.2)

private lemma exists_isChain_of_walk {R : ℕ} {X : Finset (Lattice D)} {a b : (X : Set (Lattice D))}
    (p : ((rConnGraph R).induce (X : Set (Lattice D))).Walk a b) :
    ∃ l : List (Lattice D), (∀ z ∈ l, z ∈ X) ∧
      List.IsChain (fun u v ↦ l1Dist u v ≤ 2 * R) (a.1 :: l ++ [b.1]) := by
  induction p with
  | nil => exact ⟨[], by simp, by simp [l1Dist_self]⟩
  | @cons u v w hadj q ih =>
    obtain ⟨l', hl', hchain⟩ := ih
    refine ⟨v.1 :: l', fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ v.2) (hl' z), ?_⟩
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
    exact ⟨hadj.2, hchain⟩

/-- For nonempty `X`, `R`-connectedness is equivalent to graph connectedness of the induced
subgraph of `rConnGraph R` on `X`. -/
theorem isRConnected_iff_simpleGraph_connected {R : ℕ} {X : Finset (Lattice D)} (hX : X.Nonempty) :
    IsRConnected R X ↔ ((rConnGraph R).induce (X : Set (Lattice D))).Connected := by
  constructor
  · intro hconn
    have : Nonempty (X : Set (Lattice D)) := hX.to_subtype
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨l, hl, hc⟩ := hconn a.1 a.2 b.1 b.2
    exact reachable_of_isChain l hl a.2 b.2 hc
  · intro hconn x hx y hy
    obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact exists_isChain_of_walk p

private lemma l1Dist_le_two_mul_R_mul_walk_length {R : ℕ} {X : Finset (Lattice D)}
    {a b : (X : Set (Lattice D))}
    (p : ((rConnGraph R).induce (X : Set (Lattice D))).Walk a b) :
    l1Dist a.1 b.1 ≤ 2 * R * p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    simp only [SimpleGraph.Walk.length_cons]
    calc l1Dist u.1 w.1
        ≤ l1Dist u.1 v.1 + l1Dist v.1 w.1 := l1Dist_triangle u.1 v.1 w.1
      _ ≤ 2 * R + 2 * R * q.length := Nat.add_le_add hadj.2 ih
      _ = 2 * R * (q.length + 1) := by ring

/-- In an `R`-connected finite set `S`, any two elements lie at `ℓ¹` distance at most
`2 * R * (#S - 1)`. -/
theorem l1Dist_le_two_mul_R_mul_card_sub_one {R : ℕ} {S : Finset (Lattice D)}
    (hS : IsRConnected R S) {x y : Lattice D} (hx : x ∈ S) (hy : y ∈ S) :
    l1Dist x y ≤ 2 * R * (#S - 1) := by
  have hconn := (isRConnected_iff_simpleGraph_connected ⟨x, hx⟩).mp hS
  obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  let q := p.toPath
  have hnodup : q.1.support.Nodup := q.2.support_nodup
  have hlen : q.1.length + 1 ≤ #S := by
    have hnodup' : (q.1.support.map Subtype.val).Nodup := hnodup.map Subtype.val_injective
    have hsub : (q.1.support.map Subtype.val).toFinset ⊆ S := fun z hz ↦ by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
      exact w.2
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hnodup', List.length_map,
      SimpleGraph.Walk.length_support] at hcard
  calc l1Dist x y
      ≤ 2 * R * q.1.length := l1Dist_le_two_mul_R_mul_walk_length q.1
    _ ≤ 2 * R * (#S - 1) := Nat.mul_le_mul_left _ (by omega)

/-- Any `R`-connected set `S` containing nonempty `X` and `Y` satisfies
`setDist X Y ≤ 2 * R * (#S - 1)`. -/
theorem setDist_le_two_mul_R_mul_card_sub_one {R : ℕ} {S X Y : Finset (Lattice D)}
    (hS : IsRConnected R S) (hX : X.Nonempty) (hY : Y.Nonempty) (hXS : X ⊆ S) (hYS : Y ⊆ S) :
    setDist (X : Set (Lattice D)) (Y : Set (Lattice D)) ≤ 2 * R * (#S - 1) := by
  obtain ⟨x, hx⟩ := hX
  obtain ⟨y, hy⟩ := hY
  exact (setDist_le_l1Dist (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)).trans
    (l1Dist_le_two_mul_R_mul_card_sub_one hS (hXS hx) (hYS hy))

/-- Two sets that are not `R`-connected are disjoint. -/
theorem not_isRConnectedSets_disjoint {R : ℕ} {I₁ I₂ : Finset (Lattice D)}
    (h : ¬ IsRConnectedSets R I₁ I₂) : Disjoint I₁ I₂ :=
  Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ h ⟨x, hx₁, x, hx₂, isRConnectedPair_refl R x⟩

/-- Sets that are not `R`-connected have disjoint relative closures. -/
theorem not_isRConnectedSets_disjoint_closure {R : ℕ} {Λ I₁ I₂ : Finset (Lattice D)}
    (h : ¬ IsRConnectedSets R I₁ I₂) :
    Disjoint (regionClosure R Λ I₁) (regionClosure R Λ I₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨_, x, hx, hzx⟩ := mem_regionClosure.mp hz₁
  obtain ⟨_, y, hy, hzy⟩ := mem_regionClosure.mp hz₂
  exact h ⟨x, hx, y, hy, ⟨z, Finset.mem_inter.mpr ⟨hzx, hzy⟩⟩⟩

/-- If `I₁ ∪ Ω₁` and `I₂ ∪ Ω₂` are not `R`-connected, then `regionClosure R Λ I₁ ∪ Ω₁` and
`regionClosure R Λ I₂ ∪ Ω₂` are disjoint. -/
theorem not_isRConnectedSets_disjoint_closure_union {R : ℕ} {Λ I₁ I₂ Ω₁ Ω₂ : Finset (Lattice D)}
    (h : ¬ IsRConnectedSets R (I₁ ∪ Ω₁) (I₂ ∪ Ω₂)) :
    Disjoint (regionClosure R Λ I₁ ∪ Ω₁) (regionClosure R Λ I₂ ∪ Ω₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have h1 : ∃ x ∈ I₁ ∪ Ω₁, z ∈ latticeBall R x := by
    rcases Finset.mem_union.mp hz₁ with hcl | hΩ
    · obtain ⟨_, x, hx, hzx⟩ := mem_regionClosure.mp hcl
      exact ⟨x, Finset.mem_union_left _ hx, hzx⟩
    · exact ⟨z, Finset.mem_union_right _ hΩ, self_mem_latticeBall R z⟩
  have h2 : ∃ y ∈ I₂ ∪ Ω₂, z ∈ latticeBall R y := by
    rcases Finset.mem_union.mp hz₂ with hcl | hΩ
    · obtain ⟨_, y, hy, hzy⟩ := mem_regionClosure.mp hcl
      exact ⟨y, Finset.mem_union_left _ hy, hzy⟩
    · exact ⟨z, Finset.mem_union_right _ hΩ, self_mem_latticeBall R z⟩
  obtain ⟨x, hx, hzx⟩ := h1
  obtain ⟨y, hy, hzy⟩ := h2
  exact h ⟨x, hx, y, hy, ⟨z, Finset.mem_inter.mpr ⟨hzx, hzy⟩⟩⟩

end LatticeBallsAndConnectedness

end Papers.arxiv_2508_15907

end
