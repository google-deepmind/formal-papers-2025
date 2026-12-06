module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Daniel W. Cranston, "A
   Linear Kernel for Independent Set Reconfiguration in Planar Graphs", arXiv:2506.03319 (v2),
   https://arxiv.org/abs/2506.03319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.NeighborhoodComplexity
public import PaperLib.Combinatorics.SimpleGraph.TokenJumping

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Core Definitions for Independent Set Reconfiguration Kernels

This module defines the shared key-vertex, neighborhood-projection, unlocking, anticompleteness,
and induced-subgraph kernel notions used throughout the formalization of Nicolas Bousquet and
Daniel W. Cranston, *A Linear Kernel for Independent Set Reconfiguration in Planar Graphs*
(`arXiv:2506.03319v2`).

## Main definitions

- `keyVertices`, `xNbr`, `projClass`, `classC1`, `classC2`, `classC3`, `twoClassKeys`,
  `geThreeClassKeys`, `numTwoClasses`, `numGeThreeClasses`: the key-vertex set $X = I_s \cup I_t$,
  projection classes $\mathcal{C}_Y$, the partition $V(G) = X \sqcup \mathcal{C}_1 \sqcup
  \mathcal{C}_2 \sqcup \mathcal{C}_3$, and class counts $N_2(G), N_3(G)$.
- `IsUnlocked`, `IsLocked`, `CanUnlock`, `IsAnticomplete`, `IsInducedKernel`: unlocking of a
  $2$-class, anticomplete vertex subsets, and induced-subgraph kernel equivalence.

## Main results

- `card_univ_eq_partition`, `numTwoClasses_add_numGeThreeClasses`, `classC2_eq_biUnion`,
  `card_classC2_eq_sum`, `classC3_eq_biUnion`, `card_classC3_eq_sum`,
  `isUnlocked_iff_not_isLocked`, `IsAnticomplete.symm`, `IsAnticomplete.mono`.

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`):
- Section 2.1 (`overview:sec`): `keyVertices`, `projClass`, `classC1`, `classC2`, `classC3`,
  `numTwoClasses`, `numGeThreeClasses`, `IsUnlocked`, `CanUnlock`.
- Section 3.2 (`sec:firstobs`): `IsAnticomplete`.
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

section KeyVerticesAndNbr

variable {V : Type*}

/-- The set of key vertices $X := I_s \cup I_t$. -/
def keyVertices [DecidableEq V] (I_s I_t : Finset V) : Finset V := I_s ∪ I_t

/-- Explicit unfolding of `keyVertices`. -/
theorem keyVertices_def [DecidableEq V] (I_s I_t : Finset V) :
    keyVertices I_s I_t = I_s ∪ I_t := by rfl

/-- Membership characterization of `keyVertices`. -/
@[simp, grind =]
theorem mem_keyVertices_iff [DecidableEq V] {I_s I_t : Finset V} {v : V} :
    v ∈ keyVertices I_s I_t ↔ v ∈ I_s ∨ v ∈ I_t := by
  exact Finset.mem_union

/-- The cardinality of `keyVertices I_s I_t` is at most `I_s.card + I_t.card`. -/
theorem card_keyVertices_le [DecidableEq V] (I_s I_t : Finset V) :
    (keyVertices I_s I_t).card ≤ I_s.card + I_t.card := by
  exact Finset.card_union_le I_s I_t

/-- If `I_s` and `I_t` both have cardinality `k`, then `|X| ≤ 2 * k`. -/
theorem card_keyVertices_le_two_mul [DecidableEq V] {I_s I_t : Finset V} {k : ℕ}
    (hs : I_s.card = k) (ht : I_t.card = k) :
    (keyVertices I_s I_t).card ≤ 2 * k := by
  have h := card_keyVertices_le I_s I_t
  omega

/-- The $X$-neighborhood `X.filter (G.Adj v)` of a vertex `v`. -/
def xNbr (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) : Finset V :=
  X.filter (G.Adj v)

/-- Explicit unfolding of `xNbr`. -/
theorem xNbr_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :
    xNbr G X v = X.filter (G.Adj v) := by rfl

/-- Membership characterization of `xNbr`. -/
@[simp, grind =]
theorem mem_xNbr_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v x : V} :
    x ∈ xNbr G X v ↔ x ∈ X ∧ G.Adj v x := by
  exact Finset.mem_filter

/-- Every vertex's $X$-neighborhood is a subset of `X`. -/
theorem xNbr_subset (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) (v : V) :
    xNbr G X v ⊆ X := by
  exact Finset.filter_subset _ _

end KeyVerticesAndNbr

section ProjectionClasses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The $X$-projection class $\mathcal{C}_Y = \{v \in V \setminus X \mid N(v) \cap X = Y\}$. -/
def projClass (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) : Finset V :=
  (Finset.univ \ X).filter (fun v ↦ xNbr G X v = Y)

/-- Explicit unfolding of `projClass`. -/
theorem projClass_def (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    projClass G X Y = (Finset.univ \ X).filter (fun v ↦ xNbr G X v = Y) := by rfl

/-- Membership characterization of `projClass`. -/
@[simp, grind =]
theorem mem_projClass_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {v : V} :
    v ∈ projClass G X Y ↔ v ∉ X ∧ xNbr G X v = Y := by
  simp [projClass]

/-- Distinct $X$-projection classes are disjoint. -/
theorem disjoint_projClass {G : SimpleGraph V} [DecidableRel G.Adj] {X Y₁ Y₂ : Finset V}
    (hne : Y₁ ≠ Y₂) : Disjoint (projClass G X Y₁) (projClass G X Y₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_projClass_iff] at hv₁ hv₂
  exact hne (hv₁.2.symm.trans hv₂.2)

/-- Every vertex of `projClass G X Y` is adjacent to every vertex of `Y`. -/
theorem adj_of_mem_projClass {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    {v x : V} (hv : v ∈ projClass G X Y) (hx : x ∈ Y) : G.Adj v x := by
  rw [mem_projClass_iff] at hv
  rw [← hv.2, mem_xNbr_iff] at hx
  exact hx.2

/-- A vertex `v ∈ projClass G X Y` is adjacent to `x ∈ X` iff `x ∈ Y`. -/
theorem adj_iff_mem_of_mem_projClass {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    {v x : V} (hv : v ∈ projClass G X Y) (hx : x ∈ X) : G.Adj v x ↔ x ∈ Y := by
  rw [mem_projClass_iff] at hv
  rw [← hv.2, mem_xNbr_iff]
  exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩

/-- The union $\mathcal{C}_1$ of projection classes with at most one neighbor in $X$. -/
def classC1 (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  (Finset.univ \ X).filter (fun v ↦ (xNbr G X v).card ≤ 1)

/-- Explicit unfolding of `classC1`. -/
theorem classC1_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    classC1 G X = (Finset.univ \ X).filter (fun v ↦ (xNbr G X v).card ≤ 1) := by rfl

/-- Membership characterization of `classC1`. -/
@[simp, grind =]
theorem mem_classC1_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v : V} :
    v ∈ classC1 G X ↔ v ∉ X ∧ (xNbr G X v).card ≤ 1 := by
  simp [classC1]

/-- The union $\mathcal{C}_2$ of all $2$-classes. -/
def classC2 (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  (Finset.univ \ X).filter (fun v ↦ (xNbr G X v).card = 2)

/-- Explicit unfolding of `classC2`. -/
theorem classC2_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    classC2 G X = (Finset.univ \ X).filter (fun v ↦ (xNbr G X v).card = 2) := by rfl

/-- Membership characterization of `classC2`. -/
@[simp, grind =]
theorem mem_classC2_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v : V} :
    v ∈ classC2 G X ↔ v ∉ X ∧ (xNbr G X v).card = 2 := by
  simp [classC2]

/-- The union $\mathcal{C}_3$ of projection classes with at least three neighbors in $X$. -/
def classC3 (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  (Finset.univ \ X).filter (fun v ↦ 3 ≤ (xNbr G X v).card)

/-- Explicit unfolding of `classC3`. -/
theorem classC3_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    classC3 G X = (Finset.univ \ X).filter (fun v ↦ 3 ≤ (xNbr G X v).card) := by rfl

/-- Membership characterization of `classC3`. -/
@[simp, grind =]
theorem mem_classC3_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} {v : V} :
    v ∈ classC3 G X ↔ v ∉ X ∧ 3 ≤ (xNbr G X v).card := by
  simp [classC3]

/-- Vertex-count partition `|V| = |X| + |C_1| + |C_2| + |C_3|`. -/
theorem card_univ_eq_partition (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Fintype.card V =
      X.card + (classC1 G X).card + (classC2 G X).card + (classC3 G X).card := by
  have h12 : Disjoint (classC1 G X) (classC2 G X) := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    rw [mem_classC1_iff] at hv1; rw [mem_classC2_iff] at hv2; omega
  have h13 : Disjoint (classC1 G X) (classC3 G X) := by
    rw [Finset.disjoint_left]; intro v hv1 hv3
    rw [mem_classC1_iff] at hv1; rw [mem_classC3_iff] at hv3; omega
  have h23 : Disjoint (classC2 G X) (classC3 G X) := by
    rw [Finset.disjoint_left]; intro v hv2 hv3
    rw [mem_classC2_iff] at hv2; rw [mem_classC3_iff] at hv3; omega
  have hX : Disjoint X (classC1 G X ∪ classC2 G X ∪ classC3 G X) := by
    rw [Finset.disjoint_left]; intro v hv hmem
    simp only [Finset.mem_union, mem_classC1_iff, mem_classC2_iff, mem_classC3_iff] at hmem
    rcases hmem with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h hv
  have hunion : X ∪ (classC1 G X ∪ classC2 G X ∪ classC3 G X) = Finset.univ := by
    ext v
    simp only [Finset.mem_union, mem_classC1_iff, mem_classC2_iff, mem_classC3_iff,
      Finset.mem_univ, iff_true]
    by_cases hv : v ∈ X
    · exact Or.inl hv
    · right
      rcases lt_or_ge (xNbr G X v).card 2 with hlt | hge
      · exact Or.inl (Or.inl ⟨hv, by omega⟩)
      · rcases eq_or_lt_of_le hge with heq | hgt
        · exact Or.inl (Or.inr ⟨hv, heq.symm⟩)
        · exact Or.inr ⟨hv, by omega⟩
  have hcard : Fintype.card V = (X ∪ (classC1 G X ∪ classC2 G X ∪ classC3 G X)).card := by
    rw [hunion, Finset.card_univ]
  rw [hcard, Finset.card_union_of_disjoint hX,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.card_union_of_disjoint h12]
  omega

/-- The family of key pairs $Y \subseteq X$ with $|Y| = 2$ and $\mathcal{C}_Y \neq \varnothing$. -/
def twoClassKeys (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset (Finset V) :=
  (openNeighborTraces G X).filter (fun Y ↦ Y.card = 2)

/-- Explicit unfolding of `twoClassKeys`. -/
theorem twoClassKeys_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    twoClassKeys G X = (openNeighborTraces G X).filter (fun Y ↦ Y.card = 2) := by rfl

/-- Membership characterization of `twoClassKeys`. -/
@[simp, grind =]
theorem mem_twoClassKeys_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} :
    Y ∈ twoClassKeys G X ↔ Y ⊆ X ∧ Y.card = 2 ∧ (projClass G X Y).Nonempty := by
  simp only [twoClassKeys, Finset.mem_filter, mem_openNeighborTraces_iff]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hcard⟩
    refine ⟨Finset.filter_subset _ _, hcard, v, ?_⟩
    rw [mem_projClass_iff]
    exact ⟨hv, rfl⟩
  · rintro ⟨_, hcard, v, hv⟩
    rw [mem_projClass_iff] at hv
    exact ⟨⟨v, hv.1, hv.2⟩, hcard⟩

/-- The family of key sets $Y \subseteq X$ with $|Y| \ge 3$ and $\mathcal{C}_Y \neq \varnothing$. -/
def geThreeClassKeys (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Finset (Finset V) :=
  (openNeighborTraces G X).filter (fun Y ↦ 3 ≤ Y.card)

/-- Explicit unfolding of `geThreeClassKeys`. -/
theorem geThreeClassKeys_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    geThreeClassKeys G X = (openNeighborTraces G X).filter (fun Y ↦ 3 ≤ Y.card) := by rfl

/-- Membership characterization of `geThreeClassKeys`. -/
@[simp, grind =]
theorem mem_geThreeClassKeys_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} :
    Y ∈ geThreeClassKeys G X ↔ Y ⊆ X ∧ 3 ≤ Y.card ∧ (projClass G X Y).Nonempty := by
  simp only [geThreeClassKeys, Finset.mem_filter, mem_openNeighborTraces_iff]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, hcard⟩
    refine ⟨Finset.filter_subset _ _, hcard, v, ?_⟩
    rw [mem_projClass_iff]
    exact ⟨hv, rfl⟩
  · rintro ⟨_, hcard, v, hv⟩
    rw [mem_projClass_iff] at hv
    exact ⟨⟨v, hv.1, hv.2⟩, hcard⟩

/-- The number $N_2(G)$ of nonempty $2$-classes. -/
def numTwoClasses (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ :=
  (twoClassKeys G X).card

/-- Explicit unfolding of `numTwoClasses`. -/
theorem numTwoClasses_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    numTwoClasses G X = (twoClassKeys G X).card := by rfl

/-- The number $N_3(G)$ of nonempty projection classes of degree at least $3$ into $X$. -/
def numGeThreeClasses (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : ℕ :=
  (geThreeClassKeys G X).card

/-- Explicit unfolding of `numGeThreeClasses`. -/
theorem numGeThreeClasses_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    numGeThreeClasses G X = (geThreeClassKeys G X).card := by rfl

/-- Exact bridge between $N_2(G) + N_3(G)$ and `PaperLib.SimpleGraph.openNeighborTracesGeTwo`. -/
theorem numTwoClasses_add_numGeThreeClasses (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    numTwoClasses G X + numGeThreeClasses G X = (openNeighborTracesGeTwo G X).card := by
  have hdisj : Disjoint (twoClassKeys G X) (geThreeClassKeys G X) := by
    rw [Finset.disjoint_left]
    intro Y h1 h2
    rw [mem_twoClassKeys_iff] at h1
    rw [mem_geThreeClassKeys_iff] at h2
    omega
  have hunion : twoClassKeys G X ∪ geThreeClassKeys G X = openNeighborTracesGeTwo G X := by
    ext Y
    simp only [Finset.mem_union, twoClassKeys, geThreeClassKeys, Finset.mem_filter,
      mem_openNeighborTracesGeTwo_iff]
    constructor
    · rintro (⟨h, hc⟩ | ⟨h, hc⟩)
      · exact ⟨mem_openNeighborTraces_iff.mp h, by omega⟩
      · exact ⟨mem_openNeighborTraces_iff.mp h, by omega⟩
    · rintro ⟨h, hc⟩
      have htr : Y ∈ openNeighborTraces G X := mem_openNeighborTraces_iff.mpr h
      by_cases h2 : Y.card = 2
      · exact Or.inl ⟨htr, h2⟩
      · exact Or.inr ⟨htr, by omega⟩
  rw [numTwoClasses_def, numGeThreeClasses_def, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Decomposition of $\mathcal{C}_2$ as the disjoint union of all nonempty $2$-classes. -/
theorem classC2_eq_biUnion (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    classC2 G X = (twoClassKeys G X).biUnion (projClass G X) := by
  ext v
  simp only [mem_classC2_iff, Finset.mem_biUnion, mem_twoClassKeys_iff, mem_projClass_iff]
  constructor
  · rintro ⟨hv, hc⟩
    exact ⟨xNbr G X v, ⟨xNbr_subset G X v, hc, v, by rw [mem_projClass_iff]; exact ⟨hv, rfl⟩⟩,
      hv, rfl⟩
  · rintro ⟨Y, ⟨_, hc, _⟩, hv, rfl⟩
    exact ⟨hv, hc⟩

/-- Cardinality of $\mathcal{C}_2$ as the sum of cardinalities of nonempty $2$-classes. -/
theorem card_classC2_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (classC2 G X).card = ∑ Y ∈ twoClassKeys G X, (projClass G X Y).card := by
  rw [classC2_eq_biUnion, Finset.card_biUnion]
  intro Y₁ _ Y₂ _ hne
  exact disjoint_projClass hne

/-- Decomposition of $\mathcal{C}_3$ as the disjoint union of all nonempty $\ge 3$-classes. -/
theorem classC3_eq_biUnion (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    classC3 G X = (geThreeClassKeys G X).biUnion (projClass G X) := by
  ext v
  simp only [mem_classC3_iff, Finset.mem_biUnion, mem_geThreeClassKeys_iff, mem_projClass_iff]
  constructor
  · rintro ⟨hv, hc⟩
    exact ⟨xNbr G X v, ⟨xNbr_subset G X v, hc, v, by rw [mem_projClass_iff]; exact ⟨hv, rfl⟩⟩,
      hv, rfl⟩
  · rintro ⟨Y, ⟨_, hc, _⟩, hv, rfl⟩
    exact ⟨hv, hc⟩

/-- Cardinality of $\mathcal{C}_3$ as the sum of cardinalities of nonempty $\ge 3$-classes. -/
theorem card_classC3_eq_sum (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (classC3 G X).card = ∑ Y ∈ geThreeClassKeys G X, (projClass G X Y).card := by
  rw [classC3_eq_biUnion, Finset.card_biUnion]
  intro Y₁ _ Y₂ _ hne
  exact disjoint_projClass hne

end ProjectionClasses

section UnlockingAndKernels

variable {V : Type*}

/-- A $2$-class with key pair `Y` is *unlocked* in an independent set `J` if `|J ∩ Y| ≤ 1`. -/
def IsUnlocked [DecidableEq V] (J Y : Finset V) : Prop := (J ∩ Y).card ≤ 1

/-- Explicit unfolding of `IsUnlocked`. -/
theorem isUnlocked_def [DecidableEq V] (J Y : Finset V) :
    IsUnlocked J Y = ((J ∩ Y).card ≤ 1) := by rfl

/-- Characterization of `IsUnlocked`. -/
@[simp, grind =]
theorem isUnlocked_iff [DecidableEq V] {J Y : Finset V} :
    IsUnlocked J Y ↔ (J ∩ Y).card ≤ 1 := by rfl

/-- A $2$-class with key pair `Y` is *locked* in `J` if `Y ⊆ J`. -/
def IsLocked (J Y : Finset V) : Prop := Y ⊆ J

/-- Explicit unfolding of `IsLocked`. -/
theorem isLocked_def (J Y : Finset V) : IsLocked J Y = (Y ⊆ J) := by rfl

/-- Characterization of `IsLocked`. -/
@[simp, grind =]
theorem isLocked_iff {J Y : Finset V} : IsLocked J Y ↔ Y ⊆ J := by rfl

/-- For a key pair `Y` of cardinality `2`, `IsUnlocked J Y ↔ ¬ IsLocked J Y`. -/
theorem isUnlocked_iff_not_isLocked [DecidableEq V] {J Y : Finset V} (hY : Y.card = 2) :
    IsUnlocked J Y ↔ ¬ IsLocked J Y := by
  rw [isUnlocked_iff, isLocked_iff]
  constructor
  · intro h hsub
    have heq : J ∩ Y = Y := Finset.inter_eq_right.mpr hsub
    rw [heq, hY] at h
    omega
  · intro hnsub
    have hlt : (J ∩ Y).card < Y.card := by
      refine Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩)
      intro heq
      exact hnsub (heq ▸ Finset.inter_subset_left)
    omega

/-- From `I₀` in `G`, we can unlock the $2$-class with key pair `Y`. -/
def CanUnlock [DecidableEq V] (G : SimpleGraph V) (I₀ Y : Finset V) : Prop :=
  ∃ J : Finset V, TokenJumpReachable G I₀ J ∧ IsUnlocked J Y

/-- Explicit unfolding of `CanUnlock`. -/
theorem canUnlock_def [DecidableEq V] (G : SimpleGraph V) (I₀ Y : Finset V) :
    CanUnlock G I₀ Y = ∃ J : Finset V, TokenJumpReachable G I₀ J ∧ IsUnlocked J Y := by rfl

/-- Characterization of `CanUnlock`. -/
@[grind =]
theorem canUnlock_iff [DecidableEq V] {G : SimpleGraph V} {I₀ Y : Finset V} :
    CanUnlock G I₀ Y ↔ ∃ J : Finset V, TokenJumpReachable G I₀ J ∧ IsUnlocked J Y := by rfl

/-- Two vertex subsets `A` and `B` are *anticomplete* in `G` if they are disjoint and no edge of
`G` has one endpoint in `A` and the other in `B`. -/
def IsAnticomplete (G : SimpleGraph V) (A B : Finset V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- Explicit unfolding of `IsAnticomplete`. -/
theorem isAnticomplete_def (G : SimpleGraph V) (A B : Finset V) :
    IsAnticomplete G A B = (Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) := by rfl

/-- Characterization of `IsAnticomplete`. -/
@[grind =]
theorem isAnticomplete_iff {G : SimpleGraph V} {A B : Finset V} :
    IsAnticomplete G A B ↔ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by rfl

/-- Symmetry of `IsAnticomplete`. -/
theorem IsAnticomplete.symm {G : SimpleGraph V} {A B : Finset V} (h : IsAnticomplete G A B) :
    IsAnticomplete G B A :=
  ⟨h.1.symm, fun b hb a ha hadj ↦ h.2 a ha b hb hadj.symm⟩

/-- Monotonicity of `IsAnticomplete` under passing to subsets. -/
theorem IsAnticomplete.mono {G : SimpleGraph V} {A A' B B' : Finset V}
    (h : IsAnticomplete G A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : IsAnticomplete G A' B' :=
  ⟨h.1.mono hA hB, fun a ha b hb ↦ h.2 a (hA ha) b (hB hb)⟩

/-- A vertex subset `S ⊆ V` specifies an equivalent induced-subgraph kernel for
$\mathrm{ISR\text{-}TJ}(G, I_s, I_t)$ when `I_s ⊆ S`, `I_t ⊆ S`, and reachability in `G` is
equivalent to reachability staying inside `S`. -/
def IsInducedKernel (G : SimpleGraph V) (I_s I_t S : Finset V) : Prop :=
  I_s ⊆ S ∧ I_t ⊆ S ∧
    (TokenJumpReachable G I_s I_t ↔ TokenJumpReachableWithin G (S : Set V) I_s I_t)

/-- Explicit unfolding of `IsInducedKernel`. -/
theorem isInducedKernel_def (G : SimpleGraph V) (I_s I_t S : Finset V) :
    IsInducedKernel G I_s I_t S =
      (I_s ⊆ S ∧ I_t ⊆ S ∧
        (TokenJumpReachable G I_s I_t ↔ TokenJumpReachableWithin G (S : Set V) I_s I_t)) := by
  rfl

/-- Characterization of `IsInducedKernel`. -/
@[grind =]
theorem isInducedKernel_iff {G : SimpleGraph V} {I_s I_t S : Finset V} :
    IsInducedKernel G I_s I_t S ↔
      I_s ⊆ S ∧ I_t ⊆ S ∧
        (TokenJumpReachable G I_s I_t ↔ TokenJumpReachableWithin G (S : Set V) I_s I_t) := by
  rfl

end UnlockingAndKernels

end Papers.arxiv_2506_03319
