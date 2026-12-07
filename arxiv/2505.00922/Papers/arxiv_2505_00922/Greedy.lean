module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Tony Huynh, Arnaud Patey,
Fariba Ranjbar, "Cluster deletion in cographs, permutation graphs, and graphs with bounded
clique number" ("Cluster deletion and clique partitioning in graphs with bounded clique
number"), arXiv:2505.00922 (v2), https://arxiv.org/abs/2505.00922.
Original paper copyright (c) 2025 the author(s) (\Copyright{Unknown}), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00922.Restriction
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueCovering.GreedyPartition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Greedy Clique Partitioning and Cograph Vertex-Partition Structure

Formalization of Algorithm 1 (`Greedy`), its bridge to the canonical ordered greedy clique
partition predicate `SimpleGraph.IsGreedyCliquePartition`, its `2`-approximation guarantees for
both `Clique Partition` and `Cluster Deletion` on general finite graphs, and the disjoint-union
or join vertex-partition characterization of finite cographs from Galesi, Huynh, Patey, and
Ranjbar (`arXiv:2505.00922v2`, Section 3, Section 4, and Appendix A). All results are proved
under standard Lean axioms.

## Main declarations

* `IsGreedyPartition`, `isGreedyPartition_iff_of_nonempty`, `exists_isGreedyPartition`:
  inductive specification and existence of Algorithm 1 (`Greedy`) clique partitions using
  `SimpleGraph.IsMaximumClique` (in `namespace Papers.arxiv_2505_00922`).
* `toCliquePartition`, `toCliquePartition_parts`, `isGreedyPartition_toCliquePartition`,
  `isGreedyPartition_iff_exists_isGreedyCliquePartition`:
  exact equivalence between `IsGreedyPartition` and canonical
  `SimpleGraph.IsGreedyCliquePartition`.
* `CliquePartition.edgeCount_le_two_mul_of_isGreedyPartition`,
  `optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyPartition`,
  `exists_isGreedyPartition_optCliquePartitionEdges_le_two_mul`,
  `optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyCliquePartition`:
  Theorem 3.1 (`2`-approximation of `Greedy` for `Clique Partition`).
* `CliquePartition.deletedEdgeCount_le_two_mul_of_isGreedyPartition`,
  `deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyPartition`,
  `exists_isGreedyPartition_deletedEdgeCount_le_two_mul`,
  `deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyCliquePartition`:
  Theorem 3.2 (`2`-approximation of `Greedy` for `Cluster Deletion`).
* `IsDisjointUnionPartition`, `IsJoinPartition`,
  `exists_isDisjointUnionPartition_or_isJoinPartition`:
  Lemma 4.1 (disjoint-union or join vertex partition for finite cographs with at least two
  vertices, derived from `SimpleGraph.IsCograph.not_connected_or_not_connected_compl`).

## Source correspondence

* Section 3 (Algorithm 1 `Greedy`, Theorem 3.1, Theorem 3.2) & Appendix A:
  `IsGreedyPartition`, `toCliquePartition`, `isGreedyPartition_iff_exists_isGreedyCliquePartition`,
  `CliquePartition.edgeCount_le_two_mul_of_isGreedyPartition`,
  `optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyPartition`,
  `optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyCliquePartition`,
  `CliquePartition.deletedEdgeCount_le_two_mul_of_isGreedyPartition`,
  `deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyPartition`,
  `deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyCliquePartition`.
* Section 4 (Lemma 4.1):
  `IsDisjointUnionPartition`, `IsJoinPartition`,
  `exists_isDisjointUnionPartition_or_isJoinPartition`.

## Formalization Notes

None in this module.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (IsGreedyCliquePartition)
end SimpleGraph

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

universe u

/-! ### Algorithm 1 (`Greedy`) and Canonical PaperLib Bridge -/

section GreedyAlgorithm

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Inductive predicate characterizing the clique partitions of `G` that can be output by a run of
the greedy maximum-clique extraction algorithm: at each step on a nonempty finite graph, a maximum
clique `X` is selected and the algorithm recurses on `G - X`. -/
inductive IsGreedyPartition :
    {W : Type u} → [Fintype W] → [DecidableEq W] →
      (G : SimpleGraph W) → CliquePartition G → Prop
  | empty {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      [IsEmpty W] (P : CliquePartition G) :
      IsGreedyPartition G P
  | cons {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
      [Nonempty W] {X : Finset W} (hX : G.IsMaximumClique X)
      {P' : CliquePartition (G.induce {v : W | v ∉ X})}
      (hP' : IsGreedyPartition (G.induce {v : W | v ∉ X}) P') :
      IsGreedyPartition G
        (CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX) P')

/-- Unfolding characterization of `IsGreedyPartition` on a nonempty finite vertex type. -/
theorem isGreedyPartition_iff_of_nonempty [Nonempty V] (G : SimpleGraph V)
    (P : CliquePartition G) :
    IsGreedyPartition G P ↔
      ∃ (X : Finset V) (hX : G.IsMaximumClique X)
        (P' : CliquePartition (G.induce {v : V | v ∉ X})),
        IsGreedyPartition (G.induce {v : V | v ∉ X}) P' ∧
          P = CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX) P' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | empty => exact (not_isEmpty_of_nonempty V ‹_›).elim
    | cons hX hP' => exact ⟨_, hX, _, hP', rfl⟩
  · rintro ⟨X, hX, P', hP', rfl⟩
    exact .cons hX hP'

/-- Every finite simple graph admits a greedy clique partition. -/
theorem exists_isGreedyPartition (G : SimpleGraph V) :
    ∃ P : CliquePartition G, IsGreedyPartition G P := by
  suffices ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W = n → ∃ P : CliquePartition H, IsGreedyPartition H P by
    exact this (Fintype.card V) G rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H hcard
    by_cases hne : Nonempty W
    · obtain ⟨X, hX⟩ := exists_isMaximumClique H
      obtain ⟨v₀, hv₀⟩ := nonempty_of_isMaximumClique hX
      have hlt : Fintype.card {v : W | v ∉ X} < n := by
        rw [← hcard]
        refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (b := v₀) ?_
        rintro ⟨⟨v, hv⟩, hEq⟩
        dsimp at hEq
        exact hv (hEq ▸ hv₀)
      obtain ⟨P', hP'⟩ := ih (Fintype.card {v : W | v ∉ X}) hlt (H.induce {v : W | v ∉ X}) rfl
      exact ⟨CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX) P', .cons hX hP'⟩
    · rw [not_nonempty_iff] at hne
      exact ⟨CliquePartition.singletons H, .empty H _⟩

/-- Convert an ordered greedy clique partition `L` satisfying `SimpleGraph.IsGreedyCliquePartition`
into a `CliquePartition G` with part set `L.toFinset`. -/
def toCliquePartition {G : SimpleGraph V} {L : List (Finset V)}
    (hL : G.IsGreedyCliquePartition L) : CliquePartition G where
  parts := L.toFinset
  nonempty X hX := hL.nonempty_mem X (List.mem_toFinset.mp hX)
  pairwiseDisjoint := by
    intro X hX Y hY hne
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hX)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hY)
    exact hL.disjoint_getElem (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h ↦ hne (by cases h; rfl))
  biUnion_eq_univ := by
    ext v
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    obtain ⟨A, hAL, hvA⟩ := hL.mem_exists v
    exact ⟨A, List.mem_toFinset.mpr hAL, hvA⟩
  isClique X hX := hL.isClique_mem X (List.mem_toFinset.mp hX)

/-- The parts of `toCliquePartition hL` are precisely `L.toFinset`. -/
@[simp]
theorem toCliquePartition_parts {G : SimpleGraph V} {L : List (Finset V)}
    (hL : G.IsGreedyCliquePartition L) :
    (toCliquePartition hL).parts = L.toFinset := by
  rfl

private lemma isGreedyCliquePartition_tail_induce {W : Type u} [DecidableEq W]
    {G : SimpleGraph W} {X : Finset W} {tail : List (Finset W)}
    (hL : G.IsGreedyCliquePartition (X :: tail)) :
    (G.induce {v : W | v ∉ X}).IsGreedyCliquePartition
      (tail.map (fun A ↦ A.subtype (· ∉ X))) := by
  have hXdisj : ∀ A ∈ tail, Disjoint X A := (List.pairwise_cons.mp hL.pairwise_disjoint).1
  have htail_disj : tail.Pairwise Disjoint := (List.pairwise_cons.mp hL.pairwise_disjoint).2
  have hmap_back : ∀ A ∈ tail, (A.subtype (· ∉ X)).map (Embedding.subtype _) = A := fun A hA ↦
    Finset.subtype_map_of_mem fun v hv hX ↦ Finset.disjoint_left.mp (hXdisj A hA) hX hv
  have hcard_eq : ∀ A ∈ tail, (A.subtype (· ∉ X)).card = A.card := fun A hA ↦ by
    conv_rhs => rw [← hmap_back A hA, Finset.card_map]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hZ
    obtain ⟨v, hv⟩ := hL.nonempty_mem A (List.mem_cons_of_mem X hA)
    have hvX : v ∉ X := fun hmem ↦ Finset.disjoint_left.mp (hXdisj A hA) hmem hv
    exact ⟨⟨v, hvX⟩, Finset.mem_subtype.mpr hv⟩
  · intro Z hZ
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hZ
    intro ⟨u, hu⟩ huZ ⟨v, hv⟩ hvZ hne
    rw [Finset.mem_coe, Finset.mem_subtype] at huZ hvZ
    exact hL.isClique_mem A (List.mem_cons_of_mem X hA) huZ hvZ (fun h ↦ hne (Subtype.ext h))
  · refine List.pairwise_map.mpr (htail_disj.imp fun {A B} hAB ↦ ?_)
    refine Finset.disjoint_left.mpr fun ⟨v, hv⟩ hvA hvB ↦ ?_
    exact Finset.disjoint_left.mp hAB (Finset.mem_subtype.mp hvA) (Finset.mem_subtype.mp hvB)
  · intro ⟨v, hv⟩
    obtain ⟨A, hAL, hvA⟩ := hL.mem_exists v
    rcases List.mem_cons.mp hAL with rfl | hAtail
    · exact (hv hvA).elim
    · exact ⟨A.subtype (· ∉ X), List.mem_map.mpr ⟨A, hAtail, rfl⟩, Finset.mem_subtype.mpr hvA⟩
  · intro i C' hdisjC' hC'
    let C : Finset W := C'.map (Embedding.subtype _)
    have hC_clique : G.IsClique (C : Set W) := by
      rw [Finset.coe_map]
      exact isClique_induce_iff.mp hC'
    have hC_disjX : Disjoint C X :=
      Finset.disjoint_left.mpr fun v hvC hvX ↦ Finset.property_of_mem_map_subtype C' hvC hvX
    have hi_lt : i.1 < tail.length := by simpa using i.isLt
    let i' : Fin (X :: tail).length := ⟨i.1 + 1, Nat.succ_lt_succ hi_lt⟩
    have hC_step : ∀ j : Fin (X :: tail).length, j < i' → Disjoint C (X :: tail)[j] := by
      rintro ⟨_ | k, hjlt⟩ hj
      · exact hC_disjX
      · have hk_lt : k < tail.length := Nat.lt_of_succ_lt_succ hjlt
        let j' : Fin (tail.map (fun A ↦ A.subtype (· ∉ X))).length :=
          ⟨k, by simpa using hk_lt⟩
        have hj'_lt : j' < i := by
          change k < i.1
          have : k + 1 < i.1 + 1 := hj
          omega
        have hdj' := hdisjC' j' hj'_lt
        refine Finset.disjoint_left.mpr fun v hvC hvk ↦ ?_
        obtain ⟨⟨w, hw⟩, hwC', rfl⟩ := Finset.mem_map.mp hvC
        have hmem_sub : (⟨w, hw⟩ : {v : W | v ∉ X}) ∈
            (tail.map (fun A ↦ A.subtype (· ∉ X)))[j'] := by
          simp only [j', Fin.getElem_fin, List.getElem_map, Finset.mem_subtype]
          exact hvk
        exact Finset.disjoint_left.mp hdj' hwC' hmem_sub
    have hle := hL.maximal_step i' C hC_step hC_clique
    have hC_card : C.card = C'.card := Finset.card_map _
    have hget_i : (tail.map (fun A ↦ A.subtype (· ∉ X)))[i] =
        (tail[i.1]'hi_lt).subtype (· ∉ X) := by
      simp
    rw [hget_i, hcard_eq _ (List.getElem_mem hi_lt), ← hC_card]
    simpa [i'] using hle

/-- Every canonical ordered greedy clique partition `L` induces an `IsGreedyPartition` via
`toCliquePartition`. -/
theorem isGreedyPartition_toCliquePartition {G : SimpleGraph V} {L : List (Finset V)}
    (hL : G.IsGreedyCliquePartition L) :
    IsGreedyPartition G (toCliquePartition hL) := by
  suffices ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
      {L : List (Finset W)}, L.length = n → (hL : H.IsGreedyCliquePartition L) →
      IsGreedyPartition H (toCliquePartition hL) by
    exact this L.length rfl hL
  intro n
  induction n with
  | zero =>
    intro W _ _ H L hlen hL
    cases L with
    | nil =>
      have : IsEmpty W := PaperLib.SimpleGraph.isGreedyCliquePartition_nil_iff.mp hL
      exact .empty H (toCliquePartition hL)
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro W _ _ H L hlen hL
    cases L with
    | nil => simp at hlen
    | cons X tail =>
      have hXne : X.Nonempty := hL.nonempty_mem X (List.mem_cons_self ..)
      have : Nonempty W := ⟨hXne.choose⟩
      have hX : H.IsMaximumClique X :=
        ⟨hL.isClique_mem X (List.mem_cons_self ..), fun C hC ↦ hL.card_le_head (by simp) hC⟩
      have htail : (H.induce {v : W | v ∉ X}).IsGreedyCliquePartition
          (tail.map (fun A ↦ A.subtype (· ∉ X))) :=
        isGreedyCliquePartition_tail_induce hL
      have htail_len : (tail.map (fun A ↦ A.subtype (· ∉ X))).length = n := by
        simpa using hlen
      have hP' : IsGreedyPartition (H.induce {v : W | v ∉ X}) (toCliquePartition htail) :=
        ih htail_len htail
      have hXdisj : ∀ A ∈ tail, Disjoint X A := (List.pairwise_cons.mp hL.pairwise_disjoint).1
      have hmap_back : ∀ A ∈ tail, (A.subtype (· ∉ X)).map (Embedding.subtype _) = A :=
        fun A hA ↦
          Finset.subtype_map_of_mem fun v hv hmem ↦ Finset.disjoint_left.mp (hXdisj A hA) hmem hv
      have hEq : toCliquePartition hL =
          CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX)
            (toCliquePartition htail) := by
        ext Y
        rw [toCliquePartition_parts, CliquePartition.mem_cons_parts_iff,
          List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        refine or_congr_right ⟨fun hY ↦ ?_, ?_⟩
        · exact ⟨Y.subtype (· ∉ X), by simp [List.mem_map.mpr ⟨Y, hY, rfl⟩], hmap_back Y hY⟩
        · rintro ⟨Z, hZ, rfl⟩
          rw [toCliquePartition_parts, List.mem_toFinset] at hZ
          obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hZ
          convert hA using 1
          exact hmap_back A hA
      rw [hEq]
      exact .cons hX hP'

private lemma isGreedyCliquePartition_cons_of_induce {W : Type u} [Finite W]
    {G : SimpleGraph W} [Nonempty W] {X : Finset W} (hX : G.IsMaximumClique X)
    {L' : List (Finset {v : W | v ∉ X})}
    (hL' : (G.induce {v : W | v ∉ X}).IsGreedyCliquePartition L') :
    G.IsGreedyCliquePartition (X :: L'.map (Finset.map (Embedding.subtype _))) := by
  classical
  let L := X :: L'.map (Finset.map (Embedding.subtype _))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hAtail
    · exact nonempty_of_isMaximumClique hX
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hAtail
      exact (hL'.nonempty_mem Z hZ).map
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hAtail
    · exact hX.isClique
    · obtain ⟨Z, hZ, rfl⟩ := List.mem_map.mp hAtail
      rw [Finset.coe_map]
      exact isClique_induce_iff.mp (hL'.isClique_mem Z hZ)
  · refine List.pairwise_cons.mpr ⟨fun A hA ↦ ?_, ?_⟩
    · obtain ⟨Z, _, rfl⟩ := List.mem_map.mp hA
      exact Finset.disjoint_left.mpr fun v hvX hvZ ↦ Finset.property_of_mem_map_subtype Z hvZ hvX
    · exact List.pairwise_map.mpr (hL'.pairwise_disjoint.imp fun h ↦ (Finset.disjoint_map _).mpr h)
  · intro v
    by_cases hv : v ∈ X
    · exact ⟨X, List.mem_cons_self .., hv⟩
    · obtain ⟨Z, hZL', hvZ⟩ := hL'.mem_exists ⟨v, hv⟩
      exact ⟨Z.map (Embedding.subtype _),
        List.mem_cons_of_mem X (List.mem_map.mpr ⟨Z, hZL', rfl⟩),
        Finset.mem_map.mpr ⟨⟨v, hv⟩, hvZ, rfl⟩⟩
  · intro i C hdisj hC
    rcases i with ⟨_ | k, hilt⟩
    · exact hX.maximum C hC
    · have hk_lt : k < L'.length :=
        Nat.lt_of_succ_lt_succ (by simpa only [L, List.length_cons, List.length_map] using hilt)
      have hdisjX : Disjoint C X := by
        simpa using hdisj ⟨0, Nat.zero_lt_succ _⟩ (Nat.zero_lt_succ k)
      let C' : Finset {v : W | v ∉ X} := C.subtype (· ∉ X)
      have hC'_card : C'.card = C.card := by
        conv_rhs =>
          rw [← Finset.subtype_map_of_mem (s := C) (p := (· ∉ X))
            (fun v hv hmem ↦ Finset.disjoint_left.mp hdisjX hv hmem), Finset.card_map]
      have hC'_clique : (G.induce {v : W | v ∉ X}).IsClique (C' : Set {v : W | v ∉ X}) := by
        intro ⟨u, hu⟩ huC ⟨v, hv⟩ hvC hne
        rw [Finset.mem_coe, Finset.mem_subtype] at huC hvC
        exact hC huC hvC (fun h ↦ hne (Subtype.ext h))
      have hC'_disj : ∀ j : Fin L'.length, j < ⟨k, hk_lt⟩ → Disjoint C' L'[j] := by
        intro j hj
        let j' : Fin L.length := ⟨j.1 + 1, by
          simp only [L, List.length_cons, List.length_map]
          exact Nat.succ_lt_succ j.isLt⟩
        have hdj := hdisj j' (Nat.succ_lt_succ hj)
        refine Finset.disjoint_left.mpr fun ⟨v, hv⟩ hvC' hvLj ↦ ?_
        have hvL : v ∈ L[j'] := by
          change v ∈ (L'.map (Finset.map (Embedding.subtype _)))[j.1]
          rw [List.getElem_map]
          exact Finset.mem_map.mpr ⟨⟨v, hv⟩, hvLj, rfl⟩
        exact Finset.disjoint_left.mp hdj (Finset.mem_subtype.mp hvC') hvL
      have hle := hL'.maximal_step ⟨k, hk_lt⟩ C' hC'_disj hC'_clique
      have hget : L[(⟨k + 1, hilt⟩ : Fin L.length)] =
          (L'[k]'hk_lt).map (Embedding.subtype _) := by
        simp [L]
      rw [hget, Finset.card_map, ← hC'_card]
      exact hle

/-- A clique partition `P` of `G` satisfies `IsGreedyPartition G P` if and only if its parts
coincide with `L.toFinset` for some canonical ordered greedy clique partition `L` satisfying
`SimpleGraph.IsGreedyCliquePartition`. -/
theorem isGreedyPartition_iff_exists_isGreedyCliquePartition {G : SimpleGraph V}
    (P : CliquePartition G) :
    IsGreedyPartition G P ↔
      ∃ L : List (Finset V), G.IsGreedyCliquePartition L ∧ P.parts = L.toFinset := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · induction hP with
    | empty G P =>
      refine ⟨[], PaperLib.SimpleGraph.isGreedyCliquePartition_nil_iff.mpr ‹_›, ?_⟩
      ext X
      simp only [List.toFinset_nil, Finset.notMem_empty, iff_false]
      intro hX
      obtain ⟨v, _⟩ := P.nonempty hX
      exact IsEmpty.false v
    | @cons W _ _ G _ X hX P' _ ih =>
      obtain ⟨L', hL', hP'parts⟩ := ih
      refine ⟨X :: L'.map (Finset.map (Embedding.subtype _)),
        isGreedyCliquePartition_cons_of_induce hX hL', ?_⟩
      ext Y
      rw [CliquePartition.mem_cons_parts_iff, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset, List.mem_map]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨Z, hZ, rfl⟩
        rw [hP'parts, List.mem_toFinset] at hZ
        exact ⟨Z, hZ, rfl⟩
      · rintro ⟨Z, hZ, rfl⟩
        exact ⟨Z, by rw [hP'parts, List.mem_toFinset]; exact hZ, rfl⟩
  · rintro ⟨L, hL, hparts⟩
    have hEq : P = toCliquePartition hL := CliquePartition.ext hparts
    rw [hEq]
    exact isGreedyPartition_toCliquePartition hL

end GreedyAlgorithm

/-! ### 2-Approximation Guarantees for `Greedy` (Theorems 3.1 and 3.2) -/

section GreedyApproximation

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma mul_add_two_mul_choose_two_le {a b k : ℕ} (h : a + b ≤ k) :
    a * b + 2 * a.choose 2 ≤ a * (k - 1) := by
  rw [two_mul_choose_two]
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left a (by omega)

/-- Any greedy clique partition `P` of a finite simple graph `G` has at least half as many internal
edges as any clique partition `Q` of `G` (`Q.edgeCount ≤ 2 * P.edgeCount`). -/
theorem CliquePartition.edgeCount_le_two_mul_of_isGreedyPartition {G : SimpleGraph V}
    {P : CliquePartition G} (hP : IsGreedyPartition G P) (Q : CliquePartition G) :
    Q.edgeCount ≤ 2 * P.edgeCount := by
  induction hP with
  | empty H P =>
    have h0 : Q.edgeCount = 0 := by
      rw [CliquePartition.edgeCount_def]
      refine Finset.sum_eq_zero fun Y hY ↦ ?_
      obtain ⟨v, _⟩ := Q.nonempty hY
      exact (IsEmpty.false v).elim
    omega
  | @cons W _ _ H _ X hX P' _ ih =>
    rw [CliquePartition.edgeCount_cons, Nat.mul_add, two_mul_choose_two]
    have hQ := Q.edgeCount_eq_edgeCount_induceCompl_add X
    have hih := ih (Q.induceCompl X)
    have hsum_inter :
        (∑ Y ∈ Q.parts, (Y ∩ X).card) * (X.card - 1) = X.card * (X.card - 1) := by
      rw [Q.sum_card_inter X]
    have hsum : (∑ Y ∈ Q.parts, (Y ∩ X).card.choose 2) +
        (∑ Y ∈ Q.parts, (Y ∩ X).card * (Y \ X).card) ≤ X.card * (X.card - 1) := by
      rw [← hsum_inter, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun Y hY ↦ ?_
      have hle : (Y ∩ X).card + (Y \ X).card ≤ X.card := by
        rw [Finset.card_inter_add_card_sdiff]
        exact hX.maximum Y (Q.isClique hY)
      have hmul := mul_add_two_mul_choose_two_le hle
      omega
    omega

/-- Any greedy clique partition `P` of `G` is a `2`-approximation for `Clique Partition`:
`optCliquePartitionEdges G ≤ 2 * P.edgeCount`. -/
theorem optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyPartition
    {G : SimpleGraph V} {P : CliquePartition G} (hP : IsGreedyPartition G P) :
    optCliquePartitionEdges G ≤ 2 * P.edgeCount := by
  obtain ⟨Q, hQ⟩ := exists_isOptimal_cliquePartition G
  rw [← Q.isOptimal_iff.mp hQ]
  exact CliquePartition.edgeCount_le_two_mul_of_isGreedyPartition hP Q

/-- Every finite simple graph `G` admits a greedy clique partition `P` satisfying
`optCliquePartitionEdges G ≤ 2 * P.edgeCount`. -/
theorem exists_isGreedyPartition_optCliquePartitionEdges_le_two_mul (G : SimpleGraph V) :
    ∃ P : CliquePartition G,
      IsGreedyPartition G P ∧ optCliquePartitionEdges G ≤ 2 * P.edgeCount := by
  obtain ⟨P, hP⟩ := exists_isGreedyPartition G
  exact ⟨P, hP, optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyPartition hP⟩

/-- Direct `2`-approximation bound for `Clique Partition` stated on a canonical
`SimpleGraph.IsGreedyCliquePartition` list `L`. -/
theorem optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyCliquePartition
    {G : SimpleGraph V} {L : List (Finset V)} (hL : G.IsGreedyCliquePartition L) :
    optCliquePartitionEdges G ≤ 2 * (toCliquePartition hL).edgeCount :=
  optCliquePartitionEdges_le_two_mul_edgeCount_of_isGreedyPartition
    (isGreedyPartition_toCliquePartition hL)

/-- Any greedy clique partition `P` of a finite simple graph `G` deletes at most twice as many
edges as any clique partition `Q` of `G` (`P.deletedEdgeCount ≤ 2 * Q.deletedEdgeCount`). -/
theorem CliquePartition.deletedEdgeCount_le_two_mul_of_isGreedyPartition {G : SimpleGraph V}
    [DecidableRel G.Adj] {P : CliquePartition G} (hP : IsGreedyPartition G P)
    (Q : CliquePartition G) :
    P.deletedEdgeCount ≤ 2 * Q.deletedEdgeCount := by
  have haux : ∀ {W : Type u} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
      {P : CliquePartition H}, IsGreedyPartition H P → ∀ [DecidableRel H.Adj]
      (Q : CliquePartition H), P.deletedEdgeCount ≤ 2 * Q.deletedEdgeCount := by
    intro W _ _ H P hP
    induction hP with
    | empty H P =>
      intro _ Q
      have hcard : H.edgeFinset.card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _)
      rw [CliquePartition.deletedEdgeCount_def, hcard]
      omega
    | @cons W _ _ H _ X hX P' _ ih =>
      intro _ Q
      let Z := CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX) (Q.induceCompl X)
      rw [CliquePartition.deletedEdgeCount_cons]
      have hih : P'.deletedEdgeCount ≤ 2 * (Q.induceCompl X).deletedEdgeCount :=
        ih (Q.induceCompl X)
      have hZ : X.card.choose 2 + (Q.induceCompl X).edgeCount +
          (cutSize H X + (Q.induceCompl X).deletedEdgeCount) =
          Q.edgeCount + Q.deletedEdgeCount := by
        have h1 := Z.edgeCount_add_deletedEdgeCount
        have h2 := Q.edgeCount_add_deletedEdgeCount
        rw [CliquePartition.edgeCount_cons, CliquePartition.deletedEdgeCount_cons] at h1
        omega
      have hQ := Q.edgeCount_eq_edgeCount_induceCompl_add X
      have hcut := Q.sum_card_inter_mul_sdiff_le_cutSize X
      have hsum_inter :
          (∑ Y ∈ Q.parts, (Y ∩ X).card) * (X.card - 1) = X.card * (X.card - 1) := by
        rw [Q.sum_card_inter X]
      have hS : (∑ Y ∈ Q.parts, (Y ∩ X).card * (Y \ X).card) +
          2 * (∑ Y ∈ Q.parts, (Y ∩ X).card.choose 2) ≤ 2 * X.card.choose 2 := by
        rw [two_mul_choose_two, ← hsum_inter, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.sum_mul]
        refine Finset.sum_le_sum fun Y hY ↦ ?_
        have hle : (Y ∩ X).card + (Y \ X).card ≤ X.card := by
          rw [Finset.card_inter_add_card_sdiff]
          exact hX.maximum Y (Q.isClique hY)
        exact mul_add_two_mul_choose_two_le hle
      omega
  exact haux hP Q

/-- Any greedy clique partition `P` of `G` is a `2`-approximation for `Cluster Deletion`:
`P.deletedEdgeCount ≤ 2 * optClusterDeletionEdges G`. -/
theorem deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyPartition
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : CliquePartition G}
    (hP : IsGreedyPartition G P) :
    P.deletedEdgeCount ≤ 2 * optClusterDeletionEdges G := by
  obtain ⟨Q, hQ⟩ := exists_isOptimal_cliquePartition G
  rw [← Q.isOptimal_iff_deletedEdgeCount_eq.mp hQ]
  exact CliquePartition.deletedEdgeCount_le_two_mul_of_isGreedyPartition hP Q

/-- Every finite simple graph `G` admits a greedy clique partition `P` satisfying
`P.deletedEdgeCount ≤ 2 * optClusterDeletionEdges G`. -/
theorem exists_isGreedyPartition_deletedEdgeCount_le_two_mul (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ P : CliquePartition G,
      IsGreedyPartition G P ∧ P.deletedEdgeCount ≤ 2 * optClusterDeletionEdges G := by
  obtain ⟨P, hP⟩ := exists_isGreedyPartition G
  exact ⟨P, hP, deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyPartition hP⟩

/-- Direct `2`-approximation bound for `Cluster Deletion` stated on a canonical
`SimpleGraph.IsGreedyCliquePartition` list `L`. -/
theorem deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyCliquePartition
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (Finset V)}
    (hL : G.IsGreedyCliquePartition L) :
    (toCliquePartition hL).deletedEdgeCount ≤ 2 * optClusterDeletionEdges G :=
  deletedEdgeCount_le_two_mul_optClusterDeletionEdges_of_isGreedyPartition
    (isGreedyPartition_toCliquePartition hL)

end GreedyApproximation

/-! ### Cograph Disjoint-Union / Join Decomposition (Lemma 4.1) -/

section CographPartition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A pair `(A, B)` of finite vertex subsets is a *disjoint union partition* of `G` if `A` and `B`
are nonempty, disjoint, cover `V`, and there are no edges of `G` between `A` and `B`. -/
def IsDisjointUnionPartition (G : SimpleGraph V) (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
    ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v

/-- Definitional expansion of `IsDisjointUnionPartition`. -/
lemma isDisjointUnionPartition_def (G : SimpleGraph V) (A B : Finset V) :
    IsDisjointUnionPartition G A B =
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) := by
  rfl

/-- Logical characterization of `IsDisjointUnionPartition`. -/
@[simp, grind =]
theorem isDisjointUnionPartition_iff {A B : Finset V} :
    IsDisjointUnionPartition G A B ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
        ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  rfl

/-- A pair `(A, B)` of finite vertex subsets is a *join partition* of `G` if `A` and `B` are
nonempty, disjoint, cover `V`, and every vertex in `A` is adjacent to every vertex in `B`. -/
def IsJoinPartition (G : SimpleGraph V) (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
    ∀ u ∈ A, ∀ v ∈ B, G.Adj u v

/-- Definitional expansion of `IsJoinPartition`. -/
lemma isJoinPartition_def (G : SimpleGraph V) (A B : Finset V) :
    IsJoinPartition G A B =
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
        ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) := by
  rfl

/-- Logical characterization of `IsJoinPartition`. -/
@[simp, grind =]
theorem isJoinPartition_iff {A B : Finset V} :
    IsJoinPartition G A B ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
        ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := by
  rfl

/-- Symmetry of `IsDisjointUnionPartition`. -/
theorem IsDisjointUnionPartition.symm {A B : Finset V}
    (h : IsDisjointUnionPartition G A B) : IsDisjointUnionPartition G B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, Finset.union_comm B A ▸ h.2.2.2.1,
    fun u hu v hv hadj ↦ h.2.2.2.2 v hv u hu hadj.symm⟩

/-- Symmetry of `IsJoinPartition`. -/
theorem IsJoinPartition.symm {A B : Finset V}
    (h : IsJoinPartition G A B) : IsJoinPartition G B A :=
  ⟨h.2.1, h.1, h.2.2.1.symm, Finset.union_comm B A ▸ h.2.2.2.1,
    fun u hu v hv ↦ (h.2.2.2.2 v hv u hu).symm⟩

/-- A join partition of `G` is a disjoint union partition of `Gᶜ`. -/
theorem IsJoinPartition.isDisjointUnionPartition_compl {A B : Finset V}
    (h : IsJoinPartition G A B) : IsDisjointUnionPartition Gᶜ A B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun u hu v hv hadj ↦ hadj.2 (h.2.2.2.2 u hu v hv)⟩

/-- A disjoint union partition of `G` is a join partition of `Gᶜ`. -/
theorem IsDisjointUnionPartition.isJoinPartition_compl {A B : Finset V}
    (h : IsDisjointUnionPartition G A B) : IsJoinPartition Gᶜ A B :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun u hu v hv ↦
    ⟨fun heq ↦ Finset.disjoint_left.mp h.2.2.1 hu (heq ▸ hv), h.2.2.2.2 u hu v hv⟩⟩

private lemma exists_isDisjointUnionPartition_of_not_connected {H : SimpleGraph V}
    [Nonempty V] (hnc : ¬ H.Connected) :
    ∃ A B : Finset V, IsDisjointUnionPartition H A B := by
  classical
  have hnp : ¬ H.Preconnected := fun hp ↦ hnc ⟨hp⟩
  rw [Preconnected] at hnp
  push Not at hnp
  obtain ⟨u, v, huv⟩ := hnp
  let A : Finset V := Finset.univ.filter (fun w ↦ H.Reachable u w)
  refine ⟨A, Finset.univ \ A, ?_, ?_, disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ A), ?_⟩
  · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩⟩
  · exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun h ↦ huv (Finset.mem_filter.mp h).2⟩⟩
  · intro x hx y hy hxy
    have hux : H.Reachable u x := (Finset.mem_filter.mp hx).2
    have huy : H.Reachable u y := hux.trans hxy.reachable
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, huy⟩)

/-- Every finite cograph with at least two vertices admits a vertex partition `(A, B)` that is
either a disjoint union partition (no edges between `A` and `B`) or a join partition (all edges
present between `A` and `B`). -/
theorem exists_isDisjointUnionPartition_or_isJoinPartition {G : SimpleGraph V}
    (hG : G.IsCograph) (hcard : 2 ≤ Fintype.card V) :
    ∃ A B : Finset V, IsDisjointUnionPartition G A B ∨ IsJoinPartition G A B := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases hG.not_connected_or_not_connected_compl with hnc | hnc'
  · obtain ⟨A, B, hAB⟩ := exists_isDisjointUnionPartition_of_not_connected hnc
    exact ⟨A, B, Or.inl hAB⟩
  · obtain ⟨A, B, hAB⟩ := exists_isDisjointUnionPartition_of_not_connected hnc'
    have hjoin : IsJoinPartition G A B := by
      simpa [compl_compl] using hAB.isJoinPartition_compl
    exact ⟨A, B, Or.inr hjoin⟩

end CographPartition

end Papers.arxiv_2505_00922
