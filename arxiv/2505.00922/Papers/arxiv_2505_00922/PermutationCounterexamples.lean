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

public import Papers.arxiv_2505_00922.PermutationGraphs
public import Papers.arxiv_2505_00922.GreedyEdmonds

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counterexamples for `Smart Greedy`, `Greedy Edmonds`, and Sequential Online Ordering

Formalization of the `7`-vertex permutation graph counterexample `[2, 5, 4, 1, 7, 3, 6]` for
`Smart Greedy` and `Greedy Edmonds`, plus the online sequential largest-clique algorithm and its
`2k`-vertex families (`arXiv:2505.00922v2`, Section 5 lines 445–493, Section 6 line 621).
-/

public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

private instance instDecidableIsCliqueFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Decidable (G.IsClique (X : Set V)) :=
  decidable_of_iff (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v)
    ⟨fun h _ hu _ hv hne ↦ h _ hu _ hv hne, fun h _ hu _ hv hne ↦ h hu hv hne⟩
private instance instDecidableIsMaximumClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) : Decidable (G.IsMaximumClique X) :=
  decidable_of_iff (G.IsClique (X : Set V) ∧ ∀ Y : Finset V, G.IsClique (Y : Set V) →
    Y.card ≤ X.card) isMaximumClique_iff.symm
private instance instDecidableIsSmartGreedyMaxClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Decidable (IsSmartGreedyMaxClique G X) :=
  decidable_of_iff (G.IsMaximumClique X ∧ ∀ Y : Finset V, G.IsMaximumClique Y →
    cutSize G X ≤ cutSize G Y) isSmartGreedyMaxClique_iff.symm
private lemma parts_mapIso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (P : CliquePartition G) :
    (P.mapIso e).parts = P.parts.image (Finset.map e.toEmbedding.toEmbedding) := rfl

/-! ### Section 5 & Section 6: 7-vertex counterexample `[2, 5, 4, 1, 7, 3, 6]` -/

section SevenVertexCounterexample

/-- The permutation `π = [2, 5, 4, 1, 7, 3, 6] ∈ S₇` on `Fin 7` (Section 5, line 483). -/
@[expose] def permSeven : Equiv.Perm (Fin 7) where
  toFun := fun | 0 => 1 | 1 => 4 | 2 => 3 | 3 => 0 | 4 => 6 | 5 => 2 | 6 => 5
  invFun := fun | 0 => 3 | 1 => 0 | 2 => 5 | 3 => 2 | 4 => 1 | 5 => 6 | 6 => 4
  left_inv := by decide
  right_inv := by decide

/-- The `7`-vertex permutation graph associated to `[2, 5, 4, 1, 7, 3, 6]`. -/
abbrev permSevenGraph : SimpleGraph (Fin 7) := permutationGraph permSeven⁻¹
/-- `permSevenGraph` is canonically isomorphic to `permutationGraph permSeven`. -/
@[expose] def permSevenGraphIso : permutationGraph permSeven ≃g permSevenGraph :=
  permutationGraphIsoInv permSeven
/-- Definitional expansion of `permSevenGraphIso`. -/
lemma permSevenGraphIso_def : permSevenGraphIso = permutationGraphIsoInv permSeven := rfl
/-- `permSevenGraph` is a permutation graph. -/
theorem isPermutationGraph_permSevenGraph : permSevenGraph.IsPermutationGraph :=
  isPermutationGraph_permutationGraph _
/-- The `8` edges of `permSevenGraph` (Section 5, lines 447–481). -/
theorem permSevenGraph_edgeFinset : permSevenGraph.edgeFinset =
    {s(0, 1), s(0, 3), s(2, 3), s(2, 6), s(5, 6), s(0, 4), s(2, 4), s(3, 4)} := by decide
/-- `permSevenGraph` has `8` edges. -/
theorem card_edgeFinset_permSevenGraph : permSevenGraph.edgeFinset.card = 8 := by decide

private lemma permSevenGraph_clique_subset {X : Finset (Fin 7)}
    (hX : permSevenGraph.IsClique (X : Set (Fin 7))) :
    X ⊆ {0, 3, 4} ∨ X ⊆ {2, 3, 4} ∨ X ⊆ {0, 1} ∨ X ⊆ {2, 6} ∨ X ⊆ {5, 6} := by
  have hnb1 : ∀ y : Fin 7, permSevenGraph.Adj 1 y → y = 0 := by decide
  have hnb5 : ∀ y : Fin 7, permSevenGraph.Adj 5 y → y = 6 := by decide
  have hnb6 : ∀ y : Fin 7, permSevenGraph.Adj 6 y → y = 2 ∨ y = 5 := by decide
  by_cases h1 : (1 : Fin 7) ∈ X
  · refine Or.inr (Or.inr (Or.inl fun y hy ↦ ?_))
    by_cases hy1 : y = 1
    · subst hy1; decide
    · have := hnb1 y (hX h1 hy (Ne.symm hy1)); subst this; decide
  · by_cases h5 : (5 : Fin 7) ∈ X
    · refine Or.inr (Or.inr (Or.inr (Or.inr fun y hy ↦ ?_)))
      by_cases hy5 : y = 5
      · subst hy5; decide
      · have := hnb5 y (hX h5 hy (Ne.symm hy5)); subst this; decide
    · by_cases h6 : (6 : Fin 7) ∈ X
      · refine Or.inr (Or.inr (Or.inr (Or.inl fun y hy ↦ ?_)))
        by_cases hy6 : y = 6
        · subst hy6; decide
        · rcases hnb6 y (hX h6 hy (Ne.symm hy6)) with rfl | rfl
          · decide
          · exact absurd hy h5
      · by_cases h0 : (0 : Fin 7) ∈ X
        · refine Or.inl fun y hy ↦ ?_
          have hy2 : y ≠ 2 := fun h ↦ by
            subst h; exact (by decide : ¬ permSevenGraph.Adj 0 2) (hX h0 hy (by decide))
          clear hnb1 hnb5 hnb6 hX h0
          fin_cases y <;> first | decide | exact absurd hy ‹_› | exact absurd rfl hy2
        · refine Or.inr (Or.inl fun y hy ↦ ?_)
          clear hnb1 hnb5 hnb6 hX
          fin_cases y <;> first | decide | exact absurd hy ‹_›

/-- The clique number of `permSevenGraph` is `3`. -/
theorem cliqueNum_permSevenGraph : permSevenGraph.cliqueNum = 3 := by
  refine le_antisymm ?_ (by simpa using
    (by decide : permSevenGraph.IsClique (({0, 3, 4} : Finset (Fin 7)) : Set _)).card_le_cliqueNum)
  obtain ⟨X, hX⟩ := exists_isMaximumClique permSevenGraph
  rw [← permSevenGraph.maximumClique_card_eq_cliqueNum X hX]
  rcases permSevenGraph_clique_subset hX.isClique with h | h | h | h | h <;>
    exact (card_le_card h).trans (by decide)
/-- Maximum cliques of `permSevenGraph` are `{0, 3, 4}` and `{2, 3, 4}` (Section 5, line 491). -/
theorem isMaximumClique_permSevenGraph_iff {X : Finset (Fin 7)} :
    permSevenGraph.IsMaximumClique X ↔ X = {0, 3, 4} ∨ X = {2, 3, 4} := by
  rw [isMaximumClique_iff_isClique_and_card_eq, cliqueNum_permSevenGraph]
  refine ⟨fun ⟨hcl, hc⟩ ↦ ?_, by rintro (rfl | rfl) <;> exact ⟨by decide, by decide⟩⟩
  rcases permSevenGraph_clique_subset hcl with h | h | h | h | h <;>
    have hle := hc ▸ card_le_card h
  · exact Or.inl (eq_of_subset_of_card_le h (by rw [hc]; decide))
  · exact Or.inr (eq_of_subset_of_card_le h (by rw [hc]; decide))
  all_goals exact absurd hle (by decide)
/-- Cut size `|δ({0, 3, 4})| = 3` in `permSevenGraph`. -/
theorem cutSize_permSevenGraph_maxClique_first : cutSize permSevenGraph {0, 3, 4} = 3 := by decide
/-- Cut size `|δ({2, 3, 4})| = 3` in `permSevenGraph`. -/
theorem cutSize_permSevenGraph_maxClique_second : cutSize permSevenGraph {2, 3, 4} = 3 := by decide
/-- Both maximum cliques `{0, 3, 4}` and `{2, 3, 4}` qualify as smart-greedy maximum cliques. -/
theorem isSmartGreedyMaxClique_permSevenGraph_iff {X : Finset (Fin 7)} :
    IsSmartGreedyMaxClique permSevenGraph X ↔ X = {0, 3, 4} ∨ X = {2, 3, 4} := by
  rw [isSmartGreedyMaxClique_iff, isMaximumClique_permSevenGraph_iff]
  refine ⟨And.left, fun h ↦ ⟨h, fun Y hY ↦ ?_⟩⟩
  rcases h with rfl | rfl <;> rcases isMaximumClique_permSevenGraph_iff.mp hY with rfl | rfl <;>
    decide

/-- The optimal clique partition `{{2, 3, 4}, {0, 1}, {5, 6}}` (i.e. `{{3, 4, 5}, {1, 2}, {6, 7}}`
in `1`-based indexing) of `permSevenGraph` (`arXiv2.tex:491`). -/
@[expose] def permSevenOptPartition : CliquePartition permSevenGraph where
  parts := {{2, 3, 4}, {0, 1}, {5, 6}}
  nonempty := by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; decide
  pairwiseDisjoint := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert,
      Set.pairwiseDisjoint_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
      forall_eq_or_imp, forall_eq, true_and]
    decide
  biUnion_eq_univ := by decide
  isClique := by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; decide
/-- `permSevenOptPartition` has `5` internal edges. -/
@[simp] theorem edgeCount_permSevenOptPartition : permSevenOptPartition.edgeCount = 5 := by decide
/-- `permSevenOptPartition` deletes `3` edges from `permSevenGraph`. -/
@[simp] theorem deletedEdgeCount_permSevenOptPartition :
    permSevenOptPartition.deletedEdgeCount = 3 := by decide

/-- The optimal clique partition of `permSevenGraph` has `5` internal edges. -/
theorem optCliquePartitionEdges_permSevenGraph : optCliquePartitionEdges permSevenGraph = 5 := by
  refine le_antisymm ?_ (by simpa using permSevenOptPartition.edgeCount_le_optCliquePartitionEdges)
  obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition permSevenGraph; rw [← hP]
  by_cases h3 : ∃ X ∈ P.parts, permSevenGraph.IsMaximumClique X
  · obtain ⟨X, hXP, hXmax⟩ := h3
    have hcut : cutSize permSevenGraph X = 3 := by
      rcases isMaximumClique_permSevenGraph_iff.mp hXmax with rfl | rfl <;> decide
    have := hcut ▸ P.cutSize_le_deletedEdgeCount_of_mem_parts hXP
    have := P.edgeCount_add_deletedEdgeCount; rw [card_edgeFinset_permSevenGraph] at this; omega
  · push Not at h3
    have h2 : 2 * P.edgeCount ≤ Fintype.card (Fin 7) := by
      rw [CliquePartition.edgeCount_def, mul_sum, ← P.sum_card_parts]
      refine sum_le_sum fun X hXP ↦ ?_; have hcl := P.isClique hXP
      have hle3 : X.card ≤ 3 := cliqueNum_permSevenGraph ▸ hcl.card_le_cliqueNum
      have hne3 : X.card ≠ 3 := fun h ↦ h3 X hXP (isMaximumClique_iff_isClique_and_card_eq.mpr
        ⟨hcl, h.trans cliqueNum_permSevenGraph.symm⟩)
      rcases (by omega : X.card = 0 ∨ X.card = 1 ∨ X.card = 2) with h | h | h <;> simp [h]
    have : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7; omega
/-- The optimal cluster deletion of `permSevenGraph` deletes `3` edges (Section 5, line 491). -/
theorem optClusterDeletionEdges_permSevenGraph : optClusterDeletionEdges permSevenGraph = 3 := by
  have := optCliquePartitionEdges_add_optClusterDeletionEdges permSevenGraph
  rw [optCliquePartitionEdges_permSevenGraph, card_edgeFinset_permSevenGraph] at this; omega
/-- `permSevenOptPartition` is an optimal clique partition of `permSevenGraph`. -/
theorem isOptimal_permSevenOptPartition : permSevenOptPartition.IsOptimal := by
  rw [CliquePartition.isOptimal_iff, edgeCount_permSevenOptPartition,
    optCliquePartitionEdges_permSevenGraph]

/-- Suboptimal clique partition `{{0, 3, 4}, {1}, {2, 6}, {5}}` produced by `Smart Greedy` and
`Greedy Edmonds` on `permSevenGraph` (Section 5, lines 491–492; Section 6, line 621). -/
@[expose] def permSevenSuboptPartition : CliquePartition permSevenGraph where
  parts := {{0, 3, 4}, {1}, {2, 6}, {5}}
  nonempty := by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; decide
  pairwiseDisjoint := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert,
      Set.pairwiseDisjoint_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
      forall_eq_or_imp, forall_eq, true_and]
    decide
  biUnion_eq_univ := by decide
  isClique := by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; decide

private abbrev p7S1 := {v : Fin 7 | v ∉ ({0, 3, 4} : Finset (Fin 7))}
private abbrev permSevenStep1Graph := permSevenGraph.induce p7S1
private instance instNonemptyPermSevenStep1 : Nonempty p7S1 := ⟨⟨1, by decide⟩⟩
private abbrev p7_1 : p7S1 := ⟨1, by decide⟩
private abbrev p7_2 : p7S1 := ⟨2, by decide⟩
private abbrev p7_5 : p7S1 := ⟨5, by decide⟩
private abbrev p7_6 : p7S1 := ⟨6, by decide⟩

private def permSevenStep1Partition : CliquePartition permSevenStep1Graph where
  parts := {{p7_2, p7_6}, {p7_1}, {p7_5}}
  nonempty := by intro X hX; revert X hX; decide
  pairwiseDisjoint := by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert,
      Set.pairwiseDisjoint_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq,
      forall_eq_or_imp, forall_eq, true_and]
    decide
  biUnion_eq_univ := by decide
  isClique := by intro X hX; revert X hX; decide

private lemma permSevenSuboptPartition_eq_cons : permSevenSuboptPartition = CliquePartition.cons
    (isMaximumClique_permSevenGraph_iff.mpr (Or.inl rfl)).isClique
    (nonempty_of_isMaximumClique (isMaximumClique_permSevenGraph_iff.mpr (Or.inl rfl)))
    permSevenStep1Partition := by
  ext X; rw [CliquePartition.mem_cons_parts_iff]
  simp only [permSevenSuboptPartition, permSevenStep1Partition, mem_insert, mem_singleton]
  refine ⟨?_, by rintro (rfl | ⟨_, rfl | rfl | rfl, rfl⟩) <;> decide⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr ⟨{p7_1}, Or.inr (Or.inl rfl), by decide⟩
  · exact Or.inr ⟨{p7_2, p7_6}, Or.inl rfl, by decide⟩
  · exact Or.inr ⟨{p7_5}, Or.inr (Or.inr rfl), by decide⟩

private lemma edgeCount_permSevenStep1_le_one (P : CliquePartition permSevenStep1Graph) :
    P.edgeCount ≤ 1 := by
  by_contra! hgt; have := P.edgeCount_add_deletedEdgeCount
  have : permSevenStep1Graph.edgeFinset.card = 2 := by decide
  exact (by decide : ¬ permSevenStep1Graph.Adj p7_2 p7_5)
    (P.isClusterGraph_of_deletedEdgeCount_eq_zero (by omega)
      (by decide : permSevenStep1Graph.Adj p7_2 p7_6)
      (by decide : permSevenStep1Graph.Adj p7_6 p7_5) (by decide))

/-- `permSevenSuboptPartition` is a valid output of `Smart Greedy` on `permSevenGraph`
(Section 5, lines 491–492). -/
theorem isSmartGreedyPartition_permSevenSuboptPartition :
    IsSmartGreedyPartition permSevenGraph permSevenSuboptPartition := by
  have h1 := isSmartGreedyMaxClique_permSevenGraph_iff.mpr (Or.inl rfl)
  let c2 : Finset p7S1 := {p7_2, p7_6}
  have h2 : IsSmartGreedyMaxClique permSevenStep1Graph c2 := by decide
  have : Nonempty {v | v ∉ c2} := ⟨⟨p7_1, by decide⟩⟩
  let c3 : Finset {v | v ∉ c2} := {⟨p7_1, by decide⟩}
  have h3 : IsSmartGreedyMaxClique (permSevenStep1Graph.induce {v | v ∉ c2}) c3 := by decide
  have : Nonempty {v | v ∉ c3} := ⟨⟨⟨p7_5, by decide⟩, by decide⟩⟩
  let c4 : Finset {v | v ∉ c3} := Finset.univ
  have h4 : IsSmartGreedyMaxClique ((permSevenStep1Graph.induce _).induce {v | v ∉ c3}) c4 := by
    decide
  have : IsEmpty {v | v ∉ c4} := ⟨fun ⟨_, hv⟩ ↦ hv (mem_univ _)⟩
  have hEq : permSevenStep1Partition = CliquePartition.cons h2.isClique h2.nonempty
      (CliquePartition.cons h3.isClique h3.nonempty
        (CliquePartition.cons h4.isClique h4.nonempty (CliquePartition.singletons _))) := by
    ext X; simp only [permSevenStep1Partition, mem_insert, mem_singleton]
    rw [CliquePartition.mem_cons_parts_iff]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨c3, (CliquePartition.mem_cons_parts_iff _ _ _).mpr (Or.inl rfl), by decide⟩
      · exact Or.inr ⟨c4.map (Function.Embedding.subtype _),
          (CliquePartition.mem_cons_parts_iff _ _ _).mpr
            (Or.inr ⟨c4, (CliquePartition.mem_cons_parts_iff _ _ _).mpr (Or.inl rfl), rfl⟩),
          by decide⟩
    · rcases h with rfl | ⟨_, hZ₁, rfl⟩; · exact Or.inl rfl
      rw [CliquePartition.mem_cons_parts_iff] at hZ₁; rcases hZ₁ with rfl | ⟨_, hZ₂, rfl⟩
      · exact Or.inr (Or.inl (by decide))
      · rw [CliquePartition.mem_cons_parts_iff] at hZ₂; rcases hZ₂ with rfl | ⟨_, hZ₃, _⟩
        exacts [Or.inr (Or.inr (by decide)),
          (IsEmpty.false ((CliquePartition.singletons _).nonempty hZ₃).choose).elim]
  rw [permSevenSuboptPartition_eq_cons, hEq]
  exact .cons h1 (.cons h2 (.cons h3 (.cons h4 (.empty _ _))))
/-- `permSevenSuboptPartition` has `4` internal edges. -/
@[simp] theorem edgeCount_permSevenSuboptPartition : permSevenSuboptPartition.edgeCount = 4 := by
  decide
/-- `permSevenSuboptPartition` is not an optimal clique partition of `permSevenGraph`. -/
theorem not_isOptimal_permSevenSuboptPartition : ¬ permSevenSuboptPartition.IsOptimal := by
  rw [CliquePartition.isOptimal_iff, edgeCount_permSevenSuboptPartition,
    optCliquePartitionEdges_permSevenGraph]; decide
/-- `permSevenSuboptPartition` is a valid output of `Greedy Edmonds` on `permSevenGraph`
(Section 6, line 621). -/
theorem isGreedyEdmondsPartition_permSevenSuboptPartition :
    IsGreedyEdmondsPartition permSevenGraph permSevenSuboptPartition := by
  have hP₁opt : permSevenStep1Partition.IsOptimal := by
    rw [CliquePartition.isOptimal_iff_forall_le]; intro Q
    exact (by decide : permSevenStep1Partition.edgeCount = 1) ▸ edgeCount_permSevenStep1_le_one Q
  have hω₁ : permSevenStep1Graph.cliqueNum ≤ 2 := by
    obtain ⟨Y, hY⟩ := exists_isMaximumClique permSevenStep1Graph
    rw [← permSevenStep1Graph.maximumClique_card_eq_cliqueNum Y hY]; revert Y hY; decide
  rw [permSevenSuboptPartition_eq_cons]
  exact .step (by rw [cliqueNum_permSevenGraph])
    (isMaximumClique_permSevenGraph_iff.mpr (Or.inl rfl)) (.base hω₁ hP₁opt)
/-- If a `Smart Greedy` clique partition of `permSevenGraph` contains `{2, 3, 4}`, then it equals
`permSevenOptPartition` (Section 5, line 491). -/
theorem eq_permSevenOptPartition_of_isSmartGreedyPartition_of_mem
    {P : CliquePartition permSevenGraph} (hP : IsSmartGreedyPartition permSevenGraph P)
    (hmem : ({2, 3, 4} : Finset (Fin 7)) ∈ P.parts) : P = permSevenOptPartition := by
  let S234 := {v : Fin 7 | v ∉ ({2, 3, 4} : Finset (Fin 7))}
  have : Nonempty S234 := ⟨⟨0, by decide⟩⟩
  have h2 : ∀ {Y : Finset S234}
      (hY : IsSmartGreedyMaxClique (permSevenGraph.induce S234) Y)
      (Q' : CliquePartition ((permSevenGraph.induce S234).induce {v : S234 | v ∉ Y})),
      IsSmartGreedyPartition _ Q' → Fintype.card {v : S234 | v ∉ Y} = 2 →
      ((permSevenGraph.induce S234).induce {v : S234 | v ∉ Y}).IsClique
        ((Finset.univ : Finset {v : S234 | v ∉ Y}) : Set {v : S234 | v ∉ Y}) →
      (CliquePartition.cons hY.isClique hY.nonempty Q').parts =
        {Y, (Finset.univ : Finset {v : S234 | v ∉ Y}).map (Function.Embedding.subtype _)} := by
    intro Y hY Q' hQ' hc hcl
    have hne : Nonempty {v : S234 | v ∉ Y} := Fintype.card_pos_iff.mp (by omega)
    have hQp : Q'.parts = {Finset.univ} := by
      cases hQ' with
      | empty => exact (@not_isEmpty_of_nonempty _ hne ‹_›).elim
      | @cons _ _ _ _ _ _ Z hZ R' _ =>
        have hZle : Z.card ≤ 2 := hc ▸ card_le_univ Z
        have hZge : 2 ≤ Z.card := by
          rw [((permSevenGraph.induce S234).induce
            {v : S234 | v ∉ Y}).maximumClique_card_eq_cliqueNum Z hZ.isMaximumClique]
          simpa [hc] using hcl.card_le_cliqueNum
        have hZeq : Z = Finset.univ := eq_univ_of_card Z (by omega); subst hZeq
        have : IsEmpty {v : {v : S234 | v ∉ Y} | v ∉ (Finset.univ : Finset {v : S234 | v ∉ Y})} :=
          ⟨fun ⟨_, hv⟩ ↦ hv (mem_univ _)⟩
        ext A; rw [CliquePartition.mem_cons_parts_iff, mem_singleton]
        exact ⟨by rintro (rfl | ⟨_, hB, _⟩); exacts [rfl,
          (IsEmpty.false (R'.nonempty hB).choose).elim], Or.inl⟩
    ext A; rw [CliquePartition.mem_cons_parts_iff, hQp]; simp [eq_comm]
  cases hP with
  | empty => exact (not_isEmpty_of_nonempty (Fin 7) ‹_›).elim
  | @cons _ _ _ _ _ _ X hX P' hP' =>
    rcases isSmartGreedyMaxClique_permSevenGraph_iff.mp hX with rfl | rfl
    · have hdisj := (CliquePartition.cons hX.isClique hX.nonempty P').pairwiseDisjoint
        ((CliquePartition.mem_cons_parts_iff _ _ _).mpr (Or.inl rfl)) hmem (by decide)
      exact (disjoint_left.mp hdisj (by decide : (3 : Fin 7) ∈ ({0, 3, 4} : Finset (Fin 7)))
        (by decide : (3 : Fin 7) ∈ ({2, 3, 4} : Finset (Fin 7)))).elim
    · have hp : P'.parts =
          ({{⟨0, by decide⟩, ⟨1, by decide⟩},
            {⟨5, by decide⟩, ⟨6, by decide⟩}} : Finset (Finset S234)) := by
        cases hP' with
        | empty => exact (not_isEmpty_of_nonempty S234 ‹_›).elim
        | @cons _ _ _ _ _ _ Y hY Q' hQ' =>
          have hYdisj : ∀ Z : Finset S234, IsSmartGreedyMaxClique (permSevenGraph.induce S234) Z →
              Z = {⟨0, by decide⟩, ⟨1, by decide⟩} ∨
              Z = {⟨5, by decide⟩, ⟨6, by decide⟩} := by decide
          rcases hYdisj Y hY with rfl | rfl
          · rw [h2 hY Q' hQ' (by decide) (by decide)]; decide
          · rw [h2 hY Q' hQ' (by decide) (by decide)]; decide
      ext A; rw [CliquePartition.mem_cons_parts_iff, hp]
      simp only [permSevenOptPartition, mem_insert, mem_singleton]
      refine ⟨by rintro (rfl | ⟨B, rfl | rfl, rfl⟩) <;> decide, ?_⟩
      rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset S234), Or.inl rfl, by simp⟩
      · exact Or.inr ⟨({⟨5, by decide⟩, ⟨6, by decide⟩} : Finset S234), Or.inr rfl, by simp⟩
/-- A `Smart Greedy` clique partition of `permSevenGraph` is optimal iff it selects `{2, 3, 4}`
first (Section 5, line 491). -/
theorem isOptimal_of_isSmartGreedyPartition_permSevenGraph_iff
    {P : CliquePartition permSevenGraph} (hP : IsSmartGreedyPartition permSevenGraph P) :
    P.IsOptimal ↔ ({2, 3, 4} : Finset (Fin 7)) ∈ P.parts := by
  refine ⟨fun hopt ↦ ?_, fun hmem ↦
    (eq_permSevenOptPartition_of_isSmartGreedyPartition_of_mem hP hmem) ▸
      isOptimal_permSevenOptPartition⟩
  cases hP with
  | empty => exact (not_isEmpty_of_nonempty (Fin 7) ‹_›).elim
  | @cons _ _ _ _ _ _ X hX P' _ =>
    rcases isSmartGreedyMaxClique_permSevenGraph_iff.mp hX with rfl | rfl
    · exfalso; have := edgeCount_permSevenStep1_le_one P'
      have hcnt : (CliquePartition.cons hX.isClique hX.nonempty P').edgeCount ≤ 4 := by
        rw [CliquePartition.edgeCount_cons]
        have : ({0, 3, 4} : Finset (Fin 7)).card.choose 2 = 3 := by decide
        omega
      rw [CliquePartition.isOptimal_iff, optCliquePartitionEdges_permSevenGraph] at hopt; omega
    · exact (CliquePartition.mem_cons_parts_iff _ _ _).mpr (Or.inl rfl)
end SevenVertexCounterexample

/-! ### Section 5: Online sequential largest-clique ordering algorithm (line 493) -/

section OnlineOrderAlgorithm
variable {V : Type*} [DecidableEq V]

/-- One step of the online sequential largest-clique algorithm on `G` (Section 5, line 493). -/
@[expose] def IsOnlineStep (G : SimpleGraph V) (S : Finset (Finset V)) (v : V)
    (S' : Finset (Finset V)) : Prop :=
  (∃ X ∈ S, (∀ u ∈ X, G.Adj v u) ∧ (∀ Y ∈ S, (∀ u ∈ Y, G.Adj v u) → Y.card ≤ X.card) ∧
    S' = insert (insert v X) (S.erase X)) ∨
  ((∀ X ∈ S, ∃ u ∈ X, ¬ G.Adj v u) ∧ S' = insert {v} S)
/-- Definitional expansion of `IsOnlineStep`. -/
lemma isOnlineStep_def (G : SimpleGraph V) (S : Finset (Finset V)) (v : V)
    (S' : Finset (Finset V)) : IsOnlineStep G S v S' =
      ((∃ X ∈ S, (∀ u ∈ X, G.Adj v u) ∧ (∀ Y ∈ S, (∀ u ∈ Y, G.Adj v u) → Y.card ≤ X.card) ∧
        S' = insert (insert v X) (S.erase X)) ∨
      ((∀ X ∈ S, ∃ u ∈ X, ¬ G.Adj v u) ∧ S' = insert {v} S)) := rfl
/-- Given any collection `S` and vertex `v`, there exists a valid online step outcome `S'`. -/
theorem exists_isOnlineStep (G : SimpleGraph V) (S : Finset (Finset V)) (v : V) :
    ∃ S' : Finset (Finset V), IsOnlineStep G S v S' := by
  classical
  let C := S.filter (fun X ↦ ∀ u ∈ X, G.Adj v u)
  by_cases hC : C.Nonempty
  · obtain ⟨X, hXC, hmax⟩ := exists_mem_eq_sup C hC Finset.card
    refine ⟨insert (insert v X) (S.erase X),
      Or.inl ⟨X, (mem_filter.mp hXC).1, (mem_filter.mp hXC).2, fun Y hYS hYa ↦ ?_, rfl⟩⟩
    have hYC : Y ∈ C := mem_filter.mpr ⟨hYS, hYa⟩
    have := le_sup (f := Finset.card) hYC; omega
  · rw [not_nonempty_iff_eq_empty] at hC
    refine ⟨insert {v} S, Or.inr ⟨fun X hXS ↦ ?_, rfl⟩⟩
    by_contra! h
    have hXC : X ∈ C := mem_filter.mpr ⟨hXS, h⟩
    rw [hC] at hXC; exact notMem_empty X hXC
/-- Multi-step execution of the online sequential largest-clique algorithm from `S` along `ord`. -/
inductive IsOnlineOrderFrom (G : SimpleGraph V) :
    Finset (Finset V) → List V → Finset (Finset V) → Prop
  | nil (S : Finset (Finset V)) : IsOnlineOrderFrom G S [] S
  | cons {S S' S'' : Finset (Finset V)} {v : V} {vs : List V}
      (hstep : IsOnlineStep G S v S') (hrest : IsOnlineOrderFrom G S' vs S'') :
      IsOnlineOrderFrom G S (v :: vs) S''
/-- Unfolding of `IsOnlineOrderFrom` on `[]`. -/
@[simp] theorem isOnlineOrderFrom_nil_iff (G : SimpleGraph V) (S S' : Finset (Finset V)) :
    IsOnlineOrderFrom G S [] S' ↔ S = S' := ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .nil S⟩
/-- Unfolding of `IsOnlineOrderFrom` on `v :: vs`. -/
theorem isOnlineOrderFrom_cons_iff (G : SimpleGraph V) (S S'' : Finset (Finset V))
    (v : V) (vs : List V) : IsOnlineOrderFrom G S (v :: vs) S'' ↔
      ∃ S' : Finset (Finset V), IsOnlineStep G S v S' ∧ IsOnlineOrderFrom G S' vs S'' :=
  ⟨fun h ↦ by cases h with | cons h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ .cons h1 h2⟩
/-- Concatenation characterization for `IsOnlineOrderFrom`. -/
theorem isOnlineOrderFrom_append (G : SimpleGraph V) (S S'' : Finset (Finset V))
    (xs ys : List V) : IsOnlineOrderFrom G S (xs ++ ys) S'' ↔
      ∃ S' : Finset (Finset V), IsOnlineOrderFrom G S xs S' ∧ IsOnlineOrderFrom G S' ys S'' := by
  induction xs generalizing S with
  | nil => simp
  | cons x xs ih =>
    simp_rw [List.cons_append, isOnlineOrderFrom_cons_iff]
    exact ⟨fun ⟨S₁, hs, hr⟩ ↦ let ⟨S₂, hx, hy⟩ := (ih S₁).mp hr; ⟨S₂, ⟨S₁, hs, hx⟩, hy⟩,
      fun ⟨S₂, ⟨S₁, hs, hx⟩, hy⟩ ↦ ⟨S₁, hs, (ih S₁).mpr ⟨S₂, hx, hy⟩⟩⟩
/-- Predicate for clique partitions `P` produced by the online sequential algorithm along `ord`. -/
@[expose] def IsOnlineOrderPartition [Fintype V] (G : SimpleGraph V) (ord : List V)
    (P : CliquePartition G) : Prop := IsOnlineOrderFrom G ∅ ord P.parts
/-- Definitional expansion of `IsOnlineOrderPartition`. -/
lemma isOnlineOrderPartition_def [Fintype V] (G : SimpleGraph V) (ord : List V)
    (P : CliquePartition G) :
    IsOnlineOrderPartition G ord P = IsOnlineOrderFrom G ∅ ord P.parts := rfl
/-- Logical characterization of `IsOnlineOrderPartition`. -/
@[simp, grind =] theorem isOnlineOrderPartition_iff [Fintype V] (G : SimpleGraph V)
    (ord : List V) (P : CliquePartition G) :
    IsOnlineOrderPartition G ord P ↔ IsOnlineOrderFrom G ∅ ord P.parts := Iff.rfl
/-- Transporting an `IsOnlineOrderPartition` along a graph isomorphism `e : G ≃g H`. -/
theorem IsOnlineOrderPartition.mapIso {W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {ord : List V} {P : CliquePartition G}
    (h : IsOnlineOrderPartition G ord P) : IsOnlineOrderPartition H (ord.map e) (P.mapIso e) := by
  have hstep : ∀ {S S' : Finset (Finset V)} {v : V}, IsOnlineStep G S v S' →
      IsOnlineStep H (S.image (Finset.map e.toEmbedding.toEmbedding)) (e v)
        (S'.image (Finset.map e.toEmbedding.toEmbedding)) := by
    rintro S S' v (⟨X, hXS, hadj, hmax, rfl⟩ | ⟨hnot, rfl⟩)
    · refine Or.inl ⟨X.map e.toEmbedding.toEmbedding, mem_image_of_mem _ hXS,
        fun w hw ↦ let ⟨u, hu, hwu⟩ := mem_map.mp hw; hwu ▸ e.map_adj_iff.mpr (hadj u hu),
        fun Z hZ hZa ↦ ?_,
        by rw [image_insert, image_erase (Finset.map_injective _), map_insert]; rfl⟩
      obtain ⟨Y, hYS, rfl⟩ := mem_image.mp hZ; rw [card_map, card_map]
      exact hmax Y hYS fun u hu ↦ e.map_adj_iff.mp (hZa (e u) (mem_map.mpr ⟨u, hu, rfl⟩))
    · refine Or.inr ⟨fun Z hZ ↦ ?_, by rw [image_insert, map_singleton]; rfl⟩
      obtain ⟨X, hXS, rfl⟩ := mem_image.mp hZ; obtain ⟨u, hu, hnu⟩ := hnot X hXS
      exact ⟨e u, mem_map.mpr ⟨u, hu, rfl⟩, fun h ↦ hnu (e.map_adj_iff.mp h)⟩
  have hfrom : ∀ {S S' : Finset (Finset V)} {ord : List V}, IsOnlineOrderFrom G S ord S' →
      IsOnlineOrderFrom H (S.image (Finset.map e.toEmbedding.toEmbedding)) (ord.map e)
        (S'.image (Finset.map e.toEmbedding.toEmbedding)) := by
    intro S S' ord h'; induction h' with
    | nil _ => exact .nil _
    | cons hs _ ih => exact .cons (hstep hs) ih
  rw [isOnlineOrderPartition_iff, parts_mapIso]; simpa using hfrom h
/-- For any full vertex ordering `ord` of a finite graph `G`, there exists a clique partition `P`
with `IsOnlineOrderPartition G ord P` (Section 5, line 493). -/
theorem exists_isOnlineOrderPartition [Fintype V] (G : SimpleGraph V) (ord : List V)
    (hnodup : ord.Nodup) (huniv : ord.toFinset = Finset.univ) :
    ∃ P : CliquePartition G, IsOnlineOrderPartition G ord P := by
  have hpart : ∀ (xs : List V) (U : Finset V) (S : Finset (Finset V)), xs.Nodup →
      Disjoint xs.toFinset U → (∀ X ∈ S, X.Nonempty) →
      (S : Set (Finset V)).PairwiseDisjoint id → S.biUnion id = U →
      (∀ X ∈ S, G.IsClique (X : Set V)) →
      ∃ S' : Finset (Finset V), IsOnlineOrderFrom G S xs S' ∧ (∀ X ∈ S', X.Nonempty) ∧
        (S' : Set (Finset V)).PairwiseDisjoint id ∧ S'.biUnion id = xs.toFinset ∪ U ∧
        (∀ X ∈ S', G.IsClique (X : Set V)) := by
    intro xs; induction xs with
    | nil => exact fun U S _ _ hne hpw hbi hcl ↦ ⟨S, .nil S, hne, hpw, by simpa using hbi, hcl⟩
    | cons v vs ih =>
      intro U S hnd hdisj hne hpw hbi hcl
      obtain ⟨hv_vs, hvs_nd⟩ := List.nodup_cons.mp hnd
      have hvU : v ∉ U := disjoint_left.mp hdisj (by simp)
      have hvs_d : Disjoint vs.toFinset (insert v U) := disjoint_insert_right.mpr
        ⟨fun h ↦ hv_vs (List.mem_toFinset.mp h), hdisj.mono_left (fun x hx ↦ by simp_all)⟩
      have hvS : ∀ X ∈ S, v ∉ X := fun X hX hvX ↦ hvU (hbi ▸ mem_biUnion.mpr ⟨X, hX, hvX⟩)
      obtain ⟨S₁, hstep⟩ := exists_isOnlineStep G S v
      have hinv : (∀ X ∈ S₁, X.Nonempty) ∧ (S₁ : Set (Finset V)).PairwiseDisjoint id ∧
          S₁.biUnion id = insert v U ∧ (∀ X ∈ S₁, G.IsClique (X : Set V)) := by
        rcases hstep with ⟨X, hXS, hadj, _, rfl⟩ | ⟨_, rfl⟩
        · refine ⟨fun Y hY ↦ (mem_insert.mp hY).elim (· ▸ insert_nonempty v X)
              fun hY' ↦ hne Y (mem_of_mem_erase hY'), ?_, ?_, ?_⟩
          · rw [coe_insert]; exact Set.PairwiseDisjoint.insert (hpw.subset (erase_subset X S))
              fun Y hY _ ↦ disjoint_insert_left.mpr ⟨hvS Y (mem_of_mem_erase hY),
                hpw hXS (mem_of_mem_erase hY) (ne_of_mem_erase hY).symm⟩
          · ext x; simp only [mem_biUnion, id_eq, mem_insert, mem_erase]
            refine ⟨?_, fun h ↦ ?_⟩
            · rintro ⟨_, rfl | ⟨_, hYS⟩, hxY⟩
              · exact (mem_insert.mp hxY).elim Or.inl
                  (fun h ↦ Or.inr (hbi ▸ mem_biUnion.mpr ⟨X, hXS, h⟩))
              · exact Or.inr (hbi ▸ mem_biUnion.mpr ⟨_, hYS, hxY⟩)
            · rcases h with rfl | hxU; · exact ⟨insert x X, Or.inl rfl, mem_insert_self _ _⟩
              obtain ⟨Y, hYS, hxY⟩ := mem_biUnion.mp (hbi ▸ hxU)
              by_cases hYX : Y = X
              · subst hYX; exact ⟨insert v Y, Or.inl rfl, mem_insert_of_mem hxY⟩
              · exact ⟨Y, Or.inr ⟨hYX, hYS⟩, hxY⟩
          · intro Y hY a ha b hb hab; rw [mem_insert] at hY
            rcases hY with rfl | hY'
            · rw [Finset.coe_insert] at ha hb
              exact (hcl X hXS).insert (fun u hu _ ↦ hadj u hu) ha hb hab
            · exact hcl Y (mem_of_mem_erase hY') ha hb hab
        · refine ⟨fun Y hY ↦ (mem_insert.mp hY).elim (· ▸ singleton_nonempty v) (hne Y), ?_,
            by rw [biUnion_insert, id_eq, hbi, singleton_union],
            fun Y hY ↦ (mem_insert.mp hY).elim (· ▸ by simp) (hcl Y)⟩
          rw [coe_insert]
          exact Set.PairwiseDisjoint.insert hpw fun Y hY _ ↦ disjoint_singleton_left.mpr (hvS Y hY)
      obtain ⟨S'', hr, hne'', hpw'', hbi'', hcl''⟩ :=
        ih (insert v U) S₁ hvs_nd hvs_d hinv.1 hinv.2.1 hinv.2.2.1 hinv.2.2.2
      exact ⟨S'', .cons hstep hr, hne'', hpw'', by rw [hbi'']; ext x; simp, hcl''⟩
  obtain ⟨S, hord, hne, hpw, hbi, hcl⟩ :=
    hpart ord ∅ ∅ hnodup (disjoint_empty_right _) (by simp) (by simp) (by simp) (by simp)
  rw [huniv, union_empty] at hbi; exact ⟨⟨S, fun _ h ↦ hne _ h, hpw, hbi, fun _ h ↦ hcl _ h⟩, hord⟩
end OnlineOrderAlgorithm

/-! ### Section 5: Sequential vertex-ordering counterexample families (line 493) -/

section SequentialOrderingFamilies
private lemma choose_succ_two (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ n 1

/-- If `E : Finset V` has independent complement `V \ E`, then every clique partition of `G` has
at most `(E.card + 1).choose 2` internal edges. -/
theorem CliquePartition.edgeCount_le_choose_two_of_isIndepSet_compl {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (P : CliquePartition G) (E : Finset V)
    (hind : ∀ ⦃u v : V⦄, u ∉ E → v ∉ E → ¬ G.Adj u v) : P.edgeCount ≤ (E.card + 1).choose 2 := by
  have hadd : ∀ a b : ℕ, a.choose 2 + b.choose 2 ≤ (a + b).choose 2 := fun a b ↦ by
    induction b with | zero => simp | succ b ih =>
      rw [← add_assoc, choose_succ_two (a + b), choose_succ_two b]; omega
  have hsum_le : ∀ (s : Finset (Finset V)) (f : Finset V → ℕ),
      ∑ x ∈ s, (f x).choose 2 ≤ (∑ x ∈ s, f x).choose 2 := fun s f ↦ by
    induction s using Finset.cons_induction with | empty => simp | cons a s _ ih =>
      rw [sum_cons, sum_cons]; exact (Nat.add_le_add_left ih _).trans (hadd _ _)
  have hpart : ∀ X ∈ P.parts, X.card.choose 2 ≤ (X ∩ E).card.choose 2 + (X ∩ E).card := by
    intro X hXP
    have hs : (X \ E).card ≤ 1 := card_le_one.mpr fun u hu v hv ↦ by
      by_contra hne; rw [mem_sdiff] at hu hv; exact hind hu.2 hv.2 (P.isClique hXP hu.1 hv.1 hne)
    rw [← card_inter_add_card_sdiff X E]
    rcases (by omega : (X \ E).card = 0 ∨ (X \ E).card = 1) with h0 | h1
    · rw [h0, add_zero]; exact Nat.le_add_right _ _
    · rw [h1, choose_succ_two]
  have hsum : ∑ X ∈ P.parts, (X ∩ E).card = E.card := by
    have hbi : P.parts.biUnion (fun X ↦ X ∩ E) = E := by
      ext v; simp only [mem_biUnion, mem_inter]
      exact ⟨fun ⟨_, _, _, hvE⟩ ↦ hvE, fun hvE ↦
        let ⟨X, hXP, hvX⟩ := mem_biUnion.mp (P.biUnion_eq_univ ▸ mem_univ v); ⟨X, hXP, hvX, hvE⟩⟩
    conv_rhs => rw [← hbi]
    exact (card_biUnion fun X hX Y hY hne ↦
      (P.pairwiseDisjoint hX hY hne).mono inter_subset_left inter_subset_left).symm
  calc P.edgeCount = ∑ X ∈ P.parts, X.card.choose 2 := P.edgeCount_def
    _ ≤ ∑ X ∈ P.parts, ((X ∩ E).card.choose 2 + (X ∩ E).card) := sum_le_sum hpart
    _ = (∑ X ∈ P.parts, (X ∩ E).card.choose 2) + ∑ X ∈ P.parts, (X ∩ E).card := sum_add_distrib
    _ ≤ (∑ X ∈ P.parts, (X ∩ E).card).choose 2 + ∑ X ∈ P.parts, (X ∩ E).card :=
        Nat.add_le_add_right (hsum_le P.parts _) _
    _ = (E.card + 1).choose 2 := by rw [hsum, ← choose_succ_two]
/-- The `i`-th consecutive vertex pair `{2i, 2i + 1}` in `Fin (2 * k)`. -/
@[expose] def consecutivePair {k : ℕ} (i : Fin k) : Finset (Fin (2 * k)) :=
  {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩}
/-- Definitional expansion of `consecutivePair`. -/
lemma consecutivePair_def {k : ℕ} (i : Fin k) :
    consecutivePair i = {⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩} := rfl
/-- Membership characterization for `consecutivePair i`. -/
@[simp] theorem mem_consecutivePair_iff {k : ℕ} {i : Fin k} {v : Fin (2 * k)} :
    v ∈ consecutivePair i ↔ v.val / 2 = i.val := by
  simp only [consecutivePair_def, mem_insert, mem_singleton, Fin.ext_iff]; omega
/-- Every consecutive vertex pair `{2i, 2i + 1}` has cardinality `2`. -/
theorem card_consecutivePair {k : ℕ} (i : Fin k) : (consecutivePair i).card = 2 := by
  rw [consecutivePair_def, card_pair]; intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
/-- Consecutive vertex pairs `{2i, 2i + 1}` are injective in `i : Fin k`. -/
theorem consecutivePair_injective {k : ℕ} : Function.Injective (consecutivePair (k := k)) := by
  intro i j hij; ext
  have hm : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ∈ consecutivePair i :=
    mem_consecutivePair_iff.mpr (by dsimp; omega)
  rw [hij, mem_consecutivePair_iff] at hm; dsimp at hm; omega
/-- The first vertex-ordering permutation family `[2, 4, ..., 2k, 2k - 1, ..., 3, 1] ∈ S_{2k}`. -/
@[expose] def permOrderOne (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun x := ⟨if x.val < k then 2 * x.val + 1 else 2 * (2 * k - 1 - x.val),
    by have := x.isLt; split_ifs <;> omega⟩
  invFun y := ⟨if y.val % 2 = 1 then y.val / 2 else 2 * k - 1 - y.val / 2,
    by have := y.isLt; split_ifs <;> omega⟩
  left_inv x := by ext; have := x.isLt; dsimp; split_ifs <;> omega
  right_inv y := by ext; have := y.isLt; dsimp; split_ifs <;> omega
/-- The second vertex-ordering permutation family `[2k, 1, 2k - 1, 2, ..., k + 1, k] ∈ S_{2k}`. -/
@[expose] def permOrderTwo (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun x := ⟨if x.val % 2 = 0 then 2 * k - 1 - x.val / 2 else x.val / 2,
    by have := x.isLt; split_ifs <;> omega⟩
  invFun y := ⟨if y.val < k then 2 * y.val + 1 else 2 * (2 * k - 1 - y.val),
    by have := y.isLt; split_ifs <;> omega⟩
  left_inv x := by ext; have := x.isLt; dsimp; split_ifs <;> omega
  right_inv y := by ext; have := y.isLt; dsimp; split_ifs <;> omega
/-- `permOrderOne k` and `permOrderTwo k` are mutual inverses. -/
@[simp] theorem permOrderOne_inv (k : ℕ) : (permOrderOne k)⁻¹ = permOrderTwo k := by
  ext x; have := x.isLt; dsimp [permOrderOne, permOrderTwo]; split_ifs <;> omega
/-- The inverse of `permOrderTwo k` is `permOrderOne k`. -/
@[simp] theorem permOrderTwo_inv (k : ℕ) : (permOrderTwo k)⁻¹ = permOrderOne k := by
  rw [← permOrderOne_inv, inv_inv]
/-- Graph isomorphism `permutationGraph (permOrderOne k)⁻¹ ≃g permutationGraph (permOrderTwo k)⁻¹`.
-/
@[expose] def permOrderOneInvIsoTwoInv (k : ℕ) :
    permutationGraph (permOrderOne k)⁻¹ ≃g permutationGraph (permOrderTwo k)⁻¹ where
  toEquiv := permOrderTwo k
  map_rel_iff' {x y} := by
    rw [permOrderOne_inv]; exact (permutationGraphIsoInv (permOrderTwo k)).map_rel_iff'
/-- Evaluation of `permOrderOneInvIsoTwoInv k` coincides with `permOrderTwo k`. -/
@[simp] theorem permOrderOneInvIsoTwoInv_apply (k : ℕ) (x : Fin (2 * k)) :
    permOrderOneInvIsoTwoInv k x = permOrderTwo k x := rfl

private lemma permOrderOneInv_adj_consecutivePair {k : ℕ} (i : Fin k) :
    (permutationGraph (permOrderOne k)⁻¹).Adj ⟨2 * i.val, by omega⟩ ⟨2 * i.val + 1, by omega⟩ := by
  rw [permOrderOne_inv, permutationGraph_adj]; refine Or.inl ⟨by simp [Fin.lt_def], ?_⟩
  have := i.isLt; simp only [permOrderTwo, Fin.lt_def]; dsimp; split_ifs <;> omega
private lemma not_permOrderOneInv_adj_of_odd_lt {k : ℕ} {i : Fin k} {w : Fin (2 * k)}
    (hlt : 2 * i.val + 1 < w.val) :
    ¬ (permutationGraph (permOrderOne k)⁻¹).Adj w ⟨2 * i.val + 1, by omega⟩ := by
  rw [permOrderOne_inv, permutationGraph_adj]
  have := i.isLt; have := w.isLt; simp only [permOrderTwo, Fin.lt_def]; dsimp
  rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [omega; (split_ifs at h2 <;> omega)]
/-- The `k`-pair clique partition `{{0, 1}, ..., {2k - 2, 2k - 1}}` of
`permutationGraph (permOrderOne k)⁻¹` (Section 5, line 493). -/
@[expose] def permOrderOnePairsPartition (k : ℕ) :
    CliquePartition (permutationGraph (permOrderOne k)⁻¹) where
  parts := Finset.univ.image consecutivePair
  nonempty _ hX := let ⟨i, _, hi⟩ := mem_image.mp hX; ⟨⟨2 * i.val, by omega⟩, by
    rw [← hi]; simp [consecutivePair_def]⟩
  pairwiseDisjoint _ hX _ hY hne := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX; obtain ⟨j, _, rfl⟩ := mem_image.mp hY
    exact disjoint_left.mpr fun v hvi hvj ↦ hne (congrArg consecutivePair
      (Fin.ext ((mem_consecutivePair_iff.mp hvi).symm.trans (mem_consecutivePair_iff.mp hvj))))
  biUnion_eq_univ := by
    ext v; have hv := v.isLt
    exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_biUnion.mpr ⟨consecutivePair ⟨v.val / 2, by omega⟩,
      mem_image_of_mem _ (mem_univ _), mem_consecutivePair_iff.mpr rfl⟩⟩
  isClique _ hX := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX; intro u hu v hv hne
    rw [mem_coe, consecutivePair_def, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [(hne rfl).elim, permOrderOneInv_adj_consecutivePair i,
      (permOrderOneInv_adj_consecutivePair i).symm, (hne rfl).elim]
/-- The parts of `permOrderOnePairsPartition k` are `{{0, 1}, ..., {2k - 2, 2k - 1}}`. -/
lemma permOrderOnePairsPartition_parts (k : ℕ) :
    (permOrderOnePairsPartition k).parts = Finset.univ.image consecutivePair := rfl
/-- `permOrderOnePairsPartition k` has `k` internal edges. -/
@[simp] theorem edgeCount_permOrderOnePairsPartition (k : ℕ) :
    (permOrderOnePairsPartition k).edgeCount = k := by
  rw [CliquePartition.edgeCount_def, permOrderOnePairsPartition_parts,
    sum_image (fun i _ j _ hij ↦ consecutivePair_injective hij)]; simp [card_consecutivePair]
/-- The `k`-pair clique partition `{{0, 2k - 1}, ..., {k - 1, k}}` of
`permutationGraph (permOrderTwo k)⁻¹` (Section 5, line 493). -/
@[expose] def permOrderTwoPairsPartition (k : ℕ) :
    CliquePartition (permutationGraph (permOrderTwo k)⁻¹) :=
  (permOrderOnePairsPartition k).mapIso (permOrderOneInvIsoTwoInv k)
/-- Definitional expansion of `permOrderTwoPairsPartition`. -/
lemma permOrderTwoPairsPartition_def (k : ℕ) : permOrderTwoPairsPartition k =
    (permOrderOnePairsPartition k).mapIso (permOrderOneInvIsoTwoInv k) := rfl
/-- The parts of `permOrderTwoPairsPartition k` are `{{i, 2k - 1 - i} : i < k}`. -/
theorem permOrderTwoPairsPartition_parts (k : ℕ) :
    (permOrderTwoPairsPartition k).parts = Finset.univ.image (fun i : Fin k ↦
      ({⟨i.val, by omega⟩, ⟨2 * k - 1 - i.val, by omega⟩} : Finset (Fin (2 * k)))) := by
  rw [permOrderTwoPairsPartition_def, parts_mapIso, permOrderOnePairsPartition_parts, image_image]
  refine image_congr fun i _ ↦ ?_; have hi := i.isLt
  have h1 : (permOrderOneInvIsoTwoInv k) ⟨2 * i.val, by omega⟩ = ⟨2 * k - 1 - i.val, by omega⟩ :=
    by rw [permOrderOneInvIsoTwoInv_apply]; ext; dsimp [permOrderTwo]; split_ifs <;> omega
  have h2 : (permOrderOneInvIsoTwoInv k) ⟨2 * i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := by
    rw [permOrderOneInvIsoTwoInv_apply]; ext; dsimp [permOrderTwo]; split_ifs <;> omega
  dsimp only [Function.comp_def]; rw [consecutivePair_def, map_insert, map_singleton]
  change ({(permOrderOneInvIsoTwoInv k) ⟨2 * i.val, _⟩,
      (permOrderOneInvIsoTwoInv k) ⟨2 * i.val + 1, _⟩} : Finset (Fin (2 * k))) = _
  rw [h1, h2, pair_comm]
/-- `permOrderTwoPairsPartition k` has `k` internal edges. -/
@[simp] theorem edgeCount_permOrderTwoPairsPartition (k : ℕ) :
    (permOrderTwoPairsPartition k).edgeCount = k := by
  rw [permOrderTwoPairsPartition_def, CliquePartition.edgeCount_mapIso,
    edgeCount_permOrderOnePairsPartition]
/-- Exact characterization of the online sequential algorithm on
`permutationGraph (permOrderOne k)⁻¹` with ordering `List.finRange (2 * k)` (Section 5, line 493).
-/
theorem isOnlineOrderPartition_permOrderOnePairsPartition_iff {k : ℕ}
    {P : CliquePartition (permutationGraph (permOrderOne k)⁻¹)} :
    IsOnlineOrderPartition (permutationGraph (permOrderOne k)⁻¹) (List.finRange (2 * k)) P ↔
      P = permOrderOnePairsPartition k := by
  let pfx : ℕ → Finset (Finset (Fin (2 * k))) := fun m ↦
    (Finset.univ.filter (fun i : Fin k ↦ i.val < m)).image consecutivePair
  have hnadj : ∀ {m : ℕ} {w : Fin (2 * k)}, 2 * m ≤ w.val →
      ∀ {X}, X ∈ pfx m → ∃ u ∈ X, ¬ (permutationGraph (permOrderOne k)⁻¹).Adj w u := by
    intro m w hw X hX; obtain ⟨i, hi, rfl⟩ := mem_image.mp hX
    exact ⟨⟨2 * i.val + 1, by omega⟩, by simp [consecutivePair_def],
      not_permOrderOneInv_adj_of_odd_lt (by have := (mem_filter.mp hi).2; omega)⟩
  have hprefix : ∀ (m : ℕ) (_ : m ≤ k) (S : Finset (Finset (Fin (2 * k)))),
      IsOnlineOrderFrom (permutationGraph (permOrderOne k)⁻¹) ∅
        ((List.finRange (2 * k)).take (2 * m)) S ↔ S = pfx m := by
    intro m hm S; induction m generalizing S with
    | zero => simp [pfx, eq_comm]
    | succ m ih =>
      have htake : (List.finRange (2 * k)).take (2 * (m + 1)) =
          (List.finRange (2 * k)).take (2 * m) ++ [⟨2 * m, by omega⟩, ⟨2 * m + 1, by omega⟩] := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
          List.take_succ_eq_append_getElem (by simp; omega),
          List.take_succ_eq_append_getElem (by simp; omega), List.append_assoc]; simp
      rw [htake, isOnlineOrderFrom_append]
      let v₀ : Fin (2 * k) := ⟨2 * m, by omega⟩; let v₁ : Fin (2 * k) := ⟨2 * m + 1, by omega⟩
      have hs₀ : ∀ S₁, IsOnlineStep (permutationGraph (permOrderOne k)⁻¹) (pfx m) v₀ S₁ ↔
          S₁ = insert {v₀} (pfx m) := fun _ ↦
        ⟨by rintro (⟨X, hX, ha, _, _⟩ | ⟨_, rfl⟩)
            · obtain ⟨u, hu, hnu⟩ := hnadj (w := v₀) (le_refl (2 * m)) hX
              exact (hnu (ha u hu)).elim
            · rfl, fun h ↦ h ▸ Or.inr ⟨fun _ hX ↦ hnadj (w := v₀) (le_refl (2 * m)) hX, rfl⟩⟩
      have hs₁ : ∀ S₂, IsOnlineStep (permutationGraph (permOrderOne k)⁻¹)
            (insert {v₀} (pfx m)) v₁ S₂ ↔ S₂ = pfx (m + 1) := fun _ ↦ by
        have hv₀ : {v₀} ∉ pfx m := fun hm ↦ by
          obtain ⟨i, _, hi⟩ := mem_image.mp hm; have := congrArg card hi
          rw [card_consecutivePair, card_singleton] at this; omega
        have ha₀ : ∀ u ∈ ({v₀} : Finset (Fin (2 * k))),
            (permutationGraph (permOrderOne k)⁻¹).Adj v₁ u := fun u hu ↦
          (mem_singleton.mp hu) ▸ (permOrderOneInv_adj_consecutivePair ⟨m, hm⟩).symm
        have heq : insert (insert v₁ {v₀}) ((insert {v₀} (pfx m)).erase {v₀}) = pfx (m + 1) := by
          rw [erase_insert hv₀, show insert v₁ ({v₀} : Finset (Fin (2 * k))) =
              consecutivePair ⟨m, hm⟩ by rw [consecutivePair_def, pair_comm]]
          ext X; simp only [pfx, mem_insert, mem_image, mem_filter, mem_univ, true_and]
          exact ⟨by rintro (rfl | ⟨i, him, rfl⟩); exacts [⟨⟨m, hm⟩, by dsimp; omega, rfl⟩,
              ⟨i, by omega, rfl⟩],
            by rintro ⟨i, hi, rfl⟩
               exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun him ↦ Or.inr ⟨i, him, rfl⟩)
                 fun him ↦ Or.inl (by congr 1; exact Fin.ext him)⟩
        refine ⟨?_, fun h ↦ Or.inl ⟨{v₀}, mem_insert_self _ _, ha₀, fun Y hY hYa ↦ ?_,
            h.trans heq.symm⟩⟩
        · rintro (⟨X, hX, ha, _, rfl⟩ | ⟨hn, _⟩)
          · rcases mem_insert.mp hX with rfl | hX'; · exact heq
            obtain ⟨u, hu, hnu⟩ := hnadj (w := v₁) (Nat.le_succ (2 * m)) hX'
            exact (hnu (ha u hu)).elim
          · obtain ⟨u, hu, hnu⟩ := hn {v₀} (mem_insert_self _ _); exact (hnu (ha₀ u hu)).elim
        · rcases mem_insert.mp hY with rfl | hY'; · exact le_rfl
          obtain ⟨u, hu, hnu⟩ := hnadj (w := v₁) (Nat.le_succ (2 * m)) hY'
          exact (hnu (hYa u hu)).elim
      refine ⟨?_, fun h ↦ h ▸ ⟨pfx m, (ih (by omega) _).mpr rfl,
          .cons ((hs₀ _).mpr rfl) (.cons ((hs₁ _).mpr rfl) (.nil _))⟩⟩
      rintro ⟨S₁, h1, h2⟩; rw [ih (by omega)] at h1; subst h1
      rw [isOnlineOrderFrom_cons_iff] at h2; obtain ⟨S₂, h2a, h2b⟩ := h2
      rw [isOnlineOrderFrom_cons_iff] at h2b; obtain ⟨S₃, h3a, h3b⟩ := h2b
      rw [isOnlineOrderFrom_nil_iff] at h3b; rw [h3b] at h3a
      rw [hs₀] at h2a; subst h2a; exact (hs₁ S).mp h3a
  rw [isOnlineOrderPartition_iff,
    ← List.take_of_length_le (show (List.finRange (2 * k)).length ≤
      2 * k by simp), hprefix k le_rfl]
  rw [show pfx k = (permOrderOnePairsPartition k).parts by
    ext X; simp [pfx, permOrderOnePairsPartition_parts]]
  exact ⟨fun h ↦ CliquePartition.ext h, fun h ↦ by rw [h]⟩
/-- The online sequential algorithm on `permutationGraph (permOrderOne k)⁻¹` with ordering
`0, 1, ..., 2k - 1` produces `permOrderOnePairsPartition k` (Section 5, line 493). -/
theorem isOnlineOrderPartition_permOrderOnePairsPartition (k : ℕ) :
    IsOnlineOrderPartition (permutationGraph (permOrderOne k)⁻¹) (List.finRange (2 * k))
      (permOrderOnePairsPartition k) :=
  isOnlineOrderPartition_permOrderOnePairsPartition_iff.mpr rfl
/-- Exact characterization of the online sequential algorithm on
`permutationGraph (permOrderTwo k)⁻¹` with ordering `(List.finRange (2 * k)).map (permOrderTwo k)`.
-/
theorem isOnlineOrderPartition_permOrderTwoPairsPartition_iff {k : ℕ}
    {P : CliquePartition (permutationGraph (permOrderTwo k)⁻¹)} :
    IsOnlineOrderPartition (permutationGraph (permOrderTwo k)⁻¹)
        ((List.finRange (2 * k)).map (permOrderTwo k)) P ↔ P = permOrderTwoPairsPartition k := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩
  · let e := permOrderOneInvIsoTwoInv k
    have hord : ((List.finRange (2 * k)).map (permOrderTwo k)).map e.symm = List.finRange (2 * k) :=
      by rw [List.map_map]; simp [Function.comp_def, ← permOrderOneInvIsoTwoInv_apply, e]
    have hEq := isOnlineOrderPartition_permOrderOnePairsPartition_iff.mp
      (by simpa [hord] using hP.mapIso e.symm)
    have hinv : ∀ Z : Finset (Fin (2 * k)),
        (Z.map e.symm.toEmbedding.toEmbedding).map e.toEmbedding.toEmbedding = Z := fun Z ↦ by
      ext x; simp only [mem_map]
      exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
        fun hx ↦ ⟨e.symm x, ⟨x, hx, rfl⟩, e.apply_symm_apply x⟩⟩
    have hback : (P.mapIso e.symm).mapIso e = P := by
      ext Y; rw [parts_mapIso, parts_mapIso]; simp only [mem_image]
      exact ⟨by rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩; rwa [hinv Z], fun hY ↦ ⟨_, ⟨Y, hY, rfl⟩, hinv Y⟩⟩
    rw [permOrderTwoPairsPartition_def, ← hEq, hback]
  · subst hP; rw [permOrderTwoPairsPartition_def]
    exact (isOnlineOrderPartition_permOrderOnePairsPartition k).mapIso (permOrderOneInvIsoTwoInv k)
/-- The online sequential algorithm on `permutationGraph (permOrderTwo k)⁻¹` with ordering
`π^{(2)}_k(0), ..., π^{(2)}_k(2k - 1)` produces `permOrderTwoPairsPartition k` (Section 5). -/
theorem isOnlineOrderPartition_permOrderTwoPairsPartition (k : ℕ) :
    IsOnlineOrderPartition (permutationGraph (permOrderTwo k)⁻¹)
      ((List.finRange (2 * k)).map (permOrderTwo k)) (permOrderTwoPairsPartition k) :=
  isOnlineOrderPartition_permOrderTwoPairsPartition_iff.mpr rfl
/-- The `(k + 1)`-element clique `{k - 1, k, ..., 2k - 1}` in `permutationGraph (permOrderOne k)`.
-/
@[expose] def permOrderOneLargeClique (k : ℕ) : Finset (Fin (2 * k)) :=
  Finset.univ.filter (fun x : Fin (2 * k) ↦ k - 1 ≤ x.val)
/-- Definitional expansion of `permOrderOneLargeClique`. -/
lemma permOrderOneLargeClique_def (k : ℕ) :
    permOrderOneLargeClique k = Finset.univ.filter (fun x : Fin (2 * k) ↦ k - 1 ≤ x.val) := rfl
/-- `permOrderOneLargeClique k` is a clique in `permutationGraph (permOrderOne k)`. -/
theorem isClique_permOrderOneLargeClique (k : ℕ) :
    (permutationGraph (permOrderOne k)).IsClique
      ((permOrderOneLargeClique k : Finset (Fin (2 * k))) : Set (Fin (2 * k))) := by
  rw [isClique_permutationGraph_iff]; intro i j hi hj hij
  rw [mem_coe, permOrderOneLargeClique_def, mem_filter] at hi hj
  have := i.isLt; have := j.isLt; rw [Fin.lt_def] at hij ⊢
  simp only [permOrderOne]; dsimp; split_ifs <;> omega

private lemma card_filter_ge_fin {k a : ℕ} :
    (Finset.univ.filter (fun x : Fin (2 * k) ↦ a ≤ x.val)).card = 2 * k - a := by
  rw [show (Finset.univ.filter (fun x : Fin (2 * k) ↦ a ≤ x.val)).card =
      (Finset.Ico a (2 * k)).card from card_bij (fun x _ ↦ x.val)
    (fun x hx ↦ mem_Ico.mpr ⟨(mem_filter.mp hx).2, x.isLt⟩) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (mem_Ico.mp hm).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hm).1⟩, rfl⟩),
    Nat.card_Ico]
/-- For `k ≥ 1`, `permOrderOneLargeClique k` has cardinality `k + 1`. -/
theorem card_permOrderOneLargeClique {k : ℕ} (hk : 1 ≤ k) :
    (permOrderOneLargeClique k).card = k + 1 := by
  rw [permOrderOneLargeClique_def, card_filter_ge_fin]; omega
/-- For `k ≥ 1`, `optCliquePartitionEdges (permutationGraph (permOrderOne k)) = (k + 1).choose 2`
(Section 5, line 493). -/
theorem optCliquePartitionEdges_permutationGraph_permOrderOne {k : ℕ} (hk : 1 ≤ k) :
    optCliquePartitionEdges (permutationGraph (permOrderOne k)) = (k + 1).choose 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition (permutationGraph (permOrderOne k))
    rw [← hP]; let E : Finset (Fin (2 * k)) := Finset.univ.filter (fun x ↦ k ≤ x.val)
    have hEcard : E.card = k := by rw [show E.card = 2 * k - k from card_filter_ge_fin]; omega
    refine (P.edgeCount_le_choose_two_of_isIndepSet_compl E ?_).trans (by rw [hEcard])
    intro u v hu hv hadj; have := u.isLt; have := v.isLt
    simp only [E, mem_filter, mem_univ, true_and, not_le] at hu hv
    rw [permutationGraph_adj] at hadj; simp only [permOrderOne, Fin.lt_def] at hadj
    dsimp at hadj; rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs at h2 <;> omega
  · have hne : (permOrderOneLargeClique k).Nonempty := by
      rw [← card_pos, card_permOrderOneLargeClique hk]; omega
    have hle := (CliquePartition.cons (isClique_permOrderOneLargeClique k) hne
      (CliquePartition.singletons _)).edgeCount_le_optCliquePartitionEdges
    rwa [CliquePartition.edgeCount_cons, CliquePartition.edgeCount_singletons, add_zero,
      card_permOrderOneLargeClique hk] at hle
/-- For `k ≥ 1`, `optCliquePartitionEdges (permutationGraph (permOrderTwo k)) = (k + 1).choose 2`
(Section 5, line 493). -/
theorem optCliquePartitionEdges_permutationGraph_permOrderTwo {k : ℕ} (hk : 1 ≤ k) :
    optCliquePartitionEdges (permutationGraph (permOrderTwo k)) = (k + 1).choose 2 := by
  rw [← permOrderOne_inv,
    ← optCliquePartitionEdges_eq_of_iso (permutationGraphIsoInv (permOrderOne k))]
  exact optCliquePartitionEdges_permutationGraph_permOrderOne hk
private lemma lt_choose_succ_two {k : ℕ} (hk : 2 ≤ k) : k < (k + 1).choose 2 := by
  have h1 : Nat.choose 2 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hk
  have h2 : Nat.choose 2 2 = 1 := by decide
  have h3 := choose_succ_two k; omega
/-- For `k ≥ 2`, `(permOrderOnePairsPartition k).edgeCount < optCliquePartitionEdges ...`
(Section 5, line 493). -/
theorem edgeCount_permOrderOnePairsPartition_lt_optCliquePartitionEdges {k : ℕ} (hk : 2 ≤ k) :
    (permOrderOnePairsPartition k).edgeCount <
      optCliquePartitionEdges (permutationGraph (permOrderOne k)⁻¹) := by
  rw [edgeCount_permOrderOnePairsPartition, permOrderOne_inv,
    optCliquePartitionEdges_permutationGraph_permOrderTwo (by omega)]
  exact lt_choose_succ_two hk
/-- For `k ≥ 2`, `permOrderOnePairsPartition k` is not optimal (Section 5, line 493). -/
theorem not_isOptimal_permOrderOnePairsPartition {k : ℕ} (hk : 2 ≤ k) :
    ¬ (permOrderOnePairsPartition k).IsOptimal := by
  rw [CliquePartition.isOptimal_iff]
  exact ne_of_lt (edgeCount_permOrderOnePairsPartition_lt_optCliquePartitionEdges hk)
/-- For `k ≥ 2`, `(permOrderTwoPairsPartition k).edgeCount < optCliquePartitionEdges ...`
(Section 5, line 493). -/
theorem edgeCount_permOrderTwoPairsPartition_lt_optCliquePartitionEdges {k : ℕ} (hk : 2 ≤ k) :
    (permOrderTwoPairsPartition k).edgeCount <
      optCliquePartitionEdges (permutationGraph (permOrderTwo k)⁻¹) := by
  rw [edgeCount_permOrderTwoPairsPartition, permOrderTwo_inv,
    optCliquePartitionEdges_permutationGraph_permOrderOne (by omega)]
  exact lt_choose_succ_two hk
/-- For `k ≥ 2`, `permOrderTwoPairsPartition k` is not optimal (Section 5, line 493). -/
theorem not_isOptimal_permOrderTwoPairsPartition {k : ℕ} (hk : 2 ≤ k) :
    ¬ (permOrderTwoPairsPartition k).IsOptimal := by
  rw [CliquePartition.isOptimal_iff]
  exact ne_of_lt (edgeCount_permOrderTwoPairsPartition_lt_optCliquePartitionEdges hk)
end SequentialOrderingFamilies
end Papers.arxiv_2505_00922
