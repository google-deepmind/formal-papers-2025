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

public import Papers.arxiv_2505_00922.Greedy
public import PaperLib.Combinatorics.SimpleGraph.BiconvexBipartite.Permutation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Permutation Graphs, Cograph Embedding, and Smart Greedy Clique Partitioning

Formalization of permutation-graph position/value duality, the decreasing-subsequence clique
characterization, the containment of finite cographs in permutation graphs, the `4`-vertex path
counterexample `[3, 1, 4, 2]` to `Greedy`, and Algorithm 2 (`Smart Greedy`) from Galesi, Huynh,
Patey, and Ranjbar (`arXiv:2505.00922v2`, Section 2 lines 275–288 and Section 5 lines 382–443).
All results are proved under standard Lean axioms.

## Main declarations

* `permutationGraphIsoInv`, `permutationGraphIsoInv_apply`, `permutationGraphIsoInv_symm`,
  `isClique_permutationGraph_iff`, `isPermutationGraph_of_isCograph`:
  position-to-value isomorphism `permutationGraph π ≃g permutationGraph π⁻¹`, decreasing-subsequence
  characterization of cliques in `permutationGraph π`, and proof that every finite cograph is a
  permutation graph.
* `permPathFour`, `permPathFourGraph`, `permPathFourGraphIso`,
  `isPermutationGraph_permPathFourGraph`, `permPathFourGraph_edgeFinset`,
  `card_edgeFinset_permPathFourGraph`, `not_isClusterGraph_permPathFourGraph`,
  `cliqueNum_permPathFourGraph`, `isMaximumClique_permPathFourGraph_iff`,
  `permPathFourOptPartition`, `optCliquePartitionEdges_permPathFourGraph`,
  `isOptimal_permPathFourOptPartition`, `permPathFourSuboptPartition`,
  `edgeCount_permPathFourSuboptPartition`, `not_isOptimal_permPathFourSuboptPartition`,
  `isGreedyPartition_permPathFourSuboptPartition`:
  the `4`-vertex path permutation graph represented by `[3, 1, 4, 2]` and the proof that `Greedy`
  can select the middle edge `{1, 2}` (1-indexed `{2, 3}`) and produce a suboptimal clique
  partition with `1 < 2` internal edges.
* `IsSmartGreedyMaxClique`, `exists_isSmartGreedyMaxClique`, `IsSmartGreedyPartition`,
  `isSmartGreedyPartition_iff_of_nonempty`, `exists_isSmartGreedyPartition`,
  `IsSmartGreedyPartition.isGreedyPartition`, `cutSize_permPathFourGraph_maxCliques`,
  `isSmartGreedyMaxClique_permPathFourGraph_iff`,
  `isOptimal_of_isSmartGreedyPartition_permPathFourGraph`:
  Algorithm 2 (`Smart Greedy`), existence of smart-greedy clique partitions for every finite
  graph, inclusion in `IsGreedyPartition`, and optimality of `Smart Greedy` on `permPathFourGraph`.

## Source correspondence

* Section 2 (lines 275–288, permutation graph `G_π`):
  `permutationGraphIsoInv` (on canonical `SimpleGraph.permutationGraph` and
  `SimpleGraph.IsPermutationGraph`).
* Section 5 (line 385, cliques in `G_π` and cograph inclusion):
  `isClique_permutationGraph_iff`, `isPermutationGraph_of_isCograph`.
* Section 5 (lines 387–410, `4`-vertex path `[3, 1, 4, 2]` counterexample for `Greedy`):
  `permPathFour`, `permPathFourGraph`, `isMaximumClique_permPathFourGraph_iff`,
  `permPathFourOptPartition`, `optCliquePartitionEdges_permPathFourGraph`,
  `permPathFourSuboptPartition`, `isGreedyPartition_permPathFourSuboptPartition`,
  `not_isOptimal_permPathFourSuboptPartition`.
* Section 5 (lines 411–443, Algorithm 2 `Smart Greedy` and optimality on the `4`-vertex path):
  `IsSmartGreedyMaxClique`, `IsSmartGreedyPartition`, `exists_isSmartGreedyPartition`,
  `IsSmartGreedyPartition.isGreedyPartition`,
  `isOptimal_of_isSmartGreedyPartition_permPathFourGraph`.

## Formalization Notes

* Section 2 (lines 285–287) & Section 5 (lines 387–443): Line 285 defines the edge set of `G_π`
  by `E(G_π) = {{i, j} : i < j and π(i) > π(j)}` (indexing vertices by positions `i, j ∈ [n]`),
  whereas line 287 rephrases this as "`i < j` but `i` appears after `j` in the permutation
  sequence `[π(1), ..., π(n)]`" (which indexes vertices by values `i, j ∈ [n]` with position
  order `π⁻¹(i) > π⁻¹(j)`, i.e., `G_{π⁻¹}` under line 285). The map `i ↦ π(i)` is a canonical
  graph isomorphism `permutationGraphIsoInv π : permutationGraph π ≃g permutationGraph π⁻¹`
  between the two conventions. Because the diagrams and vertex sets in Section 5 label vertices
  by their values in `[π(1), ..., π(n)]`, `permPathFourGraph` is defined as
  `permutationGraph permPathFour⁻¹` so that vertex labels coincide directly with the paper's
  diagram (up to `0`-indexing), while `permPathFourGraphIso` provides the isomorphism with
  `permutationGraph permPathFour`.
-/

public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

universe u

/-! ### Permutation graphs `G_π`, cliques, and cograph inclusion -/

section PermutationGraphs

/-- The permutation `π` itself defines a canonical graph isomorphism between the position-indexed
permutation graph `permutationGraph π` and the value-indexed permutation graph
`permutationGraph π⁻¹` (Section 2, lines 285–287). -/
@[expose] def permutationGraphIsoInv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permutationGraph π ≃g permutationGraph π⁻¹ where
  toEquiv := π
  map_rel_iff' {i j} := by
    simp only [Equiv.Perm.coe_inv, permutationGraph_adj, Equiv.symm_apply_apply]
    tauto

/-- Evaluation of `permutationGraphIsoInv π` on a vertex `i : Fin n`. -/
@[simp]
theorem permutationGraphIsoInv_apply {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    permutationGraphIsoInv π i = π i :=
  rfl

/-- The inverse of `permutationGraphIsoInv π` is `permutationGraphIsoInv π⁻¹`. -/
@[simp]
theorem permutationGraphIsoInv_symm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permutationGraphIsoInv π).symm = permutationGraphIsoInv π⁻¹ := by
  ext i
  rfl

/-- Decreasing-subsequence characterization of cliques in `permutationGraph π` (Section 5,
line 385): a vertex subset `S ⊆ Fin n` is a clique in `permutationGraph π` if and only if `π` is
strictly decreasing on `S`. -/
theorem isClique_permutationGraph_iff {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Set (Fin n)} :
    (permutationGraph π).IsClique S ↔
      ∀ ⦃i j : Fin n⦄, i ∈ S → j ∈ S → i < j → π j < π i := by
  refine ⟨fun hS i j hi hj hij ↦ ?_, fun h i hi j hj hne ↦ ?_⟩
  · have hadj := (permutationGraph_adj π i j).mp (hS hi hj (ne_of_lt hij))
    exact hadj.elim And.right (fun ⟨hji, _⟩ ↦ (lt_asymm hij hji).elim)
  · rw [permutationGraph_adj]
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl ⟨hij, h hi hj hij⟩
    · exact Or.inr ⟨hji, h hj hi hji⟩

private lemma castAdd_lt_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i < Fin.natAdd m j := by
  rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
  omega

private lemma not_natAdd_lt_castAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    ¬ Fin.natAdd m j < Fin.castAdd n i :=
  not_lt.mpr (castAdd_lt_natAdd i j).le

private lemma castAdd_lt_castAdd_iff {m n : ℕ} (i i' : Fin m) :
    Fin.castAdd n i < Fin.castAdd n i' ↔ i < i' := by
  simp only [Fin.lt_def, Fin.val_castAdd]

private lemma natAdd_lt_natAdd_iff {m n : ℕ} (j j' : Fin n) :
    Fin.natAdd m j < Fin.natAdd m j' ↔ j < j' := by
  simp only [Fin.lt_def, Fin.val_natAdd]
  omega

private def permSum {m n : ℕ} (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr π₁ π₂).trans finSumFinEquiv)

private def permutationGraphSumIso {m n : ℕ} (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n)) :
    permutationGraph π₁ ⊕g permutationGraph π₂ ≃g permutationGraph (permSum π₁ π₂) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {x y} := by
    simp only [permutationGraph_adj, permSum, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        simp only [SimpleGraph.sum_adj, Equiv.sumCongr_apply, Sum.map_inl,
          finSumFinEquiv_apply_left, castAdd_lt_castAdd_iff, ← permutationGraph_adj]
      | inr j' =>
        simp only [SimpleGraph.sum_adj, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, not_natAdd_lt_castAdd,
          and_false, false_and, or_self]
    | inr j =>
      cases y with
      | inl i' =>
        simp only [SimpleGraph.sum_adj, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, not_natAdd_lt_castAdd,
          and_false, false_and, or_self]
      | inr j' =>
        simp only [SimpleGraph.sum_adj, Equiv.sumCongr_apply, Sum.map_inr,
          finSumFinEquiv_apply_right, natAdd_lt_natAdd_iff, ← permutationGraph_adj]

private def permJoin {m n : ℕ} (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr π₁ π₂).trans
      ((Equiv.sumComm (Fin m) (Fin n)).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_comm n m)))))

private def permutationGraphJoinIso {m n : ℕ} (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n)) :
    (permutationGraph π₁).join (permutationGraph π₂) ≃g permutationGraph (permJoin π₁ π₂) where
  toEquiv := finSumFinEquiv
  map_rel_iff' {x y} := by
    simp only [permutationGraph_adj, permJoin, Equiv.trans_apply, Equiv.symm_apply_apply]
    cases x with
    | inl i =>
      cases y with
      | inl i' =>
        simp [SimpleGraph.join_adj, castAdd_lt_castAdd_iff, ← permutationGraph_adj]
      | inr j' =>
        simp only [SimpleGraph.join_adj]
        refine iff_of_true (Or.inl ⟨castAdd_lt_natAdd i j', ?_⟩) (by simp)
        rw [Fin.lt_def]
        simp
        omega
    | inr j =>
      cases y with
      | inl i' =>
        simp only [SimpleGraph.join_adj]
        refine iff_of_true (Or.inr ⟨castAdd_lt_natAdd i' j, ?_⟩) (by simp)
        rw [Fin.lt_def]
        simp
        omega
      | inr j' =>
        simp [SimpleGraph.join_adj, castAdd_lt_castAdd_iff, ← permutationGraph_adj]

private lemma exists_fin_perm_iso_of_isCotree {V : Type u} {G : SimpleGraph V}
    (h : G.IsCotree) :
    Finite V → ∃ (n : ℕ) (π : Equiv.Perm (Fin n)), Nonempty (G ≃g permutationGraph π) := by
  induction h with
  | @of_subsingleton W _ H =>
    intro _
    cases nonempty_fintype W
    have hcard : Fintype.card W ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr ‹_›
    have hsubFin : Subsingleton (Fin (Fintype.card W)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by simpa using hcard)
    refine ⟨Fintype.card W, Equiv.refl _, ⟨{ toEquiv := Fintype.equivFin W, map_rel_iff' := ?_ }⟩⟩
    intro u v
    rw [Subsingleton.elim u v]
    simp
  | @sum W₁ W₂ H₁ H₂ _ _ ih₁ ih₂ =>
    intro _
    have : Finite W₁ := Finite.of_injective (Sum.inl : W₁ → W₁ ⊕ W₂) Sum.inl_injective
    have : Finite W₂ := Finite.of_injective (Sum.inr : W₂ → W₁ ⊕ W₂) Sum.inr_injective
    obtain ⟨m, π₁, ⟨e₁⟩⟩ := ih₁ ‹_›
    obtain ⟨n, π₂, ⟨e₂⟩⟩ := ih₂ ‹_›
    exact ⟨m + n, permSum π₁ π₂, ⟨(Iso.sumCongr e₁ e₂).trans (permutationGraphSumIso π₁ π₂)⟩⟩
  | @join W₁ W₂ H₁ H₂ _ _ ih₁ ih₂ =>
    intro _
    have : Finite W₁ := Finite.of_injective (Sum.inl : W₁ → W₁ ⊕ W₂) Sum.inl_injective
    have : Finite W₂ := Finite.of_injective (Sum.inr : W₂ → W₁ ⊕ W₂) Sum.inr_injective
    obtain ⟨m, π₁, ⟨e₁⟩⟩ := ih₁ ‹_›
    obtain ⟨n, π₂, ⟨e₂⟩⟩ := ih₂ ‹_›
    exact ⟨m + n, permJoin π₁ π₂, ⟨(Iso.joinCongr e₁ e₂).trans (permutationGraphJoinIso π₁ π₂)⟩⟩
  | @of_iso W₁ W₂ H₁ H₂ e _ ih =>
    intro _
    have : Finite W₁ := Finite.of_equiv W₂ e.toEquiv.symm
    obtain ⟨n, π, ⟨e₁⟩⟩ := ih ‹_›
    exact ⟨n, π, ⟨e.symm.trans e₁⟩⟩

/-- Every finite cograph is a permutation graph (Section 5, line 385). -/
theorem isPermutationGraph_of_isCograph {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsCograph) : G.IsPermutationGraph := by
  obtain ⟨n, π, ⟨e⟩⟩ := exists_fin_perm_iso_of_isCotree hG.isCotree ‹_›
  exact e.isPermutationGraph_iff.mpr (isPermutationGraph_permutationGraph π)

end PermutationGraphs

private instance instDecidableIsCliqueFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Decidable (G.IsClique (X : Set V)) :=
  decidable_of_iff (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.Adj u v)
    ⟨fun h _ hu _ hv hne ↦ h _ hu _ hv hne, fun h _ hu _ hv hne ↦ h hu hv hne⟩

private instance instDecidableIsMaximumClique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    Decidable (G.IsMaximumClique X) :=
  decidable_of_iff
    (G.IsClique (X : Set V) ∧ ∀ Y : Finset V, G.IsClique (Y : Set V) → Y.card ≤ X.card)
    isMaximumClique_iff.symm

/-! ### Section 5: 4-vertex path counterexample for `Greedy` (`[3, 1, 4, 2]`) -/

section FourVertexPathCounterexample

/-- The permutation `π = [3, 1, 4, 2] ∈ S₄`, represented on `0`-indexed `Fin 4` by
`0 ↦ 2, 1 ↦ 0, 2 ↦ 3, 3 ↦ 1` (Section 5, line 387). -/
@[expose] def permPathFour : Equiv.Perm (Fin 4) where
  toFun := fun | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1
  invFun := fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  left_inv := by decide
  right_inv := by decide

/-- The `4`-vertex path permutation graph `1 - 3 - 2 - 4` (`0`-indexed `0 - 2 - 1 - 3`) associated
to `[3, 1, 4, 2]` (Section 5, lines 387–405). -/
abbrev permPathFourGraph : SimpleGraph (Fin 4) :=
  permutationGraph permPathFour⁻¹

/-- `permPathFourGraph` is canonically isomorphic to `permutationGraph permPathFour`. -/
def permPathFourGraphIso : permutationGraph permPathFour ≃g permPathFourGraph :=
  permutationGraphIsoInv permPathFour

/-- `permPathFourGraph` is a permutation graph. -/
theorem isPermutationGraph_permPathFourGraph : permPathFourGraph.IsPermutationGraph :=
  isPermutationGraph_permutationGraph _

/-- The edge set of `permPathFourGraph` consists of the three edges `{0, 2}`, `{1, 2}`, and
`{1, 3}` (1-indexed `{1, 3}`, `{2, 3}`, `{2, 4}`, matching the TikZ diagram on lines 389–405). -/
theorem permPathFourGraph_edgeFinset :
    permPathFourGraph.edgeFinset = {s(0, 2), s(1, 2), s(1, 3)} := by
  decide

/-- `permPathFourGraph` has `3` edges. -/
theorem card_edgeFinset_permPathFourGraph : permPathFourGraph.edgeFinset.card = 3 := by
  decide

/-- `permPathFourGraph` is not a cluster graph. -/
theorem not_isClusterGraph_permPathFourGraph : ¬ permPathFourGraph.IsClusterGraph := by
  decide

/-- The clique number of `permPathFourGraph` is `2`. -/
theorem cliqueNum_permPathFourGraph : permPathFourGraph.cliqueNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, hX⟩ := exists_isMaximumClique permPathFourGraph
    rw [← permPathFourGraph.maximumClique_card_eq_cliqueNum X hX]
    revert X hX
    decide
  · have hcl : permPathFourGraph.IsClique (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      decide
    simpa using hcl.card_le_cliqueNum

/-- The maximum cliques of `permPathFourGraph` are `{0, 2}`, `{1, 2}`, and `{1, 3}`
(1-indexed `{1, 3}`, `{2, 3}`, `{2, 4}`; Section 5, line 409). -/
theorem isMaximumClique_permPathFourGraph_iff {X : Finset (Fin 4)} :
    permPathFourGraph.IsMaximumClique X ↔ X = {0, 2} ∨ X = {1, 2} ∨ X = {1, 3} := by
  revert X
  decide

/-- The optimal clique partition `Y = {{0, 2}, {1, 3}}` (1-indexed `{{1, 3}, {2, 4}}`) of
`permPathFourGraph` (Section 5, line 408). -/
@[expose] def permPathFourOptPartition : CliquePartition permPathFourGraph where
  parts := {{0, 2}, {1, 3}}
  nonempty := by
    change ∀ X ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))), X.Nonempty
    decide
  pairwiseDisjoint := by
    change ∀ X ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))),
      ∀ Y ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))), X ≠ Y → Disjoint X Y
    decide
  biUnion_eq_univ := by decide
  isClique := by
    change ∀ X ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))),
      permPathFourGraph.IsClique (X : Set (Fin 4))
    decide

/-- `permPathFourOptPartition` has `2` internal edges. -/
@[simp]
theorem edgeCount_permPathFourOptPartition : permPathFourOptPartition.edgeCount = 2 := by
  decide

/-- The optimal clique partition of `permPathFourGraph` has `2` internal edges. -/
theorem optCliquePartitionEdges_permPathFourGraph :
    optCliquePartitionEdges permPathFourGraph = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition permPathFourGraph
    rw [← hP]
    by_contra! hgt
    have hsum := P.edgeCount_add_deletedEdgeCount
    rw [card_edgeFinset_permPathFourGraph] at hsum
    have hdel : P.deletedEdgeCount = 0 := by omega
    exact not_isClusterGraph_permPathFourGraph (P.isClusterGraph_of_deletedEdgeCount_eq_zero hdel)
  · simpa using permPathFourOptPartition.edgeCount_le_optCliquePartitionEdges

/-- `permPathFourOptPartition` is an optimal clique partition of `permPathFourGraph`. -/
theorem isOptimal_permPathFourOptPartition : permPathFourOptPartition.IsOptimal := by
  rw [CliquePartition.isOptimal_iff, edgeCount_permPathFourOptPartition,
    optCliquePartitionEdges_permPathFourGraph]

/-- The suboptimal greedy clique partition `X = {{0}, {1, 2}, {3}}` (1-indexed
`{{1}, {2, 3}, {4}}`) of `permPathFourGraph` obtained when `Greedy` selects `{1, 2}` in its first
iteration (Section 5, line 409). -/
@[expose] def permPathFourSuboptPartition : CliquePartition permPathFourGraph where
  parts := {{0}, {1, 2}, {3}}
  nonempty := by
    change ∀ X ∈ ({{0}, {1, 2}, {3}} : Finset (Finset (Fin 4))), X.Nonempty
    decide
  pairwiseDisjoint := by
    change ∀ X ∈ ({{0}, {1, 2}, {3}} : Finset (Finset (Fin 4))),
      ∀ Y ∈ ({{0}, {1, 2}, {3}} : Finset (Finset (Fin 4))), X ≠ Y → Disjoint X Y
    decide
  biUnion_eq_univ := by decide
  isClique := by
    change ∀ X ∈ ({{0}, {1, 2}, {3}} : Finset (Finset (Fin 4))),
      permPathFourGraph.IsClique (X : Set (Fin 4))
    decide

/-- `permPathFourSuboptPartition` has only `1` internal edge. -/
@[simp]
theorem edgeCount_permPathFourSuboptPartition : permPathFourSuboptPartition.edgeCount = 1 := by
  decide

/-- `permPathFourSuboptPartition` is not an optimal clique partition of `permPathFourGraph`. -/
theorem not_isOptimal_permPathFourSuboptPartition : ¬ permPathFourSuboptPartition.IsOptimal := by
  rw [CliquePartition.isOptimal_iff, edgeCount_permPathFourSuboptPartition,
    optCliquePartitionEdges_permPathFourGraph]
  decide

/-- `permPathFourSuboptPartition` is a valid output of `Greedy` (`Algorithm 1`) on
`permPathFourGraph`, obtained by choosing the middle edge `{1, 2}` first (Section 5, line 409). -/
theorem isGreedyPartition_permPathFourSuboptPartition :
    IsGreedyPartition permPathFourGraph permPathFourSuboptPartition := by
  let X₁ : Finset (Fin 4) := {1, 2}
  have hX₁ : permPathFourGraph.IsMaximumClique X₁ := by decide
  have : Nonempty {v : Fin 4 | v ∉ X₁} := ⟨⟨0, by decide⟩⟩
  let G₁ := permPathFourGraph.induce {v : Fin 4 | v ∉ X₁}
  let X₂ : Finset {v : Fin 4 | v ∉ X₁} := {⟨0, by decide⟩}
  have hX₂ : G₁.IsMaximumClique X₂ := by decide
  have : Nonempty {w : {v : Fin 4 | v ∉ X₁} | w ∉ X₂} := ⟨⟨⟨3, by decide⟩, by decide⟩⟩
  let G₂ := G₁.induce {w : {v : Fin 4 | v ∉ X₁} | w ∉ X₂}
  let X₃ : Finset {w : {v : Fin 4 | v ∉ X₁} | w ∉ X₂} := {⟨⟨3, by decide⟩, by decide⟩}
  have hX₃ : G₂.IsMaximumClique X₃ := by decide
  let G₃ := G₂.induce {z : {w : {v : Fin 4 | v ∉ X₁} | w ∉ X₂} | z ∉ X₃}
  have hemp : IsEmpty {z : {w : {v : Fin 4 | v ∉ X₁} | w ∉ X₂} | z ∉ X₃} :=
    Fintype.card_eq_zero_iff.mp (by decide)
  have hEq : CliquePartition.cons hX₁.isClique (nonempty_of_isMaximumClique hX₁)
      (CliquePartition.cons hX₂.isClique (nonempty_of_isMaximumClique hX₂)
        (CliquePartition.cons hX₃.isClique (nonempty_of_isMaximumClique hX₃)
          (CliquePartition.singletons G₃))) = permPathFourSuboptPartition := by
    ext Y
    simp only [CliquePartition.mem_cons_parts_iff, CliquePartition.mem_singletons_parts_iff]
    dsimp only [G₃, G₂, G₁, X₃, X₂, X₁]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨Z, rfl | ⟨W, rfl | ⟨U, ⟨z, rfl⟩, rfl⟩, rfl⟩, rfl⟩)
      · decide
      · decide
      · decide
      · exact (hemp.false z).elim
    · intro hY
      have hcases : Y = {0} ∨ Y = {1, 2} ∨ Y = {3} := by
        revert Y hY
        decide
      rcases hcases with rfl | rfl | rfl
      · exact Or.inr ⟨{⟨0, by decide⟩}, Or.inl rfl, by simp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨{⟨3, by decide⟩},
          Or.inr ⟨{⟨⟨3, by decide⟩, by decide⟩}, Or.inl rfl, by simp⟩, by simp⟩
  rw [← hEq]
  exact .cons hX₁ (.cons hX₂ (.cons hX₃ (.empty G₃ _)))

end FourVertexPathCounterexample

/-! ### Section 5: Algorithm 2 (`Smart Greedy`, lines 411–443) -/

section SmartGreedy

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A finite vertex set `X` is a *smart-greedy maximum clique* of `G` if `X` is a maximum clique
of `G` that minimizes the cut boundary size `|δ(X)| = cutSize G X` among all maximum cliques of `G`
(Algorithm 2, lines 412, 430–432). -/
@[expose] def IsSmartGreedyMaxClique (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Prop :=
  G.IsMaximumClique X ∧ ∀ Y : Finset V, G.IsMaximumClique Y → cutSize G X ≤ cutSize G Y

/-- Definitional expansion of `IsSmartGreedyMaxClique`. -/
lemma isSmartGreedyMaxClique_def (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    IsSmartGreedyMaxClique G X =
      (G.IsMaximumClique X ∧ ∀ Y : Finset V, G.IsMaximumClique Y → cutSize G X ≤ cutSize G Y) :=
  rfl

/-- Logical characterization of `IsSmartGreedyMaxClique`. -/
@[simp, grind =]
theorem isSmartGreedyMaxClique_iff {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V} :
    IsSmartGreedyMaxClique G X ↔
      G.IsMaximumClique X ∧ ∀ Y : Finset V, G.IsMaximumClique Y → cutSize G X ≤ cutSize G Y :=
  Iff.rfl

/-- Every smart-greedy maximum clique is a maximum clique. -/
theorem IsSmartGreedyMaxClique.isMaximumClique {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hX : IsSmartGreedyMaxClique G X) : G.IsMaximumClique X :=
  hX.1

/-- Every smart-greedy maximum clique is a clique. -/
theorem IsSmartGreedyMaxClique.isClique {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hX : IsSmartGreedyMaxClique G X) : G.IsClique (X : Set V) :=
  hX.1.isClique

/-- In a finite nonempty graph, every smart-greedy maximum clique is nonempty. -/
theorem IsSmartGreedyMaxClique.nonempty [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hX : IsSmartGreedyMaxClique G X) : X.Nonempty :=
  nonempty_of_isMaximumClique hX.1

/-- A smart-greedy maximum clique has cut size at most that of any other maximum clique. -/
theorem IsSmartGreedyMaxClique.cutSize_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hX : IsSmartGreedyMaxClique G X) (hY : G.IsMaximumClique Y) :
    cutSize G X ≤ cutSize G Y :=
  hX.2 Y hY

/-- Every finite simple graph admits a smart-greedy maximum clique. -/
theorem exists_isSmartGreedyMaxClique (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ X : Finset V, IsSmartGreedyMaxClique G X := by
  let M : Finset (Finset V) := Finset.univ.filter G.IsMaximumClique
  obtain ⟨X₀, hX₀⟩ := exists_isMaximumClique G
  have hMne : M.Nonempty := ⟨X₀, Finset.mem_filter.mpr ⟨Finset.mem_univ X₀, hX₀⟩⟩
  have hmem := Finset.min'_mem (M.image (cutSize G)) (hMne.image (cutSize G))
  obtain ⟨X, hXM, hmin⟩ := Finset.mem_image.mp hmem
  refine ⟨X, (Finset.mem_filter.mp hXM).2, fun Y hY ↦ ?_⟩
  rw [hmin]
  exact Finset.min'_le _ _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ Y, hY⟩))

/-- Inductive predicate characterizing the clique partitions of `G` that can be output by a run
of Algorithm 2 (`Smart Greedy`, Section 5, lines 418–441): at each step on a nonempty graph,
`Smart Greedy` selects a maximum clique `X` with `|δ(X)| = cutSize G X` minimum and recurses on
`G - X`. -/
inductive IsSmartGreedyPartition :
    {W : Type u} → [Fintype W] → [DecidableEq W] →
      (G : SimpleGraph W) → [DecidableRel G.Adj] → CliquePartition G → Prop
  | empty {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      [IsEmpty W] (P : CliquePartition G) :
      IsSmartGreedyPartition G P
  | cons {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]
      [Nonempty W] {X : Finset W} (hX : IsSmartGreedyMaxClique G X)
      {P' : CliquePartition (G.induce {v : W | v ∉ X})}
      (hP' : IsSmartGreedyPartition (G.induce {v : W | v ∉ X}) P') :
      IsSmartGreedyPartition G
        (CliquePartition.cons hX.isClique hX.nonempty P')

/-- Unfolding characterization of `IsSmartGreedyPartition` on a nonempty finite vertex type. -/
theorem isSmartGreedyPartition_iff_of_nonempty [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : CliquePartition G) :
    IsSmartGreedyPartition G P ↔
      ∃ (X : Finset V) (hX : IsSmartGreedyMaxClique G X)
        (P' : CliquePartition (G.induce {v : V | v ∉ X})),
        IsSmartGreedyPartition (G.induce {v : V | v ∉ X}) P' ∧
          P = CliquePartition.cons hX.isClique hX.nonempty P' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | empty => exact (not_isEmpty_of_nonempty V ‹_›).elim
    | cons hX hP' => exact ⟨_, hX, _, hP', rfl⟩
  · rintro ⟨X, hX, P', hP', rfl⟩
    exact .cons hX hP'

/-- Every finite simple graph admits a smart-greedy clique partition. -/
theorem exists_isSmartGreedyPartition (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : CliquePartition G, IsSmartGreedyPartition G P := by
  suffices ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W = n →
      ∃ P : CliquePartition H, IsSmartGreedyPartition H P by
    exact this (Fintype.card V) G rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H _ hcard
    by_cases hne : Nonempty W
    · obtain ⟨X, hX⟩ := exists_isSmartGreedyMaxClique H
      obtain ⟨v₀, hv₀⟩ := hX.nonempty
      have hlt : Fintype.card {v : W | v ∉ X} < n := by
        rw [← hcard]
        refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (b := v₀) ?_
        rintro ⟨⟨v, hv⟩, hEq⟩
        dsimp at hEq
        exact hv (hEq ▸ hv₀)
      obtain ⟨P', hP'⟩ := ih (Fintype.card {v : W | v ∉ X}) hlt
        (H.induce {v : W | v ∉ X}) rfl
      exact ⟨CliquePartition.cons hX.isClique hX.nonempty P', .cons hX hP'⟩
    · rw [not_nonempty_iff] at hne
      exact ⟨CliquePartition.singletons H, .empty H _⟩

/-- Every smart-greedy clique partition is a greedy clique partition (`Algorithm 1`). -/
theorem IsSmartGreedyPartition.isGreedyPartition {G : SimpleGraph V} [DecidableRel G.Adj]
    {P : CliquePartition G} (hP : IsSmartGreedyPartition G P) :
    IsGreedyPartition G P := by
  induction hP with
  | empty H Q => exact .empty H Q
  | cons hX _ ih => exact .cons hX.isMaximumClique ih

/-- Cut sizes of the three maximum cliques `{0, 2}`, `{1, 3}`, and `{1, 2}` of
`permPathFourGraph`: the endpoint edges `{0, 2}` and `{1, 3}` have cut size `1`, whereas the
middle edge `{1, 2}` has cut size `2`. -/
theorem cutSize_permPathFourGraph_maxCliques :
    cutSize permPathFourGraph {0, 2} = 1 ∧
      cutSize permPathFourGraph {1, 3} = 1 ∧
      cutSize permPathFourGraph {1, 2} = 2 := by
  decide

/-- The smart-greedy maximum cliques of `permPathFourGraph` are exclusively `{0, 2}` and `{1, 3}`
(1-indexed `{1, 3}` and `{2, 4}`). -/
theorem isSmartGreedyMaxClique_permPathFourGraph_iff {X : Finset (Fin 4)} :
    IsSmartGreedyMaxClique permPathFourGraph X ↔ X = {0, 2} ∨ X = {1, 3} := by
  rw [isSmartGreedyMaxClique_iff, isMaximumClique_permPathFourGraph_iff]
  obtain ⟨hc02, hc13, hc12⟩ := cutSize_permPathFourGraph_maxCliques
  refine ⟨fun ⟨hmax, hmin⟩ ↦ ?_, ?_⟩
  · rcases hmax with rfl | rfl | rfl
    · exact Or.inl rfl
    · have hle := hmin {0, 2} (isMaximumClique_permPathFourGraph_iff.mpr (Or.inl rfl))
      omega
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inl rfl, fun Y hY ↦ ?_⟩
      rcases isMaximumClique_permPathFourGraph_iff.mp hY with rfl | rfl | rfl <;> omega
    · refine ⟨Or.inr (Or.inr rfl), fun Y hY ↦ ?_⟩
      rcases isMaximumClique_permPathFourGraph_iff.mp hY with rfl | rfl | rfl <;> omega

/-- On the `4`-vertex path `permPathFourGraph`, every clique partition output by `Smart Greedy` is
optimal (Section 5, line 443). -/
theorem isOptimal_of_isSmartGreedyPartition_permPathFourGraph
    {P : CliquePartition permPathFourGraph}
    (hP : IsSmartGreedyPartition permPathFourGraph P) :
    P.IsOptimal := by
  rw [CliquePartition.isOptimal_iff, optCliquePartitionEdges_permPathFourGraph]
  have hle : P.edgeCount ≤ 2 := by
    rw [← optCliquePartitionEdges_permPathFourGraph]
    exact P.edgeCount_le_optCliquePartitionEdges
  cases hP with
  | empty => exact (not_isEmpty_of_nonempty (Fin 4) ‹_›).elim
  | @cons _ _ _ _ _ _ X hX P' hP' =>
    rw [CliquePartition.edgeCount_cons] at hle ⊢
    rcases isSmartGreedyMaxClique_permPathFourGraph_iff.mp hX with hXeq | hXeq
    · subst hXeq
      have hne' : Nonempty {v : Fin 4 | v ∉ ({0, 2} : Finset (Fin 4))} :=
        ⟨⟨1, by decide⟩⟩
      cases hP' with
      | empty => exact (not_isEmpty_of_nonempty _ ‹_›).elim
      | @cons _ _ _ _ _ _ Y hY P'' hP'' =>
        rw [CliquePartition.edgeCount_cons] at hle ⊢
        have hYmax := hY.isMaximumClique
        have hYcard : Y.card.choose 2 = 1 := by
          clear hY hP'' P'' hle
          revert Y hYmax
          decide
        have hXcard : ({0, 2} : Finset (Fin 4)).card.choose 2 = 1 := by decide
        rw [hXcard, hYcard] at hle ⊢
        omega
    · subst hXeq
      have hne' : Nonempty {v : Fin 4 | v ∉ ({1, 3} : Finset (Fin 4))} :=
        ⟨⟨0, by decide⟩⟩
      cases hP' with
      | empty => exact (not_isEmpty_of_nonempty _ ‹_›).elim
      | @cons _ _ _ _ _ _ Y hY P'' hP'' =>
        rw [CliquePartition.edgeCount_cons] at hle ⊢
        have hYmax := hY.isMaximumClique
        have hYcard : Y.card.choose 2 = 1 := by
          clear hY hP'' P'' hle
          revert Y hYmax
          decide
        have hXcard : ({1, 3} : Finset (Fin 4)).card.choose 2 = 1 := by decide
        rw [hXcard, hYcard] at hle ⊢
        omega

end SmartGreedy

end Papers.arxiv_2505_00922
