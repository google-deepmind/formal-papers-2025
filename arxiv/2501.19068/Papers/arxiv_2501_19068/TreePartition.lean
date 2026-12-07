module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Buslov, "When a forest, narrowed to
   an atom of subset algebra, turns out to be a tree", arXiv:2501.19068,
   https://arxiv.org/abs/2501.19068v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InForest

/-!
# Simple Properties of Entering Trees and Forests and Tree Partitions

This module formalizes the unweighted structural theory of entering trees and forests, maximal
subtrees, tree partitions of vertex sets, and quotient forests from Sections 7.1 and 7.2 of
Vasily Buslov, *"When a forest, narrowed to an atom of subset algebra, turns out to be a tree"*
(`arXiv:2501.19068v3`), under standard Lean axioms:

1. **Subtrees, maximal components, unreachable elements, and arc-replacement path invariance**:
   hereditary entering-forest structure on subdigraphs and strict rooted in-trees, dichotomy for
   intersecting subtrees (`claim1_subgraph_subtrees_disjoint_or_mem_root`,
   `claim1_subtrees_disjoint_or_mem_root`, `claim1_tree_subtrees_disjoint_or_mem_root`), dichotomy
   for maximal subtrees (`claim2_inSubtreeVerts_disjoint_or_subset`,
   `claim2_inSubtree_disjoint_or_le`, `claim2_tree_inSubtree_disjoint_or_le`), existence of a
   vertex in any nonempty finite subset from which no other vertex of the subset is reachable
   (`claim3_exists_unreachable_in_subset`, `claim3_exists_unreachable_of_one_lt_ncard`,
   `claim3_tree_exists_unreachable_of_one_lt_ncard`), and invariance of directed paths from `β`
   under replacing outgoing arcs on an unreachable set `D` (`not_mem_of_forall_not_reflTransGen`,
   `claim4_path_invariance_of_unreachable`, `claim4_arrowWalk_vertices_eq_of_unreachable`,
   `claim4_tree_path_invariance_of_unreachable`).
2. **Tree partitions, maximal-subtree indivisibility, and quotient forests**:
   tree partitions `IsTreePartition`, outgoing-arc cut blocks `treePartitionBlock`, generated tree
   partitions `treePartition` (`isTreePartition_treePartition`, `ncard_treePartition_eq`, and the
   converse root-set characterization `isTreePartition_iff_exists_treePartition`), intersection
   dichotomy and sharpness with maximal subtrees (`lemma5_treePartition_inter_inSubtreeVerts`,
   `lemma5_sharpness_not_mem`, `inSubtreeVerts_eq_sUnion_treePartition_of_mem`), the quotient
   forest `quotientForest` (`quotientForest_adj_iff`, `isInForest_quotientForest`,
   `isStrictRootedInTree_induce_quotientForest`), block-to-quotient reachability equivalence
   (`lemma6_reachability_iff_quotientForest`, `lemma6_unreachability_iff_quotientForest`), and
   existence of a block from which no other block in a subfamily is reachable
   (`lemma7_exists_unreachable_block_in_treePartition`,
   `lemma7_exists_unreachable_block_of_one_lt_ncard`).

## Source correspondence

- `main.tex` (`arXiv:2501.19068v3`, §7.1–§7.2, lines 851–1106):
  - §7.1 introductory remarks (`main.tex:851-856`): `isInForest_of_isStrictRootedInTree`,
    `inForestRoots_eq_singleton_of_isStrictRootedInTree`, `isInForest_subgraph_coe`.
  - Claim 1 (`main.tex:858-864`): `claim1_subgraph_subtrees_disjoint_or_mem_root`,
    `claim1_subtrees_disjoint_or_mem_root`, `claim1_tree_subtrees_disjoint_or_mem_root`.
  - Claim 2 (`main.tex:866-873`): `claim2_inSubtreeVerts_disjoint_or_subset`,
    `claim2_inSubtree_disjoint_or_le`, `claim2_tree_inSubtree_disjoint_or_le`.
  - Claim 3 (`main.tex:876-884`): `claim3_exists_unreachable_in_subset`,
    `claim3_exists_unreachable_of_one_lt_ncard`, `claim3_tree_exists_unreachable_of_one_lt_ncard`.
  - Claim 4 & Remark 4 (`main.tex:886-894`): `not_mem_of_forall_not_reflTransGen`,
    `claim4_path_invariance_of_unreachable`, `claim4_arrowWalk_vertices_eq_of_unreachable`,
    `claim4_existsUnique_arrowWalk_arcReplace`, `claim4_tree_path_invariance_of_unreachable`.
  - §7.2 tree partitions & Remark 5 (`main.tex:896-903, 1103-1106`): `IsTreePartition`,
    `treePartitionBlock`, `treePartition`, `treePartitionRoots`,
    `cutOutArcs_diff_inForestRoots`, `induce_cutOutArcs_treePartitionBlock_eq`,
    `isStrictRootedInTree_induce_treePartitionBlock`, `isTreePartition_treePartition`,
    `ncard_treePartition_eq`, `isTreePartition_iff_exists_treePartition`,
    `isTreePartition_tree_iff_exists_treePartition`.
  - Lemma 5 & sharpness (`main.tex:1060-1074`): `lemma5_treePartition_inter_inSubtreeVerts`,
    `lemma5_treePartition_disjoint_or_subset`, `lemma5_isTreePartition_inter_inSubtreeVerts`,
    `lemma5_tree_treePartition_inter_inSubtreeVerts`, `lemma5_sharpness_of_adj`,
    `lemma5_sharpness_not_mem`, `inSubtreeVerts_eq_sUnion_treePartition_of_mem`.
  - §7.2 quotient forest (`main.tex:1079-1081, 1103-1106`): `quotientForest`,
    `quotientForest_adj_iff`, `isInForest_quotientForest`,
    `isStrictRootedInTree_induce_quotientForest`.
  - Lemma 6 (`main.tex:1082-1089`): `lemma6_reachability_iff_quotientForest`,
    `lemma6_reachability_iff_induce_quotientForest`, `lemma6_unreachability_iff_quotientForest`,
    `lemma6_tree_reachability_iff_quotientForest`,
    `exists_mem_treePartitionBlock_reflTransGen_iff`.
  - Lemma 7 (`main.tex:1093-1101`): `lemma7_exists_unreachable_block_in_treePartition`,
    `lemma7_exists_unreachable_block_of_one_lt_ncard`,
    `lemma7_exists_unreachable_block_of_isTreePartition`,
    `lemma7_tree_exists_unreachable_block_of_one_lt_ncard`.
-/

public section

namespace Papers.arxiv_2501_19068

open Digraph Finset Function Relation

/-! ### Section 7.1: Simple Properties of Entering Trees and Forests -/

section SimpleProperties
variable {V : Type*}

/-- Every strict rooted in-tree is an entering forest. -/
theorem isInForest_of_isStrictRootedInTree {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) : T.IsInForest :=
  Digraph.isInForest_iff.mpr ⟨hT.isAcyclic, fun _ _ _ h₁ h₂ ↦ hT.eq_of_adj_left h₁ h₂⟩

/-- The root set `inForestRoots` of a strict rooted in-tree `T` rooted at `δ` is `{δ}`. -/
theorem inForestRoots_eq_singleton_of_isStrictRootedInTree {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) : T.inForestRoots = {δ} := by
  ext v
  simp only [mem_inForestRoots_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun h ↦ h ▸ hT.isSink⟩
  obtain ⟨p, -, -⟩ := hT.2.2 v
  rcases (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩).cases_head with rfl | ⟨w, hvw, -⟩
  · rfl
  · exact (hv w hvw).elim

/-- The intrinsic digraph of any subdigraph of an entering forest is an entering forest. -/
theorem isInForest_subgraph_coe {F : Digraph V} (hF : F.IsInForest) (H : F.Subgraph) :
    H.coe.IsInForest := by
  refine Digraph.isInForest_iff.mpr ⟨fun u huu ↦ ?_,
    fun u v₁ v₂ h₁ h₂ ↦ Subtype.ext (hF.eq_of_adj_left h₁.adj_sub h₂.adj_sub)⟩
  have hsub : ∀ {a b : H.verts}, TransGen H.coe.Adj a b → TransGen F.Adj a.1 b.1 := by
    intro a b hab
    induction hab with
    | single h => exact .single h.adj_sub
    | tail _ h ih => exact ih.tail h.adj_sub
  exact hF.isAcyclic u.1 (hsub huu)

private lemma mem_root_of_subgraph_subtrees {F : Digraph V} (hF : F.IsInForest)
    {H₁ H₂ : F.Subgraph} {r₁ r₂ : V} (hr₁ : r₁ ∈ H₁.verts) (hr₂ : r₂ ∈ H₂.verts)
    (h₂ : H₂.coe.IsStrictRootedInTree ⟨r₂, hr₂⟩) {u : H₁.verts}
    (hu_path : ReflTransGen H₁.coe.Adj u ⟨r₁, hr₁⟩) (hu₂ : u.1 ∈ H₂.verts) :
    r₁ ∈ H₂.verts ∨ r₂ ∈ H₁.verts := by
  induction hu_path using ReflTransGen.head_induction_on with
  | refl => exact .inl hu₂
  | @head a b hab _ ih =>
    obtain ⟨p₂, -, -⟩ := h₂.2.2 ⟨a.1, hu₂⟩
    rcases (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩).cases_head with heq | ⟨z, haz, -⟩
    · have har₂ : a.1 = r₂ := congrArg Subtype.val heq
      exact .inr (har₂ ▸ a.2)
    · exact ih (hF.eq_of_adj_left hab.adj_sub haz.adj_sub ▸ z.2)

/-- Any two subtrees `H₁, H₂` of an entering forest `F` are either vertex-disjoint or one contains
the root of the other. -/
theorem claim1_subgraph_subtrees_disjoint_or_mem_root {F : Digraph V} (hF : F.IsInForest)
    {H₁ H₂ : F.Subgraph} {r₁ r₂ : V} (hr₁ : r₁ ∈ H₁.verts) (hr₂ : r₂ ∈ H₂.verts)
    (h₁ : H₁.coe.IsStrictRootedInTree ⟨r₁, hr₁⟩) (h₂ : H₂.coe.IsStrictRootedInTree ⟨r₂, hr₂⟩) :
    Disjoint H₁.verts H₂.verts ∨ r₁ ∈ H₂.verts ∨ r₂ ∈ H₁.verts := by
  by_cases hdisj : Disjoint H₁.verts H₂.verts
  · exact .inl hdisj
  · obtain ⟨γ, hγ₁, hγ₂⟩ := Set.not_disjoint_iff.mp hdisj
    obtain ⟨p₁, -, -⟩ := h₁.2.2 ⟨γ, hγ₁⟩
    exact .inr (mem_root_of_subgraph_subtrees hF hr₁ hr₂ h₂
      (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩) hγ₂)

/-- Any two induced subtrees of an entering forest `F` are either disjoint or one contains the
root of the other. -/
theorem claim1_subtrees_disjoint_or_mem_root {F : Digraph V} (hF : F.IsInForest)
    {S₁ S₂ : Set V} {r₁ r₂ : V} (hr₁ : r₁ ∈ S₁) (hr₂ : r₂ ∈ S₂)
    (h₁ : (F.induce S₁).IsStrictRootedInTree ⟨r₁, hr₁⟩)
    (h₂ : (F.induce S₂).IsStrictRootedInTree ⟨r₂, hr₂⟩) :
    Disjoint S₁ S₂ ∨ r₁ ∈ S₂ ∨ r₂ ∈ S₁ := by
  have h₁' : (F.induceSubgraph S₁).coe.IsStrictRootedInTree ⟨r₁, hr₁⟩ := by
    rwa [coe_induceSubgraph]
  have h₂' : (F.induceSubgraph S₂).coe.IsStrictRootedInTree ⟨r₂, hr₂⟩ := by
    rwa [coe_induceSubgraph]
  exact claim1_subgraph_subtrees_disjoint_or_mem_root hF hr₁ hr₂ h₁' h₂'

/-- Specialization of the subtree intersection dichotomy to a strict rooted in-tree `T`. -/
theorem claim1_tree_subtrees_disjoint_or_mem_root {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) {S₁ S₂ : Set V} {r₁ r₂ : V} (hr₁ : r₁ ∈ S₁) (hr₂ : r₂ ∈ S₂)
    (h₁ : (T.induce S₁).IsStrictRootedInTree ⟨r₁, hr₁⟩)
    (h₂ : (T.induce S₂).IsStrictRootedInTree ⟨r₂, hr₂⟩) :
    Disjoint S₁ S₂ ∨ r₁ ∈ S₂ ∨ r₂ ∈ S₁ :=
  claim1_subtrees_disjoint_or_mem_root (isInForest_of_isStrictRootedInTree hT) hr₁ hr₂ h₁ h₂

/-- For any two vertices `α, β` of an entering forest `F`, the vertex sets of the maximal subtrees
rooted at `α` and `β` are either disjoint or one is a subset of the other. -/
theorem claim2_inSubtreeVerts_disjoint_or_subset {F : Digraph V} (hF : F.IsInForest) (α β : V) :
    Disjoint (F.inSubtreeVerts α) (F.inSubtreeVerts β) ∨
      F.inSubtreeVerts α ⊆ F.inSubtreeVerts β ∨
      F.inSubtreeVerts β ⊆ F.inSubtreeVerts α := by
  rcases claim1_subtrees_disjoint_or_mem_root hF
      (self_mem_inSubtreeVerts F α) (self_mem_inSubtreeVerts F β)
      (hF.isStrictRootedInTree_induce_inSubtreeVerts α)
      (hF.isStrictRootedInTree_induce_inSubtreeVerts β) with hdisj | hαβ | hβα
  · exact .inl hdisj
  · exact .inr (.inl fun _ hγα ↦ Digraph.mem_inSubtreeVerts_iff.mpr
      ((Digraph.mem_inSubtreeVerts_iff.mp hγα).trans (Digraph.mem_inSubtreeVerts_iff.mp hαβ)))
  · exact .inr (.inr fun _ hγβ ↦ Digraph.mem_inSubtreeVerts_iff.mpr
      ((Digraph.mem_inSubtreeVerts_iff.mp hγβ).trans (Digraph.mem_inSubtreeVerts_iff.mp hβα)))

/-- For any two vertices `α, β` of an entering forest `F`, the maximal subtrees `F.inSubtree α`
and `F.inSubtree β` either have disjoint vertex sets or one is a subdigraph of the other. -/
theorem claim2_inSubtree_disjoint_or_le {F : Digraph V} (hF : F.IsInForest) (α β : V) :
    Disjoint (F.inSubtreeVerts α) (F.inSubtreeVerts β) ∨
      F.inSubtree α ≤ F.inSubtree β ∨
      F.inSubtree β ≤ F.inSubtree α := by
  rcases claim2_inSubtreeVerts_disjoint_or_subset hF α β with hdisj | hsub | hsub
  · exact .inl hdisj
  · exact .inr (.inl (by
      rw [Digraph.inSubtree_def, Digraph.inSubtree_def]
      exact ⟨hsub, fun _ _ h ↦ ⟨hsub h.1, hsub h.2.1, h.2.2⟩⟩))
  · exact .inr (.inr (by
      rw [Digraph.inSubtree_def, Digraph.inSubtree_def]
      exact ⟨hsub, fun _ _ h ↦ ⟨hsub h.1, hsub h.2.1, h.2.2⟩⟩))

/-- Specialization of the maximal-subtree comparison dichotomy to a strict rooted in-tree `T`. -/
theorem claim2_tree_inSubtree_disjoint_or_le {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) (α β : V) :
    Disjoint (T.inSubtreeVerts α) (T.inSubtreeVerts β) ∨
      T.inSubtree α ≤ T.inSubtree β ∨
      T.inSubtree β ≤ T.inSubtree α :=
  claim2_inSubtree_disjoint_or_le (isInForest_of_isStrictRootedInTree hT) α β

private lemma exists_unreachable_along_path_to_sink {F : Digraph V} (hF : F.IsInForest)
    {r : V} (hr : F.IsSink r) {B : Set V} {x : V} (hxr : ReflTransGen F.Adj x r)
    (hxB : ∃ u ∈ B, ReflTransGen F.Adj x u) :
    ∃ β ∈ B, ∀ γ ∈ B \ {β}, ¬ ReflTransGen F.Adj β γ := by
  induction hxr using ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨u, huB, hru⟩ := hxB
    rcases hru.cases_head with rfl | ⟨w, hrw, -⟩
    · refine ⟨r, huB, fun γ hγ hrγ ↦ ?_⟩
      rcases hrγ.cases_head with rfl | ⟨w, hrw, -⟩
      · exact hγ.2 rfl
      · exact hr w hrw
    · exact (hr w hrw).elim
  | @head a b hab _ ih =>
    by_cases hb : ∃ v ∈ B, ReflTransGen F.Adj b v
    · exact ih hb
    · obtain ⟨u, huB, hau⟩ := hxB
      have haB : a ∈ B := by
        rcases (hF.reflTransGen_iff_of_adj hab).mp hau with rfl | hbu
        · exact huB
        · exact (hb ⟨u, huB, hbu⟩).elim
      refine ⟨a, haB, fun γ hγ haγ ↦ ?_⟩
      rcases (hF.reflTransGen_iff_of_adj hab).mp haγ with rfl | hbγ
      · exact hγ.2 rfl
      · exact hb ⟨γ, hγ.1, hbγ⟩

/-- In a finite entering forest `F`, every nonempty subset `B` contains a vertex `β ∈ B` from
which no element of `B \ {β}` is reachable. -/
theorem claim3_exists_unreachable_in_subset [Finite V] {F : Digraph V} (hF : F.IsInForest)
    {B : Set V} (hB : B.Nonempty) :
    ∃ β ∈ B, ∀ γ ∈ B \ {β}, ¬ ReflTransGen F.Adj β γ := by
  obtain ⟨x, hx⟩ := hB
  exact exists_unreachable_along_path_to_sink hF (hF.inForestRoot_isSink x)
    (hF.reflTransGen_inForestRoot x) ⟨x, hx, .refl⟩

/-- In a finite entering forest `F`, every subset `B` with `1 < B.ncard` contains a vertex `β ∈ B`
from which no element of `B \ {β}` is reachable. -/
theorem claim3_exists_unreachable_of_one_lt_ncard [Finite V] {F : Digraph V} (hF : F.IsInForest)
    {B : Set V} (hB : 1 < B.ncard) :
    ∃ β ∈ B, ∀ γ ∈ B \ {β}, ¬ ReflTransGen F.Adj β γ :=
  claim3_exists_unreachable_in_subset hF (Set.nonempty_of_ncard_ne_zero (by omega))

/-- In a strict rooted in-tree `T`, every subset `B` with `1 < B.ncard` contains a vertex `β ∈ B`
from which no element of `B \ {β}` is reachable. -/
theorem claim3_tree_exists_unreachable_of_one_lt_ncard {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) {B : Set V} (hB : 1 < B.ncard) :
    ∃ β ∈ B, ∀ γ ∈ B \ {β}, ¬ ReflTransGen T.Adj β γ := by
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := B) (by omega)
  obtain ⟨p, -, -⟩ := hT.2.2 x
  exact exists_unreachable_along_path_to_sink (isInForest_of_isStrictRootedInTree hT) hT.isSink
    (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩) ⟨x, hx, .refl⟩

/-- If no vertex of `D` is reachable from `β` in `F`, then `β ∉ D` since `β` reaches itself. -/
theorem not_mem_of_forall_not_reflTransGen (F : Digraph V) {D : Set V} {β : V}
    (hunreach : ∀ d ∈ D, ¬ ReflTransGen F.Adj β d) : β ∉ D :=
  fun hβ ↦ hunreach β hβ .refl

private def toArcReplaceWalk {F G : Digraph V} {D : Set V} {β : V}
    (hunreach : ∀ d ∈ D, ¬ ReflTransGen F.Adj β d) {y : V}
    (p : TauCeti.ArrowWalk F.AdjHom β y) :
    {q : TauCeti.ArrowWalk (F.arcReplace G D).AdjHom β y // q.vertices = p.vertices} := by
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil (Q := (F.arcReplace G D).AdjHom) β, rfl⟩
  | @cons u z p' e ih =>
    obtain ⟨q', hq'⟩ := ih
    have hβu : ReflTransGen F.Adj β u := nonempty_arrowWalk_iff_reflTransGen.mp ⟨p'⟩
    have huD : u ∉ D := fun h ↦ hunreach u h hβu
    have he' : (F.arcReplace G D).Adj u z := (arcReplace_adj_of_not_mem huD z).mpr e.down
    exact ⟨q'.cons ⟨he'⟩, by
      rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, hq']⟩

private def fromArcReplaceWalk {F G : Digraph V} {D : Set V} {β : V}
    (hunreach : ∀ d ∈ D, ¬ ReflTransGen F.Adj β d) {y : V}
    (p : TauCeti.ArrowWalk (F.arcReplace G D).AdjHom β y) :
    {q : TauCeti.ArrowWalk F.AdjHom β y // q.vertices = p.vertices} := by
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil (Q := F.AdjHom) β, rfl⟩
  | @cons u z p' e ih =>
    obtain ⟨q', hq'⟩ := ih
    have hβu : ReflTransGen F.Adj β u := nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩
    have huD : u ∉ D := fun h ↦ hunreach u h hβu
    have he' : F.Adj u z := (arcReplace_adj_of_not_mem huD z).mp e.down
    exact ⟨q'.cons ⟨he'⟩, by
      rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, hq']⟩

/-- If `D` is unreachable from `β` in `F`, then reachability from `β` to any vertex `δ` in
`F.arcReplace G D` coincides with reachability in `F`, for any digraph `G`. -/
theorem claim4_path_invariance_of_unreachable {F : Digraph V} (G : Digraph V) {D : Set V}
    {β : V} (hunreach : ∀ d ∈ D, ¬ ReflTransGen F.Adj β d) (δ : V) :
    ReflTransGen (F.arcReplace G D).Adj β δ ↔ ReflTransGen F.Adj β δ := by
  rw [← nonempty_arrowWalk_iff_reflTransGen, ← nonempty_arrowWalk_iff_reflTransGen]
  exact ⟨fun ⟨p⟩ ↦ ⟨(fromArcReplaceWalk hunreach p).1⟩,
    fun ⟨p⟩ ↦ ⟨(toArcReplaceWalk hunreach p).1⟩⟩

/-- In an entering forest `F`, if `D` is unreachable from `β`, then for any digraph `G` every
directed walk from `β` to `δ` in `F.arcReplace G D` has the exact same vertex list as the walk
from `β` to `δ` in `F`. -/
theorem claim4_arrowWalk_vertices_eq_of_unreachable {F G : Digraph V} (hF : F.IsInForest)
    {D : Set V} {β δ : V} (hunreach : ∀ d ∈ D, ¬ ReflTransGen F.Adj β d)
    (pRep : TauCeti.ArrowWalk (F.arcReplace G D).AdjHom β δ)
    (pF : TauCeti.ArrowWalk F.AdjHom β δ) :
    pRep.vertices = pF.vertices := by
  obtain ⟨qF, hqF⟩ := fromArcReplaceWalk hunreach pRep
  rw [← hqF, hF.eq_of_arrowWalk qF pF]

/-- In an entering forest `F`, if `D` is unreachable from `β` and `δ` is reachable from `β` in
`F`, then for any digraph `G` there is a unique directed walk from `β` to `δ` in
`F.arcReplace G D`. -/
theorem claim4_existsUnique_arrowWalk_arcReplace {F : Digraph V} (G : Digraph V)
    (hF : F.IsInForest) {D : Set V} {β δ : V} (hunreach : ∀ d ∈ D, ¬ ReflTransGen F.Adj β d)
    (hβδ : ReflTransGen F.Adj β δ) :
    ∃! p : TauCeti.ArrowWalk (F.arcReplace G D).AdjHom β δ, p = p := by
  obtain ⟨pF⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hβδ
  refine ⟨(toArcReplaceWalk hunreach pF).1, rfl, fun q _ ↦ ?_⟩
  apply TauCeti.ArrowWalk.vertices_injective
  rw [claim4_arrowWalk_vertices_eq_of_unreachable hF hunreach q pF,
    (toArcReplaceWalk hunreach pF).2]

/-- Specialization of path invariance under outgoing-arc replacement on an unreachable set `D` to
a strict rooted in-tree `T` rooted at `δ`. -/
theorem claim4_tree_path_invariance_of_unreachable {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) (G : Digraph V) {D : Set V} {β : V}
    (hunreach : ∀ d ∈ D, ¬ ReflTransGen T.Adj β d) :
    ReflTransGen (T.arcReplace G D).Adj β δ ∧
      ∃! p : TauCeti.ArrowWalk (T.arcReplace G D).AdjHom β δ,
        ∀ pT : TauCeti.ArrowWalk T.AdjHom β δ, p.vertices = pT.vertices := by
  obtain ⟨pT, -, hpT_uniq⟩ := hT.2.2 β
  have hβδ : ReflTransGen T.Adj β δ := nonempty_arrowWalk_iff_reflTransGen.mp ⟨pT⟩
  refine ⟨(claim4_path_invariance_of_unreachable G hunreach δ).mpr hβδ,
    (toArcReplaceWalk hunreach pT).1, fun pT' ↦ ?_, fun q hq ↦ ?_⟩
  · rw [(toArcReplaceWalk hunreach pT).2, hpT_uniq pT' trivial]
  · apply TauCeti.ArrowWalk.vertices_injective
    rw [hq pT, (toArcReplaceWalk hunreach pT).2]

end SimpleProperties

/-! ### Section 7.2: Tree Partitions, Maximal-Subtree Dichotomy, and Quotient Forests -/

section TreePartitionTheory
variable {V : Type*}

/-- A family `N : Set (Set V)` of subsets of `V` is a tree partition of `F` if `N` partitions
`Set.univ` into nonempty pairwise-disjoint sets such that `F.induce X` is an entering tree for
every `X ∈ N`. -/
def IsTreePartition (F : Digraph V) (N : Set (Set V)) : Prop :=
  (∀ X ∈ N, X.Nonempty) ∧ N.PairwiseDisjoint id ∧ ⋃₀ N = Set.univ ∧
    ∀ X ∈ N, (F.induce X).IsInTree

/-- Definitional unfolding of `IsTreePartition`. -/
theorem isTreePartition_def (F : Digraph V) (N : Set (Set V)) :
    IsTreePartition F N =
      ((∀ X ∈ N, X.Nonempty) ∧ N.PairwiseDisjoint id ∧ ⋃₀ N = Set.univ ∧
        ∀ X ∈ N, (F.induce X).IsInTree) := by rfl

/-- Equivalence unfolding of `IsTreePartition`. -/
@[simp, grind =] theorem isTreePartition_iff {F : Digraph V} {N : Set (Set V)} :
    IsTreePartition F N ↔
      (∀ X ∈ N, X.Nonempty) ∧ N.PairwiseDisjoint id ∧ ⋃₀ N = Set.univ ∧
        ∀ X ∈ N, (F.induce X).IsInTree := by rfl

/-- The tree-partition block `X_α` rooted at `α`, defined as the maximal subtree vertex set of `α`
in the auxiliary forest `F.cutOutArcs A`. -/
def treePartitionBlock (F : Digraph V) (A : Set V) (α : V) : Set V :=
  (F.cutOutArcs A).inSubtreeVerts α

/-- Definitional unfolding of `treePartitionBlock`. -/
theorem treePartitionBlock_def (F : Digraph V) (A : Set V) :
    treePartitionBlock F A = fun α ↦ (F.cutOutArcs A).inSubtreeVerts α := by rfl

/-- Pointwise equality of `treePartitionBlock F A α` with `(F.cutOutArcs A).inSubtreeVerts α`. -/
theorem treePartitionBlock_eq_inSubtreeVerts (F : Digraph V) (A : Set V) (α : V) :
    treePartitionBlock F A α = (F.cutOutArcs A).inSubtreeVerts α := by rfl

/-- Membership in `treePartitionBlock F A α` via reachability in `F.cutOutArcs A`. -/
@[simp, grind =] theorem mem_treePartitionBlock_iff {F : Digraph V} {A : Set V} {α v : V} :
    v ∈ treePartitionBlock F A α ↔ ReflTransGen (F.cutOutArcs A).Adj v α := by
  rw [treePartitionBlock_eq_inSubtreeVerts, Digraph.mem_inSubtreeVerts_iff]

/-- Every vertex `α` belongs to its own block `treePartitionBlock F A α`. -/
theorem self_mem_treePartitionBlock (F : Digraph V) (A : Set V) (α : V) :
    α ∈ treePartitionBlock F A α :=
  mem_treePartitionBlock_iff.mpr .refl

/-- The tree partition `{treePartitionBlock F A α | α ∈ A}` generated by a root subset `A`. -/
def treePartition (F : Digraph V) (A : Set V) : Set (Set V) :=
  treePartitionBlock F A '' A

/-- Definitional unfolding of `treePartition`. -/
theorem treePartition_def (F : Digraph V) (A : Set V) :
    treePartition F A = treePartitionBlock F A '' A := by rfl

/-- Membership characterization for `treePartition F A`. -/
@[simp, grind =] theorem mem_treePartition_iff {F : Digraph V} {A : Set V} {X : Set V} :
    X ∈ treePartition F A ↔ ∃ α ∈ A, treePartitionBlock F A α = X := by rfl

/-- Deleting outgoing arcs from `A \ F.inForestRoots` coincides with deleting outgoing arcs from
`A`, since roots already have no outgoing arcs in `F`. -/
theorem cutOutArcs_diff_inForestRoots (F : Digraph V) (A : Set V) :
    F.cutOutArcs (A \ F.inForestRoots) = F.cutOutArcs A := by
  ext u v
  simp only [cutOutArcs_adj, Set.mem_sdiff, mem_inForestRoots_iff, not_and, not_not]
  exact ⟨fun ⟨h, huv⟩ ↦ ⟨fun huA ↦ (h huA) v huv, huv⟩,
    fun ⟨huA, huv⟩ ↦ ⟨fun h ↦ (huA h).elim, huv⟩⟩

/-- Any vertex of `A` lying in `treePartitionBlock F A α` equals `α`. -/
theorem eq_of_mem_treePartitionBlock_of_mem {F : Digraph V} {A : Set V} {α u : V}
    (hu : u ∈ treePartitionBlock F A α) (huA : u ∈ A) : u = α := by
  rw [mem_treePartitionBlock_iff] at hu
  rcases hu.cases_head with rfl | ⟨w, huw, -⟩
  · rfl
  · exact ((Digraph.cutOutArcs_adj F A u w).mp huw).1 huA |>.elim

/-- For `α ∈ A`, the intersection of `treePartitionBlock F A α` with `A` is `{α}`. -/
theorem treePartitionBlock_inter_eq_singleton {F : Digraph V} {A : Set V} {α : V} (hα : α ∈ A) :
    treePartitionBlock F A α ∩ A = {α} := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hu, huA⟩ ↦ eq_of_mem_treePartitionBlock_of_mem hu huA, ?_⟩
  rintro rfl
  exact ⟨self_mem_treePartitionBlock F A u, hα⟩

/-- The block map `treePartitionBlock F A` is injective on `A`. -/
theorem injOn_treePartitionBlock (F : Digraph V) (A : Set V) :
    Set.InjOn (treePartitionBlock F A) A := by
  intro α₁ hα₁ α₂ hα₂ heq
  have h := congrArg (· ∩ A) heq
  rw [treePartitionBlock_inter_eq_singleton hα₁, treePartitionBlock_inter_eq_singleton hα₂] at h
  exact Set.singleton_injective h

/-- The cardinality of `treePartition F A` equals `A.ncard`. -/
theorem ncard_treePartition_eq (F : Digraph V) (A : Set V) :
    (treePartition F A).ncard = A.ncard :=
  (injOn_treePartitionBlock F A).ncard_image

/-- In an entering forest `F`, distinct vertices in `A` generate disjoint blocks
`treePartitionBlock F A`. -/
theorem pairwiseDisjoint_treePartitionBlock {F : Digraph V} (hF : F.IsInForest) (A : Set V) :
    A.PairwiseDisjoint (treePartitionBlock F A) := by
  intro α₁ hα₁ α₂ hα₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_treePartitionBlock_iff] at hv₁ hv₂
  rcases (hF.cutOutArcs A).comparable_of_reflTransGen_left hv₁ hv₂ with h₁₂ | h₂₁
  · exact hne (eq_of_mem_treePartitionBlock_of_mem (mem_treePartitionBlock_iff.mpr h₁₂) hα₁)
  · exact hne (eq_of_mem_treePartitionBlock_of_mem (mem_treePartitionBlock_iff.mpr h₂₁) hα₂).symm

/-- In an entering forest `F`, the induced subdigraphs of `F.cutOutArcs A` and `F` coincide on
every block `treePartitionBlock F A α`. -/
theorem induce_cutOutArcs_treePartitionBlock_eq {F : Digraph V} (hF : F.IsInForest) (A : Set V)
    (α : V) :
    (F.cutOutArcs A).induce (treePartitionBlock F A α) =
      F.induce (treePartitionBlock F A α) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [induce_adj, cutOutArcs_adj, and_iff_right_iff_imp]
  intro huv huA
  have huα : u = α := eq_of_mem_treePartitionBlock_of_mem hu huA
  subst huα
  exact hF.isAcyclic u
    (TransGen.head' huv (reflTransGen_of_cutOutArcs (mem_treePartitionBlock_iff.mp hv)))

/-- In an entering forest `F`, for any `α : V`, `F.induce (treePartitionBlock F A α)` is a strict
rooted in-tree rooted at `α`. -/
theorem isStrictRootedInTree_induce_treePartitionBlock {F : Digraph V} (hF : F.IsInForest)
    (A : Set V) (α : V) :
    (F.induce (treePartitionBlock F A α)).IsStrictRootedInTree
      ⟨α, self_mem_treePartitionBlock F A α⟩ := by
  rw [← induce_cutOutArcs_treePartitionBlock_eq hF A α]
  exact (hF.cutOutArcs A).isStrictRootedInTree_induce_inSubtreeVerts α

/-- On a finite vertex type, if `F` is an entering forest and `F.inForestRoots ⊆ A`, then
`treePartition F A` is a tree partition of `F`. -/
theorem isTreePartition_treePartition [Finite V] {F : Digraph V} (hF : F.IsInForest) {A : Set V}
    (hroots : F.inForestRoots ⊆ A) : IsTreePartition F (treePartition F A) := by
  have hQ : (F.cutOutArcs A).IsInForest := hF.cutOutArcs A
  have hQ_roots : (F.cutOutArcs A).inForestRoots = A := inForestRoots_cutOutArcs hroots
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨α, -, rfl⟩
    exact ⟨α, self_mem_treePartitionBlock F A α⟩
  · rintro _ ⟨α₁, hα₁, rfl⟩ _ ⟨α₂, hα₂, rfl⟩ hne
    exact pairwiseDisjoint_treePartitionBlock hF A hα₁ hα₂ (fun h ↦ hne (congrArg _ h))
  · have hcov := hQ.biUnion_inSubtreeVerts_eq_univ
    rw [hQ_roots] at hcov
    simpa [treePartition_def, treePartitionBlock_def, Set.sUnion_image] using hcov
  · rintro _ ⟨α, -, rfl⟩
    exact (isStrictRootedInTree_induce_treePartitionBlock hF A α).isInTree

/-- The set of block roots (sinks of `F.induce X` for `X ∈ N`) associated to a family `N`. -/
def treePartitionRoots (F : Digraph V) (N : Set (Set V)) : Set V :=
  {r : V | ∃ X ∈ N, ∃ hr : r ∈ X, (F.induce X).IsSink ⟨r, hr⟩}

/-- Definitional unfolding of `treePartitionRoots`. -/
theorem treePartitionRoots_def (F : Digraph V) (N : Set (Set V)) :
    treePartitionRoots F N =
      {r : V | ∃ X ∈ N, ∃ hr : r ∈ X, (F.induce X).IsSink ⟨r, hr⟩} := by rfl

/-- Membership characterization for `treePartitionRoots F N`. -/
@[simp, grind =] theorem mem_treePartitionRoots_iff {F : Digraph V} {N : Set (Set V)} {r : V} :
    r ∈ treePartitionRoots F N ↔ ∃ X ∈ N, ∃ hr : r ∈ X, (F.induce X).IsSink ⟨r, hr⟩ := by rfl

/-- Every root of `F` belongs to `treePartitionRoots F N` for any tree partition `N` of `F`. -/
theorem inForestRoots_subset_treePartitionRoots {F : Digraph V} {N : Set (Set V)}
    (hN : IsTreePartition F N) : F.inForestRoots ⊆ treePartitionRoots F N := by
  intro r hr
  obtain ⟨X, hX, hrX⟩ := Set.mem_sUnion.mp (hN.2.2.1.symm ▸ Set.mem_univ r)
  exact ⟨X, hX, hrX, fun w hadj ↦ (Digraph.mem_inForestRoots_iff.mp hr) w.1 (induce_adj.mp hadj)⟩

private lemma subset_treePartitionBlock_of_isTreePartition {F : Digraph V} {N : Set (Set V)}
    (hN : IsTreePartition F N) {X : Set V} (hX : X ∈ N) {α : V} (hαX : α ∈ X)
    (hstrict : (F.induce X).IsStrictRootedInTree ⟨α, hαX⟩) :
    X ⊆ treePartitionBlock F (treePartitionRoots F N) α := by
  have hstep : ∀ a : X, ReflTransGen (F.induce X).Adj a ⟨α, hαX⟩ →
      a.1 ∈ treePartitionBlock F (treePartitionRoots F N) α := by
    intro a ha_path
    induction ha_path using ReflTransGen.head_induction_on with
    | refl => exact self_mem_treePartitionBlock F _ α
    | @head u w huw _ ih =>
      have hu_not_root : u.1 ∉ treePartitionRoots F N := by
        rintro ⟨Y, hY, huY, hsink⟩
        have hXY : X = Y := by
          by_contra hne
          exact Set.disjoint_left.mp (hN.2.1 hX hY hne) u.2 huY
        subst hXY
        exact hsink w huw
      exact mem_treePartitionBlock_iff.mpr (ReflTransGen.head
        ((Digraph.cutOutArcs_adj _ _ _ _).mpr ⟨hu_not_root, induce_adj.mp huw⟩)
        (mem_treePartitionBlock_iff.mp ih))
  intro v hv
  obtain ⟨p, -, -⟩ := hstrict.2.2 ⟨v, hv⟩
  exact hstep ⟨v, hv⟩ (nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩)

/-- Every tree partition `N` of a finite entering forest `F` coincides with
`treePartition F (treePartitionRoots F N)`. -/
theorem eq_treePartition_treePartitionRoots [Finite V] {F : Digraph V} (hF : F.IsInForest)
    {N : Set (Set V)} (hN : IsTreePartition F N) :
    N = treePartition F (treePartitionRoots F N) := by
  let A := treePartitionRoots F N
  have hex_root : ∀ X ∈ N, ∃ α : V, ∃ hαX : α ∈ X,
      α ∈ A ∧ (F.induce X).IsStrictRootedInTree ⟨α, hαX⟩ := by
    intro X hX
    obtain ⟨⟨α, hαX⟩, hstrict⟩ :=
      ((hF.induce_isInTree_tfae (hN.1 X hX)).out 1 2).mp (hN.2.2.2 X hX)
    exact ⟨α, hαX, ⟨X, hX, hαX, hstrict.isSink⟩, hstrict⟩
  have hX_eq : ∀ X ∈ N, ∀ {α : V} (hαX : α ∈ X),
      (F.induce X).IsStrictRootedInTree ⟨α, hαX⟩ → treePartitionBlock F A α = X := by
    intro X hX α hαX hstrict
    have hsub : X ⊆ treePartitionBlock F A α :=
      subset_treePartitionBlock_of_isTreePartition hN hX hαX hstrict
    have hαA : α ∈ A := ⟨X, hX, hαX, hstrict.isSink⟩
    refine Set.Subset.antisymm (fun v hv ↦ ?_) hsub
    obtain ⟨Y, hY, hvY⟩ := Set.mem_sUnion.mp (hN.2.2.1.symm ▸ Set.mem_univ v)
    obtain ⟨β, hβY, hβA, hstrictY⟩ := hex_root Y hY
    have hvβ : v ∈ treePartitionBlock F A β :=
      subset_treePartitionBlock_of_isTreePartition hN hY hβY hstrictY hvY
    have hαβ : α = β := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwiseDisjoint_treePartitionBlock hF A hαA hβA hne) hv hvβ
    subst hαβ
    have hXY : X = Y := by
      by_contra hne
      exact Set.disjoint_left.mp (hN.2.1 hX hY hne) hαX hβY
    exact hXY ▸ hvY
  ext X
  simp only [mem_treePartition_iff]
  refine ⟨fun hX ↦ ?_, ?_⟩
  · obtain ⟨α, hαX, hαA, hstrict⟩ := hex_root X hX
    exact ⟨α, hαA, hX_eq X hX hαX hstrict⟩
  · rintro ⟨α, ⟨Y, hY, hαY, hsink⟩, rfl⟩
    obtain ⟨β, hβY, -, hstrictY⟩ := hex_root Y hY
    have huniq := ((hF.induce_isInTree_tfae (hN.1 Y hY)).out 1 3).mp (hN.2.2.2 Y hY)
    have hval : α = β := congrArg Subtype.val (huniq.unique hsink hstrictY.isSink)
    subst hval
    rwa [hX_eq Y hY hαY hstrictY]

/-- Characterization of tree partitions of a finite entering forest `F` as families
`treePartition F A` generated by subsets `A` containing `F.inForestRoots`. -/
theorem isTreePartition_iff_exists_treePartition [Finite V] {F : Digraph V} (hF : F.IsInForest)
    {N : Set (Set V)} :
    IsTreePartition F N ↔ ∃ A : Set V, F.inForestRoots ⊆ A ∧ N = treePartition F A := by
  refine ⟨fun hN ↦ ⟨treePartitionRoots F N, inForestRoots_subset_treePartitionRoots hN,
    eq_treePartition_treePartitionRoots hF hN⟩, ?_⟩
  rintro ⟨_, hroots, rfl⟩
  exact isTreePartition_treePartition hF hroots

/-- Specialization of the tree-partition characterization to a finite strict rooted in-tree `T`
rooted at `δ`. -/
theorem isTreePartition_tree_iff_exists_treePartition [Finite V] {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) {N : Set (Set V)} :
    IsTreePartition T N ↔ ∃ A : Set V, δ ∈ A ∧ N = treePartition T A := by
  rw [isTreePartition_iff_exists_treePartition (isInForest_of_isStrictRootedInTree hT),
    inForestRoots_eq_singleton_of_isStrictRootedInTree hT]
  simp only [Set.singleton_subset_iff]

/-- For any vertex `β ∈ A` and any block `X ∈ treePartition F A` of an entering forest `F`, either
`X` is disjoint from `F.inSubtreeVerts β` or `X ⊆ F.inSubtreeVerts β`. -/
theorem lemma5_treePartition_disjoint_or_subset {F : Digraph V} (hF : F.IsInForest) {A : Set V}
    {β : V} (hβ : β ∈ A) {X : Set V} (hX : X ∈ treePartition F A) :
    Disjoint X (F.inSubtreeVerts β) ∨ X ⊆ F.inSubtreeVerts β := by
  obtain ⟨α, _, rfl⟩ := hX
  by_cases hαβ : α ∈ F.inSubtreeVerts β
  · exact .inr fun u hu ↦ Digraph.mem_inSubtreeVerts_iff.mpr
      ((reflTransGen_of_cutOutArcs (mem_treePartitionBlock_iff.mp hu)).trans
        (Digraph.mem_inSubtreeVerts_iff.mp hαβ))
  · refine .inl ?_
    rcases claim1_subtrees_disjoint_or_mem_root hF
        (self_mem_treePartitionBlock F A α) (self_mem_inSubtreeVerts F β)
        (isStrictRootedInTree_induce_treePartitionBlock hF A α)
        (hF.isStrictRootedInTree_induce_inSubtreeVerts β) with hdisj | hmem | hβα
    · exact hdisj
    · exact (hαβ hmem).elim
    · have hβα_eq : β = α := eq_of_mem_treePartitionBlock_of_mem hβα hβ
      exact (hαβ (hβα_eq ▸ self_mem_inSubtreeVerts F β)).elim

/-- For any vertex `β ∈ A` and any block `X ∈ treePartition F A` of an entering forest `F`, either
`X ∩ F.inSubtreeVerts β = ∅` or `X ∩ F.inSubtreeVerts β = X`. -/
theorem lemma5_treePartition_inter_inSubtreeVerts {F : Digraph V} (hF : F.IsInForest) {A : Set V}
    {β : V} (hβ : β ∈ A) {X : Set V} (hX : X ∈ treePartition F A) :
    X ∩ F.inSubtreeVerts β = ∅ ∨ X ∩ F.inSubtreeVerts β = X := by
  rcases lemma5_treePartition_disjoint_or_subset hF hβ hX with hdisj | hsub
  · exact .inl (Set.disjoint_iff_inter_eq_empty.mp hdisj)
  · exact .inr (Set.inter_eq_left.mpr hsub)

/-- Formulation of the maximal-subtree intersection dichotomy for an arbitrary tree partition `N`
and block root `β ∈ treePartitionRoots F N`. -/
theorem lemma5_isTreePartition_inter_inSubtreeVerts [Finite V] {F : Digraph V} (hF : F.IsInForest)
    {N : Set (Set V)} (hN : IsTreePartition F N) {β : V} (hβ : β ∈ treePartitionRoots F N)
    {X : Set V} (hX : X ∈ N) :
    X ∩ F.inSubtreeVerts β = ∅ ∨ X ∩ F.inSubtreeVerts β = X := by
  rw [eq_treePartition_treePartitionRoots hF hN] at hX
  exact lemma5_treePartition_inter_inSubtreeVerts hF hβ hX

/-- Specialization of the maximal-subtree intersection dichotomy to a strict rooted in-tree
`T`. -/
theorem lemma5_tree_treePartition_inter_inSubtreeVerts {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) {A : Set V} {β : V} (hβ : β ∈ A) {X : Set V}
    (hX : X ∈ treePartition T A) :
    X ∩ T.inSubtreeVerts β = ∅ ∨ X ∩ T.inSubtreeVerts β = X :=
  lemma5_treePartition_inter_inSubtreeVerts (isInForest_of_isStrictRootedInTree hT) hβ hX

/-- Sharpness of `β ∈ A`: if `β ∉ A` has an outgoing arc `F.Adj β γ` and lies in
`X ∈ treePartition F A`, then `X ∩ F.inSubtreeVerts β` is nonempty (containing `β`) and strictly
contained in `X` (omitting `γ ∈ X`). -/
theorem lemma5_sharpness_of_adj {F : Digraph V} (hF : F.IsInForest) {A : Set V} {β γ : V}
    (hβ : β ∉ A) (hβγ : F.Adj β γ) {X : Set V} (hX : X ∈ treePartition F A) (hβX : β ∈ X) :
    β ∈ X ∩ F.inSubtreeVerts β ∧ γ ∈ X ∧ γ ∉ F.inSubtreeVerts β ∧
      X ∩ F.inSubtreeVerts β ≠ ∅ ∧ X ∩ F.inSubtreeVerts β ≠ X := by
  obtain ⟨α, hα, rfl⟩ := hX
  have hγ_mem : γ ∈ treePartitionBlock F A α := by
    rw [mem_treePartitionBlock_iff] at hβX ⊢
    rcases ((hF.cutOutArcs A).reflTransGen_iff_of_adj
        ((Digraph.cutOutArcs_adj F A β γ).mpr ⟨hβ, hβγ⟩)).mp hβX with rfl | hγα
    · exact (hβ hα).elim
    · exact hγα
  have hγ_not : γ ∉ F.inSubtreeVerts β :=
    fun hγβ ↦ hF.isAcyclic β (TransGen.head' hβγ (Digraph.mem_inSubtreeVerts_iff.mp hγβ))
  have hβ_inter : β ∈ treePartitionBlock F A α ∩ F.inSubtreeVerts β :=
    ⟨hβX, Digraph.self_mem_inSubtreeVerts F β⟩
  refine ⟨hβ_inter, hγ_mem, hγ_not, Set.nonempty_iff_ne_empty.mp ⟨β, hβ_inter⟩, fun heq ↦ ?_⟩
  exact hγ_not (heq.symm ▸ hγ_mem).2

/-- Sharpness of `β ∈ A` on a finite entering forest `F` with `F.inForestRoots ⊆ A`: every vertex
`β ∉ A` belongs to a block `X ∈ treePartition F A` for which `X ∩ F.inSubtreeVerts β ≠ ∅` and
`X ∩ F.inSubtreeVerts β ≠ X`. -/
theorem lemma5_sharpness_not_mem [Finite V] {F : Digraph V} (hF : F.IsInForest) {A : Set V}
    (hroots : F.inForestRoots ⊆ A) {β : V} (hβ : β ∉ A) :
    ∃ X ∈ treePartition F A, ∃ γ : V, F.Adj β γ ∧
      β ∈ X ∩ F.inSubtreeVerts β ∧ γ ∈ X ∧ γ ∉ F.inSubtreeVerts β ∧
        X ∩ F.inSubtreeVerts β ≠ ∅ ∧ X ∩ F.inSubtreeVerts β ≠ X := by
  have hnot_sink : ¬ F.IsSink β :=
    fun hsink ↦ hβ (hroots (Digraph.mem_inForestRoots_iff.mpr hsink))
  simp only [isSink_iff, not_forall, not_not] at hnot_sink
  obtain ⟨γ, hβγ⟩ := hnot_sink
  have hpart := isTreePartition_treePartition hF hroots
  obtain ⟨X, hX, hβX⟩ := Set.mem_sUnion.mp (hpart.2.2.1.symm ▸ Set.mem_univ β)
  exact ⟨X, hX, γ, hβγ, lemma5_sharpness_of_adj hF hβ hβγ hX hβX⟩

/-- For `β ∈ A` in a finite entering forest `F` with `F.inForestRoots ⊆ A`, the maximal subtree
vertex set `F.inSubtreeVerts β` decomposes as the union of all blocks of `treePartition F A`
contained in it. -/
theorem inSubtreeVerts_eq_sUnion_treePartition_of_mem [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {A : Set V} (hroots : F.inForestRoots ⊆ A) {β : V} (hβ : β ∈ A) :
    F.inSubtreeVerts β = ⋃₀ {X ∈ treePartition F A | X ⊆ F.inSubtreeVerts β} := by
  ext v
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
  refine ⟨fun hv ↦ ?_, fun ⟨X, ⟨_, hsub⟩, hvX⟩ ↦ hsub hvX⟩
  have hpart := isTreePartition_treePartition hF hroots
  obtain ⟨X, hX, hvX⟩ := Set.mem_sUnion.mp (hpart.2.2.1.symm ▸ Set.mem_univ v)
  rcases lemma5_treePartition_disjoint_or_subset hF hβ hX with hdisj | hsub
  · exact (Set.disjoint_left.mp hdisj hvX hv).elim
  · exact ⟨X, ⟨hX, hsub⟩, hvX⟩

/-- The quotient digraph `quotientForest F A` associated to `(F, A)`: an ordered pair `(ζ, η)` of
distinct vertices in `A` is an arc if `F` has an arc from `treePartitionBlock F A ζ` into
`treePartitionBlock F A η`. -/
def quotientForest (F : Digraph V) (A : Set V) : Digraph V where
  Adj ζ η := ζ ∈ A ∧ η ∈ A ∧ ζ ≠ η ∧
    ∃ x ∈ treePartitionBlock F A ζ, ∃ y ∈ treePartitionBlock F A η, F.Adj x y

/-- Definitional unfolding of `quotientForest`. -/
theorem quotientForest_def (F : Digraph V) (A : Set V) :
    quotientForest F A =
      ⟨fun ζ η ↦ ζ ∈ A ∧ η ∈ A ∧ ζ ≠ η ∧
        ∃ x ∈ treePartitionBlock F A ζ, ∃ y ∈ treePartitionBlock F A η, F.Adj x y⟩ := by rfl

/-- Adjacency characterization for `quotientForest F A`. -/
@[simp, grind =] theorem quotientForest_adj (F : Digraph V) (A : Set V) (ζ η : V) :
    (quotientForest F A).Adj ζ η ↔
      ζ ∈ A ∧ η ∈ A ∧ ζ ≠ η ∧
        ∃ x ∈ treePartitionBlock F A ζ, ∃ y ∈ treePartitionBlock F A η, F.Adj x y := by rfl

/-- In an entering forest `F`, `(ζ, η)` is an arc of `quotientForest F A` if and only if
`ζ, η ∈ A` and `F` has an arc from `ζ` itself entering `treePartitionBlock F A η`. -/
theorem quotientForest_adj_iff {F : Digraph V} (hF : F.IsInForest) {A : Set V} {ζ η : V} :
    (quotientForest F A).Adj ζ η ↔
      ζ ∈ A ∧ η ∈ A ∧ ∃ y ∈ treePartitionBlock F A η, F.Adj ζ y := by
  rw [quotientForest_adj]
  refine ⟨fun ⟨hζ, hη, hne, x, hx, y, hy, hxy⟩ ↦ ⟨hζ, hη, ?_⟩,
    fun ⟨hζ, hη, y, hy, hζy⟩ ↦ ⟨hζ, hη, ?_, ζ, self_mem_treePartitionBlock F A ζ, y, hy, hζy⟩⟩
  · by_cases hxA : x ∈ A
    · exact ⟨y, hy, eq_of_mem_treePartitionBlock_of_mem hx hxA ▸ hxy⟩
    · have hxη : x ∈ treePartitionBlock F A η := mem_treePartitionBlock_iff.mpr
        (ReflTransGen.head ((Digraph.cutOutArcs_adj F A x y).mpr ⟨hxA, hxy⟩)
          (mem_treePartitionBlock_iff.mp hy))
      exact (Set.disjoint_left.mp
        (pairwiseDisjoint_treePartitionBlock hF A hζ hη hne) hx hxη).elim
  · rintro rfl
    exact hF.isAcyclic ζ
      (TransGen.head' hζy (reflTransGen_of_cutOutArcs (mem_treePartitionBlock_iff.mp hy)))

private lemma transGen_of_quotientForest_adj {F : Digraph V} (hF : F.IsInForest) {A : Set V}
    {ζ η : V} (h : (quotientForest F A).Adj ζ η) : TransGen F.Adj ζ η := by
  obtain ⟨-, -, y, hy, hζy⟩ := (quotientForest_adj_iff hF).mp h
  exact TransGen.head' hζy (reflTransGen_of_cutOutArcs (mem_treePartitionBlock_iff.mp hy))

/-- If `F` is an entering forest, then `quotientForest F A` is an entering forest. -/
theorem isInForest_quotientForest {F : Digraph V} (hF : F.IsInForest) (A : Set V) :
    (quotientForest F A).IsInForest := by
  refine Digraph.isInForest_iff.mpr ⟨fun u huu ↦ ?_, fun ζ η₁ η₂ h₁ h₂ ↦ ?_⟩
  · have hsub : ∀ {a b : V}, TransGen (quotientForest F A).Adj a b → TransGen F.Adj a b := by
      intro a b hab
      induction hab with
      | single h => exact transGen_of_quotientForest_adj hF h
      | tail _ h ih => exact ih.trans (transGen_of_quotientForest_adj hF h)
    exact hF.isAcyclic u (hsub huu)
  · obtain ⟨-, hη₁, y₁, hy₁, hζy₁⟩ := (quotientForest_adj_iff hF).mp h₁
    obtain ⟨-, hη₂, y₂, hy₂, hζy₂⟩ := (quotientForest_adj_iff hF).mp h₂
    have hy : y₁ = y₂ := hF.eq_of_adj_left hζy₁ hζy₂
    subst hy
    by_contra hne
    exact Set.disjoint_left.mp (pairwiseDisjoint_treePartitionBlock hF A hη₁ hη₂ hne) hy₁ hy₂

private lemma exists_quotientForest_path_of_reflTransGen {F : Digraph V} (hF : F.IsInForest)
    {A : Set V} {α : V} (hα : α ∈ A) {w : V} (hwα : ReflTransGen F.Adj w α) :
    ∃ η ∈ A, w ∈ treePartitionBlock F A η ∧ ReflTransGen (quotientForest F A).Adj η α := by
  induction hwα using ReflTransGen.head_induction_on with
  | refl => exact ⟨α, hα, self_mem_treePartitionBlock F A α, .refl⟩
  | @head x z hxz _ ih =>
    obtain ⟨η, hη, hzη, hηα⟩ := ih
    by_cases hx : x ∈ A
    · have hxη : (quotientForest F A).Adj x η :=
        (quotientForest_adj_iff hF).mpr ⟨hx, hη, z, hzη, hxz⟩
      exact ⟨x, hx, self_mem_treePartitionBlock F A x, ReflTransGen.head hxη hηα⟩
    · exact ⟨η, hη, mem_treePartitionBlock_iff.mpr (ReflTransGen.head
        ((Digraph.cutOutArcs_adj F A x z).mpr ⟨hx, hxz⟩) (mem_treePartitionBlock_iff.mp hzη)),
        hηα⟩

private lemma reflTransGen_induce_quotientForest_iff {F : Digraph V} {A : Set V} {β α : V}
    (hβ : β ∈ A) (hα : α ∈ A) :
    ReflTransGen ((quotientForest F A).induce A).Adj ⟨β, hβ⟩ ⟨α, hα⟩ ↔
      ReflTransGen (quotientForest F A).Adj β α := by
  constructor
  · have hfwd : ∀ a b : A, ReflTransGen ((quotientForest F A).induce A).Adj a b →
        ReflTransGen (quotientForest F A).Adj a.1 b.1 := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (induce_adj.mp hstep)
    exact hfwd ⟨β, hβ⟩ ⟨α, hα⟩
  · intro h
    induction h with
    | refl => exact .refl
    | @tail c d _ hcd ih => exact (ih hcd.1).tail (induce_adj.mpr hcd)

/-- If `T` is a strict rooted in-tree rooted at `δ` and `δ ∈ A`, then the quotient digraph induced
on `A` is a strict rooted in-tree rooted at `⟨δ, hδ⟩`. -/
theorem isStrictRootedInTree_induce_quotientForest {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) {A : Set V} (hδ : δ ∈ A) :
    ((quotientForest T A).induce A).IsStrictRootedInTree ⟨δ, hδ⟩ := by
  have hF : T.IsInForest := isInForest_of_isStrictRootedInTree hT
  have hQ : ((quotientForest T A).induce A).IsInForest :=
    (isInForest_quotientForest hF A).induce A
  refine ⟨hQ.isLoopless, fun ⟨w, _⟩ hstep ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨-, -, y, -, hδy⟩ := (quotientForest_adj_iff hF).mp (induce_adj.mp hstep)
    exact hT.isSink y hδy
  · obtain ⟨pT, -, -⟩ := hT.2.2 v
    have hvδ : ReflTransGen T.Adj v δ := nonempty_arrowWalk_iff_reflTransGen.mp ⟨pT⟩
    obtain ⟨η, hη, hvη, hηδ⟩ := exists_quotientForest_path_of_reflTransGen hF hδ hvδ
    have hv_eq : v = η := eq_of_mem_treePartitionBlock_of_mem hvη hv
    subst hv_eq
    obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
      ((reflTransGen_induce_quotientForest_iff hv hδ).mpr hηδ)
    exact ⟨p, trivial, fun q _ ↦ hQ.eq_of_arrowWalk q p⟩

/-- For any vertex `d ∉ treePartitionBlock F A ζ` in an entering forest `F`, `d` is reachable in
`F` from some vertex of `treePartitionBlock F A ζ` if and only if `d` is reachable from `ζ`. -/
theorem exists_mem_treePartitionBlock_reflTransGen_iff {F : Digraph V} (hF : F.IsInForest)
    {A : Set V} {ζ d : V} (hd : d ∉ treePartitionBlock F A ζ) :
    (∃ u ∈ treePartitionBlock F A ζ, ReflTransGen F.Adj u d) ↔ ReflTransGen F.Adj ζ d := by
  refine ⟨fun ⟨u, hu, hud⟩ ↦ ?_, fun hζd ↦ ⟨ζ, self_mem_treePartitionBlock F A ζ, hζd⟩⟩
  rw [mem_treePartitionBlock_iff] at hu
  induction hu using ReflTransGen.head_induction_on with
  | refl => exact hud
  | @head x w hxw hwζ ih =>
    rcases (hF.reflTransGen_iff_of_adj ((Digraph.cutOutArcs_adj F A x w).mp hxw).2).mp hud
      with rfl | hwd
    · exact (hd (mem_treePartitionBlock_iff.mpr (ReflTransGen.head hxw hwζ))).elim
    · exact ih hwd

/-- Reachability in an entering forest `F` from `treePartitionBlock F A β` to
`treePartitionBlock F A α` (for `α, β ∈ A`) is equivalent to reachability from `β` to `α` in
`quotientForest F A`. -/
theorem lemma6_reachability_iff_quotientForest {F : Digraph V} (hF : F.IsInForest) {A : Set V}
    {α β : V} (hα : α ∈ A) (hβ : β ∈ A) :
    (∃ u ∈ treePartitionBlock F A β, ∃ v ∈ treePartitionBlock F A α, ReflTransGen F.Adj u v) ↔
      ReflTransGen (quotientForest F A).Adj β α := by
  constructor
  · rintro ⟨u, huβ, v, hvα, huv⟩
    have huα : ReflTransGen F.Adj u α :=
      huv.trans (reflTransGen_of_cutOutArcs (mem_treePartitionBlock_iff.mp hvα))
    clear v hvα huv
    rw [mem_treePartitionBlock_iff] at huβ
    have hβα : ReflTransGen F.Adj β α := by
      induction huβ using ReflTransGen.head_induction_on with
      | refl => exact huα
      | @head x w hxw _ ih =>
        have hxw' := (Digraph.cutOutArcs_adj F A x w).mp hxw
        rcases (hF.reflTransGen_iff_of_adj hxw'.2).mp huα with rfl | hwα
        · exact (hxw'.1 hα).elim
        · exact ih hwα
    obtain ⟨η, -, hβη, hηα⟩ := exists_quotientForest_path_of_reflTransGen hF hα hβα
    exact eq_of_mem_treePartitionBlock_of_mem hβη hβ ▸ hηα
  · intro h
    have hβα : ReflTransGen F.Adj β α := by
      clear hα hβ
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        exact ih.trans (transGen_of_quotientForest_adj hF hstep).to_reflTransGen
    exact ⟨β, self_mem_treePartitionBlock F A β, α, self_mem_treePartitionBlock F A α, hβα⟩

/-- Reachability from `treePartitionBlock F A β` to `treePartitionBlock F A α` in `F` coincides
with reachability from `⟨β, hβ⟩` to `⟨α, hα⟩` in `(quotientForest F A).induce A`. -/
theorem lemma6_reachability_iff_induce_quotientForest {F : Digraph V} (hF : F.IsInForest)
    {A : Set V} {α β : V} (hα : α ∈ A) (hβ : β ∈ A) :
    (∃ u ∈ treePartitionBlock F A β, ∃ v ∈ treePartitionBlock F A α, ReflTransGen F.Adj u v) ↔
      ReflTransGen ((quotientForest F A).induce A).Adj ⟨β, hβ⟩ ⟨α, hα⟩ :=
  (lemma6_reachability_iff_quotientForest hF hα hβ).trans
    (reflTransGen_induce_quotientForest_iff hβ hα).symm

/-- Unreachability of `treePartitionBlock F A α` from `treePartitionBlock F A β` in `F` is
equivalent to unreachability of `α` from `β` in `quotientForest F A`. -/
theorem lemma6_unreachability_iff_quotientForest {F : Digraph V} (hF : F.IsInForest) {A : Set V}
    {α β : V} (hα : α ∈ A) (hβ : β ∈ A) :
    (∀ u ∈ treePartitionBlock F A β, ∀ v ∈ treePartitionBlock F A α, ¬ ReflTransGen F.Adj u v) ↔
      ¬ ReflTransGen (quotientForest F A).Adj β α := by
  rw [← lemma6_reachability_iff_quotientForest hF hα hβ]
  push Not
  rfl

/-- Specialization of block-to-quotient reachability equivalence to a strict rooted in-tree
`T`. -/
theorem lemma6_tree_reachability_iff_quotientForest {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) {A : Set V} {α β : V} (hα : α ∈ A) (hβ : β ∈ A) :
    (∃ u ∈ treePartitionBlock T A β, ∃ v ∈ treePartitionBlock T A α, ReflTransGen T.Adj u v) ↔
      ReflTransGen (quotientForest T A).Adj β α :=
  lemma6_reachability_iff_quotientForest (isInForest_of_isStrictRootedInTree hT) hα hβ

/-- On a finite vertex type, for any entering forest `F` and any nonempty subfamily
`M ⊆ treePartition F A`, there exists `X ∈ M` from which no element of `M \ {X}` is reachable in
`F`. -/
theorem lemma7_exists_unreachable_block_in_treePartition [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {A : Set V} {M : Set (Set V)} (hM_sub : M ⊆ treePartition F A)
    (hM : M.Nonempty) :
    ∃ X ∈ M, ∀ Y ∈ M \ {X}, ∀ u ∈ X, ∀ v ∈ Y, ¬ ReflTransGen F.Adj u v := by
  let B : Set V := {α ∈ A | treePartitionBlock F A α ∈ M}
  have hB : B.Nonempty := by
    obtain ⟨X₀, hX₀⟩ := hM
    obtain ⟨α₀, hα₀, rfl⟩ := hM_sub hX₀
    exact ⟨α₀, hα₀, hX₀⟩
  obtain ⟨β, ⟨hβA, hβM⟩, hβ_unreach⟩ :=
    claim3_exists_unreachable_in_subset (isInForest_quotientForest hF A) hB
  refine ⟨treePartitionBlock F A β, hβM, fun Y hY ↦ ?_⟩
  obtain ⟨α, hαA, rfl⟩ := hM_sub hY.1
  have hαB : α ∈ B \ {β} := ⟨⟨hαA, hY.1⟩, fun heq ↦ hY.2 (congrArg _ heq)⟩
  exact (lemma6_unreachability_iff_quotientForest hF hαA hβA).mpr (hβ_unreach α hαB)

/-- On a finite vertex type, for any entering forest `F` and any subfamily `M ⊆ treePartition F A`
with `1 < M.ncard`, there exists `X ∈ M` from which no element of `M \ {X}` is reachable in
`F`. -/
theorem lemma7_exists_unreachable_block_of_one_lt_ncard [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {A : Set V} {M : Set (Set V)} (hM_sub : M ⊆ treePartition F A)
    (hM : 1 < M.ncard) :
    ∃ X ∈ M, ∀ Y ∈ M \ {X}, ∀ u ∈ X, ∀ v ∈ Y, ¬ ReflTransGen F.Adj u v :=
  lemma7_exists_unreachable_block_in_treePartition hF hM_sub
    (Set.nonempty_of_ncard_ne_zero (by omega))

/-- Formulation of unreachable-block existence for an arbitrary tree partition `N` and subfamily
`M ⊆ N` with `1 < M.ncard`. -/
theorem lemma7_exists_unreachable_block_of_isTreePartition [Finite V] {F : Digraph V}
    (hF : F.IsInForest) {N M : Set (Set V)} (hN : IsTreePartition F N) (hM_sub : M ⊆ N)
    (hM : 1 < M.ncard) :
    ∃ X ∈ M, ∀ Y ∈ M \ {X}, ∀ u ∈ X, ∀ v ∈ Y, ¬ ReflTransGen F.Adj u v := by
  rw [eq_treePartition_treePartitionRoots hF hN] at hM_sub
  exact lemma7_exists_unreachable_block_of_one_lt_ncard hF hM_sub hM

/-- Specialization of unreachable-block existence to a finite strict rooted in-tree `T`. -/
theorem lemma7_tree_exists_unreachable_block_of_one_lt_ncard [Finite V] {T : Digraph V} {δ : V}
    (hT : T.IsStrictRootedInTree δ) {A : Set V} {M : Set (Set V)}
    (hM_sub : M ⊆ treePartition T A) (hM : 1 < M.ncard) :
    ∃ X ∈ M, ∀ Y ∈ M \ {X}, ∀ u ∈ X, ∀ v ∈ Y, ¬ ReflTransGen T.Adj u v :=
  lemma7_exists_unreachable_block_of_one_lt_ncard
    (isInForest_of_isStrictRootedInTree hT) hM_sub hM

end TreePartitionTheory

end Papers.arxiv_2501_19068
