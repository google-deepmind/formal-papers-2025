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
public import Mathlib.Combinatorics.SimpleGraph.Matching

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The `Greedy Edmonds` Algorithm, Matching Equivalence, and Ordering Lemma

Formalization of Algorithm 3 (`Greedy Edmonds`), the matching equivalence when `G.cliqueNum ≤ 2`,
and the restricted-partition vertex-ordering lemma from Galesi, Huynh, Patey, and Ranjbar
(`arXiv:2505.00922v2`, Section 1 line 226 and Section 6 lines 496–544).

## Main declarations

* `Papers.arxiv_2505_00922.IsGreedyEdmondsPartition`,
  `Papers.arxiv_2505_00922.isGreedyEdmondsPartition_iff_isOptimal_of_cliqueNum_le_two`,
  `Papers.arxiv_2505_00922.exists_isGreedyEdmondsPartition`,
  `Papers.arxiv_2505_00922.Iso.cliqueNum_eq`,
  `Papers.arxiv_2505_00922.IsMaximumClique.mapIso`,
  `Papers.arxiv_2505_00922.IsGreedyEdmondsPartition.mapIso`:
  Algorithm 3 (`Greedy Edmonds`), existence, and universe-polymorphic isomorphism invariance.
* `Papers.arxiv_2505_00922.CliquePartition.card_eq_one_or_two_of_cliqueNum_le_two`,
  `Papers.arxiv_2505_00922.CliquePartition.edgeCount_eq_card_filter_two_of_cliqueNum_le_two`,
  `Papers.arxiv_2505_00922.CliquePartition.toMatching`,
  `Papers.arxiv_2505_00922.CliquePartition.isMatching_toMatching`,
  `Papers.arxiv_2505_00922.CliquePartition.edgeSet_ncard_toMatching`,
  `Papers.arxiv_2505_00922.cliquePartitionOfMatching`,
  `Papers.arxiv_2505_00922.edgeCount_cliquePartitionOfMatching`,
  `Papers.arxiv_2505_00922.optCliquePartitionEdges_eq_maxMatching`,
  `Papers.arxiv_2505_00922.isOptimal_iff_isMaximumMatching_of_cliqueNum_le_two`:
  bijection with Mathlib's `SimpleGraph.Subgraph.IsMatching` when `G.cliqueNum ≤ 2`.
* `Papers.arxiv_2505_00922.CliquePartition.maxRestrictedPartSize`,
  `Papers.arxiv_2505_00922.CliquePartition.IsInMaxRestrictedPart`,
  `CliquePartition.card_sdiff_le_card_sdiff_add_one_of_restrictedEdgeCount_le`,
  `CliquePartition.exists_ordering_of_restrictedEdgeCount_eq_min`:
  maximum restricted part size, swap optimality, and the greedy vertex-ordering lemma.

## Source correspondence

* Section 1 (line 226) & Section 6 (lines 496–528, Algorithm 3 `Greedy Edmonds`):
  `IsGreedyEdmondsPartition`, `exists_isGreedyEdmondsPartition`,
  `IsGreedyEdmondsPartition.mapIso`, `CliquePartition.toMatching`, `cliquePartitionOfMatching`,
  `optCliquePartitionEdges_eq_maxMatching`,
  `isOptimal_iff_isMaximumMatching_of_cliqueNum_le_two`.
* Section 6 (lines 537–544):
  `CliquePartition.maxRestrictedPartSize`, `CliquePartition.IsInMaxRestrictedPart`,
  `CliquePartition.exists_ordering_of_restrictedEdgeCount_eq_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

universe u v

/-! ### Algorithm 3 (`Greedy Edmonds`) -/

section GreedyEdmondsDef

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Inductive predicate characterizing the clique partitions of `G` that can be output by a run
of the `Greedy Edmonds` algorithm: while `3 ≤ G.cliqueNum`, it selects a maximum clique `X`
(`G.IsMaximumClique X`) and recurses on `G - X`; once `G.cliqueNum ≤ 2`, it returns an optimal
clique partition of the remaining graph. -/
inductive IsGreedyEdmondsPartition :
    {W : Type u} → [Fintype W] → [DecidableEq W] →
      (G : SimpleGraph W) → CliquePartition G → Prop
  | base {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
      (hω : G.cliqueNum ≤ 2) {P : CliquePartition G} (hP : P.IsOptimal) :
      IsGreedyEdmondsPartition G P
  | step {W : Type u} [Fintype W] [DecidableEq W] {G : SimpleGraph W}
      [Nonempty W] (hω : 3 ≤ G.cliqueNum) {X : Finset W} (hX : G.IsMaximumClique X)
      {P' : CliquePartition (G.induce {v : W | v ∉ X})}
      (hP' : IsGreedyEdmondsPartition (G.induce {v : W | v ∉ X}) P') :
      IsGreedyEdmondsPartition G
        (CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX) P')

/-- When `G.cliqueNum ≤ 2`, a clique partition is a `Greedy Edmonds` output if and only if it is
optimal. -/
theorem isGreedyEdmondsPartition_iff_isOptimal_of_cliqueNum_le_two
    {G : SimpleGraph V} (hω : G.cliqueNum ≤ 2) {P : CliquePartition G} :
    IsGreedyEdmondsPartition G P ↔ P.IsOptimal := by
  refine ⟨fun h ↦ ?_, fun hP ↦ .base hω hP⟩
  cases h with
  | base _ hP => exact hP
  | step hω' _ _ => omega

/-- Every finite simple graph admits a `Greedy Edmonds` clique partition. -/
theorem exists_isGreedyEdmondsPartition (G : SimpleGraph V) :
    ∃ P : CliquePartition G, IsGreedyEdmondsPartition G P := by
  suffices ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      Fintype.card W = n → ∃ P : CliquePartition H, IsGreedyEdmondsPartition H P by
    exact this (Fintype.card V) G rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ H hcard
    by_cases hω : H.cliqueNum ≤ 2
    · obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition H; exact ⟨P, .base hω hP⟩
    · have hω3 : 3 ≤ H.cliqueNum := by omega
      obtain ⟨X, hX⟩ := exists_isMaximumClique H
      have hXcard : X.card = H.cliqueNum := H.maximumClique_card_eq_cliqueNum X hX
      obtain ⟨v₀, hv₀⟩ : X.Nonempty := by rw [← Finset.card_pos, hXcard]; omega
      have : Nonempty W := ⟨v₀⟩
      have hlt : Fintype.card {v : W | v ∉ X} < n := by
        rw [← hcard]
        refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
          (b := v₀) fun ⟨⟨_, hv⟩, rfl⟩ ↦ hv hv₀
      obtain ⟨P', hP'⟩ := ih (Fintype.card {v : W | v ∉ X}) hlt (H.induce {v : W | v ∉ X}) rfl
      exact ⟨CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX) P',
        .step hω3 hX hP'⟩

/-- Graph isomorphisms preserve the clique number `SimpleGraph.cliqueNum`. -/
theorem Iso.cliqueNum_eq {V' : Type*} {W' : Type*} [Finite V'] [Finite W']
    {G : SimpleGraph V'} {H : SimpleGraph W'} (e : G ≃g H) :
    G.cliqueNum = H.cliqueNum := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, hX⟩ := exists_isMaximumClique G
    have hcl : H.IsClique ((X.map e.toEmbedding.toEmbedding) : Set W') := by
      rw [Finset.coe_map]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.map_adj_iff.mpr (hX.isClique ha hb (e.injective.ne_iff.mp hne))
    have hle := hcl.card_le_cliqueNum
    rwa [Finset.card_map, G.maximumClique_card_eq_cliqueNum X hX] at hle
  · obtain ⟨Y, hY⟩ := exists_isMaximumClique H
    have hcl : G.IsClique ((Y.map e.symm.toEmbedding.toEmbedding) : Set V') := by
      rw [Finset.coe_map]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      exact e.symm.map_adj_iff.mpr (hY.isClique ha hb (e.symm.injective.ne_iff.mp hne))
    have hle := hcl.card_le_cliqueNum
    rwa [Finset.card_map, H.maximumClique_card_eq_cliqueNum Y hY] at hle

/-- Graph isomorphisms transport maximum cliques (`SimpleGraph.IsMaximumClique`). -/
theorem IsMaximumClique.mapIso {V' : Type*} {W' : Type*} [Finite V'] [Finite W']
    {G : SimpleGraph V'} {H : SimpleGraph W'} (e : G ≃g H) {X : Finset V'}
    (hX : G.IsMaximumClique X) :
    H.IsMaximumClique (X.map e.toEmbedding.toEmbedding) := by
  rw [isMaximumClique_iff_isClique_and_card_eq]
  refine ⟨?_, by rw [Finset.card_map, G.maximumClique_card_eq_cliqueNum X hX, Iso.cliqueNum_eq e]⟩
  rw [Finset.coe_map]; rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
  exact e.map_adj_iff.mpr (hX.isClique ha hb (e.injective.ne_iff.mp hne))

/-- Transporting a `Greedy Edmonds` clique partition along a graph isomorphism `e : G ≃g H`
between graphs in arbitrary universes yields a `Greedy Edmonds` clique partition of `H`. -/
theorem IsGreedyEdmondsPartition.mapIso {V' : Type u} {W' : Type v}
    [Fintype V'] [DecidableEq V'] [Fintype W'] [DecidableEq W']
    {G : SimpleGraph V'} {H : SimpleGraph W'} (e : G ≃g H)
    {P : CliquePartition G} (hP : IsGreedyEdmondsPartition G P) :
    IsGreedyEdmondsPartition H (P.mapIso e) := by
  induction hP generalizing W' with
  | base hω hPopt =>
    refine .base (Iso.cliqueNum_eq e ▸ hω) ?_
    rw [CliquePartition.isOptimal_iff] at hPopt ⊢
    rw [CliquePartition.edgeCount_mapIso, hPopt, optCliquePartitionEdges_eq_of_iso e]
  | @step V'' _ _ G' _ hω X hX P' _ ih =>
    have : Nonempty W' := Nonempty.map e ‹Nonempty V''›
    let Y : Finset W' := X.map e.toEmbedding.toEmbedding
    have hY : H.IsMaximumClique Y := IsMaximumClique.mapIso e hX
    let e' : G'.induce {v : V'' | v ∉ X} ≃g H.induce {w : W' | w ∉ Y} :=
      { toFun := fun u ↦ ⟨e u.1, fun h ↦ by
          obtain ⟨a, ha, hau⟩ := Finset.mem_map.mp h
          exact u.2 (e.injective hau ▸ ha)⟩
        invFun := fun w ↦ ⟨e.symm w.1, fun h ↦
          w.2 (Finset.mem_map.mpr ⟨e.symm w.1, h, e.apply_symm_apply w.1⟩)⟩
        left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
        map_rel_iff' := fun {u v} ↦ e.map_adj_iff }
    convert IsGreedyEdmondsPartition.step (Iso.cliqueNum_eq e ▸ hω) hY (ih e') using 1
    ext Z
    rw [CliquePartition.mem_cons_parts_iff]
    change Z ∈
        ((CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX) P').parts).image
          (Finset.map e.toEmbedding.toEmbedding) ↔
      Z = Y ∨ ∃ Z₁ ∈ P'.parts.image (Finset.map e'.toEmbedding.toEmbedding),
        Z₁.map (Embedding.subtype _) = Z
    simp only [Finset.mem_image, CliquePartition.mem_cons_parts_iff, Y]
    refine ⟨?_, ?_⟩
    · rintro ⟨A, rfl | ⟨U, hU, rfl⟩, rfl⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨U.map e'.toEmbedding.toEmbedding, ⟨U, hU, rfl⟩, ?_⟩
        rw [Finset.map_map, Finset.map_map]; rfl
    · rintro (rfl | ⟨_, ⟨U, hU, rfl⟩, rfl⟩)
      · exact ⟨X, Or.inl rfl, rfl⟩
      · refine ⟨U.map (Embedding.subtype _), Or.inr ⟨U, hU, rfl⟩, ?_⟩
        rw [Finset.map_map, Finset.map_map]; rfl

end GreedyEdmondsDef

/-! ### Matching equivalence when `G.cliqueNum ≤ 2` -/

section MatchingPartHelper

variable {V : Type*} [DecidableEq V]

private noncomputable def matchingPart {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) (v : V) : Finset V := by
  classical
  exact if hv : v ∈ M.verts then {v, (hM hv).choose} else {v}

private lemma matchingPart_pos {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    {v : V} (hv : v ∈ M.verts) : matchingPart M hM v = {v, (hM hv).choose} := by
  classical
  change (if hv' : v ∈ M.verts then ({v, (hM hv').choose} : Finset V) else {v}) = _
  split_ifs
  rfl

private lemma matchingPart_neg {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    {v : V} (hv : v ∉ M.verts) : matchingPart M hM v = {v} := by
  classical
  change (if hv' : v ∈ M.verts then ({v, (hM hv').choose} : Finset V) else {v}) = _
  split_ifs
  rfl

private lemma mem_matchingPart_self {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    (v : V) : v ∈ matchingPart M hM v := by
  by_cases hv : v ∈ M.verts
  · rw [matchingPart_pos M hM hv]; exact Finset.mem_insert_self v _
  · rw [matchingPart_neg M hM hv]; exact Finset.mem_singleton_self v

private lemma matchingPart_eq_pair_of_adj {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) {u v : V} (huv : M.Adj u v) :
    matchingPart M hM u = {u, v} := by
  have hu : u ∈ M.verts := M.edge_vert huv
  rw [matchingPart_pos M hM hu, (hM hu).unique (hM hu).choose_spec.1 huv]

private lemma matchingPart_eq_of_mem {G : SimpleGraph V} (M : G.Subgraph) (hM : M.IsMatching)
    {u v : V} (hv : v ∈ matchingPart M hM u) :
    matchingPart M hM v = matchingPart M hM u := by
  by_cases hu : u ∈ M.verts
  · rw [matchingPart_pos M hM hu] at hv ⊢
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact matchingPart_pos M hM hu
    · rw [Finset.mem_singleton.mp hv',
        matchingPart_eq_pair_of_adj M hM (hM hu).choose_spec.1.symm, Finset.pair_comm]
  · rw [matchingPart_neg M hM hu] at hv ⊢
    rw [Finset.mem_singleton.mp hv, matchingPart_neg M hM hu]

end MatchingPartHelper

section MatchingEquivalence

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace CliquePartition

variable {G : SimpleGraph V}

/-- When `G.cliqueNum ≤ 2`, every part `X ∈ P.parts` of a clique partition `P` of `G` has
cardinality `1` (a singleton vertex) or `2` (a matching edge). -/
theorem card_eq_one_or_two_of_cliqueNum_le_two (P : CliquePartition G)
    (hω : G.cliqueNum ≤ 2) {X : Finset V} (hX : X ∈ P.parts) :
    X.card = 1 ∨ X.card = 2 := by
  have hpos : 0 < X.card := Finset.card_pos.mpr (P.nonempty hX)
  have hle : X.card ≤ 2 := (P.isClique hX).card_le_cliqueNum.trans hω
  omega

/-- When `G.cliqueNum ≤ 2`, every part `X ∈ P.parts` has cardinality `1` or `2`, and the
internal edge count `P.edgeCount` equals the number of `2`-element parts in `P`. -/
theorem edgeCount_eq_card_filter_two_of_cliqueNum_le_two (P : CliquePartition G)
    (hω : G.cliqueNum ≤ 2) :
    (∀ X ∈ P.parts, X.card = 1 ∨ X.card = 2) ∧
      P.edgeCount = (P.parts.filter (fun X ↦ X.card = 2)).card := by
  refine ⟨fun X hX ↦ P.card_eq_one_or_two_of_cliqueNum_le_two hω hX, ?_⟩
  rw [edgeCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  rcases P.card_eq_one_or_two_of_cliqueNum_le_two hω hX with h | h <;> simp [h]

/-- The matching subgraph associated with a clique partition `P` of a triangle-free graph
(`G.cliqueNum ≤ 2`): its vertices are those in `2`-element parts of `P`, and its edges are the
internal edges of `P`. -/
noncomputable def toMatching (P : CliquePartition G) (hω : G.cliqueNum ≤ 2) : G.Subgraph where
  verts := {v : V | (P.partOf v).card = 2}
  Adj u v := s(u, v) ∈ P.internalEdges
  adj_sub := fun huv ↦ by
    obtain ⟨hne, heq⟩ := P.mem_internalEdges_iff_partOf.mp huv
    exact P.adj_of_partOf_eq heq hne
  edge_vert := fun {u v} huv ↦ by
    obtain ⟨hne, heq⟩ := P.mem_internalEdges_iff_partOf.mp huv
    have hsub : ({u, v} : Finset V) ⊆ P.partOf u := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact P.mem_partOf _
      · rw [Finset.mem_singleton.mp hx', heq]; exact P.mem_partOf v
    have hge : 2 ≤ (P.partOf u).card := by
      simpa [Finset.card_pair hne] using Finset.card_le_card hsub
    rcases P.card_eq_one_or_two_of_cliqueNum_le_two hω (P.partOf_mem_parts u) with h1 | h2
    · omega
    · exact h2
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

/-- Vertex membership characterization for `CliquePartition.toMatching`. -/
@[simp]
theorem toMatching_verts_iff (P : CliquePartition G) (hω : G.cliqueNum ≤ 2) (v : V) :
    v ∈ (P.toMatching hω).verts ↔ (P.partOf v).card = 2 := by
  rfl

/-- The vertex set of `P.toMatching hω` is the union of the `2`-element parts of `P`. -/
theorem toMatching_verts_eq (P : CliquePartition G) (hω : G.cliqueNum ≤ 2) :
    (P.toMatching hω).verts = ⋃ X ∈ P.parts.filter (fun X ↦ X.card = 2), (X : Set V) := by
  ext v
  simp only [toMatching_verts_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_coe]
  refine ⟨fun hv ↦ ⟨P.partOf v, ⟨P.partOf_mem_parts v, hv⟩, P.mem_partOf v⟩, ?_⟩
  rintro ⟨X, ⟨hXP, hcard⟩, hvX⟩
  rwa [P.partOf_eq_iff.mpr ⟨hXP, hvX⟩]

/-- Adjacency characterization for `CliquePartition.toMatching`. -/
@[simp]
theorem toMatching_adj_iff (P : CliquePartition G) (hω : G.cliqueNum ≤ 2) (u v : V) :
    (P.toMatching hω).Adj u v ↔ s(u, v) ∈ P.internalEdges := by
  rfl

/-- When `G.cliqueNum ≤ 2`, `P.toMatching hω` is a matching in the sense of Mathlib's
`SimpleGraph.Subgraph.IsMatching`. -/
theorem isMatching_toMatching (P : CliquePartition G) (hω : G.cliqueNum ≤ 2) :
    (P.toMatching hω).IsMatching := by
  intro v hv
  have hcard : (P.partOf v).card = 2 := (P.toMatching_verts_iff hω v).mp hv
  have herase : ((P.partOf v).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (P.mem_partOf v), hcard]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase
  have hw_mem : w ∈ (P.partOf v).erase v := by rw [hw_eq]; exact Finset.mem_singleton_self w
  have hw_ne : w ≠ v := (Finset.mem_erase.mp hw_mem).1
  have hw_part : P.partOf v = P.partOf w :=
    (P.mem_partOf_iff.mp (Finset.mem_erase.mp hw_mem).2).symm
  refine ⟨w, (P.toMatching_adj_iff hω v w).mpr
    (P.mem_internalEdges_iff_partOf.mpr ⟨hw_ne.symm, hw_part⟩), fun u hu ↦ ?_⟩
  obtain ⟨hvu, hpu⟩ := P.mem_internalEdges_iff_partOf.mp ((P.toMatching_adj_iff hω v u).mp hu)
  have hu_erase : u ∈ (P.partOf v).erase v :=
    Finset.mem_erase.mpr ⟨hvu.symm, P.mem_partOf_iff.mpr hpu.symm⟩
  rwa [hw_eq, Finset.mem_singleton] at hu_erase

/-- The edge set of `P.toMatching hω` coincides with `P.internalEdges`. -/
theorem edgeSet_toMatching (P : CliquePartition G) (hω : G.cliqueNum ≤ 2) :
    (P.toMatching hω).edgeSet = (P.internalEdges : Set (Sym2 V)) := by
  ext e; induction e using Sym2.ind with | _ u v => simp [Subgraph.mem_edgeSet]

/-- The number of edges in `P.toMatching hω` equals `P.edgeCount`. -/
@[simp]
theorem edgeSet_ncard_toMatching (P : CliquePartition G) (hω : G.cliqueNum ≤ 2) :
    (P.toMatching hω).edgeSet.ncard = P.edgeCount := by
  rw [P.edgeSet_toMatching hω, Set.ncard_coe_finset, P.card_internalEdges]

end CliquePartition

/-- The clique partition of `G` formed by taking each edge `{u, v}` of a matching `M` as a
`2`-clique and every unmatched vertex `w ∉ M.verts` as a singleton clique `{w}`. -/
noncomputable def cliquePartitionOfMatching {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) : CliquePartition G where
  parts := Finset.univ.image (matchingPart M hM)
  nonempty X hX := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
    exact ⟨v, mem_matchingPart_self M hM v⟩
  pairwiseDisjoint := by
    intro X hX Y hY hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hY
    refine Finset.disjoint_left.mpr fun x hxu hxv ↦ hne ?_
    exact (matchingPart_eq_of_mem M hM hxu).symm.trans (matchingPart_eq_of_mem M hM hxv)
  biUnion_eq_univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_biUnion.mpr ⟨matchingPart M hM v,
      Finset.mem_image_of_mem _ (Finset.mem_univ v), mem_matchingPart_self M hM v⟩
  isClique X hX := by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hX
    by_cases hv : v ∈ M.verts
    · rw [matchingPart_pos M hM hv]
      have hadj : G.Adj v (hM hv).choose := M.adj_sub (hM hv).choose_spec.1
      intro a ha b hb hne
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hne rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hne rfl).elim
    · rw [matchingPart_neg M hM hv]; simp

/-- The internal edges of `cliquePartitionOfMatching M hM` are precisely the edges of `M`. -/
theorem internalEdges_cliquePartitionOfMatching {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) :
    ((cliquePartitionOfMatching M hM).internalEdges : Set (Sym2 V)) = M.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  rw [Finset.mem_coe, CliquePartition.mem_internalEdges_iff, Subgraph.mem_edgeSet]
  refine ⟨?_, fun huv ↦ ?_⟩
  · rintro ⟨hne, X, hXP, huX, hvX⟩
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hXP
    by_cases hw : w ∈ M.verts
    · rw [matchingPart_pos M hM hw, Finset.mem_insert, Finset.mem_singleton] at huX hvX
      have hadj : M.Adj w (hM hw).choose := (hM hw).choose_spec.1
      rcases huX with rfl | rfl <;> rcases hvX with rfl | rfl
      · exact (hne rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hne rfl).elim
    · rw [matchingPart_neg M hM hw, Finset.mem_singleton] at huX hvX
      exact (hne (huX.trans hvX.symm)).elim
  · refine ⟨(M.adj_sub huv).ne, {u, v}, ?_, Finset.mem_insert_self u _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, matchingPart_eq_pair_of_adj M hM huv⟩

/-- The internal edge count of `cliquePartitionOfMatching M hM` equals `M.edgeSet.ncard`. -/
@[simp]
theorem edgeCount_cliquePartitionOfMatching {G : SimpleGraph V} (M : G.Subgraph)
    (hM : M.IsMatching) :
    (cliquePartitionOfMatching M hM).edgeCount = M.edgeSet.ncard := by
  rw [← (cliquePartitionOfMatching M hM).card_internalEdges, ← Set.ncard_coe_finset,
    internalEdges_cliquePartitionOfMatching M hM]

/-- Converting a matching `M` into a clique partition and back via `toMatching` recovers `M`. -/
@[simp]
theorem toMatching_cliquePartitionOfMatching {G : SimpleGraph V} (hω : G.cliqueNum ≤ 2)
    (M : G.Subgraph) (hM : M.IsMatching) :
    (cliquePartitionOfMatching M hM).toMatching hω = M := by
  ext v w
  · rw [CliquePartition.toMatching_verts_iff]
    have hpart : (cliquePartitionOfMatching M hM).partOf v = matchingPart M hM v :=
      (cliquePartitionOfMatching M hM).partOf_eq_iff.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), mem_matchingPart_self M hM v⟩
    rw [hpart]
    by_cases hv : v ∈ M.verts
    · have hne : v ≠ (hM hv).choose := (M.adj_sub (hM hv).choose_spec.1).ne
      simp [matchingPart_pos M hM hv, hv, Finset.card_pair hne]
    · simp [matchingPart_neg M hM hv, hv]
  · rw [CliquePartition.toMatching_adj_iff, ← Finset.mem_coe,
      internalEdges_cliquePartitionOfMatching M hM, Subgraph.mem_edgeSet]

/-- Converting a clique partition `P` (with `G.cliqueNum ≤ 2`) into a matching and back via
`cliquePartitionOfMatching` recovers `P`. -/
@[simp]
theorem cliquePartitionOfMatching_toMatching {G : SimpleGraph V} (P : CliquePartition G)
    (hω : G.cliqueNum ≤ 2) :
    cliquePartitionOfMatching (P.toMatching hω) (P.isMatching_toMatching hω) = P := by
  have hpart : ∀ v : V,
      matchingPart (P.toMatching hω) (P.isMatching_toMatching hω) v = P.partOf v := by
    intro v
    by_cases hv : v ∈ (P.toMatching hω).verts
    · rw [matchingPart_pos _ (P.isMatching_toMatching hω) hv]
      have hcard : (P.partOf v).card = 2 := (P.toMatching_verts_iff hω v).mp hv
      set w := ((P.isMatching_toMatching hω) hv).choose
      have hadj : s(v, w) ∈ P.internalEdges :=
        (P.toMatching_adj_iff hω v w).mp ((P.isMatching_toMatching hω) hv).choose_spec.1
      obtain ⟨hne, heq⟩ := P.mem_internalEdges_iff_partOf.mp hadj
      have hsub : ({v, w} : Finset V) ⊆ P.partOf v := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact P.mem_partOf _
        · rw [Finset.mem_singleton.mp hx', heq]; exact P.mem_partOf w
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard])
    · rw [matchingPart_neg _ (P.isMatching_toMatching hω) hv]
      have hcard : (P.partOf v).card = 1 := by
        rcases P.card_eq_one_or_two_of_cliqueNum_le_two hω (P.partOf_mem_parts v) with h1 | h2
        · exact h1
        · exact (hv ((P.toMatching_verts_iff hω v).mpr h2)).elim
      exact Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr (P.mem_partOf v)) (by rw [Finset.card_singleton, hcard])
  ext X
  change X ∈ Finset.univ.image (matchingPart (P.toMatching hω) (P.isMatching_toMatching hω)) ↔
    X ∈ P.parts
  simp only [Finset.mem_image, Finset.mem_univ, true_and, hpart]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ P.partOf_mem_parts v, fun hX ↦ by
    obtain ⟨v, hv⟩ := P.nonempty hX; exact ⟨v, P.partOf_eq_iff.mpr ⟨hX, hv⟩⟩⟩

/-- When `G.cliqueNum ≤ 2`, the optimal clique partition edge count `optCliquePartitionEdges G`
equals the maximum cardinality of a matching (`SimpleGraph.Subgraph.IsMatching`) in `G`. -/
theorem optCliquePartitionEdges_eq_maxMatching {G : SimpleGraph V} (hω : G.cliqueNum ≤ 2) :
    optCliquePartitionEdges G =
      sSup {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k} := by
  let S : Set ℕ := {k : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k}
  obtain ⟨P, hP⟩ := exists_isOptimal_cliquePartition G
  have hmem : optCliquePartitionEdges G ∈ S :=
    ⟨P.toMatching hω, P.isMatching_toMatching hω, by rw [P.edgeSet_ncard_toMatching hω, hP]⟩
  have hle : ∀ k ∈ S, k ≤ optCliquePartitionEdges G := by
    rintro k ⟨M, hM, rfl⟩
    rw [← edgeCount_cliquePartitionOfMatching M hM]
    exact (cliquePartitionOfMatching M hM).edgeCount_le_optCliquePartitionEdges
  exact le_antisymm (le_csSup ⟨optCliquePartitionEdges G, hle⟩ hmem) (csSup_le ⟨_, hmem⟩ hle)

/-- When `G.cliqueNum ≤ 2`, a clique partition `P` of `G` is optimal if and only if
`P.toMatching hω` has maximum cardinality among all matchings of `G`. -/
theorem isOptimal_iff_isMaximumMatching_of_cliqueNum_le_two {G : SimpleGraph V}
    (hω : G.cliqueNum ≤ 2) (P : CliquePartition G) :
    P.IsOptimal ↔
      ∀ M : G.Subgraph, M.IsMatching → M.edgeSet.ncard ≤ (P.toMatching hω).edgeSet.ncard := by
  rw [P.isOptimal_iff_forall_le]
  refine ⟨fun h M hM ↦ ?_, fun h Q ↦ ?_⟩
  · rw [P.edgeSet_ncard_toMatching hω, ← edgeCount_cliquePartitionOfMatching M hM]
    exact h (cliquePartitionOfMatching M hM)
  · rw [← Q.edgeSet_ncard_toMatching hω, ← P.edgeSet_ncard_toMatching hω]
    exact h (Q.toMatching hω) (Q.isMatching_toMatching hω)

end MatchingEquivalence

/-! ### Restricted part sizes and vertex-ordering lemma -/

section OrderingLemma

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace CliquePartition

/-- The maximum cardinality `max_{Y ∈ P.parts} |Y \ C|` of a part in the restricted clique
partition `P - C`. -/
def maxRestrictedPartSize (P : CliquePartition G) (C : Finset V) : ℕ :=
  P.parts.sup (fun Y ↦ (Y \ C).card)

/-- Definitional expansion of `CliquePartition.maxRestrictedPartSize`. -/
lemma maxRestrictedPartSize_def (P : CliquePartition G) (C : Finset V) :
    P.maxRestrictedPartSize C = P.parts.sup (fun Y ↦ (Y \ C).card) := by
  rfl

/-- For every part `Y ∈ P.parts`, `(Y \ C).card ≤ P.maxRestrictedPartSize C`. -/
theorem card_sdiff_le_maxRestrictedPartSize (P : CliquePartition G) (C : Finset V)
    {Y : Finset V} (hY : Y ∈ P.parts) :
    (Y \ C).card ≤ P.maxRestrictedPartSize C := by
  rw [maxRestrictedPartSize_def]
  exact Finset.le_sup (f := fun Z : Finset V ↦ (Z \ C).card) hY

/-- On a nonempty vertex type, some part `Y ∈ P.parts` achieves
`(Y \ C).card = P.maxRestrictedPartSize C`. -/
theorem exists_mem_parts_card_sdiff_eq_maxRestrictedPartSize [Nonempty V]
    (P : CliquePartition G) (C : Finset V) :
    ∃ Y ∈ P.parts, (Y \ C).card = P.maxRestrictedPartSize C := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hne : P.parts.Nonempty := ⟨P.partOf v₀, P.partOf_mem_parts v₀⟩
  obtain ⟨Y, hY, hsup⟩ := Finset.exists_mem_eq_sup P.parts hne (fun Z ↦ (Z \ C).card)
  exact ⟨Y, hY, by rw [maxRestrictedPartSize_def, hsup]⟩

/-- A vertex `v : V` belongs to a maximum-size clique of the restricted clique partition `P - C` if
there is a part `Y ∈ P.parts` with `v ∈ Y \ C` and `(Y \ C).card = P.maxRestrictedPartSize C`. -/
def IsInMaxRestrictedPart (P : CliquePartition G) (C : Finset V) (v : V) : Prop :=
  ∃ Y ∈ P.parts, v ∈ Y \ C ∧ (Y \ C).card = P.maxRestrictedPartSize C

/-- Definitional expansion of `CliquePartition.IsInMaxRestrictedPart`. -/
lemma isInMaxRestrictedPart_def (P : CliquePartition G) (C : Finset V) (v : V) :
    P.IsInMaxRestrictedPart C v =
      (∃ Y ∈ P.parts, v ∈ Y \ C ∧ (Y \ C).card = P.maxRestrictedPartSize C) := by
  rfl

/-- Logical characterization of `CliquePartition.IsInMaxRestrictedPart`. -/
@[simp, grind =]
theorem isInMaxRestrictedPart_iff (P : CliquePartition G) (C : Finset V) (v : V) :
    P.IsInMaxRestrictedPart C v ↔
      ∃ Y ∈ P.parts, v ∈ Y \ C ∧ (Y \ C).card = P.maxRestrictedPartSize C := by
  rfl

private lemma choose_succ_two_nat (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ n 1

/-- Single-vertex swap optimality for `P.restrictedEdgeCount`: if `C` minimizes
`P.restrictedEdgeCount` among all subsets of cardinality `C.card`, then for any two parts
`Y, Y' ∈ P.parts` with `u ∈ Y ∩ C`, we have `(Y' \ C).card ≤ (Y \ C).card + 1`. -/
theorem card_sdiff_le_card_sdiff_add_one_of_restrictedEdgeCount_le
    (P : CliquePartition G) {C : Finset V}
    (hmin : ∀ X : Finset V, X.card = C.card → P.restrictedEdgeCount C ≤ P.restrictedEdgeCount X)
    {Y Y' : Finset V} (hY : Y ∈ P.parts) (hY' : Y' ∈ P.parts)
    {u : V} (huY : u ∈ Y) (huC : u ∈ C) :
    (Y' \ C).card ≤ (Y \ C).card + 1 := by
  by_contra! hlt
  obtain ⟨w, hw⟩ : (Y' \ C).Nonempty := Finset.card_pos.mp (by omega)
  have hwY' : w ∈ Y' := (Finset.mem_sdiff.mp hw).1
  have hwC : w ∉ C := (Finset.mem_sdiff.mp hw).2
  have hYY' : Y ≠ Y' := fun hEq ↦ by rw [hEq] at hlt; omega
  have hdisjYY' : Disjoint Y Y' := P.pairwiseDisjoint hY hY' hYY'
  have huY' : u ∉ Y' := Finset.disjoint_left.mp hdisjYY' huY
  have hwY : w ∉ Y := Finset.disjoint_right.mp hdisjYY' hwY'
  let C' : Finset V := insert w (C.erase u)
  have hw_erase : w ∉ C.erase u := fun h ↦ hwC (Finset.mem_of_mem_erase h)
  have hC'card : C'.card = C.card := by
    rw [Finset.card_insert_of_notMem hw_erase, Finset.card_erase_of_mem huC]
    have : 1 ≤ C.card := Finset.card_pos.mpr ⟨u, huC⟩; omega
  have hYC' : Y \ C' = insert u (Y \ C) := by
    ext x; simp only [C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun ⟨hxY, hnot⟩ ↦ ?_, ?_⟩
    · by_cases hxu : x = u
      · exact Or.inl hxu
      · exact Or.inr ⟨hxY, fun hxC ↦ hnot (Or.inr ⟨hxu, hxC⟩)⟩
    · rintro (rfl | ⟨hxY, hxC⟩)
      · exact ⟨huY, fun h ↦ h.elim (fun h1 ↦ hwY (h1 ▸ huY)) (fun h2 ↦ h2.1 rfl)⟩
      · exact ⟨hxY, fun h ↦ h.elim (fun h1 ↦ hwY (h1 ▸ hxY)) (fun h2 ↦ hxC h2.2)⟩
  have hY'C' : Y' \ C = insert w (Y' \ C') := by
    ext x; simp only [C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    refine ⟨fun ⟨hxY', hxC⟩ ↦ ?_, ?_⟩
    · by_cases hxw : x = w
      · exact Or.inl hxw
      · exact Or.inr ⟨hxY', fun h ↦ h.elim hxw (fun h2 ↦ hxC h2.2)⟩
    · rintro (rfl | ⟨hxY', hnot⟩)
      · exact ⟨hwY', hwC⟩
      · exact ⟨hxY', fun hxC ↦ hnot (Or.inr ⟨fun hEq ↦ huY' (hEq ▸ hxY'), hxC⟩)⟩
  have hother : ∀ Z ∈ P.parts, Z ≠ Y → Z ≠ Y' → Z \ C' = Z \ C := fun Z hZ hZY hZY' ↦ by
    have huZ : u ∉ Z := Finset.disjoint_left.mp (P.pairwiseDisjoint hY hZ hZY.symm) huY
    have hwZ : w ∉ Z := Finset.disjoint_left.mp (P.pairwiseDisjoint hY' hZ hZY'.symm) hwY'
    ext x; simp only [C', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hxZ, hnot⟩ ↦ ⟨hxZ, fun hxC ↦ hnot (Or.inr ⟨fun hEq ↦ huZ (hEq ▸ hxZ), hxC⟩)⟩,
      fun ⟨hxZ, hxC⟩ ↦ ⟨hxZ, fun h ↦ h.elim (fun h1 ↦ hwZ (h1 ▸ hxZ)) (fun h2 ↦ hxC h2.2)⟩⟩
  have hu_not_sdiff : u ∉ Y \ C := fun h ↦ (Finset.mem_sdiff.mp h).2 huC
  have hw_not_sdiff' : w ∉ Y' \ C' := fun h ↦
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self w _)
  have hY_choose : (Y \ C').card.choose 2 = (Y \ C).card.choose 2 + (Y \ C).card := by
    rw [hYC', Finset.card_insert_of_notMem hu_not_sdiff, choose_succ_two_nat]
  have hY'_card : (Y' \ C).card = (Y' \ C').card + 1 := by
    rw [hY'C', Finset.card_insert_of_notMem hw_not_sdiff']
  have hY'_choose : (Y' \ C).card.choose 2 = (Y' \ C').card.choose 2 + (Y' \ C').card := by
    rw [hY'_card, choose_succ_two_nat]
  have hsum_eq : P.restrictedEdgeCount C + (Y \ C).card =
      P.restrictedEdgeCount C' + (Y' \ C').card := by
    rw [restrictedEdgeCount_def, restrictedEdgeCount_def, ← Finset.add_sum_erase _ _ hY,
      ← Finset.add_sum_erase (P.parts.erase Y) _ (Finset.mem_erase.mpr ⟨hYY'.symm, hY'⟩)]
    conv_rhs =>
      rw [← Finset.add_sum_erase _ _ hY,
        ← Finset.add_sum_erase (P.parts.erase Y) _ (Finset.mem_erase.mpr ⟨hYY'.symm, hY'⟩)]
    have hrest : ∑ Z ∈ (P.parts.erase Y).erase Y', (Z \ C').card.choose 2 =
        ∑ Z ∈ (P.parts.erase Y).erase Y', (Z \ C).card.choose 2 :=
      Finset.sum_congr rfl fun Z hZ ↦ by
        have hZ1 := Finset.mem_erase.mp hZ; have hZ2 := Finset.mem_erase.mp hZ1.2
        rw [hother Z hZ2.2 hZ2.1 hZ1.1]
    rw [hrest, hY_choose, hY'_choose]; omega
  have hle := hmin C' hC'card; omega

private lemma exists_mem_sdiff_isInMaxRestrictedPart
    (P : CliquePartition G) {C A : Finset V} (hAC : A ⊆ C) (hcard : A.card < C.card)
    (hmin : ∀ X : Finset V, X.card = C.card → P.restrictedEdgeCount C ≤ P.restrictedEdgeCount X) :
    ∃ v ∈ C \ A, P.IsInMaxRestrictedPart A v := by
  have hCAne : (C \ A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAC]; omega
  obtain ⟨u, huCA⟩ := hCAne
  have huC : u ∈ C := (Finset.mem_sdiff.mp huCA).1
  have huA : u ∉ A := (Finset.mem_sdiff.mp huCA).2
  have : Nonempty V := ⟨u⟩
  obtain ⟨Y', hY', hY'max⟩ := P.exists_mem_parts_card_sdiff_eq_maxRestrictedPartSize A
  by_cases hhit : ∃ v ∈ Y' \ A, v ∈ C
  · obtain ⟨v, hvY'A, hvC⟩ := hhit
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvC, (Finset.mem_sdiff.mp hvY'A).2⟩,
      (P.isInMaxRestrictedPart_iff A v).mpr ⟨Y', hY', hvY'A, hY'max⟩⟩
  · push Not at hhit
    have hY'eq : Y' \ A = Y' \ C := by
      ext x; simp only [Finset.mem_sdiff]
      exact ⟨fun ⟨hxY', hxA⟩ ↦ ⟨hxY', hhit x (Finset.mem_sdiff.mpr ⟨hxY', hxA⟩)⟩,
        fun ⟨hxY', hxC⟩ ↦ ⟨hxY', fun hxA ↦ hxC (hAC hxA)⟩⟩
    let Y := P.partOf u
    have hY : Y ∈ P.parts := P.partOf_mem_parts u
    have huY : u ∈ Y := P.mem_partOf u
    have hswap := P.card_sdiff_le_card_sdiff_add_one_of_restrictedEdgeCount_le
      hmin hY hY' huY huC
    rw [← hY'eq, hY'max] at hswap
    have hsub : insert u (Y \ C) ⊆ Y \ A := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxYC
      · exact Finset.mem_sdiff.mpr ⟨huY, huA⟩
      · obtain ⟨hxY, hxC⟩ := Finset.mem_sdiff.mp hxYC
        exact Finset.mem_sdiff.mpr ⟨hxY, fun hxA ↦ hxC (hAC hxA)⟩
    have hu_not_YC : u ∉ Y \ C := fun h ↦ (Finset.mem_sdiff.mp h).2 huC
    have hle1 : (Y \ C).card + 1 ≤ (Y \ A).card := by
      rw [← Finset.card_insert_of_notMem hu_not_YC]; exact Finset.card_le_card hsub
    have hle2 : (Y \ A).card ≤ P.maxRestrictedPartSize A :=
      P.card_sdiff_le_maxRestrictedPartSize A hY
    exact ⟨u, huCA, (P.isInMaxRestrictedPart_iff A u).mpr
      ⟨Y, hY, Finset.mem_sdiff.mpr ⟨huY, huA⟩, by omega⟩⟩

/-- Greedy vertex-ordering lemma for restricted clique partitions: if `C` has cardinality `k` and
minimizes `P.restrictedEdgeCount C` among all `k`-element vertex sets, then `C` admits an ordering
`c = [c₀, ..., c_{k-1}]` such that each `c[i]` belongs to a maximum-size part of
`P - {c[0], ..., c[i-1]}`. -/
theorem exists_ordering_of_restrictedEdgeCount_eq_min
    (P : CliquePartition G) {C : Finset V} {k : ℕ} (hC : C.card = k)
    (hmin : ∀ X : Finset V, X.card = k → P.restrictedEdgeCount C ≤ P.restrictedEdgeCount X) :
    ∃ c : List V, c.Nodup ∧ c.toFinset = C ∧ c.length = k ∧
      ∀ i : Fin c.length, P.IsInMaxRestrictedPart ((c.take i).toFinset) c[i] := by
  have hmin' : ∀ X : Finset V, X.card = C.card →
      P.restrictedEdgeCount C ≤ P.restrictedEdgeCount X := fun X hX ↦ hmin X (hX.trans hC)
  suffices ∀ m : ℕ, m ≤ k →
      ∃ c : List V, c.Nodup ∧ c.toFinset ⊆ C ∧ c.length = m ∧
        ∀ i : Fin c.length, P.IsInMaxRestrictedPart ((c.take i).toFinset) c[i] by
    obtain ⟨c, hnodup, hsub, hlen, hord⟩ := this k (le_refl k)
    have hcard_eq : c.toFinset.card = C.card := by
      rw [List.toFinset_card_of_nodup hnodup, hlen, hC]
    exact ⟨c, hnodup, Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm), hlen, hord⟩
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨[], List.nodup_nil, Finset.empty_subset C, rfl, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    obtain ⟨c, hnodup, hsub, hlen, hord⟩ := ih (by omega)
    have hcard_lt : c.toFinset.card < C.card := by
      rw [List.toFinset_card_of_nodup hnodup, hlen, hC]; omega
    obtain ⟨v, hvCA, hvmax⟩ := P.exists_mem_sdiff_isInMaxRestrictedPart hsub hcard_lt hmin'
    have hvC : v ∈ C := (Finset.mem_sdiff.mp hvCA).1
    have hvc : v ∉ c := fun h ↦ (Finset.mem_sdiff.mp hvCA).2 (List.mem_toFinset.mpr h)
    let c' := c ++ [v]
    have hnodup' : c'.Nodup := List.nodup_append.mpr ⟨hnodup, List.nodup_singleton v,
      fun x hxc y hyv hxy ↦ hvc ((List.mem_singleton.mp hyv) ▸ hxy ▸ hxc)⟩
    have hsub' : c'.toFinset ⊆ C := fun x hx ↦ by
      simp only [c', List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.mem_union, Finset.mem_singleton] at hx
      exact hx.elim (fun h ↦ hsub h) (fun h ↦ h ▸ hvC)
    have hlen_c' : c'.length = c.length + 1 := by rw [List.length_append, List.length_singleton]
    refine ⟨c', hnodup', hsub', hlen_c'.trans (by rw [hlen]), fun i ↦ ?_⟩
    by_cases hi : i.val < c.length
    · rw [show c'[i] = c[i.val] from List.getElem_append_left hi,
        List.take_append_of_le_length (le_of_lt hi)]
      exact hord ⟨i.val, hi⟩
    · have hi_lt : i.val < c'.length := i.isLt
      have hi_eq : i.val = c.length := by omega
      have hget : c'[i] = v := by
        change c'[i.val] = v; rw [List.getElem_append_right (by omega)]; simp [hi_eq]
      have htake : c'.take i.val = c := by rw [hi_eq]; exact List.take_left
      rw [hget, htake]; exact hvmax

end CliquePartition

end OrderingLemma

end Papers.arxiv_2505_00922
