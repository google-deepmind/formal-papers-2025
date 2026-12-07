module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import TauCeti.Combinatorics.Graph.Orientation.Walk

import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Embracing Exchange Sequences for Directed Spanning Trees

This module formalizes the directed-graph theory of embracing exchange sequences from Section 2
of Bérczi and Nádor (*A note on embracing exchange sequences in oriented matroids*,
arXiv:2511.14526v2). Given a multigraph `G : Graph α β` equipped with an orientation
`o : G.Orientation` and terminal vertices `s, t : α`, a spanning tree (or spanning forest / base
of `G.cycleMatroid`) `T` is `st`-embracing if it contains a directed path from `s` to `t`. We prove
that any two `st`-embracing spanning trees (and more generally spanning forests) `A` and `B` of a
finite directed multigraph are connected by a monotone `st`-embracing exchange sequence of length
at most `|V(G)| - 1` (resp. `G.cycleMatroid.rank`), staying inside `A ∪ B`.

## Main declarations

* `Papers.arxiv_2511_14526.followsOrientation_bypass`: preservation of `FollowsOrientation`
  under walk bypassing.
* `Papers.arxiv_2511_14526.isBase_insert_sdiff_of_isPath`,
  `Papers.arxiv_2511_14526.isSpanningTree_restrict_insert_sdiff_of_isPath`:
  fundamental-circuit single-edge exchange along paths in spanning forests and spanning trees.
* `Papers.arxiv_2511_14526.IsDirectedTreePath`,
  `Papers.arxiv_2511_14526.IsEmbracingSpanningTree`,
  `Papers.arxiv_2511_14526.IsEmbracingSpanningForest`,
  `Papers.arxiv_2511_14526.isDirectedTreePath_bypass`: directed tree paths and `st`-embracing
  spanning trees and spanning forests.
* `Papers.arxiv_2511_14526.one_step_embracing_exchange`,
  `Papers.arxiv_2511_14526.one_step_embracing_exchange_isBase`: one-step embracing exchange
  along a target directed `s`--`t` path.
* `Papers.arxiv_2511_14526.exists_monotone_embracing_exchange_seq`,
  `Papers.arxiv_2511_14526.exists_monotone_embracing_exchange_seq_isBase`: existence of monotone
  `st`-embracing exchange sequences of length at most `|V(G)| - 1` (resp. `G.cycleMatroid.rank`).

## Source correspondence

Source file: `simplex.tex`:

* Theorem 2.2 (line 274):
  `Papers.arxiv_2511_14526.exists_monotone_embracing_exchange_seq`,
  `Papers.arxiv_2511_14526.exists_monotone_embracing_exchange_seq_isBase`.
* Claim 2.3 (line 282):
  `Papers.arxiv_2511_14526.one_step_embracing_exchange`,
  `Papers.arxiv_2511_14526.one_step_embracing_exchange_isBase`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14526

open Set Graph
open scoped Graph

/-! ### 1. Directed Walks under Decomposition and Bypassing -/

section Decomposition

variable {α β : Type*} {G : Graph α β} {o : G.Orientation}

private theorem followsOrientation_takeUntil [DecidableEq α] {x y a : α} {p : G.Walk x y}
    (hp : p.FollowsOrientation o) (ha : a ∈ p.support) :
    (p.takeUntil a ha).FollowsOrientation o := by
  rw [← p.takeUntil_append_dropUntil ha, Walk.followsOrientation_append] at hp; exact hp.1

private theorem followsOrientation_dropUntil [DecidableEq α] {x y a : α} {p : G.Walk x y}
    (hp : p.FollowsOrientation o) (ha : a ∈ p.support) :
    (p.dropUntil a ha).FollowsOrientation o := by
  rw [← p.takeUntil_append_dropUntil ha, Walk.followsOrientation_append] at hp; exact hp.2

/-- Bypassing repeated vertices in a walk following an orientation produces a walk following the
same orientation. -/
theorem followsOrientation_bypass [DecidableEq α] {x y : α} {p : G.Walk x y}
    (hp : p.FollowsOrientation o) : p.bypass.FollowsOrientation o := by
  induction p with
  | nil => rw [Walk.bypass_nil]; exact Walk.followsOrientation_nil _
  | @cons x y z e h p ih =>
    rw [Walk.followsOrientation_cons] at hp
    rw [Walk.bypass_cons]
    split_ifs with hx
    · exact followsOrientation_dropUntil (ih hp.2.2) hx
    · rw [Walk.followsOrientation_cons]; exact ⟨hp.1, hp.2.1, ih hp.2.2⟩

end Decomposition

section SubwalkHelpers

variable {α β : Type*} {G : Graph α β}

private theorem isPath_left_of_append {x y z : α} {p : G.Walk x y} {q : G.Walk y z}
    (h : (p.append q).IsPath) : p.IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append] at h
  exact (Walk.isPath_def p).mpr h.1

private theorem isPath_right_of_append {x y z : α} {p : G.Walk x y} {q : G.Walk y z}
    (h : (p.append q).IsPath) : q.IsPath := by
  rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append] at h
  exact (Walk.isPath_def q).mpr h.2.1

private theorem support_disjoint_of_append_cons {x y z w : α} {p : G.Walk x y}
    {e : β} {he : G.IsLink e y z} {q : G.Walk z w}
    (h : (p.append (.cons e he q)).IsPath) : p.support.Disjoint q.support := by
  rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
    List.nodup_append] at h
  exact fun _ ha hb ↦ h.2.2 _ ha _ hb rfl

private theorem notMem_left_edges_of_append_cons_isTrail {x y z w : α} {p : G.Walk x y}
    {e : β} {he : G.IsLink e y z} {q : G.Walk z w}
    (h : (p.append (.cons e he q)).IsTrail) : e ∉ p.edges := by
  rw [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons] at h
  exact fun hep ↦ List.disjoint_of_nodup_append h hep List.mem_cons_self

private theorem notMem_right_edges_of_append_cons_isTrail {x y z w : α} {p : G.Walk x y}
    {e : β} {he : G.IsLink e y z} {q : G.Walk z w}
    (h : (p.append (.cons e he q)).IsTrail) : e ∉ q.edges := by
  rw [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons, List.nodup_append] at h
  exact (List.nodup_cons.mp h.2.1).1

private theorem exists_last_edge_not_of_walk {x y : α} (p : G.Walk x y) (S : Set β)
    (hex : ∃ g ∈ p.edges, g ∉ S) :
    ∃ (a b : α) (e : β) (he : G.IsLink e a b) (p₁ : G.Walk x a) (p₂ : G.Walk b y),
      p = p₁.append (.cons e he p₂) ∧ e ∉ S ∧ ∀ g ∈ p₂.edges, g ∈ S := by
  classical
  induction p with
  | nil => obtain ⟨g, hg, _⟩ := hex; simp at hg
  | @cons x z y f hf p ih =>
    by_cases hp : ∃ g ∈ p.edges, g ∉ S
    · obtain ⟨a, b, e, he, p₁, p₂, rfl, heS, hp₂S⟩ := ih hp
      exact ⟨a, b, e, he, .cons f hf p₁, p₂, (Walk.cons_append f hf p₁ (.cons e he p₂)).symm,
        heS, hp₂S⟩
    · push Not at hp
      refine ⟨x, z, f, hf, .nil, p, (Walk.nil_append _).symm, fun hfS ↦ ?_, hp⟩
      obtain ⟨g, hg, hgS⟩ := hex
      rw [Walk.edges_cons, List.mem_cons] at hg
      exact hg.elim (fun hgf ↦ hgS (hgf ▸ hfS)) fun hgp ↦ hgS (hp g hgp)

end SubwalkHelpers

/-! ### 2. Single-Edge Exchange in Spanning Forests and Spanning Trees -/

section TreeExchange

variable {α β : Type*} {G : Graph α β}

/-- Replacing any edge `e` along a path `p` in a base `T` of `G.cycleMatroid` between the
endpoints of an external edge `f ∈ E(G) \ T` yields another base `insert f (T \ {e})` of
`G.cycleMatroid`. -/
theorem isBase_insert_sdiff_of_isPath {T : Set β} (hT : G.cycleMatroid.IsBase T)
    {f : β} {u v : α} (hf : f ∈ E(G) \ T) (huv : G.IsLink f u v)
    {p : G.Walk u v} (hp : p.IsPath) (hpT : ∀ g ∈ p.edges, g ∈ T)
    {e : β} (he : e ∈ p.edges) :
    G.cycleMatroid.IsBase (insert f (T \ {e})) := by
  let c : G.Walk u u := Walk.cons f huv p.reverse
  have hfp : f ∉ p.reverse.edges := by
    rw [Walk.edges_reverse, List.mem_reverse]
    exact fun hmem ↦ hf.2 (hpT f hmem)
  have hc : c.IsCycle :=
    (Walk.cons_isCycle_iff f huv p.reverse).mpr ⟨(Walk.isPath_reverse p).mpr hp, hfp⟩
  have hC : G.cycleMatroid.IsCircuit {g | g ∈ c.edges} :=
    G.cycleMatroid_isCircuit_iff.mpr ⟨u, huv.left_mem, c, hc, rfl⟩
  have hCsub : {g | g ∈ c.edges} ⊆ insert f T := fun g hg ↦ by
    change g ∈ (Walk.cons f huv p.reverse).edges at hg
    rw [Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse] at hg
    exact hg.elim (fun hgf ↦ hgf ▸ mem_insert f T) fun hgp ↦ mem_insert_of_mem f (hpT g hgp)
  have heC : e ∈ G.cycleMatroid.fundCircuit f T := by
    rw [← hC.eq_fundCircuit_of_subset hT.indep hCsub]
    change e ∈ (Walk.cons f huv p.reverse).edges
    rw [Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse]
    exact Or.inr he
  have hind : G.cycleMatroid.Indep (insert f T \ {e}) :=
    (hT.indep.mem_fundCircuit_iff (by rw [hT.closure_eq, G.cycleMatroid_ground]; exact hf.1)
      hf.2).mp heC
  have heT : e ∈ T := hpT e he
  have hfe : f ≠ e := fun h ↦ hf.2 (h ▸ heT)
  rw [insert_sdiff_singleton_comm hfe]
  exact hT.exchange_isBase_of_indep' heT hf.2 hind

/-- Replacing any edge `e` along a path `p` in a spanning tree `T` of `G` between the endpoints
of an external edge `f ∈ E(G) \ T` yields a spanning tree `G.restrict (insert f (T \ {e}))`
of `G`. -/
theorem isSpanningTree_restrict_insert_sdiff_of_isPath {T : Set β}
    (hTE : T ⊆ E(G)) (hT : (G.restrict T).IsSpanningTree G)
    {f : β} {u v : α} (hf : f ∈ E(G) \ T) (huv : G.IsLink f u v)
    {p : G.Walk u v} (hp : p.IsPath) (hpT : ∀ g ∈ p.edges, g ∈ T)
    {e : β} (he : e ∈ p.edges) :
    insert f (T \ {e}) ⊆ E(G) ∧ (G.restrict (insert f (T \ {e}))).IsSpanningTree G := by
  have hG : G.Connected := hT.connected
  exact hG.cycleMatroid_isBase_iff.mp
    (isBase_insert_sdiff_of_isPath (hG.cycleMatroid_isBase_iff.mpr ⟨hTE, hT⟩) hf huv hp hpT he)

end TreeExchange

/-! ### 3. Directed Tree Paths and Embracing Spanning Trees/Forests -/

section EmbracingDefs

variable {α β : Type*} {G : Graph α β}

/-- A directed path in an edge set `T` with respect to an orientation `o`: an undirected path
whose edges belong to `T` and are traversed from tail to head. -/
@[expose, nolint defsWithUnderscore]
def IsDirectedTreePath (o : G.Orientation) (T : Set β) {u v : α}
    (p : G.Walk u v) : Prop :=
  p.IsPath ∧ (∀ e ∈ p.edges, e ∈ T) ∧ p.FollowsOrientation o

/-- Unfolding characterization of `IsDirectedTreePath`. -/
theorem isDirectedTreePath_def (o : G.Orientation) (T : Set β) {u v : α} (p : G.Walk u v) :
    IsDirectedTreePath o T p =
      (p.IsPath ∧ (∀ e ∈ p.edges, e ∈ T) ∧ p.FollowsOrientation o) :=
  rfl

@[simp, grind =]
theorem isDirectedTreePath_iff (o : G.Orientation) (T : Set β) {u v : α} (p : G.Walk u v) :
    IsDirectedTreePath o T p ↔
      p.IsPath ∧ (∀ e ∈ p.edges, e ∈ T) ∧ p.FollowsOrientation o :=
  Iff.rfl

/-- A directed tree path is a path. -/
theorem IsDirectedTreePath.isPath {o : G.Orientation} {T : Set β} {u v : α} {p : G.Walk u v}
    (hp : IsDirectedTreePath o T p) : p.IsPath := hp.1

/-- Every edge traversed by a directed tree path in `T` belongs to `T`. -/
theorem IsDirectedTreePath.mem_of_mem_edges {o : G.Orientation} {T : Set β} {u v : α}
    {p : G.Walk u v} (hp : IsDirectedTreePath o T p) {e : β} (he : e ∈ p.edges) :
    e ∈ T := hp.2.1 e he

/-- A directed tree path follows the orientation `o`. -/
theorem IsDirectedTreePath.followsOrientation {o : G.Orientation} {T : Set β} {u v : α}
    {p : G.Walk u v} (hp : IsDirectedTreePath o T p) : p.FollowsOrientation o := hp.2.2

/-- Enlarging the ambient edge set preserves directed tree paths. -/
theorem IsDirectedTreePath.mono {o : G.Orientation} {T T' : Set β} {u v : α} {p : G.Walk u v}
    (hp : IsDirectedTreePath o T p) (hTT' : T ⊆ T') : IsDirectedTreePath o T' p :=
  ⟨hp.isPath, fun _ he ↦ hTT' (hp.mem_of_mem_edges he), hp.followsOrientation⟩

/-- The zero-step walk at any point is a directed tree path in every edge set. -/
theorem isDirectedTreePath_nil (o : G.Orientation) (T : Set β) (u : α) :
    IsDirectedTreePath o T (.nil : G.Walk u u) :=
  ⟨by simp, fun _ he ↦ by simp at he, Walk.followsOrientation_nil u⟩

/-- Bypassing a walk `w` following `o` whose edges lie in `T` produces a directed tree path in
`T`. -/
theorem isDirectedTreePath_bypass [DecidableEq α] (o : G.Orientation) {T : Set β} {u v : α}
    {w : G.Walk u v} (hwT : ∀ e ∈ w.edges, e ∈ T) (hwo : w.FollowsOrientation o) :
    IsDirectedTreePath o T w.bypass :=
  ⟨w.bypass_isPath, fun e he ↦ hwT e (w.edges_bypass_subset_edges he),
    followsOrientation_bypass hwo⟩

/-- A subset `T ⊆ E(G)` is an `st`-embracing spanning tree of `(G, o)` if `G.restrict T` is a
spanning tree of `G`, `s, t ∈ V(G)`, and `T` contains a directed path from `s` to `t`. -/
@[expose, nolint defsWithUnderscore]
def IsEmbracingSpanningTree (o : G.Orientation) (s t : α) (T : Set β) : Prop :=
  T ⊆ E(G) ∧ (G.restrict T).IsSpanningTree G ∧ s ∈ V(G) ∧ t ∈ V(G) ∧
    ∃ p : G.Walk s t, IsDirectedTreePath o T p

/-- Unfolding characterization of `IsEmbracingSpanningTree`. -/
theorem isEmbracingSpanningTree_def (o : G.Orientation) (s t : α) (T : Set β) :
    IsEmbracingSpanningTree o s t T = (T ⊆ E(G) ∧ (G.restrict T).IsSpanningTree G ∧
      s ∈ V(G) ∧ t ∈ V(G) ∧ ∃ p : G.Walk s t, IsDirectedTreePath o T p) := rfl

@[simp, grind =]
theorem isEmbracingSpanningTree_iff (o : G.Orientation) (s t : α) (T : Set β) :
    IsEmbracingSpanningTree o s t T ↔ T ⊆ E(G) ∧ (G.restrict T).IsSpanningTree G ∧
      s ∈ V(G) ∧ t ∈ V(G) ∧ ∃ p : G.Walk s t, IsDirectedTreePath o T p := Iff.rfl

/-- An `st`-embracing spanning tree is a subset of `E(G)`. -/
theorem IsEmbracingSpanningTree.subset_edgeSet {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningTree o s t T) : T ⊆ E(G) := hT.1

/-- An `st`-embracing spanning tree induces a spanning tree of `G`. -/
theorem IsEmbracingSpanningTree.isSpanningTree {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningTree o s t T) : (G.restrict T).IsSpanningTree G := hT.2.1

/-- Any multigraph admitting an `st`-embracing spanning tree is connected. -/
theorem IsEmbracingSpanningTree.connected {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningTree o s t T) : G.Connected := hT.2.1.connected

/-- An `st`-embracing spanning tree is a base of `G.cycleMatroid`. -/
theorem IsEmbracingSpanningTree.isBase {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningTree o s t T) : G.cycleMatroid.IsBase T :=
  hT.connected.cycleMatroid_isBase_iff.mpr ⟨hT.1, hT.2.1⟩

/-- The source vertex of an `st`-embracing spanning tree is an actual vertex of `G`. -/
theorem IsEmbracingSpanningTree.left_mem {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningTree o s t T) : s ∈ V(G) := hT.2.2.1

/-- The target vertex of an `st`-embracing spanning tree is an actual vertex of `G`. -/
theorem IsEmbracingSpanningTree.right_mem {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningTree o s t T) : t ∈ V(G) := hT.2.2.2.1

/-- Every `st`-embracing spanning tree contains a directed `s`--`t` path. -/
theorem IsEmbracingSpanningTree.exists_isDirectedTreePath {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningTree o s t T) : ∃ p : G.Walk s t, IsDirectedTreePath o T p :=
  hT.2.2.2.2

/-- An `st`-embracing spanning forest of `(G, o)`: a base `T` of `G.cycleMatroid` joining actual
vertices `s, t ∈ V(G)` by a directed path in `T`. -/
@[expose, nolint defsWithUnderscore]
def IsEmbracingSpanningForest (o : G.Orientation) (s t : α) (T : Set β) : Prop :=
  G.cycleMatroid.IsBase T ∧ s ∈ V(G) ∧ t ∈ V(G) ∧
    ∃ p : G.Walk s t, IsDirectedTreePath o T p

/-- Unfolding characterization of `IsEmbracingSpanningForest`. -/
theorem isEmbracingSpanningForest_def (o : G.Orientation) (s t : α) (T : Set β) :
    IsEmbracingSpanningForest o s t T = (G.cycleMatroid.IsBase T ∧ s ∈ V(G) ∧ t ∈ V(G) ∧
      ∃ p : G.Walk s t, IsDirectedTreePath o T p) := rfl

@[simp, grind =]
theorem isEmbracingSpanningForest_iff (o : G.Orientation) (s t : α) (T : Set β) :
    IsEmbracingSpanningForest o s t T ↔ G.cycleMatroid.IsBase T ∧ s ∈ V(G) ∧ t ∈ V(G) ∧
      ∃ p : G.Walk s t, IsDirectedTreePath o T p := Iff.rfl

/-- An `st`-embracing spanning forest is a base of `G.cycleMatroid`. -/
theorem IsEmbracingSpanningForest.isBase {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningForest o s t T) : G.cycleMatroid.IsBase T := hT.1

/-- The source vertex of an `st`-embracing spanning forest is an actual vertex of `G`. -/
theorem IsEmbracingSpanningForest.left_mem {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningForest o s t T) : s ∈ V(G) := hT.2.1

/-- The target vertex of an `st`-embracing spanning forest is an actual vertex of `G`. -/
theorem IsEmbracingSpanningForest.right_mem {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningForest o s t T) : t ∈ V(G) := hT.2.2.1

/-- Every `st`-embracing spanning forest contains a directed `s`--`t` path. -/
theorem IsEmbracingSpanningForest.exists_isDirectedTreePath {o : G.Orientation} {s t : α}
    {T : Set β} (hT : IsEmbracingSpanningForest o s t T) :
    ∃ p : G.Walk s t, IsDirectedTreePath o T p := hT.2.2.2

/-- Every `st`-embracing spanning tree is an `st`-embracing spanning forest. -/
theorem IsEmbracingSpanningTree.isEmbracingSpanningForest {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningTree o s t T) :
    IsEmbracingSpanningForest o s t T :=
  ⟨hT.isBase, hT.left_mem, hT.right_mem, hT.exists_isDirectedTreePath⟩

/-- In a connected multigraph, every `st`-embracing spanning forest is an `st`-embracing spanning
tree. -/
theorem IsEmbracingSpanningForest.isEmbracingSpanningTree {o : G.Orientation} {s t : α} {T : Set β}
    (hT : IsEmbracingSpanningForest o s t T) (hG : G.Connected) :
    IsEmbracingSpanningTree o s t T :=
  let h := hG.cycleMatroid_isBase_iff.mp hT.isBase
  ⟨h.1, h.2, hT.left_mem, hT.right_mem, hT.exists_isDirectedTreePath⟩

end EmbracingDefs

/-! ### 4. One-Step Embracing Exchange (Claim 2.3) -/

section OneStep

variable {α β : Type*} {G : Graph α β}

private theorem symmDiff_insert_sdiff_ncard {T : Set β} {e f : β} (heT : e ∈ T) (hfT : f ∉ T) :
    (symmDiff T (insert f (T \ {e}))).ncard = 2 := by
  have hfe : f ≠ e := fun h ↦ hfT (h ▸ heT)
  have hsymm : symmDiff T (insert f (T \ {e})) = {e, f} := by
    ext g; simp only [mem_symmDiff, mem_insert_iff, mem_sdiff, mem_singleton_iff]
    by_cases hge : g = e
    · subst hge; simp [heT, hfe.symm]
    · by_cases hgf : g = f
      · subst hgf; simp [hfT]
      · simp [hge, hgf]
  rw [hsymm, ncard_pair hfe.symm]

private theorem ncard_inter_le_insert_sdiff {T B : Set β} (hTfin : T.Finite)
    {e f : β} (hfT : f ∉ T) (hfB : f ∈ B) :
    (T ∩ B).ncard ≤ (insert f (T \ {e}) ∩ B).ncard := by
  classical
  have hfin : (T ∩ B).Finite := hTfin.inter_of_left B
  have hfin' : (insert f (T \ {e}) ∩ B).Finite := ((hTfin.sdiff).insert f).inter_of_left B
  have hsub : (T ∩ B) \ {e} ⊆ insert f (T \ {e}) ∩ B := fun g ⟨⟨hgT, hgB⟩, hge⟩ ↦
    ⟨mem_insert_of_mem f ⟨hgT, hge⟩, hgB⟩
  have hssub : (T ∩ B) \ {e} ⊂ insert f (T \ {e}) ∩ B :=
    (ssubset_iff_of_subset hsub).mpr ⟨f, ⟨mem_insert f _, hfB⟩, fun h ↦ hfT h.1.1⟩
  have hlt := ncard_lt_ncard hssub hfin'
  by_cases heTB : e ∈ T ∩ B
  · have hstep := ncard_sdiff_singleton_add_one heTB hfin; omega
  · rw [sdiff_singleton_eq_self heTB] at hlt; omega

/-- One-step embracing exchange for bases of `G.cycleMatroid`: given `st`-embracing spanning
forests `B` and `T` with directed path `q = q₁.append (.cons f h q₂)` in `B`, `q₁` contained in
`T`, and `f ∉ T`, there exists `e ∈ T` outside `q₁` such that `T' := insert f (T \ {e})` is an
`st`-embracing spanning forest containing `q₁.append (.cons f h .nil)`, with
`(T ∩ B).ncard ≤ (T' ∩ B).ncard`, `(symmDiff T T').ncard = 2`, and `T' ⊆ T ∪ B`. -/
theorem one_step_embracing_exchange_isBase (o : G.Orientation) [Finite E(G)]
    {s t v₀ v₁ : α} {B T : Set β} {f : β}
    (hB : IsEmbracingSpanningForest o s t B)
    {q : G.Walk s t} (hq : IsDirectedTreePath o B q)
    {q₁ : G.Walk s v₀} (h : G.IsLink f v₀ v₁) {q₂ : G.Walk v₁ t}
    (hq_eq : q = q₁.append (.cons f h q₂))
    (hT : IsEmbracingSpanningForest o s t T)
    (hq₁T : ∀ g ∈ q₁.edges, g ∈ T) (hfT : f ∉ T) :
    ∃ e ∈ T,
      let T' := insert f (T \ {e})
      IsEmbracingSpanningForest o s t T' ∧
      e ∉ q₁.edges ∧
      (∀ g ∈ (q₁.append (.cons f h .nil)).edges, g ∈ T') ∧
      (T ∩ B).ncard ≤ (T' ∩ B).ncard ∧
      (symmDiff T T').ncard = 2 ∧
      T' ⊆ T ∪ B := by
  classical
  obtain ⟨hBE, hBSF⟩ := cycleMatroid_isBase_iff.mp hB.isBase
  obtain ⟨hTE, hTSF⟩ := cycleMatroid_isBase_iff.mp hT.isBase
  have hTfin : T.Finite := (Set.toFinite E(G)).subset hTE
  have hfB : f ∈ B := hq.mem_of_mem_edges (by rw [hq_eq, Walk.edges_append]; simp)
  have hcons_path : (Walk.cons f h q₂).IsPath := isPath_right_of_append (hq_eq ▸ hq.isPath)
  have hq₂_path : q₂.IsPath := ((Walk.isPath_cons f h q₂).mp hcons_path).1
  have hv₀_not_q₂ : v₀ ∉ q₂.support := ((Walk.isPath_cons f h q₂).mp hcons_path).2
  have hv₀v₁ : v₀ ≠ v₁ := fun h_eq ↦ hv₀_not_q₂ (h_eq ▸ q₂.start_mem_support)
  have hdisj_sup : q₁.support.Disjoint q₂.support :=
    support_disjoint_of_append_cons (hq_eq ▸ hq.isPath)
  obtain ⟨p₀, hp₀⟩ := (hTSF.reachable_iff.mpr h.reachable).exists_isPath
  obtain ⟨p, hp_path, hpT⟩ : ∃ p : G.Walk v₀ v₁, p.IsPath ∧ ∀ g ∈ p.edges, g ∈ T :=
    ⟨p₀.mapLe restrict_le, hp₀.mapLe restrict_le, fun g hg ↦ by
      rw [Walk.edges_mapLe_eq_edges] at hg; exact (p₀.edges_subset_edgeSet hg).2⟩
  have hp_not_all : ∃ g ∈ p.edges, g ∉ {g | g ∈ q₂.edges} := by
    by_contra hall; push Not at hall
    cases p with
    | nil => exact hv₀v₁ rfl
    | cons e₀ he₀ _ =>
      exact hv₀_not_q₂ (q₂.mem_support_of_isLink_of_mem_edges he₀ (hall e₀ (by simp)))
  obtain ⟨x, y, e, he, p₁, p₂, hp_eq, _, hp₂_sub⟩ :=
    exists_last_edge_not_of_walk p {g | g ∈ q₂.edges} hp_not_all
  have hep : e ∈ p.edges := by rw [hp_eq, Walk.edges_append]; simp
  have heT : e ∈ T := hpT e hep
  let T' : Set β := insert f (T \ {e})
  have hy_q₂ : y ∈ q₂.support := by
    cases p₂ with
    | nil => exact q₂.start_mem_support
    | cons g hg _ => exact q₂.mem_support_of_isLink_of_mem_edges hg (hp₂_sub g (by simp))
  have he_not_q₁ : e ∉ q₁.edges := fun heq₁ ↦
    hdisj_sup (q₁.mem_support_of_isLink_of_mem_edges he.symm heq₁) hy_q₂
  have hq₁fT' : ∀ g ∈ (q₁.append (.cons f h .nil)).edges, g ∈ T' := fun g hg ↦ by
    rw [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
      List.mem_singleton] at hg
    rcases hg with hgq₁ | rfl
    · exact mem_insert_of_mem f ⟨hq₁T g hgq₁, fun hge ↦ he_not_q₁ (hge ▸ hgq₁)⟩
    · exact mem_insert g (T \ {e})
  have hp_trail : (p₁.append (Walk.cons e he p₂)).IsTrail := hp_eq ▸ hp_path.isTrail
  have hep₁ : e ∉ p₁.edges := notMem_left_edges_of_append_cons_isTrail hp_trail
  have hep₂ : e ∉ p₂.edges := notMem_right_edges_of_append_cons_isTrail hp_trail
  have hp₂_path : p₂.IsPath :=
    ((Walk.isPath_cons e he p₂).mp (isPath_right_of_append (hp_eq ▸ hp_path))).1
  obtain ⟨q₂₁, q₂₂, hq₂_eq⟩ := Walk.mem_support_iff_exists_append.mp hy_q₂
  have hp₂_eq_rev : p₂ = q₂₁.reverse := by
    let p₂B : (G.restrict B).Walk y v₁ := p₂.transfer restrict_le fun g hg ↦
      ⟨p₂.edges_subset_edgeSet hg, hq.mem_of_mem_edges <| by
        rw [hq_eq, Walk.edges_append, Walk.edges_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (hp₂_sub g hg))⟩
    let q₂₁B : (G.restrict B).Walk y v₁ := q₂₁.reverse.transfer restrict_le fun g hg ↦
      ⟨q₂₁.reverse.edges_subset_edgeSet hg, hq.mem_of_mem_edges <| by
        rw [hq_eq, Walk.edges_append, Walk.edges_cons, hq₂_eq, Walk.edges_append]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (by simpa using hg)))⟩
    have hp₂B_path : p₂B.IsPath := (Walk.isPath_transfer restrict_le p₂ _).mpr hp₂_path
    have hq₂₁B_path : q₂₁B.IsPath := (Walk.isPath_transfer restrict_le q₂₁.reverse _).mpr
      ((Walk.isPath_reverse q₂₁).mpr (isPath_left_of_append (hq₂_eq ▸ hq₂_path)))
    calc p₂ = p₂B.mapLe restrict_le := (Walk.mapLe_transfer _ _ _).symm
      _ = q₂₁B.mapLe restrict_le :=
        congrArg (Walk.mapLe restrict_le) (hBSF.isForest.eq_of_isPath hp₂B_path hq₂₁B_path)
      _ = q₂₁.reverse := Walk.mapLe_transfer _ _ _
  obtain ⟨pT, hpT_dir⟩ := hT.exists_isDirectedTreePath
  have hex_dir_T' : ∃ pT' : G.Walk s t, IsDirectedTreePath o T' pT' := by
    by_cases hepT : e ∈ pT.edges
    · obtain ⟨u', v', he', pT₁, pT₂, hpT_eq⟩ := Walk.mem_edges_iff_exists_append.mp hepT
      have hfo := hpT_dir.followsOrientation
      rw [hpT_eq, Walk.followsOrientation_append, Walk.followsOrientation_cons] at hfo
      have hpT_trail : (pT₁.append (Walk.cons e he' pT₂)).IsTrail :=
        hpT_eq ▸ hpT_dir.isPath.isTrail
      have hepT₁ : e ∉ pT₁.edges := notMem_left_edges_of_append_cons_isTrail hpT_trail
      have hepT₂ : e ∉ pT₂.edges := notMem_right_edges_of_append_cons_isTrail hpT_trail
      rcases he.eq_and_eq_or_eq_and_eq he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · let w₁ : G.Walk s y := (q₁.append (.cons f h .nil)).append q₂₁
        let w : G.Walk s t := w₁.append pT₂
        have hwT' : ∀ g ∈ w.edges, g ∈ T' := fun g hg ↦ by
          rw [Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append] at hg
          rcases hg with (hgq | hgq₂₁) | hgpT₂
          · exact hq₁fT' g hgq
          · have hgp₂ : g ∈ p₂.edges := by
              rw [hp₂_eq_rev, Walk.edges_reverse, List.mem_reverse]; exact hgq₂₁
            exact mem_insert_of_mem f ⟨hpT g (by rw [hp_eq, Walk.edges_append]; simp [hgp₂]),
              fun hge ↦ hep₂ (hge ▸ hgp₂)⟩
          · exact mem_insert_of_mem f
              ⟨hpT_dir.mem_of_mem_edges (by rw [hpT_eq, Walk.edges_append]; simp [hgpT₂]),
                fun hge ↦ hepT₂ (hge ▸ hgpT₂)⟩
        have hq_fo := hq.followsOrientation
        rw [hq_eq, hq₂_eq, Walk.followsOrientation_append, Walk.followsOrientation_cons,
          Walk.followsOrientation_append] at hq_fo
        have hw₁_fo : w₁.FollowsOrientation o := by
          rw [Walk.followsOrientation_append, Walk.followsOrientation_append,
            Walk.followsOrientation_cons]
          exact ⟨⟨hq_fo.1, hq_fo.2.1, hq_fo.2.2.1, Walk.followsOrientation_nil _⟩, hq_fo.2.2.2.1⟩
        exact ⟨w.bypass, isDirectedTreePath_bypass o hwT'
          ((Walk.followsOrientation_append w₁ pT₂).mpr ⟨hw₁_fo, hfo.2.2.2⟩)⟩
      · exfalso
        let loopFree : G.Walk y x := pT₁.reverse.append (q₁.append p₁)
        have hloopFree_T : ∀ g ∈ loopFree.edges, g ∈ E(G.restrict T) := fun g hg ↦ by
          refine ⟨loopFree.edges_subset_edgeSet hg, ?_⟩
          rw [Walk.edges_append, Walk.edges_reverse, Walk.edges_append, List.mem_append,
            List.mem_reverse, List.mem_append] at hg
          rcases hg with hgpT₁ | hgq₁ | hgp₁
          · exact hpT_dir.mem_of_mem_edges (by rw [hpT_eq, Walk.edges_append]; simp [hgpT₁])
          · exact hq₁T g hgq₁
          · exact hpT g (by rw [hp_eq, Walk.edges_append]; simp [hgp₁])
        have he_not_loopFree : e ∉ loopFree.edges := by
          rw [Walk.edges_append, Walk.edges_reverse, Walk.edges_append, List.mem_append,
            List.mem_reverse, List.mem_append]
          rintro (h1 | h2 | h3) <;> [exact hepT₁ h1; exact he_not_q₁ h2; exact hep₁ h3]
        have he_linkT : (G.restrict T).IsLink e y x := ⟨heT, he.symm⟩
        have he_mem := (he_linkT.isBridge_iff_forall_walk_mem_edges.mp
          (hTSF.isForest.isBridge ⟨he.edge_mem, heT⟩)) (loopFree.transfer restrict_le hloopFree_T)
        rw [Walk.edges_transfer] at he_mem; exact he_not_loopFree he_mem
    · exact ⟨pT, hpT_dir.isPath, fun g hg ↦
        mem_insert_of_mem f ⟨hpT_dir.mem_of_mem_edges hg, fun hge ↦ hepT (hge ▸ hg)⟩,
        hpT_dir.followsOrientation⟩
  exact ⟨e, heT, ⟨isBase_insert_sdiff_of_isPath hT.isBase ⟨hBE hfB, hfT⟩ h hp_path hpT hep,
      hB.left_mem, hB.right_mem, hex_dir_T'⟩, he_not_q₁, hq₁fT',
    ncard_inter_le_insert_sdiff hTfin hfT hfB, symmDiff_insert_sdiff_ncard heT hfT,
    fun _ hg ↦ hg.elim (fun hgf ↦ Or.inr (hgf ▸ hfB)) fun hgT ↦ Or.inl hgT.1⟩

/-- One-step embracing exchange for spanning trees: given `st`-embracing spanning trees `B` and
`T` with directed path `q = q₁.append (.cons f h q₂)` in `B`, `q₁` contained in `T`, and
`f ∉ T`, there exists `e ∈ T` outside `q₁` such that `T' := insert f (T \ {e})` is an
`st`-embracing spanning tree containing `q₁.append (.cons f h .nil)`, with
`(T ∩ B).ncard ≤ (T' ∩ B).ncard`, `(symmDiff T T').ncard = 2`, and `T' ⊆ T ∪ B`. -/
theorem one_step_embracing_exchange (o : G.Orientation) [Finite E(G)]
    {s t v₀ v₁ : α} {B T : Set β} {f : β}
    (hB : IsEmbracingSpanningTree o s t B)
    {q : G.Walk s t} (hq : IsDirectedTreePath o B q)
    {q₁ : G.Walk s v₀} (h : G.IsLink f v₀ v₁) {q₂ : G.Walk v₁ t}
    (hq_eq : q = q₁.append (.cons f h q₂))
    (hT : IsEmbracingSpanningTree o s t T)
    (hq₁T : ∀ g ∈ q₁.edges, g ∈ T) (hfT : f ∉ T) :
    ∃ e ∈ T,
      let T' := insert f (T \ {e})
      IsEmbracingSpanningTree o s t T' ∧
      e ∉ q₁.edges ∧
      (∀ g ∈ (q₁.append (.cons f h .nil)).edges, g ∈ T') ∧
      (T ∩ B).ncard ≤ (T' ∩ B).ncard ∧
      (symmDiff T T').ncard = 2 ∧
      T' ⊆ T ∪ B := by
  obtain ⟨e, heT, hT', heq₁, hq₁fT', hcard, hsymm, hsub⟩ :=
    one_step_embracing_exchange_isBase o hB.isEmbracingSpanningForest hq h hq_eq
      hT.isEmbracingSpanningForest hq₁T hfT
  exact ⟨e, heT, hT'.isEmbracingSpanningTree hB.connected, heq₁, hq₁fT', hcard, hsymm, hsub⟩

end OneStep

/-! ### 5. Monotone Embracing Exchange Sequences (Theorem 2.2) -/

section TheoremDirected

variable {α β : Type*} {G : Graph α β}

private def concatSeq {k₁ k₂ : ℕ} (S₁ : Fin (k₁ + 1) → Set β) (S₂ : Fin (k₂ + 1) → Set β) :
    Fin (k₁ + k₂ + 1) → Set β := fun i ↦
  if h : i.val ≤ k₁ then S₁ ⟨i.val, Nat.lt_succ_of_le h⟩ else S₂ ⟨i.val - k₁, by omega⟩

private theorem concatSeq_last {k₁ k₂ : ℕ} (S₁ : Fin (k₁ + 1) → Set β)
    (S₂ : Fin (k₂ + 1) → Set β) (hjoin : S₁ (Fin.last k₁) = S₂ 0) :
    concatSeq S₁ S₂ (Fin.last (k₁ + k₂)) = S₂ (Fin.last k₂) := by
  by_cases hk₂ : k₂ = 0
  · subst hk₂; simpa [concatSeq, show (⟨k₁, Nat.lt_succ_of_le (le_refl k₁)⟩ : Fin (k₁ + 1)) =
      Fin.last k₁ from rfl] using hjoin
  · have hn : ¬ (Fin.last (k₁ + k₂)).val ≤ k₁ := by simp; omega
    dsimp only [concatSeq]; rw [dite_eq_right hn]; congr 1; exact Fin.ext (by simp)

private theorem concatSeq_forall {k₁ k₂ : ℕ} (S₁ : Fin (k₁ + 1) → Set β)
    (S₂ : Fin (k₂ + 1) → Set β) {P : Set β → Prop}
    (h₁ : ∀ i, P (S₁ i)) (h₂ : ∀ i, P (S₂ i)) (i : Fin (k₁ + k₂ + 1)) :
    P (concatSeq S₁ S₂ i) := by
  by_cases h : i.val ≤ k₁
  · dsimp only [concatSeq]; rw [dite_eq_left h]; exact h₁ _
  · dsimp only [concatSeq]; rw [dite_eq_right h]; exact h₂ _

private theorem concatSeq_step {k₁ k₂ : ℕ} (S₁ : Fin (k₁ + 1) → Set β)
    (S₂ : Fin (k₂ + 1) → Set β) (hjoin : S₁ (Fin.last k₁) = S₂ 0)
    {R : Set β → Set β → Prop} (h₁ : ∀ i : Fin k₁, R (S₁ i.castSucc) (S₁ i.succ))
    (h₂ : ∀ i : Fin k₂, R (S₂ i.castSucc) (S₂ i.succ)) (i : Fin (k₁ + k₂)) :
    R (concatSeq S₁ S₂ i.castSucc) (concatSeq S₁ S₂ i.succ) := by
  by_cases hlt : i.val < k₁
  · have ha : i.castSucc.val ≤ k₁ := by simp; omega
    have hb : i.succ.val ≤ k₁ := by simp; omega
    dsimp only [concatSeq]; rw [dite_eq_left ha, dite_eq_left hb]; exact h₁ ⟨i.val, hlt⟩
  · have hge : k₁ ≤ i.val := Nat.le_of_not_lt hlt
    have hb : ¬ i.succ.val ≤ k₁ := by simp; omega
    rcases eq_or_lt_of_le hge with h_eq | h_gt
    · have ha : i.castSucc.val ≤ k₁ := by simp; omega
      dsimp only [concatSeq]; rw [dite_eq_left ha, dite_eq_right hb]
      rw [show S₁ ⟨i.castSucc.val, Nat.lt_succ_of_le ha⟩ = S₂ 0 by
          rw [show (⟨i.castSucc.val, Nat.lt_succ_of_le ha⟩ : Fin (k₁ + 1)) = Fin.last k₁ from
            Fin.ext (by simp [h_eq])]; exact hjoin,
        show S₂ ⟨i.succ.val - k₁, by omega⟩ = S₂ ⟨1, by omega⟩ from
          congrArg S₂ (Fin.ext (by simp [h_eq]))]
      exact h₂ ⟨0, by omega⟩
    · have ha : ¬ i.castSucc.val ≤ k₁ := by simp; omega
      dsimp only [concatSeq]; rw [dite_eq_right ha, dite_eq_right hb]
      rw [show (⟨i.castSucc.val - k₁, by omega⟩ : Fin (k₂ + 1)) =
          (⟨i.val - k₁, by omega⟩ : Fin k₂).castSucc from Fin.ext (by simp),
        show (⟨i.succ.val - k₁, by omega⟩ : Fin (k₂ + 1)) =
          (⟨i.val - k₁, by omega⟩ : Fin k₂).succ from Fin.ext (by simp; omega)]
      exact h₂ ⟨i.val - k₁, by omega⟩

private theorem phase_one_exchange (o : G.Orientation) [Finite E(G)]
    {s t : α} {A B : Set β} (hB : IsEmbracingSpanningForest o s t B)
    {q₀ : G.Walk s t} (hq₀ : IsDirectedTreePath o B q₀) :
    ∀ {v : α} (q₂ : G.Walk v t) (q₁ : G.Walk s v), q₀ = q₁.append q₂ →
      ∀ (T : Set β), IsEmbracingSpanningForest o s t T → T ⊆ A ∪ B → (∀ g ∈ q₁.edges, g ∈ T) →
        ∃ (k₁ : ℕ) (S : Fin (k₁ + 1) → Set β), k₁ ≤ q₂.length ∧ S 0 = T ∧
          (∀ i, IsEmbracingSpanningForest o s t (S i)) ∧ (∀ i, S i ⊆ A ∪ B) ∧
          (∀ i : Fin k₁, (symmDiff (S i.castSucc) (S i.succ)).ncard = 2) ∧
          (∀ i : Fin k₁, (S i.castSucc ∩ B).ncard ≤ (S i.succ ∩ B).ncard) ∧
          (∀ g ∈ q₀.edges, g ∈ S (Fin.last k₁))
  | _, .nil, q₁, hq_eq, T, hT, hT_sub, hq₁T => by
    refine ⟨0, fun _ ↦ T, by simp, rfl, fun _ ↦ hT, fun _ ↦ hT_sub,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun g hg ↦ ?_⟩
    rw [hq_eq, Walk.append_nil] at hg; exact hq₁T g hg
  | _, .cons f h q₂', q₁, hq_eq, T, hT, hT_sub, hq₁T => by
    let q₁' : G.Walk s _ := q₁.append (.cons f h .nil)
    have hq_eq' : q₀ = q₁'.append q₂' := by
      rw [hq_eq, show Walk.cons f h q₂' = (Walk.cons f h .nil).append q₂' by simp,
        Walk.append_assoc]
    by_cases hfT : f ∈ T
    · have hq₁'T : ∀ g ∈ q₁'.edges, g ∈ T := fun g hg ↦ by
        rw [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
          List.mem_singleton] at hg; exact hg.elim (hq₁T g) fun hgf ↦ hgf ▸ hfT
      obtain ⟨k₁, S, hk₁, hS0, hSF, hSsub, hSsymm, hScard, hSq₀⟩ :=
        phase_one_exchange o hB hq₀ q₂' q₁' hq_eq' T hT hT_sub hq₁'T
      exact ⟨k₁, S, hk₁.trans (by simp), hS0, hSF, hSsub, hSsymm, hScard, hSq₀⟩
    · obtain ⟨e, _, hT', _, hq₁'T', hcard, hsymm, hsub_TB⟩ :=
        one_step_embracing_exchange_isBase o hB hq₀ h hq_eq hT hq₁T hfT
      obtain ⟨k₁, S', hk₁, hS'0, hS'F, hS'sub, hS'symm, hS'card, hS'q₀⟩ :=
        phase_one_exchange o hB hq₀ q₂' q₁' hq_eq' (insert f (T \ {e})) hT'
          (hsub_TB.trans (union_subset hT_sub subset_union_right)) hq₁'T'
      refine ⟨k₁ + 1, Fin.cons T S', by simp; omega, by simp,
        Fin.cases hT hS'F, Fin.cases hT_sub hS'sub,
        Fin.cases (by simpa [hS'0] using hsymm) hS'symm,
        Fin.cases (by simpa [hS'0] using hcard) hS'card, ?_⟩
      rw [← Fin.succ_last, Fin.cons_succ]; exact hS'q₀

private theorem phase_two_exchange (o : G.Orientation) [Finite E(G)]
    {s t : α} {A B : Set β} (hB_base : G.cycleMatroid.IsBase B)
    {q₀ : G.Walk s t} (hq₀ : IsDirectedTreePath o B q₀) :
    ∀ (n : ℕ) (T : Set β), G.cycleMatroid.IsBase T → (∀ g ∈ q₀.edges, g ∈ T) →
      T ⊆ A ∪ B → (B \ T).ncard = n →
      ∃ S : Fin (n + 1) → Set β, S 0 = T ∧ S (Fin.last n) = B ∧
        (∀ i, G.cycleMatroid.IsBase (S i) ∧ ∃ p : G.Walk s t, IsDirectedTreePath o (S i) p) ∧
        (∀ i, S i ⊆ A ∪ B) ∧ (∀ i : Fin n, (symmDiff (S i.castSucc) (S i.succ)).ncard = 2) ∧
        (∀ i : Fin n, (S i.castSucc ∩ B).ncard ≤ (S i.succ ∩ B).ncard)
  | 0, T, hT_base, hq₀T, hT_sub, hn => by
    have hBfin : B.Finite := (Set.toFinite E(G)).subset (cycleMatroid_isBase_iff.mp hB_base).1
    have hBT_sub : B ⊆ T := sdiff_eq_empty.mp ((ncard_eq_zero hBfin.sdiff).mp hn)
    exact ⟨fun _ ↦ T, rfl, (hB_base.eq_of_subset_indep hT_base.indep hBT_sub).symm,
      fun _ ↦ ⟨hT_base, q₀, hq₀.isPath, hq₀T, hq₀.followsOrientation⟩,
      fun _ ↦ hT_sub, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | m + 1, T, hT_base, hq₀T, hT_sub, hn => by
    have hTfin : T.Finite := (Set.toFinite E(G)).subset (cycleMatroid_isBase_iff.mp hT_base).1
    have hBfin : B.Finite := (Set.toFinite E(G)).subset (cycleMatroid_isBase_iff.mp hB_base).1
    have hsdiff_eq : (T \ B).ncard = (B \ T).ncard := hT_base.ncard_sdiff_eq hB_base
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (by omega : (T \ B).ncard ≠ 0)
    obtain ⟨f, hf, hT'_base, _⟩ := hT_base.symmetric_exchange hB_base he
    let T' : Set β := insert f (T \ {e})
    have hq₀T' : ∀ g ∈ q₀.edges, g ∈ T' := fun g hg ↦
      mem_insert_of_mem f ⟨hq₀T g hg, fun h ↦ he.2 (h ▸ hq₀.mem_of_mem_edges hg)⟩
    have hBT'_eq : B \ T' = (B \ T) \ {f} := by
      ext g; simp only [T', mem_sdiff, mem_insert_iff, mem_singleton_iff]
      by_cases hgf : g = f
      · subst hgf; simp
      · have hge : g = e → g ∉ B := fun h _ ↦ he.2 (h ▸ ‹_›); tauto
    have hn' : (B \ T').ncard = m := by
      have hstep := ncard_sdiff_singleton_add_one hf hBfin.sdiff; rw [hBT'_eq]; omega
    obtain ⟨S', hS'0, hS'last, hS'base, hS'sub, hS'symm, hS'card⟩ :=
      phase_two_exchange o hB_base hq₀ m T' hT'_base hq₀T'
        (fun g hg ↦ hg.elim (fun h ↦ Or.inr (h ▸ hf.1)) fun h ↦ hT_sub h.1) hn'
    refine ⟨Fin.cons T S', by simp, ?_,
      Fin.cases ⟨hT_base, q₀, hq₀.isPath, hq₀T, hq₀.followsOrientation⟩ hS'base,
      Fin.cases hT_sub hS'sub,
      Fin.cases (by simpa [hS'0] using symmDiff_insert_sdiff_ncard he.1 hf.2) hS'symm,
      Fin.cases (by simpa [hS'0] using ncard_inter_le_insert_sdiff hTfin hf.2 hf.1) hS'card⟩
    rw [← Fin.succ_last, Fin.cons_succ, hS'last]

/-- **Monotone embracing exchange sequence for spanning forests**: for any finite directed
multigraph `(G, o)`, vertices `s, t : α`, and `st`-embracing spanning forests `A` and `B`, there
exists a monotone `st`-embracing exchange sequence of length `q ≤ G.cycleMatroid.rank`
transforming `A` into `B` within `A ∪ B`. -/
theorem exists_monotone_embracing_exchange_seq_isBase (o : G.Orientation)
    [Finite E(G)] {s t : α} {A B : Set β}
    (hA : IsEmbracingSpanningForest o s t A) (hB : IsEmbracingSpanningForest o s t B) :
    ∃ (q : ℕ) (T : Fin (q + 1) → Set β),
      q ≤ G.cycleMatroid.rank ∧ T 0 = A ∧ T (Fin.last q) = B ∧
      (∀ i : Fin (q + 1), IsEmbracingSpanningForest o s t (T i)) ∧
      (∀ i : Fin (q + 1), T i ⊆ A ∪ B) ∧
      (∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) ∧
      (∀ i : Fin q, (T i.castSucc ∩ B).ncard ≤ (T i.succ ∩ B).ncard) := by
  classical
  obtain ⟨q₀, hq₀⟩ := hB.exists_isDirectedTreePath
  obtain ⟨k₁, S₁, hk₁, hS₁0, hS₁F, hS₁sub, hS₁symm, hS₁card, hS₁q₀⟩ :=
    phase_one_exchange o hB hq₀ q₀ .nil (Walk.nil_append q₀).symm A hA subset_union_left
      (fun _ h ↦ by simp at h)
  let A' : Set β := S₁ (Fin.last k₁)
  obtain ⟨S₂, hS₂0, hS₂last, hS₂base, hS₂sub, hS₂symm, hS₂card⟩ :=
    phase_two_exchange o hB.isBase hq₀ (B \ A').ncard A' (hS₁F (Fin.last k₁)).isBase
      hS₁q₀ (hS₁sub (Fin.last k₁)) rfl
  have hjoin : S₁ (Fin.last k₁) = S₂ 0 := hS₂0.symm
  have hBfin : B.Finite := (Set.toFinite E(G)).subset (cycleMatroid_isBase_iff.mp hB.isBase).1
  have hq₀_edges_card : {g | g ∈ q₀.edges}.ncard = q₀.length := by
    have hset : {g | g ∈ q₀.edges} = (q₀.edges.toFinset : Set β) := by ext g; simp
    rw [hset, ncard_coe_finset,
      List.toFinset_card_of_nodup ((Walk.isTrail_def q₀).mp hq₀.isPath.isTrail), Walk.length_edges]
  have hdisj : Disjoint {g | g ∈ q₀.edges} (B \ A') :=
    disjoint_left.mpr fun g hg₁ hg₂ ↦ hg₂.2 (hS₁q₀ g hg₁)
  have hbound : k₁ + (B \ A').ncard ≤ G.cycleMatroid.rank := by
    calc k₁ + (B \ A').ncard ≤ q₀.length + (B \ A').ncard := Nat.add_le_add_right hk₁ _
      _ = {g | g ∈ q₀.edges}.ncard + (B \ A').ncard := by rw [hq₀_edges_card]
      _ = ({g | g ∈ q₀.edges} ∪ (B \ A')).ncard :=
        (ncard_union_eq hdisj (hBfin.subset fun _ h ↦ hq₀.mem_of_mem_edges h) hBfin.sdiff).symm
      _ ≤ B.ncard := ncard_le_ncard (union_subset (fun _ h ↦ hq₀.mem_of_mem_edges h) sdiff_subset)
        hBfin
      _ = G.cycleMatroid.rank := hB.isBase.ncard_eq_rank
  exact ⟨k₁ + (B \ A').ncard, concatSeq S₁ S₂, hbound,
    by simpa [concatSeq] using hS₁0, (concatSeq_last S₁ S₂ hjoin).trans hS₂last,
    concatSeq_forall S₁ S₂ (P := fun X ↦ IsEmbracingSpanningForest o s t X) hS₁F
      fun i ↦ ⟨(hS₂base i).1, hB.left_mem, hB.right_mem, (hS₂base i).2⟩,
    concatSeq_forall S₁ S₂ (P := fun X ↦ X ⊆ A ∪ B) hS₁sub hS₂sub,
    concatSeq_step S₁ S₂ hjoin (R := fun X Y ↦ (symmDiff X Y).ncard = 2) hS₁symm hS₂symm,
    concatSeq_step S₁ S₂ hjoin (R := fun X Y ↦ (X ∩ B).ncard ≤ (Y ∩ B).ncard)
      hS₁card hS₂card⟩

/-- **Monotone embracing exchange sequence for spanning trees**: for any finite directed
multigraph `(G, o)`, `s, t : α`, and `st`-embracing spanning trees `A` and `B`, there exist
`q ≤ |V(G)| - 1` and a sequence `T : Fin (q + 1) → Set β` of `st`-embracing spanning trees in
`A ∪ B` from `A` to `B` such that `|(T i.castSucc) ∆ (T i.succ)| = 2` and
`|T i.castSucc ∩ B| ≤ |T i.succ ∩ B|` for all `i : Fin q`. -/
theorem exists_monotone_embracing_exchange_seq (o : G.Orientation)
    [Finite V(G)] [Finite E(G)] {s t : α} {A B : Set β}
    (hA : IsEmbracingSpanningTree o s t A) (hB : IsEmbracingSpanningTree o s t B) :
    ∃ (q : ℕ) (T : Fin (q + 1) → Set β),
      q ≤ V(G).ncard - 1 ∧ T 0 = A ∧ T (Fin.last q) = B ∧
      (∀ i : Fin (q + 1), IsEmbracingSpanningTree o s t (T i)) ∧
      (∀ i : Fin (q + 1), T i ⊆ A ∪ B) ∧
      (∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) ∧
      (∀ i : Fin q, (T i.castSucc ∩ B).ncard ≤ (T i.succ ∩ B).ncard) := by
  have hG : G.Connected := hB.connected
  have hB_rank : G.cycleMatroid.rank = V(G).ncard - 1 := by
    have hVfin : Finite V(G.restrict B) := by rw [vertexSet_restrict]; infer_instance
    have hcard := hB.isSpanningTree.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
    rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hB.subset_edgeSet,
      hB.isBase.ncard_eq_rank] at hcard; omega
  obtain ⟨q, T, hq, hT0, hTlast, hTF, hTsub, hTsymm, hTcard⟩ :=
    exists_monotone_embracing_exchange_seq_isBase o
      hA.isEmbracingSpanningForest hB.isEmbracingSpanningForest
  exact ⟨q, T, hB_rank ▸ hq, hT0, hTlast,
    fun i ↦ (hTF i).isEmbracingSpanningTree hG, hTsub, hTsymm, hTcard⟩

end TheoremDirected

end Papers.arxiv_2511_14526
