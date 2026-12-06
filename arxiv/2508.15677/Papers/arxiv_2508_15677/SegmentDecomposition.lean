module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15677.Segments

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card

/-!
# Segment Decompositions and SeAl Segmentability

This module builds on `Papers.arxiv_2508_15677.Segments` to formalize:

1. **Segments and segment decompositions**: connected 1-segments and 2-segments (`Segment`),
   edge and internal-vertex disjointness across distinct segments, full segment decompositions
   (`SegmentDecomposition`, `HasSegmentDecomposition`), uniqueness of segment decompositions, and
   characterization via weak segment decompositions and admissible edge coverage.
2. **The Segmental Algorithm (SeAl)**: valid SeAl edge colourings (`IsSealColoring`,
   `IsSealSegmentable`), equivalence between SeAl segmentability and segment decompositions,
   the `|R| - 1` lower bound on segment count for connected graphs, and the edge-overlap
   obstruction equivalence.
-/

public section

namespace Papers.arxiv_2508_15677

open TauCeti

section Segments

/-- Canonical index for segments of `(Γ, R)`: connected components of the total overlap graph
index 2-segments, and pairs `(v, C)` with `C` a connected component of `closedOverlapGraph Γ R v`
index 1-segments. -/
abbrev SegmentId (Γ : SerreGraph) (R : Set Γ.V) : Type _ :=
  (totalOverlapGraph Γ R).ConnectedComponent ⊕
    Σ v : Γ.V, (closedOverlapGraph Γ R v).ConnectedComponent

/-- The undirected edge set of the segment indexed by `s : SegmentId Γ R`. -/
def segmentEdges (Γ : SerreGraph) (R : Set Γ.V) : SegmentId Γ R → Set Γ.Edge
  | .inl C => ⋃ x ∈ C.supp, Path.edgeSet Γ x.2.2.1
  | .inr ⟨_, C⟩ => ⋃ p ∈ C.supp, Path.edgeSet Γ p.1

/-- The vertex set of the segment indexed by `s : SegmentId Γ R`. -/
def segmentVerts (Γ : SerreGraph) (R : Set Γ.V) : SegmentId Γ R → Set Γ.V
  | .inl C => ⋃ x ∈ C.supp, {u | u ∈ Path.vertices Γ x.2.2.1}
  | .inr ⟨_, C⟩ => ⋃ p ∈ C.supp, {u | u ∈ Path.vertices Γ p.1}

@[simp] theorem mem_segmentEdges_inl {Γ : SerreGraph} {R : Set Γ.V}
    {C : (totalOverlapGraph Γ R).ConnectedComponent} {q : Γ.Edge} :
    q ∈ segmentEdges Γ R (.inl C) ↔ ∃ x ∈ C, q ∈ Path.edgeSet Γ x.2.2.1 := by
  simp only [segmentEdges, Set.mem_iUnion, exists_prop]
  rfl

@[simp] theorem mem_segmentEdges_inr {Γ : SerreGraph} {R : Set Γ.V} {v : Γ.V}
    {C : (closedOverlapGraph Γ R v).ConnectedComponent} {q : Γ.Edge} :
    q ∈ segmentEdges Γ R (.inr ⟨v, C⟩) ↔ ∃ p ∈ C, q ∈ Path.edgeSet Γ p.1 := by
  simp only [segmentEdges, Set.mem_iUnion, exists_prop]
  rfl

@[simp] theorem mem_segmentVerts_inl {Γ : SerreGraph} {R : Set Γ.V}
    {C : (totalOverlapGraph Γ R).ConnectedComponent} {u : Γ.V} :
    u ∈ segmentVerts Γ R (.inl C) ↔ ∃ x ∈ C, u ∈ Path.vertices Γ x.2.2.1 := by
  simp only [segmentVerts, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rfl

@[simp] theorem mem_segmentVerts_inr {Γ : SerreGraph} {R : Set Γ.V} {v : Γ.V}
    {C : (closedOverlapGraph Γ R v).ConnectedComponent} {u : Γ.V} :
    u ∈ segmentVerts Γ R (.inr ⟨v, C⟩) ↔ ∃ p ∈ C, u ∈ Path.vertices Γ p.1 := by
  simp only [segmentVerts, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  rfl

/-- Every segment has a nonempty edge set. -/
theorem segmentEdges_nonempty (Γ : SerreGraph) (R : Set Γ.V) (s : SegmentId Γ R) :
    (segmentEdges Γ R s).Nonempty := by
  rcases s with C | ⟨v, C⟩
  · obtain ⟨x, hx⟩ := C.exists_rep
    obtain ⟨q, hq⟩ := x.2.2.2.edgeSet_nonempty
    exact ⟨q, mem_segmentEdges_inl.mpr ⟨x, hx, hq⟩⟩
  · obtain ⟨p, hp⟩ := C.exists_rep
    obtain ⟨q, hq⟩ := p.2.1.edgeSet_nonempty
    exact ⟨q, mem_segmentEdges_inr.mpr ⟨p, hp, hq⟩⟩

/-- Both endpoints of any edge in a segment belong to the vertex set of that segment. -/
theorem mem_segmentVerts_of_mem_segmentEdges {Γ : SerreGraph} {R : Set Γ.V}
    {s : SegmentId Γ R} {e : Γ.E} (he : Γ.edge e ∈ segmentEdges Γ R s) :
    Γ.src e ∈ segmentVerts Γ R s ∧ Γ.tgt e ∈ segmentVerts Γ R s := by
  rcases s with C | ⟨v, C⟩
  · obtain ⟨x, hx, hxe⟩ := mem_segmentEdges_inl.mp he
    obtain ⟨hs, ht⟩ := Path.endpoints_mem_of_mem_edgeSet Γ x.2.2.1 hxe
    exact ⟨mem_segmentVerts_inl.mpr ⟨x, hx, hs⟩, mem_segmentVerts_inl.mpr ⟨x, hx, ht⟩⟩
  · obtain ⟨p, hp, hpe⟩ := mem_segmentEdges_inr.mp he
    obtain ⟨hs, ht⟩ := Path.endpoints_mem_of_mem_edgeSet Γ p.1 hpe
    exact ⟨mem_segmentVerts_inr.mpr ⟨p, hp, hs⟩, mem_segmentVerts_inr.mpr ⟨p, hp, ht⟩⟩

/-- Subgraph of `Γ` induced by a vertex subset `V'` and edge subset `E'` closed under endpoints. -/
@[expose] def inducedSubgraph (Γ : SerreGraph) (V' : Set Γ.V) (E' : Set Γ.Edge)
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V') : SerreGraph where
  V := {u : Γ.V // u ∈ V'}
  E := {e : Γ.E // Γ.edge e ∈ E'}
  src e := ⟨Γ.src e.1, (hVE e.2).1⟩
  rev e := ⟨Γ.rev e.1, by simpa using e.2⟩
  rev_rev e := Subtype.ext (Γ.rev_rev e.1)
  rev_ne e he := Γ.rev_ne e.1 (congrArg Subtype.val he)

private theorem mem_end_of_mem_darts {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V')
    {a b : Γ.V} (ha : a ∈ V') (p : Γ.Path a b)
    (hp : ∀ e ∈ SerreGraph.Path.darts Γ p, Γ.edge e ∈ E') : b ∈ V' := by
  cases p with
  | nil => exact ha
  | cons _ e =>
    rw [← e.2.2]
    exact (hVE (hp e.1 (by simp))).2

private def liftPathToSubgraph {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V')
    {a b : Γ.V} (ha : a ∈ V') (p : Γ.Path a b)
    (hp : ∀ e ∈ SerreGraph.Path.darts Γ p, Γ.edge e ∈ E') :
    (inducedSubgraph Γ V' E' hVE).Path ⟨a, ha⟩
      ⟨b, mem_end_of_mem_darts hVE ha p hp⟩ := by
  induction p with
  | nil => exact .nil
  | @cons x y p' e ih =>
    have hp' : ∀ d ∈ SerreGraph.Path.darts Γ p', Γ.edge d ∈ E' :=
      fun d hd ↦ hp d (by simp [hd])
    exact (ih hp').cons ⟨⟨e.1, hp e.1 (by simp)⟩, Subtype.ext e.2.1, Subtype.ext e.2.2⟩

private theorem path_darts_subset_edgeSet {Γ : SerreGraph} {E' : Set Γ.Edge}
    {a b : Γ.V} (p : Γ.Path a b) (hsub : Path.edgeSet Γ p ⊆ E') :
    ∀ e ∈ SerreGraph.Path.darts Γ p, Γ.edge e ∈ E' :=
  fun e he ↦ hsub ⟨e, he, rfl⟩

/-- Every segment subgraph is connected. -/
theorem segmentSubgraph_connected (Γ : SerreGraph) (R : Set Γ.V) (s : SegmentId Γ R) :
    (inducedSubgraph Γ (segmentVerts Γ R s) (segmentEdges Γ R s)
      mem_segmentVerts_of_mem_segmentEdges).Connected := by
  let G := inducedSubgraph Γ (segmentVerts Γ R s) (segmentEdges Γ R s)
    mem_segmentVerts_of_mem_segmentEdges
  have hne : Nonempty G.V := by
    obtain ⟨q, hq⟩ := segmentEdges_nonempty Γ R s
    obtain ⟨e, rfl⟩ := Γ.edge_surjective q
    exact ⟨⟨Γ.src e, (mem_segmentVerts_of_mem_segmentEdges hq).1⟩⟩
  refine (SerreGraph.connected_iff G).mpr ⟨hne, ?_⟩
  rcases s with C | ⟨v, C⟩
  · obtain ⟨x₀, hx₀⟩ := C.exists_rep
    have hx₀_v : x₀.1 ∈ segmentVerts Γ R (.inl C) :=
      mem_segmentVerts_inl.mpr ⟨x₀, hx₀, Path.start_mem_vertices Γ x₀.2.2.1⟩
    have hpath_in_x : ∀ (x : TotalOpenAdmissiblePath Γ R) (hx : x ∈ C) {u : Γ.V}
        (hu : u ∈ Path.vertices Γ x.2.2.1),
        Nonempty (G.Path ⟨x.1, mem_segmentVerts_inl.mpr
          ⟨x, hx, Path.start_mem_vertices Γ x.2.2.1⟩⟩
          ⟨u, mem_segmentVerts_inl.mpr ⟨x, hx, hu⟩⟩) := by
      intro x hx u hu
      obtain ⟨p₁, _, hp_eq⟩ := Path.exists_comp_of_mem_vertices Γ x.2.2.1 hu
      have hsub : Path.edgeSet Γ p₁ ⊆ segmentEdges Γ R (.inl C) := by
        intro q hq
        refine mem_segmentEdges_inl.mpr ⟨x, hx, ?_⟩
        rw [hp_eq, Path.edgeSet_comp]
        exact Or.inl hq
      exact ⟨liftPathToSubgraph mem_segmentVerts_of_mem_segmentEdges _ p₁
        (path_darts_subset_edgeSet p₁ hsub)⟩
    have hwalk : ∀ {a b : TotalOpenAdmissiblePath Γ R}, (totalOverlapGraph Γ R).Walk a b →
        ∀ (ha : a ∈ C) (hb : b ∈ C), Nonempty (G.Path
          ⟨a.1, mem_segmentVerts_inl.mpr ⟨a, ha, Path.start_mem_vertices Γ a.2.2.1⟩⟩
          ⟨b.1, mem_segmentVerts_inl.mpr ⟨b, hb, Path.start_mem_vertices Γ b.2.2.1⟩⟩) := by
      intro a b w
      induction w with
      | nil =>
        intro ha hb
        exact ⟨.nil⟩
      | @cons a b c hadj _ ih =>
        intro ha hc
        have hb : b ∈ C := (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans ha
        obtain ⟨p_bc⟩ := ih hb hc
        rw [totalOverlapGraph_adj, Set.not_disjoint_iff] at hadj
        obtain ⟨q, hqa, hqb⟩ := hadj.2
        obtain ⟨e, rfl⟩ := Γ.edge_surjective q
        obtain ⟨hsa, _⟩ := Path.endpoints_mem_of_mem_edgeSet Γ a.2.2.1 hqa
        obtain ⟨hsb, _⟩ := Path.endpoints_mem_of_mem_edgeSet Γ b.2.2.1 hqb
        obtain ⟨pae⟩ := hpath_in_x a ha hsa
        obtain ⟨pbe⟩ := hpath_in_x b hb hsb
        exact ⟨(pae.comp pbe.reverse).comp p_bc⟩
    refine SerreGraph.preconnected_of_forall_nonempty_path G ⟨x₀.1, hx₀_v⟩ fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨x, hx, hux⟩ := mem_segmentVerts_inl.mp hu
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact (hx₀.trans hx.symm)
    obtain ⟨p1⟩ := hwalk w hx₀ hx
    obtain ⟨p2⟩ := hpath_in_x x hx hux
    exact ⟨p1.comp p2⟩
  · obtain ⟨p₀, hp₀⟩ := C.exists_rep
    have hv_mem : v ∈ segmentVerts Γ R (.inr ⟨v, C⟩) :=
      mem_segmentVerts_inr.mpr ⟨p₀, hp₀, Path.start_mem_vertices Γ p₀.1⟩
    refine SerreGraph.preconnected_of_forall_nonempty_path G ⟨v, hv_mem⟩ fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨p, hp, hup⟩ := mem_segmentVerts_inr.mp hu
    obtain ⟨p₁, _, hp_eq⟩ := Path.exists_comp_of_mem_vertices Γ p.1 hup
    have hsub : Path.edgeSet Γ p₁ ⊆ segmentEdges Γ R (.inr ⟨v, C⟩) := by
      intro q hq
      refine mem_segmentEdges_inr.mpr ⟨p, hp, ?_⟩
      rw [hp_eq, Path.edgeSet_comp]
      exact Or.inl hq
    exact ⟨liftPathToSubgraph mem_segmentVerts_of_mem_segmentEdges hv_mem p₁
      (path_darts_subset_edgeSet p₁ hsub)⟩

private theorem endpoints_eq_of_totalOverlapGraph_reachable {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R) {x y : TotalOpenAdmissiblePath Γ R}
    (hreach : (totalOverlapGraph Γ R).Reachable x y) :
    s(x.1, x.2.1) = s(y.1, y.2.1) := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hweak _ _ hadj).trans ih

/-- Under a weak segment decomposition, a 2-segment meets `R` in exactly its two distinct
ramified endpoints. -/
theorem segment_ramifiedVerts_two {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R)
    (C : (totalOverlapGraph Γ R).ConnectedComponent) :
    ∃ v v' : Γ.V, v ≠ v' ∧ segmentVerts Γ R (.inl C) ∩ R = {v, v'} ∧
      Nat.card {u : Γ.V // u ∈ segmentVerts Γ R (.inl C) ∧ u ∈ R} = 2 := by
  obtain ⟨x₀, hx₀⟩ := C.exists_rep
  rcases x₀ with ⟨v, v', ⟨p₀, hv, hv', hne, hnd, hint⟩⟩
  have hmem_pair : ∀ {w : Γ.V}, w ∈ segmentVerts Γ R (.inl C) → w ∈ R → w = v ∨ w = v' := by
    intro w hw hwR
    obtain ⟨y, hy, hwy⟩ := mem_segmentVerts_inl.mp hw
    rcases y with ⟨yv, yv', ⟨yp, _, _, _, _, hyint⟩⟩
    have hsym : s(v, v') = s(yv, yv') :=
      endpoints_eq_of_totalOverlapGraph_reachable hweak
        (SimpleGraph.ConnectedComponent.exact (hx₀.trans hy.symm))
    rcases (Path.mem_vertices_iff Γ yp w).mp hwy with hw' | hint' | hw'
    · rw [hw']
      exact Sym2.mem_iff.mp (hsym ▸ Sym2.mem_mk_left yv yv')
    · exact absurd hwR (hyint w hint')
    · rw [hw']
      exact Sym2.mem_iff.mp (hsym ▸ Sym2.mem_mk_right yv yv')
  refine ⟨v, v', hne, ?_, ?_⟩
  · ext w
    simp only [Set.mem_inter_iff, mem_segmentVerts_inl, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hw, hwR⟩
      exact hmem_pair (mem_segmentVerts_inl.mpr hw) hwR
    · rintro (hw | hw)
      · rw [hw]
        exact ⟨⟨⟨v, v', ⟨p₀, hv, hv', hne, hnd, hint⟩⟩, hx₀, Path.start_mem_vertices Γ p₀⟩, hv⟩
      · rw [hw]
        exact ⟨⟨⟨v, v', ⟨p₀, hv, hv', hne, hnd, hint⟩⟩, hx₀, Path.end_mem_vertices Γ p₀⟩, hv'⟩
  · classical
    have hv1 : v ∈ segmentVerts Γ R (.inl C) ∧ v ∈ R :=
      ⟨mem_segmentVerts_inl.mpr
        ⟨⟨v, v', ⟨p₀, hv, hv', hne, hnd, hint⟩⟩, hx₀, Path.start_mem_vertices Γ p₀⟩, hv⟩
    have hv2 : v' ∈ segmentVerts Γ R (.inl C) ∧ v' ∈ R :=
      ⟨mem_segmentVerts_inl.mpr
        ⟨⟨v, v', ⟨p₀, hv, hv', hne, hnd, hint⟩⟩, hx₀, Path.end_mem_vertices Γ p₀⟩, hv'⟩
    let e : Bool ≃ {u : Γ.V // u ∈ segmentVerts Γ R (.inl C) ∧ u ∈ R} :=
      { toFun := fun b ↦ if b then ⟨v, hv1⟩ else ⟨v', hv2⟩
        invFun := fun ⟨u, _⟩ ↦ if u = v then true else false
        left_inv := fun b ↦ by cases b <;> simp [hne.symm]
        right_inv := fun ⟨u, hu, huR⟩ ↦ by
          rcases hmem_pair hu huR with hu' | hu'
          · subst hu'
            simp
          · subst hu'
            simp [hne.symm] }
    rw [← Nat.card_congr e]
    simp

/-- A 1-segment at `v` meets `R` solely at `v`. -/
theorem segment_ramifiedVerts_one {Γ : SerreGraph} {R : Set Γ.V} {v : Γ.V}
    (C : (closedOverlapGraph Γ R v).ConnectedComponent) :
    segmentVerts Γ R (.inr ⟨v, C⟩) ∩ R = {v} ∧
      Nat.card {u : Γ.V // u ∈ segmentVerts Γ R (.inr ⟨v, C⟩) ∧ u ∈ R} = 1 := by
  obtain ⟨p₀, hp₀⟩ := C.exists_rep
  have hsub : ∀ {u : Γ.V}, u ∈ segmentVerts Γ R (.inr ⟨v, C⟩) → u ∈ R → u = v := by
    intro u hu huR
    obtain ⟨p, _, hup⟩ := mem_segmentVerts_inr.mp hu
    rcases (Path.mem_vertices_iff Γ p.1 u).mp hup with hu' | hint | hu'
    · exact hu'
    · exact absurd huR (p.2.1.2.2.2.2 u hint)
    · exact hu'
  refine ⟨?_, ?_⟩
  · ext w
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hw, hwR⟩ ↦ hsub hw hwR, fun hw ↦ ?_⟩
    subst hw
    exact ⟨mem_segmentVerts_inr.mpr ⟨p₀, hp₀, Path.start_mem_vertices Γ p₀.1⟩, p₀.2.1.1⟩
  · have hv : v ∈ segmentVerts Γ R (.inr ⟨v, C⟩) ∧ v ∈ R :=
      ⟨mem_segmentVerts_inr.mpr ⟨p₀, hp₀, Path.start_mem_vertices Γ p₀.1⟩, p₀.2.1.1⟩
    let e : Unit ≃ {u : Γ.V // u ∈ segmentVerts Γ R (.inr ⟨v, C⟩) ∧ u ∈ R} :=
      { toFun := fun _ ↦ ⟨v, hv⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨u, hu, huR⟩ ↦ Subtype.ext (hsub hu huR).symm }
    rw [← Nat.card_congr e]
    simp

/-- Distinct segments have pairwise disjoint undirected edge sets. -/
theorem segmentEdges_disjoint_of_ne {Γ : SerreGraph} {R : Set Γ.V}
    {s₁ s₂ : SegmentId Γ R} (hne : s₁ ≠ s₂) :
    Disjoint (segmentEdges Γ R s₁) (segmentEdges Γ R s₂) := by
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  rcases s₁ with C₁ | ⟨v₁, C₁⟩ <;> rcases s₂ with C₂ | ⟨v₂, C₂⟩
  · obtain ⟨x, hx, hqx⟩ := mem_segmentEdges_inl.mp hq₁
    obtain ⟨y, hy, hqy⟩ := mem_segmentEdges_inl.mp hq₂
    have hreach : (totalOverlapGraph Γ R).Reachable x y :=
      totalOverlapGraph_reachable_of_non_disjoint x y (Set.not_disjoint_iff.mpr ⟨q, hqx, hqy⟩)
    exact hne (congrArg Sum.inl
      (hx.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hy)))
  · obtain ⟨x, _, hqx⟩ := mem_segmentEdges_inl.mp hq₁
    obtain ⟨p, _, hqp⟩ := mem_segmentEdges_inr.mp hq₂
    exact Set.disjoint_left.mp (edgeSet_open_closed_disjoint x.2.2.2 p.2) hqx hqp
  · obtain ⟨p, _, hqp⟩ := mem_segmentEdges_inr.mp hq₁
    obtain ⟨x, _, hqx⟩ := mem_segmentEdges_inl.mp hq₂
    exact Set.disjoint_left.mp (edgeSet_open_closed_disjoint x.2.2.2 p.2) hqx hqp
  · obtain ⟨p₁, hp₁, hqp₁⟩ := mem_segmentEdges_inr.mp hq₁
    obtain ⟨p₂, hp₂, hqp₂⟩ := mem_segmentEdges_inr.mp hq₂
    by_cases hv : v₁ = v₂
    · subst hv
      have hreach : (closedOverlapGraph Γ R v₁).Reachable p₁ p₂ :=
        closedOverlapGraph_reachable_of_non_disjoint p₁ p₂
          (Set.not_disjoint_iff.mpr ⟨q, hqp₁, hqp₂⟩)
      have hC : C₁ = C₂ := hp₁.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hp₂)
      subst hC
      exact hne rfl
    · exact Set.disjoint_left.mp (edgeSet_closed_closed_disjoint_of_ne p₁.2 p₂.2 hv) hqp₁ hqp₂

private theorem totalOverlapGraph_reachable_of_pairReachable {Γ : SerreGraph} {R : Set Γ.V}
    {v v' : Γ.V} {p q : OpenAdmissiblePath Γ R v v'}
    (hreach : (pairOverlapGraph Γ R v v').Reachable p q) :
    (totalOverlapGraph Γ R).Reachable ⟨v, v', p⟩ ⟨v, v', q⟩ := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | cons hadj _ ih =>
    refine (SimpleGraph.Adj.reachable ((totalOverlapGraph_adj Γ R _ _).mpr
      ⟨fun heq ↦ hadj.1 ?_, hadj.2⟩)).trans ih
    cases heq
    rfl

private noncomputable def orientOpenPath {Γ : SerreGraph} {R : Set Γ.V} {v v' : Γ.V}
    (hne : v ≠ v') : ∀ a b : Γ.V, OpenAdmissiblePath Γ R a b → s(a, b) = s(v, v') →
    OpenAdmissiblePath Γ R v v' := by
  classical
  intro a b pab hab
  by_cases h1 : a = v
  · have h2 : b = v' := (Sym2.eq_iff.mp hab).elim And.right (fun h ↦ absurd (h1.symm.trans h.1) hne)
    subst h1 h2
    exact pab
  · have h1' : a = v' := (Sym2.mem_iff.mp (hab ▸ Sym2.mem_mk_left a b)).resolve_left h1
    have h2' : b = v := (Sym2.eq_iff.mp hab).elim (fun h ↦ absurd h.1 h1) And.right
    subst h1' h2'
    exact ⟨pab.1.reverse, pab.2.reverse⟩

private theorem edgeSet_orientOpenPath {Γ : SerreGraph} {R : Set Γ.V} {v v' : Γ.V}
    (hne : v ≠ v') (a b : Γ.V) (pab : OpenAdmissiblePath Γ R a b)
    (hab : s(a, b) = s(v, v')) :
    Path.edgeSet Γ (orientOpenPath hne a b pab hab).1 = Path.edgeSet Γ pab.1 := by
  dsimp only [orientOpenPath]
  split_ifs with h1
  · have h2 : b = v' := (Sym2.eq_iff.mp hab).elim And.right (fun h ↦ absurd (h1.symm.trans h.1) hne)
    subst h1 h2
    rfl
  · have h1' : a = v' := (Sym2.mem_iff.mp (hab ▸ Sym2.mem_mk_left a b)).resolve_left h1
    have h2' : b = v := (Sym2.eq_iff.mp hab).elim (fun h ↦ absurd h.1 h1) And.right
    subst h1' h2'
    exact Path.edgeSet_reverse Γ pab.1

private theorem pairReachable_of_totalReachable {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R) {v v' : Γ.V}
    {p q : OpenAdmissiblePath Γ R v v'}
    (hreach : (totalOverlapGraph Γ R).Reachable ⟨v, v', p⟩ ⟨v, v', q⟩) :
    (pairOverlapGraph Γ R v v').Reachable p q := by
  have hne : v ≠ v' := p.2.2.2.1
  have hwalk : ∀ {x y : TotalOpenAdmissiblePath Γ R},
      (totalOverlapGraph Γ R).Walk x y →
      ∀ (hx : s(x.1, x.2.1) = s(v, v')) (hy : s(y.1, y.2.1) = s(v, v')),
      (pairOverlapGraph Γ R v v').Reachable
        (orientOpenPath hne x.1 x.2.1 x.2.2 hx)
        (orientOpenPath hne y.1 y.2.1 y.2.2 hy) := by
    intro x y w
    induction w with
    | nil =>
      intro hx hy
      rw [Subsingleton.elim hx hy]
    | @cons a b c hadj _ ih =>
      intro ha hc
      have hb : s(b.1, b.2.1) = s(v, v') := (hweak a b hadj).symm.trans ha
      have hstep : (pairOverlapGraph Γ R v v').Reachable
          (orientOpenPath hne a.1 a.2.1 a.2.2 ha)
          (orientOpenPath hne b.1 b.2.1 b.2.2 hb) := by
        refine pairOverlapGraph_reachable_of_non_disjoint _ _ ?_
        rw [edgeSet_orientOpenPath hne a.1 a.2.1 a.2.2 ha,
          edgeSet_orientOpenPath hne b.1 b.2.1 b.2.2 hb]
        exact hadj.2
      exact hstep.trans (ih hb hc)
  obtain ⟨w⟩ := hreach
  have hres := hwalk w rfl rfl
  have hp_eq : orientOpenPath hne v v' p rfl = p := by
    dsimp only [orientOpenPath]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  have hq_eq : orientOpenPath hne v v' q rfl = q := by
    dsimp only [orientOpenPath]
    split_ifs with h
    · rfl
    · exact absurd rfl h
  rwa [hp_eq, hq_eq] at hres

private theorem mem_internalVertices_of_mem_vertices_not_ramified_open {Γ : SerreGraph}
    {R : Set Γ.V} {v v' u : Γ.V} {p : Γ.Path v v'}
    (hp : IsOpenAdmissiblePath Γ R v v' p) (hu : u ∈ Path.vertices Γ p) (huR : u ∉ R) :
    u ∈ Path.internalVertices Γ p :=
  Path.mem_internalVertices_of_mem_vertices Γ p hu
    (fun h ↦ huR (h ▸ hp.1)) (fun h ↦ huR (h ▸ hp.2.1))

private theorem mem_internalVertices_of_mem_vertices_not_ramified_closed {Γ : SerreGraph}
    {R : Set Γ.V} {v u : Γ.V} {p : Γ.Path v v}
    (hp : IsClosedAdmissiblePath Γ R v p) (hu : u ∈ Path.vertices Γ p) (huR : u ∉ R) :
    u ∈ Path.internalVertices Γ p :=
  Path.mem_internalVertices_of_mem_vertices Γ p hu
    (fun h ↦ huR (h ▸ hp.1.1)) (fun h ↦ huR (h ▸ hp.1.1))

/-- Under a weak segment decomposition, any two distinct segments intersect only at ramified
vertices. -/
theorem segmentVerts_inter_subset_ramified {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R) {s₁ s₂ : SegmentId Γ R} (hne : s₁ ≠ s₂) :
    segmentVerts Γ R s₁ ∩ segmentVerts Γ R s₂ ⊆ R := by
  intro u ⟨hu₁, hu₂⟩
  by_contra huR
  rcases s₁ with C₁ | ⟨v₁, C₁⟩ <;> rcases s₂ with C₂ | ⟨v₂, C₂⟩
  · obtain ⟨x, hx, hux⟩ := mem_segmentVerts_inl.mp hu₁
    obtain ⟨y, hy, huy⟩ := mem_segmentVerts_inl.mp hu₂
    have hux_i := mem_internalVertices_of_mem_vertices_not_ramified_open x.2.2.2 hux huR
    have huy_i := mem_internalVertices_of_mem_vertices_not_ramified_open y.2.2.2 huy huR
    by_cases hpair : s(x.1, x.2.1) = s(y.1, y.2.1)
    · rcases x with ⟨a, b, px⟩
      rcases y with ⟨ya, yb, py⟩
      rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · dsimp only at h1 h2
        subst h1 h2
        refine internalVertices_open_open_disjoint_of_not_reachable px py (fun hr ↦ hne ?_)
          u hux_i huy_i
        exact congrArg Sum.inl (hx.symm.trans
          ((SimpleGraph.ConnectedComponent.sound
            (totalOverlapGraph_reachable_of_pairReachable hr)).trans hy))
      · dsimp only at h1 h2
        subst h1 h2
        let py_rev : OpenAdmissiblePath Γ R a b := ⟨py.1.reverse, py.2.reverse⟩
        have hy_rev : (⟨a, b, py_rev⟩ : TotalOpenAdmissiblePath Γ R) ∈ C₂ := by
          have hadj : (totalOverlapGraph Γ R).Reachable ⟨b, a, py⟩ ⟨a, b, py_rev⟩ := by
            refine totalOverlapGraph_reachable_of_non_disjoint _ _ ?_
            obtain ⟨q, hq⟩ := py.2.edgeSet_nonempty
            exact Set.not_disjoint_iff.mpr ⟨q, hq, by simp [py_rev, hq]⟩
          exact (SimpleGraph.ConnectedComponent.sound hadj).symm.trans hy
        refine internalVertices_open_open_disjoint_of_not_reachable px py_rev (fun hr ↦ hne ?_)
          u hux_i (by rw [Path.internalVertices_reverse, List.mem_reverse]; exact huy_i)
        exact congrArg Sum.inl (hx.symm.trans
          ((SimpleGraph.ConnectedComponent.sound
            (totalOverlapGraph_reachable_of_pairReachable hr)).trans hy_rev))
    · exact internalVertices_open_open_disjoint_of_ne_pair hweak x.2.2.2 y.2.2.2 hpair u
        hux_i huy_i
  · obtain ⟨x, _, hux⟩ := mem_segmentVerts_inl.mp hu₁
    obtain ⟨p, _, hup⟩ := mem_segmentVerts_inr.mp hu₂
    exact internalVertices_open_closed_disjoint x.2.2.2 p.2 u
      (mem_internalVertices_of_mem_vertices_not_ramified_open x.2.2.2 hux huR)
      (mem_internalVertices_of_mem_vertices_not_ramified_closed p.2 hup huR)
  · obtain ⟨p, _, hup⟩ := mem_segmentVerts_inr.mp hu₁
    obtain ⟨x, _, hux⟩ := mem_segmentVerts_inl.mp hu₂
    exact internalVertices_open_closed_disjoint x.2.2.2 p.2 u
      (mem_internalVertices_of_mem_vertices_not_ramified_open x.2.2.2 hux huR)
      (mem_internalVertices_of_mem_vertices_not_ramified_closed p.2 hup huR)
  · obtain ⟨p₁, hp₁, hup₁⟩ := mem_segmentVerts_inr.mp hu₁
    obtain ⟨p₂, hp₂, hup₂⟩ := mem_segmentVerts_inr.mp hu₂
    have hu1_i := mem_internalVertices_of_mem_vertices_not_ramified_closed p₁.2 hup₁ huR
    have hu2_i := mem_internalVertices_of_mem_vertices_not_ramified_closed p₂.2 hup₂ huR
    by_cases hv : v₁ = v₂
    · subst hv
      refine internalVertices_closed_closed_disjoint_of_not_reachable p₁ p₂
        (fun hr ↦ hne ?_) u hu1_i hu2_i
      have hC : C₁ = C₂ := hp₁.symm.trans ((SimpleGraph.ConnectedComponent.sound hr).trans hp₂)
      subst hC
      rfl
    · exact internalVertices_closed_closed_disjoint_of_ne p₁.2 p₂.2 hv u hu1_i hu2_i

/-- In a finite graph, the segment index type `SegmentId Γ R` is finite. -/
theorem segmentId_finite (Γ : SerreGraph) [Finite Γ.Edge] (R : Set Γ.V) :
    Finite (SegmentId Γ R) := by
  let f : SegmentId Γ R → Γ.Edge := fun s ↦ (segmentEdges_nonempty Γ R s).some
  refine Finite.of_injective f fun s₁ s₂ hf ↦ ?_
  by_contra hne
  have h1 : f s₁ ∈ segmentEdges Γ R s₁ := (segmentEdges_nonempty Γ R s₁).some_mem
  have h2 : f s₁ ∈ segmentEdges Γ R s₂ := hf ▸ (segmentEdges_nonempty Γ R s₂).some_mem
  exact Set.disjoint_left.mp (segmentEdges_disjoint_of_ne hne) h1 h2

end Segments

section SegmentDecompositionAndSeAl

/-- A `t`-segment (`t ∈ {1, 2}`) of `(Γ, R)`: a nonempty connected subgraph of `Γ` meeting `R`
in `t` vertices. -/
structure Segment (Γ : SerreGraph) (R : Set Γ.V) where
  /-- Vertex set of the segment. -/
  verts : Set Γ.V
  /-- Undirected edge set of the segment. -/
  edges : Set Γ.Edge
  /-- Number of ramified vertices in this segment (`1` or `2`). -/
  ramifiedCount : ℕ
  /-- Every segment contains either `1` or `2` ramified vertices. -/
  ramifiedCount_mem : ramifiedCount = 1 ∨ ramifiedCount = 2
  /-- Every segment contains at least one undirected edge. -/
  edges_nonempty : edges.Nonempty
  /-- Both endpoints of every edge in the segment lie in `verts`. -/
  mem_verts_of_mem_edges : ∀ {e : Γ.E}, Γ.edge e ∈ edges → Γ.src e ∈ verts ∧ Γ.tgt e ∈ verts
  /-- The induced subgraph of the segment is connected. -/
  connected : (inducedSubgraph Γ verts edges mem_verts_of_mem_edges).Connected
  /-- The segment meets `R` in `ramifiedCount` vertices. -/
  card_ramifiedVerts : Nat.card {u : Γ.V // u ∈ verts ∧ u ∈ R} = ramifiedCount

@[ext] theorem Segment.ext {Γ : SerreGraph} {R : Set Γ.V} {S₁ S₂ : Segment Γ R}
    (hv : S₁.verts = S₂.verts) (he : S₁.edges = S₂.edges) : S₁ = S₂ := by
  have hc : S₁.ramifiedCount = S₂.ramifiedCount := by
    rw [← S₁.card_ramifiedVerts, ← S₂.card_ramifiedVerts, hv]
  rcases S₁ with ⟨v₁, e₁, c₁, hc₁, hne₁, hve₁, hconn₁, hcard₁⟩
  rcases S₂ with ⟨v₂, e₂, c₂, hc₂, hne₂, hve₂, hconn₂, hcard₂⟩
  dsimp only at hv he hc
  subst hv he hc
  rfl

/-- Predicate expressing that `S : Segment Γ R` arises as a connected component of open or closed
admissible paths. -/
def IsSegment (Γ : SerreGraph) (R : Set Γ.V) (S : Segment Γ R) : Prop :=
  ∃ s : SegmentId Γ R, S.verts = segmentVerts Γ R s ∧ S.edges = segmentEdges Γ R s

/-- Construct the `Segment Γ R` corresponding to `s : SegmentId Γ R` under a weak segment
decomposition. -/
@[expose] noncomputable def Segment.ofId (Γ : SerreGraph) (R : Set Γ.V)
    (hweak : HasWeakSegmentDecomposition Γ R) (s : SegmentId Γ R) : Segment Γ R where
  verts := segmentVerts Γ R s
  edges := segmentEdges Γ R s
  ramifiedCount := match s with | .inl _ => 2 | .inr _ => 1
  ramifiedCount_mem := by cases s <;> simp
  edges_nonempty := segmentEdges_nonempty Γ R s
  mem_verts_of_mem_edges := mem_segmentVerts_of_mem_segmentEdges
  connected := segmentSubgraph_connected Γ R s
  card_ramifiedVerts := by
    rcases s with C | ⟨v, C⟩
    · obtain ⟨_, _, _, _, hcard⟩ := segment_ramifiedVerts_two hweak C
      exact hcard
    · exact (segment_ramifiedVerts_one C).2

theorem Segment.ofId_isSegment (Γ : SerreGraph) (R : Set Γ.V)
    (hweak : HasWeakSegmentDecomposition Γ R) (s : SegmentId Γ R) :
    IsSegment Γ R (Segment.ofId Γ R hweak s) :=
  ⟨s, rfl, rfl⟩

/-- A full segment decomposition of `(Γ, R)`: the collection of all 1-segments and 2-segments,
partitioning `Γ.Edge` and intersecting pairwise only at `R`. -/
structure SegmentDecomposition (Γ : SerreGraph) (R : Set Γ.V) where
  /-- The set of segments in the decomposition. -/
  segments : Set (Segment Γ R)
  /-- Every member of `segments` is a valid 1- or 2-segment. -/
  all_isSegment : ∀ S ∈ segments, IsSegment Γ R S
  /-- Every segment index `s : SegmentId Γ R` is represented in `segments`. -/
  complete : ∀ s : SegmentId Γ R, ∃ S ∈ segments,
    S.verts = segmentVerts Γ R s ∧ S.edges = segmentEdges Γ R s
  /-- Distinct segments have pairwise disjoint undirected edge sets. -/
  pairwise_disjoint_edges : segments.Pairwise fun S₁ S₂ ↦ Disjoint S₁.edges S₂.edges
  /-- Distinct segments intersect only at ramified vertices. -/
  pairwise_inter_verts_ramified : segments.Pairwise fun S₁ S₂ ↦ S₁.verts ∩ S₂.verts ⊆ R
  /-- Every undirected edge of `Γ` lies in at least one segment. -/
  edge_covered : ∀ q : Γ.Edge, ∃ S ∈ segments, q ∈ S.edges

/-- A graph `(Γ, R)` has a segment decomposition if `SegmentDecomposition Γ R` is nonempty. -/
def HasSegmentDecomposition (Γ : SerreGraph) (R : Set Γ.V) : Prop :=
  Nonempty (SegmentDecomposition Γ R)

/-- Uniqueness of segment decompositions: any two segment decompositions of `(Γ, R)` have the
exact same set of segments. -/
theorem segmentDecomposition_unique (Γ : SerreGraph) (R : Set Γ.V)
    (D₁ D₂ : SegmentDecomposition Γ R) : D₁.segments = D₂.segments := by
  ext S
  refine ⟨fun hS ↦ ?_, fun hS ↦ ?_⟩
  · obtain ⟨s, hv, he⟩ := D₁.all_isSegment S hS
    obtain ⟨S', hS', hv', he'⟩ := D₂.complete s
    have hEq : S = S' := Segment.ext (hv.trans hv'.symm) (he.trans he'.symm)
    exact hEq ▸ hS'
  · obtain ⟨s, hv, he⟩ := D₂.all_isSegment S hS
    obtain ⟨S', hS', hv', he'⟩ := D₁.complete s
    have hEq : S = S' := Segment.ext (hv.trans hv'.symm) (he.trans he'.symm)
    exact hEq ▸ hS'

/-- Helper showing that a type with `Nat.card α ≤ 2` and `0 < Nat.card α` cannot contain three
pairwise distinct elements. -/
theorem not_card_le_two_of_three_distinct {α : Type*} (hcard : Nat.card α ≤ 2)
    (hpos : 0 < Nat.card α) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hfin : Finite α := Nat.finite_of_card_ne_zero hpos.ne'
  have hinj : Function.Injective (fun | (0 : Fin 3) => a | 1 => b | 2 => c) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    rcases i with _ | _ | _ | i
    · rcases j with _ | _ | _ | j
      · rfl
      · exact absurd hij hab
      · exact absurd hij hac
      · omega
    · rcases j with _ | _ | _ | j
      · exact absurd hij.symm hab
      · rfl
      · exact absurd hij hbc
      · omega
    · rcases j with _ | _ | _ | j
      · exact absurd hij.symm hac
      · exact absurd hij.symm hbc
      · rfl
      · omega
    · omega
  have h3 : Nat.card (Fin 3) ≤ Nat.card α :=
    @Nat.card_le_card_of_injective (Fin 3) α hfin _ hinj
  simp at h3
  omega

/-- A graph `(Γ, R)` has a segment decomposition if and only if it has a weak segment
decomposition and admissible edge coverage. -/
theorem hasSegmentDecomposition_iff_weak_and_covered (Γ : SerreGraph) (R : Set Γ.V) :
    HasSegmentDecomposition Γ R ↔
      HasWeakSegmentDecomposition Γ R ∧ HasAdmissibleEdgeCoverage Γ R := by
  constructor
  · rintro ⟨D⟩
    refine ⟨fun x y hadj ↦ ?_, fun q ↦ ?_⟩
    · by_contra hpair
      let C := (totalOverlapGraph Γ R).connectedComponentMk x
      obtain ⟨S, _, hv, _⟩ := D.complete (.inl C)
      have hxC : x ∈ C := rfl
      have hyC : y ∈ C := SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
      have hx1 : x.1 ∈ S.verts ∧ x.1 ∈ R :=
        ⟨hv ▸ mem_segmentVerts_inl.mpr ⟨x, hxC, Path.start_mem_vertices Γ x.2.2.1⟩, x.2.2.2.1⟩
      have hx2 : x.2.1 ∈ S.verts ∧ x.2.1 ∈ R :=
        ⟨hv ▸ mem_segmentVerts_inl.mpr ⟨x, hxC, Path.end_mem_vertices Γ x.2.2.1⟩, x.2.2.2.2.1⟩
      have hy1 : y.1 ∈ S.verts ∧ y.1 ∈ R :=
        ⟨hv ▸ mem_segmentVerts_inl.mpr ⟨y, hyC, Path.start_mem_vertices Γ y.2.2.1⟩, y.2.2.2.1⟩
      have hy2 : y.2.1 ∈ S.verts ∧ y.2.1 ∈ R :=
        ⟨hv ▸ mem_segmentVerts_inl.mpr ⟨y, hyC, Path.end_mem_vertices Γ y.2.2.1⟩, y.2.2.2.2.1⟩
      have hcard : Nat.card {u : Γ.V // u ∈ S.verts ∧ u ∈ R} ≤ 2 := by
        rw [S.card_ramifiedVerts]
        rcases S.ramifiedCount_mem with h1 | h2 <;> omega
      have hpos : 0 < Nat.card {u : Γ.V // u ∈ S.verts ∧ u ∈ R} := by
        rw [S.card_ramifiedVerts]
        rcases S.ramifiedCount_mem with h1 | h2 <;> omega
      have hxne : (⟨x.1, hx1⟩ : {u : Γ.V // u ∈ S.verts ∧ u ∈ R}) ≠ ⟨x.2.1, hx2⟩ :=
        fun h ↦ x.2.2.2.2.2.1 (congrArg Subtype.val h)
      rcases x with ⟨xa, xb, px⟩
      rcases y with ⟨ya, yb, py⟩
      dsimp only at hx1 hx2 hy1 hy2 hxne hpair
      by_cases hy1_in : ya = xa ∨ ya = xb
      · have hy2_not : yb ≠ xa ∧ yb ≠ xb := by
          refine ⟨fun h ↦ hpair ?_, fun h ↦ hpair ?_⟩
          · rcases hy1_in with h1 | h1
            · exact absurd (h1.trans h.symm) py.2.2.2.1
            · rw [h1, h, Sym2.eq_swap]
          · rcases hy1_in with h1 | h1
            · rw [h1, h]
            · exact absurd (h1.trans h.symm) py.2.2.2.1
        exact not_card_le_two_of_three_distinct hcard hpos hxne
          (a := ⟨xa, hx1⟩) (b := ⟨xb, hx2⟩) (c := ⟨yb, hy2⟩)
          (fun h ↦ hy2_not.1 (congrArg Subtype.val h).symm)
          (fun h ↦ hy2_not.2 (congrArg Subtype.val h).symm)
      · push Not at hy1_in
        exact not_card_le_two_of_three_distinct hcard hpos hxne
          (a := ⟨xa, hx1⟩) (b := ⟨xb, hx2⟩) (c := ⟨ya, hy1⟩)
          (fun h ↦ hy1_in.1 (congrArg Subtype.val h).symm)
          (fun h ↦ hy1_in.2 (congrArg Subtype.val h).symm)
    · obtain ⟨S, hS, hqS⟩ := D.edge_covered q
      obtain ⟨s, _, he⟩ := D.all_isSegment S hS
      rw [he] at hqS
      rcases s with C | ⟨v, C⟩
      · obtain ⟨x, _, hqx⟩ := mem_segmentEdges_inl.mp hqS
        exact Or.inl ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, hqx⟩
      · obtain ⟨p, _, hqp⟩ := mem_segmentEdges_inr.mp hqS
        exact Or.inr ⟨v, p.1, p.2, hqp⟩
  · rintro ⟨hweak, hcov⟩
    refine ⟨⟨Set.range (Segment.ofId Γ R hweak), ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro S ⟨s, rfl⟩
      exact Segment.ofId_isSegment Γ R hweak s
    · intro s
      exact ⟨Segment.ofId Γ R hweak s, ⟨s, rfl⟩, rfl, rfl⟩
    · rintro S₁ ⟨s₁, rfl⟩ S₂ ⟨s₂, rfl⟩ hne
      exact segmentEdges_disjoint_of_ne (fun h ↦ hne (congrArg _ h))
    · rintro S₁ ⟨s₁, rfl⟩ S₂ ⟨s₂, rfl⟩ hne
      exact segmentVerts_inter_subset_ramified hweak (fun h ↦ hne (congrArg _ h))
    · intro q
      rcases hcov q with ⟨v, v', p, hp, hqp⟩ | ⟨v, p, hp, hqp⟩
      · let x : TotalOpenAdmissiblePath Γ R := ⟨v, v', ⟨p, hp⟩⟩
        refine ⟨Segment.ofId Γ R hweak (.inl ((totalOverlapGraph Γ R).connectedComponentMk x)),
          ⟨_, rfl⟩, ?_⟩
        exact mem_segmentEdges_inl.mpr ⟨x, rfl, hqp⟩
      · let p' : ClosedAdmissiblePath Γ R v := ⟨p, hp⟩
        refine ⟨Segment.ofId Γ R hweak
          (.inr ⟨v, (closedOverlapGraph Γ R v).connectedComponentMk p'⟩), ⟨_, rfl⟩, ?_⟩
        exact mem_segmentEdges_inr.mpr ⟨p', rfl, hqp⟩

/-- Under admissible edge coverage, every undirected edge belongs to a unique segment index. -/
theorem exists_unique_segmentId_of_edge {Γ : SerreGraph} {R : Set Γ.V}
    (hcov : HasAdmissibleEdgeCoverage Γ R) (q : Γ.Edge) :
    ∃! s : SegmentId Γ R, q ∈ segmentEdges Γ R s := by
  have hex : ∃ s : SegmentId Γ R, q ∈ segmentEdges Γ R s := by
    rcases hcov q with ⟨v, v', p, hp, hqp⟩ | ⟨v, p, hp, hqp⟩
    · let x : TotalOpenAdmissiblePath Γ R := ⟨v, v', ⟨p, hp⟩⟩
      exact ⟨.inl ((totalOverlapGraph Γ R).connectedComponentMk x),
        mem_segmentEdges_inl.mpr ⟨x, rfl, hqp⟩⟩
    · let p' : ClosedAdmissiblePath Γ R v := ⟨p, hp⟩
      exact ⟨.inr ⟨v, (closedOverlapGraph Γ R v).connectedComponentMk p'⟩,
        mem_segmentEdges_inr.mpr ⟨p', rfl, hqp⟩⟩
  obtain ⟨s, hs⟩ := hex
  refine ⟨s, hs, fun s' hs' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (segmentEdges_disjoint_of_ne hne) hs' hs

/-- A valid edge colouring produced by the Segmental Algorithm (SeAl):
1. Open admissible paths between distinct unordered pairs of ramified vertices receive disjoint
   sets of colours; within the same pair `(v, v')`, paths in the same connected component of
   `pairOverlapGraph Γ R v v'` receive the same colour while distinct components receive disjoint
   colour sets.
2. Closed admissible paths at distinct ramified vertices receive disjoint colour sets; at the same
   ramified vertex `v`, paths in the same connected component of `closedOverlapGraph Γ R v` receive
   the same colour while distinct components receive disjoint colour sets.
3. Open admissible paths and closed admissible paths receive disjoint colour sets.
4. Every undirected edge lies on at least one open or closed admissible path. -/
def IsSealColoring (Γ : SerreGraph) (R : Set Γ.V) {ι : Type*} (c : Γ.Edge → ι) : Prop :=
  (∀ x y : TotalOpenAdmissiblePath Γ R, s(x.1, x.2.1) ≠ s(y.1, y.2.1) →
    Disjoint (c '' Path.edgeSet Γ x.2.2.1) (c '' Path.edgeSet Γ y.2.2.1)) ∧
  (∀ v v' : Γ.V, ∀ p q : OpenAdmissiblePath Γ R v v',
    ((pairOverlapGraph Γ R v v').Reachable p q →
      ∀ e₁ ∈ Path.edgeSet Γ p.1, ∀ e₂ ∈ Path.edgeSet Γ q.1, c e₁ = c e₂) ∧
    (¬ (pairOverlapGraph Γ R v v').Reachable p q →
      Disjoint (c '' Path.edgeSet Γ p.1) (c '' Path.edgeSet Γ q.1))) ∧
  (∀ v₁ v₂ : Γ.V, ∀ p₁ : ClosedAdmissiblePath Γ R v₁, ∀ p₂ : ClosedAdmissiblePath Γ R v₂,
    v₁ ≠ v₂ → Disjoint (c '' Path.edgeSet Γ p₁.1) (c '' Path.edgeSet Γ p₂.1)) ∧
  (∀ v : Γ.V, ∀ p q : ClosedAdmissiblePath Γ R v,
    ((closedOverlapGraph Γ R v).Reachable p q →
      ∀ e₁ ∈ Path.edgeSet Γ p.1, ∀ e₂ ∈ Path.edgeSet Γ q.1, c e₁ = c e₂) ∧
    (¬ (closedOverlapGraph Γ R v).Reachable p q →
      Disjoint (c '' Path.edgeSet Γ p.1) (c '' Path.edgeSet Γ q.1))) ∧
  (∀ x : TotalOpenAdmissiblePath Γ R, ∀ v : Γ.V, ∀ p : ClosedAdmissiblePath Γ R v,
    Disjoint (c '' Path.edgeSet Γ x.2.2.1) (c '' Path.edgeSet Γ p.1)) ∧
  HasAdmissibleEdgeCoverage Γ R

/-- A graph `(Γ, R)` is SeAl-segmentable if there exists a valid SeAl edge colouring. -/
def IsSealSegmentable (Γ : SerreGraph) (R : Set Γ.V) : Prop :=
  ∃ c : Γ.Edge → SegmentId Γ R, IsSealColoring Γ R c

private theorem sealSegmentable_of_weak_and_covered {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R) (hcov : HasAdmissibleEdgeCoverage Γ R) :
    IsSealSegmentable Γ R := by
  classical
  let col : Γ.Edge → SegmentId Γ R := fun q ↦ (exists_unique_segmentId_of_edge hcov q).choose
  have hcol_spec : ∀ q s, col q = s ↔ q ∈ segmentEdges Γ R s := by
    intro q s
    have hmem : q ∈ segmentEdges Γ R (col q) :=
      (exists_unique_segmentId_of_edge hcov q).choose_spec.1
    exact ⟨fun h ↦ h ▸ hmem, fun hs ↦
      (exists_unique_segmentId_of_edge hcov q).choose_spec.2 s hs ▸ rfl⟩
  have hopen_val : ∀ (x : TotalOpenAdmissiblePath Γ R) (e : Γ.Edge),
      e ∈ Path.edgeSet Γ x.2.2.1 →
      col e = .inl ((totalOverlapGraph Γ R).connectedComponentMk x) :=
    fun x e he ↦ (hcol_spec e _).mpr (mem_segmentEdges_inl.mpr ⟨x, rfl, he⟩)
  have hclosed_val : ∀ (v : Γ.V) (p : ClosedAdmissiblePath Γ R v) (e : Γ.Edge),
      e ∈ Path.edgeSet Γ p.1 →
      col e = .inr ⟨v, (closedOverlapGraph Γ R v).connectedComponentMk p⟩ :=
    fun v p e he ↦ (hcol_spec e _).mpr (mem_segmentEdges_inr.mpr ⟨p, rfl, he⟩)
  refine ⟨col, ?_, ?_, ?_, ?_, ?_, hcov⟩
  · intro x y hpair
    rw [Set.disjoint_left]
    rintro s ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, hs2⟩
    have hceq : (totalOverlapGraph Γ R).connectedComponentMk x =
        (totalOverlapGraph Γ R).connectedComponentMk y :=
      Sum.inl.inj ((hopen_val x e₁ he₁).symm.trans (hs2.symm.trans (hopen_val y e₂ he₂)))
    exact hpair (endpoints_eq_of_totalOverlapGraph_reachable hweak
      (SimpleGraph.ConnectedComponent.exact hceq))
  · intro v v' p q
    refine ⟨fun hreach e₁ he₁ e₂ he₂ ↦ ?_, fun hnot ↦ ?_⟩
    · rw [hopen_val ⟨v, v', p⟩ e₁ he₁, hopen_val ⟨v, v', q⟩ e₂ he₂,
        SimpleGraph.ConnectedComponent.sound (totalOverlapGraph_reachable_of_pairReachable hreach)]
    · rw [Set.disjoint_left]
      rintro s ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, hs2⟩
      have hceq : (totalOverlapGraph Γ R).connectedComponentMk ⟨v, v', p⟩ =
          (totalOverlapGraph Γ R).connectedComponentMk ⟨v, v', q⟩ :=
        Sum.inl.inj ((hopen_val ⟨v, v', p⟩ e₁ he₁).symm.trans
          (hs2.symm.trans (hopen_val ⟨v, v', q⟩ e₂ he₂)))
      exact hnot (pairReachable_of_totalReachable hweak
        (SimpleGraph.ConnectedComponent.exact hceq))
  · intro v₁ v₂ p₁ p₂ hne
    rw [Set.disjoint_left]
    rintro s ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, hs2⟩
    have hinj : (⟨v₁, (closedOverlapGraph Γ R v₁).connectedComponentMk p₁⟩ :
        Σ v : Γ.V, (closedOverlapGraph Γ R v).ConnectedComponent) =
        ⟨v₂, (closedOverlapGraph Γ R v₂).connectedComponentMk p₂⟩ :=
      Sum.inr.inj ((hclosed_val v₁ p₁ e₁ he₁).symm.trans
        (hs2.symm.trans (hclosed_val v₂ p₂ e₂ he₂)))
    exact hne (congrArg Sigma.fst hinj)
  · intro v p q
    refine ⟨fun hreach e₁ he₁ e₂ he₂ ↦ ?_, fun hnot ↦ ?_⟩
    · rw [hclosed_val v p e₁ he₁, hclosed_val v q e₂ he₂,
        SimpleGraph.ConnectedComponent.sound hreach]
    · rw [Set.disjoint_left]
      rintro s ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, hs2⟩
      have hsig : (⟨v, (closedOverlapGraph Γ R v).connectedComponentMk p⟩ :
          Σ w : Γ.V, (closedOverlapGraph Γ R w).ConnectedComponent) =
          ⟨v, (closedOverlapGraph Γ R v).connectedComponentMk q⟩ :=
        Sum.inr.inj ((hclosed_val v p e₁ he₁).symm.trans
          (hs2.symm.trans (hclosed_val v q e₂ he₂)))
      exact hnot (SimpleGraph.ConnectedComponent.exact (eq_of_heq (Sigma.ext_iff.mp hsig).2))
  · intro x v p
    rw [Set.disjoint_left]
    rintro s ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, hs2⟩
    have hfalse : (Sum.inl ((totalOverlapGraph Γ R).connectedComponentMk x) : SegmentId Γ R) =
        Sum.inr ⟨v, (closedOverlapGraph Γ R v).connectedComponentMk p⟩ :=
      (hopen_val x e₁ he₁).symm.trans (hs2.symm.trans (hclosed_val v p e₂ he₂))
    cases hfalse

/-- A graph `(Γ, R)` has a segment decomposition if and only if it is SeAl-segmentable. -/
theorem hasSegmentDecomposition_iff_isSealSegmentable (Γ : SerreGraph) (R : Set Γ.V) :
    HasSegmentDecomposition Γ R ↔ IsSealSegmentable Γ R := by
  rw [hasSegmentDecomposition_iff_weak_and_covered]
  refine ⟨fun ⟨hweak, hcov⟩ ↦ sealSegmentable_of_weak_and_covered hweak hcov,
    fun ⟨c, h1, _, _, _, _, hcov⟩ ↦ ⟨fun x y hadj ↦ ?_, hcov⟩⟩
  by_contra hpair
  rw [totalOverlapGraph_adj, Set.not_disjoint_iff] at hadj
  obtain ⟨q, hqx, hqy⟩ := hadj.2
  exact Set.disjoint_left.mp (h1 x y hpair) ⟨q, hqx, rfl⟩ ⟨q, hqy, rfl⟩

/-- Any valid SeAl colouring in an arbitrary colour type yields SeAl segmentability. -/
theorem isSealSegmentable_of_coloring {Γ : SerreGraph} {R : Set Γ.V} {ι : Type*}
    (c : Γ.Edge → ι) (hc : IsSealColoring Γ R c) : IsSealSegmentable Γ R := by
  rcases hc with ⟨h1, _, _, _, _, hcov⟩
  refine sealSegmentable_of_weak_and_covered (fun x y hadj ↦ ?_) hcov
  by_contra hpair
  rw [totalOverlapGraph_adj, Set.not_disjoint_iff] at hadj
  obtain ⟨q, hqx, hqy⟩ := hadj.2
  exact Set.disjoint_left.mp (h1 x y hpair) ⟨q, hqx, rfl⟩ ⟨q, hqy, rfl⟩

/-- The simple graph on ramified vertices `R` where two distinct vertices are adjacent if and only
if there is an open admissible path between them. -/
def ramifiedAdjacencyGraph (Γ : SerreGraph) (R : Set Γ.V) : SimpleGraph R where
  Adj u v := u ≠ v ∧ AreAdjacentRamified Γ R u.1 v.1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, areAdjacentRamified_symm h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private theorem internalVertices_toPath_comp_eq (Γ : SerreGraph) {a b c : Γ.V}
    (e : Quiver.Hom a b) (p : Γ.Path b c) :
    Path.internalVertices Γ (e.toPath.comp p) = (Path.vertices Γ p).dropLast := by
  cases p with
  | nil => simp [Quiver.Hom.toPath]
  | @cons y c p' f =>
    rw [Quiver.Path.comp_cons, Path.internalVertices_cons, Path.vertices_toPath_comp,
      List.tail_cons, Path.vertices_cons, List.dropLast_concat]

private theorem ramifiedAdjacencyGraph_reachable_of_simple_path {Γ : SerreGraph} {R : Set Γ.V} :
    ∀ (n : ℕ) {a b : Γ.V} (ha : a ∈ R) (hb : b ∈ R) (q : Γ.Path a b),
      (Path.vertices Γ q).Nodup → q.length ≤ n →
      (ramifiedAdjacencyGraph Γ R).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb q _ hlen
    have hab : a = b := q.eq_of_length_zero (Nat.le_zero.mp hlen)
    subst hab
    rfl
  | succ n ih =>
    intro a b ha hb q hq_nd hlen
    by_cases hab : a = b
    · subst hab
      rfl
    · have hq_pos : 0 < q.length := by
        by_contra h0
        exact hab (q.eq_of_length_zero (Nat.eq_zero_of_not_pos h0))
      obtain ⟨x, e, q', hq_eq⟩ := Path.exists_toPath_comp_of_pos Γ q hq_pos
      obtain ⟨w, q₁', q₂', hwR, hq'_eq, hmin⟩ := Path.exists_first_mem_vertices Γ q' R
        ⟨b, Path.end_mem_vertices Γ q', hb⟩
      have haw : a ≠ w := by
        intro haw_eq
        rw [hq_eq, Path.vertices_toPath_comp, hq'_eq, Path.vertices_comp, haw_eq] at hq_nd
        exact (List.nodup_cons.mp hq_nd).1
          (List.mem_append_left _ (Path.end_mem_vertices Γ q₁'))
      have hq₁_nd : (Path.vertices Γ (e.toPath.comp q₁')).Nodup := by
        rw [hq_eq, hq'_eq, ← Quiver.Path.comp_assoc] at hq_nd
        exact hq_nd.sublist (Path.vertices_sublist_comp_left Γ (e.toPath.comp q₁') q₂')
      have hq₁_int : ∀ z ∈ Path.internalVertices Γ (e.toPath.comp q₁'), z ∉ R := by
        intro z hz
        rw [internalVertices_toPath_comp_eq] at hz
        exact hmin z hz
      have hadj : (ramifiedAdjacencyGraph Γ R).Adj ⟨a, ha⟩ ⟨w, hwR⟩ :=
        ⟨fun h ↦ haw (congrArg Subtype.val h), ⟨e.toPath.comp q₁', ha, hwR, haw, hq₁_nd, hq₁_int⟩⟩
      have hq₂_nd : (Path.vertices Γ q₂').Nodup := by
        rw [hq_eq, hq'_eq, ← Quiver.Path.comp_assoc] at hq_nd
        exact hq_nd.sublist (Path.vertices_sublist_comp_right Γ (e.toPath.comp q₁') q₂')
      have hq₂_len : q₂'.length ≤ n := by
        have hlen' : q.length = 1 + q₁'.length + q₂'.length := by
          rw [hq_eq, hq'_eq, Quiver.Path.length_comp, Quiver.Path.length_comp]
          simp [Quiver.Hom.toPath, Nat.add_assoc]
        omega
      exact hadj.reachable.trans (ih hwR hb q₂' hq₂_nd hq₂_len)

/-- In a connected graph `(Γ, R)` with `R` nonempty, the ramified adjacency graph is connected. -/
theorem ramifiedAdjacencyGraph_connected {Γ : SerreGraph} {R : Set Γ.V}
    (hΓ : Γ.Connected) (hR : R.Nonempty) : (ramifiedAdjacencyGraph Γ R).Connected := by
  obtain ⟨r₀, hr₀⟩ := hR
  exact {
    preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      obtain ⟨p⟩ := (SerreGraph.preconnected_iff Γ).mp ((SerreGraph.connected_iff Γ).mp hΓ).2 a b
      obtain ⟨q, hq_nd, _, _⟩ := Path.exists_simple_subpath Γ p
      exact ramifiedAdjacencyGraph_reachable_of_simple_path q.length ha hb q hq_nd (le_refl _)
    nonempty := ⟨⟨r₀, hr₀⟩⟩ }

/-- A connected graph with a segment decomposition and `l` ramified vertices has at least
`l - 1` segments. -/
theorem card_segments_ge_ramified_sub_one (Γ : SerreGraph) [Finite Γ.Edge] (R : Set Γ.V)
    (hΓ : Γ.Connected) (hseg : HasSegmentDecomposition Γ R) :
    Nat.card R - 1 ≤ Nat.card (SegmentId Γ R) := by
  by_cases hR : R.Nonempty
  · have hconn : (ramifiedAdjacencyGraph Γ R).Connected := ramifiedAdjacencyGraph_connected hΓ hR
    have hvert : Nat.card R ≤ Nat.card (ramifiedAdjacencyGraph Γ R).edgeSet + 1 :=
      hconn.card_vert_le_card_edgeSet_add_one
    obtain ⟨hweak, _⟩ := (hasSegmentDecomposition_iff_weak_and_covered Γ R).mp hseg
    have hinj : Function.Injective (fun e : (ramifiedAdjacencyGraph Γ R).edgeSet ↦ by
        classical
        let u := Quot.out e.1
        have hadj : (ramifiedAdjacencyGraph Γ R).Adj u.1 u.2 := by
          have hmem : e.1 ∈ (ramifiedAdjacencyGraph Γ R).edgeSet := e.2
          have hout : (Quot.mk (Sym2.Rel R) u : Sym2 R) = e.1 := Quot.out_eq e.1
          change (ramifiedAdjacencyGraph Γ R).Adj u.1 u.2
          rw [← hout] at hmem
          exact hmem
        exact (Sum.inl ((totalOverlapGraph Γ R).connectedComponentMk
          ⟨u.1.1, u.2.1, ⟨hadj.2.choose, hadj.2.choose_spec⟩⟩) : SegmentId Γ R)) := by
      classical
      intro e₁ e₂ heq
      let u₁ := Quot.out e₁.1
      let u₂ := Quot.out e₂.1
      have hadj₁ : (ramifiedAdjacencyGraph Γ R).Adj u₁.1 u₁.2 := by
        have hmem : e₁.1 ∈ (ramifiedAdjacencyGraph Γ R).edgeSet := e₁.2
        have hout : (Quot.mk (Sym2.Rel R) u₁ : Sym2 R) = e₁.1 := Quot.out_eq e₁.1
        change (ramifiedAdjacencyGraph Γ R).Adj u₁.1 u₁.2
        rw [← hout] at hmem
        exact hmem
      have hadj₂ : (ramifiedAdjacencyGraph Γ R).Adj u₂.1 u₂.2 := by
        have hmem : e₂.1 ∈ (ramifiedAdjacencyGraph Γ R).edgeSet := e₂.2
        have hout : (Quot.mk (Sym2.Rel R) u₂ : Sym2 R) = e₂.1 := Quot.out_eq e₂.1
        change (ramifiedAdjacencyGraph Γ R).Adj u₂.1 u₂.2
        rw [← hout] at hmem
        exact hmem
      have hreach : (totalOverlapGraph Γ R).Reachable
          ⟨u₁.1.1, u₁.2.1, ⟨hadj₁.2.choose, hadj₁.2.choose_spec⟩⟩
          ⟨u₂.1.1, u₂.2.1, ⟨hadj₂.2.choose, hadj₂.2.choose_spec⟩⟩ :=
        SimpleGraph.ConnectedComponent.exact (Sum.inl.inj heq)
      have hsym : s(u₁.1.1, u₁.2.1) = s(u₂.1.1, u₂.2.1) :=
        endpoints_eq_of_totalOverlapGraph_reachable hweak hreach
      have hsym' : (Quot.mk (Sym2.Rel R) u₁ : Sym2 R) = Quot.mk (Sym2.Rel R) u₂ := by
        rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change s(u₁.1, u₁.2) = s(u₂.1, u₂.2)
          rw [Subtype.ext h1, Subtype.ext h2]
        · change s(u₁.1, u₁.2) = s(u₂.1, u₂.2)
          rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
      exact Subtype.ext ((Quot.out_eq e₁.1).symm.trans (hsym'.trans (Quot.out_eq e₂.1)))
    have hfin : Finite (SegmentId Γ R) := segmentId_finite Γ R
    have hedge_le : Nat.card (ramifiedAdjacencyGraph Γ R).edgeSet ≤ Nat.card (SegmentId Γ R) :=
      Nat.card_le_card_of_injective _ hinj
    omega
  · rw [Set.not_nonempty_iff_eq_empty] at hR
    subst hR
    simp

/-- Obstruction characterization for weak segment decompositions: a graph lacks a weak segment
decomposition if and only if some undirected edge lies on open admissible paths between two
distinct unordered pairs of ramified vertices. -/
theorem not_hasWeakSegmentDecomposition_iff (Γ : SerreGraph) (R : Set Γ.V) :
    ¬ HasWeakSegmentDecomposition Γ R ↔
      ∃ (v₁ v₁' v₂ v₂' : Γ.V) (p₁ : Γ.Path v₁ v₁') (p₂ : Γ.Path v₂ v₂'),
        IsOpenAdmissiblePath Γ R v₁ v₁' p₁ ∧ IsOpenAdmissiblePath Γ R v₂ v₂' p₂ ∧
        s(v₁, v₁') ≠ s(v₂, v₂') ∧ ¬ Disjoint (Path.edgeSet Γ p₁) (Path.edgeSet Γ p₂) := by
  rw [hasWeakSegmentDecomposition_iff]
  push Not
  simp only [totalOverlapGraph_adj]
  constructor
  · rintro ⟨⟨v₁, v₁', p₁⟩, ⟨v₂, v₂', p₂⟩, ⟨_, hnd⟩, hpair⟩
    exact ⟨v₁, v₁', v₂, v₂', p₁.1, p₂.1, p₁.2, p₂.2, hpair, hnd⟩
  · rintro ⟨v₁, v₁', v₂, v₂', p₁, p₂, hp₁, hp₂, hpair, hnd⟩
    refine ⟨⟨v₁, v₁', ⟨p₁, hp₁⟩⟩, ⟨v₂, v₂', ⟨p₂, hp₂⟩⟩, ⟨fun heq ↦ hpair ?_, hnd⟩, hpair⟩
    cases heq
    rfl

/-- Under admissible edge coverage, failure of segment decomposition is equivalent to the
existence of an undirected edge shared by open admissible paths between two distinct unordered
pairs of ramified vertices. -/
theorem not_hasSegmentDecomposition_of_covered_iff (Γ : SerreGraph) (R : Set Γ.V)
    (hcov : HasAdmissibleEdgeCoverage Γ R) :
    ¬ HasSegmentDecomposition Γ R ↔
      ∃ (v₁ v₁' v₂ v₂' : Γ.V) (p₁ : Γ.Path v₁ v₁') (p₂ : Γ.Path v₂ v₂'),
        IsOpenAdmissiblePath Γ R v₁ v₁' p₁ ∧ IsOpenAdmissiblePath Γ R v₂ v₂' p₂ ∧
        s(v₁, v₁') ≠ s(v₂, v₂') ∧ ¬ Disjoint (Path.edgeSet Γ p₁) (Path.edgeSet Γ p₂) := by
  rw [hasSegmentDecomposition_iff_weak_and_covered, not_and_or]
  simp only [hcov, not_true_eq_false, or_false]
  exact not_hasWeakSegmentDecomposition_iff Γ R

end SegmentDecompositionAndSeAl

end Papers.arxiv_2508_15677
