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

public import Papers.arxiv_2508_15677.SegmentalForests
public import Papers.arxiv_2508_15677.TowerMatrices

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Spanning Tree Counts via Segment Decompositions

Spanning-tree decomposition and sum-product counting formulas across branched covers of finite
connected graphs admitting a segment decomposition (Sections 5.2 and 5.3 of Debanjana Kundu and
Katharina Mueller, "Understanding ramification of branched `ℤ_p`-covers", `arXiv:2508.15677`):

* Segment subgraphs and general block-partition spanning-tree engine (`segGraph`, `segRamified`,
  `BlockPart`, `BlockPart.spanningTreeCount_eq_sum`, `segBlockPart`).
* Lemma 5.10:
  `card_twoSegmentTreeIndices_eq_card_ramified_sub_one`.
* Observation (`main.tex:2235-2236`): `spanningTree_segment_observation`.
* Definition 5.11 (`main.tex:2205-2210`): `IsAdmissibleSegmentSet`, `IsAdmissibleTreeFamily`,
  `spanningTreeCount_eq_sum_admissible`.
* Theorem 5.23, Definition 5.24, and Claim: `IsAdmissibleAtLevel`,
  `isAdmissibleAtLevel_iff`, `spanningTreeCount_layerGraph_eq_sum_admissible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_15677

open TauCeti
open scoped Graph

/-! ### 1. Segment Subgraph Helpers -/

section SegmentHelpers

/-- Induced subgraph of `Γ` corresponding to segment index `s : SegmentId Γ R`. -/
abbrev segGraph (Γ : SerreGraph) (R : Set Γ.V) (s : SegmentId Γ R) : SerreGraph :=
  inducedSubgraph Γ (segmentVerts Γ R s) (segmentEdges Γ R s)
    mem_segmentVerts_of_mem_segmentEdges

/-- The subset of ramified vertices inside `segGraph Γ R s`. -/
def segRamified (Γ : SerreGraph) (R : Set Γ.V) (s : SegmentId Γ R) : Set (segGraph Γ R s).V :=
  {u | u.1 ∈ R}

/-- Unfolding characterization of `segRamified`. -/
theorem segRamified_def (Γ : SerreGraph) (R : Set Γ.V) (s : SegmentId Γ R) :
    segRamified Γ R s = {u | u.1 ∈ R} := by unfold segRamified; rfl

/-- Membership in `segRamified Γ R s`. -/
@[simp, grind =]
theorem mem_segRamified_iff {Γ : SerreGraph} {R : Set Γ.V} {s : SegmentId Γ R}
    {u : (segGraph Γ R s).V} : u ∈ segRamified Γ R s ↔ u.1 ∈ R := by rw [segRamified_def]; rfl

/-- A segment index is a 2-segment iff it is `Sum.inl C`. -/
theorem segment_isTwoSegment_iff {Γ : SerreGraph} {R : Set Γ.V} (s : SegmentId Γ R) :
    s.isLeft = true ↔ ∃ C, s = .inl C := by
  cases s with
  | inl C => exact ⟨fun _ ↦ ⟨C, rfl⟩, fun _ ↦ rfl⟩
  | inr _ => exact ⟨fun h ↦ by contradiction, fun ⟨_, h⟩ ↦ by cases h⟩

/-- Under a weak segment decomposition, a 2-segment meets `R` in exactly `2` vertices. -/
theorem card_segRamified_inl {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R) (C : (totalOverlapGraph Γ R).ConnectedComponent) :
    Nat.card (segRamified Γ R (.inl C)) = 2 :=
  (Nat.card_congr ⟨fun ⟨⟨u, hu⟩, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, h⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (segment_ramifiedVerts_two hweak C).choose_spec.choose_spec.2.2

/-- A 1-segment meets `R` in exactly `1` vertex. -/
theorem card_segRamified_inr {Γ : SerreGraph} {R : Set Γ.V} {v : Γ.V}
    (C : (closedOverlapGraph Γ R v).ConnectedComponent) :
    Nat.card (segRamified Γ R (.inr ⟨v, C⟩)) = 1 :=
  (Nat.card_congr ⟨fun ⟨⟨u, hu⟩, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, h⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (segment_ramifiedVerts_one C).2

/-- Under a weak segment decomposition, every segment meets `R` in `1` or `2` vertices. -/
theorem card_segment_ramified_eq_one_or_two {Γ : SerreGraph} {R : Set Γ.V}
    (hweak : HasWeakSegmentDecomposition Γ R) (s : SegmentId Γ R) :
    Nat.card {u : Γ.V // u ∈ segmentVerts Γ R s ∧ u ∈ R} = 1 ∨
      Nat.card {u : Γ.V // u ∈ segmentVerts Γ R s ∧ u ∈ R} = 2 := by
  rcases s with C | ⟨_, C⟩
  · exact Or.inr (segment_ramifiedVerts_two hweak C).choose_spec.choose_spec.2.2
  · exact Or.inl (segment_ramifiedVerts_one C).2

end SegmentHelpers

/-! ### 2. General Block-Partition Spanning-Tree Engine -/

section BlockPartition

/-- Map on undirected edges induced by a morphism `φ : Γ.Hom Δ` of Serre graphs. -/
noncomputable def homEdgeMap {Γ Δ : SerreGraph} (φ : Γ.Hom Δ) (q : Γ.Edge) : Δ.Edge :=
  Δ.edge (φ.mapE (Γ.edge_surjective q).choose)

/-- Value of `homEdgeMap φ` on a dart's undirected edge. -/
@[simp]
theorem homEdgeMap_edge {Γ Δ : SerreGraph} (φ : Γ.Hom Δ) (d : Γ.E) :
    homEdgeMap φ (Γ.edge d) = Δ.edge (φ.mapE d) := by
  dsimp only [homEdgeMap]
  rcases (Γ.edge_eq_iff _ d).mp (Γ.edge_surjective (Γ.edge d)).choose_spec with h | h
  · rw [h]
  · rw [h, φ.map_rev, Δ.edge_rev]

private theorem homEdgeMap_injective {Γ Δ : SerreGraph} (φ : Γ.Hom Δ)
    (hE : Function.Injective φ.mapE) : Function.Injective (homEdgeMap φ) := fun q₁ q₂ h ↦ by
  obtain ⟨a, rfl⟩ := Γ.edge_surjective q₁; obtain ⟨b, rfl⟩ := Γ.edge_surjective q₂
  rw [homEdgeMap_edge, homEdgeMap_edge, Δ.edge_eq_iff, ← φ.map_rev] at h
  exact (Γ.edge_eq_iff a b).mpr (h.imp (hE ·) (hE ·))

private theorem homEdgeMap_isLink_iff {Γ Δ : SerreGraph} (φ : Γ.Hom Δ)
    (hV : Function.Injective φ.mapV) (q : Γ.Edge) (x y : Γ.V) :
    Δ.toGraph.IsLink (homEdgeMap φ q) (φ.mapV x) (φ.mapV y) ↔ Γ.toGraph.IsLink q x y := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective q
  simp only [homEdgeMap_edge, Δ.toGraph_isLink, Γ.toGraph_isLink, Δ.edgeEnds_edge,
    Γ.edgeEnds_edge, φ.map_src, hom_map_tgt, Sym2.eq_iff, hV.eq_iff]

/-- Connectivity is preserved under an isomorphism of Serre graphs. -/
theorem serreGraphIso_connected {Γ Δ : SerreGraph} (e : SerreGraphIso Γ Δ)
    (h : Γ.Connected) : Δ.Connected :=
  e.toHom.connected_of_surjective (fun y ↦ ⟨e.invHom.mapV y, by
    simpa using congrArg (fun f : Δ.Hom Δ ↦ f.mapV y) e.right_inv⟩) h

private def incHom {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V') :
    (inducedSubgraph Γ V' E' hVE).Hom Γ := ⟨Subtype.val, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private noncomputable def incEdge {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V') :
    (inducedSubgraph Γ V' E' hVE).Edge → Γ.Edge := homEdgeMap (incHom hVE)

private theorem incEdge_mem {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V')
    (q : (inducedSubgraph Γ V' E' hVE).Edge) : incEdge hVE q ∈ E' := by
  obtain ⟨e, rfl⟩ := (inducedSubgraph Γ V' E' hVE).edge_surjective q
  rw [incEdge, homEdgeMap_edge]; exact e.2

private noncomputable def incEdgeEquiv {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V') :
    (inducedSubgraph Γ V' E' hVE).Edge ≃ E' :=
  Equiv.ofBijective (fun q ↦ ⟨incEdge hVE q, incEdge_mem hVE q⟩)
    ⟨fun _ _ h ↦ homEdgeMap_injective (incHom hVE) Subtype.val_injective (congrArg Subtype.val h),
     fun ⟨q, hq⟩ ↦ by
      obtain ⟨e, rfl⟩ := Γ.edge_surjective q
      exact ⟨(inducedSubgraph Γ V' E' hVE).edge ⟨e, hq⟩,
        Subtype.ext (homEdgeMap_edge (incHom hVE) ⟨e, hq⟩)⟩⟩

private theorem endpoints_mem_of_isLink {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V')
    {q : Γ.Edge} {x y : Γ.V} (hq : q ∈ E') (hlink : Γ.toGraph.IsLink q x y) :
    x ∈ V' ∧ y ∈ V' := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective q
  rcases Sym2.eq_iff.mp (by simpa [Γ.toGraph_isLink] using hlink :
      s(Γ.src d, Γ.tgt d) = s(x, y)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hVE hq, (hVE hq).symm]

/-- Pulling back an ambient edge set `F : Set Γ.Edge` along the inclusion into
`segGraph Γ R s`. -/
noncomputable def restrictToSegment {Γ : SerreGraph} {R : Set Γ.V} (s : SegmentId Γ R)
    (F : Set Γ.Edge) : Set (segGraph Γ R s).Edge :=
  incEdge mem_segmentVerts_of_mem_segmentEdges ⁻¹' F

/-- Membership of a dart's edge in `restrictToSegment s F`. -/
@[simp, grind =]
theorem mem_restrictToSegment_edge_iff {Γ : SerreGraph} {R : Set Γ.V} {s : SegmentId Γ R}
    {F : Set Γ.Edge} {d : (segGraph Γ R s).E} :
    (segGraph Γ R s).edge d ∈ restrictToSegment s F ↔ Γ.edge d.1 ∈ F := by
  change incEdge mem_segmentVerts_of_mem_segmentEdges ((segGraph Γ R s).edge d) ∈ F ↔ _
  rw [incEdge, homEdgeMap_edge]; rfl

private def pieceSubgraph {Γ : SerreGraph} (V' : Set Γ.V) (E' F : Set Γ.Edge) :
    Graph Γ.V Γ.Edge := ((Γ.toGraph.restrict F).restrict E').induce V'

private theorem pieceSubgraph_le {Γ : SerreGraph} (V' : Set Γ.V) (E' F : Set Γ.Edge) :
    pieceSubgraph V' E' F ≤ Γ.toGraph.restrict F :=
  (Graph.induce_le fun _ _ ↦ by simp).trans Graph.restrict_le

private theorem pieceSubgraph_isLink_iff {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V')
    (F : Set Γ.Edge) (q : Γ.Edge) (x y : Γ.V) :
    (pieceSubgraph V' E' F).IsLink q x y ↔ q ∈ E' ∧ q ∈ F ∧ Γ.toGraph.IsLink q x y := by
  simp only [pieceSubgraph, Graph.induce_isLink, Graph.restrict_isLink]
  exact ⟨fun ⟨h, _, _⟩ ↦ h, fun ⟨hE, hF, hl⟩ ↦ ⟨⟨hE, hF, hl⟩, endpoints_mem_of_isLink hVE hE hl⟩⟩

private theorem pieceSubgraph_edgeSet {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V') (F : Set Γ.Edge) :
    E(pieceSubgraph V' E' F) = E' ∩ F := by
  ext q
  simp only [Graph.edge_mem_iff_exists_isLink, pieceSubgraph_isLink_iff hVE, Set.mem_inter_iff]
  refine ⟨fun ⟨_, _, h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q; exact ⟨Γ.src e, Γ.tgt e, h1, h2, by simp⟩

private noncomputable def inducedRestrictIso {Γ : SerreGraph} {V' : Set Γ.V} {E' : Set Γ.Edge}
    (hVE : ∀ {e : Γ.E}, Γ.edge e ∈ E' → Γ.src e ∈ V' ∧ Γ.tgt e ∈ V') (F : Set Γ.Edge) :
    Graph.Iso ((inducedSubgraph Γ V' E' hVE).toGraph.restrict (incEdge hVE ⁻¹' F))
      (pieceSubgraph V' E' F) where
  vertexEquiv := ⟨fun ⟨u, _⟩ ↦ ⟨u.1, u.2⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨u, hu⟩, by
      rw [Graph.vertexSet_restrict, SerreGraph.vertexSet_toGraph]; trivial⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  edgeEquiv :=
    ⟨fun ⟨q, hq⟩ ↦ ⟨incEdge hVE q, (pieceSubgraph_edgeSet hVE F).symm ▸
        ⟨incEdge_mem hVE q, by simpa [Graph.edgeSet_restrict] using hq⟩⟩,
     fun ⟨q, hq⟩ ↦
       have hq' : q ∈ E' ∧ q ∈ F := (Set.ext_iff.mp (pieceSubgraph_edgeSet hVE F) q).mp hq
       ⟨(incEdgeEquiv hVE).symm ⟨q, hq'.1⟩, by
        have h : incEdge hVE ((incEdgeEquiv hVE).symm ⟨q, hq'.1⟩) = q :=
          congrArg Subtype.val ((incEdgeEquiv hVE).apply_symm_apply ⟨q, hq'.1⟩)
        simpa [Graph.edgeSet_restrict, h] using hq'.2⟩,
     fun ⟨q, _⟩ ↦ Subtype.ext ((incEdgeEquiv hVE).symm_apply_apply q),
     fun ⟨q, hq⟩ ↦ by
       apply Subtype.ext
       exact congrArg (Subtype.val : E' → Γ.Edge) ((incEdgeEquiv hVE).apply_symm_apply
         ⟨q, ((Set.ext_iff.mp (pieceSubgraph_edgeSet hVE F) q).mp hq).1⟩)⟩
  map_isLink_iff := fun ⟨q, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
    rw [pieceSubgraph_isLink_iff hVE]
    change (incEdge hVE q ∈ E' ∧ incEdge hVE q ∈ F ∧ Γ.toGraph.IsLink (incEdge hVE q) x.1 y.1) ↔
      (incEdge hVE q ∈ F ∧ (inducedSubgraph Γ V' E' hVE).toGraph.IsLink q x y)
    rw [and_iff_right (incEdge_mem hVE q)]
    exact and_congr_right fun _ ↦ homEdgeMap_isLink_iff (incHom hVE) Subtype.val_injective q x y

private theorem walk_first_mem {α β : Type*} {G : Graph α β} {a b : α}
    (w : G.Walk a b) (R : Set α) (hb : b ∈ R) :
    ∃ (r' : α) (w₁ : G.Walk a r') (w₂ : G.Walk r' b),
      r' ∈ R ∧ w = w₁.append w₂ ∧ ∀ z ∈ w₁.support.dropLast, z ∉ R := by
  induction w with
  | nil => exact ⟨_, .nil, .nil, hb, by simp, by simp⟩
  | @cons a _ _ e he w' ih =>
    by_cases ha : a ∈ R
    · exact ⟨a, .nil, .cons e he w', ha, by simp, by simp⟩
    · obtain ⟨r', w₁, w₂, hr', rfl, havoid⟩ := ih hb
      refine ⟨r', .cons e he w₁, w₂, hr', by simp, fun z hz ↦ ?_⟩
      rw [Graph.Walk.support_cons, List.dropLast_cons_of_ne_nil w₁.support_ne_nil,
        List.mem_cons] at hz
      exact hz.elim (· ▸ ha) (havoid z)

private theorem serreGraph_finite_E_of_finite_edge (Γ : SerreGraph) [Finite Γ.Edge] :
    Finite Γ.E := Set.finite_univ_iff.mp (by
  rw [show (Set.univ : Set Γ.E) = ⋃ q : Γ.Edge, {e | Γ.edge e = q} by ext e; simp]
  exact Set.finite_iUnion fun q ↦ by
    obtain ⟨e₀, rfl⟩ := Γ.edge_surjective q
    exact ((Set.finite_singleton e₀).insert (Γ.rev e₀)).subset fun e he ↦
      (Γ.edge_eq_iff e e₀).mp he |>.symm)

/-- A partition of the edges of `Γ` into connected subgraphs (`blocks`) that meet only at vertices
of `R`, such that each block contains `1` or `2` vertices of `R` and the blocks cover `Γ.V \ R`. -/
structure BlockPart (Γ : SerreGraph) (R : Set Γ.V) (ι : Type*) where
  /-- Vertex set of each block. -/
  V : ι → Set Γ.V
  /-- Edge set of each block. -/
  E : ι → Set Γ.Edge
  /-- Endpoints of every block edge lie in that block's vertex set. -/
  hVE : ∀ i {e : Γ.E}, Γ.edge e ∈ E i → Γ.src e ∈ V i ∧ Γ.tgt e ∈ V i
  /-- Block edge sets are pairwise disjoint. -/
  hE_disj : Pairwise fun i j ↦ Disjoint (E i) (E j)
  /-- Block edge sets cover all edges of `Γ`. -/
  hE_cover : ∀ q : Γ.Edge, ∃ i, q ∈ E i
  /-- Every unramified vertex belongs to at least one block. -/
  hV_cover_unram : ∀ u : Γ.V, u ∉ R → ∃ i, u ∈ V i
  /-- Distinct blocks intersect only inside `R`. -/
  hV_inter : ∀ ⦃i j⦄, i ≠ j → V i ∩ V j ⊆ R
  /-- Each block subgraph is connected. -/
  hconn : ∀ i, (inducedSubgraph Γ (V i) (E i) (hVE i)).Connected
  /-- Each block meets `R` in `1` or `2` vertices. -/
  hcard : ∀ i, Nat.card {u : Γ.V // u ∈ V i ∧ u ∈ R} = 1 ∨
    Nat.card {u : Γ.V // u ∈ V i ∧ u ∈ R} = 2

namespace BlockPart

variable {Γ : SerreGraph} {R : Set Γ.V} {ι : Type*}

/-- The `i`-th block subgraph of a `BlockPart`. -/
abbrev block (P : BlockPart Γ R ι) (i : ι) : SerreGraph :=
  inducedSubgraph Γ (P.V i) (P.E i) (P.hVE i)

/-- The ramified vertex set inside `P.block i`. -/
def blockRam (P : BlockPart Γ R ι) (i : ι) : Set (P.block i).V := {u | u.1 ∈ R}

/-- Unfolding characterization of `BlockPart.blockRam`. -/
theorem blockRam_def (P : BlockPart Γ R ι) (i : ι) :
    P.blockRam i = {u | u.1 ∈ R} := by rfl

/-- Membership in `P.blockRam i`. -/
@[simp, grind =]
theorem mem_blockRam_iff (P : BlockPart Γ R ι) (i : ι) {u : (P.block i).V} :
    u ∈ P.blockRam i ↔ u.1 ∈ R := by rfl

/-- Predicate asserting that block `i` meets `R` in `2` vertices. -/
def isTwo (P : BlockPart Γ R ι) (i : ι) : Prop :=
  Nat.card {u : Γ.V // u ∈ P.V i ∧ u ∈ R} = 2

/-- Unfolding characterization of `BlockPart.isTwo`. -/
theorem isTwo_def (P : BlockPart Γ R ι) (i : ι) :
    P.isTwo i ↔ Nat.card {u : Γ.V // u ∈ P.V i ∧ u ∈ R} = 2 := by rfl

private noncomputable def restrict (P : BlockPart Γ R ι) (F : Set Γ.Edge) (i : ι) :
    Set (P.block i).Edge := incEdge (P.hVE i) ⁻¹' F

private noncomputable def twoTreeSet (P : BlockPart Γ R ι) (T : Set Γ.Edge) : Set ι :=
  {i | P.isTwo i ∧ P.restrict T i ∈ (P.block i).toGraph.spanningTreeSets}

/-- Cardinality of `P.blockRam i`. -/
theorem card_blockRam (P : BlockPart Γ R ι) (i : ι) :
    Nat.card (P.blockRam i) = Nat.card {u : Γ.V // u ∈ P.V i ∧ u ∈ R} :=
  Nat.card_congr ⟨fun ⟨⟨u, hu⟩, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, h⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- A block with `P.isTwo i` has two distinct ramified vertices whose pair equals `P.blockRam i`. -/
theorem exists_pair_ram_of_isTwo (P : BlockPart Γ R ι) {i : ι}
    (h : P.isTwo i) :
    ∃ r₁ r₂ : (P.block i).V, r₁ ≠ r₂ ∧ P.blockRam i = {r₁, r₂} ∧ P.V i ∩ R = {r₁.1, r₂.1} := by
  obtain ⟨a, b, hne, hr⟩ := Set.ncard_eq_two.mp (show (P.V i ∩ R).ncard = 2 by
    rwa [← Nat.card_coe_set_eq])
  have ha := (Set.ext_iff.mp hr a).mpr (Or.inl rfl)
  have hb := (Set.ext_iff.mp hr b).mpr (Or.inr rfl)
  refine ⟨⟨a, ha.1⟩, ⟨b, hb.1⟩, fun h ↦ hne (congrArg Subtype.val h), ?_, hr⟩
  ext u; have h' := Set.ext_iff.mp hr u.1
  simp only [blockRam, Set.mem_ofPred_eq]
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at h'
  exact ⟨fun huR ↦ (h'.mp ⟨u.2, huR⟩).imp Subtype.ext Subtype.ext,
    fun hx ↦ hx.elim (· ▸ ha.2) (· ▸ hb.2)⟩

private noncomputable def edgeEquiv (P : BlockPart Γ R ι) :
    Set Γ.Edge ≃ ∀ i : ι, Set (P.block i).Edge where
  toFun F i := P.restrict F i
  invFun f := ⋃ i : ι, incEdge (P.hVE i) '' (f i)
  left_inv F := by
    ext q; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨_, _, hq', heq⟩ ↦ heq ▸ hq', fun hqF ↦ ?_⟩
    obtain ⟨i, hqi⟩ := P.hE_cover q
    have hs : incEdge (P.hVE i) ((incEdgeEquiv (P.hVE i)).symm ⟨q, hqi⟩) = q :=
      congrArg Subtype.val ((incEdgeEquiv (P.hVE i)).apply_symm_apply ⟨q, hqi⟩)
    exact ⟨i, (incEdgeEquiv (P.hVE i)).symm ⟨q, hqi⟩,
      by change incEdge (P.hVE i) _ ∈ F; rwa [hs], hs⟩
  right_inv f := funext fun i ↦ Set.ext fun q ↦ by
    change incEdge (P.hVE i) q ∈ ⋃ j : ι, incEdge (P.hVE j) '' f j ↔ q ∈ f i
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨j, q', hq', heq⟩ ↦ ?_, fun hq ↦ ⟨i, q, hq, rfl⟩⟩
    obtain rfl : j = i := by_contra fun hne ↦ Set.disjoint_left.mp (P.hE_disj hne)
      (incEdge_mem (P.hVE j) q') (heq ▸ incEdge_mem (P.hVE i) q)
    exact (homEdgeMap_injective (incHom (P.hVE j)) Subtype.val_injective heq) ▸ hq'

/-- The contracted multigraph on vertex set `R` whose edges are the 2-blocks `i` joining their
two ramified vertices. -/
def contractedGraph (P : BlockPart Γ R ι) : Graph R ι where
  vertexSet := Set.univ
  edgeSet := {i | P.isTwo i}
  IsLink i r₁ r₂ := P.isTwo i ∧ r₁ ≠ r₂ ∧ r₁.1 ∈ P.V i ∧ r₂.1 ∈ P.V i
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩⟩
  eq_or_eq_of_isLink_of_isLink i a b c d h₁ h₂ := by
    by_contra hnot; push Not at hnot
    exact not_card_le_two_of_three_distinct (le_of_eq h₁.1) (by rw [h₁.1]; omega)
      (a := (⟨a.1, h₁.2.2.1, a.2⟩ : {u : Γ.V // u ∈ P.V i ∧ u ∈ R}))
      (b := ⟨c.1, h₂.2.2.1, c.2⟩) (c := ⟨d.1, h₂.2.2.2, d.2⟩)
      (fun h ↦ hnot.1 (Subtype.ext (Subtype.mk.inj h)))
      (fun h ↦ hnot.2 (Subtype.ext (Subtype.mk.inj h)))
      (fun h ↦ h₂.2.1 (Subtype.ext (Subtype.mk.inj h)))
  edge_mem_iff_exists_isLink i := ⟨fun hi ↦ by
    have _ : Finite {u : Γ.V // u ∈ P.V i ∧ u ∈ R} :=
      Nat.finite_of_card_ne_zero (by rw [hi]; omega)
    obtain ⟨⟨u₁, h1V, h1R⟩, ⟨u₂, h2V, h2R⟩, hne⟩ :=
      Finite.one_lt_card_iff_nontrivial.mp (by rw [hi]; omega)
    exact ⟨⟨u₁, h1R⟩, ⟨u₂, h2R⟩, hi, fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), h1V, h2V⟩,
    fun ⟨_, _, h⟩ ↦ h.1⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Every edge in a spanning tree of `P.contractedGraph` is a 2-block. -/
theorem isTwo_of_mem_contracted_spanningTreeSets (P : BlockPart Γ R ι) {I : Set ι}
    (hI : I ∈ P.contractedGraph.spanningTreeSets) {i : ι} (hi : i ∈ I) : P.isTwo i :=
  (hI.1 hi : P.isTwo i)

/-- Every spanning tree `I` of `P.contractedGraph` has cardinality `|R| - 1`. -/
theorem ncard_eq_card_ram_sub_one_of_mem_contracted (P : BlockPart Γ R ι) [Finite Γ.V] [Finite ι]
    {I : Set ι} (hI : I ∈ P.contractedGraph.spanningTreeSets) :
    I.ncard = Nat.card R - 1 := by
  have _ : Finite V(P.contractedGraph) := Set.finite_univ.to_subtype
  have _ : Finite E(P.contractedGraph) := (Set.toFinite _).to_subtype
  have ht := (Graph.mem_spanningTreeSets_iff_connected_and_ncard.mp hI).2.2
  change I.ncard + 1 = (Set.univ : Set R).ncard at ht
  rw [Set.ncard_univ] at ht; omega

private theorem walk_stay_in_block (P : BlockPart Γ R ι) {F : Set Γ.Edge} {i : ι} {a b : Γ.V}
    (ha : a ∈ P.V i) (w : (Γ.toGraph.restrict F).Walk a b)
    (havoid : ∀ z ∈ w.support.dropLast, z ∉ R) :
    (pieceSubgraph (P.V i) (P.E i) F).Reachable a b := by
  induction w with
  | nil => exact Graph.Reachable.refl ha
  | @cons a x _ e he w' ih =>
    have haR : a ∉ R := havoid a (by
      rw [Graph.Walk.support_cons, List.dropLast_cons_of_ne_nil w'.support_ne_nil]
      exact List.mem_cons_self)
    obtain ⟨j, hej⟩ := P.hE_cover e
    have haxj := endpoints_mem_of_isLink (P.hVE j) hej he.2
    obtain rfl : j = i := by_contra fun hne ↦ haR (P.hV_inter hne ⟨haxj.1, ha⟩)
    exact ((pieceSubgraph_isLink_iff (P.hVE j) F e a x).mpr ⟨hej, he.1, he.2⟩).reachable.trans
      (ih haxj.2 fun z hz ↦ havoid z (by
        rw [Graph.Walk.support_cons, List.dropLast_cons_of_ne_nil w'.support_ne_nil]
        exact List.mem_cons_of_mem _ hz))

private theorem reach_block_iff (P : BlockPart Γ R ι) {F : Set Γ.Edge} {i : ι}
    {u v : (P.block i).V} :
    ((P.block i).toGraph.restrict (P.restrict F i)).Reachable u v ↔
      (pieceSubgraph (P.V i) (P.E i) F).Reachable u.1 v.1 := by
  have hu : u ∈ V((P.block i).toGraph.restrict (incEdge (P.hVE i) ⁻¹' F)) := by
    rw [Graph.vertexSet_restrict, SerreGraph.vertexSet_toGraph]; trivial
  have hv : v ∈ V((P.block i).toGraph.restrict (incEdge (P.hVE i) ⁻¹' F)) := by
    rw [Graph.vertexSet_restrict, SerreGraph.vertexSet_toGraph]; trivial
  simpa only [restrict, inducedRestrictIso, Equiv.coe_fn_mk] using
    ((inducedRestrictIso (P.hVE i) F).reachable_iff ⟨u, hu⟩ ⟨v, hv⟩).symm

private theorem exists_reach_ram_of_spanningTree (P : BlockPart Γ R ι) {T : Set Γ.Edge}
    (hT : T ∈ Γ.toGraph.spanningTreeSets) (hR : R.Nonempty) (i : ι) (u : (P.block i).V) :
    ∃ r ∈ P.blockRam i, ((P.block i).toGraph.restrict (P.restrict T i)).Reachable u r := by
  by_cases huR : u.1 ∈ R
  · exact ⟨u, huR, Graph.Reachable.refl (by simp)⟩
  · obtain ⟨r₀, hr₀⟩ := hR
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp
      (hT.2.isTree.connected.reachable (by simp) (by simp) :
        (Γ.toGraph.restrict T).Reachable u.1 r₀)
    obtain ⟨r', w₁, -, hr'R, -, havoid⟩ := walk_first_mem w R hr₀
    have hpr := P.walk_stay_in_block u.2 w₁ havoid
    exact ⟨⟨r', hpr.right_mem⟩, hr'R, P.reach_block_iff.mpr hpr⟩

private theorem mem_spanningTreeSets_of_reach_pair (P : BlockPart Γ R ι)
    {T : Set Γ.Edge} (hT : T ∈ Γ.toGraph.spanningTreeSets) {i : ι} {r₁ r₂ : (P.block i).V}
    (hpair : P.V i ∩ R = {r₁.1, r₂.1})
    (h12 : ((P.block i).toGraph.restrict (P.restrict T i)).Reachable r₁ r₂) :
    P.restrict T i ∈ (P.block i).toGraph.spanningTreeSets := by
  have hR : R.Nonempty := ⟨r₁.1, ((Set.ext_iff.mp hpair r₁.1).mpr (Or.inl rfl)).2⟩
  have hFor := (inducedRestrictIso (P.hVE i) T).isForest_iff.mp
    (hT.2.isTree.isForest.anti (pieceSubgraph_le (P.V i) (P.E i) T))
  have hto : ∀ u : (P.block i).V,
      ((P.block i).toGraph.restrict (P.restrict T i)).Reachable u r₁ := fun u ↦ by
    obtain ⟨r, hrR, hur⟩ := P.exists_reach_ram_of_spanningTree hT hR i u
    rcases (show r.1 ∈ ({r₁.1, r₂.1} : Set Γ.V) from hpair ▸ ⟨r.2, hrR⟩) with h1 | h2
    · exact (Subtype.ext h1 : r = r₁) ▸ hur
    · exact ((Subtype.ext h2 : r = r₂) ▸ hur).trans h12.symm
  rw [Graph.mem_spanningTreeSets_iff, Graph.isSpanningTree_def, Graph.isTree_def]
  exact ⟨by simp, (P.block i).toGraph.restrict_isSpanningSubgraph _,
    Graph.connected_iff_forall_reachable.mpr ⟨⟨r₁, by simp⟩,
      fun a b _ _ ↦ (hto a).trans (hto b).symm⟩, hFor⟩

private theorem restrict_isSegmentalForest_of_not_twoTree (P : BlockPart Γ R ι)
    {T : Set Γ.Edge} (hT : T ∈ Γ.toGraph.spanningTreeSets) (hR : R.Nonempty) {i : ι}
    (hi : i ∉ P.twoTreeSet T) :
    IsSegmentalForest (P.block i) (P.blockRam i) (P.restrict T i) := by
  have hFor := (inducedRestrictIso (P.hVE i) T).isForest_iff.mp
    (hT.2.isTree.isForest.anti (pieceSubgraph_le (P.V i) (P.E i) T))
  by_cases h2 : P.isTwo i
  · obtain ⟨v₁, v₂, hne, hEq, hpair⟩ := P.exists_pair_ram_of_isTwo h2
    rw [hEq, isSegmentalForest_pair_iff (P.block i) hne]
    refine ⟨hFor, fun hr12 ↦ hi ⟨h2, P.mem_spanningTreeSets_of_reach_pair hT hpair hr12⟩,
      fun u ↦ ?_⟩
    obtain ⟨r, hrR, hur⟩ := P.exists_reach_ram_of_spanningTree hT hR i u
    rw [hEq] at hrR; rcases hrR with rfl | rfl; exacts [Or.inl hur, Or.inr hur]
  · obtain ⟨r₀, hsing⟩ := Set.ncard_eq_one.mp (show (P.V i ∩ R).ncard = 1 by
      rw [← Nat.card_coe_set_eq]; exact (P.hcard i).resolve_right h2)
    have hr₀ := (Set.ext_iff.mp hsing r₀).mpr rfl
    let v₀ : (P.block i).V := ⟨r₀, hr₀.1⟩
    have hEq : P.blockRam i = {v₀} := by
      ext u; have h := Set.ext_iff.mp hsing u.1
      simp only [blockRam, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff] at h
      exact ⟨fun huR ↦ Subtype.ext (h.mp ⟨u.2, huR⟩), fun h' ↦ h' ▸ hr₀.2⟩
    rw [hEq, isSegmentalForest_def]
    refine ⟨hFor, fun u ↦ ?_⟩
    obtain ⟨r, hrR, hur⟩ := P.exists_reach_ram_of_spanningTree hT hR i u
    rw [hEq] at hrR; cases hrR; exact ⟨v₀, ⟨rfl, hur⟩, fun _ h ↦ h.1⟩

private theorem contracted_reachable_of_walk (P : BlockPart Γ R ι) [Finite Γ.V] {T : Set Γ.Edge}
    (hT : T ∈ Γ.toGraph.spanningTreeSets) :
    ∀ n {a b : Γ.V} (ha : a ∈ R) (hb : b ∈ R) (w : (Γ.toGraph.restrict T).Walk a b),
      w.length ≤ n → (P.contractedGraph.restrict (P.twoTreeSet T)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb w hlen
    obtain rfl : a = b := Graph.Walk.eq_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact Graph.Reachable.refl (by rw [Graph.vertexSet_restrict]; trivial)
  | succ n ih =>
    intro a b ha hb w hlen
    cases w with
    | nil => exact Graph.Reachable.refl (by rw [Graph.vertexSet_restrict]; trivial)
    | @cons a x b e he w' =>
      obtain ⟨r', w₁, w₂, hr'R, hEq, havoid⟩ := walk_first_mem w' R hb
      obtain ⟨i, hei⟩ := P.hE_cover e
      have hreach1 : (pieceSubgraph (P.V i) (P.E i) T).Reachable a r' :=
        ((pieceSubgraph_isLink_iff (P.hVE i) T e a x).mpr ⟨hei, he.1, he.2⟩).reachable.trans
          (P.walk_stay_in_block (endpoints_mem_of_isLink (P.hVE i) hei he.2).2 w₁ havoid)
      have hlen₂ : w₂.length ≤ n := by
        have h1 := congrArg Graph.Walk.length hEq
        simp only [Graph.Walk.length_append] at h1; simp only [Graph.Walk.length_cons] at hlen
        omega
      refine (?_ : (P.contractedGraph.restrict (P.twoTreeSet T)).Reachable ⟨a, ha⟩
        ⟨r', hr'R⟩).trans (ih hr'R hb w₂ hlen₂)
      by_cases har : a = r'
      · subst har; exact Graph.Reachable.refl (by rw [Graph.vertexSet_restrict]; trivial)
      · have h2 : P.isTwo i := (P.hcard i).resolve_left fun h1 ↦ by
          obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (show (P.V i ∩ R).ncard = 1 by
            rwa [← Nat.card_coe_set_eq])
          exact har (((Set.ext_iff.mp hz a).mp ⟨hreach1.left_mem, ha⟩).trans
            ((Set.ext_iff.mp hz r').mp ⟨hreach1.right_mem, hr'R⟩).symm)
        have hnc : (P.V i ∩ R).ncard = 2 := by rwa [← Nat.card_coe_set_eq]
        have hpair' : P.V i ∩ R = {a, r'} := (Set.eq_of_subset_of_ncard_le
          (fun z (hz : z ∈ ({a, r'} : Set Γ.V)) ↦
            hz.elim (· ▸ ⟨hreach1.left_mem, ha⟩) (· ▸ ⟨hreach1.right_mem, hr'R⟩))
          (by rw [Set.ncard_pair har, hnc]) (Set.toFinite _)).symm
        exact Graph.IsLink.reachable ⟨⟨h2, P.mem_spanningTreeSets_of_reach_pair hT
            (r₁ := ⟨a, hreach1.left_mem⟩) (r₂ := ⟨r', hreach1.right_mem⟩) hpair'
            (P.reach_block_iff.mpr hreach1)⟩, h2, fun h ↦ har (congrArg Subtype.val h),
            hreach1.left_mem, hreach1.right_mem⟩

private theorem contracted_isForest_of_spanningTree (P : BlockPart Γ R ι) {T : Set Γ.Edge}
    (hT : T ∈ Γ.toGraph.spanningTreeSets) :
    (P.contractedGraph.restrict (P.twoTreeSet T)).IsForest := by
  rw [Graph.isForest_def]; intro u c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons u v _ i hi c' =>
    have hi_not : i ∉ c'.edges := ((Graph.Walk.cons_isCycle_iff i hi c').mp hc).2
    have hmem : ∀ (j : ι) (x : (P.block j).V),
        x ∈ V((P.block j).toGraph.restrict (P.restrict T j)) :=
      fun _ _ ↦ by rw [Graph.vertexSet_restrict, SerreGraph.vertexSet_toGraph]; trivial
    obtain ⟨p, hp⟩ := (P.reach_block_iff.mp (hi.1.2.2.isTree.connected.reachable
      (hmem i ⟨u.1, hi.2.2.2.1⟩) (hmem i ⟨v.1, hi.2.2.2.2⟩) :
        ((P.block i).toGraph.restrict (P.restrict T i)).Reachable
          ⟨u.1, hi.2.2.2.1⟩ ⟨v.1, hi.2.2.2.2⟩)).exists_isPath
    obtain ⟨w, e, he, p', he_not_p'⟩ : ∃ (w : Γ.V) (e : Γ.Edge)
        (he : (pieceSubgraph (P.V i) (P.E i) T).IsLink e u.1 w)
        (p' : (pieceSubgraph (P.V i) (P.E i) T).Walk w v.1), e ∉ p'.edges := by
      have hstep : ∀ {a b : Γ.V} (q : (pieceSubgraph (P.V i) (P.E i) T).Walk a b),
          q.IsPath → a ≠ b →
          ∃ (w : Γ.V) (e : Γ.Edge) (he : (pieceSubgraph (P.V i) (P.E i) T).IsLink e a w)
            (q' : (pieceSubgraph (P.V i) (P.E i) T).Walk w b), e ∉ q'.edges := by
        intro a b q hq hne
        cases q with
        | nil => exact absurd rfl hne
        | @cons _ w _ e he q' =>
          exact ⟨w, e, he, q', ((Graph.Walk.isTrail_cons e he q').mp hq.isTrail).2⟩
      exact hstep p hp (fun h ↦ hi.2.2.1 (Subtype.ext h))
    have he_link := (pieceSubgraph_isLink_iff (P.hVE i) T e u.1 w).mp he
    have hlift : ∀ {a b : R} (q : (P.contractedGraph.restrict (P.twoTreeSet T)).Walk a b),
        (∀ j ∈ q.edges, j ≠ i) → ((Γ.toGraph.restrict T).deleteEdges {e}).Reachable a.1 b.1 := by
      intro a b q hq; induction q with
      | nil => exact Graph.Reachable.refl (by simp)
      | @cons a x b j hj q' ih =>
        obtain ⟨_, ⟨pj⟩⟩ := Graph.reachable_def.mp (P.reach_block_iff.mp
          (hj.1.2.2.isTree.connected.reachable
            (hmem j ⟨a.1, hj.2.2.2.1⟩) (hmem j ⟨x.1, hj.2.2.2.2⟩) :
            ((P.block j).toGraph.restrict (P.restrict T j)).Reachable
              ⟨a.1, hj.2.2.2.1⟩ ⟨x.1, hj.2.2.2.2⟩))
        refine (Graph.reachable_deleteEdges_iff_exists_walk.mpr
          ⟨by simp, pj.mapLe (pieceSubgraph_le (P.V j) (P.E j) T), fun f hf hfe ↦ ?_⟩).trans
          (ih fun k hk ↦ hq k (by simp [hk]))
        rw [Graph.Walk.edges_mapLe_eq_edges] at hf
        have hmem' : f ∈ E(pieceSubgraph (P.V j) (P.E j) T) := pj.edges_subset_edgeSet hf
        rw [pieceSubgraph_edgeSet (P.hVE j)] at hmem'
        exact Set.disjoint_left.mp (P.hE_disj (hq j (by simp))) hmem'.1 (hfe ▸ he_link.1)
    have hwv : ((Γ.toGraph.restrict T).deleteEdges {e}).Reachable w v.1 :=
      Graph.reachable_deleteEdges_iff_exists_walk.mpr
        ⟨by simp, p'.mapLe (pieceSubgraph_le (P.V i) (P.E i) T), fun f hf hfe ↦ by
          rw [Graph.Walk.edges_mapLe_eq_edges] at hf; exact he_not_p' (hfe ▸ hf)⟩
    have hlink' : (Γ.toGraph.restrict T).IsLink e u.1 w := he_link.2
    exact (hT.2.isTree.isForest.isBridge hlink'.edge_mem).not_reachable_deleteEdges hlink'
      (hwv.trans (hlift c' fun j hj hji ↦ hi_not (hji ▸ hj))).symm

private theorem characterization_mp (P : BlockPart Γ R ι) [Finite Γ.V] {T : Set Γ.Edge}
    (hT : T ∈ Γ.toGraph.spanningTreeSets) (hR : R.Nonempty) :
    P.twoTreeSet T ∈ P.contractedGraph.spanningTreeSets ∧
      (∀ i ∈ P.twoTreeSet T, P.restrict T i ∈ (P.block i).toGraph.spanningTreeSets) ∧
      (∀ i ∉ P.twoTreeSet T, IsSegmentalForest (P.block i) (P.blockRam i) (P.restrict T i)) :=
  ⟨⟨fun _ hi ↦ hi.1, (Graph.isSpanningTree_def _ _).mpr
      ⟨P.contractedGraph.restrict_isSpanningSubgraph _, (Graph.isTree_def _).mpr
        ⟨Graph.connected_iff_forall_reachable.mpr
          ⟨⟨⟨hR.some, hR.some_mem⟩, by rw [Graph.vertexSet_restrict]; trivial⟩, fun a b _ _ ↦ by
            obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp
              (hT.2.isTree.connected.reachable (by simp) (by simp) :
                (Γ.toGraph.restrict T).Reachable a.1 b.1)
            exact P.contracted_reachable_of_walk hT w.length a.2 b.2 w le_rfl⟩,
          P.contracted_isForest_of_spanningTree hT⟩⟩⟩,
    fun _ hi ↦ hi.2, fun _ hi ↦ P.restrict_isSegmentalForest_of_not_twoTree hT hR hi⟩

private theorem characterization_mpr (P : BlockPart Γ R ι) [Finite Γ.V] [Finite Γ.Edge] [Finite ι]
    {I : Set ι} {T : Set Γ.Edge} (hI : I ∈ P.contractedGraph.spanningTreeSets)
    (hTree : ∀ i ∈ I, P.restrict T i ∈ (P.block i).toGraph.spanningTreeSets)
    (hFor : ∀ i ∉ I, IsSegmentalForest (P.block i) (P.blockRam i) (P.restrict T i)) :
    T ∈ Γ.toGraph.spanningTreeSets ∧ P.twoTreeSet T = I := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have _ : Finite V(Γ.toGraph) := by rw [Γ.vertexSet_toGraph]; exact Set.finite_univ.to_subtype
  have _ : Finite E(Γ.toGraph) := by rw [Γ.edgeSet_toGraph]; exact Set.finite_univ.to_subtype
  have _ : ∀ i : ι, Finite (P.block i).V := fun i ↦ inferInstanceAs (Finite {u // u ∈ P.V i})
  have _ : ∀ i : ι, Finite (P.block i).Edge := fun i ↦
    Finite.of_injective _ (homEdgeMap_injective (incHom (P.hVE i)) Subtype.val_injective)
  have hmem : ∀ (j : ι) (x : (P.block j).V), x ∈ V((P.block j).toGraph.restrict (P.restrict T j)) :=
    fun _ _ ↦ by rw [Graph.vertexSet_restrict, SerreGraph.vertexSet_toGraph]; trivial
  obtain ⟨⟨r₀, hr₀⟩, _⟩ := hI.2.isTree.connected.nonempty
  have hreach_ram : ∀ r₁ r₂ : R, (Γ.toGraph.restrict T).Reachable r₁.1 r₂.1 := fun r₁ r₂ ↦ by
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (hI.2.isTree.connected.reachable
      (by rw [Graph.vertexSet_restrict]; trivial) (by rw [Graph.vertexSet_restrict]; trivial) :
      (P.contractedGraph.restrict I).Reachable r₁ r₂)
    induction w with
    | nil => exact Graph.Reachable.refl (by simp)
    | @cons a x b i hi _ ih =>
      exact ((P.reach_block_iff.mp ((hTree i hi.1).2.isTree.connected.reachable
        (hmem i ⟨a.1, hi.2.2.2.1⟩) (hmem i ⟨x.1, hi.2.2.2.2⟩) :
        ((P.block i).toGraph.restrict (P.restrict T i)).Reachable
          ⟨a.1, hi.2.2.2.1⟩ ⟨x.1, hi.2.2.2.2⟩)).mono
        (pieceSubgraph_le (P.V i) (P.E i) T)).trans (ih (by rw [Graph.vertexSet_restrict]; trivial))
  have hconn : (Γ.toGraph.restrict T).Connected := by
    have hto : ∀ u : Γ.V, (Γ.toGraph.restrict T).Reachable u r₀ := fun u ↦ by
      by_cases huR : u ∈ R
      · exact hreach_ram ⟨u, huR⟩ ⟨r₀, hr₀⟩
      · obtain ⟨i, hui⟩ := P.hV_cover_unram u huR
        by_cases hi : i ∈ I
        · obtain ⟨v₁, _, _, hEq, _⟩ := P.exists_pair_ram_of_isTwo (hI.1 hi)
          have hv₁R : v₁.1 ∈ R := (Set.ext_iff.mp hEq v₁).mpr (Or.inl rfl)
          exact ((P.reach_block_iff.mp ((hTree i hi).2.isTree.connected.reachable
            (hmem i ⟨u, hui⟩) (hmem i v₁) :
            ((P.block i).toGraph.restrict (P.restrict T i)).Reachable
              ⟨u, hui⟩ v₁)).mono (pieceSubgraph_le (P.V i) (P.E i) T)).trans
            (hreach_ram ⟨v₁.1, hv₁R⟩ ⟨r₀, hr₀⟩)
        · obtain ⟨r, ⟨hrR, hur⟩, _⟩ := ((isSegmentalForest_def _ _ _).mp (hFor i hi)).2 ⟨u, hui⟩
          exact ((P.reach_block_iff.mp hur).mono (pieceSubgraph_le (P.V i) (P.E i) T)).trans
            (hreach_ram ⟨r.1, hrR⟩ ⟨r₀, hr₀⟩)
    exact Graph.connected_iff_forall_reachable.mpr
      ⟨⟨r₀, by simp⟩, fun a b _ _ ↦ (hto a).trans (hto b).symm⟩
  have hUnram : (Set.univ \ R : Set Γ.V).ncard =
      ∑ i : ι, ({u : (P.block i).V | u.1 ∉ R}).ncard := by
    let f : (Σ i : ι, {u : (P.block i).V // u.1 ∉ R}) →
        {v : Γ.V // v ∈ (Set.univ \ R : Set Γ.V)} := fun ⟨_, ⟨u, hu⟩⟩ ↦ ⟨u.1, trivial, hu⟩
    have hf : Function.Bijective f := ⟨fun ⟨i₁, ⟨u₁, hu₁⟩⟩ ⟨i₂, ⟨u₂, _⟩⟩ h ↦ by
      have hv : u₁.1 = u₂.1 := congrArg Subtype.val h
      obtain rfl : i₁ = i₂ := by_contra fun hne ↦ hu₁ (P.hV_inter hne ⟨u₁.2, hv ▸ u₂.2⟩)
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hv))),
      fun ⟨v, _, hvR⟩ ↦ by
        obtain ⟨i, hvi⟩ := P.hV_cover_unram v hvR; exact ⟨⟨i, ⟨⟨v, hvi⟩, hvR⟩⟩, rfl⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Nat.card_coe_set_eq]; rfl
  have hEdge : T.ncard = ∑ i : ι, (P.restrict T i).ncard := by
    let f : (Σ i : ι, P.restrict T i) → T := fun ⟨i, ⟨q, hq⟩⟩ ↦ ⟨incEdge (P.hVE i) q, hq⟩
    have hf : Function.Bijective f := ⟨fun ⟨i₁, ⟨q₁, _⟩⟩ ⟨i₂, ⟨q₂, _⟩⟩ h ↦ by
      have hq' : incEdge (P.hVE i₁) q₁ = incEdge (P.hVE i₂) q₂ := congrArg Subtype.val h
      obtain rfl : i₁ = i₂ := by_contra fun hne ↦ Set.disjoint_left.mp (P.hE_disj hne)
        (incEdge_mem (P.hVE i₁) q₁) (hq' ▸ incEdge_mem (P.hVE i₂) q₂)
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext
        (homEdgeMap_injective (incHom (P.hVE i₁)) Subtype.val_injective hq'))),
      fun ⟨q, hq⟩ ↦ by
        obtain ⟨i, hqi⟩ := P.hE_cover q
        have hs : incEdge (P.hVE i) ((incEdgeEquiv (P.hVE i)).symm ⟨q, hqi⟩) = q :=
          congrArg Subtype.val ((incEdgeEquiv (P.hVE i)).apply_symm_apply ⟨q, hqi⟩)
        exact ⟨⟨i, ⟨(incEdgeEquiv (P.hVE i)).symm ⟨q, hqi⟩,
          by change incEdge (P.hVE i) _ ∈ T; rwa [hs]⟩⟩, Subtype.ext hs⟩⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Nat.card_coe_set_eq]
  have hcard_block : ∀ i : ι, (P.restrict T i).ncard =
      ({u : (P.block i).V | u.1 ∉ R}).ncard + if i ∈ I then 1 else 0 := fun i ↦ by
    have hpart : ({u : (P.block i).V | u.1 ∉ R}).ncard + (P.blockRam i).ncard =
        Nat.card (P.block i).V := by
      have h := Set.ncard_union_eq (Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2 :
        Disjoint {u : (P.block i).V | u.1 ∉ R} (P.blockRam i)) (Set.toFinite _) (Set.toFinite _)
      rw [show {u : (P.block i).V | u.1 ∉ R} ∪ P.blockRam i = Set.univ from
        Set.ext fun u ↦ by simp [blockRam, em'], Set.ncard_univ] at h; exact h.symm
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte]
      have _ : Finite V((P.block i).toGraph) := by
        rw [(P.block i).vertexSet_toGraph]; exact Set.finite_univ.to_subtype
      have _ : Finite E((P.block i).toGraph) := by
        rw [(P.block i).edgeSet_toGraph]; exact Set.finite_univ.to_subtype
      have ht := (Graph.mem_spanningTreeSets_iff_connected_and_ncard.mp (hTree i hi)).2.2
      rw [(P.block i).vertexSet_toGraph, Set.ncard_univ] at ht
      have hram2 : (P.blockRam i).ncard = 2 := by
        rw [← Nat.card_coe_set_eq, P.card_blockRam i]; exact hI.1 hi
      omega
    · simp only [hi, ↓reduceIte, add_zero]
      have hsf := (hFor i hi).ncard_add_card_ramified; rw [Nat.card_coe_set_eq] at hsf; omega
  have hI_card : I.ncard + 1 = Nat.card R := by
    have _ : Finite V(P.contractedGraph) := Set.finite_univ.to_subtype
    have _ : Finite E(P.contractedGraph) := (Set.toFinite _).to_subtype
    have ht := (Graph.mem_spanningTreeSets_iff_connected_and_ncard.mp hI).2.2
    change I.ncard + 1 = (Set.univ : Set R).ncard at ht; rwa [Set.ncard_univ] at ht
  have hV_split : (Set.univ \ R : Set Γ.V).ncard + Nat.card R = Nat.card Γ.V := by
    have h := Set.ncard_sdiff_add_ncard_of_subset (Set.subset_univ R) (Set.toFinite _)
    rwa [Set.ncard_univ, ← Nat.card_coe_set_eq] at h
  have hT_card : T.ncard + 1 = V(Γ.toGraph).ncard := by
    rw [hEdge]; simp_rw [hcard_block]; rw [Finset.sum_add_distrib, ← hUnram]
    have hsumI : (∑ i : ι, if i ∈ I then (1 : ℕ) else 0) = I.ncard := by
      rw [Finset.sum_boole, Nat.cast_id, Set.ncard_eq_toFinset_card I (Set.toFinite I)]
      congr 1; ext i; simp
    rw [hsumI, Γ.vertexSet_toGraph, Set.ncard_univ]; omega
  refine ⟨Graph.mem_spanningTreeSets_iff_connected_and_ncard.mpr ⟨by simp, hconn, hT_card⟩,
    Set.ext fun i ↦ ⟨fun hi ↦ by_contra fun hnot ↦ ?_, fun hi ↦ ⟨hI.1 hi, hTree i hi⟩⟩⟩
  obtain ⟨v₁, v₂, hne, hEq, _⟩ := P.exists_pair_ram_of_isTwo hi.1
  exact hne (((isSegmentalForest_def _ _ _).mp (hFor i hnot)).2 v₁ |>.unique
    ⟨(Set.ext_iff.mp hEq v₁).mpr (Or.inl rfl), Graph.Reachable.refl (by simp)⟩
    ⟨(Set.ext_iff.mp hEq v₂).mpr (Or.inr rfl),
      hi.2.2.isTree.connected.reachable (hmem i v₁) (hmem i v₂)⟩)

/-- Sum-product spanning-tree formula for a general `BlockPart`. -/
theorem spanningTreeCount_eq_sum (P : BlockPart Γ R ι) [Finite Γ.V] [Finite Γ.Edge]
    [Fintype ι] [DecidableEq ι] (hR : R.Nonempty) (admFin : Finset (Finset ι))
    (hadm : ∀ I : Finset ι, I ∈ admFin ↔ (I : Set ι) ∈ P.contractedGraph.spanningTreeSets) :
    Γ.toGraph.spanningTreeCount =
      ∑ I ∈ admFin, (∏ i ∈ I, (P.block i).toGraph.spanningTreeCount) *
        (∏ i ∈ Finset.univ \ I, segmentalForestCount (P.block i) (P.blockRam i)) := by
  classical
  let ePart := P.edgeEquiv
  let S : Finset ι → Set (Set Γ.Edge) := fun I ↦
    {T | T ∈ Γ.toGraph.spanningTreeSets ∧ P.twoTreeSet T = (I : Set ι)}
  have hfinT : Γ.toGraph.spanningTreeSets.Finite := Set.toFinite _
  have hfinS : ∀ I : Finset ι, (S I).Finite := fun _ ↦ Set.toFinite _
  have htoFin : hfinT.toFinset = admFin.biUnion fun I ↦ (hfinS I).toFinset := by
    ext T; simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, hadm, S, Set.mem_ofPred_eq]
    refine ⟨fun hT ↦ ⟨(Set.toFinite (P.twoTreeSet T)).toFinset, ?_, hT, by simp⟩,
      fun ⟨_, _, hT, _⟩ ↦ hT⟩
    simpa using (P.characterization_mp hT hR).1
  have hpw : (↑admFin : Set (Finset ι)).PairwiseDisjoint fun I ↦ (hfinS I).toFinset :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Set.Finite.mem_toFinset, S, Set.mem_ofPred_eq] at h1 h2
      exact hne (Finset.coe_injective (h1.2.symm.trans h2.2))
  rw [Graph.spanningTreeCount_def, Set.ncard_eq_toFinset_card _ hfinT, htoFin,
    Finset.card_biUnion hpw]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hmemS : ∀ T : Set Γ.Edge, T ∈ S I ↔
      (∀ i ∈ I, ePart T i ∈ (P.block i).toGraph.spanningTreeSets) ∧
      (∀ i ∈ Finset.univ \ I, IsSegmentalForest (P.block i) (P.blockRam i) (ePart T i)) := fun T ↦
    ⟨fun ⟨hT, hEq⟩ ↦ by
      have hc := P.characterization_mp hT hR; rw [hEq] at hc
      exact ⟨fun i hi ↦ hc.2.1 i hi, fun i hi ↦ hc.2.2 i (Finset.mem_sdiff.mp hi).2⟩,
     fun ⟨h1, h2⟩ ↦ P.characterization_mpr ((hadm I).mp hI) (fun i hi ↦ h1 i hi)
       (fun i hi ↦ h2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩))⟩
  let eFiber : S I ≃
      (∀ i : {i : ι // i ∈ I}, (P.block i.1).toGraph.spanningTreeSets) ×
      (∀ i : {i : ι // i ∈ Finset.univ \ I},
        segmentalForestSets (P.block i.1) (P.blockRam i.1)) :=
    { toFun := fun ⟨T, hT⟩ ↦
        (fun i ↦ ⟨ePart T i.1, ((hmemS T).mp hT).1 i.1 i.2⟩,
         fun i ↦ ⟨ePart T i.1, (mem_segmentalForestSets_iff _ _ _).mpr
           (((hmemS T).mp hT).2 i.1 i.2)⟩)
      invFun := fun ⟨f₁, f₂⟩ ↦
        let g : ∀ i, Set (P.block i).Edge := fun i ↦
          if hi : i ∈ I then (f₁ ⟨i, hi⟩).1
          else (f₂ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩).1
        ⟨ePart.symm g, (hmemS _).mpr ⟨fun i hi ↦ by
            rw [congrFun (ePart.apply_symm_apply g) i]; simp [g, hi],
          fun i hi ↦ by
            have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
            rw [congrFun (ePart.apply_symm_apply g) i]; simp only [g, hni, ↓reduceDIte]
            exact (mem_segmentalForestSets_iff _ _ _).mp (f₂ ⟨i, hi⟩).2⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (ePart.symm_apply_eq.mpr (funext fun _ ↦ by
        split_ifs <;> rfl))
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (funext fun ⟨i, hi⟩ ↦ Subtype.ext (by simp [congrFun (ePart.apply_symm_apply _) i, hi]))
        (funext fun ⟨i, hi⟩ ↦ Subtype.ext (by
          have hni : i ∉ I := (Finset.mem_sdiff.mp hi).2
          simp [congrFun (ePart.apply_symm_apply _) i, hni])) }
  rw [← Set.ncard_eq_toFinset_card _ (hfinS I), ← Nat.card_coe_set_eq, Nat.card_congr eFiber,
    Nat.card_prod, Nat.card_pi, Nat.card_pi,
    Finset.prod_coe_sort I (fun i ↦ Nat.card (P.block i).toGraph.spanningTreeSets),
    Finset.prod_coe_sort (Finset.univ \ I)
      (fun i ↦ Nat.card (segmentalForestSets (P.block i) (P.blockRam i)))]
  simp only [Graph.spanningTreeCount_def, segmentalForestCount_def, ← Nat.card_coe_set_eq]

private theorem mem_contracted_spanningTreeSets_iff (P : BlockPart Γ R ι) [Finite Γ.V]
    [Finite Γ.Edge] [Finite ι] (hR : R.Nonempty) (I : Set ι) :
    I ∈ P.contractedGraph.spanningTreeSets ↔
      (∀ i ∈ I, P.isTwo i) ∧ I.ncard = Nat.card R - 1 ∧
        ∃ T ∈ Γ.toGraph.spanningTreeSets,
          ∀ i ∈ I, P.restrict T i ∈ (P.block i).toGraph.spanningTreeSets := by
  classical
  have _ : Finite V(P.contractedGraph) := Set.finite_univ.to_subtype
  have _ : Finite E(P.contractedGraph) := (Set.toFinite _).to_subtype
  constructor
  · intro hI
    have hcard : I.ncard + 1 = Nat.card R := by
      have ht := (Graph.mem_spanningTreeSets_iff_connected_and_ncard.mp hI).2.2
      change I.ncard + 1 = (Set.univ : Set R).ncard at ht; rwa [Set.ncard_univ] at ht
    have hex_t : ∀ i : ι, ∃ Ti, Ti ∈ (P.block i).toGraph.spanningTreeSets := fun i ↦ by
      have _ : Finite (P.block i).Edge :=
        Finite.of_injective _ (homEdgeMap_injective (incHom (P.hVE i)) Subtype.val_injective)
      have _ : Finite E((P.block i).toGraph) := by
        rw [(P.block i).edgeSet_toGraph]; exact Set.finite_univ.to_subtype
      exact (Set.ncard_pos ((P.block i).toGraph.finite_spanningTreeSets)).mp
        ((SerreGraph.connected_toGraph_iff _).mpr (P.hconn i)).spanningTreeCount_pos
    have hex_f : ∀ i : ι, ∃ Fi, IsSegmentalForest (P.block i) (P.blockRam i) Fi := fun i ↦ by
      have _ : Finite (P.block i).V := inferInstanceAs (Finite {u : Γ.V // u ∈ P.V i})
      have _ : Finite (P.block i).Edge :=
        Finite.of_injective _ (homEdgeMap_injective (incHom (P.hVE i)) Subtype.val_injective)
      have _ : Finite (P.block i).E := serreGraph_finite_E_of_finite_edge (P.block i)
      have hne_ram : (P.blockRam i).Nonempty := Set.nonempty_coe_sort.mp
        (Nat.card_pos_iff.mp (by rw [P.card_blockRam i]; rcases P.hcard i with h | h <;> omega)).1
      have hpos := segmentalForestCount_pos (P.block i) (P.hconn i) hne_ram
      rw [segmentalForestCount_def] at hpos
      obtain ⟨Fi, hFi⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      exact ⟨Fi, (mem_segmentalForestSets_iff _ _ _).mp hFi⟩
    let g : ∀ i, Set (P.block i).Edge := fun i ↦
      if i ∈ I then (hex_t i).choose else (hex_f i).choose
    have hres : ∀ i, P.restrict (P.edgeEquiv.symm g) i = g i :=
      fun i ↦ congrFun (P.edgeEquiv.apply_symm_apply g) i
    have hTm := P.characterization_mpr hI
      (fun i hi ↦ by rw [hres i]; simp only [g, hi, ↓reduceIte]; exact (hex_t i).choose_spec)
      (fun i hi ↦ by rw [hres i]; simp only [g, hi, ↓reduceIte]; exact (hex_f i).choose_spec)
    exact ⟨fun _ hi ↦ hI.1 hi, by omega, P.edgeEquiv.symm g, hTm.1, fun i hi ↦ by
      rw [hres i]; simp only [g, hi, ↓reduceIte]; exact (hex_t i).choose_spec⟩
  · rintro ⟨h2, hcard, T, hT, hT_sub⟩
    have hI_T := (P.characterization_mp hT hR).1
    have hT_card : (P.twoTreeSet T).ncard + 1 = Nat.card R := by
      have ht := (Graph.mem_spanningTreeSets_iff_connected_and_ncard.mp hI_T).2.2
      change (P.twoTreeSet T).ncard + 1 = (Set.univ : Set R).ncard at ht; rwa [Set.ncard_univ] at ht
    have hEq : I = P.twoTreeSet T := Set.eq_of_subset_of_ncard_le
      (fun i hi ↦ ⟨h2 i hi, hT_sub i hi⟩) (by omega) (Set.toFinite _)
    rwa [hEq]

/-- Two `BlockPart` structures with equivalent ramified vertex sets and matching incidence on each
block index have the same spanning tree sets in their contracted graphs. -/
theorem contractedGraph_spanningTreeSets_congr {Γ₁ Γ₂ : SerreGraph}
    {R₁ : Set Γ₁.V} {R₂ : Set Γ₂.V} {ι : Type*}
    (P₁ : BlockPart Γ₁ R₁ ι) (P₂ : BlockPart Γ₂ R₂ ι) (eR : R₁ ≃ R₂)
    (htwo : ∀ i, P₁.isTwo i ↔ P₂.isTwo i)
    (hmem : ∀ i (r : R₁), r.1 ∈ P₁.V i ↔ (eR r).1 ∈ P₂.V i) (I : Set ι) :
    I ∈ P₁.contractedGraph.spanningTreeSets ↔ I ∈ P₂.contractedGraph.spanningTreeSets := by
  have hiso : Graph.Iso (P₁.contractedGraph.restrict I) (P₂.contractedGraph.restrict I) :=
    { vertexEquiv := ⟨fun ⟨r, _⟩ ↦ ⟨eR r, by rw [Graph.vertexSet_restrict]; trivial⟩,
        fun ⟨r, _⟩ ↦ ⟨eR.symm r, by rw [Graph.vertexSet_restrict]; trivial⟩,
        fun ⟨r, _⟩ ↦ Subtype.ext (eR.symm_apply_apply r),
        fun ⟨r, _⟩ ↦ Subtype.ext (eR.apply_symm_apply r)⟩
      edgeEquiv := ⟨fun ⟨i, hi⟩ ↦ ⟨i, ⟨(htwo i).mp hi.1, hi.2⟩⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, ⟨(htwo i).mpr hi.1, hi.2⟩⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
      map_isLink_iff := fun ⟨i, _⟩ ⟨a, _⟩ ⟨b, _⟩ ↦ by
        change (i ∈ I ∧ P₂.isTwo i ∧ eR a ≠ eR b ∧ (eR a).1 ∈ P₂.V i ∧ (eR b).1 ∈ P₂.V i) ↔
          (i ∈ I ∧ P₁.isTwo i ∧ a ≠ b ∧ a.1 ∈ P₁.V i ∧ b.1 ∈ P₁.V i)
        simp only [htwo, eR.injective.ne_iff, hmem] }
  simp only [Graph.mem_spanningTreeSets_iff, Graph.isSpanningTree_def, Graph.isTree_def]
  exact and_congr (forall_congr' fun i ↦ imp_congr_right fun _ ↦ htwo i)
    (and_congr ⟨fun _ ↦ P₂.contractedGraph.restrict_isSpanningSubgraph I,
        fun _ ↦ P₁.contractedGraph.restrict_isSpanningSubgraph I⟩
      (and_congr hiso.connected_iff.symm hiso.isForest_iff.symm))

end BlockPart

/-- The `BlockPart` associated to a segment decomposition of `(Γ, R)`. -/
noncomputable def segBlockPart {Γ : SerreGraph} {R : Set Γ.V}
    (hconn : Γ.Connected) (hR : R.Nonempty) (hseg : HasSegmentDecomposition Γ R) :
    BlockPart Γ R (SegmentId Γ R) := by
  have hwc := (hasSegmentDecomposition_iff_weak_and_covered Γ R).mp hseg
  exact
    { V := segmentVerts Γ R, E := segmentEdges Γ R
      hVE := fun _ ↦ mem_segmentVerts_of_mem_segmentEdges
      hE_disj := fun _ _ hne ↦ segmentEdges_disjoint_of_ne hne
      hE_cover := fun q ↦ ⟨(exists_unique_segmentId_of_edge hwc.2 q).choose,
        (exists_unique_segmentId_of_edge hwc.2 q).choose_spec.1⟩
      hV_cover_unram := fun u huR ↦
        ⟨(existsUnique_segmentId_of_unramified hconn hR hseg ⟨u, huR⟩).choose,
         (existsUnique_segmentId_of_unramified hconn hR hseg ⟨u, huR⟩).choose_spec.1⟩
      hV_inter := fun _ _ hne ↦ segmentVerts_inter_subset_ramified hwc.1 hne
      hconn := fun s ↦ segmentSubgraph_connected Γ R s
      hcard := fun s ↦ card_segment_ramified_eq_one_or_two hwc.1 s }

/-- The segmental forest count of the `s`-th block of `segBlockPart` agrees with that of
`(segGraph Γ R s, segRamified Γ R s)`. -/
theorem segmentalForestCount_segBlockPart {Γ : SerreGraph} {R : Set Γ.V}
    (hconn : Γ.Connected) (hR : R.Nonempty) (hseg : HasSegmentDecomposition Γ R)
    (s : SegmentId Γ R) :
    segmentalForestCount ((segBlockPart hconn hR hseg).block s)
        ((segBlockPart hconn hR hseg).blockRam s) =
      segmentalForestCount (segGraph Γ R s) (segRamified Γ R s) := by
  unfold segBlockPart BlockPart.blockRam segRamified; rfl

private theorem segBlockPart_isTwo_iff {Γ : SerreGraph} {R : Set Γ.V}
    (hconn : Γ.Connected) (hR : R.Nonempty) (hseg : HasSegmentDecomposition Γ R)
    (s : SegmentId Γ R) : (segBlockPart hconn hR hseg).isTwo s ↔ s.isLeft = true := by
  have hweak := ((hasSegmentDecomposition_iff_weak_and_covered Γ R).mp hseg).1
  cases s with
  | inl C =>
    exact ⟨fun _ ↦ rfl,
      fun _ ↦ (segment_ramifiedVerts_two hweak C).choose_spec.choose_spec.2.2⟩
  | inr p => exact ⟨fun h ↦ absurd (h.symm.trans (segment_ramifiedVerts_one p.2).2) (by decide),
      fun h ↦ by contradiction⟩

end BlockPartition

/-! ### 3. Lemma 5.10, Observation, Definition 5.11, and Base Sum-Product Formula -/

section BaseDecomposition

/-- Classical decidable equality on `SegmentId Γ R`. -/
noncomputable instance instDecidableEqSegmentId (Γ : SerreGraph) (R : Set Γ.V) :
    DecidableEq (SegmentId Γ R) := by classical exact inferInstance

/-- The set of 2-segments `s` on which an edge set `T` restricts to a spanning tree of
`segGraph Γ R s`. -/
noncomputable def twoSegmentTreeIndices (Γ : SerreGraph) (R : Set Γ.V) (T : Set Γ.Edge) :
    Set (SegmentId Γ R) :=
  {s | s.isLeft = true ∧ restrictToSegment s T ∈ (segGraph Γ R s).toGraph.spanningTreeSets}

/-- Unfolding characterization of `twoSegmentTreeIndices`. -/
theorem twoSegmentTreeIndices_def (Γ : SerreGraph) (R : Set Γ.V) (T : Set Γ.Edge) :
    twoSegmentTreeIndices Γ R T =
      {s | s.isLeft = true ∧
        restrictToSegment s T ∈ (segGraph Γ R s).toGraph.spanningTreeSets} := by
  unfold twoSegmentTreeIndices; rfl

/-- Membership in `twoSegmentTreeIndices Γ R T`. -/
@[simp, grind =]
theorem mem_twoSegmentTreeIndices_iff {Γ : SerreGraph} {R : Set Γ.V} {T : Set Γ.Edge}
    {s : SegmentId Γ R} :
    s ∈ twoSegmentTreeIndices Γ R T ↔
      s.isLeft = true ∧ restrictToSegment s T ∈ (segGraph Γ R s).toGraph.spanningTreeSets := by
  rw [twoSegmentTreeIndices_def]; rfl

/-- Observation (`main.tex:2235-2236`): if `T` is a spanning tree of `Γ` and the two ramified
vertices of a 2-segment `s = .inl C` are connected in `T ∩ segGraph Γ R s`, then
`restrictToSegment s T` is a spanning tree of `segGraph Γ R s`. -/
theorem spanningTree_segment_observation {Γ : SerreGraph} {R : Set Γ.V} [Finite Γ.V]
    (hconn : Γ.Connected) (hR : R.Nonempty) (hseg : HasSegmentDecomposition Γ R)
    {T : Set Γ.Edge} (hT : T ∈ Γ.toGraph.spanningTreeSets)
    (C : (totalOverlapGraph Γ R).ConnectedComponent)
    {v₁ v₂ : (segGraph Γ R (.inl C)).V} (hne : v₁ ≠ v₂)
    (hv₁ : v₁ ∈ segRamified Γ R (.inl C)) (hv₂ : v₂ ∈ segRamified Γ R (.inl C))
    (hreach : ((segGraph Γ R (.inl C)).toGraph.restrict
      (restrictToSegment (.inl C) T)).Reachable v₁ v₂) :
    restrictToSegment (.inl C) T ∈ (segGraph Γ R (.inl C)).toGraph.spanningTreeSets := by
  have hweak := ((hasSegmentDecomposition_iff_weak_and_covered Γ R).mp hseg).1
  have hcard2 : (segmentVerts Γ R (.inl C) ∩ R).ncard = 2 := by
    rw [← Nat.card_coe_set_eq]
    exact (segment_ramifiedVerts_two hweak C).choose_spec.choose_spec.2.2
  have hpair : segmentVerts Γ R (.inl C) ∩ R = {v₁.1, v₂.1} :=
    (Set.eq_of_subset_of_ncard_le
      (fun z (hz : z ∈ ({v₁.1, v₂.1} : Set Γ.V)) ↦
        hz.elim (· ▸ ⟨v₁.2, hv₁⟩) (· ▸ ⟨v₂.2, hv₂⟩))
      (by rw [Set.ncard_pair (fun h ↦ hne (Subtype.ext h)), hcard2]) (Set.toFinite _)).symm
  exact (segBlockPart hconn hR hseg).mem_spanningTreeSets_of_reach_pair hT (i := .inl C) hpair
    hreach

/-- Lemma 5.10: for any spanning tree `T` of a finite connected
Serre graph `Γ` with segment decomposition, `T ∩ S^i` is a spanning tree on exactly `|R| - 1`
many 2-segments `S^i`. -/
theorem card_twoSegmentTreeIndices_eq_card_ramified_sub_one {Γ : SerreGraph} {R : Set Γ.V}
    [Finite Γ.V] [Finite Γ.E] (hconn : Γ.Connected) (hR : R.Nonempty)
    (hseg : HasSegmentDecomposition Γ R) {T : Set Γ.Edge}
    (hT : T ∈ Γ.toGraph.spanningTreeSets) :
    (twoSegmentTreeIndices Γ R T).ncard = Nat.card R - 1 := by
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  have _ : Finite (SegmentId Γ R) := segmentId_finite Γ R
  let P := segBlockPart hconn hR hseg
  have _ : Finite V(P.contractedGraph) := Set.finite_univ.to_subtype
  have _ : Finite E(P.contractedGraph) := (Set.toFinite _).to_subtype
  have ht := (Graph.mem_spanningTreeSets_iff_connected_and_ncard.mp
    (P.characterization_mp hT hR).1).2.2
  have hEq : P.twoTreeSet T = twoSegmentTreeIndices Γ R T :=
    Set.ext fun s ↦ and_congr_left fun _ ↦ segBlockPart_isTwo_iff hconn hR hseg s
  change (P.twoTreeSet T).ncard + 1 = (Set.univ : Set R).ncard at ht
  rw [Set.ncard_univ, hEq] at ht; omega

/-- Definition 5.11 (`main.tex:2205-2210`): a family of spanning trees `(T^s)_{s ∈ I}` over a
subset `I` of 2-segments of size `|R| - 1` is admissible if it extends to a spanning tree `T`
of `Γ` with `restrictToSegment s T = T^s` for all `s ∈ I`. -/
def IsAdmissibleTreeFamily (Γ : SerreGraph) (R : Set Γ.V) (I : Set (SegmentId Γ R))
    (fam : ∀ s : I, Set (segGraph Γ R s.1).Edge) : Prop :=
  (∀ s ∈ I, s.isLeft = true) ∧ I.ncard = Nat.card R - 1 ∧
    (∀ s : I, fam s ∈ (segGraph Γ R s.1).toGraph.spanningTreeSets) ∧
    ∃ T ∈ Γ.toGraph.spanningTreeSets, ∀ s : I, restrictToSegment s.1 T = fam s

/-- Unfolding characterization of `IsAdmissibleTreeFamily`. -/
theorem isAdmissibleTreeFamily_def (Γ : SerreGraph) (R : Set Γ.V) (I : Set (SegmentId Γ R))
    (fam : ∀ s : I, Set (segGraph Γ R s.1).Edge) :
    IsAdmissibleTreeFamily Γ R I fam ↔
      (∀ s ∈ I, s.isLeft = true) ∧ I.ncard = Nat.card R - 1 ∧
        (∀ s : I, fam s ∈ (segGraph Γ R s.1).toGraph.spanningTreeSets) ∧
        ∃ T ∈ Γ.toGraph.spanningTreeSets, ∀ s : I, restrictToSegment s.1 T = fam s := by
  unfold IsAdmissibleTreeFamily; rfl

/-- Definition 5.11 (`main.tex:2205-2210`): a subset `I` of 2-segments of size `|R| - 1` is
admissible if it admits an admissible spanning-tree family `(T^s)_{s ∈ I}`. -/
def IsAdmissibleSegmentSet (Γ : SerreGraph) (R : Set Γ.V) (I : Set (SegmentId Γ R)) : Prop :=
  ∃ fam : ∀ s : I, Set (segGraph Γ R s.1).Edge, IsAdmissibleTreeFamily Γ R I fam

/-- Classical decidability of `IsAdmissibleSegmentSet` on `Finset (SegmentId Γ R)`. -/
noncomputable instance instDecidablePredIsAdmissibleSegmentSet (Γ : SerreGraph) (R : Set Γ.V) :
    DecidablePred fun I : Finset (SegmentId Γ R) ↦ IsAdmissibleSegmentSet Γ R (I : Set _) := by
  classical exact inferInstance

/-- Unfolding characterization of `IsAdmissibleSegmentSet`. -/
theorem isAdmissibleSegmentSet_def (Γ : SerreGraph) (R : Set Γ.V) (I : Set (SegmentId Γ R)) :
    IsAdmissibleSegmentSet Γ R I ↔
      (∀ s ∈ I, s.isLeft = true) ∧ I.ncard = Nat.card R - 1 ∧
        ∃ T ∈ Γ.toGraph.spanningTreeSets,
          ∀ s ∈ I, restrictToSegment s T ∈ (segGraph Γ R s).toGraph.spanningTreeSets := by
  unfold IsAdmissibleSegmentSet IsAdmissibleTreeFamily
  exact ⟨fun ⟨_, h2, hcard, hst, T, hT, hEq⟩ ↦
      ⟨h2, hcard, T, hT, fun s hs ↦ (hEq ⟨s, hs⟩) ▸ hst ⟨s, hs⟩⟩,
    fun ⟨h2, hcard, T, hT, hst⟩ ↦
      ⟨fun s ↦ restrictToSegment s.1 T, h2, hcard, fun s ↦ hst s.1 s.2, T, hT, fun _ ↦ rfl⟩⟩

private theorem isAdmissibleSegmentSet_iff_mem_contracted {Γ : SerreGraph} {R : Set Γ.V}
    [Finite Γ.V] [Finite Γ.E] (hconn : Γ.Connected) (hR : R.Nonempty)
    (hseg : HasSegmentDecomposition Γ R) (I : Set (SegmentId Γ R)) :
    IsAdmissibleSegmentSet Γ R I ↔
      I ∈ (segBlockPart hconn hR hseg).contractedGraph.spanningTreeSets := by
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  have _ : Finite (SegmentId Γ R) := segmentId_finite Γ R
  rw [isAdmissibleSegmentSet_def,
    (segBlockPart hconn hR hseg).mem_contracted_spanningTreeSets_iff hR]
  exact and_congr_left fun _ ↦ forall_congr' fun s ↦ imp_congr_right fun _ ↦
    (segBlockPart_isTwo_iff hconn hR hseg s).symm

/-- A subset `I` of segments is admissible iff `I = twoSegmentTreeIndices Γ R T` for some spanning
tree `T` of `Γ`. -/
theorem isAdmissibleSegmentSet_iff_exists_twoSegmentTreeIndices_eq {Γ : SerreGraph} {R : Set Γ.V}
    [Finite Γ.V] [Finite Γ.E] (hconn : Γ.Connected) (hR : R.Nonempty)
    (hseg : HasSegmentDecomposition Γ R) (I : Set (SegmentId Γ R)) :
    IsAdmissibleSegmentSet Γ R I ↔
      ∃ T ∈ Γ.toGraph.spanningTreeSets, twoSegmentTreeIndices Γ R T = I := by
  rw [isAdmissibleSegmentSet_def]
  refine ⟨fun ⟨h2, hcard, T, hT, hst⟩ ↦ ?_, fun ⟨T, hT, hEq⟩ ↦ hEq ▸
    ⟨fun _ hs ↦ hs.1, card_twoSegmentTreeIndices_eq_card_ramified_sub_one hconn hR hseg hT,
      T, hT, fun _ hs ↦ hs.2⟩⟩
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  have _ : Finite (SegmentId Γ R) := segmentId_finite Γ R
  refine ⟨T, hT, (Set.eq_of_subset_of_ncard_le
    (fun s hs ↦ mem_twoSegmentTreeIndices_iff.mpr ⟨h2 s hs, hst s hs⟩) ?_ (Set.toFinite _)).symm⟩
  rw [card_twoSegmentTreeIndices_eq_card_ramified_sub_one hconn hR hseg hT, hcard]

/-- Base sum-product formula for the spanning-tree count of a finite connected Serre graph with a
segment decomposition, summed over admissible segment sets `I`. -/
theorem spanningTreeCount_eq_sum_admissible {Γ : SerreGraph} {R : Set Γ.V}
    [Finite Γ.V] [Fintype Γ.E]
    (hconn : Γ.Connected) (hR : R.Nonempty) (hseg : HasSegmentDecomposition Γ R) :
    Γ.toGraph.spanningTreeCount =
      ∑ I ∈ (Finset.univ : Finset (Finset (SegmentId Γ R))).filter
          (fun I : Finset (SegmentId Γ R) ↦ IsAdmissibleSegmentSet Γ R (I : Set _)),
        (∏ s ∈ I, (segGraph Γ R s).toGraph.spanningTreeCount) *
        (∏ s ∈ Finset.univ \ I, segmentalForestCount (segGraph Γ R s) (segRamified Γ R s)) := by
  classical
  have _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  exact (segBlockPart hconn hR hseg).spanningTreeCount_eq_sum hR _ fun I ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isAdmissibleSegmentSet_iff_mem_contracted hconn hR hseg (I : Set _)

end BaseDecomposition

/-! ### 4. Theorem 5.23, Definition 5.24, and Claim -/

section LayerDecomposition

/-- At a ramified vertex of a totally ramified tower, the quotient by `layerInertiaSubgroup` is a
subsingleton. -/
theorem layer_inertia_subsingleton_of_ram {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (htot : T.IsTotallyRamified) (n : ℕ) {v : T.base.V} (hv : v ∈ T.ramified) :
    Subsingleton (Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) := by
  rw [T.layerInertiaSubgroup_eq_top_of_zero n hv (htot v hv)]
  exact QuotientGroup.subsingleton_quotient_top

/-- At an unramified vertex, `T.layerInertiaSubgroup n v = ⊥`. -/
theorem layer_inertia_eq_bot_of_notMem {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) {v : T.base.V} (hv : v ∉ T.ramified) : T.layerInertiaSubgroup n v = ⊥ := by
  change (T.inertiaSubgroup v).map (padicQuotientProj p n) = ⊥
  rw [T.inertiaSubgroup_of_notMem hv, Subgroup.map_bot]

private theorem segLayer_inertia_eq {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified) (s : SegmentId T.base T.ramified)
    (n : ℕ) (u : (segmentIdTower T hweak s).base.V) :
    (segmentIdTower T hweak s).layerInertiaSubgroup n u = T.layerInertiaSubgroup n u.1 := by
  change ((segmentIdTower T hweak s).inertiaSubgroup u).map (padicQuotientProj p n) =
    (T.inertiaSubgroup u.1).map (padicQuotientProj p n)
  by_cases hu : u.1 ∈ T.ramified
  · rw [BranchedTower.inertiaSubgroup_of_mem _
        (show u ∈ (segmentIdTower T hweak s).ramified from hu),
      BranchedTower.inertiaSubgroup_of_mem _ hu]; rfl
  · rw [BranchedTower.inertiaSubgroup_of_notMem _
      (show u ∉ (segmentIdTower T hweak s).ramified from hu),
      BranchedTower.inertiaSubgroup_of_notMem _ hu]

/-- Cardinality of `Multiplicative (ZMod (p ^ k))` for prime `p`. -/
theorem card_zmod_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Fintype.card (Multiplicative (ZMod (p ^ k))) = p ^ k := by
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  simp [Fintype.card_of_bijective Multiplicative.toAdd.bijective]

private noncomputable def layerSegV {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (s : SegmentId T.base T.ramified) : Set (T.layerGraph n).V :=
  {x | x.1 ∈ segmentVerts T.base T.ramified s}

private noncomputable def layerSegE {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (s : SegmentId T.base T.ramified) : Set (T.layerGraph n).Edge :=
  {q | homEdgeMap (layerProj T n) q ∈ segmentEdges T.base T.ramified s}

private theorem layerSeg_hVE {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    (s : SegmentId T.base T.ramified) {e : (T.layerGraph n).E}
    (he : (T.layerGraph n).edge e ∈ layerSegE T n s) :
    (T.layerGraph n).src e ∈ layerSegV T n s ∧ (T.layerGraph n).tgt e ∈ layerSegV T n s := by
  have he' : homEdgeMap (layerProj T n) ((T.layerGraph n).edge e) ∈
      segmentEdges T.base T.ramified s := he
  rw [homEdgeMap_edge] at he'
  exact mem_segmentVerts_of_mem_segmentEdges (show T.base.edge e.1 ∈ _ from he')

private noncomputable def layerSegBlockIso {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified) (s : SegmentId T.base T.ramified)
    (n : ℕ) :
    SerreGraphIso ((segmentIdTower T hweak s).layerGraph n)
      (inducedSubgraph (T.layerGraph n) (layerSegV T n s) (layerSegE T n s)
        (layerSeg_hVE T n s)) where
  toHom :=
    { mapV := fun x ↦ ⟨⟨x.1.1, (segLayer_inertia_eq T hweak s n x.1) ▸ x.2⟩, x.1.2⟩
      mapE := fun e ↦ ⟨(e.1.1, e.2), by
        change homEdgeMap (layerProj T n) ((T.layerGraph n).edge (e.1.1, e.2)) ∈
          segmentEdges T.base T.ramified s
        rw [homEdgeMap_edge (layerProj T n) (e.1.1, e.2)]; exact e.1.2⟩
      map_src := fun ⟨⟨d, hd⟩, g⟩ ↦ Subtype.ext (Sigma.ext rfl (by
        have h := segLayer_inertia_eq T hweak s n ((segmentIdTower T hweak s).base.src ⟨d, hd⟩)
        change HEq (h ▸ (QuotientGroup.mk g :
            Multiplicative (ZMod (p ^ n)) ⧸ (segmentIdTower T hweak s).layerInertiaSubgroup n _))
          (QuotientGroup.mk g : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n _)
        cases h; rfl))
      map_rev := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  invHom :=
    { mapV := fun x ↦ ⟨⟨x.1.1, x.2⟩, (segLayer_inertia_eq T hweak s n ⟨x.1.1, x.2⟩).symm ▸ x.1.2⟩
      mapE := fun e ↦ (⟨e.1.1, by
        have h : homEdgeMap (layerProj T n) ((T.layerGraph n).edge e.1) ∈
            segmentEdges T.base T.ramified s := e.2
        rwa [homEdgeMap_edge (layerProj T n) e.1] at h⟩, e.1.2)
      map_src := fun ⟨⟨d, g⟩, hd⟩ ↦ Sigma.ext rfl (by
        have h1 : T.base.edge d ∈ segmentEdges T.base T.ramified s := by
          have h' : homEdgeMap (layerProj T n) ((T.layerGraph n).edge (d, g)) ∈
              segmentEdges T.base T.ramified s := hd
          rwa [homEdgeMap_edge (layerProj T n) (d, g)] at h'
        have h := segLayer_inertia_eq T hweak s n
          ⟨T.base.src d, (mem_segmentVerts_of_mem_segmentEdges h1).1⟩
        change HEq (QuotientGroup.mk g :
            Multiplicative (ZMod (p ^ n)) ⧸ (segmentIdTower T hweak s).layerInertiaSubgroup n _)
          (h.symm ▸ (QuotientGroup.mk g :
            Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n _))
        cases h; rfl)
      map_rev := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  left_inv := by
    ext x
    · simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
      rcases x with ⟨⟨v, hv⟩, q⟩; refine Sigma.ext rfl ?_
      have h := segLayer_inertia_eq T hweak s n ⟨v, hv⟩
      change HEq (h.symm ▸ (h ▸ q)) q; cases h; rfl
    · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]; rfl
  right_inv := by
    ext x
    · simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
      rcases x with ⟨⟨v, q⟩, hv⟩; refine Subtype.ext (Sigma.ext rfl ?_)
      have h := segLayer_inertia_eq T hweak s n ⟨v, hv⟩
      change HEq (h ▸ (h.symm ▸ q)) q; cases h; rfl
    · simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]; rfl

private noncomputable def layerRamEquivBase {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (htot : T.IsTotallyRamified) (n : ℕ) :
    T.ramified ≃ ({x : (T.layerGraph n).V | x.1 ∈ T.ramified} : Set (T.layerGraph n).V) :=
  ⟨fun v ↦ ⟨⟨v.1, 1⟩, v.2⟩, fun x ↦ ⟨x.1.1, x.2⟩, fun _ ↦ rfl, fun x ↦ Subtype.ext (Sigma.ext rfl
    (heq_of_eq (@Subsingleton.elim _ (layer_inertia_subsingleton_of_ram T htot n x.2) _ _)))⟩

private theorem card_layerSeg_ram {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (htot : T.IsTotallyRamified) (n : ℕ) (s : SegmentId T.base T.ramified) :
    Nat.card {u : (T.layerGraph n).V //
        u ∈ layerSegV T n s ∧ u ∈ ({x : (T.layerGraph n).V | x.1 ∈ T.ramified} : Set _)} =
      Nat.card {u : T.base.V // u ∈ segmentVerts T.base T.ramified s ∧ u ∈ T.ramified} :=
  Nat.card_congr ⟨fun ⟨x, hV, hR⟩ ↦ ⟨x.1, hV, hR⟩, fun ⟨u, hV, hR⟩ ↦ ⟨⟨u, 1⟩, hV, hR⟩,
    fun ⟨_, _, hR⟩ ↦ Subtype.ext (Sigma.ext rfl (heq_of_eq
      (@Subsingleton.elim _ (layer_inertia_subsingleton_of_ram T htot n hR) _ _))),
    fun _ ↦ rfl⟩

private noncomputable def layerBlockPart {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) (htot : T.IsTotallyRamified) (n : ℕ) :
    BlockPart (T.layerGraph n) {x : (T.layerGraph n).V | x.1 ∈ T.ramified}
      (SegmentId T.base T.ramified) := by
  have hwc := (hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg
  refine
    { V := layerSegV T n, E := layerSegE T n, hVE := layerSeg_hVE T n
      hE_disj := fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        Set.disjoint_left.mp (segmentEdges_disjoint_of_ne hne) h1 h2
      hE_cover := fun q ↦
        ⟨(exists_unique_segmentId_of_edge hwc.2 (homEdgeMap (layerProj T n) q)).choose,
         (exists_unique_segmentId_of_edge hwc.2 (homEdgeMap (layerProj T n) q)).choose_spec.1⟩
      hV_cover_unram := fun x hxR ↦
        ⟨(existsUnique_segmentId_of_unramified hconn hR hseg ⟨x.1, hxR⟩).choose,
         (existsUnique_segmentId_of_unramified hconn hR hseg ⟨x.1, hxR⟩).choose_spec.1⟩
      hV_inter := fun _ _ hne _ hx ↦ segmentVerts_inter_subset_ramified hwc.1 hne hx
      hconn := fun s ↦ serreGraphIso_connected (layerSegBlockIso T hwc.1 s n)
        (layerGraph_connected (segmentIdTower T hwc.1 s)
          (segmentSubgraph_connected T.base T.ramified s) ?_ n)
      hcard := fun s ↦ by
        rw [card_layerSeg_ram T htot n s]; exact card_segment_ramified_eq_one_or_two hwc.1 s }
  rcases s with C | ⟨v, C⟩
  · obtain ⟨v₁, _, _, hpair, _⟩ := segment_ramifiedVerts_two hwc.1 C
    have h1 := (Set.ext_iff.mp hpair v₁).mpr (Or.inl rfl)
    exact ⟨⟨v₁, h1.1⟩, h1.2, htot v₁ h1.2⟩
  · have hv := (Set.ext_iff.mp (segment_ramifiedVerts_one C).1 v).mpr rfl
    exact ⟨⟨v, hv.1⟩, hv.2, htot v hv.2⟩

/-- Pulling back an edge set of `T.layerGraph n` to the `s`-th segment layer
`(segmentIdTower T hweak s).layerGraph n`. -/
noncomputable def restrictToSegmentLayer {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified) (s : SegmentId T.base T.ramified)
    (n : ℕ) (F : Set (T.layerGraph n).Edge) :
    Set ((segmentIdTower T hweak s).layerGraph n).Edge :=
  homEdgeMap ((incHom (layerSeg_hVE T n s)).comp (layerSegBlockIso T hweak s n).toHom) ⁻¹' F

/-- Definition 5.24 (`main.tex:2800-2803`): a subset `I` of 2-segments is admissible at level `n`
if `|I| = |R_n| - 1` and there exists a spanning tree `T_n` of `T.layerGraph n` whose restriction
to `(segmentIdTower T hweak s).layerGraph n` is a spanning tree for every `s ∈ I`. -/
def IsAdmissibleAtLevel {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified) (n : ℕ)
    (I : Set (SegmentId T.base T.ramified)) : Prop :=
  (∀ s ∈ I, s.isLeft = true) ∧
    I.ncard = Nat.card {x : (T.layerGraph n).V | x.1 ∈ T.ramified} - 1 ∧
    ∃ Tn ∈ (T.layerGraph n).toGraph.spanningTreeSets,
      ∀ s ∈ I, restrictToSegmentLayer T hweak s n Tn ∈
        ((segmentIdTower T hweak s).layerGraph n).toGraph.spanningTreeSets

/-- Unfolding characterization of `IsAdmissibleAtLevel`. -/
theorem isAdmissibleAtLevel_def {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hweak : HasWeakSegmentDecomposition T.base T.ramified) (n : ℕ)
    (I : Set (SegmentId T.base T.ramified)) :
    IsAdmissibleAtLevel T hweak n I ↔
      (∀ s ∈ I, s.isLeft = true) ∧
        I.ncard = Nat.card {x : (T.layerGraph n).V | x.1 ∈ T.ramified} - 1 ∧
        ∃ Tn ∈ (T.layerGraph n).toGraph.spanningTreeSets,
          ∀ s ∈ I, restrictToSegmentLayer T hweak s n Tn ∈
            ((segmentIdTower T hweak s).layerGraph n).toGraph.spanningTreeSets := by rfl

private theorem serreGraphIso_mem_spanningTreeSets_iff {Γ Δ : SerreGraph} (e : SerreGraphIso Γ Δ)
    (F : Set Δ.Edge) :
    homEdgeMap e.toHom ⁻¹' F ∈ Γ.toGraph.spanningTreeSets ↔ F ∈ Δ.toGraph.spanningTreeSets := by
  have hLV : Function.LeftInverse e.invHom.mapV e.toHom.mapV := fun v ↦ by
    simpa using congrArg (fun f : Γ.Hom Γ ↦ f.mapV v) e.left_inv
  have hRV : Function.RightInverse e.invHom.mapV e.toHom.mapV := fun v ↦ by
    simpa using congrArg (fun f : Δ.Hom Δ ↦ f.mapV v) e.right_inv
  have hLE : Function.LeftInverse e.invHom.mapE e.toHom.mapE := fun d ↦ by
    simpa using congrArg (fun f : Γ.Hom Γ ↦ f.mapE d) e.left_inv
  have hRE : Function.RightInverse e.invHom.mapE e.toHom.mapE := fun d ↦ by
    simpa using congrArg (fun f : Δ.Hom Δ ↦ f.mapE d) e.right_inv
  let eE : Γ.Edge ≃ Δ.Edge := Equiv.ofBijective (homEdgeMap e.toHom)
    ⟨homEdgeMap_injective e.toHom hLE.injective, fun q ↦ by
      obtain ⟨d, rfl⟩ := Δ.edge_surjective q
      exact ⟨Γ.edge (e.invHom.mapE d), by rw [homEdgeMap_edge, hRE]⟩⟩
  have hiso : Graph.Iso (Γ.toGraph.restrict (homEdgeMap e.toHom ⁻¹' F)) (Δ.toGraph.restrict F) :=
    { vertexEquiv := ⟨fun ⟨v, _⟩ ↦ ⟨e.toHom.mapV v, by simp⟩,
        fun ⟨v, _⟩ ↦ ⟨e.invHom.mapV v, by simp⟩,
        fun ⟨v, _⟩ ↦ Subtype.ext (hLV v), fun ⟨v, _⟩ ↦ Subtype.ext (hRV v)⟩
      edgeEquiv := ⟨fun ⟨q, hq⟩ ↦ ⟨eE q, by
          simp only [Graph.edgeSet_restrict, SerreGraph.edgeSet_toGraph, Set.univ_inter] at hq ⊢
          exact hq⟩,
        fun ⟨q, hq⟩ ↦ ⟨eE.symm q, by
          have hv : homEdgeMap e.toHom (eE.symm q) = q := eE.apply_symm_apply q
          simpa [Graph.edgeSet_restrict, hv] using hq⟩,
        fun ⟨q, _⟩ ↦ Subtype.ext (eE.symm_apply_apply q),
        fun ⟨q, _⟩ ↦ Subtype.ext (eE.apply_symm_apply q)⟩
      map_isLink_iff := fun ⟨q, _⟩ ⟨x, _⟩ ⟨y, _⟩ ↦ by
        change (homEdgeMap e.toHom q ∈ F ∧ Δ.toGraph.IsLink (homEdgeMap e.toHom q)
          (e.toHom.mapV x) (e.toHom.mapV y)) ↔ (homEdgeMap e.toHom q ∈ F ∧ Γ.toGraph.IsLink q x y)
        exact and_congr_right fun _ ↦ homEdgeMap_isLink_iff e.toHom hLV.injective q x y }
  simp only [Graph.mem_spanningTreeSets_iff, Graph.isSpanningTree_def, Graph.isTree_def]
  exact ⟨fun ⟨_, _, hc, hf⟩ ↦ ⟨by simp, Δ.toGraph.restrict_isSpanningSubgraph F,
      hiso.connected_iff.mpr hc, hiso.isForest_iff.mpr hf⟩,
    fun ⟨_, _, hc, hf⟩ ↦ ⟨by simp, Γ.toGraph.restrict_isSpanningSubgraph _,
      hiso.connected_iff.mp hc, hiso.isForest_iff.mp hf⟩⟩

private theorem layer_isTwo_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) (htot : T.IsTotallyRamified) (n : ℕ)
    (s : SegmentId T.base T.ramified) :
    (segBlockPart hconn hR hseg).isTwo s ↔
      (layerBlockPart T hconn hR hseg htot n).isTwo s := by
  change Nat.card {u : T.base.V // u ∈ segmentVerts T.base T.ramified s ∧ u ∈ T.ramified} = 2 ↔
    Nat.card {u : (T.layerGraph n).V // u ∈ layerSegV T n s ∧
      u ∈ ({x : (T.layerGraph n).V | x.1 ∈ T.ramified} : Set _)} = 2
  rw [card_layerSeg_ram T htot n s]

/-- Claim (`main.tex:2813`): for a connected totally ramified branched `ℤ_p`-tower whose base has
a segment decomposition, a segment subset `I` is admissible at level `n` iff it is admissible at
level `0`. -/
theorem isAdmissibleAtLevel_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    [Finite T.base.V] [Finite T.base.E] (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) (htot : T.IsTotallyRamified) (n : ℕ)
    (I : Set (SegmentId T.base T.ramified)) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    IsAdmissibleAtLevel T hweak n I ↔ IsAdmissibleSegmentSet T.base T.ramified I := by
  intro hweak
  have _ : Finite T.base.Edge := Finite.of_surjective T.base.edge T.base.edge_surjective
  have _ : Finite (T.layerGraph n).E :=
    inferInstanceAs (Finite (T.base.E × Multiplicative (ZMod (p ^ n))))
  have _ : Finite (T.layerGraph n).Edge :=
    Finite.of_surjective (T.layerGraph n).edge (T.layerGraph n).edge_surjective
  have _ : Finite (SegmentId T.base T.ramified) := segmentId_finite T.base T.ramified
  let Pn := layerBlockPart T hconn hR hseg htot n
  rw [isAdmissibleSegmentSet_iff_mem_contracted hconn hR hseg,
    BlockPart.contractedGraph_spanningTreeSets_congr (segBlockPart hconn hR hseg) Pn
      (layerRamEquivBase T htot n) (layer_isTwo_iff T hconn hR hseg htot n) (fun _ _ ↦ Iff.rfl) I,
    Pn.mem_contracted_spanningTreeSets_iff ⟨⟨hR.some, 1⟩, hR.some_mem⟩, isAdmissibleAtLevel_def]
  refine and_congr (forall_congr' fun s ↦ imp_congr_right fun _ ↦
      (segBlockPart_isTwo_iff hconn hR hseg s).symm.trans
        (layer_isTwo_iff T hconn hR hseg htot n s))
    (and_congr Iff.rfl (exists_congr fun Tn ↦ and_congr_right fun _ ↦
      forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_))
  have hcomp : restrictToSegmentLayer T hweak s n Tn =
      homEdgeMap (layerSegBlockIso T hweak s n).toHom ⁻¹' (Pn.restrict Tn s) := by
    ext q; obtain ⟨d, rfl⟩ := ((segmentIdTower T hweak s).layerGraph n).edge_surjective q
    change homEdgeMap
        ((incHom (layerSeg_hVE T n s)).comp (layerSegBlockIso T hweak s n).toHom) _ ∈ Tn ↔
      incEdge (layerSeg_hVE T n s) (homEdgeMap (layerSegBlockIso T hweak s n).toHom _) ∈ Tn
    rw [homEdgeMap_edge, homEdgeMap_edge, incEdge, homEdgeMap_edge, SerreGraph.Hom.comp_mapE]; rfl
  rw [hcomp]; exact serreGraphIso_mem_spanningTreeSets_iff (layerSegBlockIso T hweak s n) _

/-- Theorem 5.23: for any totally ramified branched `ℤ_p`-tower over
a finite connected graph with segment decomposition (allowing arbitrary voltages), the spanning
tree count of the `n`-th layer `T.layerGraph n` is given by the sum over base-admissible sets `I`
of the product of segment-layer spanning-tree counts on `I` and segment-layer segmental forest
counts off `I`. -/
theorem spanningTreeCount_layerGraph_eq_sum_admissible {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.V] [Fintype T.base.E]
    (hconn : T.base.Connected) (hR : T.ramified.Nonempty)
    (hseg : HasSegmentDecomposition T.base T.ramified) (htot : T.IsTotallyRamified) (n : ℕ) :
    let hweak := ((hasSegmentDecomposition_iff_weak_and_covered T.base T.ramified).mp hseg).1
    (T.layerGraph n).toGraph.spanningTreeCount =
      ∑ I ∈ (Finset.univ : Finset (Finset (SegmentId T.base T.ramified))).filter
          (fun I : Finset (SegmentId T.base T.ramified) ↦
            IsAdmissibleSegmentSet T.base T.ramified (I : Set _)),
        (∏ s ∈ I, ((segmentIdTower T hweak s).layerGraph n).toGraph.spanningTreeCount) *
        (∏ s ∈ Finset.univ \ I,
          segmentalForestCount ((segmentIdTower T hweak s).layerGraph n)
            {x | x.1 ∈ (segmentIdTower T hweak s).ramified}) := by
  intro hweak; classical
  have _ : Finite (T.layerGraph n).Edge :=
    Finite.of_surjective (T.layerGraph n).edge (T.layerGraph n).edge_surjective
  have _ : Finite T.base.Edge := Finite.of_surjective T.base.edge T.base.edge_surjective
  let Pn := layerBlockPart T hconn hR hseg htot n
  have hadm : ∀ I : Finset (SegmentId T.base T.ramified),
      I ∈ (Finset.univ : Finset (Finset (SegmentId T.base T.ramified))).filter
        (fun I : Finset (SegmentId T.base T.ramified) ↦
          IsAdmissibleSegmentSet T.base T.ramified (I : Set _)) ↔
        (I : Set (SegmentId T.base T.ramified)) ∈ Pn.contractedGraph.spanningTreeSets := fun I ↦ by
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ I)]
    exact (isAdmissibleSegmentSet_iff_mem_contracted hconn hR hseg (I : Set _)).trans
      (BlockPart.contractedGraph_spanningTreeSets_congr (segBlockPart hconn hR hseg) Pn
        (layerRamEquivBase T htot n) (layer_isTwo_iff T hconn hR hseg htot n) (fun _ _ ↦ Iff.rfl) _)
  rw [Pn.spanningTreeCount_eq_sum ⟨⟨hR.some, 1⟩, hR.some_mem⟩ _ hadm]
  refine Finset.sum_congr rfl fun I _ ↦ congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun s _ ↦
      (spanningTreeCount_congr_iso (layerSegBlockIso T hweak s n)).symm)
    (Finset.prod_congr rfl fun s _ ↦ ?_)
  have himg : (layerSegBlockIso T hweak s n).toHom.mapV ''
      {x : ((segmentIdTower T hweak s).layerGraph n).V |
        x.1 ∈ (segmentIdTower T hweak s).ramified} = Pn.blockRam s := by
    ext ⟨⟨v, q⟩, hv⟩
    refine ⟨fun ⟨⟨⟨u, _⟩, _⟩, huR, hEq⟩ ↦ ?_,
      fun hvR ↦ ⟨⟨⟨v, hv⟩, (segLayer_inertia_eq T hweak s n ⟨v, hv⟩).symm ▸ q⟩, hvR,
        Subtype.ext (Sigma.ext rfl (by
          have h := segLayer_inertia_eq T hweak s n ⟨v, hv⟩
          change HEq (h ▸ (h.symm ▸ q)) q; cases h; rfl))⟩⟩
    have huv : u = v := congrArg (fun z : (Pn.block s).V ↦ z.1.1) hEq
    change v ∈ T.ramified
    exact huv ▸ huR
  rw [← himg]; exact (segmentalForestCount_congr_iso (layerSegBlockIso T hweak s n) _).symm

end LayerDecomposition

end Papers.arxiv_2508_15677
