module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Aldo Procacci, "On the
   independent set polynomial of graphs and claw-free graphs", arXiv:2505.22766 (v2),
   https://arxiv.org/abs/2505.22766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Partition Schemes and the Penrose Identity

Formalization of edge-set representations of connected subgraphs, trees, forests, partition
schemes, and the Penrose identity for finite simple graphs, following Fialho and Procacci
(arXiv:2505.22766v2). Main results include unique connected edge-component decomposition
(`edgeComponents_biUnion_eq`), Euler's formula for forests
(`card_edgeVertices_eq_add_forestComponentCount`), the Penrose identity (`penrose_identity`,
`penrose_identity_complex`), and existence of partition schemes for every finite simple graph
via the minimal-tree (Kruskal) construction (`minimalTreePartitionScheme`,
`nonempty_partitionScheme`) and an explicit witness on `K₂` (`k2PartitionScheme`).
All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_22766

open SimpleGraph

section ConnectedSubsets

variable {V : Type*}

theorem loopless_of_subset_edgeSet {G : SimpleGraph V} {E : Finset (Sym2 V)}
    (h : (E : Set (Sym2 V)) ⊆ G.edgeSet) : ∀ e ∈ E, ¬e.IsDiag :=
  fun _ he ↦ G.not_isDiag_of_mem_edgeSet (h he)

/-- The collection `C_𝕍` of connected vertex subsets of `G` with cardinality at least `2`. -/
noncomputable def connectedSubsets [Fintype V] (G : SimpleGraph V) : Finset (Finset V) := by
  classical exact Finset.univ.filter fun R : Finset V ↦
    (G.induce (R : Set V)).Connected ∧ 2 ≤ R.card

theorem connectedSubsets_def [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun R : Finset V ↦ (G.induce (R : Set V)).Connected ∧ 2 ≤ R.card] :
    connectedSubsets G =
      Finset.univ.filter fun R : Finset V ↦ (G.induce (R : Set V)).Connected ∧ 2 ≤ R.card := by
  classical ext R; simp [connectedSubsets]

@[simp]
theorem mem_connectedSubsets [Fintype V] {G : SimpleGraph V} {R : Finset V} :
    R ∈ connectedSubsets G ↔ (G.induce (R : Set V)).Connected ∧ 2 ≤ R.card := by
  classical simp [connectedSubsets]

end ConnectedSubsets

section VertexSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertex support `V_E` of a finite edge set `E`. -/
def edgeVertices (E : Finset (Sym2 V)) : Finset V := Finset.univ.filter fun x ↦ ∃ e ∈ E, x ∈ e

theorem edgeVertices_def (E : Finset (Sym2 V)) :
    edgeVertices E = Finset.univ.filter fun x ↦ ∃ e ∈ E, x ∈ e := by rfl

@[simp]
theorem mem_edgeVertices {E : Finset (Sym2 V)} {x : V} :
    x ∈ edgeVertices E ↔ ∃ e ∈ E, x ∈ e := by simp [edgeVertices]

@[simp]
theorem edgeVertices_empty : edgeVertices (∅ : Finset (Sym2 V)) = ∅ := by ext x; simp

@[simp]
theorem edgeVertices_union (E₁ E₂ : Finset (Sym2 V)) :
    edgeVertices (E₁ ∪ E₂) = edgeVertices E₁ ∪ edgeVertices E₂ := by
  ext x; simp only [mem_edgeVertices, Finset.mem_union]; aesop

theorem edgeVertices_mono {E₁ E₂ : Finset (Sym2 V)} (h : E₁ ⊆ E₂) :
    edgeVertices E₁ ⊆ edgeVertices E₂ := fun _ hx ↦
  let ⟨e, he, hxe⟩ := mem_edgeVertices.mp hx; mem_edgeVertices.mpr ⟨e, h he, hxe⟩

theorem edgeVertices_biUnion {ι : Type*} (s : Finset ι) (f : ι → Finset (Sym2 V)) :
    edgeVertices (s.biUnion f) = s.biUnion fun i ↦ edgeVertices (f i) := by
  ext x; simp only [mem_edgeVertices, Finset.mem_biUnion]; aesop

@[simp]
theorem edgeVertices_singleton_mk (u v : V) :
    edgeVertices ({s(u, v)} : Finset (Sym2 V)) = {u, v} := by ext x; simp

theorem edgeVertices_singleton {e : Sym2 V} (he : ¬e.IsDiag) :
    (edgeVertices ({e} : Finset (Sym2 V))).card = 2 := by
  induction e using Sym2.ind with
  | _ u v => rw [edgeVertices_singleton_mk, Finset.card_pair]; simpa [Sym2.mk_isDiag_iff] using he

theorem two_le_card_edgeVertices_of_nonempty {E : Finset (Sym2 V)}
    (hloopless : ∀ e ∈ E, ¬e.IsDiag) (hE : E.Nonempty) : 2 ≤ (edgeVertices E).card := by
  obtain ⟨e, he⟩ := hE
  calc 2 = (edgeVertices ({e} : Finset (Sym2 V))).card :=
        (edgeVertices_singleton (hloopless e he)).symm
    _ ≤ (edgeVertices E).card :=
        Finset.card_le_card (edgeVertices_mono (Finset.singleton_subset_iff.mpr he))

/-- The subgraph `G|_E` with vertex set `edgeVertices E` and edge set `E` (stripped of loops). -/
def edgeGraph (E : Finset (Sym2 V)) : SimpleGraph (edgeVertices E) :=
  (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce (edgeVertices E : Set V)

theorem edgeGraph_def (E : Finset (Sym2 V)) :
    edgeGraph E =
      (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).induce (edgeVertices E : Set V) := by rfl

@[simp]
theorem edgeGraph_adj {E : Finset (Sym2 V)} {u v : edgeVertices E} :
    (edgeGraph E).Adj u v ↔ s(u.1, v.1) ∈ E ∧ u.1 ≠ v.1 := by
  simp [edgeGraph, SimpleGraph.fromEdgeSet_adj]

private theorem ncard_edgeSet_of_adj_iff {R : Finset V} {E : Finset (Sym2 V)} {K : SimpleGraph R}
    (hloopless : ∀ e ∈ E, ¬e.IsDiag) (hvert : edgeVertices E ⊆ R)
    (hadj : ∀ a b : R, K.Adj a b ↔ s(a.1, b.1) ∈ E ∧ a.1 ≠ b.1) : K.edgeSet.ncard = E.card := by
  let f : K.edgeSet → E := fun ⟨s, hs⟩ ↦
    ⟨s.map Subtype.val, by induction s using Sym2.ind with | _ a b => exact ((hadj a b).mp hs).1⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun _ _ h ↦ Subtype.ext
      (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h)), fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have ha : a ∈ R := hvert (mem_edgeVertices.mpr ⟨s(a, b), he, by simp⟩)
      have hb : b ∈ R := hvert (mem_edgeVertices.mpr ⟨s(a, b), he, by simp⟩)
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hloopless s(a, b) he
      exact ⟨⟨s(⟨a, ha⟩, ⟨b, hb⟩), (hadj ⟨a, ha⟩ ⟨b, hb⟩).mpr ⟨he, hab⟩⟩, Subtype.ext rfl⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hf_bij),
    Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem ncard_edgeSet_edgeGraph {E : Finset (Sym2 V)} (hloopless : ∀ e ∈ E, ¬e.IsDiag) :
    (edgeGraph E).edgeSet.ncard = E.card :=
  ncard_edgeSet_of_adj_iff hloopless Finset.Subset.rfl fun _ _ ↦ edgeGraph_adj

private theorem nonempty_of_connected_edgeGraph {E : Finset (Sym2 V)}
    (hconn : (edgeGraph E).Connected) : E.Nonempty :=
  let ⟨⟨_, hx⟩⟩ := hconn.nonempty; let ⟨e, he, _⟩ := mem_edgeVertices.mp hx; ⟨e, he⟩

private theorem edgeVertices_eq_of_connected_adj {R : Finset V} {E : Finset (Sym2 V)}
    {K : SimpleGraph R} (hcard : 2 ≤ R.card) (hconn : K.Connected) (hvert : edgeVertices E ⊆ R)
    (hadj : ∀ a b : R, K.Adj a b → s(a.1, b.1) ∈ E) : edgeVertices E = R := by
  refine Finset.Subset.antisymm hvert fun w hw ↦ ?_
  obtain ⟨z, hz, hne⟩ := Finset.exists_mem_ne (by omega : 1 < R.card) w
  obtain ⟨p⟩ := hconn.preconnected ⟨w, hw⟩ ⟨z, hz⟩
  exact mem_edgeVertices.mpr ⟨s(w, p.snd.1), hadj _ _
    (p.adj_snd (Walk.not_nil_of_ne fun heq ↦ hne (congrArg Subtype.val heq).symm)), by simp⟩

private theorem connected_edgeGraph_of_subset {E₁ E₂ : Finset (Sym2 V)} (hsub : E₁ ⊆ E₂)
    (hvert : edgeVertices E₁ = edgeVertices E₂) (hconn : (edgeGraph E₁).Connected) :
    (edgeGraph E₂).Connected := by
  let φ : edgeGraph E₁ →g edgeGraph E₂ :=
    { toFun := fun u ↦ ⟨u.1, hvert ▸ u.2⟩
      map_rel' := fun h ↦
        edgeGraph_adj.mpr ⟨hsub (edgeGraph_adj.mp h).1, (edgeGraph_adj.mp h).2⟩ }
  exact { preconnected := fun u v ↦
            (hconn.preconnected ⟨u.1, hvert.symm ▸ u.2⟩ ⟨v.1, hvert.symm ▸ v.2⟩).map φ
          nonempty := ⟨φ hconn.nonempty.some⟩ }

/-- The edge set `𝔼|_R` of edges of `G` with both endpoints in `R`. -/
noncomputable def inducedEdges (G : SimpleGraph V) (R : Finset V) : Finset (Sym2 V) := by
  classical exact Finset.univ.filter fun e ↦ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ R

theorem inducedEdges_def (G : SimpleGraph V) (R : Finset V)
    [DecidablePred fun e : Sym2 V ↦ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ R] :
    inducedEdges G R = Finset.univ.filter fun e ↦ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ R := by
  classical ext e; simp [inducedEdges]

@[simp]
theorem mem_inducedEdges {G : SimpleGraph V} {R : Finset V} {e : Sym2 V} :
    e ∈ inducedEdges G R ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ R := by
  classical simp [inducedEdges]

theorem subset_edgeSet_of_subset_inducedEdges {G : SimpleGraph V} {R : Finset V}
    {E : Finset (Sym2 V)} (h : E ⊆ inducedEdges G R) : (E : Set (Sym2 V)) ⊆ G.edgeSet :=
  fun _ he ↦ (mem_inducedEdges.mp (h he)).1

theorem edgeVertices_subset_of_subset_inducedEdges {G : SimpleGraph V} {R : Finset V}
    {E : Finset (Sym2 V)} (h : E ⊆ inducedEdges G R) : edgeVertices E ⊆ R := fun _ hx ↦
  let ⟨_, he, hxe⟩ := mem_edgeVertices.mp hx; (mem_inducedEdges.mp (h he)).2 _ hxe

theorem subset_inducedEdges_iff {G : SimpleGraph V} {R : Finset V} {E : Finset (Sym2 V)} :
    E ⊆ inducedEdges G R ↔ (E : Set (Sym2 V)) ⊆ G.edgeSet ∧ edgeVertices E ⊆ R :=
  ⟨fun h ↦ ⟨subset_edgeSet_of_subset_inducedEdges h,
      edgeVertices_subset_of_subset_inducedEdges h⟩,
   fun ⟨hE, hR⟩ _ he ↦
      mem_inducedEdges.mpr ⟨hE he, fun _ hx ↦ hR (mem_edgeVertices.mpr ⟨_, he, hx⟩)⟩⟩

/-- The collection `𝒞_R` of spanning connected edge subsets of `𝔼|_R`. -/
noncomputable def spanningConnectedEdges (G : SimpleGraph V) (R : Finset V) :
    Finset (Finset (Sym2 V)) := by
  classical exact (inducedEdges G R).powerset.filter fun E ↦
    edgeVertices E = R ∧ (edgeGraph E).Connected

theorem spanningConnectedEdges_def (G : SimpleGraph V) (R : Finset V)
    [DecidablePred fun E : Finset (Sym2 V) ↦ edgeVertices E = R ∧ (edgeGraph E).Connected] :
    spanningConnectedEdges G R =
      (inducedEdges G R).powerset.filter
        fun E ↦ edgeVertices E = R ∧ (edgeGraph E).Connected := by
  classical ext E; simp [spanningConnectedEdges]

@[simp]
theorem mem_spanningConnectedEdges {G : SimpleGraph V} {R : Finset V} {E : Finset (Sym2 V)} :
    E ∈ spanningConnectedEdges G R ↔
      E ⊆ inducedEdges G R ∧ edgeVertices E = R ∧ (edgeGraph E).Connected := by
  classical simp [spanningConnectedEdges]

/-- The collection `𝒯_R` of spanning tree edge subsets of `𝔼|_R`. -/
noncomputable def spanningTreeEdges (G : SimpleGraph V) (R : Finset V) :
    Finset (Finset (Sym2 V)) :=
  (spanningConnectedEdges G R).filter fun τ ↦ τ.card + 1 = R.card

theorem spanningTreeEdges_def (G : SimpleGraph V) (R : Finset V) :
    spanningTreeEdges G R =
      (spanningConnectedEdges G R).filter fun τ ↦ τ.card + 1 = R.card := by rfl

@[simp]
theorem mem_spanningTreeEdges {G : SimpleGraph V} {R : Finset V} {τ : Finset (Sym2 V)} :
    τ ∈ spanningTreeEdges G R ↔ τ ∈ spanningConnectedEdges G R ∧ τ.card + 1 = R.card := by
  simp [spanningTreeEdges]

/-- Every edge set in `spanningTreeEdges G R` induces a tree on its vertex support. -/
theorem isTree_of_mem_spanningTreeEdges {G : SimpleGraph V} {R : Finset V} {τ : Finset (Sym2 V)}
    (hτ : τ ∈ spanningTreeEdges G R) : (edgeGraph τ).IsTree := by
  obtain ⟨hconn, hcard⟩ := mem_spanningTreeEdges.mp hτ
  obtain ⟨hsub, hvert, hgc⟩ := mem_spanningConnectedEdges.mp hconn
  rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hgc, ?_⟩
  rw [Nat.card_coe_set_eq, ncard_edgeSet_edgeGraph
    (loopless_of_subset_edgeSet (subset_edgeSet_of_subset_inducedEdges hsub)),
    hcard, ← hvert, Nat.card_eq_fintype_card, Fintype.card_coe]

end VertexSupport

section TreesAndForests

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Predicate characterizing a nontrivial tree edge set in `G`. -/
def IsTreeEdgeSet (G : SimpleGraph V) (τ : Finset (Sym2 V)) : Prop :=
  (τ : Set (Sym2 V)) ⊆ G.edgeSet ∧ τ.Nonempty ∧ (edgeGraph τ).Connected ∧
    (edgeVertices τ).card = τ.card + 1

theorem isTreeEdgeSet_def (G : SimpleGraph V) (τ : Finset (Sym2 V)) :
    IsTreeEdgeSet G τ = ((τ : Set (Sym2 V)) ⊆ G.edgeSet ∧ τ.Nonempty ∧ (edgeGraph τ).Connected ∧
      (edgeVertices τ).card = τ.card + 1) := by rfl

@[simp]
theorem isTreeEdgeSet_iff {G : SimpleGraph V} {τ : Finset (Sym2 V)} :
    IsTreeEdgeSet G τ ↔ (τ : Set (Sym2 V)) ⊆ G.edgeSet ∧ τ.Nonempty ∧ (edgeGraph τ).Connected ∧
      (edgeVertices τ).card = τ.card + 1 := by rfl

theorem IsTreeEdgeSet.subset_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    {τ : Finset (Sym2 V)} (hτ : IsTreeEdgeSet G τ) : τ ⊆ G.edgeFinset :=
  fun _ he ↦ G.mem_edgeFinset.mpr (hτ.1 he)

/-- Membership in `spanningTreeEdges G R` is equivalent to being a tree edge set with vertex
support `R`. -/
theorem mem_spanningTreeEdges_iff_isTreeEdgeSet {G : SimpleGraph V} {R : Finset V}
    {τ : Finset (Sym2 V)} :
    τ ∈ spanningTreeEdges G R ↔ IsTreeEdgeSet G τ ∧ edgeVertices τ = R := by
  refine ⟨fun hτ ↦ ?_, fun ⟨⟨hsub, _, hgc, hcard⟩, hvert⟩ ↦ mem_spanningTreeEdges.mpr
    ⟨mem_spanningConnectedEdges.mpr ⟨subset_inducedEdges_iff.mpr ⟨hsub, hvert.subset⟩,
      hvert, hgc⟩, by rw [← hvert]; omega⟩⟩
  obtain ⟨hconn, hcard⟩ := mem_spanningTreeEdges.mp hτ
  obtain ⟨hsub, hvert, hgc⟩ := mem_spanningConnectedEdges.mp hconn
  exact ⟨⟨subset_edgeSet_of_subset_inducedEdges hsub,
    nonempty_of_connected_edgeGraph hgc, hgc, by rw [hvert]; omega⟩, hvert⟩

/-- The vertex support of any tree edge set lies in `connectedSubsets G`. -/
theorem edgeVertices_mem_connectedSubsets_of_isTreeEdgeSet {G : SimpleGraph V}
    {τ : Finset (Sym2 V)} (hτ : IsTreeEdgeSet G τ) : edgeVertices τ ∈ connectedSubsets G := by
  obtain ⟨hsub, hne, hgc, _⟩ := hτ
  let φ : edgeGraph τ →g G.induce (edgeVertices τ : Set V) :=
    { toFun := id, map_rel' := fun hadj ↦ hsub (edgeGraph_adj.mp hadj).1 }
  exact mem_connectedSubsets.mpr
    ⟨{ preconnected := fun u v ↦ (hgc.preconnected u v).map φ, nonempty := hgc.nonempty },
      two_le_card_edgeVertices_of_nonempty (loopless_of_subset_edgeSet hsub) hne⟩

/-- The finset `𝔗_𝔾` of all nontrivial tree edge sets in `G`. -/
noncomputable def treeEdgeSets (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical exact Finset.univ.filter fun τ ↦ IsTreeEdgeSet G τ

theorem treeEdgeSets_def (G : SimpleGraph V)
    [DecidablePred fun τ : Finset (Sym2 V) ↦ IsTreeEdgeSet G τ] :
    treeEdgeSets G = Finset.univ.filter fun τ ↦ IsTreeEdgeSet G τ := by
  classical ext τ; simp [treeEdgeSets]

@[simp]
theorem mem_treeEdgeSets {G : SimpleGraph V} {τ : Finset (Sym2 V)} :
    τ ∈ treeEdgeSets G ↔ IsTreeEdgeSet G τ := by classical simp [treeEdgeSets]

/-- The edge subset of `E` lying in a connected component `C` of `edgeGraph E`. -/
noncomputable def edgeComponent (E : Finset (Sym2 V)) (C : (edgeGraph E).ConnectedComponent) :
    Finset (Sym2 V) := by
  classical exact E.filter fun e ↦
    ∀ x ∈ e, ∀ (hx : x ∈ edgeVertices E), (⟨x, hx⟩ : edgeVertices E) ∈ C

theorem edgeComponent_def (E : Finset (Sym2 V)) (C : (edgeGraph E).ConnectedComponent)
    [DecidablePred fun e : Sym2 V ↦
      ∀ x ∈ e, ∀ (hx : x ∈ edgeVertices E), (⟨x, hx⟩ : edgeVertices E) ∈ C] :
    edgeComponent E C =
      E.filter fun e ↦ ∀ x ∈ e, ∀ (hx : x ∈ edgeVertices E), (⟨x, hx⟩ : edgeVertices E) ∈ C := by
  classical ext e; simp [edgeComponent]

@[simp]
theorem mem_edgeComponent {E : Finset (Sym2 V)} {C : (edgeGraph E).ConnectedComponent}
    {e : Sym2 V} :
    e ∈ edgeComponent E C ↔
      e ∈ E ∧ ∀ x ∈ e, ∀ (hx : x ∈ edgeVertices E), (⟨x, hx⟩ : edgeVertices E) ∈ C := by
  classical simp [edgeComponent]

private theorem mem_edgeComponent_of_mem {E : Finset (Sym2 V)} (hloopless : ∀ e ∈ E, ¬e.IsDiag)
    {C : (edgeGraph E).ConnectedComponent} {e : Sym2 V} (he : e ∈ E) {x : V} (hx : x ∈ e)
    (hxv : x ∈ edgeVertices E) (hxC : (⟨x, hxv⟩ : edgeVertices E) ∈ C) :
    e ∈ edgeComponent E C := by
  refine mem_edgeComponent.mpr ⟨he, fun y hy hyv ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hloopless s(u, v) he
    have hu : u ∈ edgeVertices E := mem_edgeVertices.mpr ⟨s(u, v), he, by simp⟩
    have hv : v ∈ edgeVertices E := mem_edgeVertices.mpr ⟨s(u, v), he, by simp⟩
    have hcomp : (⟨u, hu⟩ : edgeVertices E) ∈ C ↔ (⟨v, hv⟩ : edgeVertices E) ∈ C :=
      C.mem_supp_congr_adj (edgeGraph_adj.mpr ⟨he, huv⟩)
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto

private theorem mem_edgeVertices_edgeComponent {E : Finset (Sym2 V)}
    (hloopless : ∀ e ∈ E, ¬e.IsDiag) (C : (edgeGraph E).ConnectedComponent) (x : V) :
    x ∈ edgeVertices (edgeComponent E C) ↔
      ∃ hx : x ∈ edgeVertices E, (⟨x, hx⟩ : edgeVertices E) ∈ C := by
  refine ⟨fun hx ↦ ?_, fun ⟨hxv, hxC⟩ ↦ ?_⟩
  · obtain ⟨e, he, hxe⟩ := mem_edgeVertices.mp hx; obtain ⟨heE, hC⟩ := mem_edgeComponent.mp he
    exact ⟨mem_edgeVertices.mpr ⟨e, heE, hxe⟩, hC x hxe _⟩
  · obtain ⟨e, heE, hxe⟩ := mem_edgeVertices.mp hxv
    exact mem_edgeVertices.mpr ⟨e, mem_edgeComponent_of_mem hloopless heE hxe hxv hxC, hxe⟩

private noncomputable def edgeGraphComponentIso {E : Finset (Sym2 V)}
    (hloopless : ∀ e ∈ E, ¬e.IsDiag) (C : (edgeGraph E).ConnectedComponent) :
    edgeGraph (edgeComponent E C) ≃g C.toSimpleGraph where
  toFun u := let h := (mem_edgeVertices_edgeComponent hloopless C u.1).mp u.2; ⟨⟨u.1, h.1⟩, h.2⟩
  invFun u := ⟨u.1.1, (mem_edgeVertices_edgeComponent hloopless C u.1.1).mpr ⟨u.1.2, u.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    simp only [edgeGraph_adj]
    refine ⟨fun ⟨he, hne⟩ ↦ ?_, fun ⟨he, hne⟩ ↦ ⟨(mem_edgeComponent.mp he).1, hne⟩⟩
    have hu := (mem_edgeVertices_edgeComponent hloopless C u.1).mp u.2
    exact ⟨mem_edgeComponent_of_mem hloopless he (by simp) hu.1 hu.2, hne⟩

/-- The finset of connected edge components of `E`. -/
noncomputable def edgeComponents (E : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) :=
  have : Fintype (edgeGraph E).ConnectedComponent := Fintype.ofFinite _
  Finset.univ.image (edgeComponent E)

theorem edgeComponents_def (E : Finset (Sym2 V)) :
    edgeComponents E =
      (have : Fintype (edgeGraph E).ConnectedComponent := Fintype.ofFinite _;
        Finset.univ.image (edgeComponent E)) := by rfl

@[simp]
theorem mem_edgeComponents {E E' : Finset (Sym2 V)} :
    E' ∈ edgeComponents E ↔ ∃ C : (edgeGraph E).ConnectedComponent, edgeComponent E C = E' := by
  simp [edgeComponents]

@[simp]
theorem edgeComponents_empty : edgeComponents (∅ : Finset (Sym2 V)) = ∅ := by
  ext E'; simp only [mem_edgeComponents, Finset.notMem_empty, iff_false, not_exists]
  intro C; obtain ⟨⟨_, hx⟩, _⟩ := C.nonempty_supp; simp at hx

/-- Every loopless edge set equals the union of its connected edge components. -/
theorem biUnion_edgeComponents {E : Finset (Sym2 V)} (hloopless : ∀ e ∈ E, ¬e.IsDiag) :
    (edgeComponents E).biUnion id = E := by
  ext e; simp only [Finset.mem_biUnion, mem_edgeComponents, id_eq]
  refine ⟨fun ⟨_, ⟨_, rfl⟩, he⟩ ↦ (mem_edgeComponent.mp he).1, fun he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ edgeVertices E := mem_edgeVertices.mpr ⟨s(u, v), he, by simp⟩
    let C := (edgeGraph E).connectedComponentMk ⟨u, hu⟩
    exact ⟨edgeComponent E C, ⟨C, rfl⟩, mem_edgeComponent_of_mem hloopless he (by simp) hu
      ConnectedComponent.connectedComponentMk_mem⟩

/-- Distinct connected edge components of a loopless edge set have disjoint vertex supports. -/
theorem pairwiseDisjoint_edgeVertices_edgeComponents {E : Finset (Sym2 V)}
    (hloopless : ∀ e ∈ E, ¬e.IsDiag) :
    (edgeComponents E : Set (Finset (Sym2 V))).PairwiseDisjoint edgeVertices := by
  intro E₁ hE₁ E₂ hE₂ hne
  obtain ⟨C₁, rfl⟩ := mem_edgeComponents.mp hE₁; obtain ⟨C₂, rfl⟩ := mem_edgeComponents.mp hE₂
  exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨_, h₁⟩ := (mem_edgeVertices_edgeComponent hloopless C₁ x).mp hx₁
    obtain ⟨_, h₂⟩ := (mem_edgeVertices_edgeComponent hloopless C₂ x).mp hx₂
    exact hne (congrArg (edgeComponent E)
      (((ConnectedComponent.mem_supp_iff _ _).mp h₁).symm.trans
        ((ConnectedComponent.mem_supp_iff _ _).mp h₂)))

/-- Distinct connected edge components of a loopless edge set are edge-disjoint. -/
theorem pairwiseDisjoint_edgeComponents {E : Finset (Sym2 V)} (hloopless : ∀ e ∈ E, ¬e.IsDiag) :
    (edgeComponents E : Set (Finset (Sym2 V))).PairwiseDisjoint id := by
  intro E₁ hE₁ E₂ hE₂ hne
  exact Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have hu₁ : u ∈ edgeVertices E₁ := mem_edgeVertices.mpr ⟨s(u, v), he₁, by simp⟩
      have hu₂ : u ∈ edgeVertices E₂ := mem_edgeVertices.mpr ⟨s(u, v), he₂, by simp⟩
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_edgeVertices_edgeComponents hloopless hE₁ hE₂ hne) hu₁ hu₂

/-- Every connected edge component of a loopless edge set is nonempty and connected. -/
theorem edgeComponents_connected {E E' : Finset (Sym2 V)} (hloopless : ∀ e ∈ E, ¬e.IsDiag)
    (hE' : E' ∈ edgeComponents E) : E'.Nonempty ∧ (edgeGraph E').Connected := by
  obtain ⟨C, rfl⟩ := mem_edgeComponents.mp hE'
  have hconn := (edgeGraphComponentIso hloopless C).connected_iff.mpr C.connected_toSimpleGraph
  exact ⟨nonempty_of_connected_edgeGraph hconn, hconn⟩

/-- Uniqueness of the connected-component decomposition: a family `𝒞` of connected edge sets with
pairwise disjoint vertex supports is recovered as `edgeComponents (𝒞.biUnion id)`. -/
theorem edgeComponents_biUnion_eq {𝒞 : Finset (Finset (Sym2 V))}
    (hconn : ∀ E' ∈ 𝒞, (edgeGraph E').Connected)
    (hdisj : (𝒞 : Set (Finset (Sym2 V))).PairwiseDisjoint edgeVertices) :
    edgeComponents (𝒞.biUnion id) = 𝒞 := by
  set E := 𝒞.biUnion id
  have hwalk_stay : ∀ {E' : Finset (Sym2 V)}, E' ∈ 𝒞 →
      ∀ {u v : edgeVertices E}, (edgeGraph E).Walk u v →
        u.1 ∈ edgeVertices E' → v.1 ∈ edgeVertices E' := by
    intro E' hE' u v p; induction p with
    | nil => exact id
    | @cons a b _ hadj _ ih =>
      intro ha; apply ih
      obtain ⟨E'', hE'', he''⟩ := Finset.mem_biUnion.mp (edgeGraph_adj.mp hadj).1
      have heq : E'' = E' := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj hE'' hE' hne)
          (mem_edgeVertices.mpr ⟨s(a.1, b.1), he'', by simp⟩) ha
      exact mem_edgeVertices.mpr ⟨s(a.1, b.1), heq ▸ he'', by simp⟩
  have hcomp_eq : ∀ {E' : Finset (Sym2 V)}, E' ∈ 𝒞 →
      ∀ {x₀ : V} (hx₀' : x₀ ∈ edgeVertices E') (hx₀ : x₀ ∈ edgeVertices E),
        edgeComponent E ((edgeGraph E).connectedComponentMk ⟨x₀, hx₀⟩) = E' := by
    intro E' hE' x₀ hx₀' hx₀
    have hsub : E' ⊆ E := Finset.subset_biUnion_of_mem id hE'
    have hmemC : ∀ (x : V) (hx : x ∈ edgeVertices E),
        (⟨x, hx⟩ : edgeVertices E) ∈ (edgeGraph E).connectedComponentMk ⟨x₀, hx₀⟩ ↔
          x ∈ edgeVertices E' := by
      intro x hx
      change (⟨x, hx⟩ : edgeVertices E) ∈ ((edgeGraph E).connectedComponentMk ⟨x₀, hx₀⟩).supp ↔ _
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      refine ⟨fun ⟨p⟩ ↦ hwalk_stay hE' p.reverse hx₀', fun hx' ↦ ?_⟩
      let φ : edgeGraph E' →g edgeGraph E :=
        { toFun := fun u ↦ ⟨u.1, edgeVertices_mono hsub u.2⟩
          map_rel' := fun h ↦ edgeGraph_adj.mpr ⟨hsub (edgeGraph_adj.mp h).1,
            (edgeGraph_adj.mp h).2⟩ }
      exact ((hconn E' hE').preconnected ⟨x, hx'⟩ ⟨x₀, hx₀'⟩).map φ
    ext e
    refine ⟨fun he ↦ ?_, fun he' ↦ mem_edgeComponent.mpr ⟨hsub he', fun x hx hxE ↦
      (hmemC x hxE).mpr (mem_edgeVertices.mpr ⟨e, he', hx⟩)⟩⟩
    obtain ⟨heE, hC⟩ := mem_edgeComponent.mp he
    obtain ⟨E'', hE'', he''⟩ := Finset.mem_biUnion.mp heE
    induction e using Sym2.ind with
    | _ u v =>
      have huE : u ∈ edgeVertices E := mem_edgeVertices.mpr ⟨s(u, v), heE, by simp⟩
      have heq : E'' = E' := by
        by_contra hne; exact Finset.disjoint_left.mp (hdisj hE'' hE' hne)
          (mem_edgeVertices.mpr ⟨s(u, v), he'', by simp⟩) ((hmemC u huE).mp (hC u (by simp) huE))
      exact heq ▸ he''
  ext E'; refine ⟨fun hE' ↦ ?_, fun hE' ↦ ?_⟩
  · obtain ⟨C, rfl⟩ := mem_edgeComponents.mp hE'; obtain ⟨⟨x₀, hx₀⟩, hC⟩ := C.nonempty_supp
    have hx₀_bi : x₀ ∈ 𝒞.biUnion edgeVertices := by rwa [← edgeVertices_biUnion]
    obtain ⟨E'', hE'', hx₀''⟩ := Finset.mem_biUnion.mp hx₀_bi
    rw [← (ConnectedComponent.mem_supp_iff C _).mp hC, hcomp_eq hE'' hx₀'' hx₀]; exact hE''
  · obtain ⟨⟨x₀, hx₀'⟩⟩ := (hconn E' hE').nonempty
    exact mem_edgeComponents.mpr ⟨(edgeGraph E).connectedComponentMk
      ⟨x₀, edgeVertices_mono (Finset.subset_biUnion_of_mem id hE') hx₀'⟩, hcomp_eq hE' hx₀' _⟩

theorem edgeComponents_of_connected {E : Finset (Sym2 V)} (hconn : (edgeGraph E).Connected) :
    edgeComponents E = {E} := by
  simpa using edgeComponents_biUnion_eq (𝒞 := {E}) (by simpa using hconn) (by simp)

/-- Predicate characterizing a forest edge set in `G` (possibly empty). -/
def IsForestEdgeSet (G : SimpleGraph V) (F : Finset (Sym2 V)) : Prop :=
  (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ τ ∈ edgeComponents F, IsTreeEdgeSet G τ

theorem isForestEdgeSet_def (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    IsForestEdgeSet G F =
      ((F : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ τ ∈ edgeComponents F, IsTreeEdgeSet G τ) := by rfl

theorem isForestEdgeSet_iff {G : SimpleGraph V} {F : Finset (Sym2 V)} :
    IsForestEdgeSet G F ↔
      (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ τ ∈ edgeComponents F, IsTreeEdgeSet G τ := by rfl

theorem IsForestEdgeSet.subset_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    {F : Finset (Sym2 V)} (hF : IsForestEdgeSet G F) : F ⊆ G.edgeFinset :=
  fun _ he ↦ G.mem_edgeFinset.mpr (hF.1 he)

@[simp]
theorem isForestEdgeSet_empty (G : SimpleGraph V) : IsForestEdgeSet G ∅ := by
  simp [IsForestEdgeSet]

theorem isForestEdgeSet_of_isTreeEdgeSet {G : SimpleGraph V} {τ : Finset (Sym2 V)}
    (hτ : IsTreeEdgeSet G τ) : IsForestEdgeSet G τ := by
  refine ⟨hτ.1, fun τ' hτ' ↦ ?_⟩
  rw [edgeComponents_of_connected hτ.2.2.1, Finset.mem_singleton] at hτ'; exact hτ' ▸ hτ

/-- The finset `𝔉_𝔾` of all forest edge sets in `G`. -/
noncomputable def forestEdgeSets (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical exact Finset.univ.filter fun F ↦ IsForestEdgeSet G F

theorem forestEdgeSets_def (G : SimpleGraph V)
    [DecidablePred fun F : Finset (Sym2 V) ↦ IsForestEdgeSet G F] :
    forestEdgeSets G = Finset.univ.filter fun F ↦ IsForestEdgeSet G F := by
  classical ext F; simp [forestEdgeSets]

@[simp]
theorem mem_forestEdgeSets {G : SimpleGraph V} {F : Finset (Sym2 V)} :
    F ∈ forestEdgeSets G ↔ IsForestEdgeSet G F := by classical simp [forestEdgeSets]

/-- The number `‖F‖` of nontrivial connected components of an edge set `F`. -/
noncomputable def forestComponentCount (F : Finset (Sym2 V)) : ℕ := (edgeComponents F).card

theorem forestComponentCount_def (F : Finset (Sym2 V)) :
    forestComponentCount F = (edgeComponents F).card := by rfl

@[simp]
theorem forestComponentCount_empty : forestComponentCount (∅ : Finset (Sym2 V)) = 0 := by
  simp [forestComponentCount]

/-- Euler's formula for forests: `|V_F| = |F| + ‖F‖`. -/
theorem card_edgeVertices_eq_add_forestComponentCount {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : IsForestEdgeSet G F) : (edgeVertices F).card = F.card + forestComponentCount F := by
  have hloopless := loopless_of_subset_edgeSet hF.1
  have hF_eq : F = (edgeComponents F).biUnion id := (biUnion_edgeComponents hloopless).symm
  have hV_card : (edgeVertices F).card = ∑ τ ∈ edgeComponents F, (edgeVertices τ).card := by
    conv_lhs => rw [hF_eq, edgeVertices_biUnion]
    exact Finset.card_biUnion (pairwiseDisjoint_edgeVertices_edgeComponents hloopless)
  have hF_card : F.card = ∑ τ ∈ edgeComponents F, τ.card := by
    conv_lhs => rw [hF_eq]
    exact Finset.card_biUnion (pairwiseDisjoint_edgeComponents hloopless)
  rw [hV_card, hF_card, forestComponentCount_def]
  calc ∑ τ ∈ edgeComponents F, (edgeVertices τ).card
      = ∑ τ ∈ edgeComponents F, (τ.card + 1) := Finset.sum_congr rfl fun τ hτ ↦ (hF.2 τ hτ).2.2.2
    _ = (∑ τ ∈ edgeComponents F, τ.card) + (edgeComponents F).card := by
        simp [Finset.sum_add_distrib]

/-- A tree edge set is precisely a forest edge set with one connected component. -/
theorem isTreeEdgeSet_iff_isForestEdgeSet_and_one {G : SimpleGraph V} {F : Finset (Sym2 V)} :
    IsTreeEdgeSet G F ↔ IsForestEdgeSet G F ∧ forestComponentCount F = 1 := by
  refine ⟨fun hF ↦ ⟨isForestEdgeSet_of_isTreeEdgeSet hF, by
    rw [forestComponentCount_def, edgeComponents_of_connected hF.2.2.1, Finset.card_singleton]⟩,
    fun ⟨hF, hone⟩ ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := Finset.card_eq_one.mp hone
  have hEq : F = τ := by rw [← biUnion_edgeComponents (loopless_of_subset_edgeSet hF.1), hτ]; simp
  exact hEq ▸ hF.2 τ (hτ ▸ Finset.mem_singleton_self τ)

end TreesAndForests

section PartitionSchemeDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Boolean interval `[E, E']` of spanning connected edge sets on `R` between `E` and `E'`. -/
noncomputable def edgeInterval (G : SimpleGraph V) (R : Finset V) (E E' : Finset (Sym2 V)) :
    Finset (Finset (Sym2 V)) :=
  (spanningConnectedEdges G R).filter fun E'' ↦ E ⊆ E'' ∧ E'' ⊆ E'

theorem edgeInterval_def (G : SimpleGraph V) (R : Finset V) (E E' : Finset (Sym2 V)) :
    edgeInterval G R E E' =
      (spanningConnectedEdges G R).filter fun E'' ↦ E ⊆ E'' ∧ E'' ⊆ E' := by rfl

@[simp]
theorem mem_edgeInterval {G : SimpleGraph V} {R : Finset V} {E E' E'' : Finset (Sym2 V)} :
    E'' ∈ edgeInterval G R E E' ↔
      E'' ∈ spanningConnectedEdges G R ∧ E ⊆ E'' ∧ E'' ⊆ E' := by simp [edgeInterval]

/-- When `E, E' ∈ spanningConnectedEdges G R`, `edgeInterval G R E E'` coincides with the Boolean
interval `Finset.Icc E E'`. -/
theorem edgeInterval_eq_Icc {G : SimpleGraph V} {R : Finset V} {E E' : Finset (Sym2 V)}
    (hE : E ∈ spanningConnectedEdges G R) (hE' : E' ∈ spanningConnectedEdges G R) :
    edgeInterval G R E E' = Finset.Icc E E' := by
  obtain ⟨_, hVE, hconnE⟩ := mem_spanningConnectedEdges.mp hE
  obtain ⟨hsubE', hVE', _⟩ := mem_spanningConnectedEdges.mp hE'
  ext E''; simp only [mem_edgeInterval, Finset.mem_Icc, and_iff_right_iff_imp]; rintro ⟨h1, h2⟩
  have hVE'' : edgeVertices E'' = R :=
    Finset.Subset.antisymm (hVE' ▸ edgeVertices_mono h2) (hVE ▸ edgeVertices_mono h1)
  exact mem_spanningConnectedEdges.mpr
    ⟨h2.trans hsubE', hVE'', connected_edgeGraph_of_subset h1 (hVE.trans hVE''.symm) hconnE⟩

/-- A partition scheme on a finite simple graph `G`. -/
structure PartitionScheme (G : SimpleGraph V) where
  /-- The underlying map `m : 𝔉_𝔾 → 𝒫(𝔼)`. -/
  toFun : Finset (Sym2 V) → Finset (Sym2 V)
  /-- Every forest is mapped to a subset of the edges of `G`. -/
  map_subset_edgeSet : ∀ F ∈ forestEdgeSets G, (toFun F : Set (Sym2 V)) ⊆ G.edgeSet
  /-- The empty forest maps to the empty edge set. -/
  map_empty : toFun ∅ = ∅
  /-- Every tree is contained in its image. -/
  subset_map_tree : ∀ τ ∈ treeEdgeSets G, τ ⊆ toFun τ
  /-- The image of a tree has the same vertex support as the tree. -/
  edgeVertices_map_tree : ∀ τ ∈ treeEdgeSets G, edgeVertices (toFun τ) = edgeVertices τ
  /-- For each `R ∈ connectedSubsets G`, the intervals `[τ, m(τ)]` partition `𝒞_R`. -/
  partition_cover : ∀ R ∈ connectedSubsets G, ∀ E ∈ spanningConnectedEdges G R,
    ∃! τ ∈ spanningTreeEdges G R, E ∈ edgeInterval G R τ (toFun τ)
  /-- On any forest, the map acts as the union over its tree components. -/
  map_forest : ∀ F ∈ forestEdgeSets G, toFun F = (edgeComponents F).biUnion toFun

/-- Coercion of a partition scheme to its underlying map on finite edge sets. -/
instance instCoeFunPartitionScheme {G : SimpleGraph V} :
    CoeFun (PartitionScheme G) (fun _ ↦ Finset (Sym2 V) → Finset (Sym2 V)) where
  coe := PartitionScheme.toFun

theorem PartitionScheme.map_subset_edgeFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    (m : PartitionScheme G) {F : Finset (Sym2 V)} (hF : F ∈ forestEdgeSets G) :
    m.toFun F ⊆ G.edgeFinset := fun _ he ↦ G.mem_edgeFinset.mpr (m.map_subset_edgeSet F hF he)

/-- For any spanning tree `τ` on `R`, `m.toFun τ` lies in `spanningConnectedEdges G R`. -/
theorem PartitionScheme.map_mem_spanningConnectedEdges {G : SimpleGraph V} (m : PartitionScheme G)
    {R : Finset V} {τ : Finset (Sym2 V)} (hτ : τ ∈ spanningTreeEdges G R) :
    m.toFun τ ∈ spanningConnectedEdges G R := by
  obtain ⟨hTree, hVR⟩ := mem_spanningTreeEdges_iff_isTreeEdgeSet.mp hτ
  have hτT : τ ∈ treeEdgeSets G := mem_treeEdgeSets.mpr hTree
  have hτF : τ ∈ forestEdgeSets G :=
    mem_forestEdgeSets.mpr (isForestEdgeSet_of_isTreeEdgeSet hTree)
  have hvert := m.edgeVertices_map_tree τ hτT
  exact mem_spanningConnectedEdges.mpr
    ⟨subset_inducedEdges_iff.mpr ⟨m.map_subset_edgeSet τ hτF, (hvert.trans hVR).subset⟩,
      hvert.trans hVR,
      connected_edgeGraph_of_subset (m.subset_map_tree τ hτT) hvert.symm hTree.2.2.1⟩

/-- The spanning trees on `R` fixed by the partition scheme `m`. -/
noncomputable def PartitionScheme.invSpanningTrees {G : SimpleGraph V} (m : PartitionScheme G)
    (R : Finset V) : Finset (Finset (Sym2 V)) :=
  (spanningTreeEdges G R).filter fun τ ↦ m.toFun τ = τ

theorem PartitionScheme.invSpanningTrees_def {G : SimpleGraph V} (m : PartitionScheme G)
    (R : Finset V) :
    m.invSpanningTrees R = (spanningTreeEdges G R).filter fun τ ↦ m.toFun τ = τ := by rfl

@[simp]
theorem PartitionScheme.mem_invSpanningTrees {G : SimpleGraph V} (m : PartitionScheme G)
    {R : Finset V} {τ : Finset (Sym2 V)} :
    τ ∈ m.invSpanningTrees R ↔ τ ∈ spanningTreeEdges G R ∧ m.toFun τ = τ := by
  simp [invSpanningTrees]

/-- The forests of `G` whose tree components are all fixed by the partition scheme `m`. -/
noncomputable def PartitionScheme.invForests {G : SimpleGraph V} (m : PartitionScheme G) :
    Finset (Finset (Sym2 V)) :=
  (forestEdgeSets G).filter fun F ↦ ∀ τ ∈ edgeComponents F, m.toFun τ = τ

theorem PartitionScheme.invForests_def {G : SimpleGraph V} (m : PartitionScheme G) :
    m.invForests = (forestEdgeSets G).filter fun F ↦ ∀ τ ∈ edgeComponents F, m.toFun τ = τ := by
  rfl

@[simp]
theorem PartitionScheme.mem_invForests {G : SimpleGraph V} (m : PartitionScheme G)
    {F : Finset (Sym2 V)} :
    F ∈ m.invForests ↔ F ∈ forestEdgeSets G ∧ ∀ τ ∈ edgeComponents F, m.toFun τ = τ := by
  simp [invForests]

/-- A forest belongs to `m.invForests` if and only if it is fixed as a whole by `m`. -/
theorem PartitionScheme.mem_invForests_iff_map_eq {G : SimpleGraph V} (m : PartitionScheme G)
    {F : Finset (Sym2 V)} : F ∈ m.invForests ↔ F ∈ forestEdgeSets G ∧ m.toFun F = F := by
  rw [mem_invForests]; refine and_congr_right fun hF ↦ ?_
  have hForest := mem_forestEdgeSets.mp hF
  have hloopless := loopless_of_subset_edgeSet hForest.1
  refine ⟨fun hfix ↦ by
    rw [m.map_forest F hF, Finset.biUnion_congr rfl (t₂ := id) fun τ hτ ↦ hfix τ hτ,
      biUnion_edgeComponents hloopless], fun hEq τ hτ ↦ ?_⟩
  have hτT : τ ∈ treeEdgeSets G := mem_treeEdgeSets.mpr (hForest.2 τ hτ)
  refine Finset.Subset.antisymm (fun e he ↦ ?_) (m.subset_map_tree τ hτT)
  have heF : e ∈ (edgeComponents F).biUnion id := by
    rw [biUnion_edgeComponents hloopless, ← hEq, m.map_forest F hF]
    exact Finset.mem_biUnion.mpr ⟨τ, hτ, he⟩
  obtain ⟨τ', hτ', he'⟩ := Finset.mem_biUnion.mp heF
  induction e using Sym2.ind with
  | _ u v =>
    have hu : u ∈ edgeVertices τ :=
      m.edgeVertices_map_tree τ hτT ▸ mem_edgeVertices.mpr ⟨s(u, v), he, by simp⟩
    have hτeq : τ' = τ := by
      by_contra hne; exact Finset.disjoint_left.mp
        (pairwiseDisjoint_edgeVertices_edgeComponents hloopless hτ' hτ hne)
        (mem_edgeVertices.mpr ⟨s(u, v), he', by simp⟩) hu
    exact hτeq ▸ he'

end PartitionSchemeDef

section PenroseIdentity

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem sum_neg_one_pow_edgeInterval {G : SimpleGraph V} (m : PartitionScheme G)
    {R : Finset V} {τ : Finset (Sym2 V)} (hτ : τ ∈ spanningTreeEdges G R) :
    ∑ E ∈ edgeInterval G R τ (m.toFun τ), (-1 : ℤ) ^ E.card =
      if m.toFun τ = τ then (-1 : ℤ) ^ (R.card - 1) else 0 := by
  have hτ_card : τ.card = R.card - 1 := by have := (mem_spanningTreeEdges.mp hτ).2; omega
  have hsub : τ ⊆ m.toFun τ :=
    m.subset_map_tree τ (mem_treeEdgeSets.mpr (mem_spanningTreeEdges_iff_isTreeEdgeSet.mp hτ).1)
  rw [edgeInterval_eq_Icc (mem_spanningTreeEdges.mp hτ).1 (m.map_mem_spanningConnectedEdges hτ)]
  have hsum :
      ∑ E ∈ Finset.Icc τ (m.toFun τ), (-1 : ℤ) ^ E.card =
        ∑ S ∈ (m.toFun τ \ τ).powerset, (-1 : ℤ) ^ τ.card * (-1 : ℤ) ^ S.card :=
    Finset.sum_bij (fun E _ ↦ E \ τ)
      (fun _ hE ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.mem_Icc.mp hE).2 Finset.Subset.rfl))
      (fun _ hE₁ _ hE₂ hEq ↦ by
        rw [← Finset.union_sdiff_of_subset (Finset.mem_Icc.mp hE₁).1,
          ← Finset.union_sdiff_of_subset (Finset.mem_Icc.mp hE₂).1, hEq])
      (fun S hS ↦ by
        have hS' := Finset.mem_powerset.mp hS
        exact ⟨τ ∪ S, Finset.mem_Icc.mpr ⟨Finset.subset_union_left,
          Finset.union_subset hsub (hS'.trans Finset.sdiff_subset)⟩,
          Finset.union_sdiff_cancel_left
            (Finset.disjoint_of_subset_right hS' disjoint_sdiff_self_right)⟩)
      (fun E hE ↦ by
        rw [← pow_add, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.mem_Icc.mp hE).1])
  rw [hsum, ← Finset.mul_sum, Finset.sum_powerset_neg_one_pow_card, hτ_card]
  have hiff : m.toFun τ \ τ = ∅ ↔ m.toFun τ = τ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ Finset.Subset.antisymm h hsub, fun h ↦ by rw [h]⟩
  simp [hiff]

/-- The Penrose identity over `ℤ`. -/
theorem penrose_identity (G : SimpleGraph V) (m : PartitionScheme G) {R : Finset V}
    (hR : R ∈ connectedSubsets G) :
    ∑ E ∈ spanningConnectedEdges G R, (-1 : ℤ) ^ E.card =
      (-1 : ℤ) ^ (R.card - 1) * ((m.invSpanningTrees R).card : ℤ) := by
  have hcover : (spanningTreeEdges G R).biUnion (fun τ ↦ edgeInterval G R τ (m.toFun τ)) =
      spanningConnectedEdges G R := by
    ext E; simp only [Finset.mem_biUnion]
    refine ⟨fun ⟨_, _, hE⟩ ↦ (mem_edgeInterval.mp hE).1, fun hE ↦ ?_⟩
    obtain ⟨τ, ⟨hτ, hEτ⟩, _⟩ := m.partition_cover R hR E hE; exact ⟨τ, hτ, hEτ⟩
  have hdisj : (spanningTreeEdges G R : Set (Finset (Sym2 V))).PairwiseDisjoint
      (fun τ ↦ edgeInterval G R τ (m.toFun τ)) :=
    fun τ₁ hτ₁ τ₂ hτ₂ hne ↦ Finset.disjoint_left.mpr fun E hE₁ hE₂ ↦ by
      obtain ⟨_, _, huniq⟩ := m.partition_cover R hR E (mem_edgeInterval.mp hE₁).1
      exact hne ((huniq τ₁ ⟨hτ₁, hE₁⟩).trans (huniq τ₂ ⟨hτ₂, hE₂⟩).symm)
  rw [← hcover, Finset.sum_biUnion hdisj]
  calc ∑ τ ∈ spanningTreeEdges G R, ∑ E ∈ edgeInterval G R τ (m.toFun τ), (-1 : ℤ) ^ E.card
      = ∑ τ ∈ spanningTreeEdges G R, if m.toFun τ = τ then (-1 : ℤ) ^ (R.card - 1) else 0 :=
        Finset.sum_congr rfl fun τ hτ ↦ sum_neg_one_pow_edgeInterval m hτ
    _ = ∑ τ ∈ m.invSpanningTrees R, (-1 : ℤ) ^ (R.card - 1) := by
        rw [PartitionScheme.invSpanningTrees_def, Finset.sum_filter]
    _ = (-1 : ℤ) ^ (R.card - 1) * ((m.invSpanningTrees R).card : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The Penrose identity over an arbitrary commutative ring. -/
theorem penrose_identity_ring {A : Type*} [CommRing A] (G : SimpleGraph V) (m : PartitionScheme G)
    {R : Finset V} (hR : R ∈ connectedSubsets G) :
    ∑ E ∈ spanningConnectedEdges G R, (-1 : A) ^ E.card =
      (-1 : A) ^ (R.card - 1) * ((m.invSpanningTrees R).card : A) := by
  simpa using congrArg (Int.cast : ℤ → A) (penrose_identity G m hR)

/-- The Penrose identity over `ℂ`. -/
theorem penrose_identity_complex (G : SimpleGraph V) (m : PartitionScheme G) {R : Finset V}
    (hR : R ∈ connectedSubsets G) :
    ∑ E ∈ spanningConnectedEdges G R, (-1 : ℂ) ^ E.card =
      (-1 : ℂ) ^ (R.card - 1) * ((m.invSpanningTrees R).card : ℂ) :=
  penrose_identity_ring G m hR

end PenroseIdentity

section EdgeWeights

variable {V : Type*}

private def edgeWeight (idx : Sym2 V ↪ ℕ) (E : Finset (Sym2 V)) : ℕ := ∑ e ∈ E, 2 ^ idx e

private theorem sum_two_pow_lt {S : Finset ℕ} {n : ℕ} (h : ∀ k ∈ S, k < n) :
    ∑ k ∈ S, 2 ^ k < 2 ^ n := by
  have hrange : ∀ m, (∑ k ∈ Finset.range m, 2 ^ k) + 1 = 2 ^ m := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have hle := Finset.sum_le_sum_of_subset (f := (2 ^ ·)) fun k hk ↦ Finset.mem_range.mpr (h k hk)
  have := hrange n; omega

private theorem sum_two_pow_injective {A B : Finset ℕ}
    (h : ∑ a ∈ A, 2 ^ a = ∑ b ∈ B, 2 ^ b) : A = B := by
  by_contra hne
  have hdiff : (A \ B ∪ B \ A).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
      Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.Subset.antisymm hemp.1 hemp.2)
  obtain ⟨m, hm, hmax⟩ : ∃ m ∈ A \ B ∪ B \ A, ∀ k ∈ A \ B ∪ B \ A, k ≤ m :=
    ⟨(A \ B ∪ B \ A).max' hdiff, Finset.max'_mem _ hdiff, fun k hk ↦ Finset.le_max' _ k hk⟩
  wlog hmA : m ∈ A \ B generalizing A B with H
  · exact H h.symm (Ne.symm hne) (by rwa [Finset.union_comm])
      (by simpa [Finset.union_comm] using hm)
      (fun k hk ↦ hmax k (by simpa [Finset.union_comm] using hk))
      ((Finset.mem_union.mp hm).resolve_left hmA)
  have hA : (∑ a ∈ A \ B, 2 ^ a) + ∑ a ∈ A ∩ B, 2 ^ a = ∑ a ∈ A, 2 ^ a := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : (∑ b ∈ B \ A, 2 ^ b) + ∑ b ∈ B ∩ A, 2 ^ b = ∑ b ∈ B, 2 ^ b := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  rw [Finset.inter_comm] at hB
  have hlt : ∑ b ∈ B \ A, 2 ^ b < 2 ^ m := sum_two_pow_lt fun k hk ↦
    lt_of_le_of_ne (hmax k (Finset.mem_union_right _ hk)) fun heq ↦
      (Finset.mem_sdiff.mp hmA).2 (Finset.mem_sdiff.mp (heq ▸ hk)).1
  have hge : 2 ^ m ≤ ∑ a ∈ A \ B, 2 ^ a := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmA
  omega

private theorem edgeWeight_injective (idx : Sym2 V ↪ ℕ) :
    Function.Injective (edgeWeight idx) := by
  intro E₁ E₂ hEq
  have himg : E₁.image idx = E₂.image idx := sum_two_pow_injective <| by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ idx.injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ idx.injective h)]; exact hEq
  ext e; simpa [Finset.mem_image, idx.injective.eq_iff] using Finset.ext_iff.mp himg (idx e)

private theorem edgeWeight_insert_erase_lt [DecidableEq V] (idx : Sym2 V ↪ ℕ)
    {τ : Finset (Sym2 V)} {e f : Sym2 V} (he : e ∈ τ) (hf : f ∉ τ) (hlt : idx f < idx e) :
    edgeWeight idx (insert f (τ.erase e)) < edgeWeight idx τ := by
  have h1 : edgeWeight idx (insert f (τ.erase e)) = 2 ^ idx f + edgeWeight idx (τ.erase e) :=
    Finset.sum_insert fun h ↦ hf (Finset.mem_of_mem_erase h)
  have h2 : edgeWeight idx τ = 2 ^ idx e + edgeWeight idx (τ.erase e) :=
    (Finset.add_sum_erase τ (fun x ↦ 2 ^ idx x) he).symm
  have hpow : 2 ^ idx f < 2 ^ idx e := Nat.pow_lt_pow_right (by decide) hlt
  omega

end EdgeWeights

section MinimalTreeScheme

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exists_spanningTreeEdges_subset {G : SimpleGraph V} {R : Finset V}
    {E : Finset (Sym2 V)} (hE : E ∈ spanningConnectedEdges G R) :
    ∃ τ ∈ spanningTreeEdges G R, τ ⊆ E := by
  classical
  obtain ⟨hsub, hVR, hconn⟩ := mem_spanningConnectedEdges.mp hE
  have hloopless := loopless_of_subset_edgeSet (subset_edgeSet_of_subset_inducedEdges hsub)
  obtain ⟨T, hTle, hTtree⟩ := hconn.exists_isTree_le
  let τ := E.filter fun e ↦ ∃ (u v : edgeVertices E), T.Adj u v ∧ s(u.1, v.1) = e
  have hτsub : τ ⊆ E := Finset.filter_subset _ _
  have hτV_E : edgeVertices τ = edgeVertices E :=
    edgeVertices_eq_of_connected_adj
      (two_le_card_edgeVertices_of_nonempty hloopless (nonempty_of_connected_edgeGraph hconn))
      hTtree.connected (edgeVertices_mono hτsub)
      fun a b hab ↦ Finset.mem_filter.mpr ⟨(edgeGraph_adj.mp (hTle hab)).1, a, b, hab, rfl⟩
  let φ : edgeGraph τ ≃g T :=
    { toFun := fun u ↦ ⟨u.1, hτV_E ▸ u.2⟩, invFun := fun u ↦ ⟨u.1, hτV_E.symm ▸ u.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {u v} ↦ by
        simp only [edgeGraph_adj]
        refine ⟨fun hadj ↦ ⟨Finset.mem_filter.mpr ⟨(edgeGraph_adj.mp (hTle hadj)).1,
          ⟨u.1, hτV_E ▸ u.2⟩, ⟨v.1, hτV_E ▸ v.2⟩, hadj, rfl⟩,
          (edgeGraph_adj.mp (hTle hadj)).2⟩, fun ⟨hmem, _⟩ ↦ ?_⟩
        obtain ⟨_, a, b, hab, heq⟩ := Finset.mem_filter.mp hmem
        change T.Adj ⟨u.1, hτV_E ▸ u.2⟩ ⟨v.1, hτV_E ▸ v.2⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact (Subtype.ext h1.symm : ⟨u.1, hτV_E ▸ u.2⟩ = a) ▸
            (Subtype.ext h2.symm : ⟨v.1, hτV_E ▸ v.2⟩ = b) ▸ hab
        · exact (Subtype.ext h2.symm : ⟨u.1, hτV_E ▸ u.2⟩ = b) ▸
            (Subtype.ext h1.symm : ⟨v.1, hτV_E ▸ v.2⟩ = a) ▸ hab.symm }
  have hτ_tree : (edgeGraph τ).IsTree := φ.isTree_iff.mpr hTtree
  have hτ_card : τ.card + 1 = R.card := by
    have hnc := hτ_tree.ncard_edgeSet_add_one
    rw [ncard_edgeSet_edgeGraph (fun e he ↦ hloopless e (hτsub he)),
      Nat.card_eq_fintype_card, Fintype.card_coe, hτV_E, hVR] at hnc; exact hnc
  exact ⟨τ, mem_spanningTreeEdges.mpr
    ⟨mem_spanningConnectedEdges.mpr ⟨hτsub.trans hsub, hτV_E.trans hVR, hτ_tree.connected⟩,
      hτ_card⟩, hτsub⟩

private def IsMinSpanningTree (idx : Sym2 V ↪ ℕ) (G : SimpleGraph V) (E τ : Finset (Sym2 V)) :
    Prop :=
  τ ∈ spanningTreeEdges G (edgeVertices E) ∧ τ ⊆ E ∧
    ∀ τ' ∈ spanningTreeEdges G (edgeVertices E), τ' ⊆ E → edgeWeight idx τ ≤ edgeWeight idx τ'

private theorem existsUnique_isMinSpanningTree (idx : Sym2 V ↪ ℕ) {G : SimpleGraph V}
    {R : Finset V} {E : Finset (Sym2 V)} (hE : E ∈ spanningConnectedEdges G R) :
    ∃! τ, IsMinSpanningTree idx G E τ := by
  have hVR : edgeVertices E = R := (mem_spanningConnectedEdges.mp hE).2.1
  let S := (spanningTreeEdges G R).filter (· ⊆ E)
  have hS : S.Nonempty :=
    let ⟨τ, hτ, hsub⟩ := exists_spanningTreeEdges_subset hE; ⟨τ, Finset.mem_filter.mpr ⟨hτ, hsub⟩⟩
  obtain ⟨τ, hτS, hmin⟩ := Finset.exists_min_image S (edgeWeight idx) hS
  obtain ⟨hτ, hτsub⟩ := Finset.mem_filter.mp hτS
  refine ⟨τ, ⟨hVR.symm ▸ hτ, hτsub, fun τ' hτ' hτ'sub ↦
    hmin τ' (Finset.mem_filter.mpr ⟨hVR ▸ hτ', hτ'sub⟩)⟩, fun τ' hτ' ↦ ?_⟩
  exact edgeWeight_injective idx (le_antisymm (hτ'.2.2 τ (hVR.symm ▸ hτ) hτsub)
    (hmin τ' (Finset.mem_filter.mpr ⟨hVR ▸ hτ'.1, hτ'.2.1⟩)))

private theorem exchange_mem_spanningTreeEdges {G : SimpleGraph V} {R : Finset V}
    {τ : Finset (Sym2 V)} (hτ : τ ∈ spanningTreeEdges G R) {x y u v : V} (he : s(x, y) ∈ τ)
    (hf : s(u, v) ∈ inducedEdges G R) (hfτ : s(u, v) ∉ τ)
    (hx : x ∈ edgeVertices τ) (hy : y ∈ edgeVertices τ)
    (hu : u ∈ edgeVertices τ) (hv : v ∈ edgeVertices τ)
    (hnotreach : ¬((edgeGraph τ).deleteEdges {s((⟨x, hx⟩ : edgeVertices τ), ⟨y, hy⟩)}).Reachable
      ⟨u, hu⟩ ⟨v, hv⟩) :
    insert s(u, v) (τ.erase s(x, y)) ∈ spanningTreeEdges G R := by
  obtain ⟨hτC, hτcard⟩ := mem_spanningTreeEdges.mp hτ
  obtain ⟨hτsub, hVR, _⟩ := mem_spanningConnectedEdges.mp hτC
  set τ' := insert s(u, v) (τ.erase s(x, y))
  have hτ'sub : τ' ⊆ inducedEdges G R :=
    Finset.insert_subset_iff.mpr ⟨hf, (Finset.erase_subset _ _).trans hτsub⟩
  have hτ'card : τ'.card = τ.card := by
    rw [Finset.card_insert_of_notMem (fun h ↦ hfτ (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one he]
  let K : SimpleGraph (edgeVertices τ) :=
    (edgeGraph τ).deleteEdges {s((⟨x, hx⟩ : edgeVertices τ), ⟨y, hy⟩)} ⊔
      SimpleGraph.edge ⟨u, hu⟩ ⟨v, hv⟩
  have hK_acyc : K.IsAcyclic :=
    ((isTree_of_mem_spanningTreeEdges hτ).isAcyclic.anti
      (SimpleGraph.deleteEdges_le _)).sup_edge_of_not_reachable hnotreach
  have hK_adj : ∀ a b : edgeVertices τ, K.Adj a b ↔ s(a.1, b.1) ∈ τ' ∧ a.1 ≠ b.1 := by
    intro a b
    simp only [K, SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj,
      edgeGraph_adj, Set.mem_singleton_iff, τ', Finset.mem_insert, Finset.mem_erase]
    have hxy : s(a, b) = s((⟨x, hx⟩ : edgeVertices τ), ⟨y, hy⟩) ↔ s(a.1, b.1) = s(x, y) := by
      simp [Subtype.ext_iff]
    have huv : (a = ⟨u, hu⟩ ∧ b = ⟨v, hv⟩ ∨ a = ⟨v, hv⟩ ∧ b = ⟨u, hu⟩) ↔
        s(a.1, b.1) = s(u, v) := by simp [Subtype.ext_iff]
    have hne : a ≠ b ↔ a.1 ≠ b.1 := not_congr Subtype.ext_iff
    rw [hxy, huv, hne]; tauto
  have hτ'V_le : edgeVertices τ' ⊆ edgeVertices τ :=
    hVR.symm ▸ edgeVertices_subset_of_subset_inducedEdges hτ'sub
  have hK_tree : K.IsTree := by
    rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
    refine ⟨hK_acyc, ?_⟩
    rw [ncard_edgeSet_of_adj_iff (loopless_of_subset_edgeSet
      (subset_edgeSet_of_subset_inducedEdges hτ'sub)) hτ'V_le hK_adj,
      hτ'card, hτcard, Nat.card_eq_fintype_card, Fintype.card_coe, hVR]
  have hτ'V_τ : edgeVertices τ' = edgeVertices τ :=
    edgeVertices_eq_of_connected_adj
      (two_le_card_edgeVertices_of_nonempty
        (loopless_of_subset_edgeSet (subset_edgeSet_of_subset_inducedEdges hτsub)) ⟨s(x, y), he⟩)
      hK_tree.connected hτ'V_le fun a b hab ↦ ((hK_adj a b).mp hab).1
  let φ : edgeGraph τ' ≃g K :=
    { toFun := fun a ↦ ⟨a.1, hτ'V_τ ▸ a.2⟩, invFun := fun a ↦ ⟨a.1, hτ'V_τ.symm ▸ a.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {_ _} ↦ by simp [hK_adj, edgeGraph_adj] }
  exact mem_spanningTreeEdges.mpr
    ⟨mem_spanningConnectedEdges.mpr
      ⟨hτ'sub, hτ'V_τ.trans hVR, φ.connected_iff.mpr hK_tree.connected⟩, by omega⟩

private noncomputable def minTreeMapTree (idx : Sym2 V ↪ ℕ) (G : SimpleGraph V)
    (τ : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical exact
    (inducedEdges G (edgeVertices τ)).filter fun e ↦ IsMinSpanningTree idx G (insert e τ) τ

private theorem mem_minTreeMapTree {idx : Sym2 V ↪ ℕ} {G : SimpleGraph V}
    {τ : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ minTreeMapTree idx G τ ↔
      e ∈ inducedEdges G (edgeVertices τ) ∧ IsMinSpanningTree idx G (insert e τ) τ := by
  classical simp [minTreeMapTree]

private theorem subset_minTreeMapTree (idx : Sym2 V ↪ ℕ) {G : SimpleGraph V} {τ : Finset (Sym2 V)}
    (hτ : IsTreeEdgeSet G τ) : τ ⊆ minTreeMapTree idx G τ := fun e he ↦ by
  refine mem_minTreeMapTree.mpr ⟨mem_inducedEdges.mpr ⟨hτ.1 he, fun x hx ↦
    mem_edgeVertices.mpr ⟨e, he, hx⟩⟩, ?_⟩
  rw [Finset.insert_eq_of_mem he]
  refine ⟨mem_spanningTreeEdges_iff_isTreeEdgeSet.mpr ⟨hτ, rfl⟩, Finset.Subset.rfl,
    fun τ' hτ' hsub ↦ ?_⟩
  have h1 := (mem_spanningTreeEdges.mp hτ').2; have h2 := hτ.2.2.2
  rw [Finset.eq_of_subset_of_card_le hsub (by omega)]

private theorem edgeVertices_minTreeMapTree (idx : Sym2 V ↪ ℕ) {G : SimpleGraph V}
    {τ : Finset (Sym2 V)} (hτ : IsTreeEdgeSet G τ) :
    edgeVertices (minTreeMapTree idx G τ) = edgeVertices τ :=
  Finset.Subset.antisymm
    (edgeVertices_subset_of_subset_inducedEdges fun _ he ↦ (mem_minTreeMapTree.mp he).1)
    (edgeVertices_mono (subset_minTreeMapTree idx hτ))

private theorem isMinSpanningTree_iff_mem_interval (idx : Sym2 V ↪ ℕ) {G : SimpleGraph V}
    {R : Finset V} {E τ : Finset (Sym2 V)} (hE : E ∈ spanningConnectedEdges G R)
    (hτ : τ ∈ spanningTreeEdges G R) :
    IsMinSpanningTree idx G E τ ↔ τ ⊆ E ∧ E ⊆ minTreeMapTree idx G τ := by
  classical
  have hVE : edgeVertices E = R := (mem_spanningConnectedEdges.mp hE).2.1
  have hVτ : edgeVertices τ = R :=
    (mem_spanningConnectedEdges.mp (mem_spanningTreeEdges.mp hτ).1).2.1
  have hEsub : E ⊆ inducedEdges G R := (mem_spanningConnectedEdges.mp hE).1
  refine ⟨fun hmin ↦ ⟨hmin.2.1, fun e he ↦ mem_minTreeMapTree.mpr ⟨hVτ.symm ▸ hEsub he, ?_⟩⟩,
    fun ⟨hτE, hEm⟩ ↦ ?_⟩
  · have hinsV : edgeVertices (insert e τ) = R :=
      Finset.Subset.antisymm (hVE ▸ edgeVertices_mono (Finset.insert_subset he hmin.2.1))
        (hVτ ▸ edgeVertices_mono (Finset.subset_insert e τ))
    exact ⟨hinsV.symm ▸ hτ, Finset.subset_insert e τ, fun τ' hτ' hsub ↦
      hmin.2.2 τ' (hVE.symm ▸ hinsV ▸ hτ') (hsub.trans (Finset.insert_subset he hmin.2.1))⟩
  · obtain ⟨τ', hmin', _⟩ := existsUnique_isMinSpanningTree idx hE
    suffices hEq : τ' = τ by exact hEq ▸ hmin'
    by_contra hne
    have hτ' : τ' ∈ spanningTreeEdges G R := hVE ▸ hmin'.1
    have ⟨e, heτ', heτ⟩ : ∃ e ∈ τ', e ∉ τ := by
      by_contra hall; push Not at hall
      have h1 := (mem_spanningTreeEdges.mp hτ').2; have h2 := (mem_spanningTreeEdges.mp hτ).2
      exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
    have heE : e ∈ E := hmin'.2.1 heτ'
    have hmin_ins : IsMinSpanningTree idx G (insert e τ) τ := (mem_minTreeMapTree.mp (hEm heE)).2
    induction e using Sym2.ind with
    | _ u v =>
      have hτ'C := mem_spanningConnectedEdges.mp (mem_spanningTreeEdges.mp hτ').1
      have huv : u ≠ v := by
        simpa [Sym2.mk_isDiag_iff] using
          loopless_of_subset_edgeSet (subset_edgeSet_of_subset_inducedEdges hτ'C.1) s(u, v) heτ'
      have hu' : u ∈ edgeVertices τ' :=
        hτ'C.2.1.symm ▸ (mem_inducedEdges.mp (hτ'C.1 heτ')).2 u (by simp)
      have hv' : v ∈ edgeVertices τ' :=
        hτ'C.2.1.symm ▸ (mem_inducedEdges.mp (hτ'C.1 heτ')).2 v (by simp)
      have hu : u ∈ edgeVertices τ := hVτ.symm ▸ hτ'C.2.1 ▸ hu'
      have hv : v ∈ edgeVertices τ := hVτ.symm ▸ hτ'C.2.1 ▸ hv'
      let H := (edgeGraph τ').deleteEdges {s((⟨u, hu'⟩ : edgeVertices τ'), ⟨v, hv'⟩)}
      have hnreach : ¬H.Reachable ⟨u, hu'⟩ ⟨v, hv'⟩ :=
        SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_isBridge.mp
          (isTree_of_mem_spanningTreeEdges hτ').isAcyclic (edgeGraph_adj.mpr ⟨heτ', huv⟩))
      let S : Set (edgeVertices τ') := (H.connectedComponentMk ⟨u, hu'⟩).supp
      have hvS : (⟨v, hv'⟩ : edgeVertices τ') ∉ S := fun hmem ↦
        hnreach (ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff _ _).mp hmem)).symm
      obtain ⟨p, hp⟩ := (isTree_of_mem_spanningTreeEdges hτ).existsUnique_path ⟨u, hu⟩ ⟨v, hv⟩
      obtain ⟨d, hd, hda, hdb⟩ := p.exists_boundary_dart
        {w | (⟨w.1, hτ'C.2.1.symm ▸ hVτ ▸ w.2⟩ : edgeVertices τ') ∈ S}
        ConnectedComponent.connectedComponentMk_mem hvS
      set a := d.fst; set b := d.snd
      have hfτ : s(a.1, b.1) ∈ τ := (edgeGraph_adj.mp d.adj).1
      have ha' : a.1 ∈ edgeVertices τ' := hτ'C.2.1.symm ▸ hVτ ▸ a.2
      have hb' : b.1 ∈ edgeVertices τ' := hτ'C.2.1.symm ▸ hVτ ▸ b.2
      have hnreach_ab : ¬H.Reachable ⟨a.1, ha'⟩ ⟨b.1, hb'⟩ := fun hreach ↦
        hdb ((ConnectedComponent.mem_supp_iff _ _).mpr
          ((ConnectedComponent.sound hreach).symm.trans
            ((ConnectedComponent.mem_supp_iff _ _).mp hda)))
      have hfτ' : s(a.1, b.1) ∉ τ' := fun hmem ↦ hnreach_ab (SimpleGraph.Adj.reachable
        ⟨edgeGraph_adj.mpr ⟨hmem, (edgeGraph_adj.mp d.adj).2⟩, fun heq ↦ by
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at heq
          rcases heq.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h1' : a.1 = u := congrArg Subtype.val h1
            have h2' : b.1 = v := congrArg Subtype.val h2
            rw [h1', h2'] at hfτ; exact heτ hfτ
          · have h1' : a.1 = v := congrArg Subtype.val h1
            have h2' : b.1 = u := congrArg Subtype.val h2
            rw [h1', h2', Sym2.eq_swap] at hfτ; exact heτ hfτ⟩)
      have hnreach_uv : ¬((edgeGraph τ).deleteEdges {s(a, b)}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
        rintro ⟨q⟩; let q' := q.toPath
        have hq' : q'.1.mapLe (SimpleGraph.deleteEdges_le _) = p :=
          hp.2 _ (q'.2.mapLe (SimpleGraph.deleteEdges_le _))
        have hmem_p : s(a, b) ∈ p.edges := by
          change d.edge ∈ p.edges
          rw [Walk.edges_eq_map_darts]; exact List.mem_map.mpr ⟨d, hd, rfl⟩
        rw [← hq', Walk.edges_map] at hmem_p
        obtain ⟨e₀, he₀, he₀eq⟩ := List.mem_map.mp hmem_p
        have hnot : e₀ ∉ ({s(a, b)} : Set (Sym2 (edgeVertices τ))) := by
          have h := q'.1.edges_subset_edgeSet he₀
          rw [SimpleGraph.edgeSet_deleteEdges] at h; exact h.2
        exact hnot (by simpa [Hom.coe_ofLE] using he₀eq)
      have hinsV : edgeVertices (insert s(u, v) τ) = R :=
        Finset.Subset.antisymm (hVE ▸ edgeVertices_mono (Finset.insert_subset heE hτE))
          (hVτ ▸ edgeVertices_mono (Finset.subset_insert _ _))
      have hne_idx : idx s(a.1, b.1) ≠ idx s(u, v) := fun h ↦
        heτ ((idx.injective h : s(a.1, b.1) = s(u, v)) ▸ hfτ)
      have hlt_fe : idx s(a.1, b.1) < idx s(u, v) := by
        rcases lt_or_gt_of_ne hne_idx with hlt | hgt
        · exact hlt
        · have h1 := edgeWeight_insert_erase_lt idx hfτ heτ hgt
          have h2 := hmin_ins.2.2 _ (hinsV.symm ▸
            exchange_mem_spanningTreeEdges hτ hfτ (hEsub heE) heτ a.2 b.2 hu hv hnreach_uv)
            (Finset.insert_subset_insert s(u, v) (Finset.erase_subset _ _))
          omega
      have h1 := edgeWeight_insert_erase_lt idx heτ' hfτ' hlt_fe
      have h2 := hmin'.2.2 _ (hVE.symm ▸
        exchange_mem_spanningTreeEdges hτ' heτ' (hEsub (hτE hfτ)) hfτ' hu' hv' ha' hb' hnreach_ab)
        (Finset.insert_subset (hτE hfτ) ((Finset.erase_subset _ _).trans hmin'.2.1))
      omega

/-- The minimal-tree (Kruskal) partition scheme on `G` induced by an edge indexing
`idx : Sym2 V ↪ ℕ`. -/
noncomputable def minimalTreePartitionSchemeOfEmb (idx : Sym2 V ↪ ℕ) (G : SimpleGraph V) :
    PartitionScheme G where
  toFun F := (edgeComponents F).biUnion (minTreeMapTree idx G)
  map_subset_edgeSet F _ e he := by
    obtain ⟨_, _, heτ⟩ := Finset.mem_biUnion.mp he
    exact (mem_inducedEdges.mp (mem_minTreeMapTree.mp heτ).1).1
  map_empty := by simp
  subset_map_tree τ hτ := by
    have hT := mem_treeEdgeSets.mp hτ
    rw [edgeComponents_of_connected hT.2.2.1, Finset.singleton_biUnion]
    exact subset_minTreeMapTree idx hT
  edgeVertices_map_tree τ hτ := by
    have hT := mem_treeEdgeSets.mp hτ
    rw [edgeComponents_of_connected hT.2.2.1, Finset.singleton_biUnion]
    exact edgeVertices_minTreeMapTree idx hT
  partition_cover R _ E hE := by
    obtain ⟨τ, hmin, huniq⟩ := existsUnique_isMinSpanningTree idx hE
    have hVE : edgeVertices E = R := (mem_spanningConnectedEdges.mp hE).2.1
    have hτ : τ ∈ spanningTreeEdges G R := hVE ▸ hmin.1
    have hmap : ∀ τ' ∈ spanningTreeEdges G R,
        (edgeComponents τ').biUnion (minTreeMapTree idx G) = minTreeMapTree idx G τ' :=
      fun τ' hτ' ↦ by
        rw [edgeComponents_of_connected (mem_spanningTreeEdges_iff_isTreeEdgeSet.mp hτ').1.2.2.1,
          Finset.singleton_biUnion]
    refine ⟨τ, ⟨hτ, ?_⟩, fun τ' ⟨hτ', hE'⟩ ↦ ?_⟩
    · rw [hmap τ hτ, mem_edgeInterval]
      exact ⟨hE, (isMinSpanningTree_iff_mem_interval idx hE hτ).mp hmin⟩
    · rw [hmap τ' hτ', mem_edgeInterval] at hE'
      exact huniq τ' ((isMinSpanningTree_iff_mem_interval idx hE hτ').mpr hE'.2)
  map_forest F hF := Finset.biUnion_congr rfl fun τ hτ ↦ by
    rw [edgeComponents_of_connected ((mem_forestEdgeSets.mp hF).2 τ hτ).2.2.1,
      Finset.singleton_biUnion]

/-- The minimal-tree (Kruskal / Whitney broken-circuit) partition scheme on `G` associated to any
linear order on `Sym2 V`. -/
noncomputable def minimalTreePartitionScheme (ord : LinearOrder (Sym2 V)) (G : SimpleGraph V) :
    PartitionScheme G := by
  classical
  let rank : Sym2 V → ℕ := fun e ↦ (Finset.univ.filter fun x ↦ ord.lt x e).card
  have hlt : ∀ {a b : Sym2 V}, ord.lt a b → rank a < rank b := fun {a b} hab ↦
    Finset.card_lt_card
      ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        @lt_trans (Sym2 V) ord.toPreorder _ _ _ (Finset.mem_filter.mp hx).2 hab⟩,
       fun hsub ↦ @lt_irrefl (Sym2 V) ord.toPreorder a
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩))).2⟩
  have hinj : Function.Injective rank := fun a b hab ↦ by
    rcases @lt_trichotomy (Sym2 V) ord a b with h | rfl | h
    · exact absurd hab (ne_of_lt (hlt h))
    · rfl
    · exact absurd hab.symm (ne_of_lt (hlt h))
  exact minimalTreePartitionSchemeOfEmb ⟨rank, hinj⟩ G

/-- Every finite simple graph admits at least one partition scheme. -/
theorem nonempty_partitionScheme (G : SimpleGraph V) : Nonempty (PartitionScheme G) :=
  ⟨minimalTreePartitionSchemeOfEmb
    ((Fintype.equivFin (Sym2 V)).toEmbedding.trans Fin.valEmbedding) G⟩

private theorem k2_edge_subset {E : Finset (Sym2 (Fin 2))}
    (h : (E : Set (Sym2 (Fin 2))) ⊆ (⊤ : SimpleGraph (Fin 2)).edgeSet) :
    E ⊆ {s((0 : Fin 2), (1 : Fin 2))} := fun e he ↦ by
  have hed := h he; induction e using Sym2.ind with
  | _ a b => have hab : a ≠ b := by simpa using hed
             fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]

/-- Explicit partition scheme witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`), where the identity map
already satisfies all partition-scheme axioms. -/
noncomputable def k2PartitionScheme : PartitionScheme (⊤ : SimpleGraph (Fin 2)) where
  toFun := id
  map_subset_edgeSet F hF := (mem_forestEdgeSets.mp hF).1
  map_empty := rfl
  subset_map_tree _ _ := Finset.Subset.rfl
  edgeVertices_map_tree _ _ := rfl
  partition_cover R hR E hE := by
    have hRcard : R.card = 2 := le_antisymm (by simpa using Finset.card_le_univ R)
      (mem_connectedSubsets.mp hR).2
    have hEcard : E.card = 1 := by
      have hpos : 1 ≤ E.card := Finset.one_le_card.mpr
        (nonempty_of_connected_edgeGraph (mem_spanningConnectedEdges.mp hE).2.2)
      have hle : E.card ≤ 1 := by
        simpa using Finset.card_le_card (k2_edge_subset
          (subset_edgeSet_of_subset_inducedEdges (mem_spanningConnectedEdges.mp hE).1))
      omega
    refine ⟨E, ⟨mem_spanningTreeEdges.mpr ⟨hE, by omega⟩,
      mem_edgeInterval.mpr ⟨hE, Finset.Subset.rfl, Finset.Subset.rfl⟩⟩, fun τ ⟨_, hτE⟩ ↦
      Finset.Subset.antisymm (mem_edgeInterval.mp hτE).2.1 (mem_edgeInterval.mp hτE).2.2⟩
  map_forest F hF := (biUnion_edgeComponents (loopless_of_subset_edgeSet
    (mem_forestEdgeSets.mp hF).1)).symm

/-- On `K₂`, `k2PartitionScheme` fixes the unique spanning tree on `Finset.univ`. -/
theorem card_invSpanningTrees_k2 :
    (k2PartitionScheme.invSpanningTrees Finset.univ).card = 1 := by
  have hmem : ({s((0 : Fin 2), (1 : Fin 2))} : Finset (Sym2 (Fin 2))) ∈
      k2PartitionScheme.invSpanningTrees Finset.univ := by
    rw [PartitionScheme.mem_invSpanningTrees]
    refine ⟨mem_spanningTreeEdges.mpr ⟨mem_spanningConnectedEdges.mpr ⟨?_, ?_, ?_⟩, by simp⟩, rfl⟩
    · intro e he; rw [Finset.mem_singleton.mp he]; simp [mem_inducedEdges]
    · ext x; fin_cases x <;> simp
    · refine { preconnected := fun ⟨u, _⟩ ⟨v, _⟩ ↦ ?_, nonempty := ⟨⟨0, by simp⟩⟩ }
      fin_cases u <;> fin_cases v
      · exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by simp)
      · exact SimpleGraph.Adj.reachable (by simp [Sym2.eq_swap])
      · exact SimpleGraph.Reachable.refl _
  have heq : k2PartitionScheme.invSpanningTrees Finset.univ =
      {({s((0 : Fin 2), (1 : Fin 2))} : Finset (Sym2 (Fin 2)))} := by
    ext τ; simp only [Finset.mem_singleton]
    refine ⟨fun hτ ↦ ?_, fun h ↦ h ▸ hmem⟩
    have hsp := (PartitionScheme.mem_invSpanningTrees _).mp hτ |>.1
    have hsub := k2_edge_subset (subset_edgeSet_of_subset_inducedEdges
      (mem_spanningConnectedEdges.mp (mem_spanningTreeEdges.mp hsp).1).1)
    have hcard : τ.card = 1 := by have := (mem_spanningTreeEdges.mp hsp).2; simpa using this
    exact Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
  rw [heq, Finset.card_singleton]

end MinimalTreeScheme

end Papers.arxiv_2505_22766
