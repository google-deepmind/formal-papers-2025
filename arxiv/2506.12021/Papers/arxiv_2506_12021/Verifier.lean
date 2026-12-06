module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giordano Colli, "Monitoring graph edges via
   shortest paths: computational complexity and approximation algorithms", arXiv:2506.12021,
   https://arxiv.org/abs/2506.12021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12021.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Leaf Lemmas and Polynomial-Time MEG-Set Verification (`arXiv:2506.12021`)

Recalls Lemma 4.1 (`\label{leafLemma}`, `main.tex:136-158`) and Lemma 4.2
(`\label{superiorLeafLemma}`, `main.tex:161-174`) from `PaperLib.SimpleGraph`, and implements the
polynomial-time edge-monitoring test and `MEG-check` verifier (`main.tex:283-313`), proving that
both `MEGSet` and `ConnectedMEGSet` lie in `NP` (`Cslib.Complexity.NP`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2506_12021.bfsStep`, `Papers.arxiv_2506_12021.bfsReach`: polynomial-time
  BFS distance-layer computation on `Cslib.Complexity.Graph`.
* `Papers.arxiv_2506_12021.deleteEdgeGraph`: executable edge deletion on `Graph`.
* `Papers.arxiv_2506_12021.edgeMonitoredBool`: executable distance-increase edge-monitoring test.
* `Papers.arxiv_2506_12021.isMEGSetBool`, `Papers.arxiv_2506_12021.isConnectedBool`,
  `Papers.arxiv_2506_12021.megCheck`: polynomial-time verification of MEG-sets (`MEG-check`).

## Main results

* `Papers.arxiv_2506_12021.leafLemma`: Lemma 4.1 (`main.tex:136-158`).
* `Papers.arxiv_2506_12021.superiorLeafLemma`: Lemma 4.2 (`main.tex:161-174`).
* `Papers.arxiv_2506_12021.edgeMonitoredBool_eq_true_iff`,
  `Papers.arxiv_2506_12021.computableInPolyTime_edgeMonitoredBool`: correctness and
  polynomial-time computability of the distance-increase edge-monitoring test.
* `Papers.arxiv_2506_12021.megCheck_eq_true_iff`,
  `Papers.arxiv_2506_12021.computableInPolyTime_megCheck`: correctness and polynomial-time
  computability of `MEG-check`.
* `Papers.arxiv_2506_12021.MEGSet_mem_NP`, `Papers.arxiv_2506_12021.ConnectedMEGSet_mem_NP`:
  membership in `NP`.
-/

public section

namespace Papers.arxiv_2506_12021

open PaperLib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Lemma 4.1 (Leaf Lemma) and Lemma 4.2 (Superior Leaf Lemma) -/

/-- **Lemma 4.1 (Leaf Lemma, `main.tex:136-158`)**: every leaf vertex (`deg v = 1`) belongs to
every MEG-set of `G`. -/
theorem leafLemma {V : Type*} {G : _root_.SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] (hv : G.degree v = 1) {M : Set V}
    (hM : IsMEGSet G M) : v ∈ M :=
  PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.mem_of_degree_eq_one hv hM

/-- **Lemma 4.2 (`\label{superiorLeafLemma}`, `main.tex:161-174`)**: if `{u, v}` is an edge with
`v` a leaf and `u` not a leaf, and `M` is a MEG-set of `G`, then `M \ {u}` is a MEG-set of `G`. -/
theorem superiorLeafLemma {V : Type*} {G : _root_.SimpleGraph V} {u v : V}
    [Fintype (G.neighborSet v)] [Fintype (G.neighborSet u)]
    (huv : G.Adj u v) (hv : G.degree v = 1) (hu : G.degree u ≠ 1) {M : Set V}
    (hM : IsMEGSet G M) : IsMEGSet G (M \ {u}) :=
  PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet.diff_singleton_of_adj_leaf huv hv hu hM

/-! ### Polynomial-Time BFS Reachability on `Cslib.Complexity.Graph` -/

/-- One breadth-first expansion step on `G`: retain every declared vertex already in `visited` or
adjacent in `G` to a vertex in `visited`. -/
def bfsStep (G : Cslib.Complexity.Graph) (visited : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun w =>
    decide (w ∈ visited) || visited.any (fun z => G.adjBool z w)

/-- Vertices of `G` reachable from `x` in at most `d` steps. -/
def bfsReach (G : Cslib.Complexity.Graph) (x : ℕ) (d : ℕ) : List ℕ :=
  (bfsStep G)^[d] (G.distinctVertices.filter fun w => decide (w = x))

private theorem bfsStep_sublist (G : Cslib.Complexity.Graph) (visited : List ℕ) :
    (bfsStep G visited).Sublist G.distinctVertices :=
  List.filter_sublist

private theorem bfsReach_sublist (G : Cslib.Complexity.Graph) (x d : ℕ) :
    (bfsReach G x d).Sublist G.distinctVertices := by
  cases d with
  | zero => exact List.filter_sublist
  | succ d =>
    rw [bfsReach, Function.iterate_succ_apply']
    exact bfsStep_sublist G _

/-- Membership in `bfsReach G x d` holds if and only if `x` and `y` are declared vertices of `G`
at extended distance at most `d` in `G.induced`. -/
theorem mem_bfsReach_iff {G : Cslib.Complexity.Graph} {x y d : ℕ} :
    y ∈ bfsReach G x d ↔
      ∃ (hx : x ∈ G.vertices) (hy : y ∈ G.vertices),
        G.induced.edist ⟨x, hx⟩ ⟨y, hy⟩ ≤ d := by
  induction d generalizing y with
  | zero =>
    simp only [bfsReach, Function.iterate_zero, id_eq, List.mem_filter,
      Cslib.Complexity.Graph.mem_distinctVertices, decide_eq_true_eq, Nat.cast_zero,
      nonpos_iff_eq_zero, _root_.SimpleGraph.edist_eq_zero_iff]
    constructor
    · rintro ⟨hy, rfl⟩
      exact ⟨hy, hy, rfl⟩
    · rintro ⟨hx, hy, hEq⟩
      exact ⟨hy, (Subtype.mk.inj hEq).symm⟩
  | succ d ih =>
    rw [bfsReach, Function.iterate_succ_apply', bfsStep, List.mem_filter,
      Cslib.Complexity.Graph.mem_distinctVertices]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
      Cslib.Complexity.Graph.adjBool_eq_true_iff]
    constructor
    · rintro ⟨hy, hmem | ⟨z, hz, hzy⟩⟩
      · obtain ⟨hx, hy', hle⟩ := ih.1 hmem
        exact ⟨hx, hy, hle.trans (Nat.cast_le.2 (Nat.le_succ d))⟩
      · obtain ⟨hx, hz', hle⟩ := ih.1 hz
        refine ⟨hx, hy, ?_⟩
        calc
          G.induced.edist ⟨x, hx⟩ ⟨y, hy⟩
              ≤ G.induced.edist ⟨x, hx⟩ ⟨z, hz'⟩ + G.induced.edist ⟨z, hz'⟩ ⟨y, hy⟩ :=
            _root_.SimpleGraph.edist_triangle
          _ ≤ (d : ℕ∞) + 1 := by
            have h1 : G.induced.edist ⟨z, hz'⟩ ⟨y, hy⟩ = 1 :=
              G.induced.edist_eq_one_iff_adj.2 (Cslib.Complexity.Graph.induced_adj.2 hzy)
            rw [h1]
            exact add_le_add_left hle 1
          _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    · rintro ⟨hx, hy, hle⟩
      refine ⟨hy, ?_⟩
      have hfin : G.induced.edist ⟨x, hx⟩ ⟨y, hy⟩ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
      obtain ⟨p, hp⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top hfin
      rw [← hp] at hle
      have hplen : p.length ≤ d + 1 := Nat.cast_le.1 hle
      by_cases hpd : p.length ≤ d
      · left
        exact ih.2 ⟨hx, hy, hp ▸ Nat.cast_le.2 hpd⟩
      · right
        have hpos : 0 < p.length := by omega
        -- Split off the last edge of `p` via `p.reverse`.
        cases hrev : p.reverse with
        | nil =>
          have h0 : p.length = 0 := by
            simpa [hrev] using (_root_.SimpleGraph.Walk.length_reverse p).symm
          omega
        | @cons _ z _ hyz q =>
          have hqlen : q.length ≤ d := by
            have h1 : p.length = q.length + 1 := by
              rw [← _root_.SimpleGraph.Walk.length_reverse p, hrev,
                _root_.SimpleGraph.Walk.length_cons]
            omega
          refine ⟨z.1, ih.2 ⟨hx, z.2, ?_⟩, hyz.symm⟩
          exact (_root_.SimpleGraph.edist_le q.reverse).trans
            (by rw [_root_.SimpleGraph.Walk.length_reverse]; exact Nat.cast_le.2 hqlen)

/-- Every reachable pair in a finite graph on `n` vertices has extended distance strictly less
than `n`. -/
private theorem edist_lt_card_of_reachable {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    {x y : V} (h : G.Reachable x y) : G.edist x y < Fintype.card V := by
  classical
  obtain ⟨p, hp⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top
    (_root_.SimpleGraph.edist_ne_top_iff_reachable.2 h)
  have hle : G.edist x y ≤ (p.bypass.length : ℕ∞) := _root_.SimpleGraph.edist_le p.bypass
  have hlt : p.bypass.length < Fintype.card V := p.bypass_isPath.length_lt
  exact hle.trans_lt (Nat.cast_lt.2 hlt)

/-- One BFS step is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bfsStep :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => bfsStep p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold bfsStep
  fun_prop

/-- `bfsReach G x d` is computable in polynomial time when `d` is given in unary. -/
@[fun_prop]
theorem computableInPolyTime_bfsReach :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => bfsReach p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encUnary) (encList encNat) := by
  unfold bfsReach
  have hpar : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1)
      (encPair (encPair encGraph encNat) encUnary) encGraph := by fun_prop
  have hcount : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.2)
      (encPair (encPair encGraph encNat) encUnary) encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
        p.1.1.distinctVertices.filter fun w => decide (w = p.1.2))
      (encPair (encPair encGraph encNat) encUnary) (encList encNat) := by fun_prop
  have hbound_poly : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.distinctVertices)
      (encPair (encPair encGraph encNat) encUnary) (encList encNat) := by fun_prop
  exact ComputableInPolyTime.iterateWith hpar hcount hinit computableInPolyTime_bfsStep
    hbound_poly.polyBounded_length fun p i _ =>
      length_encList_sublist encNat (bfsReach_sublist p.1.1 p.1.2 i)

/-! ### Executable Edge Deletion and Edge Monitoring -/

/-- Delete the undirected edge `{u, v}` from an encoded graph `G` (keeping the vertex list). -/
@[expose] def deleteEdgeGraph (G : Cslib.Complexity.Graph) (u v : ℕ) : Cslib.Complexity.Graph :=
  ⟨G.vertices, G.edges.filter fun e => decide (e ≠ (u, v)) && decide (e ≠ (v, u))⟩

@[simp]
theorem vertices_deleteEdgeGraph (G : Cslib.Complexity.Graph) (u v : ℕ) :
    (deleteEdgeGraph G u v).vertices = G.vertices := by
  rfl

/-- `deleteEdgeGraph G u v` induces `G.induced.deleteEdges {s(u, v)}`. -/
theorem induced_deleteEdgeGraph {G : Cslib.Complexity.Graph} {u v : ℕ}
    (hu : u ∈ G.vertices) (hv : v ∈ G.vertices) :
    (deleteEdgeGraph G u v).induced = G.induced.deleteEdges {s(⟨u, hu⟩, ⟨v, hv⟩)} := by
  ext ⟨a, ha⟩ ⟨b, hb⟩
  simp only [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj,
    deleteEdgeGraph, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    _root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro ⟨hab, ⟨he, h1, h2⟩ | ⟨he, h1, h2⟩⟩
    · refine ⟨⟨hab, Or.inl he⟩, ?_⟩
      rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact h1 (Prod.ext (Subtype.mk.inj h1') (Subtype.mk.inj h2'))
      · exact h2 (Prod.ext (Subtype.mk.inj h1') (Subtype.mk.inj h2'))
    · refine ⟨⟨hab, Or.inr he⟩, ?_⟩
      rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exact h2 (Prod.ext (Subtype.mk.inj h2') (Subtype.mk.inj h1'))
      · exact h1 (Prod.ext (Subtype.mk.inj h2') (Subtype.mk.inj h1'))
  · rintro ⟨⟨hab, he | he⟩, hne⟩
    · refine ⟨hab, Or.inl ⟨he, ?_, ?_⟩⟩
      · intro h; cases h; exact hne (Or.inl ⟨rfl, rfl⟩)
      · intro h; cases h; exact hne (Or.inr ⟨rfl, rfl⟩)
    · refine ⟨hab, Or.inr ⟨he, ?_, ?_⟩⟩
      · intro h; cases h; exact hne (Or.inr ⟨rfl, rfl⟩)
      · intro h; cases h; exact hne (Or.inl ⟨rfl, rfl⟩)

/-- Deleting an edge from an encoded graph is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_deleteEdgeGraph :
    ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => deleteEdgeGraph p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encGraph := by
  unfold deleteEdgeGraph
  fun_prop

/-- Executable test for whether the vertex pair `{x, y}` monitors the edge `{u, v}` in `G`,
checking whether deleting `{u, v}` strictly increases the distance from `x` to `y`
(`main.tex:283, 302-303`). -/
def edgeMonitoredBool (G : Cslib.Complexity.Graph) (x y u v : ℕ) : Bool :=
  decide (x ∈ G.vertices) && decide (y ∈ G.vertices) &&
    decide (u ∈ G.vertices) && decide (v ∈ G.vertices) &&
    G.adjBool u v &&
    (List.range G.distinctVertices.length).any fun d =>
      decide (y ∈ bfsReach G x d) && !decide (y ∈ bfsReach (deleteEdgeGraph G u v) x d)

/-- Correctness of `edgeMonitoredBool`: it returns `true` if and only if `x, y, u, v` are declared
vertices of `G` and `{x, y}` monitors `{u, v}` in `G.induced`. -/
theorem edgeMonitoredBool_eq_true_iff {G : Cslib.Complexity.Graph} {x y u v : ℕ} :
    edgeMonitoredBool G x y u v = true ↔
      ∃ (hx : x ∈ G.vertices) (hy : y ∈ G.vertices) (hu : u ∈ G.vertices) (hv : v ∈ G.vertices),
        MonitorsEdge G.induced ⟨x, hx⟩ ⟨y, hy⟩ s(⟨u, hu⟩, ⟨v, hv⟩) := by
  simp only [edgeMonitoredBool, Bool.and_eq_true, decide_eq_true_eq,
    Cslib.Complexity.Graph.adjBool_eq_true_iff, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_false_iff_not, mem_bfsReach_iff, vertices_deleteEdgeGraph]
  constructor
  · rintro ⟨⟨⟨⟨⟨hx, hy⟩, hu⟩, hv⟩, huv⟩, d, _, ⟨_, _, hle⟩, hnot⟩
    refine ⟨hx, hy, hu, hv, ?_⟩
    rw [monitorsEdge_iff_edist_lt_deleteEdges]
    rw [← induced_deleteEdgeGraph hu hv]
    have hgt : (d : ℕ∞) < (deleteEdgeGraph G u v).induced.edist ⟨x, hx⟩ ⟨y, hy⟩ := by
      by_contra hle'
      rw [not_lt] at hle'
      exact hnot ⟨hx, hy, hle'⟩
    exact hle.trans_lt hgt
  · rintro ⟨hx, hy, hu, hv, hmon⟩
    have huv : G.toSimpleGraph.Adj u v := hmon.mem_edgeSet
    have hlt : G.induced.edist ⟨x, hx⟩ ⟨y, hy⟩ <
        (deleteEdgeGraph G u v).induced.edist ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [induced_deleteEdgeGraph hu hv]
      exact PaperLib.SimpleGraph.monitorsEdge_iff_edist_lt_deleteEdges.1 hmon
    have hcard : G.induced.edist ⟨x, hx⟩ ⟨y, hy⟩ < G.distinctVertices.length := by
      rw [Cslib.Complexity.Graph.length_distinctVertices,
        ← Cslib.Complexity.Graph.card_vertexSubtype]
      exact edist_lt_card_of_reachable hmon.reachable
    have hfin : G.induced.edist ⟨x, hx⟩ ⟨y, hy⟩ ≠ ⊤ := ne_top_of_lt hlt
    lift G.induced.edist ⟨x, hx⟩ ⟨y, hy⟩ to ℕ using hfin with d hd
    have hd_lt : d < G.distinctVertices.length := Nat.cast_lt.1 hcard
    refine ⟨⟨⟨⟨⟨hx, hy⟩, hu⟩, hv⟩, huv⟩, d, hd_lt, ⟨hx, hy, le_rfl⟩, ?_⟩
    rintro ⟨_, _, hle'⟩
    exact not_lt_of_ge hle' hlt

/-- `edgeMonitoredBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_edgeMonitoredBool :
    ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        edgeMonitoredBool p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat) encBool := by
  unfold edgeMonitoredBool
  let encP := encPair (encPair (encPair (encPair encGraph encNat) encNat) encNat) encNat
  have hG : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1) encP encGraph := by
    fun_prop
  have hx : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.2) encP encNat := by
    fun_prop
  have hy : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.2) encP encNat := by
    fun_prop
  have hu : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.2) encP encNat := by
    fun_prop
  have hv : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ => p.2) encP encNat := by
    fun_prop
  have hverts : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ => p.1.1.1.1.vertices)
      encP (encList encNat) :=
    encGraph_vertices_polyTime hG
  have h1 : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        decide (p.1.1.1.2 ∈ p.1.1.1.1.vertices) && decide (p.1.1.2 ∈ p.1.1.1.1.vertices) &&
          decide (p.1.2 ∈ p.1.1.1.1.vertices) && decide (p.2 ∈ p.1.1.1.1.vertices) &&
          p.1.1.1.1.adjBool p.1.2 p.2) encP encBool :=
    bool_and' (bool_and' (bool_and' (bool_and'
      (decide_mem hverts hx) (decide_mem hverts hy))
      (decide_mem hverts hu)) (decide_mem hverts hv))
      (Cslib.Complexity.Graph.computableInPolyTime_adjBool_comp hG hu hv)
  have hrange_G : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph => List.range G.distinctVertices.length)
      encGraph (encList encUnary) := by fun_prop
  have hrange : ComputableInPolyTime
      (fun p : (((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ =>
        List.range p.1.1.1.1.distinctVertices.length) encP (encList encUnary) :=
    hrange_G.comp hG
  let hfst := fst encP encUnary
  let hsnd := snd encP encUnary
  have hG' := hG.comp hfst
  have hx' := hx.comp hfst
  have hy' := hy.comp hfst
  have hu' := hu.comp hfst
  have hv' := hv.comp hfst
  have ha : ComputableInPolyTime
      (fun q : ((((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        bfsReach q.1.1.1.1.1 q.1.1.1.1.2 q.2)
      (encPair encP encUnary) (encList encNat) :=
    computableInPolyTime_bfsReach.comp ((hG'.prod hx').prod hsnd)
  have hdel : ComputableInPolyTime
      (fun q : ((((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        deleteEdgeGraph q.1.1.1.1.1 q.1.1.2 q.1.2)
      (encPair encP encUnary) encGraph :=
    computableInPolyTime_deleteEdgeGraph.comp ((hG'.prod hu').prod hv')
  have hb : ComputableInPolyTime
      (fun q : ((((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        bfsReach (deleteEdgeGraph q.1.1.1.1.1 q.1.1.2 q.1.2) q.1.1.1.1.2 q.2)
      (encPair encP encUnary) (encList encNat) :=
    computableInPolyTime_bfsReach.comp ((hdel.prod hx').prod hsnd)
  have hcheck : ComputableInPolyTime
      (fun q : ((((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
        decide (q.1.1.1.2 ∈ bfsReach q.1.1.1.1.1 q.1.1.1.1.2 q.2) &&
          !decide (q.1.1.1.2 ∈ bfsReach
            (deleteEdgeGraph q.1.1.1.1.1 q.1.1.2 q.1.2) q.1.1.1.1.2 q.2))
      (encPair encP encUnary) encBool :=
    bool_and' (decide_mem ha hy') (bool_not.comp (decide_mem hb hy'))
  exact bool_and' h1 (anyWithInput hrange hcheck)

/-- Compositional polynomial-time computability of `edgeMonitoredBool`. -/
@[fun_prop]
theorem computableInPolyTime_edgeMonitoredBool_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {x y u v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hx : ComputableInPolyTime x enc encNat)
    (hy : ComputableInPolyTime y enc encNat)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun a => edgeMonitoredBool (G a) (x a) (y a) (u a) (v a)) enc encBool :=
  computableInPolyTime_edgeMonitoredBool.comp' ((((hG.prod hx).prod hy).prod hu).prod hv)

/-! ### Executable MEG-Set & Connectivity Tests and Algorithm `MEG-check` (`main.tex:284-300`) -/

private def edgeMonitoredByFrom (G : Cslib.Complexity.Graph) (M : List ℕ) (e : ℕ × ℕ) (x : ℕ) :
    Bool :=
  M.any fun y => edgeMonitoredBool G x y e.1 e.2

private theorem computableInPolyTime_edgeMonitoredByFrom :
    ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ)) × ℕ =>
        edgeMonitoredByFrom q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encNat)
      encBool := by
  unfold edgeMonitoredByFrom
  have hM : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ)) × ℕ => q.1.1.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encNat)
      (encList encNat) := by fun_prop
  have hinner : ComputableInPolyTime
      (fun q : (((Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
        edgeMonitoredBool q.1.1.1.1 q.1.2 q.2 q.1.1.2.1 q.1.1.2.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat))
        encNat) encNat)
      encBool :=
    computableInPolyTime_edgeMonitoredBool_comp
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  exact anyWithInput hM hinner

private def edgeMonitoredByList (G : Cslib.Complexity.Graph) (M : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 = e.2) || M.any fun x => edgeMonitoredByFrom G M e x

private theorem computableInPolyTime_edgeMonitoredByList :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) =>
        edgeMonitoredByList q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encBool := by
  unfold edgeMonitoredByList
  have h_eq : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => decide (q.2.1 = q.2.2))
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) encBool :=
    decide_eq' ((fst encNat encNat).comp (snd _ _)) ((snd encNat encNat).comp (snd _ _))
  have hM : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × (ℕ × ℕ) => q.1.2)
      (encPair (encPair encGraph (encList encNat)) (encPair encNat encNat)) (encList encNat) :=
    (snd encGraph (encList encNat)).comp (fst _ _)
  exact bool_or' h_eq (anyWithInput hM computableInPolyTime_edgeMonitoredByFrom)

/-- Executable test for whether every edge of `G.induced` is monitored by some pair in `M`. -/
def isMEGSetBool (G : Cslib.Complexity.Graph) (M : List ℕ) : Bool :=
  (VertexCover.declaredEdges G).all fun e => edgeMonitoredByList G M e

/-- `isMEGSetBool G M = true` if and only if `{v | v.1 ∈ M}` is a MEG-set of `G.induced`. -/
theorem isMEGSetBool_eq_true_iff {G : Cslib.Complexity.Graph} {M : List ℕ} :
    isMEGSetBool G M = true ↔ IsMEGSet G.induced {v | v.1 ∈ M} := by
  rw [isMEGSet_iff]
  simp only [isMEGSetBool, edgeMonitoredByList, edgeMonitoredByFrom, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, VertexCover.mem_declaredEdges,
    edgeMonitoredBool_eq_true_iff]
  constructor
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.toSimpleGraph.Adj u.1 v.1 := he
      rw [Cslib.Complexity.Graph.toSimpleGraph_adj] at huv
      obtain ⟨hne, he_mem | he_mem⟩ := huv
      · rcases h (u.1, v.1) ⟨he_mem, u.2, v.2⟩ with hEq | ⟨x, hxM, y, hyM, hx, hy, hu, hv, hmon⟩
        · exact absurd hEq hne
        · exact ⟨⟨x, hx⟩, hxM, ⟨y, hy⟩, hyM, hmon⟩
      · rcases h (v.1, u.1) ⟨he_mem, v.2, u.2⟩ with hEq | ⟨x, hxM, y, hyM, hx, hy, hv, hu, hmon⟩
        · exact absurd hEq.symm hne
        · rw [Sym2.eq_swap] at hmon
          exact ⟨⟨x, hx⟩, hxM, ⟨y, hy⟩, hyM, hmon⟩
  · intro h ⟨u, v⟩ ⟨he_mem, hu, hv⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hadj : G.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
        exact ⟨huv, Or.inl he_mem⟩
      obtain ⟨x, hxM, y, hyM, hmon⟩ := h s(⟨u, hu⟩, ⟨v, hv⟩) hadj
      exact ⟨x.1, hxM, y.1, hyM, x.2, y.2, hu, hv, hmon⟩

/-- Testing whether a vertex list forms a MEG-set is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isMEGSetBool :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => isMEGSetBool p.1 p.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isMEGSetBool
  exact allWithInput (VertexCover.computableInPolyTime_declaredEdges.comp (fst encGraph _))
    computableInPolyTime_edgeMonitoredByList

/-- Executable test for whether `G.induced` is connected. -/
def isConnectedBool (G : Cslib.Complexity.Graph) : Bool :=
  match G.distinctVertices with
  | [] => false
  | v₀ :: _ =>
    G.distinctVertices.all fun w => decide (w ∈ bfsReach G v₀ G.distinctVertices.length)

/-- `isConnectedBool G = true` if and only if `G.induced` is connected. -/
theorem isConnectedBool_eq_true_iff {G : Cslib.Complexity.Graph} :
    isConnectedBool G = true ↔ G.induced.Connected := by
  unfold isConnectedBool
  cases hdv : G.distinctVertices with
  | nil =>
    simp only [Bool.false_eq_true, false_iff]
    intro hconn
    obtain ⟨v⟩ := hconn.nonempty
    have hv : v.1 ∈ G.distinctVertices := Cslib.Complexity.Graph.mem_distinctVertices.2 v.2
    rw [hdv] at hv
    simp at hv
  | cons v₀ rest =>
    have hv₀ : v₀ ∈ G.vertices :=
      Cslib.Complexity.Graph.mem_distinctVertices.1 (hdv ▸ List.mem_cons_self)
    simp only [List.all_eq_true, decide_eq_true_eq, mem_bfsReach_iff]
    constructor
    · intro h
      have : Nonempty {v // v ∈ G.vertices} := ⟨⟨v₀, hv₀⟩⟩
      refine ⟨fun u v => ?_⟩
      have hu : G.induced.Reachable ⟨v₀, hv₀⟩ u := by
        have hmem : u.1 ∈ v₀ :: rest := hdv ▸ Cslib.Complexity.Graph.mem_distinctVertices.2 u.2
        obtain ⟨_, _, hle⟩ := h u.1 hmem
        exact _root_.SimpleGraph.edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top (by simp) hle)
      have hv : G.induced.Reachable ⟨v₀, hv₀⟩ v := by
        have hmem : v.1 ∈ v₀ :: rest := hdv ▸ Cslib.Complexity.Graph.mem_distinctVertices.2 v.2
        obtain ⟨_, _, hle⟩ := h v.1 hmem
        exact _root_.SimpleGraph.edist_ne_top_iff_reachable.1 (ne_top_of_le_ne_top (by simp) hle)
      exact hu.symm.trans hv
    · intro hconn w hw
      have hwV : w ∈ G.vertices :=
        Cslib.Complexity.Graph.mem_distinctVertices.1 (hdv ▸ hw)
      refine ⟨hv₀, hwV, ?_⟩
      have hlt : G.induced.edist ⟨v₀, hv₀⟩ ⟨w, hwV⟩ < (v₀ :: rest).length := by
        rw [← hdv, Cslib.Complexity.Graph.length_distinctVertices,
          ← Cslib.Complexity.Graph.card_vertexSubtype]
        exact edist_lt_card_of_reachable (hconn ⟨v₀, hv₀⟩ ⟨w, hwV⟩)
      exact hlt.le

/-- Testing connectivity of an encoded graph is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isConnectedBool :
    ComputableInPolyTime isConnectedBool encGraph encBool := by
  have hfn : isConnectedBool = fun G : Cslib.Complexity.Graph =>
      !G.distinctVertices.isEmpty &&
        G.distinctVertices.all fun w =>
          decide (w ∈ bfsReach G (G.distinctVertices.headD 0) G.distinctVertices.length) := by
    funext G
    unfold isConnectedBool
    cases G.distinctVertices <;> simp
  rw [hfn]
  have h1 : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => !G.distinctVertices.isEmpty)
      encGraph encBool := by fun_prop
  have hreach : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        bfsReach G (G.distinctVertices.headD 0) G.distinctVertices.length)
      encGraph (encList encNat) := by
    have hhd : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => G.distinctVertices.headD 0)
        encGraph encNat :=
      (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp (by fun_prop)
    exact computableInPolyTime_bfsReach.comp
      (((ComputableInPolyTime.id').prod hhd).prod (by fun_prop))
  have h2 : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.all fun w =>
          decide (w ∈ bfsReach G (G.distinctVertices.headD 0) G.distinctVertices.length))
      encGraph encBool := by
    apply ComputableInPolyTime.allWithInput (by fun_prop)
    exact decide_mem (hreach.comp (fst _ _)) (snd _ _)
  exact ComputableInPolyTime.bool_and' h1 h2

/-- **Algorithm `MEG-check`** (`main.tex:284-300`): given a graph `G`, a vertex subset `M`, and a
threshold `k`, checks whether `|M| ≤ k`, `M ⊆ V(G)`, and `M` is a MEG-set of `G`. -/
def megCheck (G : Cslib.Complexity.Graph) (M : List ℕ) (k : ℕ) : Bool :=
  decide (M.length ≤ k) && M.all (fun v => decide (v ∈ G.vertices)) && isMEGSetBool G M

/-- Correctness of Algorithm `MEG-check` (`main.tex:302-303`). -/
theorem megCheck_eq_true_iff {G : Cslib.Complexity.Graph} {M : List ℕ} {k : ℕ} :
    megCheck G M k = true ↔
      M.length ≤ k ∧ (∀ v ∈ M, v ∈ G.vertices) ∧ IsMEGSet G.induced {v | v.1 ∈ M} := by
  simp only [megCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    isMEGSetBool_eq_true_iff, and_assoc]

/-- Polynomial-time computability of Algorithm `MEG-check` (`main.tex:305-313`). -/
@[fun_prop]
theorem computableInPolyTime_megCheck :
    ComputableInPolyTime
      (fun p : MEGSetInstance × List ℕ => megCheck p.1.1 p.2 p.1.2)
      (encPair encMEGSetInstance (encList encNat)) encBool := by
  unfold megCheck
  have hlen : ComputableInPolyTime (fun p : MEGSetInstance × List ℕ => p.2.length)
      (encPair encMEGSetInstance (encList encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encNat).comp (snd _ _))
  have hle : ComputableInPolyTime (fun p : MEGSetInstance × List ℕ => decide (p.2.length ≤ p.1.2))
      (encPair encMEGSetInstance (encList encNat)) encBool :=
    ComputableInPolyTime.binary_le' hlen (by fun_prop)
  have hsub : ComputableInPolyTime
      (fun p : MEGSetInstance × List ℕ => p.2.all fun v => decide (v ∈ p.1.1.vertices))
      (encPair encMEGSetInstance (encList encNat)) encBool := by fun_prop
  have hmeg : ComputableInPolyTime
      (fun p : MEGSetInstance × List ℕ => isMEGSetBool p.1.1 p.2)
      (encPair encMEGSetInstance (encList encNat)) encBool :=
    computableInPolyTime_isMEGSetBool.comp
      (((fst encGraph encNat).comp (fst encMEGSetInstance (encList encNat))).prod (snd _ _))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hle hsub) hmeg

/-! ### Membership of `MEGSet` and `ConnectedMEGSet` in `NP` (`main.tex:281-314`) -/

/-- The subset verifier for `MEGSet`: select distinct declared vertices by the certificate mask
and run `megCheck`. -/
def megVerifier : MEGSetInstance × List Bool → Bool :=
  subsetVerifier (fun x => x.1.vertices) fun y => megCheck y.1.1 y.2 y.1.2

private theorem mem_MEGSet_iff_finset_nat {x : MEGSetInstance} :
    x ∈ MEGSet ↔ ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ x.1.vertices) ∧
      IsMEGSet x.1.induced {v | v.1 ∈ S} ∧ S.card ≤ x.2 := by
  rw [mem_MEGSet_iff]
  constructor
  · rintro ⟨M, hM, hcard⟩
    refine ⟨M.map (.subtype _),
      fun v hv => by obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hv; exact u.2, ?_,
      (Finset.card_map _).le.trans hcard⟩
    have hset : ({v : {v // v ∈ x.1.vertices} | v.1 ∈ M.map (.subtype _)} : Set _) =
        (M : Set _) := by
      ext v
      simp only [Set.mem_ofPred_eq, Finset.mem_map, Function.Embedding.coe_subtype,
        Finset.mem_coe]
      exact ⟨fun ⟨u, hu, hEq⟩ => Subtype.ext hEq ▸ hu, fun hv => ⟨v, hv, rfl⟩⟩
    rwa [hset]
  · rintro ⟨S, hSV, hS, hcard⟩
    have hmap : (S.subtype (· ∈ x.1.vertices)).map (.subtype _) = S :=
      (Finset.subtype_map _).trans (Finset.filter_eq_self.mpr hSV)
    refine ⟨S.subtype (· ∈ x.1.vertices), ?_, by
      rw [← Finset.card_map (.subtype _), hmap]; exact hcard⟩
    have hset : ((S.subtype (· ∈ x.1.vertices) : Finset {v // v ∈ x.1.vertices}) :
        Set {v // v ∈ x.1.vertices}) = {v | v.1 ∈ S} := by
      ext v
      simp [Finset.mem_subtype]
    rwa [hset]

/-- **`MEGSet` belongs to `NP`** (`main.tex:281-314`). -/
theorem MEGSet_mem_NP : MEGSet ∈ NP encMEGSetInstance := by
  have hset : MEGSet = {x : MEGSetInstance | ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ x.1.vertices) ∧
        (IsMEGSet x.1.induced {v | v.1 ∈ S} ∧ S.card ≤ x.2)} :=
    Set.ext fun _ => by simp only [Set.mem_ofPred_eq, mem_MEGSet_iff_finset_nat]
  rw [hset]
  refine mem_NP_of_subsetWitness (encγ := encNat)
    (vs := fun x : MEGSetInstance => x.1.vertices)
    (encGraph_vertices_polyTime (fst encGraph encNat))
    computableInPolyTime_megCheck fun x l hl hsub => ?_
  rw [megCheck_eq_true_iff, ← List.toFinset_card_of_nodup hl]
  have hset_l : ({v : {v // v ∈ x.1.vertices} | v.1 ∈ l} : Set _) =
      {v : {v // v ∈ x.1.vertices} | v.1 ∈ l.toFinset} := by
    ext v
    simp
  rw [hset_l]
  exact ⟨fun ⟨hle, _, hmeg⟩ => ⟨hmeg, hle⟩, fun ⟨hmeg, hle⟩ => ⟨hle, hsub, hmeg⟩⟩

/-- **`ConnectedMEGSet` belongs to `NP`** (`main.tex:281-314`). -/
theorem ConnectedMEGSet_mem_NP : ConnectedMEGSet ∈ NP encMEGSetInstance := by
  have hset : ConnectedMEGSet = {x : MEGSetInstance | ∃ S : Finset ℕ,
      (∀ v ∈ S, v ∈ x.1.vertices) ∧
        (x.1.induced.Connected ∧ IsMEGSet x.1.induced {v | v.1 ∈ S} ∧ S.card ≤ x.2)} := by
    ext x
    rw [mem_ConnectedMEGSet_iff, mem_MEGSet_iff_finset_nat]
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨hconn, S, hSV, hM, hle⟩ => ⟨S, hSV, hconn, hM, hle⟩,
      fun ⟨S, hSV, hconn, hM, hle⟩ => ⟨hconn, S, hSV, hM, hle⟩⟩
  rw [hset]
  have hcheck : ComputableInPolyTime
      (fun y : MEGSetInstance × List ℕ => isConnectedBool y.1.1 && megCheck y.1.1 y.2 y.1.2)
      (encPair encMEGSetInstance (encList encNat)) encBool :=
    ComputableInPolyTime.bool_and'
      (computableInPolyTime_isConnectedBool.comp
        ((fst encGraph encNat).comp (fst encMEGSetInstance (encList encNat))))
      computableInPolyTime_megCheck
  refine mem_NP_of_subsetWitness (encγ := encNat)
    (vs := fun x : MEGSetInstance => x.1.vertices)
    (encGraph_vertices_polyTime (fst encGraph encNat))
    hcheck fun x l hl hsub => ?_
  rw [Bool.and_eq_true, isConnectedBool_eq_true_iff, megCheck_eq_true_iff,
    ← List.toFinset_card_of_nodup hl]
  have hset_l : ({v : {v // v ∈ x.1.vertices} | v.1 ∈ l} : Set _) =
      {v : {v // v ∈ x.1.vertices} | v.1 ∈ l.toFinset} := by
    ext v
    simp
  rw [hset_l]
  exact ⟨fun ⟨hconn, hle, _, hmeg⟩ => ⟨hconn, hmeg, hle⟩,
    fun ⟨hconn, hmeg, hle⟩ => ⟨hconn, hle, hsub, hmeg⟩⟩

end Papers.arxiv_2506_12021
