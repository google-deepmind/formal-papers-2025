module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Localization: A Framework to Generalize Extremal Graph Problems", arXiv:2508.20946v4,
   https://arxiv.org/abs/2508.20946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2508_20946.Basic

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.GroupTheory.Perm.Basic

/-!
# Edge-Girth Bridge/Separator API and $k$-Angulations

Foundational API for localized edge-girth under bridges, cut vertices, and planar rotation face
cycles, together with the `IsKAngulation` predicate and cycle/small-graph benchmark results for
`arXiv:2508.20946v4`.

## Main declarations

* Localized edge-girth API: `edgeGirth_eq_two_of_isBridge`, `three_le_edgeGirth_of_not_isBridge`,
  `edgeGirth_eq_two_iff_isBridge`, `exists_isCycle_length_eq_edgeGirth`, `girth_le_edgeGirth`,
  `edgeGirth_iso_congr`.
* `k`-angulations: `IsKAngulation`, `isKAngulation_def`, `isKAngulation_iff`,
  `IsKAngulation.three_le`, `IsKAngulation.connected`, `IsKAngulation.three_le_natCard`,
  `IsKAngulation.isTopologicallyPlanar`, `IsKAngulation.isVertexConnected_two`,
  `IsKAngulation.edgeGirth_le`, `IsKAngulation.ncard_edgeSet_mul_eq`, `Iso.isKAngulation_iff`,
  `isKAngulation_cycleGraph`, `not_isKAngulation_completeGraph_fin2`.

## Source correspondence

Corresponds to Section 1 (Definition 1, `k`-angulations), Section 2 (Notation 2, localized
edge-girth `g(e)`), and Section 3.1 (face-cycle and bridge/cut-vertex properties of `g(e)` and
`k`-angulations) of Rajat Adak and L. Sunil Chandran, *Localization: A Framework to Generalize
Extremal Graph Problems*, `arXiv:2508.20946v4`.
-/

@[expose] public section

namespace Papers.arxiv_2508_20946

open Equiv Equiv.Perm Finset SimpleGraph TauCeti

/-! ### 1. Edge-Girth, Bridges, Cycles, and Separators -/

section EdgeGirthAndCycles

variable {V W : Type*}

/-- Every bridge edge has localized girth `2`. -/
theorem edgeGirth_eq_two_of_isBridge {G : SimpleGraph V} {e : Sym2 V} (hbr : G.IsBridge e) :
    edgeGirth G e = 2 :=
  edgeGirth_eq_two_of_not_exists_isCycle fun ⟨_, _, hc, hec⟩ ↦
    hbr.notMem_edges_of_isCycle hc hec

/-- Every non-bridge edge of `G` lies on a cycle and thus has localized girth at least `3`. -/
theorem three_le_edgeGirth_of_not_isBridge {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) (hcyc : ¬ G.IsBridge e) : 3 ≤ edgeGirth G e := by
  rw [three_le_edgeGirth_iff]
  have h := (isBridge_iff_forall_cycle_notMem he).not.mp hcyc
  push Not at h
  exact h

/-- For `e ∈ E(G)`, `edgeGirth G e = 2` if and only if `e` is a bridge. -/
theorem edgeGirth_eq_two_iff_isBridge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeGirth G e = 2 ↔ G.IsBridge e :=
  ⟨fun h ↦ by by_contra hc; have := three_le_edgeGirth_of_not_isBridge he hc; omega,
    edgeGirth_eq_two_of_isBridge⟩

/-- When `e` lies on a cycle, `edgeGirth G e` is realized as the length of a simple cycle
containing `e`. -/
theorem exists_isCycle_length_eq_edgeGirth {G : SimpleGraph V} {e : Sym2 V}
    (h3 : 3 ≤ edgeGirth G e) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∈ c.edges ∧ c.length = edgeGirth G e := by
  have hex := (three_le_edgeGirth_iff G e).mp h3
  rw [edgeGirth_eq_sInf hex]
  obtain ⟨u, c, hc, hec⟩ := hex
  have hmem := Nat.sInf_mem (s := edgeCycleLengths G e) ⟨c.length, u, c, hc, hec, rfl⟩
  rwa [edgeCycleLengths_def, Set.mem_ofPred_eq] at hmem

/-- In a non-acyclic graph, every non-bridge edge `e` satisfies `G.girth ≤ edgeGirth G e`. -/
theorem girth_le_edgeGirth {G : SimpleGraph V} {e : Sym2 V}
    (_hcyc : ¬ G.IsAcyclic) (he : e ∈ G.edgeSet) (hbr : ¬ G.IsBridge e) :
    G.girth ≤ edgeGirth G e := by
  obtain ⟨_, _, hc, _, hlen⟩ :=
    exists_isCycle_length_eq_edgeGirth (three_le_edgeGirth_of_not_isBridge he hbr)
  exact hlen ▸ hc.girth_le_length

/-- Localized girth is invariant under graph isomorphisms. -/
theorem edgeGirth_iso_congr {G : SimpleGraph V} {H : SimpleGraph W} (iso : G ≃g H)
    (e : Sym2 V) : edgeGirth H (e.map iso) = edgeGirth G e := by
  have hset : edgeCycleLengths H (e.map iso) = edgeCycleLengths G e := by
    ext k; simp only [edgeCycleLengths_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, c, hc, hec, rfl⟩
      refine ⟨iso.symm u, c.map iso.symm.toHom, hc.map iso.symm.injective, ?_, by simp⟩
      rw [Walk.edges_map, List.mem_map]; exact ⟨e.map iso, hec, by simp [Sym2.map_map]⟩
    · rintro ⟨u, c, hc, hec, rfl⟩
      refine ⟨iso u, c.map iso.toHom, hc.map iso.injective, ?_, by simp⟩
      rw [Walk.edges_map, List.mem_map]; exact ⟨e, hec, rfl⟩
  simp only [edgeGirth_def, hset]

private lemma edges_induce_map {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S),
      (p.induce S hp).edges.map (Sym2.map Subtype.val) = p.edges
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp [Walk.induce_cons, edges_induce_map S q (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))]

private lemma length_induce {G : SimpleGraph V} (S : Set V) :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S),
      (p.induce S hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by
    simp [Walk.induce_cons, length_induce S q (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))]

/-- A cycle whose vertices all lie in `S` induces a cycle in `G.induce S`. -/
lemma isCycle_induce {G : SimpleGraph V} {S : Set V} {w : V} {c : G.Walk w w}
    (hc : c.IsCycle) (hsub : ∀ x ∈ c.support, x ∈ S) : (c.induce S hsub).IsCycle := by
  have hedges := edges_induce_map S c hsub
  have hs : (c.induce S hsub).support.map Subtype.val = c.support := by
    rw [Walk.support_induce, List.map_attachWith]; simp
  have hsupp : (c.induce S hsub).support.tail.map Subtype.val = c.support.tail := by
    rw [List.map_tail, hs]
  rw [Walk.isCycle_def, Walk.isTrail_def]
  refine ⟨List.Nodup.of_map _ (hedges ▸ hc.edges_nodup), fun hnil ↦ ?_,
    List.Nodup.of_map _ (hsupp ▸ hc.support_nodup)⟩
  have hlen : c.length = 0 := by rw [← length_induce S c hsub, hnil, Walk.length_nil]
  exact hc.ne_nil (Walk.length_eq_zero_iff.mp hlen).eq_nil

private lemma edgeGirth_eq_of_cycle_mem_induce {G : SimpleGraph V} {S : Set V} {e' : Sym2 S}
    (hclosed : ∀ ⦃w : V⦄ (c : G.Walk w w), c.IsCycle →
      e'.map Subtype.val ∈ c.edges → ∀ x ∈ c.support, x ∈ S) :
    edgeGirth (G.induce S) e' = edgeGirth G (e'.map Subtype.val) := by
  let f : G.induce S →g G := (Embedding.induce (G := G) S).toHom
  have hset : edgeCycleLengths (G.induce S) e' = edgeCycleLengths G (e'.map Subtype.val) := by
    ext k; simp only [edgeCycleLengths_def, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, c, hc, hec, rfl⟩
      refine ⟨u.1, c.map f, hc.map Subtype.val_injective, ?_, Walk.length_map f c⟩
      change e'.map f ∈ (c.map f).edges; rw [Walk.edges_map]; exact List.mem_map_of_mem hec
    · rintro ⟨w, c, hc, hec, rfl⟩
      have hsub := hclosed c hc hec
      refine ⟨⟨w, hsub w c.start_mem_support⟩, c.induce S hsub, isCycle_induce hc hsub, ?_,
        length_induce S c hsub⟩
      have hinj : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
        Sym2.map.injective Subtype.val_injective
      rw [← List.mem_map_of_injective hinj, edges_induce_map S c hsub]; exact hec
  simp only [edgeGirth_def, hset]

private lemma reachable_compl_of_isBridge_aux {G : SimpleGraph V} {u v : V} :
    ∀ {a w : V} (_ : G.Walk a w),
      ((G.deleteEdges {s(u, v)}).Reachable u a ∨ (G.deleteEdges {s(u, v)}).Reachable v a) →
        ¬ (G.deleteEdges {s(u, v)}).Reachable u w →
        (G.deleteEdges {s(u, v)}).Reachable v w
  | _, _, .nil, h, hv => h.resolve_left hv
  | a', _, @Walk.cons _ _ _ b' _ hab q', ha, hc => by
    refine reachable_compl_of_isBridge_aux q' ?_ hc
    by_cases heq : s(a', b') = s(u, v)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr .rfl
      · exact Or.inl .rfl
    · have hab' : (G.deleteEdges {s(u, v)}).Adj a' b' := deleteEdges_adj.mpr ⟨hab, heq⟩
      exact ha.imp (·.trans hab'.reachable) (·.trans hab'.reachable)

/-- Any vertex unreachable from `u` after deleting an edge `s(u, v)` in a connected graph is
reachable from `v`. -/
lemma reachable_compl_of_isBridge {G : SimpleGraph V} {u v : V}
    (hconn : G.Connected) {w : V} (hw : ¬ (G.deleteEdges {s(u, v)}).Reachable u w) :
    (G.deleteEdges {s(u, v)}).Reachable v w :=
  reachable_compl_of_isBridge_aux (hconn.preconnected u w).some (Or.inl .rfl) hw

/-- Vertices on a cycle remain reachable from each other after deleting any bridge `s(u, v)`. -/
lemma reachable_deleteEdges_of_cycle_mem {G : SimpleGraph V} {u v w x a : V}
    (hbr : G.IsBridge s(u, v)) {c : G.Walk w w} (hc : c.IsCycle)
    (ha_mem : a ∈ c.support) (hx : x ∈ c.support) :
    (G.deleteEdges {s(u, v)}).Reachable a x := by
  classical
  have hno : s(u, v) ∉ c.edges := hbr.notMem_edges_of_isCycle hc
  let p := (c.rotate a ha_mem).takeUntil x ((c.mem_support_rotate_iff a ha_mem).mpr hx)
  exact ⟨p.toDeleteEdges {s(u, v)} fun e he hmem ↦ hno <| Set.mem_singleton_iff.mp hmem ▸
    (c.rotate_edges a ha_mem).mem_iff.mp (Walk.edges_takeUntil_subset_edges _ _ he)⟩

/-- Localized girth on the `u`-component after deleting a bridge `s(u, v)` equals ambient girth.
-/
lemma edgeGirth_induce_bridge_left {G : SimpleGraph V} {u v : V} (hbr : G.IsBridge s(u, v)) :
    let S : Set V := {w : V | (G.deleteEdges {s(u, v)}).Reachable u w}
    ∀ {e' : Sym2 S}, edgeGirth (G.induce S) e' = edgeGirth G (e'.map Subtype.val) := by
  intro S e'
  refine edgeGirth_eq_of_cycle_mem_induce fun w c hc hec x hx ↦ ?_
  induction e' using Sym2.ind with | _ a b =>
  exact a.2.trans (reachable_deleteEdges_of_cycle_mem hbr hc
    (Walk.fst_mem_support_of_mem_edges c hec) hx)

/-- Localized girth on the complement of the `u`-component after deleting a bridge `s(u, v)`
equals ambient girth. -/
lemma edgeGirth_induce_bridge_right {G : SimpleGraph V} {u v : V} (hbr : G.IsBridge s(u, v)) :
    let S : Set V := {w : V | (G.deleteEdges {s(u, v)}).Reachable u w}
    ∀ {e' : Sym2 (Sᶜ : Set V)},
      edgeGirth (G.induce Sᶜ) e' = edgeGirth G (e'.map Subtype.val) := by
  intro S e'
  refine edgeGirth_eq_of_cycle_mem_induce fun w c hc hec x hx hxS ↦ ?_
  induction e' using Sym2.ind with | _ a b =>
  exact a.2 (hxS.trans (reachable_deleteEdges_of_cycle_mem hbr hc
    (Walk.fst_mem_support_of_mem_edges c hec) hx).symm)

private lemma mem_support_tail_of_enter {G : SimpleGraph V} {v : V} {A : Set V}
    (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v) :
    ∀ {a b : V} (p : G.Walk a b), a ∈ A → b ∉ A → b ≠ v → v ∈ p.support.tail
  | _, _, .nil, ha, hb, _ => (hb ha).elim
  | _, _, @Walk.cons _ _ _ z' _ haz q, ha, hb, hbv => by
    by_cases hzA : z' ∈ A
    · rw [Walk.support_cons, List.tail_cons]
      exact List.mem_of_mem_tail (mem_support_tail_of_enter hsep q hzA hb hbv)
    · have hzv : z' = v := hsep ha hzA haz
      subst hzv; rw [Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _

private lemma mem_support_tail_of_exit {G : SimpleGraph V} {v : V} {A : Set V}
    (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v)
    {a b : V} (p : G.Walk a b) (ha : a ∉ A) (hav : a ≠ v) (hb : b ∈ A) : v ∈ p.support.tail := by
  have hv : v ∈ p.support := by
    simpa [Walk.support_reverse] using
      List.mem_of_mem_tail (mem_support_tail_of_enter hsep p.reverse hb ha hav)
  cases p with
  | nil => exact (ha hb).elim
  | cons _ _ =>
    rw [Walk.support_cons, List.tail_cons]; exact (List.mem_cons.mp hv).resolve_left hav.symm

private lemma not_mem_support_of_cut_sep {G : SimpleGraph V} {v : V} {A : Set V}
    (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v)
    {x : V} (hxA : x ∈ A) {c : G.Walk x x} (hc : c.IsCycle)
    {y : V} (hyA : y ∉ A) (hyv : y ≠ v) : y ∉ c.support := by
  classical
  intro hy
  have hv1 := mem_support_tail_of_enter hsep (c.takeUntil y hy) hxA hyA hyv
  have hv2 := mem_support_tail_of_exit hsep (c.dropUntil y hy) hyA hyv hxA
  have hs : c.support = (c.takeUntil y hy).support ++ (c.dropUntil y hy).support.tail := by
    conv_lhs => rw [← c.take_spec hy, Walk.support_append]
  have htail : c.support.tail =
      (c.takeUntil y hy).support.tail ++ (c.dropUntil y hy).support.tail := by
    rw [hs, List.tail_append_of_ne_nil (Walk.support_ne_nil _)]
  have hnd := hc.support_nodup
  rw [htail, List.nodup_append] at hnd
  exact hnd.2.2 v hv1 v hv2 rfl

/-- Localized girth on the `A ∪ {v}` block separated by cut vertex `v` equals ambient girth. -/
lemma edgeGirth_induce_cut_left {G : SimpleGraph V} {v : V} {A : Set V}
    (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v) :
    ∀ {e' : Sym2 (A ∪ {v} : Set V)}, e' ∈ (G.induce (A ∪ {v} : Set V)).edgeSet →
      edgeGirth (G.induce (A ∪ {v} : Set V)) e' = edgeGirth G (e'.map Subtype.val) := by
  classical
  intro e' he'
  refine edgeGirth_eq_of_cycle_mem_induce fun w c hc hec y hy ↦ ?_
  induction e' using Sym2.ind with | _ a b =>
  have hne : a.1 ≠ b.1 := he'.ne
  have hxA : ∃ x ∈ A, x ∈ c.support := by
    rcases a.2 with ha | ha
    · exact ⟨a.1, ha, Walk.fst_mem_support_of_mem_edges c hec⟩
    · rcases b.2 with hb | hb
      · exact ⟨b.1, hb, Walk.snd_mem_support_of_mem_edges c hec⟩
      · rw [Set.mem_singleton_iff] at ha hb; exact (hne (ha.trans hb.symm)).elim
  obtain ⟨x, hxA', hx_supp⟩ := hxA
  by_contra hy_not
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hy_not
  exact not_mem_support_of_cut_sep hsep hxA' (hc.rotate hx_supp) hy_not.1 hy_not.2
    ((c.mem_support_rotate_iff x hx_supp).mpr hy)

/-- Localized girth on the `Aᶜ` block separated by cut vertex `v` equals ambient girth. -/
lemma edgeGirth_induce_cut_right {G : SimpleGraph V} {v : V} {A : Set V}
    (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v) :
    ∀ {e' : Sym2 (Aᶜ : Set V)}, e' ∈ (G.induce (Aᶜ : Set V)).edgeSet →
      edgeGirth (G.induce (Aᶜ : Set V)) e' = edgeGirth G (e'.map Subtype.val) := by
  classical
  intro e' he'
  refine edgeGirth_eq_of_cycle_mem_induce fun w c hc hec y hy ↦ ?_
  induction e' using Sym2.ind with | _ a b =>
  have hne : a.1 ≠ b.1 := he'.ne
  have hxB : ∃ x : V, x ∉ A ∧ x ≠ v ∧ x ∈ c.support := by
    by_cases hav : a.1 = v
    · exact ⟨b.1, b.2, fun h ↦ hne (hav.trans h.symm), Walk.snd_mem_support_of_mem_edges c hec⟩
    · exact ⟨a.1, a.2, hav, Walk.fst_mem_support_of_mem_edges c hec⟩
  obtain ⟨x, hxA, hxv, hx_supp⟩ := hxB
  by_contra hy_not
  rw [Set.mem_compl_iff, not_not] at hy_not
  exact not_mem_support_of_cut_sep hsep hy_not (hc.rotate hy) hxA hxv
    ((c.mem_support_rotate_iff y hy).mpr hx_supp)

/-- A walk from `x ∈ A` to `v ∉ A` across a boundary separated by `{v}` yields a neighbor of `v`
in `A`. -/
lemma walk_exit_set_to_singleton {G : SimpleGraph V} {v : V} {A : Set V}
    (hvA : v ∉ A) (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v) :
    ∀ {x : V} (_ : G.Walk x v), x ∈ A → ∃ a ∈ A, G.Adj v a
  | _, .nil, hxA => (hvA hxA).elim
  | x', @Walk.cons _ _ _ z' _ hxz q, hxA => by
    by_cases hzA : z' ∈ A
    · exact walk_exit_set_to_singleton hvA hsep q hzA
    · have hzv : z' = v := hsep hxA hzA hxz; subst hzv; exact ⟨x', hxA, hxz.symm⟩

/-- A walk from `x ∉ A ∪ {v}` to `v` across a boundary separated by `{v}` yields a neighbor of
`v` outside `A ∪ {v}`. -/
lemma walk_exit_compl_to_singleton {G : SimpleGraph V} {v : V} {A : Set V}
    (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v) :
    ∀ {x : V} (_ : G.Walk x v), x ∉ A → x ≠ v → ∃ b : V, b ∉ A ∧ b ≠ v ∧ G.Adj v b
  | _, .nil, _, hxv => (hxv rfl).elim
  | x', @Walk.cons _ _ _ z' _ hxz q, hxA, hxv => by
    by_cases hzv : z' = v
    · subst hzv; exact ⟨x', hxA, hxv, hxz.symm⟩
    · exact walk_exit_compl_to_singleton hsep q (fun hz ↦ hxv (hsep hz hxA hxz.symm)) hzv

end EdgeGirthAndCycles

/-! ### 2. $k$-Angulations and Planar Rotation Face Cycles -/

section KAngulationAndPlanarRotation

variable {V W : Type*}

/-- A simple graph `G` is a **`k`-angulation** (`3 ≤ k`) if it is connected and admits a
genus-zero planar rotation system `P : G.PlanarRotation` in which every face cycle has length `k`
and pairwise distinct vertices (i.e., is a simple cycle of length `k`). -/
def IsKAngulation (G : SimpleGraph V) (k : ℕ) : Prop :=
  3 ≤ k ∧ G.Connected ∧ ∃ P : G.PlanarRotation,
    ∀ d : G.Dart,
      Function.minimalPeriod P.facePerm d = k ∧
      Function.Injective (fun i : Fin k ↦ ((P.facePerm ^ i.1) d).fst)

/-- Definitional expansion of `IsKAngulation`. -/
theorem isKAngulation_def (G : SimpleGraph V) (k : ℕ) :
    IsKAngulation G k =
      (3 ≤ k ∧ G.Connected ∧ ∃ P : G.PlanarRotation,
        ∀ d : G.Dart,
          Function.minimalPeriod P.facePerm d = k ∧
          Function.Injective (fun i : Fin k ↦ ((P.facePerm ^ i.1) d).fst)) := rfl

/-- Logical equivalence characterization of `IsKAngulation`. -/
@[simp, grind =]
theorem isKAngulation_iff {G : SimpleGraph V} {k : ℕ} :
    IsKAngulation G k ↔
      3 ≤ k ∧ G.Connected ∧ ∃ P : G.PlanarRotation,
        ∀ d : G.Dart,
          Function.minimalPeriod P.facePerm d = k ∧
          Function.Injective (fun i : Fin k ↦ ((P.facePerm ^ i.1) d).fst) := Iff.rfl

/-- Every `k`-angulation satisfies `3 ≤ k`. -/
theorem IsKAngulation.three_le {G : SimpleGraph V} {k : ℕ} (h : IsKAngulation G k) : 3 ≤ k := h.1

/-- Every `k`-angulation is connected. -/
theorem IsKAngulation.connected {G : SimpleGraph V} {k : ℕ} (h : IsKAngulation G k) :
    G.Connected := h.2.1

/-- Every graph admitting a `PlanarRotation` has at least one dart. -/
lemma nonempty_dart_of_planarRotation {G : SimpleGraph V} (P : G.PlanarRotation) :
    Nonempty G.Dart := by
  by_contra hemp; rw [not_nonempty_iff] at hemp
  have h1 : orbitCount P.rot = 0 := by rw [orbitCount_def]; simp
  have h2 : orbitCount (dartRev G) = 0 := by rw [orbitCount_def]; simp
  have h3 : orbitCount (dartRev G * P.rot) = 0 := by rw [orbitCount_def]; simp
  have h4 : Nat.card G.Dart = 0 := by simp
  have heu := P.euler_eq_two; rw [h1, h2, h3, h4] at heu; omega

/-- Every finite `k`-angulation has at least `3` vertices. -/
theorem IsKAngulation.three_le_natCard [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsKAngulation G k) : 3 ≤ Nat.card V := by
  obtain ⟨hk, _, P, hP⟩ := h; obtain ⟨d₀⟩ := nonempty_dart_of_planarRotation P
  cases nonempty_fintype V
  have hle : Fintype.card (Fin k) ≤ Nat.card V := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective _ (hP d₀).2
  rw [Fintype.card_fin] at hle; exact hk.trans hle

/-- Every finite `k`-angulation is topologically planar. -/
theorem IsKAngulation.isTopologicallyPlanar [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsKAngulation G k) : G.IsTopologicallyPlanar :=
  (isTopologicallyPlanar_iff_isWagnerPlanar G).mpr
    (h.2.2.choose.isWagnerPlanar h.2.1 (nonempty_dart_of_planarRotation h.2.2.choose))

private lemma planarRotation_no_cut_vertex_of_face_injective [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (P : G.PlanarRotation)
    (hface : ∀ d : G.Dart, 3 ≤ Function.minimalPeriod P.facePerm d ∧
      Function.Injective (fun i : Fin (Function.minimalPeriod P.facePerm d) ↦
        ((P.facePerm ^ i.1) d).fst)) :
    ∀ v : V, ¬ G.IsCutVertex v := by
  classical
  let _ : Finite G.Dart :=
    Finite.of_injective (fun d : G.Dart ↦ d.toProd)
      (fun d₁ d₂ h ↦ by cases d₁; cases d₂; simp_all)
  intro v hv
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, -, hall⟩ := hv
  let A : Set V := {z : V | ∃ (hz : z ≠ v), (G.induce ({v}ᶜ : Set V)).Reachable ⟨u, huv⟩ ⟨z, hz⟩}
  have hvA : v ∉ A := fun ⟨h, _⟩ ↦ h rfl
  have hwA : w ∉ A := by
    rintro ⟨_, ⟨p⟩⟩
    have hv_not : v ∉ (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support := by
      rw [Walk.support_map, List.mem_map]; rintro ⟨z, _, hzv⟩; exact z.2 hzv
    exact hv_not (hall (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom))
  have hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v := by
    intro a b ⟨_, hra⟩ hbA hab; by_contra hbv
    exact hbA ⟨hbv, hra.trans (Adj.reachable (induce_adj.mpr hab))⟩
  obtain ⟨a, haA, hva⟩ :=
    walk_exit_set_to_singleton hvA hsep (hconn.preconnected u v).some ⟨huv, .rfl⟩
  obtain ⟨b, hbA, _, hvb⟩ :=
    walk_exit_compl_to_singleton hsep (hconn.preconnected w v).some hwA hwv
  let da : G.Dart := ⟨(v, a), hva⟩; let db : G.Dart := ⟨(v, b), hvb⟩
  obtain ⟨n, hn⟩ := (P.sameCycle_of_fst_eq da db rfl).exists_nat_pow_eq
  have hex : ∃ t : ℕ, t < n ∧ ((P.rot ^ t) da).snd ∈ A ∧ ((P.rot ^ (t + 1)) da).snd ∉ A := by
    have aux : ∀ k : ℕ, ((P.rot ^ k) da).snd ∉ A →
        ∃ t < k, ((P.rot ^ t) da).snd ∈ A ∧ ((P.rot ^ (t + 1)) da).snd ∉ A := by
      intro k; induction k with
      | zero => intro h0; simp only [pow_zero, Perm.coe_one, id_eq] at h0; exact (h0 haA).elim
      | succ k ih =>
        intro hk1
        by_cases hk : ((P.rot ^ k) da).snd ∈ A
        · exact ⟨k, Nat.lt_succ_self k, hk, hk1⟩
        · obtain ⟨t, htk, ht1, ht2⟩ := ih hk; exact ⟨t, Nat.lt_succ_of_lt htk, ht1, ht2⟩
    exact aux n (hn ▸ hbA)
  obtain ⟨t, -, hdtA, hdt1A⟩ := hex
  let d : G.Dart := (P.rot ^ t) da
  have hdfst : d.fst = v := by
    have hpow : (P.rot ^ (t : ℤ)) da = d := by simp [d]
    rw [← hpow, P.fst_rot_zpow]
  have hrot_notA : (P.rot d).snd ∉ A := by simpa [d, pow_succ', Perm.mul_apply] using hdt1A
  let m := Function.minimalPeriod P.facePerm d
  have hm3 : 3 ≤ m := (hface d).1
  have hinj := (hface d).2
  let f : ℕ → V := fun i ↦ ((P.facePerm ^ i) d).fst
  have hf0 : f 0 = v := by simp [f, hdfst]
  have hf1 : f 1 = (P.rot d).snd := by simp [f]
  have hfm1 : f (m - 1) = d.snd := by
    have hper : P.facePerm ((P.facePerm ^ (m - 1)) d) = d := by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
      exact Function.iterate_minimalPeriod
    have hsnd := P.facePerm_snd ((P.facePerm ^ (m - 1)) d); rw [hper] at hsnd; exact hsnd.symm
  have hstep : ∀ i : ℕ, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    have hsnd : ((P.facePerm ^ (i + 1)) d).snd = f i := by
      rw [pow_succ', Perm.mul_apply, P.facePerm_snd]
    exact (hsnd ▸ ((P.facePerm ^ (i + 1)) d).adj).symm
  have hex_exit : ∃ j : ℕ, 1 ≤ j ∧ j ≤ m - 1 ∧ f j ∈ A ∧ f (j - 1) ∉ A := by
    have aux : ∀ r : ℕ, r ≤ m - 1 → 1 ≤ r → f r ∈ A →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ r ∧ f j ∈ A ∧ f (j - 1) ∉ A := by
      intro r; induction r with
      | zero => intro _ h1 _; omega
      | succ r ih =>
        intro hrm _ hr1A
        by_cases hr0 : r = 0
        · subst hr0; exact ⟨1, le_rfl, le_rfl, hr1A, by rw [Nat.sub_self, hf0]; exact hvA⟩
        · by_cases hrA : f r ∈ A
          · obtain ⟨j, hj1, hjr, hjA, hjmA⟩ := ih (by omega) (by omega) hrA
            exact ⟨j, hj1, hjr.trans (Nat.le_succ r), hjA, hjmA⟩
          · exact ⟨r + 1, by omega, le_rfl, hr1A, by simpa using hrA⟩
    exact aux (m - 1) le_rfl (by omega) (hfm1 ▸ hdtA)
  obtain ⟨j, hj1, hjm, hjA, hjmA⟩ := hex_exit
  have hj_ge2 : 2 ≤ j := by
    by_contra hlt
    have hj_eq : j = 1 := by omega
    subst hj_eq; rw [hf1] at hjA
    exact hrot_notA hjA
  have hjm_ne : f (j - 1) ≠ v := fun heqv ↦ by
    have h0 : 0 < m := by omega
    have hjlt : j - 1 < m := by omega
    have hij := hinj (a₁ := ⟨j - 1, hjlt⟩) (a₂ := ⟨0, h0⟩) (heqv.trans hf0.symm)
    have hval := congrArg Fin.val hij
    dsimp only at hval; omega
  have hadj_j : G.Adj (f j) (f (j - 1)) := by
    have h := hstep (j - 1); rw [Nat.sub_add_cancel hj1] at h; exact h.symm
  exact hjm_ne (hsep hjA hjmA hadj_j)

/-- Every finite `k`-angulation is `2`-vertex-connected. -/
theorem IsKAngulation.isVertexConnected_two [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsKAngulation G k) : G.IsVertexConnected 2 := by
  have hcard3 := IsKAngulation.three_le_natCard h
  obtain ⟨hk, hconn, P, hP⟩ := h
  rw [isVertexConnected_two_iff, ENat.card_eq_coe_natCard]
  refine ⟨by exact_mod_cast hcard3, hconn,
    planarRotation_no_cut_vertex_of_face_injective hconn P
      fun d ↦ ⟨(hP d).1 ▸ hk, (hP d).1 ▸ (hP d).2⟩⟩

private def facePrefixWalk {G : SimpleGraph V} (P : G.PlanarRotation) (d : G.Dart) :
    (r : ℕ) → G.Walk ((P.facePerm ^ r) d).fst d.fst
  | 0 => .nil
  | r + 1 =>
    have hadj : G.Adj ((P.facePerm ^ (r + 1)) d).fst ((P.facePerm ^ r) d).fst := by
      have hsnd : ((P.facePerm ^ (r + 1)) d).snd = ((P.facePerm ^ r) d).fst := by
        rw [pow_succ', Perm.mul_apply, P.facePerm_snd]
      exact hsnd ▸ ((P.facePerm ^ (r + 1)) d).adj
    Walk.cons hadj (facePrefixWalk P d r)

private lemma facePrefixWalk_length {G : SimpleGraph V} (P : G.PlanarRotation) (d : G.Dart)
    (r : ℕ) : (facePrefixWalk P d r).length = r := by
  induction r with | zero => rfl | succ r ih => simp [facePrefixWalk, ih]

private lemma facePrefixWalk_support {G : SimpleGraph V} (P : G.PlanarRotation) (d : G.Dart)
    (r : ℕ) :
    (facePrefixWalk P d r).support =
      (List.range (r + 1)).reverse.map (fun j ↦ ((P.facePerm ^ j) d).fst) := by
  induction r with
  | zero => simp [facePrefixWalk]; rfl
  | succ r ih =>
    conv_rhs =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons]
    rw [facePrefixWalk, Walk.support_cons, ih]

/-- A face orbit of `P.facePerm` of period `m ≥ 3` with pairwise distinct initial vertices yields a
simple cycle of length `m` containing `d.edge`. -/
lemma exists_faceCycle_of_injective {G : SimpleGraph V} (P : G.PlanarRotation)
    (d : G.Dart) {m : ℕ} (hm3 : 3 ≤ m) (hper : (P.facePerm ^ m) d = d)
    (hinj : Function.Injective (fun i : Fin m ↦ ((P.facePerm ^ i.1) d).fst)) :
    ∃ c : G.Walk d.fst d.fst, c.IsCycle ∧ d.edge ∈ c.edges ∧ c.length = m := by
  have hsnd_eq : ((P.facePerm ^ (m - 1)) d).fst = d.snd := by
    have h1 : P.facePerm ((P.facePerm ^ (m - 1)) d) = d := by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]; exact hper
    have hs := P.facePerm_snd ((P.facePerm ^ (m - 1)) d); rw [h1] at hs; exact hs.symm
  let p : G.Walk d.snd d.fst := (facePrefixWalk P d (m - 1)).copy hsnd_eq rfl
  have hp_supp : p.support.Nodup := by
    rw [Walk.support_copy, facePrefixWalk_support, Nat.sub_add_cancel (by omega)]
    refine List.Nodup.map_on (fun a ha b hb hab ↦ ?_) (List.nodup_reverse.mpr List.nodup_range)
    rw [List.mem_reverse, List.mem_range] at ha hb
    exact congrArg Fin.val (@hinj ⟨a, ha⟩ ⟨b, hb⟩ hab)
  let c : G.Walk d.fst d.fst := Walk.cons d.adj p
  have hclen : c.length = m := by
    simp only [c, p, Walk.length_cons, Walk.length_copy, facePrefixWalk_length]; omega
  have hcyc : c.IsCycle :=
    Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simpa [c] using Walk.IsPath.mk' hp_supp, hclen ▸ hm3⟩
  exact ⟨c, hcyc, by simp [c], hclen⟩

/-- When the face orbit of `d` has period `≥ 3` and pairwise distinct initial vertices,
`edgeGirth G d.edge` is at most that face period. -/
lemma edgeGirth_le_minimalPeriod_of_injective {G : SimpleGraph V}
    (P : G.PlanarRotation) (d : G.Dart) (hm3 : 3 ≤ Function.minimalPeriod P.facePerm d)
    (hinj : Function.Injective (fun i : Fin (Function.minimalPeriod P.facePerm d) ↦
      ((P.facePerm ^ i.1) d).fst)) :
    edgeGirth G d.edge ≤ Function.minimalPeriod P.facePerm d := by
  have hper : (P.facePerm ^ Function.minimalPeriod P.facePerm d) d = d := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  obtain ⟨c, hcyc, hec, hlen⟩ := exists_faceCycle_of_injective P d hm3 hper hinj
  have hex : ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ d.edge ∈ w.edges := ⟨_, c, hcyc, hec⟩
  rw [edgeGirth_eq_sInf hex, ← hlen]; exact Nat.sInf_le ⟨_, c, hcyc, hec, rfl⟩

/-- Every edge of a `k`-angulation lies on a face cycle of length `k`, hence has
`edgeGirth G e ≤ k`. -/
theorem IsKAngulation.edgeGirth_le {G : SimpleGraph V} {k : ℕ}
    (h : IsKAngulation G k) {e : Sym2 V} (he : e ∈ G.edgeSet) : edgeGirth G e ≤ k := by
  obtain ⟨hk, _, P, hP⟩ := h
  induction e using Sym2.ind with | _ u v =>
  let d : G.Dart := ⟨(u, v), he⟩
  have hle := edgeGirth_le_minimalPeriod_of_injective P d ((hP d).1 ▸ hk) ((hP d).1 ▸ (hP d).2)
  rwa [(hP d).1] at hle

private lemma card_dart_eq_mul_orbitCount_of_constant_period [Finite V] {G : SimpleGraph V}
    (P : G.PlanarRotation) {k : ℕ} (hper : ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = k) :
    2 * G.edgeSet.ncard = k * orbitCount P.facePerm := by
  cases nonempty_fintype V; classical
  have hdart : Nat.card G.Dart = 2 * G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges,
      ← G.coe_edgeFinset, Set.ncard_coe_finset]
  let _ : Fintype G.Dart := Fintype.ofFinite _
  let q := Quotient.mk (SameCycle.setoid P.facePerm)
  let _ : Fintype (Quotient (SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
  have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G.Dart))
    (t := Finset.univ) (f := q) (fun _ _ ↦ Finset.mem_univ _)
  have heach : ∀ C : Quotient (SameCycle.setoid P.facePerm),
      (Finset.univ.filter fun d : G.Dart ↦ q d = C).card = k := fun C ↦ by
    induction C using Quotient.inductionOn with | _ d₀ =>
    have hset : (Finset.univ.filter fun d : G.Dart ↦ q d = ⟦d₀⟧ : Finset G.Dart) =
        ({d : G.Dart | P.facePerm.SameCycle d₀ d} : Set G.Dart).toFinset := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        Set.mem_ofPred_eq, q, Quotient.eq]; exact Perm.sameCycle_comm
    rw [hset, ← Set.ncard_coe_finset, Set.coe_toFinset, P.facePerm.ncard_setOf_sameCycle d₀,
      hper d₀]
  have hsum : Nat.card G.Dart = k * orbitCount P.facePerm := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hfib,
      Finset.sum_congr rfl fun C _ ↦ heach C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm, orbitCount_def, Nat.card_eq_fintype_card]
  rwa [hdart] at hsum

/-- Euler's formula specialized to a finite `k`-angulation: `(k - 2) * |E(G)| = k * (|V(G)| - 2)`.
-/
theorem IsKAngulation.ncard_edgeSet_mul_eq [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsKAngulation G k) : (k - 2) * G.edgeSet.ncard = k * (Nat.card V - 2) := by
  cases nonempty_fintype V
  have hcard3 : 3 ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact IsKAngulation.three_le_natCard h
  obtain ⟨hk, hconn, P, hP⟩ := h
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with | nil => exact (hw rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
  have heu := P.euler_formula hnoiso
  have hface := card_dart_eq_mul_orbitCount_of_constant_period P (fun d ↦ (hP d).1)
  have heu_nat : Fintype.card V + orbitCount P.facePerm = G.edgeSet.ncard + 2 := by omega
  have hmul : k * Fintype.card V + k * orbitCount P.facePerm = k * G.edgeSet.ncard + 2 * k := by
    nlinarith
  rw [← hface] at hmul
  have hnat : (k - 2) * G.edgeSet.ncard = k * (Fintype.card V - 2) := by
    zify [show 2 ≤ k by omega, show 2 ≤ Fintype.card V by omega]; linarith
  rwa [Nat.card_eq_fintype_card]

private lemma isKAngulation_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (iso : GA ≃g GB) {k : ℕ} (h : IsKAngulation GA k) : IsKAngulation GB k := by
  obtain ⟨hk, hconn, P, hP⟩ := h
  have hconnB : GB.Connected := by
    rw [connected_iff]; refine ⟨fun x y ↦ ?_, ⟨iso hconn.nonempty.some⟩⟩
    obtain ⟨p⟩ := hconn.preconnected (iso.symm x) (iso.symm y)
    exact ⟨(p.map iso.toHom).copy (iso.apply_symm_apply x) (iso.apply_symm_apply y)⟩
  refine ⟨hk, hconnB, P.ofIso iso, fun d ↦ ?_⟩
  let d' : GA.Dart := (isoDartEquiv iso).symm d
  have hcomm : (P.ofIso iso).facePerm = (isoDartEquiv iso).permCongr P.facePerm := by ext x <;> rfl
  have hpow : ∀ n : ℕ, ((P.ofIso iso).facePerm ^ n) d =
      isoDartEquiv iso ((P.facePerm ^ n) d') := fun n ↦ by
    have hz : (isoDartEquiv iso).permCongr (P.facePerm ^ n) =
        ((isoDartEquiv iso).permCongr P.facePerm) ^ n := by
      simpa only [Equiv.permCongrHom_coe] using
        map_pow (isoDartEquiv iso).permCongrHom P.facePerm n
    rw [hcomm, ← hz, Equiv.permCongr_apply]
  have hper : Function.minimalPeriod (P.ofIso iso).facePerm d =
      Function.minimalPeriod P.facePerm d' := by
    have h1 : Function.IsPeriodicPt (P.ofIso iso).facePerm
        (Function.minimalPeriod P.facePerm d') d := by
      change ((P.ofIso iso).facePerm ^ Function.minimalPeriod P.facePerm d') d = d
      rw [hpow, show (P.facePerm ^ Function.minimalPeriod P.facePerm d') d' = d' from by
        simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod]
      exact (isoDartEquiv iso).apply_symm_apply d
    have h2 : Function.IsPeriodicPt P.facePerm
        (Function.minimalPeriod (P.ofIso iso).facePerm d) d' := by
      change (P.facePerm ^ Function.minimalPeriod (P.ofIso iso).facePerm d) d' = d'
      apply (isoDartEquiv iso).injective; rw [← hpow]
      have hf :
          ((P.ofIso iso).facePerm ^ Function.minimalPeriod (P.ofIso iso).facePerm d) d = d := by
        simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod
      rw [hf]; exact ((isoDartEquiv iso).apply_symm_apply d).symm
    exact Nat.dvd_antisymm (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h1)
      (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp h2)
  refine ⟨hper.trans (hP d').1, fun i j hij ↦ ?_⟩
  have hfst : ∀ r : ℕ, (((P.ofIso iso).facePerm ^ r) d).fst =
      iso (((P.facePerm ^ r) d').fst) := fun r ↦ by rw [hpow]; rfl
  dsimp only at hij; rw [hfst, hfst] at hij
  exact (hP d').2 (iso.injective hij)

/-- Being a `k`-angulation is invariant under graph isomorphisms. -/
theorem Iso.isKAngulation_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    IsKAngulation G k ↔ IsKAngulation H k :=
  ⟨isKAngulation_of_iso e, isKAngulation_of_iso e.symm⟩

private lemma two_le_degree_of_isVertexConnected_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (v : V) : 2 ≤ G.degree v := by
  classical
  by_contra hlt
  have hcard : 3 ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact h2.add_one_le_natCard
  rcases (by omega : G.degree v = 0 ∨ G.degree v = 1) with h0 | h1
  · have hemp : G.neighborFinset v = ∅ :=
      Finset.card_eq_zero.mp (by rw [G.card_neighborFinset_eq_degree, h0])
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := (h2.connected (by decide)).preconnected v w
    cases p with
    | nil => exact hw rfl
    | cons hadj _ => have : _ ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hadj; simp_all
  · rw [← G.card_neighborFinset_eq_degree] at h1
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
    have huv : u ≠ v := fun heq ↦ G.loopless.irrefl v
      (heq ▸ (G.mem_neighborFinset v u).mp (hu_eq ▸ Finset.mem_singleton_self u))
    have hthird : ∃ w : V, w ≠ v ∧ w ≠ u := by
      by_contra hnone; push Not at hnone
      have hsub : (Finset.univ : Finset V) ⊆ {v, u} := fun x _ ↦ by
        by_cases hx : x = v
        · simp [hx]
        · simp [hnone x hx]
      have hle := (Finset.card_le_card hsub).trans (Finset.card_pair huv.symm).le
      rw [Finset.card_univ] at hle; omega
    obtain ⟨w, hwv, hwu⟩ := hthird
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h2.isVertexReachable v w)
      (s := {u}) (by simp) (by simpa using huv.symm) (by simpa using hwu)
    cases p with
    | nil => exact hwv rfl
    | @cons _ x _ hadj _ =>
      have hx : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hadj
      rw [hu_eq, Finset.mem_singleton] at hx
      exact hp x (List.mem_cons_of_mem _ (Walk.start_mem_support _)) (by simp [hx])

/-- Every face orbit in a planar rotation system of a finite `2`-vertex-connected simple graph
has length at least `3`. -/
lemma three_le_minimalPeriod_of_isVertexConnected_two [Finite V] {G : SimpleGraph V}
    (P : G.PlanarRotation) (h2 : G.IsVertexConnected 2) (d : G.Dart) :
    3 ≤ Function.minimalPeriod P.facePerm d := by
  cases nonempty_fintype V; classical
  set m := Function.minimalPeriod P.facePerm d
  have hpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (P.facePerm.injective.mem_periodicPts d)
  have hfix : (P.facePerm ^ m) d = d := by
    simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := P.facePerm) (x := d)
  by_contra hlt; push Not at hlt
  rcases (by omega : m = 1 ∨ m = 2) with hm | hm
  · rw [hm] at hfix; simp only [pow_one, PlanarRotation.facePerm_apply] at hfix
    have h1 : (P.rot d).snd = d.fst := by
      have := congrArg (fun x : G.Dart ↦ x.fst) hfix; simpa using this
    have hadj := (P.rot d).adj; rw [P.fst_rot d, h1] at hadj
    exact G.loopless.irrefl d.fst hadj
  · rw [hm] at hfix; simp only [pow_two, Perm.mul_apply, PlanarRotation.facePerm_apply] at hfix
    have hrot2 : P.rot (P.rot d).symm = d.symm := by
      have := congrArg Dart.symm hfix; simpa using this
    have hfst_eq : (P.rot d).snd = d.snd := by
      have h1 := congrArg (fun x : G.Dart ↦ x.fst) hrot2; rw [P.fst_rot] at h1; simpa using h1
    have hrotd : P.rot d = d := Dart.ext _ _ (Prod.ext (P.fst_rot d) hfst_eq)
    have hdeg2 := two_le_degree_of_isVertexConnected_two h2 d.fst
    have hcard_nb : 1 < (G.neighborFinset d.fst).card := by
      rw [G.card_neighborFinset_eq_degree]; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hcard_nb
    let d₁ : G.Dart := ⟨(d.fst, w₁), (G.mem_neighborFinset _ _).mp hw₁⟩
    let d₂ : G.Dart := ⟨(d.fst, w₂), (G.mem_neighborFinset _ _).mp hw₂⟩
    have hinvd : P.rot⁻¹ d = d :=
      P.rot.injective (by rw [Perm.inv_def, P.rot.apply_symm_apply, hrotd])
    have hfix_pow : ∀ k : ℤ, (P.rot ^ k) d = d := fun k ↦ by
      induction k using Int.induction_on with
      | zero => simp
      | succ k ih => rw [zpow_add_one, Perm.mul_apply, hrotd, ih]
      | pred k ih => rw [zpow_sub_one, Perm.mul_apply, hinvd, ih]
    obtain ⟨k₁, hk₁⟩ := P.sameCycle_of_fst_eq d d₁ rfl
    obtain ⟨k₂, hk₂⟩ := P.sameCycle_of_fst_eq d d₂ rfl
    rw [hfix_pow k₁] at hk₁; rw [hfix_pow k₂] at hk₂
    exact hne (congrArg (fun x : G.Dart ↦ x.snd) (hk₁.symm.trans hk₂))

end KAngulationAndPlanarRotation

/-! ### 3. Orbit Counting Helper and Cycle Witnesses -/

section CycleWitnesses

/-- If `f : α → Fin n` is `σ`-invariant, surjective, and separates distinct forward `σ`-orbits,
then `σ` has exactly `n` cycles. -/
lemma orbitCount_eq_of_surj_same {α : Type*} (σ : Perm α) {n : ℕ}
    (f : α → Fin n) (hf_step : ∀ x, f (σ x) = f x) (hf_surj : Function.Surjective f)
    (hf_same : ∀ x y, f x = f y → ∃ k : ℕ, (σ ^ k) x = y) : orbitCount σ = n := by
  have hsc : ∀ x y, σ.SameCycle x y ↔ f x = f y := fun x y ↦ by
    constructor
    · rintro ⟨k, rfl⟩
      induction k using Int.induction_on generalizing x with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one, Perm.mul_apply, ← ih (σ x)]; exact (hf_step x).symm
      | pred k ih =>
        rw [sub_eq_add_neg, zpow_add, Perm.mul_apply, zpow_neg_one]
        have hstep := hf_step (σ⁻¹ x)
        change f (σ (σ.symm x)) = f (σ.symm x) at hstep
        rw [σ.apply_symm_apply] at hstep; exact hstep.trans (ih (σ⁻¹ x))
    · intro hxy; obtain ⟨k, rfl⟩ := hf_same x y hxy; exact ⟨k, by rw [zpow_natCast]⟩
  let q : Quotient (SameCycle.setoid σ) ≃ Fin n :=
    { toFun := Quotient.lift f fun a b hab ↦ (hsc a b).mp hab
      invFun := fun c ↦ ⟦(hf_surj c).choose⟧
      left_inv := fun qx ↦ by
        induction qx using Quotient.inductionOn with | _ x =>
        exact Quotient.sound ((hsc _ _).mpr (hf_surj (f x)).choose_spec)
      right_inv := fun c ↦ (hf_surj c).choose_spec }
  rw [orbitCount_def, Nat.card_congr q, Nat.card_fin]

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` is an `n`-angulation. -/
theorem isKAngulation_cycleGraph {n : ℕ} (hn : 3 ≤ n) : IsKAngulation (cycleGraph n) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let stepInv : Fin (m + 3) := ⟨m + 2, by omega⟩
  have hadd1 : ∀ v : Fin (m + 3), (v + 1).val = (v.val + 1) % (m + 3) := fun _ ↦ rfl
  have hstepInv : ∀ v : Fin (m + 3), (v + stepInv).val = (v.val + (m + 2)) % (m + 3) := fun _ ↦ rfl
  have hstep_cancel : ∀ v : Fin (m + 3), (v + stepInv) + 1 = v := fun v ↦ by
    apply Fin.ext; rw [hadd1, hstepInv, Nat.mod_add_mod,
      show v.val + (m + 2) + 1 = v.val + (m + 3) from by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt v.isLt
  have hadd_cancel : ∀ v : Fin (m + 3), (v + 1) + stepInv = v := fun v ↦ by
    apply Fin.ext; rw [hstepInv, hadd1, Nat.mod_add_mod,
      show v.val + 1 + (m + 2) = v.val + (m + 3) from by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt v.isLt
  have hne_step : ∀ v : Fin (m + 3), v + 1 ≠ v + stepInv := fun v h ↦ by
    have hv := congrArg Fin.val h; rw [hadd1, hstepInv] at hv
    have hvlt := v.isLt
    by_cases h1 : v.val + 1 < m + 3
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases hv0 : v.val = 0
      · simp only [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m + 2 < m + 3)] at hv
        omega
      · rw [show v.val + (m + 2) = (v.val - 1) + (m + 3) from by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv
        omega
    · have hv_eq : v.val = m + 2 := by omega
      rw [hv_eq, show m + 2 + 1 = m + 3 from rfl, Nat.mod_self,
        show m + 2 + (m + 2) = (m + 1) + (m + 3) from by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : m + 1 < m + 3)] at hv
      omega
  have hstep_iff : ∀ a b : Fin (m + 3), a = b + 1 ↔ b = a + stepInv := fun a b ↦
    ⟨fun h ↦ by subst h; exact (hadd_cancel b).symm,
      fun h ↦ by subst h; exact (hstep_cancel a).symm⟩
  have hconn : (cycleGraph (m + 3)).Connected := by
    rw [connected_iff]; refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
    have hto0 : ∀ x : Fin (m + 3), (cycleGraph (m + 3)).Reachable 0 x := fun x ↦ by
      rcases x with ⟨k, hk⟩
      induction k with
      | zero => exact .rfl
      | succ k ih =>
        have hk' : k < m + 3 := by omega
        have hfe : (⟨k, hk'⟩ + 1 : Fin (m + 3)) = ⟨k + 1, hk⟩ :=
          Fin.ext (by change (k + 1) % (m + 3) = k + 1; exact Nat.mod_eq_of_lt hk)
        exact (ih hk').trans (hfe ▸ cycleGraph_adj_add_one hn ⟨k, hk'⟩).reachable
    exact (hto0 u).symm.trans (hto0 v)
  let rotFun : (cycleGraph (m + 3)).Dart → (cycleGraph (m + 3)).Dart := fun d ↦
    if d.snd = d.fst + 1 then
      ⟨(d.fst, d.fst + stepInv), by
        have hstep : d.fst = (d.fst + stepInv) + 1 := (hstep_cancel d.fst).symm
        have hadj := (cycleGraph_adj_add_one hn (d.fst + stepInv)).symm
        rw [← hstep] at hadj; exact hadj⟩
    else ⟨(d.fst, d.fst + 1), cycleGraph_adj_add_one hn d.fst⟩
  have hrot_inv : Function.Involutive rotFun := fun d ↦ by
    dsimp only [rotFun]
    split_ifs with h1 h2 h3
    · exact absurd h2.symm (hne_step d.fst)
    · exact Dart.ext _ _ (Prod.ext rfl h1.symm)
    · refine Dart.ext _ _ (Prod.ext rfl ?_)
      rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj d.adj with hs | hs
      · exact (h1 hs).elim
      · exact ((hstep_iff d.fst d.snd).mp hs).symm
    · exact absurd rfl h3
  let rot : Perm (cycleGraph (m + 3)).Dart := hrot_inv.toPerm
  have hfst : ∀ d, (rot d).fst = d.fst := fun d ↦ by
    dsimp only [rot, Function.Involutive.coe_toPerm, rotFun]; split_ifs <;> rfl
  have hsame : ∀ d₁ d₂ : (cycleGraph (m + 3)).Dart, d₁.fst = d₂.fst → rot.SameCycle d₁ d₂ := by
    intro d₁ d₂ h12
    by_cases heq : d₁ = d₂
    · subst heq; exact Perm.SameCycle.refl _ _
    · have hcase : rot d₁ = d₂ := by
        dsimp only [rot, Function.Involutive.coe_toPerm, rotFun]
        split_ifs with h
        · refine Dart.ext _ _ (Prod.ext h12 ?_)
          rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj d₂.adj with h2 | h2
          · exfalso; apply heq; exact Dart.ext _ _ (Prod.ext h12 (h.trans (by rw [h2, h12])))
          · exact ((hstep_iff d₁.fst d₂.snd).mp (h12 ▸ h2)).symm
        · refine Dart.ext _ _ (Prod.ext h12 ?_)
          rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj d₂.adj with h2 | h2
          · rw [h2, h12]
          · exfalso; apply heq; refine Dart.ext _ _ (Prod.ext h12 ?_)
            rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj d₁.adj with h1 | h1
            · exact (h h1).elim
            · have e1 := (hstep_iff d₁.fst d₁.snd).mp h1
              have e2 := (hstep_iff d₁.fst d₂.snd).mp (h12 ▸ h2)
              exact e1.trans e2.symm
      exact ⟨1, by simpa using hcase⟩
  let facePerm : Perm (cycleGraph (m + 3)).Dart := dartRev (cycleGraph (m + 3)) * rot
  have hface_pow : ∀ (r : ℕ) (d : (cycleGraph (m + 3)).Dart),
      (((facePerm ^ r) d).fst.val = if d.snd = d.fst + 1 then
        (d.fst.val + (m + 2) * r) % (m + 3) else (d.fst.val + r) % (m + 3)) ∧
      (((facePerm ^ r) d).snd = ((facePerm ^ r) d).fst + 1 ↔ d.snd = d.fst + 1) := by
    intro r; induction r with
    | zero => intro d; split_ifs with h <;> simp [h, Nat.mod_eq_of_lt d.fst.isLt]
    | succ r ih =>
      intro d; rw [pow_succ', Perm.mul_apply]; obtain ⟨hf, hs⟩ := ih d
      let x := (facePerm ^ r) d
      have hfx : (facePerm x).fst = if x.snd = x.fst + 1 then x.fst + stepInv else x.fst + 1 := by
        change ((rot x).symm).fst = _
        dsimp only [rot, Function.Involutive.coe_toPerm, rotFun]; split_ifs <;> rfl
      have hsx : (facePerm x).snd = x.fst := by change ((rot x).symm).snd = x.fst; exact hfst x
      split_ifs with h
      · have hx1 : x.snd = x.fst + 1 := hs.mpr h
        have hfx' : (facePerm x).fst = x.fst + stepInv := by simpa [hx1] using hfx
        have hfv : (facePerm x).fst.val = (x.fst.val + (m + 2)) % (m + 3) := by rw [hfx', hstepInv]
        have hf' : x.fst.val = (d.fst.val + (m + 2) * r) % (m + 3) := by
          rw [hf, ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
        refine ⟨?_, ?_⟩
        · rw [hfv, hf', Nat.mod_add_mod, show d.fst.val + (m + 2) * r + (m + 2) =
            d.fst.val + (m + 2) * (r + 1) from by ring]
        · rw [hsx, hfx']; exact ⟨fun _ ↦ h, fun _ ↦ (hstep_cancel x.fst).symm⟩
      · have hx1 : x.snd ≠ x.fst + 1 := fun hc ↦ h (hs.mp hc)
        have hfx' : (facePerm x).fst = x.fst + 1 := by simpa [hx1] using hfx
        have hfv : (facePerm x).fst.val = (x.fst.val + 1) % (m + 3) := by rw [hfx', hadd1]
        have hf' : x.fst.val = (d.fst.val + r) % (m + 3) := by
          rw [hf, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
        refine ⟨?_, ?_⟩
        · rw [hfv, hf', Nat.mod_add_mod, show d.fst.val + r + 1 = d.fst.val + (r + 1) from by ring]
        · rw [hsx, hfx']; refine ⟨fun hc ↦ False.elim ?_, fun hc ↦ (h hc).elim⟩
          have hc' := congrArg Fin.val hc; rw [hadd1, hadd1, Nat.mod_add_mod] at hc'
          have hxlt := x.fst.isLt
          by_cases hlt2 : x.fst.val + 1 + 1 < m + 3
          · rw [Nat.mod_eq_of_lt hlt2] at hc'; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hc'; omega
  have hper_m : ∀ d : (cycleGraph (m + 3)).Dart, (facePerm ^ (m + 3)) d = d := fun d ↦ by
    obtain ⟨hf, hs⟩ := hface_pow (m + 3) d
    have hfeq : ((facePerm ^ (m + 3)) d).fst = d.fst := by
      apply Fin.ext; rw [hf]; split_ifs
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.fst.isLt]
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt d.fst.isLt]
    refine Dart.ext _ _ (Prod.ext hfeq ?_)
    by_cases hd : d.snd = d.fst + 1
    · have h1 := hs.mpr hd; rw [hfeq] at h1; exact h1.trans hd.symm
    · have hnd : ((facePerm ^ (m + 3)) d).snd ≠ ((facePerm ^ (m + 3)) d).fst + 1 :=
        fun hc ↦ hd (hs.mp hc)
      rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj ((facePerm ^ (m + 3)) d).adj with h1 | h1
      · exact (hnd h1).elim
      · rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj d.adj with h2 | h2
        · exact (hd h2).elim
        · exact ((hstep_iff d.fst _).mp (hfeq ▸ h1)).trans ((hstep_iff d.fst d.snd).mp h2).symm
  have hrot_orb : orbitCount rot = m + 3 :=
    orbitCount_eq_of_surj_same rot (fun d ↦ d.fst) hfst
      (fun v ↦ ⟨⟨(v, v + 1), cycleGraph_adj_add_one hn v⟩, rfl⟩)
      fun d₁ d₂ h12 ↦ (hsame d₁ d₂ h12).exists_nat_pow_eq
  have hrev_orb : orbitCount (dartRev (cycleGraph (m + 3))) = m + 3 := by
    have h2 := (dartRev_isPerfectMatching (cycleGraph (m + 3))).two_mul_orbitCount
    have hcard : Nat.card (cycleGraph (m + 3)).Dart = 2 * (m + 3) := by
      rw [Nat.card_eq_fintype_card, (cycleGraph (m + 3)).dart_card_eq_twice_card_edges,
        card_edgeFinset_cycleGraph hn]
    omega
  have hface_orb : orbitCount facePerm = 2 := by
    refine orbitCount_eq_of_surj_same facePerm (fun d ↦ if d.snd = d.fst + 1 then 0 else 1)
      (fun d ↦ ?_) (fun i ↦ ?_) (fun d₁ d₂ hid ↦ ?_)
    · obtain ⟨_, hs⟩ := hface_pow 1 d; simp only [pow_one] at hs
      by_cases h : d.snd = d.fst + 1
      · simp [h, hs.mpr h]
      · have : (facePerm d).snd ≠ (facePerm d).fst + 1 := fun hc ↦ h (hs.mp hc)
        simp [h, this]
    · fin_cases i
      · exact ⟨⟨(0, 1), cycleGraph_adj_add_one hn 0⟩, by simp⟩
      · refine ⟨⟨(0, 0 + stepInv), ?_⟩, ?_⟩
        · have hstep : (0 : Fin (m + 3)) = (0 + stepInv) + 1 := (hstep_cancel 0).symm
          have hadj := (cycleGraph_adj_add_one hn (0 + stepInv)).symm
          rw [← hstep] at hadj; exact hadj
        · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm (hne_step 0)
    · by_cases h1 : d₁.snd = d₁.fst + 1
      · have h2 : d₂.snd = d₂.fst + 1 := by by_contra hc; simp [h1, hc] at hid
        let k := (m + 2) * d₂.fst.val + d₁.fst.val
        refine ⟨k, ?_⟩
        obtain ⟨hf, hs⟩ := hface_pow k d₁
        have hfeq : ((facePerm ^ k) d₁).fst = d₂.fst := by
          apply Fin.ext; rw [hf, ite_eq_left_iff.mpr (fun hc ↦ (hc h1).elim)]
          have hid' : d₁.fst.val + (m + 2) * k =
              (m + 3) * (d₁.fst.val + (m + 1) * d₂.fst.val) + d₂.fst.val := by simp [k]; ring
          rw [hid', Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt d₂.fst.isLt
        refine Dart.ext _ _ (Prod.ext hfeq ?_); rw [hs.mpr h1, hfeq, h2]
      · have h2 : d₂.snd ≠ d₂.fst + 1 := fun hc ↦ by simp [h1, hc] at hid
        let k := (m + 2) * d₁.fst.val + d₂.fst.val
        refine ⟨k, ?_⟩
        obtain ⟨hf, hs⟩ := hface_pow k d₁
        have hfeq : ((facePerm ^ k) d₁).fst = d₂.fst := by
          apply Fin.ext; rw [hf, ite_eq_right_iff.mpr (fun hc ↦ (h1 hc).elim)]
          have hid' : d₁.fst.val + k = (m + 3) * d₁.fst.val + d₂.fst.val := by simp [k]; ring
          rw [hid', Nat.mul_add_mod]
          exact Nat.mod_eq_of_lt d₂.fst.isLt
        refine Dart.ext _ _ (Prod.ext hfeq ?_)
        have hnd : ((facePerm ^ k) d₁).snd ≠ ((facePerm ^ k) d₁).fst + 1 := fun hc ↦ h1 (hs.mp hc)
        rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj ((facePerm ^ k) d₁).adj with ha | ha
        · exact (hnd ha).elim
        · rcases eq_add_one_or_eq_add_one_of_cycleGraph_adj d₂.adj with hb | hb
          · exact (h2 hb).elim
          · exact ((hstep_iff d₂.fst _).mp (hfeq ▸ ha)).trans ((hstep_iff d₂.fst d₂.snd).mp hb).symm
  let P : (cycleGraph (m + 3)).PlanarRotation :=
    { rot := rot, fst_rot := hfst, sameCycle_of_fst_eq := hsame
      euler_eq_two := by
        have hfp : dartRev (cycleGraph (m + 3)) * rot = facePerm := rfl
        have hcard : Nat.card (cycleGraph (m + 3)).Dart = 2 * (m + 3) := by
          rw [Nat.card_eq_fintype_card, (cycleGraph (m + 3)).dart_card_eq_twice_card_edges,
            card_edgeFinset_cycleGraph hn]
        change (orbitCount rot : ℤ) + orbitCount (dartRev (cycleGraph (m + 3))) +
          orbitCount (dartRev (cycleGraph (m + 3)) * rot) =
          Nat.card (cycleGraph (m + 3)).Dart + 2
        rw [hrot_orb, hrev_orb, hfp, hface_orb, hcard]; push_cast; ring }
  refine ⟨hn, hconn, P, fun d ↦ ?_⟩
  have hinj : Function.Injective (fun i : Fin (m + 3) ↦ ((P.facePerm ^ i.1) d).fst) := by
    intro i j hij
    obtain ⟨hi, _⟩ := hface_pow i.1 d; obtain ⟨hj, _⟩ := hface_pow j.1 d
    have hval := congrArg Fin.val hij
    change ((facePerm ^ i.1) d).fst.val = ((facePerm ^ j.1) d).fst.val at hval
    rw [hi, hj] at hval; apply Fin.ext
    split_ifs at hval
    · have hmod := congrArg (fun t ↦ (t + (i.1 + j.1)) % (m + 3)) hval
      simp only [Nat.mod_add_mod] at hmod
      rw [show d.fst.val + (m + 2) * i.1 + (i.1 + j.1) =
          (m + 3) * i.1 + (d.fst.val + j.1) from by ring,
        show d.fst.val + (m + 2) * j.1 + (i.1 + j.1) =
          (m + 3) * j.1 + (d.fst.val + i.1) from by ring,
        Nat.mul_add_mod, Nat.mul_add_mod] at hmod
      have h2 := congrArg (fun t ↦ (t + (m + 3 - d.fst.val)) % (m + 3)) hmod
      simp only [Nat.mod_add_mod] at h2
      have hdlt := d.fst.isLt
      rw [show d.fst.val + j.1 + (m + 3 - d.fst.val) = j.1 + (m + 3) from by omega,
        show d.fst.val + i.1 + (m + 3 - d.fst.val) = i.1 + (m + 3) from by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt i.2] at h2
      exact h2.symm
    · have h2 := congrArg (fun t ↦ (t + (m + 3 - d.fst.val)) % (m + 3)) hval
      simp only [Nat.mod_add_mod] at h2
      have hdlt := d.fst.isLt
      rw [show d.fst.val + i.1 + (m + 3 - d.fst.val) = i.1 + (m + 3) from by omega,
        show d.fst.val + j.1 + (m + 3 - d.fst.val) = j.1 + (m + 3) from by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2
      exact h2
  have hper : Function.minimalPeriod P.facePerm d = m + 3 := by
    refine le_antisymm ((by change (P.facePerm ^ (m + 3)) d = d; exact hper_m d :
        Function.IsPeriodicPt P.facePerm (m + 3) d).minimalPeriod_le (by omega)) ?_
    by_contra hlt
    have hpos : 0 < Function.minimalPeriod P.facePerm d :=
      Function.minimalPeriod_pos_of_mem_periodicPts (P.facePerm.injective.mem_periodicPts d)
    have hfix : (P.facePerm ^ Function.minimalPeriod P.facePerm d) d = d := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod
    have hij := @hinj ⟨Function.minimalPeriod P.facePerm d, by omega⟩ ⟨0, by omega⟩
      (by simpa using congrArg (fun x : (cycleGraph (m + 3)).Dart ↦ x.fst) hfix)
    have := congrArg Fin.val hij; simp at this; omega
  refine ⟨hper, fun i j hij ↦ ?_⟩
  have hi : i.1 < m + 3 := by omega
  have hj : j.1 < m + 3 := by omega
  exact Fin.ext (congrArg Fin.val (@hinj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij))

/-- `K_2` is not a `k`-angulation for any `k`. -/
theorem not_isKAngulation_completeGraph_fin2 (k : ℕ) :
    ¬ IsKAngulation (completeGraph (Fin 2)) k := by
  intro h; have := IsKAngulation.three_le_natCard h; simp at this

end CycleWitnesses

end Papers.arxiv_2508_20946
