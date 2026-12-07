module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.List.Cycle
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Discrete Oriented Loops on Simple Graphs

This module develops unrooted discrete oriented loops on a simple graph, their minimal cyclic
periods, multiplicities, repetition powers, primitive decomposition `ξ = (π ξ)^m`, and embeddings
under induced subgraphs, corresponding to the combinatorial preliminaries in Section 1 of
Yves Le Jan, *Loop clusters on complete graphs* (`arXiv:2504.16976v2`).

## Main declarations

* `Papers.«arxiv-2504.16976».IsDiscreteLoop` and `Papers.«arxiv-2504.16976».DiscreteLoop`:
  unrooted discrete oriented loops on a simple graph `G : SimpleGraph X`, represented as nonempty
  cyclic walks in `Cycle X` along `G.Adj`, together with length, vertex support, directed steps,
  undirected occupied edges, connectedness of traversed vertices, and induced-subgraph embeddings
  `ofInduce`.
* `Papers.«arxiv-2504.16976».DiscreteLoop.period`, `multiplicity`, `IsPrimitive`, `loopPow`, and
  `toPrimitive`: minimal cyclic shift period, loop multiplicity, repetition power, and canonical
  decomposition `ξ = (π ξ)^m` into a primitive loop and its multiplicity.

## Source correspondence

* Section 1 (`completeloops3-1.tex`, lines 73–82): discrete oriented loops, multiplicity,
  primitive projection `π`, and induced-subgraph restriction.
-/

public section

namespace Papers.arxiv_2504_16976

/-! ### 1. Discrete Oriented Loops on a Simple Graph -/

private theorem cycle_chain_coe_iff_getElem {X : Type*} {r : X → X → Prop} {l : List X} :
    Cycle.Chain r (l : Cycle X) ↔
      ∀ i : Fin l.length, r l[i.1] (l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos)) := by
  rcases l with _ | ⟨a, m⟩
  · simp
  · rw [Cycle.chain_coe_cons, ← List.cons_append, List.isChain_iff_getElem]
    simp only [List.length_append, List.length_singleton]
    constructor
    · intro h ⟨i, hi⟩
      have hi' : i + 1 < (a :: m).length + 1 := Nat.add_lt_add_right hi 1
      have hi_app : i < ((a :: m) ++ [a]).length := by
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_trans hi (Nat.lt_succ_self _)
      have hi'_app : i + 1 < ((a :: m) ++ [a]).length := by
        rw [List.length_append, List.length_singleton]
        exact hi'
      have hstep := h i hi'
      have hleft : ((a :: m) ++ [a])[i]'hi_app = (a :: m)[i] := List.getElem_append_left hi
      rw [hleft] at hstep
      by_cases hlt : i + 1 < (a :: m).length
      · have hright : ((a :: m) ++ [a])[i + 1]'hi'_app = (a :: m)[i + 1] :=
          List.getElem_append_left hlt
        rw [hright] at hstep
        have hmod : (i + 1) % (a :: m).length = i + 1 := Nat.mod_eq_of_lt hlt
        have hidx : (a :: m)[(i + 1) % (a :: m).length]'(Nat.mod_lt _ (by simp)) =
            (a :: m)[i + 1]'hlt := by
          congr 1
        rw [hidx]
        exact hstep
      · have heq : i + 1 = (a :: m).length := by omega
        have hright : ((a :: m) ++ [a])[i + 1]'hi'_app = a := by
          rw [List.getElem_append_right (by omega)]
          simp [heq]
        rw [hright] at hstep
        have hmod : (i + 1) % (a :: m).length = 0 := by rw [heq, Nat.mod_self]
        have hidx : (a :: m)[(i + 1) % (a :: m).length]'(Nat.mod_lt _ (by simp)) = a := by
          trans (a :: m)[0]
          · congr 1
          · rfl
        rw [hidx]
        exact hstep
    · intro h i hi'
      have hi : i < (a :: m).length := Nat.lt_of_succ_lt_succ hi'
      have hi_app : i < ((a :: m) ++ [a]).length := by
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_trans hi (Nat.lt_succ_self _)
      have hi'_app : i + 1 < ((a :: m) ++ [a]).length := by
        rw [List.length_append, List.length_singleton]
        exact hi'
      have hstep := h ⟨i, hi⟩
      have hleft : ((a :: m) ++ [a])[i]'hi_app = (a :: m)[i] := List.getElem_append_left hi
      rw [hleft]
      by_cases hlt : i + 1 < (a :: m).length
      · have hright : ((a :: m) ++ [a])[i + 1]'hi'_app = (a :: m)[i + 1] :=
          List.getElem_append_left hlt
        rw [hright]
        have hmod : (i + 1) % (a :: m).length = i + 1 := Nat.mod_eq_of_lt hlt
        have hidx : (a :: m)[(i + 1) % (a :: m).length]'(Nat.mod_lt _ (by simp)) =
            (a :: m)[i + 1]'hlt := by
          congr 1
        rwa [hidx] at hstep
      · have heq : i + 1 = (a :: m).length := by omega
        have hright : ((a :: m) ++ [a])[i + 1]'hi'_app = a := by
          rw [List.getElem_append_right (by omega)]
          simp [heq]
        rw [hright]
        have hmod : (i + 1) % (a :: m).length = 0 := by rw [heq, Nat.mod_self]
        have hidx : (a :: m)[(i + 1) % (a :: m).length]'(Nat.mod_lt _ (by simp)) = a := by
          trans (a :: m)[0]
          · congr 1
          · rfl
        rwa [hidx] at hstep

private theorem cycle_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Cycle.map f) := by
  intro c₁ c₂ h
  induction c₁ using Quotient.inductionOn' with | _ l₁ =>
  induction c₂ using Quotient.inductionOn' with | _ l₂ =>
  simp only [Cycle.mk''_eq_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h ⊢
  obtain ⟨n, hn⟩ := h
  rw [← List.map_rotate] at hn
  exact ⟨n, List.map_injective_iff.mpr hf hn⟩

/-- Predicate stating that `c : Cycle X` is a discrete oriented loop on `G : SimpleGraph X`, i.e.,
a nonempty cyclic walk whose consecutive vertices are adjacent in `G`. -/
@[expose] def IsDiscreteLoop {X : Type*} (G : SimpleGraph X) (c : Cycle X) : Prop :=
  c ≠ Cycle.nil ∧ c.Chain G.Adj

/-- Unfolding equation for `IsDiscreteLoop`. -/
theorem isDiscreteLoop_def {X : Type*} (G : SimpleGraph X) (c : Cycle X) :
    IsDiscreteLoop G c = (c ≠ Cycle.nil ∧ c.Chain G.Adj) :=
  rfl

/-- Characterization of `IsDiscreteLoop` as nonemptiness and cyclic adjacency. -/
@[simp, grind =]
theorem isDiscreteLoop_iff {X : Type*} (G : SimpleGraph X) (c : Cycle X) :
    IsDiscreteLoop G c ↔ c ≠ Cycle.nil ∧ c.Chain G.Adj :=
  Iff.rfl

/-- Every discrete oriented loop on a loopless graph has length at least `2`. -/
theorem two_le_length_of_isDiscreteLoop {X : Type*} {G : SimpleGraph X} {c : Cycle X}
    (hc : IsDiscreteLoop G c) : 2 ≤ c.length := by
  induction c using Quotient.inductionOn' with | _ l =>
  simp only [Cycle.mk''_eq_coe, isDiscreteLoop_iff, Cycle.length_coe] at hc ⊢
  rcases l with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · exact absurd Cycle.coe_nil hc.1
  · rw [Cycle.chain_singleton] at hc
    exact (G.loopless.irrefl a hc.2).elim
  · simp

/-- The type of unrooted discrete oriented loops on `G : SimpleGraph X`. -/
@[expose] def DiscreteLoop {X : Type*} (G : SimpleGraph X) : Type _ :=
  { c : Cycle X // IsDiscreteLoop G c }

namespace DiscreteLoop

/-- Underlying cyclic word of a discrete oriented loop. -/
@[expose] def toCycle {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) : Cycle X :=
  ξ.1

/-- The underlying cycle of `ξ : DiscreteLoop G` satisfies `IsDiscreteLoop G`. -/
theorem isDiscreteLoop {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    IsDiscreteLoop G ξ.toCycle :=
  ξ.2

/-- The underlying cycle of a discrete oriented loop is nonempty. -/
theorem toCycle_ne_nil {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.toCycle ≠ Cycle.nil :=
  ξ.2.1

/-- Consecutive vertices of `ξ.toCycle` are adjacent in `G`. -/
theorem chain_adj {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.toCycle.Chain G.Adj :=
  ξ.2.2

/-- Construct a `DiscreteLoop G` from `c : Cycle X` and a proof of `IsDiscreteLoop G c`. -/
@[expose] def mk {X : Type*} {G : SimpleGraph X} (c : Cycle X) (hc : IsDiscreteLoop G c) :
    DiscreteLoop G :=
  ⟨c, hc⟩

/-- Underlying cycle of `DiscreteLoop.mk`. -/
@[simp, grind =]
theorem toCycle_mk {X : Type*} {G : SimpleGraph X} (c : Cycle X) (hc : IsDiscreteLoop G c) :
    (mk c hc).toCycle = c :=
  rfl

/-- Reconstructing `ξ` from `ξ.toCycle` returns `ξ`. -/
@[simp]
theorem mk_toCycle {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    mk ξ.toCycle ξ.isDiscreteLoop = ξ :=
  rfl

/-- Two discrete oriented loops are equal if and only if their underlying cycles are equal. -/
@[ext]
theorem ext {X : Type*} {G : SimpleGraph X} {ξ₁ ξ₂ : DiscreteLoop G}
    (h : ξ₁.toCycle = ξ₂.toCycle) : ξ₁ = ξ₂ :=
  Subtype.ext h

/-- `DiscreteLoop.toCycle` is injective. -/
theorem toCycle_injective {X : Type*} {G : SimpleGraph X} :
    Function.Injective (toCycle (G := G)) :=
  fun _ _ ↦ ext

instance {X : Type*} [DecidableEq X] {G : SimpleGraph X} : DecidableEq (DiscreteLoop G) :=
  fun ξ₁ ξ₂ ↦ decidable_of_iff (ξ₁.toCycle = ξ₂.toCycle) ⟨ext, congrArg toCycle⟩

instance {X : Type*} [Countable X] {G : SimpleGraph X} : Countable (DiscreteLoop G) := by
  have hsurj : Function.Surjective (Cycle.ofList : List X → Cycle X) := Quot.exists_rep
  have : Countable (Cycle X) := hsurj.countable
  exact toCycle_injective.countable

instance {X : Type*} {G : SimpleGraph X} : MeasurableSpace (DiscreteLoop G) := ⊤

instance {X : Type*} {G : SimpleGraph X} : DiscreteMeasurableSpace (DiscreteLoop G) :=
  ⟨fun _ ↦ trivial⟩

/-- Length (number of directed steps) of a discrete oriented loop. -/
@[expose] def length {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) : ℕ :=
  ξ.toCycle.length

/-- Unfolding equation for `DiscreteLoop.length`. -/
theorem length_def {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.length = ξ.toCycle.length :=
  rfl

/-- Length of `DiscreteLoop.mk`. -/
@[simp]
theorem length_mk {X : Type*} {G : SimpleGraph X} (c : Cycle X) (hc : IsDiscreteLoop G c) :
    (mk c hc).length = c.length :=
  rfl

/-- Every discrete oriented loop has length at least `2`. -/
theorem two_le_length {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) : 2 ≤ ξ.length :=
  two_le_length_of_isDiscreteLoop ξ.isDiscreteLoop

/-- Every discrete oriented loop has positive length. -/
theorem length_pos {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) : 0 < ξ.length :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) ξ.two_le_length

/-- Finite set of vertices visited by a discrete oriented loop. -/
@[expose] def vertices {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    Finset X :=
  ξ.toCycle.toFinset

/-- Unfolding equation for `DiscreteLoop.vertices`. -/
theorem vertices_def {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.vertices = ξ.toCycle.toFinset :=
  rfl

/-- Vertex set of `DiscreteLoop.mk`. -/
@[simp]
theorem vertices_mk {X : Type*} [DecidableEq X] {G : SimpleGraph X} (c : Cycle X)
    (hc : IsDiscreteLoop G c) : (mk c hc).vertices = c.toFinset :=
  rfl

/-- Membership in `ξ.vertices` is equivalent to membership in `ξ.toCycle`. -/
@[simp, grind =]
theorem mem_vertices_iff {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G)
    (x : X) : x ∈ ξ.vertices ↔ x ∈ ξ.toCycle := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  change x ∈ ξ.toCycle.toFinset ↔ x ∈ ξ.toCycle
  rw [← hl, Cycle.mk_eq_coe, Cycle.coe_toFinset, List.mem_toFinset, Cycle.mem_coe_iff]

/-- The vertex support of any discrete oriented loop is nonempty. -/
theorem vertices_nonempty {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.vertices.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty, vertices_def, Ne, Cycle.toFinset_eq_nil]
  exact ξ.toCycle_ne_nil

/-- Every discrete oriented loop visits at least two distinct vertices. -/
theorem two_le_card_vertices {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) : 2 ≤ ξ.vertices.card := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hlen : 2 ≤ l.length := by simpa [length_def, ← hl] using ξ.two_le_length
  have hchain : Cycle.Chain G.Adj (l : Cycle X) := by simpa [← hl] using ξ.chain_adj
  rw [cycle_chain_coe_iff_getElem] at hchain
  have hadj := hchain ⟨0, by omega⟩
  have hmod : (0 + 1) % l.length = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [hmod] at hadj
  have hne : l[0] ≠ l[1] := G.ne_of_adj hadj
  have hsub : ({l[0], l[1]} : Finset X) ⊆ ξ.vertices := by
    intro z hz
    rw [mem_vertices_iff, ← hl, Cycle.mem_coe_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> exact List.getElem_mem _
  calc
    2 = ({l[0], l[1]} : Finset X).card := (Finset.card_pair hne).symm
    _ ≤ ξ.vertices.card := Finset.card_le_card hsub

/-- The number of distinct vertices visited by `ξ` is at most `ξ.length`. -/
theorem card_vertices_le_length {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) : ξ.vertices.card ≤ ξ.length := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  rw [vertices_def, length_def, ← hl, Cycle.coe_toFinset, Cycle.length_coe]
  exact List.toFinset_card_le l

/-- `(x, y)` occurs as a consecutive directed step along the discrete oriented loop `ξ`. -/
@[expose] def HasDirectedStep {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) (x y : X) :
    Prop :=
  ∃ l : List X, (l : Cycle X) = ξ.toCycle ∧
    ∃ i : Fin l.length, l[i.1] = x ∧ l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos) = y

/-- Unfolding equation for `DiscreteLoop.HasDirectedStep`. -/
theorem hasDirectedStep_def {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) (x y : X) :
    ξ.HasDirectedStep x y =
      (∃ l : List X, (l : Cycle X) = ξ.toCycle ∧
        ∃ i : Fin l.length, l[i.1] = x ∧ l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos) = y) :=
  rfl

/-- For any fixed list representative `l` of `ξ.toCycle`, `ξ.HasDirectedStep x y` holds iff `(x, y)`
appears as a cyclically consecutive pair in `l`. -/
theorem hasDirectedStep_iff_of_coe_eq {X : Type*} {G : SimpleGraph X} {ξ : DiscreteLoop G}
    {l : List X} (hl : (l : Cycle X) = ξ.toCycle) {x y : X} :
    ξ.HasDirectedStep x y ↔
      ∃ i : Fin l.length, l[i.1] = x ∧ l[(i.1 + 1) % l.length]'(Nat.mod_lt _ i.pos) = y := by
  constructor
  · rintro ⟨l', hl', ⟨i, hx, hy⟩⟩
    have hrot : l ~r l' := Cycle.coe_eq_coe.mp (hl.trans hl'.symm)
    obtain ⟨n, rfl⟩ := hrot
    have hlen : 0 < l.length := by simpa using i.pos
    let k : ℕ := i.1
    have hx' : (l.rotate n)[k]'(i.2) = x := hx
    have hy' : (l.rotate n)[(k + 1) % (l.rotate n).length]'(Nat.mod_lt _ i.pos) = y := hy
    refine ⟨⟨(k + n) % l.length, Nat.mod_lt _ hlen⟩, ?_, ?_⟩
    · simpa [List.getElem_rotate] using hx'
    · rw [List.getElem_rotate] at hy'
      have heq_idx : ((k + n) % l.length + 1) % l.length =
          ((k + 1) % (l.rotate n).length + n) % l.length := by
        rw [List.length_rotate, Nat.mod_add_mod, eq_comm, Nat.mod_add_mod, Nat.add_right_comm]
      have hget : l[((k + n) % l.length + 1) % l.length]'(Nat.mod_lt _ hlen) =
          l[((k + 1) % (l.rotate n).length + n) % l.length]'(Nat.mod_lt _ hlen) := by
        congr 1
      exact hget.trans hy'
  · intro h
    exact ⟨l, hl, h⟩

/-- Every directed step of `ξ` follows an edge of `G`. -/
theorem HasDirectedStep.adj {X : Type*} {G : SimpleGraph X} {ξ : DiscreteLoop G} {x y : X}
    (h : ξ.HasDirectedStep x y) : G.Adj x y := by
  obtain ⟨l, hl, i, rfl, rfl⟩ := h
  have hchain : Cycle.Chain G.Adj (l : Cycle X) := by simpa [hl] using ξ.chain_adj
  exact (cycle_chain_coe_iff_getElem.mp hchain) i

/-- Endpoints of a directed step in `ξ` are distinct. -/
theorem HasDirectedStep.ne {X : Type*} {G : SimpleGraph X} {ξ : DiscreteLoop G} {x y : X}
    (h : ξ.HasDirectedStep x y) : x ≠ y :=
  G.ne_of_adj h.adj

/-- Source vertex of a directed step belongs to `ξ.vertices`. -/
theorem HasDirectedStep.mem_vertices_left {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {x y : X} (h : ξ.HasDirectedStep x y) : x ∈ ξ.vertices := by
  obtain ⟨l, hl, i, rfl, -⟩ := h
  rw [mem_vertices_iff, ← hl, Cycle.mem_coe_iff]
  exact List.getElem_mem _

/-- Target vertex of a directed step belongs to `ξ.vertices`. -/
theorem HasDirectedStep.mem_vertices_right {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {x y : X} (h : ξ.HasDirectedStep x y) : y ∈ ξ.vertices := by
  obtain ⟨l, hl, i, -, rfl⟩ := h
  rw [mem_vertices_iff, ← hl, Cycle.mem_coe_iff]
  exact List.getElem_mem _

/-- Undirected edge `{x, y}` is traversed (in at least one orientation) by `ξ`. -/
@[expose] def HasEdge {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) (x y : X) : Prop :=
  ξ.HasDirectedStep x y ∨ ξ.HasDirectedStep y x

/-- Unfolding equation for `DiscreteLoop.HasEdge`. -/
theorem hasEdge_def {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) (x y : X) :
    ξ.HasEdge x y = (ξ.HasDirectedStep x y ∨ ξ.HasDirectedStep y x) :=
  rfl

/-- Characterization of `DiscreteLoop.HasEdge`. -/
@[simp, grind =]
theorem hasEdge_iff {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) (x y : X) :
    ξ.HasEdge x y ↔ ξ.HasDirectedStep x y ∨ ξ.HasDirectedStep y x :=
  Iff.rfl

/-- `DiscreteLoop.HasEdge` is symmetric. -/
@[symm]
theorem HasEdge.symm {X : Type*} {G : SimpleGraph X} {ξ : DiscreteLoop G} {x y : X}
    (h : ξ.HasEdge x y) : ξ.HasEdge y x :=
  Or.symm h

/-- Symmetry equivalence for `DiscreteLoop.HasEdge`. -/
theorem hasEdge_comm {X : Type*} {G : SimpleGraph X} (ξ : DiscreteLoop G) (x y : X) :
    ξ.HasEdge x y ↔ ξ.HasEdge y x :=
  ⟨HasEdge.symm, HasEdge.symm⟩

/-- Every undirected edge traversed by `ξ` is an edge of `G`. -/
theorem HasEdge.adj {X : Type*} {G : SimpleGraph X} {ξ : DiscreteLoop G} {x y : X}
    (h : ξ.HasEdge x y) : G.Adj x y :=
  h.elim HasDirectedStep.adj fun h' ↦ h'.adj.symm

/-- Endpoints of an undirected edge traversed by `ξ` are distinct. -/
theorem HasEdge.ne {X : Type*} {G : SimpleGraph X} {ξ : DiscreteLoop G} {x y : X}
    (h : ξ.HasEdge x y) : x ≠ y :=
  G.ne_of_adj h.adj

/-- Left endpoint of a traversed edge belongs to `ξ.vertices`. -/
theorem HasEdge.mem_vertices_left {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {x y : X} (h : ξ.HasEdge x y) : x ∈ ξ.vertices :=
  h.elim HasDirectedStep.mem_vertices_left HasDirectedStep.mem_vertices_right

/-- Right endpoint of a traversed edge belongs to `ξ.vertices`. -/
theorem HasEdge.mem_vertices_right {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {x y : X} (h : ξ.HasEdge x y) : y ∈ ξ.vertices :=
  h.symm.mem_vertices_left

/-- Connectedness of the vertex support of a loop: any symmetric relation containing all edges
traversed by `ξ` connects every pair of vertices in `ξ.vertices` via its reflexive-transitive
closure. -/
theorem reflTransGen_of_hasEdge {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) {R : X → X → Prop} (hR_symm : ∀ x y, R x y → R y x)
    (hR : ∀ x y, ξ.HasEdge x y → R x y) {u v : X} (hu : u ∈ ξ.vertices) (hv : v ∈ ξ.vertices) :
    Relation.ReflTransGen R u v := by
  have hrt_symm : ∀ {a b : X}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b hab
    induction hab with
    | refl => exact .refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hR_symm _ _ hbc) ih
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hreach : ∀ m (hm : m < l.length), Relation.ReflTransGen R l[0] l[m] := by
    intro m hm
    induction m with
    | zero => exact .refl
    | succ m ih =>
      have hm' : m < l.length := Nat.lt_of_succ_lt hm
      have hstep : ξ.HasDirectedStep l[m] l[m + 1] := by
        rw [hasDirectedStep_iff_of_coe_eq hl]
        exact ⟨⟨m, hm'⟩, rfl, by simp [Nat.mod_eq_of_lt hm]⟩
      exact (ih hm').tail (hR _ _ (Or.inl hstep))
  rw [mem_vertices_iff, ← hl, Cycle.mem_coe_iff] at hu hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (hrt_symm (hreach i hi)).trans (hreach j hj)

/-- Embed a discrete oriented loop on the induced subgraph `G.induce (D : Set X)` into `G`. -/
@[expose] def ofInduce {X : Type*} {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) : DiscreteLoop G :=
  mk (ξ.toCycle.map Subtype.val)
    ⟨by simpa using ξ.toCycle_ne_nil, Cycle.chain_map Subtype.val |>.mpr ξ.chain_adj⟩

/-- Underlying cycle of `DiscreteLoop.ofInduce`. -/
@[simp]
theorem toCycle_ofInduce {X : Type*} {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    (ofInduce ξ).toCycle = ξ.toCycle.map Subtype.val :=
  rfl

/-- `DiscreteLoop.ofInduce` is injective. -/
theorem ofInduce_injective {X : Type*} {G : SimpleGraph X} {D : Finset X} :
    Function.Injective (ofInduce (G := G) (D := D)) := by
  intro ξ₁ ξ₂ h
  apply ext
  exact cycle_map_injective Subtype.val_injective (congrArg toCycle h)

/-- `DiscreteLoop.ofInduce` preserves loop length. -/
@[simp]
theorem length_ofInduce {X : Type*} {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    (ofInduce ξ).length = ξ.length := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  simp [length_def, ← hl]

/-- Vertex set of `DiscreteLoop.ofInduce` is the image of `ξ.vertices` under `Subtype.val`. -/
theorem vertices_ofInduce {X : Type*} [DecidableEq X] {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    (ofInduce ξ).vertices = ξ.vertices.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext x
  simp [mem_vertices_iff]

/-- Every vertex of `ofInduce ξ` lies in `D`. -/
theorem vertices_ofInduce_subset {X : Type*} [DecidableEq X] {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    (ofInduce ξ).vertices ⊆ D := by
  intro x hx
  rw [vertices_ofInduce, Finset.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

/-- The range of `DiscreteLoop.ofInduce` consists precisely of loops whose vertices lie in `D`. -/
theorem range_ofInduce {X : Type*} [DecidableEq X] {G : SimpleGraph X} {D : Finset X} :
    Set.range (ofInduce (G := G) (D := D)) = {ξ : DiscreteLoop G | ξ.vertices ⊆ D} := by
  ext ξ
  constructor
  · rintro ⟨ζ, rfl⟩
    exact vertices_ofInduce_subset ζ
  · intro hsub
    rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
    rw [Cycle.mk_eq_coe] at hl
    have hlD : ∀ x ∈ l, x ∈ D := by
      intro x hx
      apply hsub
      rw [mem_vertices_iff, ← hl, Cycle.mem_coe_iff]
      exact hx
    let lD : List D := l.pmap Subtype.mk hlD
    have hmap : lD.map Subtype.val = l := by
      refine List.ext_getElem (by simp [lD]) fun i h₁ h₂ ↦ ?_
      simp [lD]
    have hne : (lD : Cycle D) ≠ Cycle.nil := by
      rw [Ne, Cycle.coe_eq_nil]
      intro hnil
      have : l = [] := by simpa [hnil] using hmap.symm
      exact ξ.toCycle_ne_nil (by simp [← hl, this])
    have hchain : (lD : Cycle D).Chain (G.induce (D : Set X)).Adj := by
      have hmap_chain : ((lD : Cycle D).map Subtype.val).Chain G.Adj := by
        rw [Cycle.map_coe, hmap, hl]
        exact ξ.chain_adj
      exact (Cycle.chain_map (f := Subtype.val)).mp hmap_chain
    refine ⟨mk (lD : Cycle D) ⟨hne, hchain⟩, ?_⟩
    apply ext
    change Cycle.map Subtype.val (lD : Cycle D) = ξ.toCycle
    rw [Cycle.map_coe, hmap, hl]

/-- `DiscreteLoop.ofInduce` preserves directed steps between vertices of `D`. -/
@[simp]
theorem hasDirectedStep_ofInduce_iff {X : Type*} {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) (x y : D) :
    (ofInduce ξ).HasDirectedStep x.1 y.1 ↔ ξ.HasDirectedStep x y := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hl' : ((l.map Subtype.val : List X) : Cycle X) = (ofInduce ξ).toCycle := by
    simp [toCycle_ofInduce, ← hl]
  rw [hasDirectedStep_iff_of_coe_eq hl', hasDirectedStep_iff_of_coe_eq hl]
  constructor
  · rintro ⟨i, hx, hy⟩
    have hi : i.1 < l.length := by simpa using i.2
    refine ⟨⟨i.1, hi⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · simpa using hx
    · simpa using hy
  · rintro ⟨i, hx, hy⟩
    refine ⟨⟨i.1, by simp [i.2]⟩, ?_, ?_⟩
    · simp [hx]
    · simp [hy]

/-- `DiscreteLoop.ofInduce` preserves undirected occupied edges between vertices of `D`. -/
theorem hasEdge_ofInduce_iff {X : Type*} {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) (x y : D) :
    (ofInduce ξ).HasEdge x.1 y.1 ↔ ξ.HasEdge x y := by
  simp [HasEdge]

/-! ### 2. Period, Multiplicity, and Primitive Loops -/

private def listPeriod {X : Type*} [DecidableEq X] (l : List X) (hl : l ≠ []) : ℕ :=
  Nat.find (⟨l.length, List.length_pos_of_ne_nil hl, l.rotate_length⟩ :
    ∃ n, 0 < n ∧ l.rotate n = l)

private theorem listPeriod_pos {X : Type*} [DecidableEq X] {l : List X} (hl : l ≠ []) :
    0 < listPeriod l hl :=
  (Nat.find_spec (⟨l.length, List.length_pos_of_ne_nil hl, l.rotate_length⟩ :
    ∃ n, 0 < n ∧ l.rotate n = l)).1

private theorem rotate_listPeriod {X : Type*} [DecidableEq X] {l : List X} (hl : l ≠ []) :
    l.rotate (listPeriod l hl) = l :=
  (Nat.find_spec (⟨l.length, List.length_pos_of_ne_nil hl, l.rotate_length⟩ :
    ∃ n, 0 < n ∧ l.rotate n = l)).2

private theorem rotate_mul_eq_self {X : Type*} {l : List X} {p : ℕ} (hp : l.rotate p = l) :
    ∀ q : ℕ, l.rotate (p * q) = l
  | 0 => by simp
  | q + 1 => by rw [Nat.mul_succ, ← List.rotate_rotate, rotate_mul_eq_self hp q, hp]

private theorem rotate_eq_self_iff_listPeriod_dvd {X : Type*} [DecidableEq X] {l : List X}
    (hl : l ≠ []) (n : ℕ) : l.rotate n = l ↔ listPeriod l hl ∣ n := by
  set p := listPeriod l hl
  have hp_pos : 0 < p := listPeriod_pos hl
  have hp_rot : l.rotate p = l := rotate_listPeriod hl
  constructor
  · intro hn
    have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
    have hrem : l.rotate (n % p) = l := by
      calc
        l.rotate (n % p) = (l.rotate (p * (n / p))).rotate (n % p) := by
          rw [rotate_mul_eq_self hp_rot]
        _ = l.rotate n := by rw [List.rotate_rotate, hdiv]
        _ = l := hn
    by_cases h0 : n % p = 0
    · exact Nat.dvd_of_mod_eq_zero h0
    · exfalso
      have hlt : n % p < p := Nat.mod_lt n hp_pos
      exact Nat.find_min _ hlt ⟨Nat.pos_of_ne_zero h0, hrem⟩
  · rintro ⟨q, rfl⟩
    exact rotate_mul_eq_self hp_rot q

private theorem listPeriod_dvd_length {X : Type*} [DecidableEq X] {l : List X} (hl : l ≠ []) :
    listPeriod l hl ∣ l.length :=
  (rotate_eq_self_iff_listPeriod_dvd hl l.length).mp l.rotate_length

private theorem listPeriod_le_length {X : Type*} [DecidableEq X] {l : List X} (hl : l ≠ []) :
    listPeriod l hl ≤ l.length :=
  Nat.le_of_dvd (List.length_pos_of_ne_nil hl) (listPeriod_dvd_length hl)

private theorem rotate_eq_rotate_iff_mod_listPeriod {X : Type*} [DecidableEq X] {l : List X}
    (hl : l ≠ []) (i j : ℕ) :
    l.rotate i = l.rotate j ↔ i % listPeriod l hl = j % listPeriod l hl := by
  wlog hij : i ≤ j generalizing i j
  · rw [eq_comm, this j i (by omega), eq_comm]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  have hcomm : l.rotate (i + d) = (l.rotate d).rotate i := by
    rw [Nat.add_comm, ← List.rotate_rotate]
  rw [hcomm, eq_comm, List.rotate_eq_rotate, rotate_eq_self_iff_listPeriod_dvd hl]
  simpa [Nat.ModEq] using (Nat.modEq_iff_dvd' hij).symm

private theorem card_lists_toFinset_eq_listPeriod {X : Type*} [DecidableEq X] {l : List X}
    (hl : l ≠ []) : (l : Cycle X).lists.toFinset.card = listPeriod l hl := by
  set p := listPeriod l hl
  have hp_pos : 0 < p := listPeriod_pos hl
  let φ : Fin p → List X := fun i ↦ l.rotate i.1
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    ext
    have hmod := (rotate_eq_rotate_iff_mod_listPeriod hl i.1 j.1).mp hij
    simpa [p, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] using hmod
  have himg : (Finset.univ : Finset (Fin p)).image φ = (l : Cycle X).lists.toFinset := by
    ext l'
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Multiset.mem_toFinset,
      Cycle.mem_lists_iff_coe_eq, Cycle.coe_eq_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact List.IsRotated.forall l i.1
    · intro hrot
      obtain ⟨n, rfl⟩ := hrot.symm
      refine ⟨⟨n % p, Nat.mod_lt n hp_pos⟩, ?_⟩
      exact (rotate_eq_rotate_iff_mod_listPeriod hl (n % p) n).mpr (Nat.mod_mod n p)
  rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]

private def listPow {X : Type*} (u : List X) (m : ℕ) : List X :=
  (List.replicate m u).flatten

private theorem listPow_zero {X : Type*} (u : List X) : listPow u 0 = [] :=
  rfl

private theorem listPow_succ {X : Type*} (u : List X) (m : ℕ) :
    listPow u (m + 1) = u ++ listPow u m :=
  rfl

private theorem length_listPow {X : Type*} (u : List X) (m : ℕ) :
    (listPow u m).length = m * u.length := by
  simp [listPow]

private theorem getElem_listPow {X : Type*} (u : List X) (hu : u ≠ []) (m : ℕ) (idx : ℕ)
    (hidx : idx < (listPow u m).length) :
    (listPow u m)[idx] = u[idx % u.length]'(Nat.mod_lt idx (List.length_pos_of_ne_nil hu)) := by
  induction m generalizing idx with
  | zero => simp [listPow_zero] at hidx
  | succ m ih =>
    by_cases hlt : idx < u.length
    · have hleft : (u ++ listPow u m)[idx]'(by simpa [listPow_succ] using hidx) = u[idx] :=
        List.getElem_append_left hlt
      simpa [listPow_succ, Nat.mod_eq_of_lt hlt] using hleft
    · have hge : u.length ≤ idx := Nat.le_of_not_lt hlt
      have hidx' : idx - u.length < (listPow u m).length := by
        have hlen : idx < u.length + (listPow u m).length := by
          simpa [listPow_succ, List.length_append] using hidx
        exact Nat.sub_lt_left_of_lt_add hge hlen
      have hright : (u ++ listPow u m)[idx]'(by simpa [listPow_succ] using hidx) =
          (listPow u m)[idx - u.length] :=
        List.getElem_append_right hge
      calc
        (listPow u (m + 1))[idx] = (listPow u m)[idx - u.length] := hright
        _ = u[(idx - u.length) % u.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hu)) :=
          ih (idx - u.length) hidx'
        _ = u[idx % u.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hu)) := by
          congr 1
          exact (Nat.mod_eq_sub_mod hge).symm

private theorem rotate_one_listPow {X : Type*} (u : List X) (hu : u ≠ []) (m : ℕ) :
    (listPow u m).rotate 1 = listPow (u.rotate 1) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [listPow]
  have hu' : u.rotate 1 ≠ [] := by simpa using hu
  refine List.ext_getElem (by simp [length_listPow]) fun idx h₁ h₂ ↦ ?_
  rw [List.getElem_rotate, getElem_listPow (u.rotate 1) hu']
  simp only [length_listPow, List.length_rotate] at h₁ h₂ ⊢
  rw [getElem_listPow u hu, List.getElem_rotate]
  congr 1
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left u.length m), Nat.mod_add_mod]

private theorem rotate_listPow {X : Type*} (u : List X) (hu : u ≠ []) (m n : ℕ) :
    (listPow u m).rotate n = listPow (u.rotate n) m := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have hu1 : u.rotate 1 ≠ [] := by simpa using hu
    rw [Nat.add_comm, ← List.rotate_rotate, rotate_one_listPow u hu m, ih (u.rotate 1) hu1]
    simp [List.rotate_rotate, Nat.add_comm]

private theorem eq_listPow_take {X : Type*} {l : List X} {p : ℕ} (hp_pos : 0 < p)
    (hp_dvd : p ∣ l.length) (hp_rot : l.rotate p = l) :
    l = listPow (l.take p) (l.length / p) := by
  rcases eq_or_ne l [] with rfl | hl
  · simp [listPow]
  have hlen_pos : 0 < l.length := List.length_pos_of_ne_nil hl
  have hp_le : p ≤ l.length := Nat.le_of_dvd hlen_pos hp_dvd
  have htake_len : (l.take p).length = p := List.length_take_of_le hp_le
  have htake_ne : l.take p ≠ [] := by
    intro h
    have : p = 0 := by simpa [h] using htake_len.symm
    omega
  have hmul : (l.length / p) * p = l.length := Nat.div_mul_cancel hp_dvd
  refine List.ext_getElem (by simp [length_listPow, htake_len, hmul]) fun idx h₁ h₂ ↦ ?_
  rw [getElem_listPow (l.take p) htake_ne]
  simp only [htake_len, List.getElem_take]
  have hdiv : idx % p + p * (idx / p) = idx := by
    rw [Nat.add_comm]
    exact Nat.div_add_mod idx p
  have hrot_q : l.rotate (p * (idx / p)) = l := rotate_mul_eq_self hp_rot (idx / p)
  have hmod_lt : idx % p < l.length := Nat.lt_of_lt_of_le (Nat.mod_lt idx hp_pos) hp_le
  have hrot_idx : (l.rotate (p * (idx / p)))[idx % p]'(by simpa using hmod_lt) = l[idx] := by
    rw [List.getElem_rotate]
    congr 1
    rw [hdiv, Nat.mod_eq_of_lt h₁]
  rw [← hrot_idx]
  simp [hrot_q]

/-- Minimal positive cyclic shift period of a discrete oriented loop `ξ`, defined as the number of
distinct list representatives of `ξ.toCycle`. -/
@[expose] def period {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) : ℕ :=
  ξ.toCycle.lists.toFinset.card

/-- Unfolding equation for `DiscreteLoop.period`. -/
theorem period_def {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.period = ξ.toCycle.lists.toFinset.card :=
  rfl

private theorem period_eq_listPeriod {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {l : List X} (hl : (l : Cycle X) = ξ.toCycle) (hne : l ≠ []) :
    ξ.period = listPeriod l hne := by
  rw [period_def, ← hl]
  exact card_lists_toFinset_eq_listPeriod hne

/-- For any list representative `l` of `ξ.toCycle`, `l.rotate n = l` iff `ξ.period ∣ n`. -/
theorem rotate_eq_self_iff_period_dvd {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {l : List X} (hl : (l : Cycle X) = ξ.toCycle) (n : ℕ) :
    l.rotate n = l ↔ ξ.period ∣ n := by
  have hne : l ≠ [] := fun hnil ↦ ξ.toCycle_ne_nil (by simp [← hl, hnil])
  rw [period_eq_listPeriod hl hne]
  exact rotate_eq_self_iff_listPeriod_dvd hne n

/-- Rotating any list representative `l` of `ξ.toCycle` by `ξ.period` yields `l`. -/
theorem rotate_period_eq_self {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {l : List X} (hl : (l : Cycle X) = ξ.toCycle) :
    l.rotate ξ.period = l :=
  (rotate_eq_self_iff_period_dvd hl ξ.period).mpr (dvd_refl _)

/-- The period of any discrete oriented loop is positive. -/
theorem period_pos {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    0 < ξ.period := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hne : l ≠ [] := fun hnil ↦ ξ.toCycle_ne_nil (by simp [← hl, hnil])
  rw [period_eq_listPeriod hl hne]
  exact listPeriod_pos hne

/-- The period of any discrete oriented loop is at least `1`. -/
theorem one_le_period {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    1 ≤ ξ.period :=
  ξ.period_pos

/-- The period of `ξ` divides `ξ.length`. -/
theorem period_dvd_length {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.period ∣ ξ.length := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hlen : ξ.length = l.length := by simp [length_def, ← hl]
  rw [hlen, ← rotate_eq_self_iff_period_dvd hl]
  exact l.rotate_length

/-- The period of `ξ` is at most `ξ.length`. -/
theorem period_le_length {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.period ≤ ξ.length :=
  Nat.le_of_dvd ξ.length_pos ξ.period_dvd_length

/-- Multiplicity of a discrete oriented loop `ξ`, defined as `ξ.length / ξ.period`. -/
@[expose] def multiplicity {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ℕ :=
  ξ.length / ξ.period

/-- Unfolding equation for `DiscreteLoop.multiplicity`. -/
theorem multiplicity_def {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.multiplicity = ξ.length / ξ.period :=
  rfl

/-- Product of `ξ.multiplicity` and `ξ.period` equals `ξ.length`. -/
theorem multiplicity_mul_period {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) : ξ.multiplicity * ξ.period = ξ.length :=
  Nat.div_mul_cancel ξ.period_dvd_length

/-- Multiplicity of any discrete oriented loop is positive. -/
theorem multiplicity_pos {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    0 < ξ.multiplicity := by
  have h := ξ.multiplicity_mul_period
  have hpos := ξ.length_pos
  exact Nat.pos_of_ne_zero fun hm ↦ by simp [hm] at h; omega

/-- Multiplicity of any discrete oriented loop is at least `1`. -/
theorem one_le_multiplicity {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    1 ≤ ξ.multiplicity :=
  ξ.multiplicity_pos

/-- Every list representative `l` of `ξ.toCycle` is the concatenation of `ξ.multiplicity` copies
of its prefix of length `ξ.period`. -/
theorem eq_flatten_replicate_take_period {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {l : List X} (hl : (l : Cycle X) = ξ.toCycle) :
    l = (List.replicate ξ.multiplicity (l.take ξ.period)).flatten := by
  have hlen : ξ.length = l.length := by simp [length_def, ← hl]
  rw [multiplicity_def, hlen]
  exact eq_listPow_take ξ.period_pos (hlen ▸ ξ.period_dvd_length) (rotate_period_eq_self hl)

private theorem isDiscreteLoop_take_period {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {l : List X} (hl : (l : Cycle X) = ξ.toCycle) :
    IsDiscreteLoop G ((l.take ξ.period : List X) : Cycle X) := by
  have hlen : l.length = ξ.length := by simp [length_def, ← hl]
  have hp_le : ξ.period ≤ l.length := hlen ▸ ξ.period_le_length
  have htake_len : (l.take ξ.period).length = ξ.period := List.length_take_of_le hp_le
  have hne : ((l.take ξ.period : List X) : Cycle X) ≠ Cycle.nil := by
    rw [Ne, Cycle.coe_eq_nil]
    intro h
    have : ξ.period = 0 := by simpa [h] using htake_len.symm
    exact Nat.ne_of_gt ξ.period_pos this
  refine ⟨hne, cycle_chain_coe_iff_getElem.mpr fun i ↦ ?_⟩
  have hl_eq : l = listPow (l.take ξ.period) ξ.multiplicity := eq_flatten_replicate_take_period hl
  have hchain : Cycle.Chain G.Adj (l : Cycle X) := by simpa [hl] using ξ.chain_adj
  rw [cycle_chain_coe_iff_getElem] at hchain
  let k : ℕ := i.1
  have hk_t : k < (l.take ξ.period).length := i.2
  have hk_p : k < ξ.period := by simpa [htake_len] using hk_t
  have hk_l : k < l.length := Nat.lt_of_lt_of_le hk_p hp_le
  have hadj : G.Adj l[k] (l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega))) := hchain ⟨k, hk_l⟩
  have htake_ne : l.take ξ.period ≠ [] := fun h ↦ hne (by simp [h])
  have hnext : l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) =
      (l.take ξ.period)[(k + 1) % (l.take ξ.period).length]'(Nat.mod_lt _ i.pos) := by
    have hidx : (k + 1) % l.length < (listPow (l.take ξ.period) ξ.multiplicity).length := by
      rw [← hl_eq]
      exact Nat.mod_lt _ (by omega)
    have hpow_get := getElem_listPow (l.take ξ.period) htake_ne ξ.multiplicity _ hidx
    have hl_get : l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega)) =
        (listPow (l.take ξ.period) ξ.multiplicity)[(k + 1) % l.length]'hidx := by
      congr!
    rw [hl_get, hpow_get]
    congr 1
    have hdvd : (l.take ξ.period).length ∣ l.length := by
      rw [htake_len, hlen]
      exact ξ.period_dvd_length
    exact Nat.mod_mod_of_dvd (k + 1) hdvd
  have hcurr : l[k] = (l.take ξ.period)[k] := (List.getElem_take).symm
  rwa [hcurr, hnext] at hadj

/-- Every discrete oriented loop on a loopless graph has minimal period at least `2`. -/
theorem two_le_period {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    2 ≤ ξ.period := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hdl := isDiscreteLoop_take_period hl
  have h2 := two_le_length_of_isDiscreteLoop hdl
  have hp_le : ξ.period ≤ l.length := by simpa [length_def, ← hl] using ξ.period_le_length
  simpa [Cycle.length_coe, List.length_take_of_le hp_le] using h2

/-- A discrete oriented loop is primitive if its multiplicity is `1` (equivalently, it has no
nontrivial cyclic period). -/
@[expose] def IsPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    Prop :=
  ξ.multiplicity = 1

/-- Unfolding equation for `DiscreteLoop.IsPrimitive`. -/
theorem isPrimitive_def {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.IsPrimitive = (ξ.multiplicity = 1) :=
  rfl

/-- Characterization of `DiscreteLoop.IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.IsPrimitive ↔ ξ.multiplicity = 1 :=
  Iff.rfl

/-- A discrete oriented loop is primitive iff its period equals its length. -/
theorem isPrimitive_iff_period_eq_length {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) : ξ.IsPrimitive ↔ ξ.period = ξ.length := by
  rw [isPrimitive_iff]
  constructor
  · intro h
    simpa [h] using ξ.multiplicity_mul_period
  · intro h
    rw [multiplicity_def, h]
    exact Nat.div_self ξ.length_pos

/-- Every duplicate-free discrete oriented loop (such as a simple polygon) is primitive. -/
theorem IsPrimitive.of_nodup {X : Type*} [DecidableEq X] {G : SimpleGraph X} {ξ : DiscreteLoop G}
    (hnodup : ξ.toCycle.Nodup) : ξ.IsPrimitive := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hlnodup : l.Nodup := by simpa [← hl] using hnodup
  have hne : l ≠ [] := fun h ↦ ξ.toCycle_ne_nil (by simp [← hl, h])
  rw [isPrimitive_iff_period_eq_length]
  have hp_rot := rotate_period_eq_self hl
  rw [hlnodup.rotate_eq_self_iff] at hp_rot
  rcases hp_rot with hmod | rfl
  · have hdvd : l.length ∣ ξ.period := Nat.dvd_of_mod_eq_zero hmod
    have hlen : ξ.length = l.length := by simp [length_def, ← hl]
    exact Nat.le_antisymm ξ.period_le_length (Nat.le_of_dvd ξ.period_pos (hlen ▸ hdvd))
  · exact (hne rfl).elim

private def cyclePow {X : Type*} (c : Cycle X) (m : ℕ) : Cycle X :=
  Quot.liftOn c (fun l ↦ (listPow l m : Cycle X)) fun l₁ l₂ hrot ↦ by
    obtain ⟨n, rfl⟩ := hrot
    rcases eq_or_ne l₁ [] with rfl | hl₁
    · simp [listPow]
    · simp only [Cycle.coe_eq_coe]
      exact ⟨n, rotate_listPow l₁ hl₁ m n⟩

private theorem cyclePow_coe {X : Type*} (l : List X) (m : ℕ) :
    cyclePow (l : Cycle X) m = (listPow l m : Cycle X) :=
  rfl

/-- Repeat a discrete oriented loop `η` consecutively `m` times (`1 ≤ m`). -/
def loopPow {X : Type*} {G : SimpleGraph X} (η : DiscreteLoop G) (m : ℕ) (hm : 1 ≤ m) :
    DiscreteLoop G :=
  mk (cyclePow η.toCycle m) <| by
    rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
    rw [Cycle.mk_eq_coe] at hu
    have hu_ne : u ≠ [] := fun h ↦ η.toCycle_ne_nil (by simp [← hu, h])
    have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
    rw [← hu, cyclePow_coe]
    have hw_len : (listPow u m).length = m * u.length := length_listPow u m
    have hw_pos : 0 < m * u.length := Nat.mul_pos hm hu_pos
    have hw_ne : (listPow u m : Cycle X) ≠ Cycle.nil := by
      rw [Ne, Cycle.coe_eq_nil]
      intro hw
      have : m * u.length = 0 := by simpa [hw] using hw_len.symm
      omega
    refine ⟨hw_ne, cycle_chain_coe_iff_getElem.mpr fun idx ↦ ?_⟩
    have hchain : Cycle.Chain G.Adj (u : Cycle X) := by simpa [hu] using η.chain_adj
    rw [cycle_chain_coe_iff_getElem] at hchain
    let j : ℕ := idx.1
    rw [getElem_listPow u hu_ne m j idx.2,
      getElem_listPow u hu_ne m ((j + 1) % (listPow u m).length) (Nat.mod_lt _ idx.pos)]
    have hdvd : u.length ∣ (listPow u m).length := by
      rw [hw_len]
      exact dvd_mul_left u.length m
    have hmod : ((j + 1) % (listPow u m).length) % u.length = (j + 1) % u.length :=
      Nat.mod_mod_of_dvd (j + 1) hdvd
    simpa [j, hmod] using hchain ⟨j % u.length, Nat.mod_lt j hu_pos⟩

/-- Representative of `(η.loopPow m hm).toCycle` from a list representative of `η.toCycle`. -/
theorem toCycle_loopPow_of_coe_eq {X : Type*} {G : SimpleGraph X} {η : DiscreteLoop G}
    {u : List X} (hu : (u : Cycle X) = η.toCycle) (m : ℕ) (hm : 1 ≤ m) :
    (η.loopPow m hm).toCycle = ((List.replicate m u).flatten : Cycle X) := by
  have hdef : (η.loopPow m hm).toCycle = cyclePow η.toCycle m := rfl
  rw [hdef, ← hu, cyclePow_coe]
  rfl

/-- First power of a loop is the loop itself. -/
@[simp]
theorem loopPow_one {X : Type*} {G : SimpleGraph X} (η : DiscreteLoop G) :
    η.loopPow 1 (le_refl 1) = η := by
  ext
  rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
  rw [Cycle.mk_eq_coe] at hu
  rw [toCycle_loopPow_of_coe_eq hu]
  simp [hu]

/-- Length of `η.loopPow m hm` equals `m * η.length`. -/
@[simp]
theorem length_loopPow {X : Type*} {G : SimpleGraph X} (η : DiscreteLoop G) (m : ℕ) (hm : 1 ≤ m) :
    (η.loopPow m hm).length = m * η.length := by
  rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
  rw [Cycle.mk_eq_coe] at hu
  rw [length_def, toCycle_loopPow_of_coe_eq hu, Cycle.length_coe]
  simp [length_def, ← hu]

/-- Repeating a loop `m ≥ 1` times preserves its minimal cyclic period. -/
@[simp]
theorem period_loopPow {X : Type*} [DecidableEq X] {G : SimpleGraph X} (η : DiscreteLoop G)
    (m : ℕ) (hm : 1 ≤ m) : (η.loopPow m hm).period = η.period := by
  rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
  rw [Cycle.mk_eq_coe] at hu
  have hu_ne : u ≠ [] := fun h ↦ η.toCycle_ne_nil (by simp [← hu, h])
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  have hw : ((listPow u m : List X) : Cycle X) = (η.loopPow m hm).toCycle :=
    (toCycle_loopPow_of_coe_eq hu m hm).symm
  set p := (η.loopPow m hm).period
  set q := η.period
  have hp_dvd_q : p ∣ q := by
    rw [← rotate_eq_self_iff_period_dvd hw]
    rw [rotate_listPow u hu_ne m q, rotate_period_eq_self hu]
  have hq_dvd_p : q ∣ p := by
    rw [← rotate_eq_self_iff_period_dvd hu]
    have hp_rot : (listPow u m).rotate p = listPow u m := rotate_period_eq_self hw
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    have hi_w : i < (listPow u m).length := by
      rw [length_listPow]
      exact Nat.lt_of_lt_of_le h₂ (Nat.le_mul_of_pos_left _ hm)
    have hstep := congrArg (fun l ↦ l[i]?) hp_rot
    have hw_pos : 0 < (listPow u m).length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_w
    rw [List.getElem?_eq_getElem (by simpa using hi_w), List.getElem?_eq_getElem hi_w,
      Option.some_inj, List.getElem_rotate] at hstep
    rw [getElem_listPow u hu_ne m _ (Nat.mod_lt _ hw_pos),
      getElem_listPow u hu_ne m i hi_w] at hstep
    rw [List.getElem_rotate]
    have hmod : ((i + p) % (listPow u m).length) % u.length = (i + p) % u.length := by
      rw [length_listPow]
      exact Nat.mod_mod_of_dvd (i + p) (dvd_mul_left u.length m)
    simpa [hmod, Nat.mod_eq_of_lt h₂] using hstep
  exact Nat.dvd_antisymm hp_dvd_q hq_dvd_p

/-- Multiplicity of `η.loopPow m hm` equals `m * η.multiplicity`. -/
@[simp]
theorem multiplicity_loopPow {X : Type*} [DecidableEq X] {G : SimpleGraph X} (η : DiscreteLoop G)
    (m : ℕ) (hm : 1 ≤ m) : (η.loopPow m hm).multiplicity = m * η.multiplicity := by
  apply Nat.eq_of_mul_eq_mul_right η.period_pos
  calc
    (η.loopPow m hm).multiplicity * η.period
      = (η.loopPow m hm).multiplicity * (η.loopPow m hm).period := by rw [period_loopPow]
    _ = (η.loopPow m hm).length := (η.loopPow m hm).multiplicity_mul_period
    _ = m * η.length := length_loopPow η m hm
    _ = m * (η.multiplicity * η.period) := by rw [η.multiplicity_mul_period]
    _ = (m * η.multiplicity) * η.period := (Nat.mul_assoc _ _ _).symm

/-- Vertex set of `η.loopPow m hm` equals `η.vertices`. -/
@[simp]
theorem vertices_loopPow {X : Type*} [DecidableEq X] {G : SimpleGraph X} (η : DiscreteLoop G)
    (m : ℕ) (hm : 1 ≤ m) : (η.loopPow m hm).vertices = η.vertices := by
  rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
  rw [Cycle.mk_eq_coe] at hu
  ext x
  rw [mem_vertices_iff, mem_vertices_iff, toCycle_loopPow_of_coe_eq hu, ← hu]
  simp [Nat.ne_of_gt hm]

/-- Directed steps of `η.loopPow m hm` coincide with those of `η`. -/
@[simp]
theorem hasDirectedStep_loopPow_iff {X : Type*} {G : SimpleGraph X} (η : DiscreteLoop G)
    (m : ℕ) (hm : 1 ≤ m) (x y : X) :
    (η.loopPow m hm).HasDirectedStep x y ↔ η.HasDirectedStep x y := by
  rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
  rw [Cycle.mk_eq_coe] at hu
  have hu_ne : u ≠ [] := fun h ↦ η.toCycle_ne_nil (by simp [← hu, h])
  have hu_pos : 0 < u.length := List.length_pos_of_ne_nil hu_ne
  have hw : ((listPow u m : List X) : Cycle X) = (η.loopPow m hm).toCycle :=
    (toCycle_loopPow_of_coe_eq hu m hm).symm
  have hdvd : u.length ∣ (listPow u m).length := by
    rw [length_listPow]
    exact dvd_mul_left u.length m
  rw [hasDirectedStep_iff_of_coe_eq hw, hasDirectedStep_iff_of_coe_eq hu]
  constructor
  · rintro ⟨idx, rfl, rfl⟩
    let j : ℕ := idx.1
    refine ⟨⟨j % u.length, Nat.mod_lt j hu_pos⟩,
      (getElem_listPow u hu_ne m j idx.2).symm, ?_⟩
    rw [getElem_listPow u hu_ne m _ (Nat.mod_lt _ idx.pos)]
    congr 1
    simp only [j]
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_add_mod]
  · rintro ⟨i, rfl, rfl⟩
    let j : ℕ := i.1
    have hj_w : j < (listPow u m).length := by
      rw [length_listPow]
      exact Nat.lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ hm)
    refine ⟨⟨j, hj_w⟩, ?_, ?_⟩
    · simp [j, getElem_listPow u hu_ne m j hj_w, Nat.mod_eq_of_lt i.2]
    · rw [getElem_listPow u hu_ne m _ (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hj_w))]
      congr 1
      exact Nat.mod_mod_of_dvd (j + 1) hdvd

/-- Undirected edges traversed by `η.loopPow m hm` coincide with those of `η`. -/
theorem hasEdge_loopPow_iff {X : Type*} {G : SimpleGraph X} (η : DiscreteLoop G)
    (m : ℕ) (hm : 1 ≤ m) (x y : X) :
    (η.loopPow m hm).HasEdge x y ↔ η.HasEdge x y := by
  simp [HasEdge]

private theorem take_length_listPow {X : Type*} (u : List X) {m : ℕ} (hm : 1 ≤ m) :
    (listPow u m).take u.length = u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 1 k]
  simp [listPow, List.replicate_succ]

private def cyclePrimitive {X : Type*} [DecidableEq X] (c : Cycle X) : Cycle X :=
  Quot.liftOn c (fun l ↦ (l.take (l : Cycle X).lists.toFinset.card : Cycle X))
    fun l₁ l₂ hrot ↦ by
      have hc : (l₁ : Cycle X) = (l₂ : Cycle X) := Cycle.coe_eq_coe.mpr hrot
      rw [← hc]
      obtain ⟨n, rfl⟩ := hrot
      rcases eq_or_ne l₁ [] with rfl | hl₁
      · simp
      · set p := (l₁ : Cycle X).lists.toFinset.card
        have hp_eq : p = listPeriod l₁ hl₁ := card_lists_toFinset_eq_listPeriod hl₁
        have hp_pos : 0 < p := hp_eq ▸ listPeriod_pos hl₁
        have hp_dvd : p ∣ l₁.length := hp_eq ▸ listPeriod_dvd_length hl₁
        have hp_le : p ≤ l₁.length := hp_eq ▸ listPeriod_le_length hl₁
        have hp_rot : l₁.rotate p = l₁ := hp_eq ▸ rotate_listPeriod hl₁
        have hm_pos : 1 ≤ l₁.length / p := by
          have hmul := Nat.div_mul_cancel hp_dvd
          have hlen_pos := List.length_pos_of_ne_nil hl₁
          exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmul; omega
        have htake_ne : l₁.take p ≠ [] := by
          intro h
          have h0 := congrArg List.length h
          simp [List.length_take_of_le hp_le] at h0
          omega
        have hl₁_pow : l₁ = listPow (l₁.take p) (l₁.length / p) :=
          eq_listPow_take hp_pos hp_dvd hp_rot
        have hrot_take : (l₁.rotate n).take p = (l₁.take p).rotate n := by
          conv_lhs => rw [hl₁_pow, rotate_listPow (l₁.take p) htake_ne _ n]
          have hv_len : ((l₁.take p).rotate n).length = p := by
            simp [List.length_take_of_le hp_le]
          simpa [hv_len] using take_length_listPow ((l₁.take p).rotate n) hm_pos
        rw [hrot_take]
        exact Cycle.coe_eq_coe.mpr (List.IsRotated.forall (l₁.take p) n).symm

private theorem cyclePrimitive_coe {X : Type*} [DecidableEq X] (l : List X) :
    cyclePrimitive (l : Cycle X) = (l.take (l : Cycle X).lists.toFinset.card : Cycle X) :=
  rfl

/-- Primitive root `π ξ` of a discrete oriented loop `ξ`, obtained by taking a single minimal
period of `ξ`. -/
def toPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    DiscreteLoop G :=
  mk (cyclePrimitive ξ.toCycle) <| by
    rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
    rw [Cycle.mk_eq_coe] at hl
    have hcard : (l : Cycle X).lists.toFinset.card = ξ.period := by rw [period_def, hl]
    rw [← hl, cyclePrimitive_coe, hcard]
    exact isDiscreteLoop_take_period hl

/-- Representative of `(ξ.toPrimitive).toCycle` from a list representative of `ξ.toCycle`. -/
theorem toCycle_toPrimitive_of_coe_eq {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {ξ : DiscreteLoop G} {l : List X} (hl : (l : Cycle X) = ξ.toCycle) :
    ξ.toPrimitive.toCycle = ((l.take ξ.period : List X) : Cycle X) := by
  have hcard : (l : Cycle X).lists.toFinset.card = ξ.period := by rw [period_def, hl]
  have hdef : ξ.toPrimitive.toCycle = cyclePrimitive ξ.toCycle := rfl
  rw [hdef, ← hl, cyclePrimitive_coe, hcard]

/-- Length of `ξ.toPrimitive` equals `ξ.period`. -/
@[simp]
theorem length_toPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.toPrimitive.length = ξ.period := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hp_le : ξ.period ≤ l.length := by simpa [length_def, ← hl] using ξ.period_le_length
  rw [length_def, toCycle_toPrimitive_of_coe_eq hl, Cycle.length_coe, List.length_take_of_le hp_le]

/-- Repeating `ξ.toPrimitive` `ξ.multiplicity` times recovers `ξ`. -/
@[simp]
theorem loopPow_toPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.toPrimitive.loopPow ξ.multiplicity ξ.one_le_multiplicity = ξ := by
  ext
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hprim := (toCycle_toPrimitive_of_coe_eq hl).symm
  rw [toCycle_loopPow_of_coe_eq hprim, ← eq_flatten_replicate_take_period hl, hl]

/-- Period of `ξ.toPrimitive` equals `ξ.period`. -/
@[simp]
theorem period_toPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X} (ξ : DiscreteLoop G) :
    ξ.toPrimitive.period = ξ.period := by
  have h := period_loopPow ξ.toPrimitive ξ.multiplicity ξ.one_le_multiplicity
  rw [loopPow_toPrimitive] at h
  exact h.symm

/-- Multiplicity of `ξ.toPrimitive` is `1`. -/
@[simp]
theorem multiplicity_toPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) : ξ.toPrimitive.multiplicity = 1 := by
  rw [multiplicity_def, length_toPrimitive, period_toPrimitive, Nat.div_self ξ.period_pos]

/-- For every discrete oriented loop `ξ`, `ξ.toPrimitive` is primitive. -/
theorem isPrimitive_toPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) : ξ.toPrimitive.IsPrimitive :=
  ξ.multiplicity_toPrimitive

/-- A primitive loop is fixed by `toPrimitive`. -/
theorem IsPrimitive.toPrimitive_eq_self {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {η : DiscreteLoop G} (hη : η.IsPrimitive) : η.toPrimitive = η := by
  conv_rhs => rw [← η.loopPow_toPrimitive]
  have hm : η.multiplicity = 1 := hη
  simp [hm]

/-- If `η` is primitive, then `(η.loopPow m hm).multiplicity = m`. -/
theorem IsPrimitive.multiplicity_loopPow {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {η : DiscreteLoop G} (hη : η.IsPrimitive) (m : ℕ) (hm : 1 ≤ m) :
    (η.loopPow m hm).multiplicity = m := by
  rw [DiscreteLoop.multiplicity_loopPow, hη, Nat.mul_one]

/-- If `η` is primitive, then `(η.loopPow m hm).toPrimitive = η`. -/
theorem IsPrimitive.toPrimitive_loopPow {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {η : DiscreteLoop G} (hη : η.IsPrimitive) (m : ℕ) (hm : 1 ≤ m) :
    (η.loopPow m hm).toPrimitive = η := by
  ext
  rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
  rw [Cycle.mk_eq_coe] at hu
  have hw : (((List.replicate m u).flatten : List X) : Cycle X) = (η.loopPow m hm).toCycle :=
    (toCycle_loopPow_of_coe_eq hu m hm).symm
  have hp : (η.loopPow m hm).period = u.length := by
    rw [period_loopPow, (isPrimitive_iff_period_eq_length η).mp hη]
    simp [length_def, ← hu]
  rw [toCycle_toPrimitive_of_coe_eq hw, hp]
  have htake : ((List.replicate m u).flatten).take u.length = u := take_length_listPow u hm
  rw [htake, hu]

/-- Canonical decomposition uniqueness: for a primitive loop `η` and `1 ≤ m`,
`η.loopPow m hm = ξ` iff `η = ξ.toPrimitive` and `m = ξ.multiplicity`. -/
theorem IsPrimitive.loopPow_eq_iff {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    {η ξ : DiscreteLoop G} (hη : η.IsPrimitive) {m : ℕ} (hm : 1 ≤ m) :
    η.loopPow m hm = ξ ↔ η = ξ.toPrimitive ∧ m = ξ.multiplicity := by
  constructor
  · rintro rfl
    exact ⟨(hη.toPrimitive_loopPow m hm).symm, (hη.multiplicity_loopPow m hm).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ξ.loopPow_toPrimitive

/-- Vertex support of `ξ.toPrimitive` equals `ξ.vertices`. -/
@[simp]
theorem vertices_toPrimitive {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) : ξ.toPrimitive.vertices = ξ.vertices := by
  conv_rhs => rw [← ξ.loopPow_toPrimitive]
  rw [vertices_loopPow]

/-- Directed steps of `ξ.toPrimitive` coincide with those of `ξ`. -/
@[simp]
theorem hasDirectedStep_toPrimitive_iff {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) (x y : X) :
    ξ.toPrimitive.HasDirectedStep x y ↔ ξ.HasDirectedStep x y := by
  conv_rhs => rw [← ξ.loopPow_toPrimitive]
  rw [hasDirectedStep_loopPow_iff]

/-- Undirected edges traversed by `ξ.toPrimitive` coincide with those of `ξ`. -/
theorem hasEdge_toPrimitive_iff {X : Type*} [DecidableEq X] {G : SimpleGraph X}
    (ξ : DiscreteLoop G) (x y : X) :
    ξ.toPrimitive.HasEdge x y ↔ ξ.HasEdge x y := by
  simp [HasEdge]

/-- `DiscreteLoop.ofInduce` preserves minimal period. -/
@[simp]
theorem period_ofInduce {X : Type*} [DecidableEq X] {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    (ofInduce ξ).period = ξ.period := by
  rcases Quot.exists_rep ξ.toCycle with ⟨l, hl⟩
  rw [Cycle.mk_eq_coe] at hl
  have hl' : ((l.map Subtype.val : List X) : Cycle X) = (ofInduce ξ).toCycle := by
    simp [toCycle_ofInduce, ← hl]
  apply Nat.dvd_antisymm
  · rw [← rotate_eq_self_iff_period_dvd hl']
    rw [← List.map_rotate, rotate_period_eq_self hl]
  · rw [← rotate_eq_self_iff_period_dvd hl]
    have hrot := rotate_period_eq_self hl'
    rw [← List.map_rotate] at hrot
    exact List.map_injective_iff.mpr Subtype.val_injective hrot

/-- `DiscreteLoop.ofInduce` preserves loop multiplicity. -/
@[simp]
theorem multiplicity_ofInduce {X : Type*} [DecidableEq X] {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    (ofInduce ξ).multiplicity = ξ.multiplicity := by
  simp [multiplicity_def]

/-- `DiscreteLoop.ofInduce` preserves primitivity. -/
theorem isPrimitive_ofInduce_iff {X : Type*} [DecidableEq X] {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    (ofInduce ξ).IsPrimitive ↔ ξ.IsPrimitive := by
  simp [IsPrimitive]

/-- `DiscreteLoop.ofInduce` commutes with `loopPow`. -/
@[simp]
theorem loopPow_ofInduce {X : Type*} {G : SimpleGraph X} {D : Finset X}
    (η : DiscreteLoop (G.induce (D : Set X))) (m : ℕ) (hm : 1 ≤ m) :
    (ofInduce η).loopPow m hm = ofInduce (η.loopPow m hm) := by
  ext
  rcases Quot.exists_rep η.toCycle with ⟨u, hu⟩
  rw [Cycle.mk_eq_coe] at hu
  have hu' : ((u.map Subtype.val : List X) : Cycle X) = (ofInduce η).toCycle := by
    simp [toCycle_ofInduce, ← hu]
  rw [toCycle_loopPow_of_coe_eq hu', toCycle_ofInduce, toCycle_loopPow_of_coe_eq hu,
    Cycle.map_coe, List.map_flatten, List.map_replicate]

/-- `DiscreteLoop.ofInduce` commutes with `toPrimitive`. -/
@[simp]
theorem toPrimitive_ofInduce {X : Type*} [DecidableEq X] {G : SimpleGraph X} {D : Finset X}
    (ξ : DiscreteLoop (G.induce (D : Set X))) :
    (ofInduce ξ).toPrimitive = ofInduce ξ.toPrimitive := by
  have hprim : (ofInduce ξ.toPrimitive).IsPrimitive :=
    (isPrimitive_ofInduce_iff ξ.toPrimitive).mpr ξ.isPrimitive_toPrimitive
  have hpow :
      (ofInduce ξ.toPrimitive).loopPow ξ.multiplicity ξ.one_le_multiplicity = ofInduce ξ := by
    rw [loopPow_ofInduce, ξ.loopPow_toPrimitive]
  have heq := (hprim.loopPow_eq_iff ξ.one_le_multiplicity).mp hpow
  exact heq.1.symm

end DiscreteLoop

end Papers.arxiv_2504_16976
