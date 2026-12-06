module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.OddBipartite
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Geometry.Orthogonal.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.List.Nodup

/-!
# Binary-Encoded Grid Graph Instances and Decision Problems

This module defines the binary-encoded decision problems `GridHamCycle` (Hamiltonian cycle on
finite grid graphs) and `GridSnake` (the Snake problem on finite grid graphs) used in
Theorem 3.7 (`thm: NP-hard grid`), together with polynomial-time list utilities and the
intermediate non-induced unit-grid graph and directed unit-grid graph interfaces.

## Main definitions

* `Papers.arxiv_2506_21281.GridGraphInstance`: a finite list of integer grid coordinates.
* `Papers.arxiv_2506_21281.encGridGraphInstance`: standard binary encoding via `encRoute`.
* `Papers.arxiv_2506_21281.GridGraphInstance.toSimpleGraph`: the induced finite grid graph
  on the deduplicated vertex set.
* `Papers.arxiv_2506_21281.GridHamCycle`: the Hamiltonian cycle language on grid graphs.
* `Papers.arxiv_2506_21281.GridSnake`: the Snake-winnability language on grid graphs.
* `Papers.arxiv_2506_21281.UnitGridGraph` and `Papers.arxiv_2506_21281.DirUnitGridGraph`:
  finite non-induced undirected and directed subgraphs of `ℤ × ℤ`.

## Main results

* `Papers.arxiv_2506_21281.isGridGraph_toSimpleGraph`: every `GridGraphInstance` induces a
  genuine `IsGridGraph`.
* `Papers.arxiv_2506_21281.GridGraphInstance.toSimpleGraphIso`: isomorphism with the subtype
  graph induced from `intGridGraph` on `{p | p ∈ L}`.
* `Papers.arxiv_2506_21281.GridGraphInstance.even_card_of_mem_GridHamCycle`: every
  Hamiltonian grid graph has an even number of vertices (`≥ 4`).
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph Cslib.Complexity Cslib.Orthogonal Turing.MultiTapeTM

/-! ### Polynomial-time first-occurrence deduplication -/

/-- Keep the first occurrence of each element in a list, preserving order. -/
@[expose] def dedupFirst {α : Type*} [DecidableEq α] (L : List α) : List α :=
  (L.zipIdx.filter fun p => decide (L.idxOf p.1 = p.2)).map Prod.fst

/-- `dedupFirst L` has the exact same elements as `L`. -/
theorem mem_dedupFirst {α : Type*} [DecidableEq α] {L : List α} {x : α} :
    x ∈ dedupFirst L ↔ x ∈ L := by
  simp only [dedupFirst, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y, i⟩, ⟨hmem, _⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    exact List.mem_of_getElem? hmem
  · intro hx
    have hlt : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hx
    refine ⟨(x, L.idxOf x), ⟨?_, rfl⟩, rfl⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp [List.getElem?_eq_getElem hlt]

private theorem nodup_zipIdx_aux {α : Type*} (L : List α) : L.zipIdx.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j h
  have h2 := congrArg Prod.snd h
  simp only [List.getElem_zipIdx, Nat.zero_add] at h2
  exact Fin.ext h2

/-- `dedupFirst L` has no duplicate elements. -/
theorem nodup_dedupFirst {α : Type*} [DecidableEq α] (L : List α) : (dedupFirst L).Nodup := by
  rw [dedupFirst, List.nodup_map_iff_inj_on]
  · intro a ha b hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    ext
    · exact hab
    · rw [← ha.2, ← hb.2, hab]
  · exact (nodup_zipIdx_aux L).filter _

/-- If `L` is already duplicate-free, `dedupFirst L = L`. -/
theorem dedupFirst_eq_self {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup) :
    dedupFirst L = L := by
  have hflt : L.zipIdx.filter (fun p => decide (L.idxOf p.1 = p.2)) = L.zipIdx := by
    rw [List.filter_eq_self]
    intro p hmem
    rw [decide_eq_true_eq]
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    have hlt : p.2 < L.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hmem
      simp at hmem
    have ha : L[p.2] = p.1 := by
      have : some L[p.2] = some p.1 := by rwa [List.getElem?_eq_getElem hlt] at hmem
      exact Option.some.inj this
    rw [← ha]
    exact hnd.idxOf_getElem p.2 hlt
  rw [dedupFirst, hflt]
  exact List.ext_getElem (by simp) (fun i h1 h2 => by simp)

/-- `dedupFirst` is computable in native polynomial time for any framed list encoding. -/
theorem computableInPolyTime_dedupFirst {α : Type} [DecidableEq α] (enc : α ↪ List Bool) :
    ComputableInPolyTime (dedupFirst (α := α)) (encList enc) (encList enc) := by
  unfold dedupFirst
  fun_prop

/-! ### GridGraphInstance, GridHamCycle, and GridSnake -/

/-- A finite grid graph instance, represented as a list of integer coordinates `(x, y) ∈ ℤ × ℤ`.
The represented graph is the induced subgraph of `intGridGraph` on the distinct vertices in the
list. -/
abbrev GridGraphInstance := List (ℤ × ℤ)

/-- Binary encoding of a grid graph instance as a framed list of binary integer coordinate pairs
(directly reusing `Cslib.Orthogonal.encRoute`). -/
@[expose] def encGridGraphInstance : GridGraphInstance ↪ List Bool :=
  Cslib.Orthogonal.encRoute

/-- `encGridGraphInstance` coincides with `Cslib.Orthogonal.encRoute`. -/
theorem encGridGraphInstance_eq_encRoute :
    encGridGraphInstance = Cslib.Orthogonal.encRoute := rfl

/-- Canonical deduplicated vertex list of a grid graph instance. -/
@[expose] def GridGraphInstance.verts (L : GridGraphInstance) : List (ℤ × ℤ) :=
  dedupFirst L

/-- `L.verts` equals `dedupFirst L`. -/
theorem GridGraphInstance.verts_eq_dedupFirst (L : GridGraphInstance) :
    L.verts = dedupFirst L := rfl

/-- Membership in `L.verts` is equivalent to membership in `L`. -/
theorem GridGraphInstance.mem_verts_iff (L : GridGraphInstance) {p : ℤ × ℤ} :
    p ∈ L.verts ↔ p ∈ L :=
  mem_dedupFirst

/-- When `L` is duplicate-free, `L.verts = L`. -/
theorem GridGraphInstance.verts_of_nodup {L : GridGraphInstance} (h : L.Nodup) :
    L.verts = L :=
  dedupFirst_eq_self h

/-- The finite induced grid graph on `Fin L.verts.length` associated to `L : GridGraphInstance`. -/
@[expose] def GridGraphInstance.toSimpleGraph (L : GridGraphInstance) :
    SimpleGraph (Fin L.verts.length) where
  Adj i j := intGridGraph.Adj L.verts[i] L.verts[j]
  symm := ⟨fun _ _ h => intGridGraph.symm.symm _ _ h⟩
  loopless := ⟨fun i h => intGridGraph.loopless.irrefl _ h⟩

/-- Decidability of adjacency in `L.toSimpleGraph`. -/
instance GridGraphInstance.instDecidableRelAdj (L : GridGraphInstance) :
    DecidableRel L.toSimpleGraph.Adj :=
  fun i j => instDecidableRelIntGridGraphAdj L.verts[i] L.verts[j]

/-- Every `GridGraphInstance` induces a genuine `IsGridGraph`. -/
theorem isGridGraph_toSimpleGraph (L : GridGraphInstance) :
    IsGridGraph L.toSimpleGraph := by
  rw [isGridGraph_iff_exists_intEmbedding]
  refine ⟨⟨fun i => L.verts[i], fun i j h => ?_⟩, fun _ _ => Iff.rfl⟩
  exact (List.nodup_iff_injective_getElem.mp (nodup_dedupFirst L)) h

/-- Canonical graph isomorphism between `L.toSimpleGraph` and the induced subgraph of
`intGridGraph` on `{p : ℤ × ℤ | p ∈ L}`. -/
noncomputable def GridGraphInstance.toSimpleGraphIso (L : GridGraphInstance) :
    L.toSimpleGraph ≃g intGridGraph.induce {p : ℤ × ℤ | p ∈ L} := by
  classical
  have hnd : L.verts.Nodup := nodup_dedupFirst L
  let toFun : Fin L.verts.length → {p : ℤ × ℤ | p ∈ L} :=
    fun i => ⟨L.verts[i], mem_dedupFirst.mp (List.getElem_mem _)⟩
  let invFun : {p : ℤ × ℤ | p ∈ L} → Fin L.verts.length :=
    fun p => ⟨L.verts.idxOf p.1, List.idxOf_lt_length_iff.mpr (mem_dedupFirst.mpr p.2)⟩
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun i => by
        apply Fin.ext
        simpa [toFun, invFun] using hnd.idxOf_getElem i.1 i.2
      right_inv := fun p => by
        apply Subtype.ext
        simp [toFun, invFun]
      map_rel_iff' := fun {i j} => Iff.rfl }

/-- Two grid graph instances with the same vertex set induce isomorphic graphs. -/
noncomputable def GridGraphInstance.isoOfMemIff {L₁ L₂ : GridGraphInstance}
    (h : ∀ p, p ∈ L₁ ↔ p ∈ L₂) : L₁.toSimpleGraph ≃g L₂.toSimpleGraph := by
  have hset : ({p : ℤ × ℤ | p ∈ L₁} : Set (ℤ × ℤ)) = {p : ℤ × ℤ | p ∈ L₂} := by
    ext p; exact h p
  exact L₁.toSimpleGraphIso.trans ((Iso.induceEq hset).trans L₂.toSimpleGraphIso.symm)
where
  Iso.induceEq {s t : Set (ℤ × ℤ)} (hst : s = t) :
      intGridGraph.induce s ≃g intGridGraph.induce t := by
    subst hst; exact Iso.refl

/-- The Hamiltonian cycle decision problem on finite grid graphs: instances whose induced grid
graph admits a Hamiltonian cycle (necessarily of length `≥ 3`, hence even and `≥ 4`). -/
@[expose] def GridHamCycle : Set GridGraphInstance :=
  {L | ∃ (v : Fin L.verts.length) (c : L.toSimpleGraph.Walk v v), c.IsHamiltonianCycle}

/-- The Snake decision problem restricted to finite grid graphs (`Theorem 3.7`). -/
@[expose] def GridSnake : Set GridGraphInstance :=
  {L | SnakeWinnable L.toSimpleGraph}

/-- Membership in `GridHamCycle` depends only on the underlying vertex set of `L`. -/
theorem mem_GridHamCycle_iff_of_iso {L₁ L₂ : GridGraphInstance}
    (e : L₁.toSimpleGraph ≃g L₂.toSimpleGraph) :
    L₁ ∈ GridHamCycle ↔ L₂ ∈ GridHamCycle := by
  constructor
  · rintro ⟨v, c, hc⟩
    exact ⟨e v, c.map e.toHom, hc.map e.bijective⟩
  · rintro ⟨v, c, hc⟩
    exact ⟨e.symm v, c.map e.symm.toHom, hc.map e.symm.bijective⟩

private theorem walk_parity_of_twoColoring {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), (col u = col v ↔ Even p.length) := by
  intro u v p
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    have hne : col a ≠ col b := col.valid hab
    have hbc := ih
    have ha_ne : col a = col c ↔ col b ≠ col c := by
      have h0 : col a = 0 ∨ col a = 1 := by omega
      have h1 : col b = 0 ∨ col b = 1 := by omega
      have h2 : col c = 0 ∨ col c = 1 := by omega
      omega
    rw [ha_ne, Walk.length_cons, Nat.even_add_one]
    exact hbc.not

/-- Every Hamiltonian grid graph has an even number of vertices (and at least `4`). -/
theorem even_card_and_four_le_of_mem_GridHamCycle {L : GridGraphInstance}
    (h : L ∈ GridHamCycle) : Even L.verts.length ∧ 4 ≤ L.verts.length := by
  rcases h with ⟨v, c, hc⟩
  rcases (isGridGraph_toSimpleGraph L).isBipartite with ⟨col⟩
  have heven_len : Even c.length := (walk_parity_of_twoColoring col c).mp rfl
  have hlen : c.length = L.verts.length := by
    have := hc.length_eq
    simpa [Fintype.card_fin] using this
  have h3 : 3 ≤ c.length := hc.toIsCycle.three_le_length
  rw [hlen] at heven_len h3
  refine ⟨heven_len, ?_⟩
  rcases heven_len with ⟨k, hk⟩
  omega

/-- Auxiliary: `L ∈ GridHamCycle` implies `L.toSimpleGraph.IsHamiltonian`. -/
theorem isHamiltonian_of_mem_GridHamCycle {L : GridGraphInstance}
    (h : L ∈ GridHamCycle) : L.toSimpleGraph.IsHamiltonian := by
  rcases h with ⟨v, c, hc⟩
  exact fun _ => ⟨v, c, hc⟩

/-- Auxiliary: if `3 ≤ L.verts.length`, then `L ∈ GridHamCycle ↔ L.toSimpleGraph.IsHamiltonian`. -/
theorem mem_GridHamCycle_iff_isHamiltonian {L : GridGraphInstance}
    (h3 : 3 ≤ L.verts.length) :
    L ∈ GridHamCycle ↔ L.toSimpleGraph.IsHamiltonian := by
  constructor
  · exact isHamiltonian_of_mem_GridHamCycle
  · intro hH
    exact hH (by simpa [Fintype.card_fin] using (by omega : L.verts.length ≠ 1))

/-! ### Non-induced unit-grid graphs and directed unit-grid graphs -/

/-- A finite non-induced undirected subgraph of the integer grid `ℤ × ℤ`, represented by its
list of vertices and its list of undirected edges (as endpoint pairs at Manhattan distance `1`). -/
@[ext] structure UnitGridGraph where
  /-- The list of vertices in `ℤ × ℤ`. -/
  verts : List (ℤ × ℤ)
  /-- The list of edges (treated symmetrically). -/
  edges : List ((ℤ × ℤ) × (ℤ × ℤ))
  deriving DecidableEq, Repr, Inhabited

/-- Well-formedness of a `UnitGridGraph`: duplicate-free vertices, every edge connects two
declared vertices at Manhattan distance `1`, and every vertex has degree at most `3`. -/
@[expose] def UnitGridGraph.WellFormed (H : UnitGridGraph) : Prop :=
  H.verts.Nodup ∧
  (∀ e ∈ H.edges, e.1 ∈ H.verts ∧ e.2 ∈ H.verts ∧ intGridGraph.Adj e.1 e.2) ∧
  (∀ u ∈ H.verts,
    (H.verts.filter fun v => decide ((u, v) ∈ H.edges ∨ (v, u) ∈ H.edges)).length ≤ 3)

/-- Characterization of `UnitGridGraph.WellFormed`. -/
theorem UnitGridGraph.wellFormed_iff (H : UnitGridGraph) :
    H.WellFormed ↔
      H.verts.Nodup ∧
      (∀ e ∈ H.edges, e.1 ∈ H.verts ∧ e.2 ∈ H.verts ∧ intGridGraph.Adj e.1 e.2) ∧
      (∀ u ∈ H.verts,
        (H.verts.filter fun v => decide ((u, v) ∈ H.edges ∨ (v, u) ∈ H.edges)).length ≤ 3) :=
  Iff.rfl

/-- The `SimpleGraph` on `Fin H.verts.length` defined by a `UnitGridGraph`. -/
@[expose] def UnitGridGraph.toSimpleGraph (H : UnitGridGraph) :
    SimpleGraph (Fin H.verts.length) where
  Adj i j :=
    let u := H.verts[i]
    let v := H.verts[j]
    intGridGraph.Adj u v ∧ ((u, v) ∈ H.edges ∨ (v, u) ∈ H.edges)
  symm := ⟨fun _ _ h => ⟨intGridGraph.symm.symm _ _ h.1, h.2.symm⟩⟩
  loopless := ⟨fun i h => intGridGraph.loopless.irrefl _ h.1⟩

/-- Decidability of adjacency in `H.toSimpleGraph`. -/
instance UnitGridGraph.instDecidableRelAdj (H : UnitGridGraph) :
    DecidableRel H.toSimpleGraph.Adj := fun i j => by
  unfold UnitGridGraph.toSimpleGraph
  infer_instance

/-- Binary encoding of a `UnitGridGraph`. -/
@[expose] def encUnitGridGraph : UnitGridGraph ↪ List Bool :=
  (Function.Embedding.mk (fun H : UnitGridGraph => (H.verts, H.edges))
    (fun a b h => by cases a; cases b; cases h; rfl)).trans
    (encPair encRoute (encList (encPair encPoint encPoint)))

/-- Hamiltonian cycle language for well-formed max-degree-3 unit-grid subgraphs (`|V| ≥ 3`). -/
@[expose] def UnitGridHamCycle : Set UnitGridGraph :=
  {H | H.WellFormed ∧ 3 ≤ H.verts.length ∧
    ∃ (v : Fin H.verts.length) (c : H.toSimpleGraph.Walk v v), c.IsHamiltonianCycle}

/-- A finite directed subgraph of `ℤ × ℤ`, represented by its list of vertices and its list of
directed unit-grid arcs `(p, q)` with `intGridGraph.Adj p q`. -/
@[ext] structure DirUnitGridGraph where
  /-- The list of vertices in `ℤ × ℤ`. -/
  verts : List (ℤ × ℤ)
  /-- The list of directed unit-grid arcs `(u, v)`. -/
  arcs : List ((ℤ × ℤ) × (ℤ × ℤ))
  deriving DecidableEq, Repr, Inhabited

/-- In-neighbors of `v` in `D` (from `D.verts`). -/
@[expose] def DirUnitGridGraph.inNbrs (D : DirUnitGridGraph) (v : ℤ × ℤ) : List (ℤ × ℤ) :=
  D.verts.filter fun u => decide ((u, v) ∈ D.arcs)

/-- Out-neighbors of `v` in `D` (from `D.verts`). -/
@[expose] def DirUnitGridGraph.outNbrs (D : DirUnitGridGraph) (v : ℤ × ℤ) : List (ℤ × ℤ) :=
  D.verts.filter fun w => decide ((v, w) ∈ D.arcs)

/-- Well-formedness of a `DirUnitGridGraph` with Plesník degree bounds: duplicate-free vertices,
every arc is a unit grid step between declared vertices with no antiparallel pair, and every
vertex has `(inDeg, outDeg) ∈ {(1, 1), (1, 2), (2, 1)}`. -/
@[expose] def DirUnitGridGraph.WellFormed (D : DirUnitGridGraph) : Prop :=
  D.verts.Nodup ∧
  (∀ a ∈ D.arcs, a.1 ∈ D.verts ∧ a.2 ∈ D.verts ∧ intGridGraph.Adj a.1 a.2) ∧
  (∀ a ∈ D.arcs, (a.2, a.1) ∉ D.arcs) ∧
  (∀ v ∈ D.verts,
    let i := (D.inNbrs v).length
    let o := (D.outNbrs v).length
    (i = 1 ∧ o = 1) ∨ (i = 1 ∧ o = 2) ∨ (i = 2 ∧ o = 1))

/-- A directed Hamiltonian cycle of `D : DirUnitGridGraph`, witnessed by a duplicate-free cyclic
ordering `L` of `D.verts` (with `L.length ≥ 3`) where every consecutive cyclic pair is an arc. -/
@[expose] def DirUnitGridGraph.HasDirHamCycle (D : DirUnitGridGraph) : Prop :=
  ∃ L : List (ℤ × ℤ),
    L.Nodup ∧
    3 ≤ L.length ∧
    (∀ v, v ∈ L ↔ v ∈ D.verts) ∧
    (∀ (i : ℕ) (hi : i < L.length),
      (L[i], L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) ∈ D.arcs)

/-- Binary encoding of a `DirUnitGridGraph`. -/
@[expose] def encDirUnitGridGraph : DirUnitGridGraph ↪ List Bool :=
  (Function.Embedding.mk (fun D : DirUnitGridGraph => (D.verts, D.arcs))
    (fun a b h => by cases a; cases b; cases h; rfl)).trans
    (encPair encRoute (encList (encPair encPoint encPoint)))

/-- Directed Hamiltonian cycle language for well-formed Plesník unit-grid digraphs. -/
@[expose] def DirUnitGridHamCycle : Set DirUnitGridGraph :=
  {D | D.WellFormed ∧ D.HasDirHamCycle}

end Papers.arxiv_2506_21281
