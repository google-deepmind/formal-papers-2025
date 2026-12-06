module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Chimani, Max Ilsen,
   "Traffic-Oblivious Multi-Commodity Flow Network Design", arXiv:2504.16744,
   https://arxiv.org/abs/2504.16744, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2025.32. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import TauCeti.Combinatorics.Network.Augmentation
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Excess
public import TauCeti.Combinatorics.Network.Walk
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Network.Decomposition
import TauCeti.Combinatorics.Network.Flow

/-!
# Core Definitions for Traffic-Oblivious Multi-Commodity Flow Network Design

This file defines the canonical mathematical carriers for the formalization of
Markus Chimani and Max Ilsen, *Traffic-Oblivious Multi-Commodity Flow Network Design*
(`arXiv:2504.16744`, LIPIcs ISAAC 2025):

- `CapacitatedDigraph K V`: loopless directed multigraphs (built on `TauCeti.Assignment`)
  with strictly positive edge capacities in an ordered field `K`.
- `IsSimple`, `IsDAG`, `ReachableIn`, `PreservesReachability`, `IsMED`, `medFinset`,
  and the uniqueness of the MED in a finite simple DAG (Aho–Garey–Ullman 1972).
- `TrafficMatrix`, `IsMCF`, `IsRoutableIn`, `IsEdgeMCF`, `IsEdgeRoutableIn`,
  `fullTrafficMatrix` ($\mathbb{T}_E$), `IsMMCFSFeasible`, `IsMMCFSOptimal`.
- `IsMCPSFeasible`, `IsMCPSOptimal` (for Section 2's comparison with MCPS).
- `LPState`, `lpFeasibleSet` ($P_{x, f}$), `lpProjectedSet` ($P_x$), `lpObj`,
  `IsLPOptimal`, `IsBasicLPOptimal`, `IsProjectedBasicLPOptimal`, and `roundedEdges`.
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti

/-- A loopless directed multigraph on vertex type `V` equipped with strictly positive edge
capacities in `K`, represented via a `TauCeti` arrow family `Hom` and capacity assignment `cap`. -/
structure CapacitatedDigraph (K : Type*) (V : Type*) [Zero K] [LT K] where
  /-- The type of directed edges from `u` to `v`. -/
  Hom : V → V → Type*
  /-- No self-loops: every edge has distinct endpoints. -/
  loopless : ∀ v, IsEmpty (Hom v v)
  /-- Edge capacities. -/
  cap : TauCeti.Assignment Hom K
  /-- Every edge has strictly positive capacity. -/
  cap_pos : ∀ {u v} (e : Hom u v), 0 < cap e

namespace CapacitatedDigraph

section Basic

variable {K : Type*} {V : Type*} [Zero K] [LT K]

/-- The bundled edge type `Σ u v, G.Hom u v` of a capacitated digraph `G`. -/
abbrev Edge (G : CapacitatedDigraph K V) : Type _ :=
  Σ u v : V, G.Hom u v

/-- Source vertex of a bundled edge. -/
@[expose] def src {G : CapacitatedDigraph K V} (e : G.Edge) : V := e.1

/-- Target vertex of a bundled edge. -/
@[expose] def tgt {G : CapacitatedDigraph K V} (e : G.Edge) : V := e.2.1

/-- Capacity of a bundled edge. -/
@[expose] def ecap (G : CapacitatedDigraph K V) (e : G.Edge) : K := G.cap e.2.2

/-- Capacity of an explicitly constructed bundled edge `⟨u, v, e⟩`. -/
@[simp]
theorem ecap_mk (G : CapacitatedDigraph K V) {u v : V} (e : G.Hom u v) :
    G.ecap ⟨u, v, e⟩ = G.cap e := rfl

/-- Every bundled edge has strictly positive capacity. -/
theorem ecap_pos (G : CapacitatedDigraph K V) (e : G.Edge) : 0 < G.ecap e :=
  G.cap_pos e.2.2

/-- Every bundled edge has distinct source and target vertices. -/
theorem src_ne_tgt {G : CapacitatedDigraph K V} (e : G.Edge) : e.1 ≠ e.2.1 := by
  rcases e with ⟨u, v, e₀⟩
  intro h
  dsimp only at h
  subst h
  exact (G.loopless u).false e₀

/-- Convert an edge-indexed function `G.Edge → R` to a `TauCeti.Assignment`. -/
@[expose] def toAssignment {G : CapacitatedDigraph K V} {R : Type*} (f : G.Edge → R) :
    TauCeti.Assignment G.Hom R :=
  fun _ _ e ↦ f ⟨_, _, e⟩

/-- Convert a `TauCeti.Assignment` to an edge-indexed function `G.Edge → R`. -/
@[expose] def ofAssignment {G : CapacitatedDigraph K V} {R : Type*}
    (f : TauCeti.Assignment G.Hom R) : G.Edge → R :=
  fun e ↦ f e.2.2

@[simp]
theorem toAssignment_apply {G : CapacitatedDigraph K V} {R : Type*} (f : G.Edge → R)
    {u v : V} (e : G.Hom u v) : G.toAssignment f e = f ⟨u, v, e⟩ := rfl

@[simp]
theorem ofAssignment_apply {G : CapacitatedDigraph K V} {R : Type*}
    (f : TauCeti.Assignment G.Hom R) (e : G.Edge) : G.ofAssignment f e = f e.2.2 := rfl

@[simp]
theorem ofAssignment_toAssignment {G : CapacitatedDigraph K V} {R : Type*} (f : G.Edge → R) :
    G.ofAssignment (G.toAssignment f) = f := rfl

@[simp]
theorem toAssignment_ofAssignment {G : CapacitatedDigraph K V} {R : Type*}
    (f : TauCeti.Assignment G.Hom R) : G.toAssignment (G.ofAssignment f) = f := rfl

/-- `G` has no parallel edges (is a simple digraph, since it is already loopless). -/
@[expose] def IsSimple (G : CapacitatedDigraph K V) : Prop :=
  ∀ u v : V, Subsingleton (G.Hom u v)

/-- Adjacency relation induced by a subset of edges `A : Set G.Edge`. -/
@[expose] def EdgeAdj {G : CapacitatedDigraph K V} (A : Set G.Edge) (u v : V) : Prop :=
  ∃ e : G.Hom u v, (⟨u, v, e⟩ : G.Edge) ∈ A

/-- Reachability from `s` to `t` using only edges in `A`. -/
@[expose] def ReachableIn {G : CapacitatedDigraph K V} (A : Set G.Edge) (s t : V) : Prop :=
  Relation.ReflTransGen (EdgeAdj A) s t

/-- Strict (non-empty) reachability from `s` to `t` using only edges in `A`. -/
@[expose] def StrictReachableIn {G : CapacitatedDigraph K V} (A : Set G.Edge) (s t : V) : Prop :=
  Relation.TransGen (EdgeAdj A) s t

/-- `G` is a directed acyclic graph (DAG): no vertex has a non-empty directed cycle to itself. -/
@[expose] def IsDAG (G : CapacitatedDigraph K V) : Prop :=
  ∀ v : V, ¬ StrictReachableIn (Set.univ : Set G.Edge) v v

/-- An edge subset `A` preserves the reachability relation of `G`. -/
@[expose] def PreservesReachability {G : CapacitatedDigraph K V} (A : Set G.Edge) : Prop :=
  ∀ u v : V, ReachableIn (Set.univ : Set G.Edge) u v ↔ ReachableIn A u v

theorem reachableIn_mono {G : CapacitatedDigraph K V} {A B : Set G.Edge} (hAB : A ⊆ B)
    {s t : V} (h : ReachableIn A s t) : ReachableIn B s t := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he⟩
    exact ih.tail ⟨e, hAB he⟩

theorem strictReachableIn_mono {G : CapacitatedDigraph K V} {A B : Set G.Edge} (hAB : A ⊆ B)
    {s t : V} (h : StrictReachableIn A s t) : StrictReachableIn B s t := by
  induction h with
  | single hstep =>
    rcases hstep with ⟨e, he⟩
    exact Relation.TransGen.single ⟨e, hAB he⟩
  | tail _ hstep ih =>
    rcases hstep with ⟨e, he⟩
    exact ih.tail ⟨e, hAB he⟩

theorem reachableIn_of_edge {G : CapacitatedDigraph K V} {A : Set G.Edge} {e : G.Edge}
    (he : e ∈ A) : ReachableIn A e.1 e.2.1 :=
  Relation.ReflTransGen.single ⟨e.2.2, he⟩

theorem preservesReachability_iff_edges {G : CapacitatedDigraph K V} {A : Set G.Edge} :
    PreservesReachability A ↔ ∀ e : G.Edge, ReachableIn A e.1 e.2.1 := by
  constructor
  · intro h e
    exact (h e.1 e.2.1).1 (reachableIn_of_edge (Set.mem_univ e))
  · intro h u v
    refine ⟨fun huv ↦ ?_, reachableIn_mono (Set.subset_univ A)⟩
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, -⟩
      exact ih.trans (h ⟨_, _, e⟩)

theorem reachableIn_iff_exists_arrowWalk {G : CapacitatedDigraph K V} {A : Set G.Edge} {s t : V} :
    ReachableIn A s t ↔ ∃ p : ArrowWalk G.Hom s t, ∀ a ∈ p.arrows, a ∈ A := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨ArrowWalk.nil s, by simp [ArrowWalk.arrows_nil]⟩
    | tail _ hstep ih =>
      rcases ih with ⟨p, hp⟩
      rcases hstep with ⟨e, he⟩
      refine ⟨p.cons e, fun a ha ↦ ?_⟩
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hp a ha
      · exact he
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact Relation.ReflTransGen.refl
    | cons p e ih =>
      have h1 : ∀ a ∈ ArrowWalk.arrows (Q := G.Hom) p, a ∈ A := fun a ha ↦
        hp a (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl ha)
      have h2 : (⟨_, _, e⟩ : G.Edge) ∈ A :=
        hp ⟨_, _, e⟩ (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inr (by simp))
      exact (ih h1).tail ⟨e, h2⟩

theorem reachableIn_iff_exists_isPath {G : CapacitatedDigraph K V} {A : Set G.Edge} {s t : V} :
    ReachableIn A s t ↔ ∃ p : ArrowWalk G.Hom s t, p.IsPath ∧ ∀ a ∈ p.arrows, a ∈ A := by
  rw [reachableIn_iff_exists_arrowWalk]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨q, hq_path, hq_sub⟩ := p.exists_isPath_arrows_subset
    exact ⟨q, hq_path, fun a ha ↦ hp a (hq_sub ha)⟩
  · rintro ⟨p, -, hp⟩
    exact ⟨p, hp⟩

/-- `A : Finset G.Edge` is a Minimum Equivalent Digraph (MED) of `G`. -/
@[expose] def IsMED {G : CapacitatedDigraph K V} (A : Finset G.Edge) : Prop :=
  PreservesReachability (A : Set G.Edge) ∧
    ∀ B : Finset G.Edge, PreservesReachability (B : Set G.Edge) → A.card ≤ B.card

/-- The transitive-reduction edge set: edges `e = st` with no `s`-`t`-path in `G - e`. -/
@[expose] def medEdgeSet (G : CapacitatedDigraph K V) : Set G.Edge :=
  {e : G.Edge | ¬ ReachableIn ((Set.univ : Set G.Edge) \ {e}) e.1 e.2.1}

/-- Membership characterization for `G.medEdgeSet`. -/
theorem mem_medEdgeSet {G : CapacitatedDigraph K V} {e : G.Edge} :
    e ∈ G.medEdgeSet ↔ ¬ ReachableIn ((Set.univ : Set G.Edge) \ {e}) e.1 e.2.1 := Iff.rfl

/-- Every reachability-preserving subset contains `medEdgeSet G`. -/
theorem medEdgeSet_subset_of_preservesReachability {G : CapacitatedDigraph K V}
    {A : Set G.Edge} (hA : PreservesReachability A) : G.medEdgeSet ⊆ A := by
  intro e he
  by_contra hnot
  have hsub : A ⊆ (Set.univ : Set G.Edge) \ {e} := fun x hx ↦
    ⟨Set.mem_univ x, fun hxeq ↦ hnot (hxeq ▸ hx)⟩
  exact he (reachableIn_mono hsub ((preservesReachability_iff_edges.1 hA) e))

/-- In a DAG, every walk is a simple path (hence has length bounded by `|V|`). -/
theorem isPath_of_isDAG {G : CapacitatedDigraph K V} (hdag : G.IsDAG)
    {s t : V} (p : ArrowWalk G.Hom s t) : p.IsPath := by
  rw [ArrowWalk.isPath_def]
  induction p with
  | nil => simp
  | cons p e ih =>
    rename_i b c
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append]
    refine ⟨ih, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy
    have hreach : ReachableIn (Set.univ : Set G.Edge) x b := by
      clear ih e
      induction p with
      | nil =>
        simp only [ArrowWalk.vertices_nil, List.mem_singleton] at hx
        subst hx
        exact Relation.ReflTransGen.refl
      | cons q e' ihq =>
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact (ihq hx).tail ⟨e', Set.mem_univ _⟩
        · exact Relation.ReflTransGen.refl
    exact hdag x (Relation.TransGen.tail' hreach ⟨e, Set.mem_univ _⟩)

/-- In a finite DAG, every directed walk has length strictly less than `Fintype.card V`. -/
theorem walk_length_lt_card [Fintype V] {G : CapacitatedDigraph K V} (hdag : G.IsDAG)
    {s t : V} (p : ArrowWalk G.Hom s t) : p.length < Fintype.card V := by
  have hnd : p.vertices.Nodup := (ArrowWalk.isPath_def p).1 (isPath_of_isDAG hdag p)
  have hlen : p.vertices.length = p.length + 1 := by
    rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      ArrowWalk.length_arrows]
  have hle : p.vertices.length ≤ Fintype.card V := hnd.length_le_card
  omega

/-- Aho–Garey–Ullman (1972): in a finite simple DAG, `medEdgeSet G` preserves reachability. -/
theorem preservesReachability_medEdgeSet [Finite V] {G : CapacitatedDigraph K V}
    (hsimp : G.IsSimple) (hdag : G.IsDAG) : PreservesReachability G.medEdgeSet := by
  let _ := Fintype.ofFinite V
  rw [preservesReachability_iff_edges]
  suffices h : ∀ k : ℕ, ∀ u v : V,
      (∀ p : ArrowWalk G.Hom u v, p.length ≤ k) →
      Nonempty (G.Hom u v) → ReachableIn G.medEdgeSet u v by
    intro e
    exact h (Fintype.card V) e.1 e.2.1 (fun p ↦ (walk_length_lt_card hdag p).le) ⟨e.2.2⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v hmax ⟨e⟩
    by_cases hmed : (⟨u, v, e⟩ : G.Edge) ∈ G.medEdgeSet
    · exact reachableIn_of_edge hmed
    · simp only [medEdgeSet, Set.mem_ofPred_eq, not_not] at hmed
      obtain ⟨p, hp⟩ := reachableIn_iff_exists_arrowWalk.1 hmed
      have hlen_ge_two : 2 ≤ p.length := by
        rw [← ArrowWalk.length_arrows p]
        cases p with
        | nil => exact absurd rfl (G.src_ne_tgt ⟨u, u, e⟩)
        | cons q e' =>
          cases q with
          | nil =>
            have heq : e' = e := (hsimp _ _).elim e' e
            have hmem := hp ⟨u, _, e'⟩ (by simp [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil])
            exact absurd (heq ▸ rfl) hmem.2
          | cons q' e'' =>
            simp only [ArrowWalk.arrows_cons, List.length_append, List.length_singleton]
            omega
      have hstep : ∀ a ∈ p.arrows, ReachableIn G.medEdgeSet a.1 a.2.1 := by
        rintro ⟨x, y, a⟩ ha
        obtain ⟨p₁, p₂, hp_eq⟩ := p.exists_eq_comp_cons_comp_of_mem_arrows ha
        have hlen_sum : p₁.length + 1 + p₂.length = p.length := by
          have h1 := congrArg (fun w : ArrowWalk G.Hom u v ↦ w.arrows.length) hp_eq
          simp only [ArrowWalk.arrows_comp, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
            List.length_append, List.nil_append, List.length_singleton,
            ArrowWalk.length_arrows] at h1
          omega
        have hpos_outer : 1 ≤ p₁.length + p₂.length := by omega
        have hk_pos : 1 ≤ k := by have := hmax p; omega
        refine ih (k - 1) (by omega) x y (fun q ↦ ?_) ⟨a⟩
        have htot := hmax (p₁.comp (q.comp p₂))
        have hcomp : (p₁.comp (q.comp p₂)).length = p₁.length + q.length + p₂.length := by
          have h1 : (p₁.comp (q.comp p₂)).arrows.length = (p₁.comp (q.comp p₂)).length :=
            ArrowWalk.length_arrows _
          simp only [ArrowWalk.arrows_comp, List.length_append, ArrowWalk.length_arrows] at h1
          omega
        omega
      clear hlen_ge_two hmax hmed hp e
      induction p with
      | nil => exact Relation.ReflTransGen.refl
      | cons q e' ihq =>
        have h1 : ReachableIn G.medEdgeSet u _ :=
          ihq (fun a ha ↦ hstep a
            (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inl ha))
        have h2 : ReachableIn G.medEdgeSet _ _ :=
          hstep ⟨_, _, e'⟩ (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact Or.inr (by simp))
        exact h1.trans h2

/-- The unique MED as a `Finset` in a finite capacitated digraph. -/
noncomputable def medFinset (G : CapacitatedDigraph K V) [Fintype G.Edge] : Finset G.Edge := by
  classical
  exact Finset.univ.filter (fun e ↦ e ∈ G.medEdgeSet)

/-- Membership in `G.medFinset` coincides with membership in `G.medEdgeSet`. -/
@[simp]
theorem mem_medFinset {G : CapacitatedDigraph K V} [Fintype G.Edge] {e : G.Edge} :
    e ∈ G.medFinset ↔ e ∈ G.medEdgeSet := by
  classical
  simp [medFinset]

/-- Uniqueness of the MED in a finite simple DAG: `A` is a MED iff `A = G.medFinset`. -/
theorem isMED_iff_eq_medFinset [Finite V] {G : CapacitatedDigraph K V} [Fintype G.Edge]
    (hsimp : G.IsSimple) (hdag : G.IsDAG) (A : Finset G.Edge) :
    IsMED A ↔ A = G.medFinset := by
  classical
  have hcoe : (G.medFinset : Set G.Edge) = G.medEdgeSet := by
    ext e; simp [medFinset]
  have hmed_pres : PreservesReachability (G.medFinset : Set G.Edge) := by
    rw [hcoe]; exact preservesReachability_medEdgeSet hsimp hdag
  constructor
  · rintro ⟨hApres, hAmin⟩
    have hsub : G.medFinset ⊆ A := by
      intro e he
      have : e ∈ G.medEdgeSet := by rwa [← hcoe]
      exact medEdgeSet_subset_of_preservesReachability hApres this
    exact (Finset.eq_of_subset_of_card_le hsub (hAmin G.medFinset hmed_pres)).symm
  · rintro rfl
    refine ⟨hmed_pres, fun B hB ↦ Finset.card_le_card fun e he ↦ ?_⟩
    have : e ∈ G.medEdgeSet := by rwa [← hcoe]
    exact medEdgeSet_subset_of_preservesReachability hB this

end Basic

/-- A traffic matrix `T : V → V → K` specifies non-negative demands with `T v v = 0`. -/
@[ext]
structure TrafficMatrix (K : Type*) (V : Type*) [Zero K] [LE K] where
  /-- Demand from `s` to `t`. -/
  demand : V → V → K
  /-- All demands are non-negative. -/
  nonneg : ∀ s t, 0 ≤ demand s t
  /-- Diagonal demands are zero. -/
  diag_zero : ∀ v, demand v v = 0

/-- Scaling a traffic matrix by a non-negative factor `α`. -/
@[expose] def TrafficMatrix.scale {K V : Type*} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {α : K} (hα : 0 ≤ α) (T : TrafficMatrix K V) : TrafficMatrix K V where
  demand s t := α * T.demand s t
  nonneg s t := mul_nonneg hα (T.nonneg s t)
  diag_zero v := by rw [T.diag_zero, mul_zero]

@[simp]
theorem TrafficMatrix.scale_demand {K V : Type*} [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {α : K} (hα : 0 ≤ α) (T : TrafficMatrix K V) (s t : V) :
    (T.scale hα).demand s t = α * T.demand s t := rfl

section SingleFlow

variable {K : Type*} {V : Type*} [Zero K] [LT K]

/-- The single-edge indicator flow sending `q` along edge `e`. -/
@[expose] def singleEdgeFlow {G : CapacitatedDigraph K V} [DecidableEq G.Edge]
    (e : G.Edge) (q : K) : G.Edge → K :=
  fun e' ↦ if e' = e then q else 0

@[simp]
theorem singleEdgeFlow_self {G : CapacitatedDigraph K V} [DecidableEq G.Edge]
    (e : G.Edge) (q : K) : singleEdgeFlow e q e = q := by
  simp [singleEdgeFlow]

@[simp]
theorem singleEdgeFlow_of_ne {G : CapacitatedDigraph K V} [DecidableEq G.Edge]
    {e e' : G.Edge} (q : K) (h : e' ≠ e) : singleEdgeFlow e q e' = 0 := by
  simp [singleEdgeFlow, h]

theorem singleEdgeFlow_eq_ite {G : CapacitatedDigraph K V} [DecidableEq G.Edge]
    (e : G.Edge) (q : K) (e' : G.Edge) :
    singleEdgeFlow e q e' = if e' = e then q else 0 := rfl

theorem toAssignment_singleEdgeFlow {G : CapacitatedDigraph K V} [DecidableEq G.Edge]
    (e : G.Edge) (q : K) :
    G.toAssignment (singleEdgeFlow e q) = Assignment.single e.2.2 q := by
  classical
  ext u v a
  simp only [toAssignment_apply, singleEdgeFlow, Assignment.single_apply]
  rcases e with ⟨x, y, e₀⟩
  by_cases h : (⟨u, v, a⟩ : G.Edge) = ⟨x, y, e₀⟩
  · simp [h]
  · simp [h]

end SingleFlow

theorem singleEdgeFlow_nonneg {K V : Type*} [Zero K] [Preorder K]
    {G : CapacitatedDigraph K V} [DecidableEq G.Edge]
    {e : G.Edge} {q : K} (hq : 0 ≤ q) (e' : G.Edge) :
    0 ≤ singleEdgeFlow e q e' := by
  by_cases h : e' = e
  · subst h; simpa using hq
  · simp [h]

theorem sum_singleEdgeFlow {K V : Type*} [AddCommMonoid K] [LT K]
    {G : CapacitatedDigraph K V} [Fintype G.Edge] [DecidableEq G.Edge]
    (q : G.Edge → K) (e : G.Edge) :
    ∑ c : G.Edge, singleEdgeFlow c (q c) e = q e := by
  simp only [singleEdgeFlow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

section FlowDefs

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V]

/-- Flow conservation for a single flow `f : G.Edge → K` routing demand `d` from `s` to `t`:
for every vertex `v`, incoming flow minus outgoing flow equals `d` at `t`, `-d` at `s`, and `0`
elsewhere (matching `TauCeti.excessAt` and Section 1 of the paper). -/
@[expose] def FlowConserves [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] (s t : V) (d : K) (f : G.Edge → K) : Prop :=
  ∀ v : V, excessAt (G.toAssignment f) v = (if v = t then d else 0) - (if v = s then d else 0)

/-- Vertex-pair multi-commodity flow (MCF) routing traffic matrix `T` in edge set `A ⊆ E`:
non-negative flows `f (s, t)` satisfying flow conservation, capacity bounds, and supported on `A`.
-/
@[expose] def IsMCF [DecidableEq V] (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (A : Set G.Edge) (T : TrafficMatrix K V) (f : V → V → G.Edge → K) : Prop :=
  (∀ s t e, 0 ≤ f s t e) ∧
  (∀ s t, G.FlowConserves s t (T.demand s t) (f s t)) ∧
  (∀ e : G.Edge, ∑ s : V, ∑ t : V, f s t e ≤ G.ecap e) ∧
  (∀ e : G.Edge, e ∉ A → ∀ s t, f s t e = 0)

/-- Traffic matrix `T` is routable in edge set `A ⊆ E`. -/
@[expose] def IsRoutableIn [DecidableEq V] (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (A : Set G.Edge) (T : TrafficMatrix K V) : Prop :=
  ∃ f : V → V → G.Edge → K, G.IsMCF A T f

/-- Edge-indexed multi-commodity flow routing edge demands `d : G.Edge → K` in edge set `A ⊆ E`. -/
@[expose] def IsEdgeMCF [DecidableEq V] (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (A : Set G.Edge) (d : G.Edge → K) (f : G.Edge → G.Edge → K) : Prop :=
  (∀ c e, 0 ≤ f c e) ∧
  (∀ c : G.Edge, G.FlowConserves c.1 c.2.1 (d c) (f c)) ∧
  (∀ e : G.Edge, ∑ c : G.Edge, f c e ≤ G.ecap e) ∧
  (∀ e : G.Edge, e ∉ A → ∀ c : G.Edge, f c e = 0)

/-- Edge demands `d : G.Edge → K` are routable in edge set `A ⊆ E`. -/
@[expose] def IsEdgeRoutableIn [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] (A : Set G.Edge) (d : G.Edge → K) : Prop :=
  ∃ f : G.Edge → G.Edge → K, G.IsEdgeMCF A d f

/-- The full-capacity traffic matrix $\mathbb{T}_E$: `T_E(s, t) = ∑ e : G.Hom s t, cap e`.
On simple digraphs, this equals `cap(st)` if `st ∈ E` and `0` otherwise. -/
@[expose] def fullTrafficMatrix (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)] :
    TrafficMatrix K V where
  demand s t := ∑ e : G.Hom s t, G.cap e
  nonneg s t := Finset.sum_nonneg fun e _ ↦ (G.cap_pos e).le
  diag_zero v := by
    have := G.loopless v
    simp

/-- `A` is a feasible MMCFS solution for `(G, α)`: for every traffic matrix `T` routable in `E`,
`α • T` is routable in `A`. -/
@[expose] def IsMMCFSFeasible [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα : 0 ≤ α) (A : Set G.Edge) : Prop :=
  ∀ T : TrafficMatrix K V, G.IsRoutableIn Set.univ T → G.IsRoutableIn A (T.scale hα)

/-- `O : Finset G.Edge` is an optimal MMCFS solution for `(G, α)`. -/
@[expose] def IsMMCFSOptimal [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα : 0 ≤ α) (O : Finset G.Edge) : Prop :=
  G.IsMMCFSFeasible hα (O : Set G.Edge) ∧
    ∀ A : Finset G.Edge, G.IsMMCFSFeasible hα (A : Set G.Edge) → O.card ≤ A.card

/-- Single-commodity `s`-`t` flow routability of value `d` in edge set `A`. -/
@[expose] def CanRouteSingle [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] (A : Set G.Edge) (s t : V) (d : K) : Prop :=
  ∃ f : G.Edge → K, (∀ e, 0 ≤ f e) ∧ G.FlowConserves s t d f ∧
    (∀ e, f e ≤ G.ecap e) ∧ (∀ e, e ∉ A → f e = 0)

/-- `A` is a feasible MCPS solution for `(G, β)` (Section 2): for every vertex pair `(s, t)` and
every single-commodity `s`-`t` flow of value `d` in `G`, there exists a single-commodity `s`-`t`
flow of value `β * d` in `A`. -/
@[expose] def IsMCPSFeasible [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] (β : K) (A : Set G.Edge) : Prop :=
  ∀ s t : V, ∀ d : K, 0 ≤ d → G.CanRouteSingle Set.univ s t d →
    G.CanRouteSingle A s t (β * d)

/-- `O : Finset G.Edge` is an optimal MCPS solution for `(G, β)`. -/
@[expose] def IsMCPSOptimal [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] (β : K) (O : Finset G.Edge) : Prop :=
  G.IsMCPSFeasible β (O : Set G.Edge) ∧
    ∀ A : Finset G.Edge, G.IsMCPSFeasible β (A : Set G.Edge) → O.card ≤ A.card

/-! ### Helper Lemmas for Flows and Excess -/

omit [IsStrictOrderedRing K] in
theorem flowConserves_singleEdgeFlow [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] [DecidableEq G.Edge] (e : G.Edge) (q : K) :
    G.FlowConserves e.1 e.2.1 q (singleEdgeFlow e q) := by
  intro v
  rw [G.toAssignment_singleEdgeFlow, excessAt_single]

omit [IsStrictOrderedRing K] in
theorem flowConserves_zero [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] (s t : V) :
    G.FlowConserves s t 0 (0 : G.Edge → K) := by
  intro v
  have hzero : G.toAssignment (0 : G.Edge → K) = 0 := rfl
  rw [hzero, excessAt_zero]
  simp

omit [IsStrictOrderedRing K] in
theorem flowConserves_add [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {s t : V} {d₁ d₂ : K} {f₁ f₂ : G.Edge → K}
    (h₁ : G.FlowConserves s t d₁ f₁) (h₂ : G.FlowConserves s t d₂ f₂) :
    G.FlowConserves s t (d₁ + d₂) (f₁ + f₂) := by
  intro v
  have hadd : G.toAssignment (f₁ + f₂) = G.toAssignment f₁ + G.toAssignment f₂ := rfl
  rw [hadd, excessAt_add, h₁ v, h₂ v]
  split_ifs <;> ring

omit [IsStrictOrderedRing K] in
theorem flowConserves_smul [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {s t : V} {d : K} {f : G.Edge → K} (c : K)
    (h : G.FlowConserves s t d f) :
    G.FlowConserves s t (c * d) (c • f) := by
  intro v
  have hmap : G.toAssignment (c • f) = (G.toAssignment f).map (AddMonoidHom.mulLeft c) := rfl
  rw [hmap, ← map_excessAt, h v]
  change c * ((if v = t then d else 0) - (if v = s then d else 0)) = _
  rw [mul_sub]
  split_ifs <;> simp

omit [IsStrictOrderedRing K] in
theorem flowConserves_walkAssignment [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {s t : V} (p : ArrowWalk G.Hom s t) (q : K) :
    G.FlowConserves s t q (G.ofAssignment (walkAssignment p q)) := by
  intro v
  rw [G.toAssignment_ofAssignment, excessAt_walkAssignment]

omit [IsStrictOrderedRing K] in
theorem excessAt_toAssignment_sum {ι : Type*} (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] (S : Finset ι) (f : ι → G.Edge → K) (v : V) :
    excessAt (G.toAssignment (fun e ↦ ∑ i ∈ S, f i e)) v =
      ∑ i ∈ S, excessAt (G.toAssignment (f i)) v := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hzero : G.toAssignment (fun _ ↦ (0 : K)) = 0 := rfl
    simp [hzero, excessAt_zero]
  | @insert a s ha ih =>
    have hsum : G.toAssignment (fun e ↦ ∑ i ∈ insert a s, f i e) =
        G.toAssignment (f a) + G.toAssignment (fun e ↦ ∑ i ∈ s, f i e) := by
      ext u w e
      simp [Finset.sum_insert ha]
    rw [hsum, excessAt_add, Finset.sum_insert ha, ih]

/-- Every positive single-commodity `s`-`t` flow in `A` implies reachability from `s` to `t` in `A`.
-/
theorem reachableIn_of_flowConserves_pos [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {A : Set G.Edge} {s t : V} {d : K} {f : G.Edge → K}
    (hd : 0 < d) (hf_nn : ∀ e, 0 ≤ f e) (hf_cons : G.FlowConserves s t d f)
    (hf_supp : ∀ e, e ∉ A → f e = 0) :
    ReachableIn A s t := by
  classical
  by_contra hnot
  let S : Finset V := Finset.univ.filter (fun v ↦ ReachableIn A s v)
  have hs : s ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have ht : t ∉ S := fun h ↦ hnot (Finset.mem_filter.1 h).2
  have hsum_excess : ∑ v ∈ S, excessAt (G.toAssignment f) v = -d := by
    have hterm : ∀ v ∈ S, excessAt (G.toAssignment f) v = if v = s then -d else 0 := by
      intro v hv
      rw [hf_cons v]
      have hvt : v ≠ t := fun h ↦ ht (h ▸ hv)
      simp only [hvt, ↓reduceIte, zero_sub]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S s]
    simp [hs]
  have hcut : ∑ v ∈ S, excessAt (G.toAssignment f) v =
      arrowSum (G.toAssignment f) Sᶜ S - arrowSum (G.toAssignment f) S Sᶜ :=
    sum_excessAt_eq_arrowSum_sub (G.toAssignment f) S
  have hout : arrowSum (G.toAssignment f) S Sᶜ = 0 := by
    rw [arrowSum_def]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun w hw ↦
      Finset.sum_eq_zero fun e _ ↦ ?_
    have hnotA : (⟨u, w, e⟩ : G.Edge) ∉ A := by
      intro hmem
      have huR : ReachableIn A s u := (Finset.mem_filter.1 hu).2
      have hwR : ReachableIn A s w := huR.tail ⟨e, hmem⟩
      exact (Finset.mem_compl.1 hw) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hwR⟩)
    exact hf_supp ⟨u, w, e⟩ hnotA
  have hin : 0 ≤ arrowSum (G.toAssignment f) Sᶜ S :=
    arrowSum_nonneg (fun _ _ e ↦ hf_nn ⟨_, _, e⟩) Sᶜ S
  linarith

/-- Equivalence between vertex-pair routability of `α • T_E` and edge-indexed routability of
`fun e ↦ α * cap e` (holds for both simple digraphs and multidigraphs with parallel edges). -/
theorem isRoutableIn_fullTrafficMatrix_iff_isEdgeRoutableIn [DecidableEq V]
    (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} (hα : 0 ≤ α) (A : Set G.Edge) :
    G.IsRoutableIn A (G.fullTrafficMatrix.scale hα) ↔
      G.IsEdgeRoutableIn A (fun e ↦ α * G.ecap e) := by
  classical
  constructor
  · rintro ⟨f, hf_nn, hf_cons, hf_cap, hf_supp⟩
    let g : G.Edge → G.Edge → K := fun c e ↦
      (G.ecap c / G.fullTrafficMatrix.demand c.1 c.2.1) * f c.1 c.2.1 e
    have hTpos : ∀ c : G.Edge, 0 < G.fullTrafficMatrix.demand c.1 c.2.1 := fun c ↦ by
      change 0 < ∑ a : G.Hom c.1 c.2.1, G.cap a
      calc 0 < G.cap c.2.2 := G.cap_pos c.2.2
        _ ≤ ∑ a : G.Hom c.1 c.2.1, G.cap a :=
          Finset.single_le_sum (fun a _ ↦ (G.cap_pos a).le) (Finset.mem_univ c.2.2)
    refine ⟨g, fun c e ↦ mul_nonneg (div_nonneg (G.ecap_pos c).le (hTpos c).le) (hf_nn c.1 c.2.1 e),
      fun c ↦ ?_, fun e ↦ ?_, fun e he c ↦ by simp [g, hf_supp e he c.1 c.2.1]⟩
    · have hsc := G.flowConserves_smul (G.ecap c / G.fullTrafficMatrix.demand c.1 c.2.1)
        (hf_cons c.1 c.2.1)
      have hmul : (G.ecap c / G.fullTrafficMatrix.demand c.1 c.2.1) *
          (G.fullTrafficMatrix.scale hα).demand c.1 c.2.1 = α * G.ecap c := by
        simp only [TrafficMatrix.scale_demand]
        have hne : G.fullTrafficMatrix.demand c.1 c.2.1 ≠ 0 := (hTpos c).ne'
        field_simp [hne]
      rw [hmul] at hsc
      exact hsc
    · have hsum_edge : ∑ c : G.Edge, g c e =
          ∑ s : V, ∑ t : V, ∑ a : G.Hom s t, g ⟨s, t, a⟩ e := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Fintype.sum_sigma]
      rw [hsum_edge]
      have hinner : ∀ s t : V, ∑ a : G.Hom s t, g ⟨s, t, a⟩ e ≤ f s t e := by
        intro s t
        by_cases hne : Nonempty (G.Hom s t)
        · rcases hne with ⟨a₀⟩
          have hpos : 0 < G.fullTrafficMatrix.demand s t := hTpos ⟨s, t, a₀⟩
          have hcalc : ∑ a : G.Hom s t, g ⟨s, t, a⟩ e =
              ((∑ a : G.Hom s t, G.cap a) / G.fullTrafficMatrix.demand s t) * f s t e := by
            simp only [g, ecap, ← Finset.sum_mul, ← Finset.sum_div]
          rw [hcalc]
          change (G.fullTrafficMatrix.demand s t / G.fullTrafficMatrix.demand s t) * f s t e ≤ _
          rw [div_self hpos.ne', one_mul]
        · have : IsEmpty (G.Hom s t) := not_nonempty_iff.1 hne
          simp [hf_nn s t e]
      calc ∑ s : V, ∑ t : V, ∑ a : G.Hom s t, g ⟨s, t, a⟩ e
          ≤ ∑ s : V, ∑ t : V, f s t e :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ hinner s t
        _ ≤ G.ecap e := hf_cap e
  · rintro ⟨g, hg_nn, hg_cons, hg_cap, hg_supp⟩
    let f : V → V → G.Edge → K := fun s t e ↦ ∑ a : G.Hom s t, g ⟨s, t, a⟩ e
    refine ⟨f, fun s t e ↦ Finset.sum_nonneg fun a _ ↦ hg_nn ⟨s, t, a⟩ e, fun s t v ↦ ?_,
      fun e ↦ ?_, fun e he s t ↦ Finset.sum_eq_zero fun a _ ↦ hg_supp e he ⟨s, t, a⟩⟩
    · rw [excessAt_toAssignment_sum]
      have hterm : ∀ a : G.Hom s t,
          excessAt (G.toAssignment (g ⟨s, t, a⟩)) v =
            (if v = t then α * G.cap a else 0) - (if v = s then α * G.cap a else 0) :=
        fun a ↦ hg_cons ⟨s, t, a⟩ v
      rw [Finset.sum_congr rfl fun a _ ↦ hterm a, Finset.sum_sub_distrib]
      simp only [TrafficMatrix.scale_demand, fullTrafficMatrix, Finset.mul_sum]
      split_ifs <;> simp
    · have hsum_edge : ∑ s : V, ∑ t : V, f s t e = ∑ c : G.Edge, g c e := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Fintype.sum_sigma]
      rw [hsum_edge]
      exact hg_cap e

/-- Extraction of an alternative simple `s`-`t` path not using `e` when `f e < d` for a flow `f`
routing demand `d` from `s` to `t`. -/
theorem exists_alt_path_of_direct_lt [DecidableEq V] (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {e : G.Edge} {d : K} {f : G.Edge → K}
    (hf_nn : ∀ a, 0 ≤ f a) (hf_cons : G.FlowConserves e.1 e.2.1 d f) (hlt : f e < d) :
    ∃ p : ArrowWalk G.Hom e.1 e.2.1,
      p.IsPath ∧ e ∉ p.arrows ∧ ∀ a ∈ p.arrows, 0 < f a := by
  classical
  have hd_pos : 0 < d := lt_of_le_of_lt (hf_nn e) hlt
  have hst : e.1 ≠ e.2.1 := G.src_ne_tgt e
  let tf : TauCeti.Flow (G.toAssignment f) e.1 e.2.1 :=
    { toFun := G.toAssignment f
      mem_Icc := ⟨fun _ _ a ↦ hf_nn ⟨_, _, a⟩, fun _ _ _ ↦ le_rfl⟩
      conserve := fun v hvs hvt ↦ by rw [hf_cons v]; simp [hvs, hvt]
      excessAt_sink_nonneg := by rw [hf_cons e.2.1]; simp [hst.symm, hd_pos.le] }
  have hval : tf.val = d := by
    rw [BoundedFlow.val_def]
    change excessAt (G.toAssignment f) e.2.1 = d
    rw [hf_cons e.2.1]
    simp [hst.symm]
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition (f := tf.toFun) (fun _ _ a ↦ hf_nn ⟨_, _, a⟩)
  have hsum : (D.paths.map WeightedWalk.weight).sum = d := by
    rw [D.sum_weight_paths_eq_val, hval]
  by_contra hno
  push Not at hno
  have hall_mem : ∀ p ∈ D.paths, e ∈ p.walk.arrows := by
    intro p hp
    by_contra hnotmem
    have hsrc : p.source = e.1 := D.source_eq_of_mem_paths hp
    have htgt : p.target = e.2.1 := D.target_eq_of_mem_paths hp
    let w : ArrowWalk G.Hom e.1 e.2.1 :=
      @Quiver.Path.cast V ⟨G.Hom⟩ _ _ _ _ hsrc htgt p.walk
    have hw_arrows : w.arrows = p.walk.arrows := by
      cases p with
      | mk ps pt pw pwt =>
        dsimp only at hsrc htgt w
        subst hsrc; subst htgt; rfl
    have hw_path : w.IsPath := by
      cases p with
      | mk ps pt pw pwt =>
        dsimp only at hsrc htgt w
        subst hsrc; subst htgt
        exact D.isPath_walk _ hp
    have hw_pos : ∀ a ∈ w.arrows, 0 < f a := by
      intro a ha
      rw [hw_arrows] at ha
      have hle : p.assignment a.2.2 ≤ tf.toFun a.2.2 :=
        D.assignment_le_of_mem_paths hp a.1 a.2.1 a.2.2
      have hwt : 0 < p.weight := D.weight_pos_of_mem_paths p hp
      have heq : p.assignment a.2.2 = p.weight := D.assignment_apply_of_mem_arrows hp ha
      rw [heq] at hle
      exact lt_of_lt_of_le hwt hle
    exact (hno w hw_path (hw_arrows.symm ▸ hnotmem)) |> fun ⟨a, ha, hfa⟩ ↦
      (not_le_of_gt (hw_pos a ha)) hfa
  have hsum_le : (D.paths.map WeightedWalk.weight).sum ≤ f e := by
    have hpath_le : D.pathAssignment e.2.2 ≤ f e := D.pathAssignment_le e.1 e.2.1 e.2.2
    refine le_trans (le_of_eq ?_) hpath_le
    rw [D.pathAssignment_def]
    have hl : ∀ l : List (WeightedWalk G.Hom K),
        (∀ p ∈ l, p ∈ D.paths) →
        (l.map WeightedWalk.weight).sum = (l.map WeightedWalk.assignment).sum e.2.2 := by
      intro l hl
      induction l with
      | nil => simp
      | cons p ps ih =>
        have hp : p ∈ D.paths := hl p List.mem_cons_self
        have hps : ∀ q ∈ ps, q ∈ D.paths := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
        simp only [List.map_cons, List.sum_cons, Pi.add_apply]
        have heq : p.assignment e.2.2 = p.weight :=
          D.assignment_apply_of_mem_arrows hp (hall_mem p hp)
        rw [heq, ih hps]
    exact hl D.paths (fun _ h ↦ h)
  linarith

end FlowDefs

section LPEdgeSets

variable {K : Type*} {V : Type*} [Zero K] [One K] [LT K] [LE K]

/-- The rounded edge set `A = {e ∈ E | x e > 0}` returned by the algorithm of Section 5. -/
noncomputable def roundedEdges (G : CapacitatedDigraph K V) [Fintype G.Edge]
    (x : G.Edge → K) : Finset G.Edge := by
  classical
  exact Finset.univ.filter (fun e ↦ 0 < x e)

/-- Saturated edges `H = {e ∈ E | x e = 1}`. -/
noncomputable def saturatedEdges (G : CapacitatedDigraph K V) [Fintype G.Edge]
    (x : G.Edge → K) : Finset G.Edge := by
  classical
  exact Finset.univ.filter (fun e ↦ x e = 1)

/-- Low-value positive edges `L = {e ∈ E | 0 < x e ∧ x e < α}`. -/
noncomputable def lowEdges (G : CapacitatedDigraph K V) [Fintype G.Edge]
    (α : K) (x : G.Edge → K) : Finset G.Edge := by
  classical
  exact Finset.univ.filter (fun e ↦ 0 < x e ∧ x e < α)

/-- Medium-value edges `Δ = {e ∈ E | α ≤ x e ∧ x e < 1}`. -/
noncomputable def midEdges (G : CapacitatedDigraph K V) [Fintype G.Edge]
    (α : K) (x : G.Edge → K) : Finset G.Edge := by
  classical
  exact Finset.univ.filter (fun e ↦ α ≤ x e ∧ x e < 1)

omit [One K] [LE K] in
theorem mem_roundedEdges {G : CapacitatedDigraph K V} [Fintype G.Edge]
    {x : G.Edge → K} {e : G.Edge} : e ∈ G.roundedEdges x ↔ 0 < x e := by
  classical
  simp [roundedEdges]

omit [LE K] in
theorem mem_saturatedEdges {G : CapacitatedDigraph K V} [Fintype G.Edge]
    {x : G.Edge → K} {e : G.Edge} : e ∈ G.saturatedEdges x ↔ x e = 1 := by
  classical
  simp [saturatedEdges]

omit [One K] [LE K] in
theorem mem_lowEdges {G : CapacitatedDigraph K V} [Fintype G.Edge]
    {α : K} {x : G.Edge → K} {e : G.Edge} : e ∈ G.lowEdges α x ↔ 0 < x e ∧ x e < α := by
  classical
  simp [lowEdges]

theorem mem_midEdges {G : CapacitatedDigraph K V} [Fintype G.Edge]
    {α : K} {x : G.Edge → K} {e : G.Edge} : e ∈ G.midEdges α x ↔ α ≤ x e ∧ x e < 1 := by
  classical
  simp [midEdges]

end LPEdgeSets

section LPDefs

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V] [DecidableEq V]

/-- The variable space `(x, f)` of the LP relaxation of ILP (1) (`main.tex:958-994`). -/
abbrev LPState (G : CapacitatedDigraph K V) : Type _ :=
  (G.Edge → K) × (G.Edge → G.Edge → K)

/-- Feasibility predicate for the LP relaxation of ILP (1):
- `0 ≤ x e ≤ 1` for all `e ∈ E`,
- `0 ≤ f c e` for all `c, e ∈ E`,
- flow conservation for each commodity `c` with demand `α * cap c`,
- `∑ c, f c e ≤ x e * cap e` for all `e ∈ E`. -/
@[expose] def LPFeasible (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (α : K) (s : G.LPState) : Prop :=
  (∀ e, 0 ≤ s.1 e) ∧
  (∀ e, s.1 e ≤ 1) ∧
  (∀ c e, 0 ≤ s.2 c e) ∧
  (∀ c : G.Edge, G.FlowConserves c.1 c.2.1 (α * G.ecap c) (s.2 c)) ∧
  (∀ e : G.Edge, ∑ c : G.Edge, s.2 c e ≤ s.1 e * G.ecap e)

/-- The LP relaxation feasible polytope $P_{x, f}$ in `(x, f)`-space. -/
@[expose] def lpFeasibleSet (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)] (α : K) :
    Set G.LPState :=
  {s | G.LPFeasible α s}

/-- The projected LP feasible polytope $P_x = \{x \mid \exists f,\; (x, f) \in P_{x, f}\}$. -/
@[expose] def lpProjectedSet (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)] (α : K) :
    Set (G.Edge → K) :=
  {x | ∃ f, G.LPFeasible α (x, f)}

/-- Objective value `∑ e, x e` of an LP solution vector `x`. -/
@[expose] def lpObj (G : CapacitatedDigraph K V) [Fintype G.Edge] (x : G.Edge → K) : K :=
  ∑ e : G.Edge, x e

omit [IsStrictOrderedRing K] [Fintype V] [DecidableEq V] in
theorem lpObj_eq_sum (G : CapacitatedDigraph K V) [Fintype G.Edge] (x : G.Edge → K) :
    G.lpObj x = ∑ e : G.Edge, x e := rfl

omit [IsStrictOrderedRing K] [Fintype V] [DecidableEq V] in
theorem lpObj_const (G : CapacitatedDigraph K V) [Fintype G.Edge] (c : K) :
    G.lpObj (fun _ ↦ c) = (Fintype.card G.Edge : K) * c := by
  rw [G.lpObj_eq_sum]
  simp

omit [IsStrictOrderedRing K] [Fintype V] [DecidableEq V] in
theorem lpObj_add (G : CapacitatedDigraph K V) [Fintype G.Edge] (x y : G.Edge → K) :
    G.lpObj (x + y) = G.lpObj x + G.lpObj y := by
  rw [G.lpObj_eq_sum, G.lpObj_eq_sum, G.lpObj_eq_sum]
  exact Finset.sum_add_distrib

omit [IsStrictOrderedRing K] [Fintype V] [DecidableEq V] in
theorem lpObj_smul (G : CapacitatedDigraph K V) [Fintype G.Edge] (c : K) (x : G.Edge → K) :
    G.lpObj (c • x) = c * G.lpObj x := by
  rw [G.lpObj_eq_sum, G.lpObj_eq_sum]
  simp [Finset.mul_sum]

/-- Optimality of a feasible LP state `(x, f)` for the LP relaxation of ILP (1). -/
@[expose] def IsLPOptimal (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (α : K) (s : G.LPState) : Prop :=
  G.LPFeasible α s ∧ ∀ s', G.LPFeasible α s' → G.lpObj s.1 ≤ G.lpObj s'.1

/-- Basic optimal solution of LP (1) in `(x, f)`-space: an optimal extreme point of $P_{x, f}$. -/
@[expose] def IsBasicLPOptimal (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (α : K) (s : G.LPState) : Prop :=
  G.IsLPOptimal α s ∧ s ∈ (G.lpFeasibleSet α).extremePoints K

/-- Projected basic optimal solution of LP (1): an optimal extreme point `x*` of the
projected polytope $P_x$ (matching `main.tex:1055-1058`, where `x* ± p` lives in `K^{|E|}`). -/
@[expose] def IsProjectedBasicLPOptimal (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    (α : K) (x : G.Edge → K) : Prop :=
  x ∈ (G.lpProjectedSet α).extremePoints K ∧
    ∀ x' ∈ G.lpProjectedSet α, G.lpObj x ≤ G.lpObj x'

/-- In any optimal LP solution `(x, f)`, every capacity constraint is tight:
`x e = (∑ c, f c e) / cap e` (lines 996–999 of `main.tex`). -/
theorem lpOptimal_cap_eq (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} {s : G.LPState} (hopt : G.IsLPOptimal α s) (e : G.Edge) :
    ∑ c : G.Edge, s.2 c e = s.1 e * G.ecap e := by
  classical
  rcases hopt with ⟨⟨hx0, hx1, hf0, hfcons, hfcap⟩, hmin⟩
  refine le_antisymm (hfcap e) ?_
  by_contra hlt
  push Not at hlt
  let x' : G.Edge → K := Function.update s.1 e ((∑ c : G.Edge, s.2 c e) / G.ecap e)
  have hpos : 0 < G.ecap e := G.ecap_pos e
  have hlt_x : (∑ c : G.Edge, s.2 c e) / G.ecap e < s.1 e := (div_lt_iff₀ hpos).2 hlt
  have hx'_feas : G.LPFeasible α (x', s.2) := by
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, hf0, hfcons, fun a ↦ ?_⟩
    · by_cases ha : a = e
      · subst ha
        simp only [x', Function.update_self]
        exact div_nonneg (Finset.sum_nonneg fun c _ ↦ hf0 c a) hpos.le
      · simp only [x', Function.update_of_ne ha]; exact hx0 a
    · by_cases ha : a = e
      · subst ha
        simp only [x', Function.update_self]
        exact le_trans hlt_x.le (hx1 a)
      · simp only [x', Function.update_of_ne ha]; exact hx1 a
    · by_cases ha : a = e
      · subst ha
        simp only [x', Function.update_self, div_mul_cancel₀ _ hpos.ne', le_refl]
      · simp only [x', Function.update_of_ne ha]; exact hfcap a
  have hobj_lt : G.lpObj x' < G.lpObj s.1 := by
    unfold lpObj
    refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨e, Finset.mem_univ e, ?_⟩
    · by_cases ha : a = e
      · subst ha; simp only [x', Function.update_self]; exact hlt_x.le
      · simp only [x', Function.update_of_ne ha, le_refl]
    · simp only [x', Function.update_self]; exact hlt_x
  exact not_lt_of_ge (hmin (x', s.2) hx'_feas) hobj_lt

/-- Convexity of the LP feasible polytope $P_{x, f}$. -/
theorem convex_lpFeasibleSet (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)] (α : K) :
    Convex K (G.lpFeasibleSet α) := by
  rintro ⟨x₁, f₁⟩ ⟨hx₁0, hx₁1, hf₁0, hf₁c, hf₁cap⟩ ⟨x₂, f₂⟩ ⟨hx₂0, hx₂1, hf₂0, hf₂c, hf₂cap⟩
    a b ha hb hab
  refine ⟨fun e ↦ add_nonneg (mul_nonneg ha (hx₁0 e)) (mul_nonneg hb (hx₂0 e)),
    fun e ↦ by
      calc a * x₁ e + b * x₂ e ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx₁1 e) ha)
              (mul_le_mul_of_nonneg_left (hx₂1 e) hb)
        _ = 1 := by rw [mul_one, mul_one, hab],
    fun c e ↦ add_nonneg (mul_nonneg ha (hf₁0 c e)) (mul_nonneg hb (hf₂0 c e)),
    fun c ↦ ?_,
    fun e ↦ ?_⟩
  · have h1 := G.flowConserves_smul a (hf₁c c)
    have h2 := G.flowConserves_smul b (hf₂c c)
    have h3 := G.flowConserves_add h1 h2
    have hd : a * (α * G.ecap c) + b * (α * G.ecap c) = α * G.ecap c := by
      rw [← add_mul, hab, one_mul]
    rw [hd] at h3
    exact h3
  · calc ∑ c : G.Edge, (a * f₁ c e + b * f₂ c e)
        = a * ∑ c : G.Edge, f₁ c e + b * ∑ c : G.Edge, f₂ c e := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ a * (x₁ e * G.ecap e) + b * (x₂ e * G.ecap e) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf₁cap e) ha)
            (mul_le_mul_of_nonneg_left (hf₂cap e) hb)
      _ = (a * x₁ e + b * x₂ e) * G.ecap e := by ring

/-- Convexity of the projected LP feasible polytope $P_x$. -/
theorem convex_lpProjectedSet (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)] (α : K) :
    Convex K (G.lpProjectedSet α) := by
  rintro x₁ ⟨f₁, h₁⟩ x₂ ⟨f₂, h₂⟩ a b ha hb hab
  exact ⟨a • f₁ + b • f₂, G.convex_lpFeasibleSet α h₁ h₂ ha hb hab⟩

/-- Every feasible LP solution `(x, f)` yields a feasible routing on `roundedEdges x`. -/
theorem isEdgeRoutableIn_roundedEdges (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} {s : G.LPState} (hfeas : G.LPFeasible α s) :
    G.IsEdgeRoutableIn (G.roundedEdges s.1 : Set G.Edge) (fun e ↦ α * G.ecap e) := by
  rcases hfeas with ⟨hx0, hx1, hf0, hfcons, hfcap⟩
  refine ⟨s.2, hf0, hfcons, fun e ↦ ?_, fun e he c ↦ ?_⟩
  · calc ∑ c : G.Edge, s.2 c e ≤ s.1 e * G.ecap e := hfcap e
      _ ≤ 1 * G.ecap e := mul_le_mul_of_nonneg_right (hx1 e) (G.ecap_pos e).le
      _ = G.ecap e := one_mul _
  · have hle0 : s.1 e ≤ 0 := by
      by_contra hpos
      push Not at hpos
      exact he (mem_roundedEdges.2 hpos)
    have hsum0 : ∑ c' : G.Edge, s.2 c' e ≤ 0 := by
      calc ∑ c' : G.Edge, s.2 c' e ≤ s.1 e * G.ecap e := hfcap e
        _ ≤ 0 * G.ecap e := mul_le_mul_of_nonneg_right hle0 (G.ecap_pos e).le
        _ = 0 := zero_mul _
    have hsum_eq : ∑ c' : G.Edge, s.2 c' e = 0 :=
      le_antisymm hsum0 (Finset.sum_nonneg fun c' _ ↦ hf0 c' e)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun c' _ ↦ hf0 c' e).1
      hsum_eq c (Finset.mem_univ c)

/-- Every feasible MMCFS edge set `A` gives an integral feasible LP solution with objective `|A|`.
-/
theorem lpFeasible_of_isEdgeRoutableIn (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} {A : Finset G.Edge}
    (hA : G.IsEdgeRoutableIn (A : Set G.Edge) (fun e ↦ α * G.ecap e)) :
    ∃ s : G.LPState, G.LPFeasible α s ∧ G.lpObj s.1 = (A.card : K) := by
  classical
  rcases hA with ⟨f, hf0, hfcons, hfcap, hfsupp⟩
  let x : G.Edge → K := fun e ↦ if e ∈ A then 1 else 0
  refine ⟨(x, f), ⟨fun e ↦ by dsimp [x]; split_ifs <;> norm_num,
    fun e ↦ by dsimp [x]; split_ifs <;> norm_num, hf0, hfcons, fun e ↦ ?_⟩, ?_⟩
  · dsimp [x]
    split_ifs with he
    · rw [one_mul]; exact hfcap e
    · rw [zero_mul]
      exact le_of_eq (Finset.sum_eq_zero fun c _ ↦ hfsupp e he c)
  · simp [lpObj, x]

/-- Every feasible LP solution `x` satisfies `lpObj x ≤ |A|` whenever `(x, f)` is optimal and `A`
is edge-routable (LP relaxation lower-bounds the integer optimum). -/
theorem lpObj_le_card_of_isEdgeRoutableIn (G : CapacitatedDigraph K V) [∀ u v, Fintype (G.Hom u v)]
    {α : K} {x : G.Edge → K} (hx_min : ∀ x' ∈ G.lpProjectedSet α, G.lpObj x ≤ G.lpObj x')
    {A : Finset G.Edge} (hA : G.IsEdgeRoutableIn (A : Set G.Edge) (fun e ↦ α * G.ecap e)) :
    G.lpObj x ≤ (A.card : K) := by
  obtain ⟨⟨xA, fA⟩, hfeas, hobj⟩ := G.lpFeasible_of_isEdgeRoutableIn hA
  exact (hx_min xA ⟨fA, hfeas⟩).trans_eq hobj

end LPDefs

end CapacitatedDigraph

end Papers.arxiv_2504_16744
