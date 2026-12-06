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

public import Papers.arxiv_2504_16744.Defs
public import Papers.arxiv_2504_16744.Structural
public import Papers.arxiv_2504_16744.RelatedWork
public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.Network.Flow
import TauCeti.Combinatorics.Network.Walk

/-!
# Complexity Foundations, Corollary 3, and the Set Cover → DAG-3 MMCFS Reduction

Formalizes Section 4 foundations from `arXiv:2504.16744` (`main.tex:745-946`):

- **Corollary 3 (`main.tex:755-769`)**: `CapacitatedDigraph.isMMCFSOptimal_iff_isMED_of_unit_cap`
  and `CapacitatedDigraph.med_iff_mmcfs_unit_cap_small_alpha` — MED is the special case of MMCFS
  with unit edge capacities and `α ≤ 1 / |E|`.
- **Encoded MMCFS instances and optimization problems**: `MMCFSInstance`, `encMMCFSInstance`,
  `MMCFSInstance.toDigraph`, `CapacitatedDigraph.IsDAGOfMaxPathLen`, `MMCFSDAG3Decision`,
  `MMCFSWithMEDInstance`, `minExcessMMCFS`, `GapExcessMMCFSFn`, and `GapExcessMMCFS`.
- **Set Cover → DAG-3 MMCFS reduction**: `scToMMCFSInstance`, `scToMMCFSWithMED`,
  `scToMMCFSDecision`, and `scLiftSol`, together with multi-tape polynomial-time computability
  certificates and structural graph properties (well-formedness, simplicity, DAG of maximum path
  length `3`, exact MED characterization on coverable instances, and edge-count upper bound).
-/

public section

namespace Papers.arxiv_2504_16744

open scoped BigOperators
open TauCeti Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Corollary 3 (`main.tex:755-769`): MED as Unit-Capacity MMCFS with `α ≤ 1 / |E|` -/

namespace CapacitatedDigraph

/-- Reachability along `A` yields a directed simple path whose arrows all lie in `A`. -/
theorem exists_isPath_of_reachableIn {K V : Type*} [Zero K] [LT K]
    (G : CapacitatedDigraph K V) (A : Set G.Edge)
    {u v : V} (h : G.ReachableIn A u v) :
    ∃ p : ArrowWalk G.Hom u v, p.IsPath ∧ ∀ a ∈ p.arrows, a ∈ A := by
  have hwalk : ∃ w : ArrowWalk G.Hom u v, ∀ a ∈ w.arrows, a ∈ A := by
    induction h with
    | refl => exact ⟨ArrowWalk.nil u, fun _ ha ↦ by simp at ha⟩
    | tail _ hstep ih =>
      rcases ih with ⟨w, hw⟩
      rcases hstep with ⟨e, heA⟩
      refine ⟨w.cons e, fun a ha ↦ ?_⟩
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hw a ha
      · exact heA
  rcases hwalk with ⟨w, hw⟩
  obtain ⟨p, hp, hsub⟩ := w.exists_isPath_arrows_subset
  exact ⟨p, hp, fun a ha ↦ hw a (hsub ha)⟩

/-- A capacitated digraph `G` is a DAG whose longest directed path has length at most `L`. -/
@[expose] def IsDAGOfMaxPathLen {K V : Type*} [Zero K] [LT K]
    (G : CapacitatedDigraph K V) (L : ℕ) : Prop :=
  G.IsDAG ∧ ∀ (u v : V) (p : ArrowWalk G.Hom u v), p.length ≤ L

/-- A vertex layering `layer : V → ℕ` bounded by `L` that strictly increases along every edge
certifies `G.IsDAGOfMaxPathLen L`. -/
theorem isDAGOfMaxPathLen_of_layer {K V : Type*} [Zero K] [LT K]
    (G : CapacitatedDigraph K V) {L : ℕ}
    (layer : V → ℕ) (hbound : ∀ v, layer v ≤ L)
    (hstrict : ∀ {u v : V}, G.Hom u v → layer u < layer v) :
    G.IsDAGOfMaxPathLen L := by
  have hwalk : ∀ {u v : V} (p : ArrowWalk G.Hom u v), layer u + p.length ≤ layer v := by
    intro u v p
    induction p with
    | nil => simp
    | cons q e ih =>
      let q' : ArrowWalk G.Hom u _ := q
      have hlen : (q'.cons e).length = q'.length + 1 := rfl
      have hlt := hstrict e
      change layer u + q'.length ≤ _ at ih
      change layer u + (q'.cons e).length ≤ _
      rw [hlen]
      omega
  refine ⟨fun v hv ↦ ?_, fun u v p ↦ by have := hwalk p; have := hbound v; omega⟩
  have hlt : ∀ {a b : V}, G.StrictReachableIn Set.univ a b → layer a < layer b := by
    intro a b hab
    induction hab with
    | single h => rcases h with ⟨e, -⟩; exact hstrict e
    | tail _ h ih => rcases h with ⟨e, -⟩; exact lt_trans ih (hstrict e)
  exact lt_irrefl _ (hlt hv)

variable {K : Type*} {V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [Fintype V] [DecidableEq V]

/-- **Corollary 3 (feasibility equivalence, `main.tex:755-769`)**: With unit edge capacities and
`0 < α`, `α * |E| ≤ 1`, an edge subset `A ⊆ E` is MMCFS-feasible if and only if it preserves
reachability of `G`. -/
theorem isMMCFSFeasible_iff_preservesReachability_of_unit_cap (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα0 : 0 < α)
    (hunit : ∀ e : G.Edge, G.ecap e = 1)
    (hα_le : α * (Fintype.card G.Edge : K) ≤ 1)
    (A : Set G.Edge) :
    G.IsMMCFSFeasible hα0.le A ↔ G.PreservesReachability A := by
  classical
  rw [G.isMMCFSFeasible_iff_isEdgeRoutableIn hα0.le A]
  constructor
  · rintro ⟨f, hf_nn, hf_cons, _, hf_supp⟩
    rw [CapacitatedDigraph.preservesReachability_iff_edges]
    intro e
    exact G.reachableIn_of_flowConserves_pos (mul_pos hα0 (G.ecap_pos e))
      (hf_nn e) (hf_cons e) (fun a ha ↦ hf_supp a ha e)
  · intro hpres
    have hpres' : ∀ c : G.Edge, G.ReachableIn A c.1 c.2.1 :=
      G.preservesReachability_iff_edges.1 hpres
    have hex : ∀ c : G.Edge, ∃ p : ArrowWalk G.Hom c.1 c.2.1, p.IsPath ∧ ∀ a ∈ p.arrows, a ∈ A :=
      fun c ↦ G.exists_isPath_of_reachableIn A (hpres' c)
    let P : ∀ c : G.Edge, ArrowWalk G.Hom c.1 c.2.1 := fun c ↦ (hex c).choose
    have hP_path : ∀ c : G.Edge, (P c).IsPath := fun c ↦ (hex c).choose_spec.1
    have hP_mem : ∀ c : G.Edge, ∀ a ∈ (P c).arrows, a ∈ A := fun c ↦ (hex c).choose_spec.2
    let f : G.Edge → G.Edge → K := fun c ↦ G.ofAssignment (walkAssignment (P c) α)
    refine ⟨f,
      fun c a ↦ walkAssignment_nonneg (P c) hα0.le a.1 a.2.1 a.2.2,
      fun c ↦ ?_,
      fun a ↦ ?_,
      fun a ha c ↦ by
        dsimp only [f]; rw [CapacitatedDigraph.ofAssignment_apply]
        exact walkAssignment_eq_zero_of_notMem (P c) α (fun hm ↦ ha (hP_mem c a hm))⟩
    · change G.FlowConserves c.1 c.2.1 (α * G.ecap c) (f c)
      rw [hunit c, mul_one]
      exact G.flowConserves_walkAssignment (P c) α
    · rw [hunit a]
      calc ∑ c : G.Edge, f c a
          ≤ ∑ _c : G.Edge, α := Finset.sum_le_sum fun c _ ↦ by
            dsimp only [f]; rw [CapacitatedDigraph.ofAssignment_apply]
            by_cases hm : a ∈ (P c).arrows
            · rw [walkAssignment_eq_of_mem (hP_path c).nodup_arrows α hm]
            · rw [walkAssignment_eq_zero_of_notMem (P c) α hm]; exact hα0.le
        _ = (Fintype.card G.Edge : K) * α := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 := by linarith

/-- **Corollary 3 (`main.tex:755-769`)**: With unit edge capacities and `0 < α`, `α * |E| ≤ 1`,
an edge subset `A ⊆ E` is MMCFS-optimal if and only if it is a minimum equivalent digraph (MED). -/
theorem isMMCFSOptimal_iff_isMED_of_unit_cap (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] {α : K} (hα0 : 0 < α)
    (hunit : ∀ e : G.Edge, G.ecap e = 1)
    (hα_le : α * (Fintype.card G.Edge : K) ≤ 1)
    (A : Finset G.Edge) :
    G.IsMMCFSOptimal hα0.le A ↔ G.IsMED A := by
  have hiff := G.isMMCFSFeasible_iff_preservesReachability_of_unit_cap hα0 hunit hα_le
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hiff _).1 h1, fun B hB ↦ h2 B ((hiff _).2 hB)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hiff _).2 h1, fun B hB ↦ h2 B ((hiff _).1 hB)⟩

/-- **Corollary 3 (division form, `main.tex:755-769`)**: For any finite capacitated digraph with
at least one edge, unit capacities, and `0 < α ≤ 1 / |E|`, MMCFS optimality coincides with MED. -/
theorem med_iff_mmcfs_unit_cap_small_alpha (G : CapacitatedDigraph K V)
    [∀ u v, Fintype (G.Hom u v)] [Nonempty G.Edge] {α : K} (hα0 : 0 < α)
    (hunit : ∀ e : G.Edge, G.ecap e = 1)
    (hα_le : α ≤ 1 / (Fintype.card G.Edge : K))
    (A : Finset G.Edge) :
    G.IsMMCFSOptimal hα0.le A ↔ G.IsMED A := by
  have hcard_pos : (0 : K) < (Fintype.card G.Edge : K) := by
    exact_mod_cast Fintype.card_pos (α := G.Edge)
  have hmul : α * (Fintype.card G.Edge : K) ≤ 1 := (le_div_iff₀ hcard_pos).1 hα_le
  exact G.isMMCFSOptimal_iff_isMED_of_unit_cap hα0 hunit hmul A

end CapacitatedDigraph

/-! ### Encoded MMCFS Instances and Optimization / Decision Problems -/

/-- A concrete finite rational-capacity MMCFS graph instance: vertex count `numVertices` (vertices
are `Fin numVertices`) and a list of weighted directed edges `((u, v), cap)`. -/
structure MMCFSInstance where
  /-- Number of vertices `|V|`. -/
  numVertices : ℕ
  /-- Directed edges `((u, v), cap)` with integer endpoints and rational capacities. -/
  edges : List ((ℕ × ℕ) × ℚ)
  deriving DecidableEq, Repr

/-- Framed binary encoding of a list of rational-capacitated directed edges. -/
abbrev encEdgeList : List ((ℕ × ℕ) × ℚ) ↪ List Bool :=
  encList (encPair (encPair encNat encNat) encRat)

/-- Framed binary encoding of an `MMCFSInstance` as `(numVertices, edges)`. -/
@[expose] def encMMCFSInstance : MMCFSInstance ↪ List Bool where
  toFun I := encPair encNat encEdgeList (I.numVertices, I.edges)
  inj' I₁ I₂ h := by
    have h' := (encPair encNat encEdgeList).injective h
    cases I₁; cases I₂
    simp only [Prod.mk.injEq] at h'
    exact congrArg₂ MMCFSInstance.mk h'.1 h'.2

/-- Framed encoding of an MMCFS decision instance `(I, ψ)`. -/
abbrev encMMCFSDecision : MMCFSInstance × ℕ ↪ List Bool :=
  encPair encMMCFSInstance encNat

/-- An MMCFS instance paired with an explicit list of MED edge indices (for Observation 4). -/
abbrev MMCFSWithMEDInstance : Type := MMCFSInstance × List ℕ

/-- Framed encoding of an MMCFS instance paired with an explicit MED edge-index list. -/
abbrev encMMCFSWithMED : MMCFSWithMEDInstance ↪ List Bool :=
  encPair encMMCFSInstance (encList encNat)

/-- Extracting `numVertices` from an encoded `MMCFSInstance` is polynomial-time computable. -/
@[fun_prop] theorem computableInPolyTime_mmcfsNumVertices :
    ComputableInPolyTime MMCFSInstance.numVertices encMMCFSInstance encNat :=
  (ComputableInPolyTime.fst encNat encEdgeList).comp
    (ComputableInPolyTime.of_eq (f := fun I : MMCFSInstance ↦ (I.numVertices, I.edges))
      fun _ ↦ rfl)

/-- Extracting `edges` from an encoded `MMCFSInstance` is polynomial-time computable. -/
@[fun_prop] theorem computableInPolyTime_mmcfsEdges :
    ComputableInPolyTime MMCFSInstance.edges encMMCFSInstance encEdgeList :=
  (ComputableInPolyTime.snd encNat encEdgeList).comp
    (ComputableInPolyTime.of_eq (f := fun I : MMCFSInstance ↦ (I.numVertices, I.edges))
      fun _ ↦ rfl)

/-- Constructing an `MMCFSInstance` from polynomial-time components is polynomial-time. -/
@[fun_prop] theorem computableInPolyTime_mmcfsMk {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {e : γ → List ((ℕ × ℕ) × ℚ)}
    (hn : ComputableInPolyTime n enc encNat) (he : ComputableInPolyTime e enc encEdgeList) :
    ComputableInPolyTime (fun x ↦ MMCFSInstance.mk (n x) (e x)) enc encMMCFSInstance :=
  (ComputableInPolyTime.of_eq (f := fun p : ℕ × List ((ℕ × ℕ) × ℚ) ↦ MMCFSInstance.mk p.1 p.2)
    (encIn := encPair encNat encEdgeList) (encOut := encMMCFSInstance) fun _ ↦ rfl).comp
    (hn.prod he)

namespace MMCFSInstance

/-- Every listed edge has valid distinct vertex endpoints in `Fin I.numVertices` and strictly
positive rational capacity. -/
@[expose] def IsWellFormed (I : MMCFSInstance) : Prop :=
  ∀ e ∈ I.edges, e.1.1 < I.numVertices ∧ e.1.2 < I.numVertices ∧ e.1.1 ≠ e.1.2 ∧ 0 < e.2

/-- The canonical `CapacitatedDigraph ℚ (Fin I.numVertices)` represented by a well-formed
`MMCFSInstance`. -/
@[expose] def toDigraph (I : MMCFSInstance) (hI : I.IsWellFormed) :
    CapacitatedDigraph ℚ (Fin I.numVertices) where
  Hom u v := { idx : Fin I.edges.length // I.edges[idx].1.1 = u.1 ∧ I.edges[idx].1.2 = v.1 }
  loopless u := ⟨fun e ↦
    (hI _ (List.getElem_mem e.1.isLt)).2.2.1 (e.2.1.trans e.2.2.symm)⟩
  cap {_ _} e := I.edges[e.1].2
  cap_pos {_ _} e := (hI _ (List.getElem_mem e.1.isLt)).2.2.2

/-- Finiteness of the edge-hom type of `I.toDigraph hI`. -/
instance instFintypeHom (I : MMCFSInstance) (hI : I.IsWellFormed)
    (u v : Fin I.numVertices) : Fintype ((I.toDigraph hI).Hom u v) := by
  dsimp only [toDigraph]
  infer_instance

/-- Decidable equality on the edge-hom type of `I.toDigraph hI`. -/
instance instDecidableEqHom (I : MMCFSInstance) (hI : I.IsWellFormed)
    (u v : Fin I.numVertices) : DecidableEq ((I.toDigraph hI).Hom u v) := by
  dsimp only [toDigraph]
  infer_instance

/-- Canonical equivalence between the edges of `I.toDigraph hI` and `Fin I.edges.length`. -/
@[expose] def edgeEquiv (I : MMCFSInstance) (hI : I.IsWellFormed) :
    (I.toDigraph hI).Edge ≃ Fin I.edges.length where
  toFun e := e.2.2.1
  invFun idx :=
    ⟨⟨I.edges[idx].1.1, (hI _ (List.getElem_mem idx.isLt)).1⟩,
     ⟨I.edges[idx].1.2, (hI _ (List.getElem_mem idx.isLt)).2.1⟩,
     ⟨idx, rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨idx, h1, h2⟩⟩
    dsimp only at h1 h2
    subst h1; subst h2; rfl
  right_inv _ := rfl

/-- If the edge endpoint pairs `(u, v)` in `I.edges` have no duplicates, `I.toDigraph hI` is
simple. -/
theorem isSimple_toDigraph_of_nodup (I : MMCFSInstance) (hI : I.IsWellFormed)
    (hnd : (I.edges.map Prod.fst).Nodup) : (I.toDigraph hI).IsSimple := by
  intro u v
  refine ⟨fun ⟨i, hi1, hi2⟩ ⟨j, hj1, hj2⟩ ↦ Subtype.ext (Fin.ext ?_)⟩
  have hget : (I.edges.map Prod.fst)[i.1]'(by simp [i.isLt]) =
      (I.edges.map Prod.fst)[j.1]'(by simp [j.isLt]) := by
    simp only [List.getElem_map]
    exact Prod.ext (hi1.trans hj1.symm) (hi2.trans hj2.symm)
  exact (List.Nodup.getElem_inj_iff hnd).1 hget

/-- The edge subset of `I.toDigraph hI` selected by a list of edge indices `L : List ℕ`. -/
@[expose] def edgeSetOfList (I : MMCFSInstance) (hI : I.IsWellFormed) (L : List ℕ) :
    Set (I.toDigraph hI).Edge :=
  { e | (I.edgeEquiv hI e).1 ∈ L }

/-- The finite edge set of `I.toDigraph hI` selected by a list of edge indices `L : List ℕ`. -/
@[expose] def edgeFinsetOfList (I : MMCFSInstance) (hI : I.IsWellFormed) (L : List ℕ) :
    Finset (I.toDigraph hI).Edge :=
  Finset.univ.filter fun e ↦ (I.edgeEquiv hI e).1 ∈ L

theorem coe_edgeFinsetOfList (I : MMCFSInstance) (hI : I.IsWellFormed) (L : List ℕ) :
    (I.edgeFinsetOfList hI L : Set (I.toDigraph hI).Edge) = I.edgeSetOfList hI L :=
  show (I.edgeFinsetOfList hI L : Set (I.toDigraph hI).Edge) = I.edgeSetOfList hI L from by
    ext e; simp [edgeFinsetOfList, edgeSetOfList]

theorem card_edgeFinsetOfList_le (I : MMCFSInstance) (hI : I.IsWellFormed) (L : List ℕ) :
    (I.edgeFinsetOfList hI L).card ≤ L.length := by
  classical
  have hinj : Set.InjOn (fun e : (I.toDigraph hI).Edge ↦ (I.edgeEquiv hI e).1)
      (I.edgeFinsetOfList hI L : Set (I.toDigraph hI).Edge) :=
    fun _ _ _ _ h ↦ (I.edgeEquiv hI).injective (Fin.ext h)
  have hsub : (I.edgeFinsetOfList hI L).image (fun e ↦ (I.edgeEquiv hI e).1) ⊆ L.toFinset := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨e, he, rfl⟩
    exact List.mem_toFinset.2 (Finset.mem_filter.1 he).2
  calc (I.edgeFinsetOfList hI L).card
      = ((I.edgeFinsetOfList hI L).image (fun e ↦ (I.edgeEquiv hI e).1)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ L.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le L

/-- Cardinality `med(G)` of the canonical MED edge set of `I.toDigraph hI` (and `0` if not
well-formed). -/
noncomputable def medCard (I : MMCFSInstance) : ℕ := by
  classical
  exact if hI : I.IsWellFormed then (I.toDigraph hI).medFinset.card else 0

theorem medCard_eq (I : MMCFSInstance) (hI : I.IsWellFormed) :
    I.medCard = (I.toDigraph hI).medFinset.card := by
  classical
  change (if h : I.IsWellFormed then (I.toDigraph h).medFinset.card else 0) = _
  simp [hI]

/-- Minimum excess `μ(I) = min_{A feasible} (|A| - med(G))` over feasible MMCFS solutions on
`I.toDigraph hI` (defined as `0` if `I` is not well-formed or admits no feasible solution). -/
noncomputable def optExcess (I : MMCFSInstance) (α : ℚ) (hα0 : 0 ≤ α) : ℕ := by
  classical
  exact if h : ∃ hI : I.IsWellFormed,
      ∃ A : Finset (I.toDigraph hI).Edge,
        (I.toDigraph hI).IsMMCFSFeasible hα0 (A : Set (I.toDigraph hI).Edge) then
    have hI : I.IsWellFormed := h.choose
    Nat.find (⟨(Finset.univ : Finset (I.toDigraph hI).Edge).card,
      h.choose_spec.choose, h.choose_spec.choose_spec,
      (Nat.sub_le _ _).trans (Finset.card_le_univ _)⟩ :
      ∃ k : ℕ, ∃ A : Finset (I.toDigraph hI).Edge,
        (I.toDigraph hI).IsMMCFSFeasible hα0 (A : Set (I.toDigraph hI).Edge) ∧
          A.card - (I.toDigraph hI).medFinset.card ≤ k)
  else 0

theorem isMMCFSFeasible_univ (I : MMCFSInstance) (hI : I.IsWellFormed) {α : ℚ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (I.toDigraph hI).IsMMCFSFeasible hα0 (Finset.univ : Finset (I.toDigraph hI).Edge) := by
  rw [Finset.coe_univ, (I.toDigraph hI).isMMCFSFeasible_iff_isEdgeRoutableIn hα0 Set.univ]
  refine ⟨fun c ↦ CapacitatedDigraph.singleEdgeFlow c (α * (I.toDigraph hI).ecap c),
    fun c e ↦ CapacitatedDigraph.singleEdgeFlow_nonneg
      (mul_nonneg hα0 ((I.toDigraph hI).ecap_pos c).le) e,
    fun c ↦ (I.toDigraph hI).flowConserves_singleEdgeFlow c _,
    fun e ↦ ?_,
    fun _ h _ ↦ absurd (Set.mem_univ _) h⟩
  · rw [CapacitatedDigraph.sum_singleEdgeFlow]
    exact mul_le_of_le_one_left ((I.toDigraph hI).ecap_pos e).le hα1

theorem optExcess_le (I : MMCFSInstance) (hI : I.IsWellFormed) {α : ℚ} (hα0 : 0 ≤ α)
    {A : Finset (I.toDigraph hI).Edge}
    (hA : (I.toDigraph hI).IsMMCFSFeasible hα0 (A : Set (I.toDigraph hI).Edge)) :
    I.optExcess α hα0 ≤ A.card - (I.toDigraph hI).medFinset.card := by
  classical
  have hex : ∃ hI : I.IsWellFormed,
      ∃ A : Finset (I.toDigraph hI).Edge,
        (I.toDigraph hI).IsMMCFSFeasible hα0 (A : Set (I.toDigraph hI).Edge) := ⟨hI, A, hA⟩
  simp only [optExcess, hex, ↓reduceDIte]
  exact Nat.find_min' _ ⟨A, hA, le_rfl⟩

theorem exists_optExcess (I : MMCFSInstance) (hI : I.IsWellFormed) {α : ℚ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : Finset (I.toDigraph hI).Edge,
      (I.toDigraph hI).IsMMCFSFeasible hα0 (A : Set (I.toDigraph hI).Edge) ∧
        A.card - (I.toDigraph hI).medFinset.card = I.optExcess α hα0 := by
  classical
  have hex : ∃ hI : I.IsWellFormed,
      ∃ A : Finset (I.toDigraph hI).Edge,
        (I.toDigraph hI).IsMMCFSFeasible hα0 (A : Set (I.toDigraph hI).Edge) :=
    ⟨hI, Finset.univ, I.isMMCFSFeasible_univ hI hα0 hα1⟩
  simp only [optExcess, hex, ↓reduceDIte]
  generalize_proofs hspec
  obtain ⟨A, hA, hle⟩ := Nat.find_spec hspec
  exact ⟨A, hA, le_antisymm hle (Nat.find_min' hspec ⟨A, hA, le_rfl⟩)⟩

end MMCFSInstance

/-- **Decision variant of MMCFS on simple DAGs of maximum path length `3`** (for fixed `α`):
`(I, ψ)` is a yes-instance iff `I` represents a simple DAG with longest path length `≤ 3`
admitting a feasible MMCFS solution of cardinality at most `ψ`. -/
@[expose] def MMCFSDAG3Decision (α : ℚ) (hα0 : 0 ≤ α) : Set (MMCFSInstance × ℕ) :=
  { p | ∃ (hI : p.1.IsWellFormed),
      (p.1.toDigraph hI).IsSimple ∧
      (p.1.toDigraph hI).IsDAGOfMaxPathLen 3 ∧
      ∃ A : Finset (p.1.toDigraph hI).Edge,
        (p.1.toDigraph hI).IsMMCFSFeasible hα0 (A : Set (p.1.toDigraph hI).Edge) ∧
        A.card ≤ p.2 }

/-- **Excess-over-MED minimization problem `μ(I)` on DAGs of maximum path length `3`**
(Observation 4, `main.tex:915-946`): given `(I, med)` where `I` is a simple DAG with longest path
length `≤ 3` and `med` is an explicit list of its unique MED edge indices, minimize
`μ(I, A) = |A| - med(G)` over feasible MMCFS solutions `A`. -/
@[expose] noncomputable def minExcessMMCFS (α : ℚ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    MinOptProblem MMCFSWithMEDInstance (List ℕ) where
  IsValid p :=
    ∃ hI : p.1.IsWellFormed,
      (p.1.toDigraph hI).IsSimple ∧
      (p.1.toDigraph hI).IsDAGOfMaxPathLen 3 ∧
      (∀ idx ∈ p.2, idx < p.1.edges.length) ∧
      p.2.Nodup ∧
      p.1.edgeSetOfList hI p.2 = ((p.1.toDigraph hI).medFinset : Set (p.1.toDigraph hI).Edge)
  Feasible p L :=
    ∃ hI : p.1.IsWellFormed,
      (∀ idx ∈ L, idx < p.1.edges.length) ∧
      (p.1.toDigraph hI).IsMMCFSFeasible hα0.le (p.1.edgeSetOfList hI L)
  cost p L := (L.length : ℝ) - (p.1.medCard : ℝ)
  opt p := (p.1.optExcess α hα0.le : ℝ)
  opt_le p L hp hL := by
    rcases hp with ⟨hI, hsimp, hdag, _, _, _⟩
    rcases hL with ⟨_, _, hfeas⟩
    let A := p.1.edgeFinsetOfList hI L
    have hA_feas : (p.1.toDigraph hI).IsMMCFSFeasible hα0.le (A : Set (p.1.toDigraph hI).Edge) := by
      rwa [MMCFSInstance.coe_edgeFinsetOfList]
    have hmed_sub : (p.1.toDigraph hI).medFinset ⊆ A :=
      med_subset_of_isMMCFSFeasible (p.1.toDigraph hI) hsimp hdag.1 hα0
        (((p.1.toDigraph hI).isMED_iff_eq_medFinset hsimp hdag.1 _).2 rfl) hA_feas
    have hmed_le_A : (p.1.toDigraph hI).medFinset.card ≤ A.card := Finset.card_le_card hmed_sub
    have hA_le_L : A.card ≤ L.length := p.1.card_edgeFinsetOfList_le hI L
    have hopt_le : p.1.optExcess α hα0.le ≤ L.length - (p.1.toDigraph hI).medFinset.card :=
      (p.1.optExcess_le hI hα0.le hA_feas).trans (Nat.sub_le_sub_right hA_le_L _)
    rw [p.1.medCard_eq hI]
    have hnat_cast : ((L.length - (p.1.toDigraph hI).medFinset.card : ℕ) : ℝ) =
        (L.length : ℝ) - ((p.1.toDigraph hI).medFinset.card : ℝ) :=
      Nat.cast_sub (hmed_le_A.trans hA_le_L)
    rw [← hnat_cast]
    exact_mod_cast hopt_le
  exists_opt p hp := by
    rcases hp with ⟨hI, hsimp, hdag, _, _, _⟩
    obtain ⟨A, hA_feas, hA_eq⟩ := p.1.exists_optExcess hI hα0.le hα1
    have hmed_sub : (p.1.toDigraph hI).medFinset ⊆ A :=
      med_subset_of_isMMCFSFeasible (p.1.toDigraph hI) hsimp hdag.1 hα0
        (((p.1.toDigraph hI).isMED_iff_eq_medFinset hsimp hdag.1 _).2 rfl) hA_feas
    have hmed_le : (p.1.toDigraph hI).medFinset.card ≤ A.card := Finset.card_le_card hmed_sub
    let L : List ℕ := (A.image fun e ↦ (p.1.edgeEquiv hI e).1).toList
    have hL_len : L.length = A.card := by
      rw [Finset.length_toList, Finset.card_image_of_injective _ (fun _ _ h ↦
        (p.1.edgeEquiv hI).injective (Fin.ext h))]
    have hL_set : p.1.edgeSetOfList hI L = (A : Set (p.1.toDigraph hI).Edge) := by
      ext e
      simp only [MMCFSInstance.edgeSetOfList, Set.mem_ofPred_eq, L, Finset.mem_toList,
        Finset.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨e', he', heq⟩ ↦ (p.1.edgeEquiv hI).injective (Fin.ext heq) ▸ he',
        fun he ↦ ⟨e, he, rfl⟩⟩
    refine ⟨L, ⟨hI, fun idx hidx ↦ ?_, hL_set ▸ hA_feas⟩, ?_⟩
    · simp only [L, Finset.mem_toList, Finset.mem_image] at hidx
      rcases hidx with ⟨e, -, rfl⟩
      exact (p.1.edgeEquiv hI e).isLt
    · rw [p.1.medCard_eq hI, hL_len, ← hA_eq, Nat.cast_sub hmed_le]

theorem minExcessMMCFS_cost (α : ℚ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (p : MMCFSWithMEDInstance) (L : List ℕ) :
    (minExcessMMCFS α hα0 hα1).cost p L = (L.length : ℝ) - (p.1.medCard : ℝ) := rfl

theorem minExcessMMCFS_opt (α : ℚ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (p : MMCFSWithMEDInstance) :
    (minExcessMMCFS α hα0 hα1).opt p = (p.1.optExcess α hα0.le : ℝ) := rfl

/-- Gap promise problem for `μ(I)` on DAG-3 MMCFS instances with instance-dependent ratio `r`. -/
@[expose] noncomputable def GapExcessMMCFSFn (α : ℚ) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (r : MMCFSWithMEDInstance → ℝ) : PromiseProblem (MMCFSWithMEDInstance × ℕ) :=
  (PromiseProblem.gapMin (fun p ↦ (p.1.1.optExcess α hα0.le : ℝ)) (fun p ↦ (p.2 : ℝ))
    (fun p ↦ r p.1 * p.2)).restrict { p | (minExcessMMCFS α hα0 hα1).IsValid p.1 }

/-- Constant-factor gap promise problem for `μ(I)` on DAG-3 MMCFS instances. -/
@[expose] noncomputable def GapExcessMMCFS (α : ℚ) (hα0 : 0 < α) (hα1 : α ≤ 1) (c : ℝ) :
    PromiseProblem (MMCFSWithMEDInstance × ℕ) :=
  GapExcessMMCFSFn α hα0 hα1 (fun _ ↦ c)

/-! ### Set Cover → DAG-3 MMCFS Reduction Construction -/

/-- Set-edge capacity `(1 - α) / α` in the Theorem 3 reduction (`main.tex:809`). -/
@[expose] def scCapSet (α : ℚ) : ℚ := (1 - α) / α

/-- Item-edge capacity `ε = (1 - α) / (2 * (n + 1))` in the Theorem 3 reduction
(`main.tex:810-811`), ensuring `2 * n * (α * ε) ≤ 1 - α` for every `α ∈ (0, 1)` and `n : ℕ`. -/
@[expose] def scCapItem (α : ℚ) (n : ℕ) : ℚ := (1 - α) / (2 * ((n : ℚ) + 1))

theorem scCapSet_eq (α : ℚ) : scCapSet α = (1 - α) / α := rfl
theorem scCapItem_eq (α : ℚ) (n : ℕ) : scCapItem α n = (1 - α) / (2 * ((n : ℚ) + 1)) := rfl

/-- Sink vertex index `t = 0`. -/
@[expose] def scSink : ℕ := 0

/-- Set vertex index `v_S` for set `j < m`. -/
@[expose] def scSetV (j : ℕ) : ℕ := 1 + j

/-- Auxiliary MED midpoint vertex `z_S` for set `j < m`. -/
@[expose] def scSetZ (m j : ℕ) : ℕ := 1 + m + j

/-- First item vertex `v_u` for ground index `i < n`. -/
@[expose] def scItemV (m i : ℕ) : ℕ := 1 + 2 * m + 2 * i

/-- Second item vertex `v'_u` for ground index `i < n`. -/
@[expose] def scItemV' (m i : ℕ) : ℕ := 1 + 2 * m + 2 * i + 1

theorem scSink_eq : scSink = 0 := rfl
theorem scSetV_eq (j : ℕ) : scSetV j = 1 + j := rfl
theorem scSetZ_eq (m j : ℕ) : scSetZ m j = 1 + m + j := rfl
theorem scItemV_eq (m i : ℕ) : scItemV m i = 1 + 2 * m + 2 * i := rfl
theorem scItemV'_eq (m i : ℕ) : scItemV' m i = 1 + 2 * m + 2 * i + 1 := rfl

/-- Set edges `E_S = { (v_S, t) | S ∈ 𝒮 }` placed at indices `0 .. |𝒮| - 1`. -/
@[expose] def scEdgesSet (α : ℚ) (S : SetSystem) : List ((ℕ × ℕ) × ℚ) :=
  (List.range S.sets.length).map fun j ↦ ((scSetV j, scSink), scCapSet α)

/-- Item edges `E_U = { (v_u, t), (v'_u, t) | u ∈ U }` placed right after `E_S`. -/
@[expose] def scEdgesItem (α : ℚ) (S : SetSystem) : List ((ℕ × ℕ) × ℚ) :=
  (List.range S.ground.length).flatMap fun i ↦
    [((scItemV S.sets.length i, scSink), scCapItem α S.ground.length),
     ((scItemV' S.sets.length i, scSink), scCapItem α S.ground.length)]

/-- Set-side MED edges `{ (v_S, z_S), (z_S, t) | S ∈ 𝒮 }`. -/
@[expose] def scEdgesMedSet (S : SetSystem) : List ((ℕ × ℕ) × ℚ) :=
  (List.range S.sets.length).flatMap fun j ↦
    [((scSetV j, scSetZ S.sets.length j), (1 : ℚ)),
     ((scSetZ S.sets.length j, scSink), (1 : ℚ))]

/-- Incidence MED edges `{ (v_u, v_S), (v'_u, v_S) | u ∈ S }`. -/
@[expose] def scEdgesMedInc (S : SetSystem) : List ((ℕ × ℕ) × ℚ) :=
  (List.range S.ground.length).flatMap fun i ↦
    (List.range S.sets.length).flatMap fun j ↦
      if decide (S.ground.getD i 0 ∈ S.sets.getD j []) then
        [((scItemV S.sets.length i, scSetV j), (1 : ℚ)),
         ((scItemV' S.sets.length i, scSetV j), (1 : ℚ))]
      else []

/-- All MED edges `E_1 = scEdgesMedSet S ++ scEdgesMedInc S`. -/
@[expose] def scEdgesMed (S : SetSystem) : List ((ℕ × ℕ) × ℚ) :=
  scEdgesMedSet S ++ scEdgesMedInc S

/-- **Set Cover → DAG-3 MMCFS graph reduction** (`main.tex:798-813`). -/
@[expose] def scToMMCFSInstance (α : ℚ) (S : SetSystem) : MMCFSInstance :=
  ⟨2 * S.ground.length + 2 * S.sets.length + 1,
   scEdgesSet α S ++ scEdgesItem α S ++ scEdgesMed S⟩

/-- Explicit index list of `E_1` in `scToMMCFSInstance α S`. -/
@[expose] def scMedIndices (S : SetSystem) : List ℕ :=
  (List.range (scEdgesMed S).length).map fun k ↦ S.sets.length + 2 * S.ground.length + k

/-- **Set Cover → `(MMCFSInstance, MED)` reduction** for Observation 4. -/
@[expose] def scToMMCFSWithMED (α : ℚ) (S : SetSystem) : MMCFSWithMEDInstance :=
  (scToMMCFSInstance α S, scMedIndices S)

/-- Fixed 2-vertex 1-edge DAG-3 no-instance `(G_no, 0)` used for uncoverable Set Cover inputs. -/
@[expose] def scNoInstance : MMCFSInstance × ℕ :=
  (⟨2, [((0, 1), (1 : ℚ))]⟩, 0)

/-- **Set Cover → DAG-3 MMCFS decision reduction** (`main.tex:790-814`): coverable instances map
to `(scToMMCFSInstance α S, |E_1| + φ)`, while uncoverable instances map to `scNoInstance`. -/
@[expose] def scToMMCFSDecision (α : ℚ) (p : SetSystem × ℕ) : MMCFSInstance × ℕ :=
  if p.1.coverableBool then
    (scToMMCFSInstance α p.1, (scEdgesMed p.1).length + p.2)
  else
    scNoInstance

theorem scToMMCFSInstance_edges (α : ℚ) (S : SetSystem) :
    (scToMMCFSInstance α S).edges = scEdgesSet α S ++ scEdgesItem α S ++ scEdgesMed S := rfl

theorem scToMMCFSWithMED_fst (α : ℚ) (S : SetSystem) :
    (scToMMCFSWithMED α S).1 = scToMMCFSInstance α S := rfl

theorem scEdgesSet_getElem (α : ℚ) (S : SetSystem) {idx : ℕ}
    (h : idx < (scEdgesSet α S).length) :
    (scEdgesSet α S)[idx]'h = ((scSetV idx, scSink), scCapSet α) := by
  simp [scEdgesSet]

theorem mem_scEdgesItem_iff {α : ℚ} {S : SetSystem} {e : (ℕ × ℕ) × ℚ} :
    e ∈ scEdgesItem α S ↔
      ∃ i < S.ground.length,
        e = ((scItemV S.sets.length i, scSink), scCapItem α S.ground.length) ∨
        e = ((scItemV' S.sets.length i, scSink), scCapItem α S.ground.length) := by
  simp only [scEdgesItem, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]

theorem cap_eq_one_of_mem_scEdgesMed {S : SetSystem} {e : (ℕ × ℕ) × ℚ}
    (h : e ∈ scEdgesMed S) : e.2 = 1 := by
  simp only [scEdgesMed, scEdgesMedSet, scEdgesMedInc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ⟨j, _, heq | heq⟩ | ⟨i, _, j, _, heq⟩
  · exact congrArg Prod.snd heq
  · exact congrArg Prod.snd heq
  · split_ifs at heq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at heq
      rcases heq with heq | heq <;> exact congrArg Prod.snd heq
    · simp at heq

theorem scNoInstance_edges_length : scNoInstance.1.edges.length = 1 := rfl

theorem scToMMCFSDecision_of_coverable (α : ℚ) {S : SetSystem} (k : ℕ) (h : S.Coverable) :
    scToMMCFSDecision α (S, k) = (scToMMCFSInstance α S, (scEdgesMed S).length + k) := by
  simp [scToMMCFSDecision, (SetSystem.coverableBool_eq_true_iff S).2 h]

theorem scToMMCFSDecision_of_not_coverable (α : ℚ) {S : SetSystem} (k : ℕ)
    (h : ¬ S.Coverable) : scToMMCFSDecision α (S, k) = scNoInstance := by
  have hb : S.coverableBool = false := by
    rcases h' : S.coverableBool with _ | _
    · rfl
    · exact absurd ((SetSystem.coverableBool_eq_true_iff S).1 h') h
  simp [scToMMCFSDecision, hb]

/-- **Linear-time solution lifter** (`main.tex:926-927`): given an MMCFS edge-index list `L`, keep
all selected set edges `idx < |𝒮|` and greedily add one covering set for each still-uncovered
ground index. -/
@[expose] def scLiftSol (S : SetSystem) (L : List ℕ) : List ℕ :=
  let I0 : List ℕ := L.filter fun idx ↦ decide (idx < S.sets.length)
  let I1 : List ℕ := (List.range S.ground.length).flatMap fun i ↦
    let u := S.ground.getD i 0
    if I0.any fun j ↦ decide (u ∈ S.sets.getD j []) then []
    else
      let opt := (List.range S.sets.length).find? fun j ↦ decide (u ∈ S.sets.getD j [])
      if opt.isSome then [opt.getD 0] else []
  I0 ++ I1

/-! ### Polynomial-Time Computability Certificates -/

@[fun_prop] theorem computableInPolyTime_scCapItem (α : ℚ) :
    ComputableInPolyTime (fun S : SetSystem ↦ scCapItem α S.ground.length)
      encSetSystem encRat := by
  unfold scCapItem
  have hlen : ComputableInPolyTime (fun S : SetSystem ↦ S.ground.length) encSetSystem encNat :=
    length_list_binary' (by fun_prop)
  have hq : ComputableInPolyTime (fun S : SetSystem ↦ (S.ground.length : ℚ)) encSetSystem encRat :=
    rat_natCast.comp hlen
  exact rat_div' (const (1 - α)) (rat_mul' (const (2 : ℚ)) (rat_add' hq (const (1 : ℚ))))

@[fun_prop] theorem computableInPolyTime_scEdgesSet (α : ℚ) :
    ComputableInPolyTime (scEdgesSet α) encSetSystem encEdgeList := by
  unfold scEdgesSet scSetV scSink
  refine mapWithInput (encA := encUnary) (range.comp (length_list _ |>.comp (by fun_prop))) ?_
  have hj : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ 1 + p.2)
      (encPair encSetSystem encUnary) encNat :=
    unary_to_binary.comp (unary_add' (const 1) (snd _ _))
  exact (hj.prod (const 0)).prod (const (scCapSet α))

@[fun_prop] theorem computableInPolyTime_scEdgesItem (α : ℚ) :
    ComputableInPolyTime (scEdgesItem α) encSetSystem encEdgeList := by
  unfold scEdgesItem scItemV scItemV' scSink
  refine flatMapWithInput (encA := encUnary) (range.comp (length_list _ |>.comp (by fun_prop))) ?_
  have hm : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length)
      (encPair encSetSystem encUnary) encNat :=
    length_list_binary' (computableInPolyTime_setSystemSets.comp (fst _ _))
  have hi : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2)
      (encPair encSetSystem encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  have hv1 : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ 1 + 2 * p.1.sets.length + 2 * p.2)
      (encPair encSetSystem encUnary) encNat :=
    binary_add' (binary_add' (const 1) (binary_mul' (const 2) hm)) (binary_mul' (const 2) hi)
  have hv2 : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ 1 + 2 * p.1.sets.length + 2 * p.2 + 1)
      (encPair encSetSystem encUnary) encNat :=
    binary_add' hv1 (const 1)
  have hc : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ scCapItem α p.1.ground.length)
      (encPair encSetSystem encUnary) encRat :=
    (computableInPolyTime_scCapItem α).comp (fst _ _)
  have he1 := (hv1.prod (const (encOut := encNat) 0)).prod hc
  have he2 := (hv2.prod (const (encOut := encNat) 0)).prod hc
  exact he1.cons' (he2.cons' (const (encOut := encEdgeList) []))

@[fun_prop] theorem computableInPolyTime_scEdgesMedSet :
    ComputableInPolyTime scEdgesMedSet encSetSystem encEdgeList := by
  unfold scEdgesMedSet scSetV scSetZ scSink
  refine flatMapWithInput (encA := encUnary) (range.comp (length_list _ |>.comp (by fun_prop))) ?_
  have hm : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length)
      (encPair encSetSystem encUnary) encNat :=
    length_list_binary' (computableInPolyTime_setSystemSets.comp (fst _ _))
  have hj : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2)
      (encPair encSetSystem encUnary) encNat :=
    unary_to_binary.comp (snd _ _)
  have hv : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ 1 + p.2)
      (encPair encSetSystem encUnary) encNat := binary_add' (const 1) hj
  have hz : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ 1 + p.1.sets.length + p.2)
      (encPair encSetSystem encUnary) encNat := binary_add' (binary_add' (const 1) hm) hj
  have he1 := (hv.prod hz).prod (const (encOut := encRat) (1 : ℚ))
  have he2 := (hz.prod (const (encOut := encNat) 0)).prod (const (encOut := encRat) (1 : ℚ))
  exact he1.cons' (he2.cons' (const (encOut := encEdgeList) []))

@[fun_prop] theorem computableInPolyTime_scEdgesMedInc :
    ComputableInPolyTime scEdgesMedInc encSetSystem encEdgeList := by
  unfold scEdgesMedInc scItemV scItemV' scSetV
  refine flatMapWithInput (encA := encUnary) (range.comp (length_list _ |>.comp (by fun_prop))) ?_
  refine flatMapWithInput (encA := encUnary)
    (range.comp (length_list _ |>.comp (computableInPolyTime_setSystemSets.comp (fst _ _)))) ?_
  let encQ := encPair (encPair encSetSystem encUnary) encUnary
  have hS : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.1.1) encQ encSetSystem :=
    (fst _ _).comp (fst _ _)
  have hiU : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.1.2) encQ encUnary :=
    (snd _ _).comp (fst _ _)
  have hjU : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.2) encQ encUnary := snd _ _
  have hu : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.1.1.ground.getD q.1.2 0)
      encQ encNat :=
    listGetDWithInput (computableInPolyTime_setSystemGround.comp hS) hiU 0
  have hset : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.1.1.sets.getD q.2 [])
      encQ (encList encNat) :=
    listGetDWithInput (computableInPolyTime_setSystemSets.comp hS) hjU []
  have hcond : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × ℕ ↦ decide (q.1.1.ground.getD q.1.2 0 ∈ q.1.1.sets.getD q.2 []))
      encQ encBool := decide_mem hset hu
  have hm : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.1.1.sets.length) encQ encNat :=
    length_list_binary' (computableInPolyTime_setSystemSets.comp hS)
  have hiB : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.1.2) encQ encNat :=
    unary_to_binary.comp hiU
  have hjB : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ ↦ q.2) encQ encNat :=
    unary_to_binary.comp hjU
  have hv1 := binary_add' (binary_add' (const 1) (binary_mul' (const 2) hm))
    (binary_mul' (const 2) hiB)
  have hv2 := binary_add' hv1 (const 1)
  have hvs := binary_add' (const 1) hjB
  have he1 := (hv1.prod hvs).prod (const (encOut := encRat) (1 : ℚ))
  have he2 := (hv2.prod hvs).prod (const (encOut := encRat) (1 : ℚ))
  exact hcond.ite' (he1.cons' (he2.cons' (const (encOut := encEdgeList) [])))
    (const (encOut := encEdgeList) [])

@[fun_prop] theorem computableInPolyTime_scEdgesMed :
    ComputableInPolyTime scEdgesMed encSetSystem encEdgeList :=
  (listAppend _).comp (computableInPolyTime_scEdgesMedSet.prod computableInPolyTime_scEdgesMedInc)

@[fun_prop] theorem computableInPolyTime_scToMMCFSInstance (α : ℚ) :
    ComputableInPolyTime (scToMMCFSInstance α) encSetSystem encMMCFSInstance := by
  unfold scToMMCFSInstance
  have hn : ComputableInPolyTime (fun S : SetSystem ↦ S.ground.length) encSetSystem encNat :=
    length_list_binary' computableInPolyTime_setSystemGround
  have hm : ComputableInPolyTime (fun S : SetSystem ↦ S.sets.length) encSetSystem encNat :=
    length_list_binary' computableInPolyTime_setSystemSets
  have hV := binary_add' (binary_add' (binary_mul' (const 2) hn) (binary_mul' (const 2) hm))
    (const 1)
  have hE := (listAppend _).comp
    (((listAppend _).comp ((computableInPolyTime_scEdgesSet α).prod
      (computableInPolyTime_scEdgesItem α))).prod computableInPolyTime_scEdgesMed)
  exact computableInPolyTime_mmcfsMk hV hE

@[fun_prop] theorem computableInPolyTime_scMedIndices :
    ComputableInPolyTime scMedIndices encSetSystem (encList encNat) := by
  unfold scMedIndices
  refine mapWithInput (encA := encUnary)
    (range.comp ((length_list _).comp computableInPolyTime_scEdgesMed)) ?_
  have hm : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.sets.length)
      (encPair encSetSystem encUnary) encNat :=
    length_list_binary' (computableInPolyTime_setSystemSets.comp (fst _ _))
  have hn : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.ground.length)
      (encPair encSetSystem encUnary) encNat :=
    length_list_binary' (computableInPolyTime_setSystemGround.comp (fst _ _))
  have hk : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.2)
      (encPair encSetSystem encUnary) encNat := unary_to_binary.comp (snd _ _)
  exact binary_add' (binary_add' hm (binary_mul' (const 2) hn)) hk

@[fun_prop] theorem computableInPolyTime_scToMMCFSWithMED (α : ℚ) :
    ComputableInPolyTime (scToMMCFSWithMED α) encSetSystem encMMCFSWithMED :=
  (computableInPolyTime_scToMMCFSInstance α).prod computableInPolyTime_scMedIndices

@[fun_prop] theorem computableInPolyTime_scToMMCFSDecision (α : ℚ) :
    ComputableInPolyTime (scToMMCFSDecision α) encSetCover encMMCFSDecision := by
  unfold scToMMCFSDecision
  have hcond : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ p.1.coverableBool)
      encSetCover encBool :=
    SetSystem.computableInPolyTime_coverableBool.comp (fst _ _)
  have hinst : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ scToMMCFSInstance α p.1)
      encSetCover encMMCFSInstance :=
    (computableInPolyTime_scToMMCFSInstance α).comp (fst _ _)
  have hmedLen : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ (scEdgesMed p.1).length)
      encSetCover encNat :=
    length_list_binary' (computableInPolyTime_scEdgesMed.comp (fst _ _))
  have hpsi : ComputableInPolyTime (fun p : SetSystem × ℕ ↦ (scEdgesMed p.1).length + p.2)
      encSetCover encNat := binary_add' hmedLen (snd _ _)
  exact hcond.ite' (hinst.prod hpsi) (const scNoInstance)

@[fun_prop] theorem computableInPolyTime_scLiftSol :
    ComputableInPolyTime (fun p : SetSystem × List ℕ ↦ scLiftSol p.1 p.2)
      (encPair encSetSystem (encList encNat)) (encList encNat) := by
  let encP := encPair encSetSystem (encList encNat)
  have hI0 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ ↦ p.2.filter fun idx ↦ decide (idx < p.1.sets.length))
      encP (encList encNat) :=
    filterWithInput (snd _ _)
      (binary_lt' (snd _ _)
        (length_list_binary' (computableInPolyTime_setSystemSets.comp
          ((fst _ _).comp (fst _ _)))))
  let encQ := encPair encP encUnary
  have hI1 : ComputableInPolyTime
      (fun p : SetSystem × List ℕ ↦
        (List.range p.1.ground.length).flatMap fun i ↦
          let I0 := p.2.filter fun idx ↦ decide (idx < p.1.sets.length)
          let u := p.1.ground.getD i 0
          if I0.any fun j ↦ decide (u ∈ p.1.sets.getD j []) then []
          else
            let opt := (List.range p.1.sets.length).find? fun j ↦ decide (u ∈ p.1.sets.getD j [])
            if opt.isSome then [opt.getD 0] else [])
      encP (encList encNat) := by
    refine flatMapWithInput (encA := encUnary)
      (range.comp ((length_list _).comp (computableInPolyTime_setSystemGround.comp (fst _ _)))) ?_
    have hS : ComputableInPolyTime (fun q : (SetSystem × List ℕ) × ℕ ↦ q.1.1)
        encQ encSetSystem := (fst _ _).comp (fst _ _)
    have hI0q : ComputableInPolyTime
        (fun q : (SetSystem × List ℕ) × ℕ ↦
          q.1.2.filter fun idx ↦ decide (idx < q.1.1.sets.length))
        encQ (encList encNat) := hI0.comp (fst _ _)
    have hu : ComputableInPolyTime
        (fun q : (SetSystem × List ℕ) × ℕ ↦ q.1.1.ground.getD q.2 0) encQ encNat :=
      listGetDWithInput (computableInPolyTime_setSystemGround.comp hS) (snd _ _) 0
    have hany : ComputableInPolyTime
        (fun q : (SetSystem × List ℕ) × ℕ ↦
          (q.1.2.filter fun idx ↦ decide (idx < q.1.1.sets.length)).any fun j ↦
            decide (q.1.1.ground.getD q.2 0 ∈ q.1.1.sets.getD j []))
        encQ encBool :=
      anyWithInput hI0q
        (decide_mem
          (listGetD_binary [] (computableInPolyTime_setSystemSets.comp (hS.comp (fst _ _)))
            (snd _ _))
          (hu.comp (fst _ _)))
    have hopt : ComputableInPolyTime
        (fun q : (SetSystem × List ℕ) × ℕ ↦
          (List.range q.1.1.sets.length).find? fun j ↦
            decide (q.1.1.ground.getD q.2 0 ∈ q.1.1.sets.getD j []))
        encQ (encOption encUnary) :=
      findWithInput (encA := encUnary)
        (range.comp ((length_list _).comp (computableInPolyTime_setSystemSets.comp hS)))
        (decide_mem
          (listGetDWithInput (computableInPolyTime_setSystemSets.comp (hS.comp (fst _ _)))
            (snd _ _) [])
          (hu.comp (fst _ _)))
    have hsing : ComputableInPolyTime
        (fun q : (SetSystem × List ℕ) × ℕ ↦
          let opt := (List.range q.1.1.sets.length).find? fun j ↦
            decide (q.1.1.ground.getD q.2 0 ∈ q.1.1.sets.getD j [])
          if opt.isSome then [opt.getD 0] else [])
        encQ (encList encNat) :=
      (optionIsSome hopt).ite'
        ((unary_to_binary.comp
          (optionGetDWithInput hopt (const (encOut := encUnary) 0))).cons'
          (const (encOut := encList encNat) []))
        (const (encOut := encList encNat) [])
    exact hany.ite' (const (encOut := encList encNat) []) hsing
  exact (listAppend encNat).comp (hI0.prod hI1)

/-! ### Structural Graph Properties of `scToMMCFSInstance` -/

theorem scCapSet_pos {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) : 0 < scCapSet α :=
  div_pos (sub_pos.2 hα1) hα0

theorem scCapItem_pos {α : ℚ} (hα1 : α < 1) (n : ℕ) : 0 < scCapItem α n :=
  div_pos (sub_pos.2 hα1) (by positivity)

/-- Layer function `{0, 1, 2, 3}` on vertices of `scToMMCFSInstance α S`:
`t ↦ 3`, `z_S ↦ 2`, `v_S ↦ 1`, `v_u, v'_u ↦ 0`. -/
@[expose] def scLayer (m v : ℕ) : ℕ :=
  if v = 0 then 3
  else if v ≤ m then 1
  else if v ≤ 2 * m then 2
  else 0

theorem scLayer_le_three (m v : ℕ) : scLayer m v ≤ 3 := by
  dsimp only [scLayer]; split_ifs <;> omega

theorem scLayer_sink (m : ℕ) : scLayer m scSink = 3 := by
  simp [scLayer, scSink]

theorem scLayer_setV {m j : ℕ} (hj : j < m) : scLayer m (scSetV j) = 1 := by
  dsimp only [scLayer, scSetV]; split_ifs <;> omega

theorem scLayer_setZ {m j : ℕ} (hj : j < m) : scLayer m (scSetZ m j) = 2 := by
  dsimp only [scLayer, scSetZ]; split_ifs <;> omega

theorem scLayer_itemV (m i : ℕ) : scLayer m (scItemV m i) = 0 := by
  dsimp only [scLayer, scItemV]; split_ifs <;> omega

theorem scLayer_itemV' (m i : ℕ) : scLayer m (scItemV' m i) = 0 := by
  dsimp only [scLayer, scItemV']; split_ifs <;> omega

theorem scEdgesSet_length (α : ℚ) (S : SetSystem) :
    (scEdgesSet α S).length = S.sets.length := by
  simp [scEdgesSet]

private theorem list_sum_map_le_const {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    rw [Nat.mul_succ]; omega

theorem scEdgesItem_length (α : ℚ) (S : SetSystem) :
    (scEdgesItem α S).length = 2 * S.ground.length := by
  simp [scEdgesItem, List.length_flatMap, mul_comm]

theorem scToMMCFSInstance_edges_length (α : ℚ) (S : SetSystem) :
    (scToMMCFSInstance α S).edges.length =
      S.sets.length + 2 * S.ground.length + (scEdgesMed S).length := by
  simp only [scToMMCFSInstance, List.length_append, scEdgesSet_length, scEdgesItem_length]

theorem scEdgesMedSet_length (S : SetSystem) :
    (scEdgesMedSet S).length = 2 * S.sets.length := by
  simp [scEdgesMedSet, List.length_flatMap, mul_comm]

theorem scEdgesMedInc_length_le (S : SetSystem) :
    (scEdgesMedInc S).length ≤ 2 * S.sets.length * S.ground.length := by
  have hinner : ∀ i : ℕ,
      ((List.range S.sets.length).flatMap fun j ↦
        if decide (S.ground.getD i 0 ∈ S.sets.getD j []) then
          [((scItemV S.sets.length i, scSetV j), (1 : ℚ)),
           ((scItemV' S.sets.length i, scSetV j), (1 : ℚ))]
        else []).length ≤ 2 * S.sets.length := by
    intro i
    rw [List.length_flatMap]
    simpa [List.length_range] using list_sum_map_le_const (List.range S.sets.length)
      (fun j ↦ (if decide (S.ground.getD i 0 ∈ S.sets.getD j []) then
        [((scItemV S.sets.length i, scSetV j), (1 : ℚ)),
         ((scItemV' S.sets.length i, scSetV j), (1 : ℚ))] else []).length) 2
      (fun j _ ↦ by split_ifs <;> simp)
  rw [scEdgesMedInc, List.length_flatMap]
  simpa [List.length_range] using list_sum_map_le_const (List.range S.ground.length)
    (fun i ↦ ((List.range S.sets.length).flatMap fun j ↦
      if decide (S.ground.getD i 0 ∈ S.sets.getD j []) then
        [((scItemV S.sets.length i, scSetV j), (1 : ℚ)),
         ((scItemV' S.sets.length i, scSetV j), (1 : ℚ))] else []).length)
    (2 * S.sets.length) (fun i _ ↦ hinner i)

/-- Edge-count bound `|E| ≤ (2 |𝒮| + 2) |U| + 3 |𝒮|` for `scToMMCFSInstance α S`. -/
theorem scToMMCFSInstance_edges_length_le (α : ℚ) (S : SetSystem) :
    (scToMMCFSInstance α S).edges.length ≤
      (2 * S.sets.length + 2) * S.ground.length + 3 * S.sets.length := by
  simp only [scToMMCFSInstance, scEdgesMed, List.length_append, scEdgesSet_length,
    scEdgesItem_length, scEdgesMedSet_length]
  have hinc := scEdgesMedInc_length_le S
  have : (2 * S.sets.length + 2) * S.ground.length =
      2 * S.sets.length * S.ground.length + 2 * S.ground.length := by ring
  omega

/-- Membership characterization for `scToMMCFSInstance α S` edges. -/
theorem mem_scToMMCFSInstance_edges_iff {α : ℚ} {S : SetSystem} {e : (ℕ × ℕ) × ℚ} :
    e ∈ (scToMMCFSInstance α S).edges ↔
      (∃ j < S.sets.length, e = ((scSetV j, scSink), scCapSet α)) ∨
      (∃ i < S.ground.length,
        e = ((scItemV S.sets.length i, scSink), scCapItem α S.ground.length) ∨
        e = ((scItemV' S.sets.length i, scSink), scCapItem α S.ground.length)) ∨
      (∃ j < S.sets.length,
        e = ((scSetV j, scSetZ S.sets.length j), (1 : ℚ)) ∨
        e = ((scSetZ S.sets.length j, scSink), (1 : ℚ))) ∨
      (∃ i < S.ground.length, ∃ j < S.sets.length,
        S.ground.getD i 0 ∈ S.sets.getD j [] ∧
        (e = ((scItemV S.sets.length i, scSetV j), (1 : ℚ)) ∨
         e = ((scItemV' S.sets.length i, scSetV j), (1 : ℚ)))) := by
  simp only [scToMMCFSInstance, scEdgesMed, scEdgesSet, scEdgesItem, scEdgesMedSet, scEdgesMedInc,
    List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ((⟨j, hj, rfl⟩ | ⟨i, hi, he⟩) | (⟨j, hj, he⟩ | ⟨i, hi, j, hj, he⟩))
    · exact Or.inl ⟨j, hj, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, he⟩))
    · split_ifs at he with hmem
      · rw [decide_eq_true_eq] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, hmem, he⟩))
      · simp at he
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, he⟩ | ⟨j, hj, he⟩ | ⟨i, hi, j, hj, hmem, he⟩)
    · exact Or.inl (Or.inl ⟨j, hj, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, he⟩)
    · exact Or.inr (Or.inl ⟨j, hj, he⟩)
    · refine Or.inr (Or.inr ⟨i, hi, j, hj, ?_⟩)
      simp only [decide_eq_true hmem, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
      exact he

/-- Every `scToMMCFSInstance α S` with `0 < α < 1` is well-formed. -/
theorem scToMMCFSInstance_isWellFormed {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (S : SetSystem) :
    (scToMMCFSInstance α S).IsWellFormed := by
  intro e he
  rw [mem_scToMMCFSInstance_edges_iff] at he
  rcases he with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩ |
      ⟨i, hi, j, hj, _, rfl | rfl⟩
  · refine ⟨by dsimp [scToMMCFSInstance, scSetV]; omega,
      by dsimp [scToMMCFSInstance, scSink]; omega,
      by dsimp [scSetV, scSink]; omega, scCapSet_pos hα0 hα1⟩
  · refine ⟨by dsimp [scToMMCFSInstance, scItemV]; omega,
      by dsimp [scToMMCFSInstance, scSink]; omega,
      by dsimp [scItemV, scSink]; omega, scCapItem_pos hα1 _⟩
  · refine ⟨by dsimp [scToMMCFSInstance, scItemV']; omega,
      by dsimp [scToMMCFSInstance, scSink]; omega,
      by dsimp [scItemV', scSink]; omega, scCapItem_pos hα1 _⟩
  · refine ⟨by dsimp [scToMMCFSInstance, scSetV]; omega,
      by dsimp [scToMMCFSInstance, scSetZ]; omega,
      by dsimp [scSetV, scSetZ]; omega, zero_lt_one⟩
  · refine ⟨by dsimp [scToMMCFSInstance, scSetZ]; omega,
      by dsimp [scToMMCFSInstance, scSink]; omega,
      by dsimp [scSetZ, scSink]; omega, zero_lt_one⟩
  · refine ⟨by dsimp [scToMMCFSInstance, scItemV]; omega,
      by dsimp [scToMMCFSInstance, scSetV]; omega,
      by dsimp [scItemV, scSetV]; omega, zero_lt_one⟩
  · refine ⟨by dsimp [scToMMCFSInstance, scItemV']; omega,
      by dsimp [scToMMCFSInstance, scSetV]; omega,
      by dsimp [scItemV', scSetV]; omega, zero_lt_one⟩

/-- All edge endpoint pairs in `scToMMCFSInstance α S` are pairwise distinct. -/
theorem scToMMCFSInstance_nodup_endpoints (α : ℚ) (S : SetSystem) :
    ((scToMMCFSInstance α S).edges.map Prod.fst).Nodup := by
  let m := S.sets.length
  let n := S.ground.length
  have h1 : ((scEdgesSet α S).map Prod.fst).Nodup := by
    rw [scEdgesSet, List.map_map]
    exact (List.nodup_range).map fun j₁ j₂ h ↦ by
      simp only [Function.comp_apply, Prod.mk.injEq, scSetV] at h; omega
  have h2 : ((scEdgesItem α S).map Prod.fst).Nodup := by
    rw [scEdgesItem, List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun i _ ↦ ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, Prod.mk.injEq,
        scItemV, scItemV']
      intro h; omega
    · refine List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
      intro p hp1 hp2
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
        simp only [Prod.mk.injEq, scItemV, scItemV'] at h <;> omega
  have h3 : ((scEdgesMedSet S).map Prod.fst).Nodup := by
    rw [scEdgesMedSet, List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun j hj ↦ ?_, ?_⟩
    · rw [List.mem_range] at hj
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, Prod.mk.injEq,
        scSetV, scSetZ, scSink]
      rintro ⟨h, _⟩; omega
    · refine List.nodup_range.pairwise_of_forall_ne fun j₁ hj₁ j₂ hj₂ hne ↦ ?_
      rw [List.mem_range] at hj₁ hj₂
      intro p hp1 hp2
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
        simp only [Prod.mk.injEq, scSetV, scSetZ, scSink] at h <;> omega
  have h4 : ((scEdgesMedInc S).map Prod.fst).Nodup := by
    rw [scEdgesMedInc, List.map_flatMap]
    refine List.nodup_flatMap.2 ⟨fun i _ ↦ ?_, ?_⟩
    · rw [List.map_flatMap]
      refine List.nodup_flatMap.2 ⟨fun j _ ↦ ?_, ?_⟩
      · split_ifs
        · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
            List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, Prod.mk.injEq,
            scItemV, scItemV']
          intro h; omega
        · simp
      · refine List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne ↦ ?_
        intro p hp1 hp2
        rcases hc1 : decide (S.ground.getD i 0 ∈ S.sets.getD j₁ []) with _ | _
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.not_mem_nil] at hp1
        · rcases hc2 : decide (S.ground.getD i 0 ∈ S.sets.getD j₂ []) with _ | _
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.not_mem_nil] at hp2
          · simp only [hc1, hc2, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hp1 hp2
            rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
              simp only [Prod.mk.injEq, scSetV] at h <;> omega
    · refine List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
      intro p hp1 hp2
      simp only [List.map_flatMap, List.mem_flatMap, List.mem_range] at hp1 hp2
      rcases hp1 with ⟨j₁, _, hp1⟩
      rcases hp2 with ⟨j₂, _, hp2⟩
      rcases hc1 : decide (S.ground.getD i₁ 0 ∈ S.sets.getD j₁ []) with _ | _
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.not_mem_nil] at hp1
      · rcases hc2 : decide (S.ground.getD i₂ 0 ∈ S.sets.getD j₂ []) with _ | _
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.not_mem_nil] at hp2
        · simp only [hc1, hc2, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hp1 hp2
          rcases hp1 with rfl | rfl <;> rcases hp2 with h | h <;>
            simp only [Prod.mk.injEq, scItemV, scItemV'] at h <;> omega
  -- Pairwise disjointness across the 4 edge groups via vertex ranges.
  have hd12 : List.Disjoint ((scEdgesSet α S).map Prod.fst) ((scEdgesItem α S).map Prod.fst) := by
    intro p hp1 hp2
    simp only [scEdgesSet, scEdgesItem, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    rcases hp2 with ⟨_, ⟨i, _, rfl | rfl⟩, h⟩ <;>
      simp only [Prod.mk.injEq, scSetV, scItemV, scItemV'] at h <;> omega
  have hd34 : List.Disjoint ((scEdgesMedSet S).map Prod.fst) ((scEdgesMedInc S).map Prod.fst) := by
    intro p hp1 hp2
    simp only [scEdgesMedSet, scEdgesMedInc, List.mem_map, List.mem_flatMap, List.mem_range,
      List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with ⟨_, ⟨j, hj, rfl | rfl⟩, rfl⟩ <;>
    · rcases hp2 with ⟨_, ⟨i, _, j', hj', h2⟩, h⟩
      split_ifs at h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl <;>
          simp only [Prod.mk.injEq, scSetV, scSetZ, scItemV, scItemV'] at h <;> omega
      · exact absurd h2 List.not_mem_nil
  have hd12_34 : List.Disjoint (((scEdgesSet α S ++ scEdgesItem α S).map Prod.fst))
      ((scEdgesMed S).map Prod.fst) := by
    intro p hp1 hp2
    simp only [scEdgesMed, scEdgesSet, scEdgesItem, scEdgesMedSet, scEdgesMedInc, List.map_append,
      List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hp1 hp2
    rcases hp1 with ⟨_, ⟨j, hj, rfl⟩, rfl⟩ | ⟨_, ⟨i, _, rfl | rfl⟩, rfl⟩
    · rcases hp2 with ⟨_, ⟨j', hj', rfl | rfl⟩, h⟩ | ⟨_, ⟨i', _, j', hj', h2⟩, h⟩
      · simp only [Prod.mk.injEq, scSetV, scSetZ, scSink] at h; omega
      · simp only [Prod.mk.injEq, scSetV, scSetZ, scSink] at h; omega
      · split_ifs at h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;>
            simp only [Prod.mk.injEq, scSetV, scSink, scItemV, scItemV'] at h <;> omega
        · exact absurd h2 List.not_mem_nil
    · rcases hp2 with ⟨_, ⟨j', hj', rfl | rfl⟩, h⟩ | ⟨_, ⟨i', _, j', hj', h2⟩, h⟩
      · simp only [Prod.mk.injEq, scItemV, scSetV, scSetZ, scSink] at h; omega
      · simp only [Prod.mk.injEq, scItemV, scSetZ, scSink] at h; omega
      · split_ifs at h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;>
            simp only [Prod.mk.injEq, scSetV, scSink] at h <;> omega
        · exact absurd h2 List.not_mem_nil
    · rcases hp2 with ⟨_, ⟨j', hj', rfl | rfl⟩, h⟩ | ⟨_, ⟨i', _, j', hj', h2⟩, h⟩
      · simp only [Prod.mk.injEq, scItemV', scSetV, scSetZ, scSink] at h; omega
      · simp only [Prod.mk.injEq, scItemV', scSetZ, scSink] at h; omega
      · split_ifs at h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;>
            simp only [Prod.mk.injEq, scSetV, scSink] at h <;> omega
        · exact absurd h2 List.not_mem_nil
  dsimp only [scToMMCFSInstance]
  rw [List.map_append, List.nodup_append]
  refine ⟨?_, ?_, fun _ h1 _ h2 heq ↦ hd12_34 h1 (heq ▸ h2)⟩
  · rw [List.map_append, List.nodup_append]
    exact ⟨h1, h2, fun _ ha _ hb heq ↦ hd12 ha (heq ▸ hb)⟩
  · dsimp only [scEdgesMed]; rw [List.map_append, List.nodup_append]
    exact ⟨h3, h4, fun _ ha _ hb heq ↦ hd34 ha (heq ▸ hb)⟩

/-- `scToMMCFSInstance α S` represents a simple directed graph. -/
theorem scToMMCFSInstance_isSimple {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (S : SetSystem) :
    ((scToMMCFSInstance α S).toDigraph (scToMMCFSInstance_isWellFormed hα0 hα1 S)).IsSimple :=
  MMCFSInstance.isSimple_toDigraph_of_nodup _ _ (scToMMCFSInstance_nodup_endpoints α S)

/-- Every edge of `scToMMCFSInstance α S` strictly increases `scLayer S.sets.length`. -/
theorem scLayer_lt_of_hom {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (S : SetSystem)
    {u v : Fin (scToMMCFSInstance α S).numVertices}
    (e : ((scToMMCFSInstance α S).toDigraph (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Hom u v) :
    scLayer S.sets.length u.1 < scLayer S.sets.length v.1 := by
  have hmem := mem_scToMMCFSInstance_edges_iff.1 (List.getElem_mem e.1.isLt)
  let edge := (scToMMCFSInstance α S).edges[e.1]
  have hu : u.1 = edge.1.1 := e.2.1.symm
  have hv : v.1 = edge.1.2 := e.2.2.symm
  rw [hu, hv]
  rcases hmem with ⟨j, hj, heq⟩ | ⟨i, _, heq | heq⟩ | ⟨j, hj, heq | heq⟩ |
      ⟨i, _, j, hj, _, heq | heq⟩ <;> (change edge = _ at heq; rw [heq])
  · rw [scLayer_setV hj, scLayer_sink]; omega
  · rw [scLayer_itemV, scLayer_sink]; omega
  · rw [scLayer_itemV', scLayer_sink]; omega
  · rw [scLayer_setV hj, scLayer_setZ hj]; omega
  · rw [scLayer_setZ hj, scLayer_sink]; omega
  · rw [scLayer_itemV, scLayer_setV hj]; omega
  · rw [scLayer_itemV', scLayer_setV hj]; omega

/-- `scToMMCFSInstance α S` is a DAG with longest directed path length at most `3`. -/
theorem scToMMCFSInstance_isDAGOfMaxPathLen_three {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : SetSystem) :
    ((scToMMCFSInstance α S).toDigraph
      (scToMMCFSInstance_isWellFormed hα0 hα1 S)).IsDAGOfMaxPathLen 3 :=
  CapacitatedDigraph.isDAGOfMaxPathLen_of_layer _ (fun v ↦ scLayer S.sets.length v.1)
    (fun _ ↦ scLayer_le_three _ _) (fun e ↦ scLayer_lt_of_hom hα0 hα1 S e)

/-- Helper: existence of an edge in `scToMMCFSInstance α S` whenever `e ∈ edges`. -/
theorem exists_edge_of_mem_scEdges {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1) (S : SetSystem)
    {u v : ℕ} {c : ℚ} (hmem : ((u, v), c) ∈ (scToMMCFSInstance α S).edges) :
    ∃ (hu : u < (scToMMCFSInstance α S).numVertices)
      (hv : v < (scToMMCFSInstance α S).numVertices)
      (e : ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Hom ⟨u, hu⟩ ⟨v, hv⟩),
      ((scToMMCFSInstance α S).toDigraph
        (scToMMCFSInstance_isWellFormed hα0 hα1 S)).ecap ⟨⟨u, hu⟩, ⟨v, hv⟩, e⟩ = c := by
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  have hbounds := hwf _ hmem
  refine ⟨hbounds.1, hbounds.2.1,
    ⟨⟨idx, hidx⟩, congrArg (fun x : (ℕ × ℕ) × ℚ ↦ x.1.1) hget,
      congrArg (fun x : (ℕ × ℕ) × ℚ ↦ x.1.2) hget⟩,
    congrArg Prod.snd hget⟩

/-- On any coverable `SetSystem`, the unique MED of `scToMMCFSInstance α S` consists precisely of
the edges at indices `≥ S.sets.length + 2 * S.ground.length` (i.e., `scEdgesMed S`). -/
theorem scToMMCFSInstance_medFinset_iff {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : SetSystem} (hcov : S.Coverable)
    (e : ((scToMMCFSInstance α S).toDigraph (scToMMCFSInstance_isWellFormed hα0 hα1 S)).Edge) :
    e ∈ ((scToMMCFSInstance α S).toDigraph (scToMMCFSInstance_isWellFormed hα0 hα1 S)).medFinset ↔
      S.sets.length + 2 * S.ground.length ≤
        ((scToMMCFSInstance α S).edgeEquiv (scToMMCFSInstance_isWellFormed hα0 hα1 S) e).1 := by
  let I := scToMMCFSInstance α S
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  let G := I.toDigraph hwf
  let idx := (I.edgeEquiv hwf e).1
  have hidx_lt : idx < I.edges.length := (I.edgeEquiv hwf e).isLt
  have hlen1 : (scEdgesSet α S).length = S.sets.length := scEdgesSet_length α S
  have hlen2 : (scEdgesItem α S).length = 2 * S.ground.length := scEdgesItem_length α S
  rw [G.mem_medFinset, G.mem_medEdgeSet]
  -- Helper: any alternative walk from `u` to `v` not using `e` has at least 2 steps (since `G` is
  -- simple), so `scLayer v ≥ scLayer u + 2` whenever `e ∉ medEdgeSet`.
  have hlayer_step : ∀ {a b : Fin I.numVertices},
      G.ReachableIn (Set.univ \ {e}) a b →
      a = b ∨
      (∃ h : G.Hom a b, ⟨a, b, h⟩ ≠ e) ∨
      scLayer S.sets.length a.1 + 2 ≤ scLayer S.sets.length b.1 := by
    intro a b hr
    induction hr with
    | refl => exact Or.inl rfl
    | tail hr' hstep ih =>
      rcases hstep with ⟨h', hh'ne⟩
      have hlt' := scLayer_lt_of_hom hα0 hα1 S h'
      rcases ih with rfl | ⟨h₁, _⟩ | h2
      · exact Or.inr (Or.inl ⟨h', hh'ne.2⟩)
      · have hlt1 := scLayer_lt_of_hom hα0 hα1 S h₁
        exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inr (by omega))
  have hsimp := scToMMCFSInstance_isSimple hα0 hα1 S
  have hmed_of_layer_diff_one :
      scLayer S.sets.length e.2.1.1 = scLayer S.sets.length e.1.1 + 1 →
      ¬ G.ReachableIn (Set.univ \ {e}) e.1 e.2.1 := by
    intro hdiff hreach
    rcases hlayer_step hreach with heq | ⟨h', hne⟩ | hge2
    · exact (G.src_ne_tgt e) heq
    · apply hne
      have hEq : h' = e.2.2 := (hsimp e.1 e.2.1).elim h' e.2.2
      subst hEq; rfl
    · omega
  by_cases hge : S.sets.length + 2 * S.ground.length ≤ idx
  · -- `idx` lies in `scEdgesMed S`: every edge in `scEdgesMed S` increases `scLayer` by exactly 1.
    refine iff_of_true (hmed_of_layer_diff_one ?_) hge
    have hmem_med : I.edges[idx]'hidx_lt ∈ scEdgesMed S := by
      have hpre : (scEdgesSet α S ++ scEdgesItem α S).length =
          S.sets.length + 2 * S.ground.length := by
        rw [List.length_append, hlen1, hlen2]
      have hget : I.edges[idx]'hidx_lt =
          (scEdgesMed S)[idx - (scEdgesSet α S ++ scEdgesItem α S).length]'(by
            have htot : I.edges.length =
                (scEdgesSet α S ++ scEdgesItem α S).length + (scEdgesMed S).length := by
              simp [I, scToMMCFSInstance, List.length_append, Nat.add_assoc]
            omega) := by
        dsimp only [I, scToMMCFSInstance] at hidx_lt ⊢
        rw [List.getElem_append_right (by omega)]
      rw [hget]
      exact List.getElem_mem _
    have hu : e.1.1 = (I.edges[idx]'hidx_lt).1.1 := e.2.2.2.1.symm
    have hv : e.2.1.1 = (I.edges[idx]'hidx_lt).1.2 := e.2.2.2.2.symm
    rw [hu, hv]
    simp only [scEdgesMed, scEdgesMedSet, scEdgesMedInc, List.mem_append, List.mem_flatMap,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hmem_med
    rcases hmem_med with ⟨j, hj, heq | heq⟩ | ⟨i, _, j, hj, hmem'⟩
    · rw [heq, scLayer_setV hj, scLayer_setZ hj]
    · rw [heq, scLayer_setZ hj, scLayer_sink]
    · split_ifs at hmem'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem'
        rcases hmem' with heq | heq
        · rw [heq, scLayer_itemV, scLayer_setV hj]
        · rw [heq, scLayer_itemV', scLayer_setV hj]
      · exact absurd hmem' List.not_mem_nil
  · -- `idx < m + 2n`: `e` is either in `scEdgesSet` or `scEdgesItem`, both having alt paths!
    refine iff_of_false (not_not.2 ?_) hge
    have hlt : idx < S.sets.length + 2 * S.ground.length := Nat.lt_of_not_ge hge
    by_cases hset : idx < S.sets.length
    · -- Set edge `(v_S j, t)`: alt path `v_S j → z_S j → t`.
      have hget : I.edges[idx]'hidx_lt = ((scSetV idx, scSink), scCapSet α) := by
        dsimp only [I, scToMMCFSInstance] at hidx_lt ⊢
        rw [List.getElem_append_left (by rw [List.length_append, hlen1]; omega),
          List.getElem_append_left (by omega)]
        simp [scEdgesSet]
      have hu : e.1.1 = scSetV idx := e.2.2.2.1.symm.trans (congrArg (fun x ↦ x.1.1) hget)
      have hv : e.2.1.1 = scSink := e.2.2.2.2.symm.trans (congrArg (fun x ↦ x.1.2) hget)
      have hm1 : ((scSetV idx, scSetZ S.sets.length idx), (1 : ℚ)) ∈ I.edges :=
        mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨idx, hset, Or.inl rfl⟩)))
      have hm2 : ((scSetZ S.sets.length idx, scSink), (1 : ℚ)) ∈ I.edges :=
        mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨idx, hset, Or.inr rfl⟩)))
      obtain ⟨hu1, hz1, h1, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm1
      obtain ⟨hz2, hv2, h2, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm2
      have h1ne : (⟨⟨scSetV idx, hu1⟩, ⟨scSetZ S.sets.length idx, hz1⟩, h1⟩ : G.Edge) ≠ e := by
        intro heq
        have := congrArg (fun x : G.Edge ↦ x.2.1.1) heq
        dsimp only at this; rw [hv] at this
        dsimp [scSetZ, scSink] at this; omega
      have h2ne : (⟨⟨scSetZ S.sets.length idx, hz2⟩, ⟨scSink, hv2⟩, h2⟩ : G.Edge) ≠ e := by
        intro heq
        have := congrArg (fun x : G.Edge ↦ x.1.1) heq
        dsimp only at this; rw [hu] at this
        dsimp [scSetZ, scSetV] at this; omega
      have hreach : G.ReachableIn (Set.univ \ {e}) ⟨scSetV idx, hu1⟩ ⟨scSink, hv2⟩ :=
        Relation.ReflTransGen.tail
          (Relation.ReflTransGen.single ⟨h1, ⟨Set.mem_univ _, h1ne⟩⟩)
          ⟨h2, ⟨Set.mem_univ _, h2ne⟩⟩
      have hu_eq : e.1 = ⟨scSetV idx, hu1⟩ := Fin.ext hu
      have hv_eq : e.2.1 = ⟨scSink, hv2⟩ := Fin.ext hv
      exact (congrArg (fun a ↦ G.ReachableIn (Set.univ \ {e}) a e.2.1) hu_eq).mpr
        ((congrArg (fun b ↦ G.ReachableIn (Set.univ \ {e}) ⟨scSetV idx, hu1⟩ b) hv_eq).mpr hreach)
    · -- Item edge `(v_u i, t)` or `(v'_u i, t)`: alt path `v_u/v'_u → v_S j → z_S j → t`.
      have hge_m : S.sets.length ≤ idx := Nat.le_of_not_lt hset
      have hmem_item : I.edges[idx]'hidx_lt ∈ scEdgesItem α S := by
        have hget : I.edges[idx]'hidx_lt =
            (scEdgesItem α S)[idx - S.sets.length]'(by rw [hlen2]; omega) := by
          dsimp only [I, scToMMCFSInstance] at hidx_lt ⊢
          rw [List.getElem_append_left (by rw [List.length_append, hlen1, hlen2]; omega),
            List.getElem_append_right (by rw [hlen1]; exact hge_m)]
          simp [hlen1]
        rw [hget]
        exact List.getElem_mem _
      simp only [scEdgesItem, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at hmem_item
      rcases hmem_item with ⟨i, hi, heq⟩
      obtain ⟨C, hC⟩ := hcov
      have hu_mem : S.ground[i]'hi ∈ S.ground := List.getElem_mem hi
      obtain ⟨j, _, huj⟩ := hC _ hu_mem
      have huj_getD : S.ground.getD i 0 ∈ S.sets.getD j.1 [] := by
        rwa [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ j.isLt]
      have hm2 : ((scSetV j.1, scSetZ S.sets.length j.1), (1 : ℚ)) ∈ I.edges :=
        mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨j.1, j.isLt, Or.inl rfl⟩)))
      have hm3 : ((scSetZ S.sets.length j.1, scSink), (1 : ℚ)) ∈ I.edges :=
        mem_scToMMCFSInstance_edges_iff.2 (Or.inr (Or.inr (Or.inl ⟨j.1, j.isLt, Or.inr rfl⟩)))
      obtain ⟨hvs2, hzs2, h2, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm2
      obtain ⟨hzs3, ht3, h3, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm3
      rcases heq with heq | heq
      · have hu : e.1.1 = scItemV S.sets.length i :=
          e.2.2.2.1.symm.trans (congrArg (fun x ↦ x.1.1) heq)
        have hv : e.2.1.1 = scSink :=
          e.2.2.2.2.symm.trans (congrArg (fun x ↦ x.1.2) heq)
        have hm1 : ((scItemV S.sets.length i, scSetV j.1), (1 : ℚ)) ∈ I.edges :=
          mem_scToMMCFSInstance_edges_iff.2
            (Or.inr (Or.inr (Or.inr ⟨i, hi, j.1, j.isLt, huj_getD, Or.inl rfl⟩)))
        obtain ⟨hvi1, hvs1, h1, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm1
        have h1ne : (⟨⟨scItemV S.sets.length i, hvi1⟩, ⟨scSetV j.1, hvs1⟩, h1⟩ : G.Edge) ≠ e := by
          intro h; have := congrArg (fun x : G.Edge ↦ x.2.1.1) h; dsimp only at this
          rw [hv] at this; dsimp [scSetV, scSink] at this; omega
        have h2ne : (⟨⟨scSetV j.1, hvs2⟩, ⟨scSetZ S.sets.length j.1, hzs2⟩, h2⟩ : G.Edge) ≠ e := by
          intro h; have := congrArg (fun x : G.Edge ↦ x.2.1.1) h; dsimp only at this
          rw [hv] at this; dsimp [scSetZ, scSink] at this; omega
        have h3ne : (⟨⟨scSetZ S.sets.length j.1, hzs3⟩, ⟨scSink, ht3⟩, h3⟩ : G.Edge) ≠ e := by
          intro h; have := congrArg (fun x : G.Edge ↦ x.1.1) h; dsimp only at this
          rw [hu] at this; dsimp [scSetZ, scItemV] at this; omega
        have hreach : G.ReachableIn (Set.univ \ {e}) ⟨scItemV S.sets.length i, hvi1⟩
            ⟨scSink, ht3⟩ :=
          Relation.ReflTransGen.tail
            (Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single ⟨h1, ⟨Set.mem_univ _, h1ne⟩⟩)
              ⟨h2, ⟨Set.mem_univ _, h2ne⟩⟩)
            ⟨h3, ⟨Set.mem_univ _, h3ne⟩⟩
        have hu_eq : e.1 = ⟨scItemV S.sets.length i, hvi1⟩ := Fin.ext hu
        have hv_eq : e.2.1 = ⟨scSink, ht3⟩ := Fin.ext hv
        exact (congrArg (fun a ↦ G.ReachableIn (Set.univ \ {e}) a e.2.1) hu_eq).mpr
          ((congrArg (fun b ↦ G.ReachableIn (Set.univ \ {e}) ⟨scItemV S.sets.length i, hvi1⟩ b)
            hv_eq).mpr hreach)
      · have hu : e.1.1 = scItemV' S.sets.length i :=
          e.2.2.2.1.symm.trans (congrArg (fun x ↦ x.1.1) heq)
        have hv : e.2.1.1 = scSink :=
          e.2.2.2.2.symm.trans (congrArg (fun x ↦ x.1.2) heq)
        have hm1 : ((scItemV' S.sets.length i, scSetV j.1), (1 : ℚ)) ∈ I.edges :=
          mem_scToMMCFSInstance_edges_iff.2
            (Or.inr (Or.inr (Or.inr ⟨i, hi, j.1, j.isLt, huj_getD, Or.inr rfl⟩)))
        obtain ⟨hvi1, hvs1, h1, _⟩ := exists_edge_of_mem_scEdges hα0 hα1 S hm1
        have h1ne : (⟨⟨scItemV' S.sets.length i, hvi1⟩, ⟨scSetV j.1, hvs1⟩, h1⟩ : G.Edge) ≠ e := by
          intro h; have := congrArg (fun x : G.Edge ↦ x.2.1.1) h; dsimp only at this
          rw [hv] at this; dsimp [scSetV, scSink] at this; omega
        have h2ne : (⟨⟨scSetV j.1, hvs2⟩, ⟨scSetZ S.sets.length j.1, hzs2⟩, h2⟩ : G.Edge) ≠ e := by
          intro h; have := congrArg (fun x : G.Edge ↦ x.2.1.1) h; dsimp only at this
          rw [hv] at this; dsimp [scSetZ, scSink] at this; omega
        have h3ne : (⟨⟨scSetZ S.sets.length j.1, hzs3⟩, ⟨scSink, ht3⟩, h3⟩ : G.Edge) ≠ e := by
          intro h; have := congrArg (fun x : G.Edge ↦ x.1.1) h; dsimp only at this
          rw [hu] at this; dsimp [scSetZ, scItemV'] at this; omega
        have hreach : G.ReachableIn (Set.univ \ {e}) ⟨scItemV' S.sets.length i, hvi1⟩
            ⟨scSink, ht3⟩ :=
          Relation.ReflTransGen.tail
            (Relation.ReflTransGen.tail
              (Relation.ReflTransGen.single ⟨h1, ⟨Set.mem_univ _, h1ne⟩⟩)
              ⟨h2, ⟨Set.mem_univ _, h2ne⟩⟩)
            ⟨h3, ⟨Set.mem_univ _, h3ne⟩⟩
        have hu_eq : e.1 = ⟨scItemV' S.sets.length i, hvi1⟩ := Fin.ext hu
        have hv_eq : e.2.1 = ⟨scSink, ht3⟩ := Fin.ext hv
        exact (congrArg (fun a ↦ G.ReachableIn (Set.univ \ {e}) a e.2.1) hu_eq).mpr
          ((congrArg (fun b ↦ G.ReachableIn (Set.univ \ {e}) ⟨scItemV' S.sets.length i, hvi1⟩ b)
            hv_eq).mpr hreach)

/-- On any coverable `SetSystem`, `scMedIndices S` is duplicate-free, in-bounds, and matches
`medFinset` exactly, with `medCard = (scEdgesMed S).length`. -/
theorem scToMMCFSWithMED_valid {α : ℚ} (hα0 : 0 < α) (hα1 : α < 1)
    {S : SetSystem} (hcov : S.Coverable) :
    (minExcessMMCFS α hα0 hα1.le).IsValid (scToMMCFSWithMED α S) ∧
      (scToMMCFSInstance α S).medCard = (scEdgesMed S).length := by
  have hwf := scToMMCFSInstance_isWellFormed hα0 hα1 S
  have htot : (scToMMCFSInstance α S).edges.length =
      S.sets.length + 2 * S.ground.length + (scEdgesMed S).length := by
    simp only [scToMMCFSInstance, List.length_append, scEdgesSet_length, scEdgesItem_length]
  have hlt : ∀ idx ∈ scMedIndices S, idx < (scToMMCFSInstance α S).edges.length := by
    intro idx hidx
    simp only [scMedIndices, List.mem_map, List.mem_range] at hidx
    rcases hidx with ⟨k, hk, rfl⟩
    omega
  have hnd : (scMedIndices S).Nodup :=
    List.nodup_range.map fun a b h ↦ by omega
  have hset : (scToMMCFSInstance α S).edgeSetOfList hwf (scMedIndices S) =
      (((scToMMCFSInstance α S).toDigraph hwf).medFinset : Set _) := by
    ext e
    simp only [MMCFSInstance.edgeSetOfList, Set.mem_ofPred_eq, Finset.mem_coe,
      scToMMCFSInstance_medFinset_iff hα0 hα1 hcov, scMedIndices, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, _, heq⟩; omega
    · intro hge
      have hidx_lt := ((scToMMCFSInstance α S).edgeEquiv hwf e).isLt
      exact ⟨((scToMMCFSInstance α S).edgeEquiv hwf e).1 - (S.sets.length + 2 * S.ground.length),
        by omega, by omega⟩
  have hcard : (scToMMCFSInstance α S).medCard = (scEdgesMed S).length := by
    rw [MMCFSInstance.medCard_eq _ hwf]
    have hfin : ((scToMMCFSInstance α S).toDigraph hwf).medFinset =
        (scToMMCFSInstance α S).edgeFinsetOfList hwf (scMedIndices S) := by
      ext e
      rw [← Finset.mem_coe, ← Finset.mem_coe, MMCFSInstance.coe_edgeFinsetOfList]
      exact iff_of_eq (congrArg (fun T : Set _ ↦ e ∈ T) hset).symm
    rw [hfin]
    have hinj : Function.Injective (fun k : Fin (scEdgesMed S).length ↦
        ((scToMMCFSInstance α S).edgeEquiv hwf).symm
          ⟨S.sets.length + 2 * S.ground.length + k.1, by omega⟩) := by
      intro a b h
      have := ((scToMMCFSInstance α S).edgeEquiv hwf).symm.injective h
      exact Fin.ext (by have := congrArg Fin.val this; dsimp only at this; omega)
    have himg : (scToMMCFSInstance α S).edgeFinsetOfList hwf (scMedIndices S) =
        Finset.univ.image (fun k : Fin (scEdgesMed S).length ↦
          ((scToMMCFSInstance α S).edgeEquiv hwf).symm
            ⟨S.sets.length + 2 * S.ground.length + k.1, by omega⟩) := by
      ext e
      simp only [MMCFSInstance.edgeFinsetOfList, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, scMedIndices, List.mem_map, List.mem_range]
      constructor
      · rintro ⟨k, hk, heq⟩
        refine ⟨⟨k, hk⟩, ?_⟩
        apply ((scToMMCFSInstance α S).edgeEquiv hwf).injective
        rw [Equiv.apply_symm_apply]
        exact Fin.ext heq
      · rintro ⟨k, rfl⟩
        rw [Equiv.apply_symm_apply]
        exact ⟨k.1, k.isLt, rfl⟩
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact ⟨⟨hwf, scToMMCFSInstance_isSimple hα0 hα1 S,
    scToMMCFSInstance_isDAGOfMaxPathLen_three hα0 hα1 S, hlt, hnd, hset⟩, hcard⟩

end Papers.arxiv_2504_16744
