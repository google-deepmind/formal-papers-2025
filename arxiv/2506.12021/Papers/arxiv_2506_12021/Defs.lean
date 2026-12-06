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

public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import PaperLib.Combinatorics.SimpleGraph.MonitoringEdgeGeodetic

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Definitions for Monitoring Edge-Geodetic Sets (`arXiv:2506.12021`)

Formalizes the core definitions from Sections 2–3 of Giordano Colli, *Monitoring graph edges via
shortest paths: computational complexity and approximation algorithms* (`arXiv:2506.12021`,
`main.tex:69-128`): edge monitoring, monitoring edge-geodetic sets (MEG-sets), the MEG-set
decision and optimization problems, the Vertex Cover optimization problem, and the paper's
$\mathcal{APX}$-hardness notion.

All definitions and results use canonical `Mathlib`, `CslibFrontier`, and `PaperLib` carriers
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2506_12021.MonitorsEdge`, `Papers.arxiv_2506_12021.IsMEGSet`,
  `Papers.arxiv_2506_12021.megNum`: 1-to-1 recalls of edge monitoring, MEG-sets, and the MEG
  number from `PaperLib.SimpleGraph`.
* `Papers.arxiv_2506_12021.MEGSetInstance`, `Papers.arxiv_2506_12021.encMEGSetInstance`,
  `Papers.arxiv_2506_12021.MEGSet`, `Papers.arxiv_2506_12021.ConnectedMEGSet`: the MEG-set
  decision problem (`main.tex:122-125`).
* `Papers.arxiv_2506_12021.minMEGSet`: the MEG-set optimization problem on connected graphs
  (`main.tex:126-128`).
* `Papers.arxiv_2506_12021.minVertexCover`: the Vertex Cover optimization problem.
* `Papers.arxiv_2506_12021.GapMEGSet`: the gap promise problem for minimum MEG-sets.
* `Papers.arxiv_2506_12021.IsAPXHard`: polynomial-time constant-factor inapproximability
  (`main.tex:105`).
-/

public section

namespace Papers.arxiv_2506_12021

open PaperLib Cslib.Complexity Turing.MultiTapeTM

/-! ### Graph-Theoretic Definitions (Definitions 3.1–3.2, `main.tex:114-120`) -/

/-- An edge `e` of a simple graph `G` is monitored by the pair `{x, y}` (`main.tex:114-116`). -/
abbrev MonitorsEdge {V : Type*} (G : _root_.SimpleGraph V) (x y : V) (e : Sym2 V) :
    Prop :=
  PaperLib.SimpleGraph.MonitorsEdge G x y e

/-- Semantic characterization of `MonitorsEdge`. -/
theorem monitorsEdge_iff {V : Type*} {G : _root_.SimpleGraph V} {x y : V} {e : Sym2 V} :
    MonitorsEdge G x y e ↔
      e ∈ G.edgeSet ∧ G.Reachable x y ∧
        ∀ p : G.Walk x y, (p.length : ℕ∞) = G.edist x y → e ∈ p.edges :=
  PaperLib.SimpleGraph.monitorsEdge_iff

/-- Edge-deletion distance characterization of `MonitorsEdge`. -/
theorem monitorsEdge_iff_edist_lt_deleteEdges {V : Type*} {G : _root_.SimpleGraph V} {x y : V}
    {e : Sym2 V} :
    MonitorsEdge G x y e ↔ G.edist x y < (G.deleteEdges {e}).edist x y :=
  PaperLib.SimpleGraph.monitorsEdge_iff_edist_lt_deleteEdges

/-- A monitoring edge-geodetic set (MEG-set) of `G` (`main.tex:118-120`). -/
abbrev IsMEGSet {V : Type*} (G : _root_.SimpleGraph V) (M : Set V) : Prop :=
  PaperLib.SimpleGraph.IsMonitoringEdgeGeodeticSet G M

/-- Semantic characterization of `IsMEGSet`. -/
theorem isMEGSet_iff {V : Type*} {G : _root_.SimpleGraph V} {M : Set V} :
    IsMEGSet G M ↔ ∀ e ∈ G.edgeSet, ∃ x ∈ M, ∃ y ∈ M, MonitorsEdge G x y e :=
  PaperLib.SimpleGraph.isMonitoringEdgeGeodeticSet_iff

/-- The minimum cardinality of a MEG-set of `G` (`OPT_{meg}(G)`, `main.tex:322`). -/
noncomputable abbrev megNum {V : Type*} (G : _root_.SimpleGraph V) : ℕ :=
  PaperLib.SimpleGraph.monitoringEdgeGeodeticNum G

/-! ### Decision Problems (Definition 3.3, `main.tex:122-125`) -/

/-- An instance `(G, k)` of the MEG-set decision problem. -/
abbrev MEGSetInstance : Type := Cslib.Complexity.Graph × ℕ

/-- Binary encoding of a MEG-set decision instance `(G, k)`. -/
abbrev encMEGSetInstance : MEGSetInstance ↪ List Bool :=
  encPair encGraph encNat

/-- The **MEG-set decision problem** on general finite encoded graphs (`main.tex:122-125`):
instances `(G, k)` admitting a MEG-set of `G.induced` with at most `k` vertices. -/
def MEGSet : Set MEGSetInstance :=
  {x | ∃ M : Finset {v // v ∈ x.1.vertices}, IsMEGSet x.1.induced (M : Set _) ∧ M.card ≤ x.2}

/-- Membership characterization of `MEGSet`. -/
theorem mem_MEGSet_iff {G : Cslib.Complexity.Graph} {k : ℕ} :
    (G, k) ∈ MEGSet ↔
      ∃ M : Finset {v // v ∈ G.vertices}, IsMEGSet G.induced (M : Set _) ∧ M.card ≤ k :=
  Iff.rfl

/-- Membership in `MEGSet` is equivalent to `megNum G.induced ≤ k`. -/
theorem mem_MEGSet_iff_megNum_le {G : Cslib.Complexity.Graph} {k : ℕ} :
    (G, k) ∈ MEGSet ↔ megNum G.induced ≤ k := by
  constructor
  · rintro ⟨M, hM, hcard⟩
    exact (PaperLib.SimpleGraph.monitoringEdgeGeodeticNum_le_card hM).trans hcard
  · intro hle
    obtain ⟨M, hM, hcard⟩ :=
      PaperLib.SimpleGraph.exists_isMonitoringEdgeGeodeticSet_card_eq G.induced
    exact ⟨M, hM, hcard.le.trans hle⟩

/-- The **MEG-set decision problem** restricted to connected graphs, matching the paper's standing
connectivity convention (`main.tex:74, 122-125`). -/
def ConnectedMEGSet : Set MEGSetInstance :=
  {x | x.1.induced.Connected ∧ x ∈ MEGSet}

/-- Membership characterization of `ConnectedMEGSet`. -/
theorem mem_ConnectedMEGSet_iff {G : Cslib.Complexity.Graph} {k : ℕ} :
    (G, k) ∈ ConnectedMEGSet ↔ G.induced.Connected ∧ (G, k) ∈ MEGSet :=
  Iff.rfl

/-! ### Optimization Problems (Definition 3.4, `main.tex:126-128`) -/

/-- Auxiliary list-to-finset extraction of declared vertices of a `Graph`. -/
private noncomputable def declaredFinset (G : Cslib.Complexity.Graph) (L : List ℕ) :
    Finset {v // v ∈ G.vertices} :=
  Finset.univ.filter fun v : {v // v ∈ G.vertices} => v.1 ∈ L

private theorem card_declaredFinset_le (G : Cslib.Complexity.Graph) (L : List ℕ) :
    (declaredFinset G L).card ≤ L.length := by
  classical
  have hinj : Function.Injective (Subtype.val : {v // v ∈ G.vertices} → ℕ) := Subtype.val_injective
  have hsub : (declaredFinset G L).image Subtype.val ⊆ L.toFinset := by
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact List.mem_toFinset.2 (Finset.mem_filter.1 hv).2
  calc
    (declaredFinset G L).card = ((declaredFinset G L).image Subtype.val).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ L.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le L

private theorem coe_declaredFinset (G : Cslib.Complexity.Graph) (L : List ℕ) :
    ((declaredFinset G L : Finset {v // v ∈ G.vertices}) : Set {v // v ∈ G.vertices}) =
      {v | v.1 ∈ L} := by
  classical
  ext v
  simp [declaredFinset]

/-- The **MEG-set optimization problem** (`main.tex:126-128`): given a connected graph `G`, find a
MEG-set of `G` (represented as a list of declared vertices) of minimum cardinality. -/
noncomputable def minMEGSet : MinOptProblem Cslib.Complexity.Graph (List ℕ) where
  IsValid G := G.induced.Connected
  Feasible G M := (∀ v ∈ M, v ∈ G.vertices) ∧ IsMEGSet G.induced {v | v.1 ∈ M}
  cost _ M := (M.length : ℝ)
  opt G := (megNum G.induced : ℝ)
  opt_le G M _ hM := by
    have hset : IsMEGSet G.induced ((declaredFinset G M : Finset _) : Set _) := by
      rw [coe_declaredFinset]
      exact hM.2
    exact_mod_cast
      (PaperLib.SimpleGraph.monitoringEdgeGeodeticNum_le_card hset).trans
        (card_declaredFinset_le G M)
  exists_opt G _ := by
    classical
    obtain ⟨M, hM, hcard⟩ :=
      PaperLib.SimpleGraph.exists_isMonitoringEdgeGeodeticSet_card_eq G.induced
    let L : List ℕ := (M.image Subtype.val).toList
    refine ⟨L, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      rw [Finset.mem_toList] at hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hv
      exact w.2
    · have hset : ({v : {v // v ∈ G.vertices} | v.1 ∈ L} : Set _) = (M : Set _) := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, L, Finset.mem_toList, Finset.mem_image]
        exact ⟨fun ⟨w, hw, hEq⟩ => Subtype.ext hEq ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
      rwa [hset]
    · simp only [L, Finset.length_toList,
        Finset.card_image_of_injective M Subtype.val_injective, hcard]

/-- Characterization of `minMEGSet.IsValid`. -/
theorem minMEGSet_isValid_iff {G : Cslib.Complexity.Graph} :
    minMEGSet.IsValid G ↔ G.induced.Connected := by
  rfl

/-- Characterization of `minMEGSet.Feasible`. -/
theorem minMEGSet_feasible_iff {G : Cslib.Complexity.Graph} {M : List ℕ} :
    minMEGSet.Feasible G M ↔ (∀ v ∈ M, v ∈ G.vertices) ∧ IsMEGSet G.induced {v | v.1 ∈ M} := by
  rfl

/-- Value of `minMEGSet.cost`. -/
@[simp]
theorem minMEGSet_cost (G : Cslib.Complexity.Graph) (M : List ℕ) :
    minMEGSet.cost G M = (M.length : ℝ) := by
  rfl

/-- Value of `minMEGSet.opt`. -/
@[simp]
theorem minMEGSet_opt (G : Cslib.Complexity.Graph) :
    minMEGSet.opt G = (megNum G.induced : ℝ) := by
  rfl

/-- The **Vertex Cover optimization problem**: given any finite encoded graph `G`, find a vertex
cover of `G.induced` (represented as a list of declared vertices) of minimum cardinality. -/
noncomputable def minVertexCover : MinOptProblem Cslib.Complexity.Graph (List ℕ) where
  IsValid _ := True
  Feasible G C := (∀ v ∈ C, v ∈ G.vertices) ∧ G.induced.IsVertexCover {v | v.1 ∈ C}
  cost _ C := (C.length : ℝ)
  opt G := (G.vertexCoverNum : ℝ)
  opt_le G C _ hC := by
    have hcov : G.induced.IsVertexCover ((declaredFinset G C : Finset _) : Set _) := by
      rw [coe_declaredFinset]
      exact hC.2
    have hmem : (⟨G, (declaredFinset G C).card⟩ : VertexCoverInstance) ∈ VertexCover :=
      ⟨declaredFinset G C, hcov, rfl⟩
    exact_mod_cast
      (Cslib.Complexity.Graph.vertexCoverNum_le_of_mem_VertexCover hmem).trans
        (card_declaredFinset_le G C)
  exists_opt G _ := by
    classical
    obtain ⟨S, hS, hcard⟩ := Cslib.Complexity.Graph.vertexCoverNum_mem_VertexCover G
    let L : List ℕ := (S.image Subtype.val).toList
    refine ⟨L, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      rw [Finset.mem_toList] at hv
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hv
      exact w.2
    · have hset : ({v : {v // v ∈ G.vertices} | v.1 ∈ L} : Set _) = (S : Set _) := by
        ext v
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, L, Finset.mem_toList, Finset.mem_image]
        exact ⟨fun ⟨w, hw, hEq⟩ => Subtype.ext hEq ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
      rwa [hset]
    · simp only [L, Finset.length_toList,
        Finset.card_image_of_injective S Subtype.val_injective, hcard]

/-- Every encoded graph is a valid instance of `minVertexCover`. -/
theorem minVertexCover_isValid (G : Cslib.Complexity.Graph) : minVertexCover.IsValid G := by
  trivial

/-- Characterization of `minVertexCover.Feasible`. -/
theorem minVertexCover_feasible_iff {G : Cslib.Complexity.Graph} {C : List ℕ} :
    minVertexCover.Feasible G C ↔
      (∀ v ∈ C, v ∈ G.vertices) ∧ G.induced.IsVertexCover {v | v.1 ∈ C} := by
  rfl

/-- Value of `minVertexCover.cost`. -/
@[simp]
theorem minVertexCover_cost (G : Cslib.Complexity.Graph) (C : List ℕ) :
    minVertexCover.cost G C = (C.length : ℝ) := by
  rfl

/-- Value of `minVertexCover.opt`. -/
@[simp]
theorem minVertexCover_opt (G : Cslib.Complexity.Graph) :
    minVertexCover.opt G = (G.vertexCoverNum : ℝ) := by
  rfl

/-- The gap promise problem for minimum MEG-set on connected graphs with gap ratio `r`:
yes-instances satisfy `megNum G.induced ≤ k`, while no-instances satisfy
`k < r * k ≤ megNum G.induced`. -/
noncomputable def GapMEGSet (r : ℝ) : PromiseProblem MEGSetInstance :=
  (PromiseProblem.gapMin (fun x : MEGSetInstance => (megNum x.1.induced : ℝ))
    (fun x : MEGSetInstance => (x.2 : ℝ)) (fun x : MEGSetInstance => r * x.2)).restrict
    {x | x.1.induced.Connected}

/-- Characterization of yes-instances of `GapMEGSet r`. -/
theorem mem_yes_GapMEGSet_iff {r : ℝ} {G : Cslib.Complexity.Graph} {k : ℕ} :
    (G, k) ∈ (GapMEGSet r).yes ↔ G.induced.Connected ∧ megNum G.induced ≤ k := by
  simp [GapMEGSet, Nat.cast_le, and_comm]

/-- Characterization of no-instances of `GapMEGSet r`. -/
theorem mem_no_GapMEGSet_iff {r : ℝ} {G : Cslib.Complexity.Graph} {k : ℕ} :
    (G, k) ∈ (GapMEGSet r).no ↔
      G.induced.Connected ∧ r * k ≤ megNum G.induced ∧ (k : ℝ) < r * k := by
  simp [GapMEGSet, and_comm, and_left_comm]

/-- Constant-factor polynomial-time inapproximability (`main.tex:105`): a minimization problem `P`
is **APX-hard** (in the paper's sense) if there exists a constant `δ > 0` such that every
polynomial-time `r`-approximation algorithm for `P` satisfies `r ≥ 1 + δ`. -/
def IsAPXHard {α σ : Type} (P : MinOptProblem α σ)
    (encα : α ↪ List Bool) (encσ : σ ↪ List Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (A : α → σ),
    ComputableInPolyTime A encα encσ → P.IsApprox (fun _ => r) A → 1 + δ ≤ r

/-- Characterization of `IsAPXHard`. -/
theorem isAPXHard_iff {α σ : Type} {P : MinOptProblem α σ}
    {encα : α ↪ List Bool} {encσ : σ ↪ List Bool} :
    IsAPXHard P encα encσ ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ) (A : α → σ),
        ComputableInPolyTime A encα encσ → P.IsApprox (fun _ => r) A → 1 + δ ≤ r :=
  Iff.rfl

/-! ### Joint Non-Vacuity Witnesses -/

/-- A concrete 3-vertex path graph `0 - 1 - 2` as an encoded `Cslib.Complexity.Graph`. -/
def pathThreeGraph : Cslib.Complexity.Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

/-- Non-vacuity witness: `pathThreeGraph` is a valid connected instance of `minMEGSet`, with
`[0, 2]` a feasible MEG-set of size `2`, and `(pathThreeGraph, 2) ∈ ConnectedMEGSet`. -/
theorem pathThreeGraph_nonvacuity :
    minMEGSet.IsValid pathThreeGraph ∧ minMEGSet.Feasible pathThreeGraph [0, 2] ∧
      (pathThreeGraph, 2) ∈ ConnectedMEGSet := by
  have h01 : pathThreeGraph.induced.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp [pathThreeGraph, Cslib.Complexity.Graph.toSimpleGraph_adj]
  have h12 : pathThreeGraph.induced.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ := by
    simp [pathThreeGraph, Cslib.Complexity.Graph.toSimpleGraph_adj]
  have hconn : pathThreeGraph.induced.Connected := by
    have : Nonempty {v // v ∈ pathThreeGraph.vertices} := ⟨⟨0, by decide⟩⟩
    refine ⟨fun u v => ?_⟩
    have hreach0 : ∀ w : {w // w ∈ pathThreeGraph.vertices},
        pathThreeGraph.induced.Reachable ⟨0, by decide⟩ w := by
      rintro ⟨w, hw⟩
      simp only [pathThreeGraph, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact _root_.SimpleGraph.Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
    exact (hreach0 u).symm.trans (hreach0 v)
  have hmeg : IsMEGSet pathThreeGraph.induced {v | v.1 ∈ ([0, 2] : List ℕ)} := by
    rw [IsMEGSet, PaperLib.SimpleGraph.isMonitoringEdgeGeodeticSet_iff]
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨⟨0, by decide⟩, by decide, ⟨2, by decide⟩, by decide, ?_⟩
      rw [PaperLib.SimpleGraph.monitorsEdge_iff]
      refine ⟨he, h01.reachable.trans h12.reachable, fun p hp => ?_⟩
      have hdist : pathThreeGraph.induced.edist ⟨0, by decide⟩ ⟨2, by decide⟩ = 2 := by
        apply le_antisymm
        · exact _root_.SimpleGraph.edist_le (.cons h01 (.cons h12 .nil))
        · by_contra hlt
          rw [not_le] at hlt
          obtain ⟨q, hq⟩ := _root_.SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
          rw [← hq] at hlt
          have hqlt : q.length < 2 := Nat.cast_lt.1 hlt
          cases q with
          | @cons _ w _ h0w r =>
            cases r with
            | nil =>
              simp [pathThreeGraph, Cslib.Complexity.Graph.toSimpleGraph_adj] at h0w
            | cons _ _ =>
              simp only [_root_.SimpleGraph.Walk.length_cons] at hqlt
              omega
      rw [hdist] at hp
      have hlen : p.length = 2 := Nat.cast_injective hp
      cases p with
      | @cons _ w _ h0w q =>
        cases q with
        | nil => simp at hlen
        | @cons _ z _ hwz r =>
          cases r with
          | nil =>
            obtain ⟨wv, hwm⟩ := w
            have hw1 : wv = 1 := by
              simp only [pathThreeGraph, List.mem_cons, List.not_mem_nil, or_false] at hwm
              rcases hwm with rfl | rfl | rfl <;>
                simp [pathThreeGraph, Cslib.Complexity.Graph.toSimpleGraph_adj] at h0w hwz ⊢
            subst hw1
            simp only [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_nil,
              List.mem_cons, List.not_mem_nil, or_false]
            have hadj : pathThreeGraph.induced.Adj a b := he
            obtain ⟨av, ham⟩ := a
            obtain ⟨bv, hbm⟩ := b
            simp only [pathThreeGraph, List.mem_cons, List.not_mem_nil, or_false] at ham hbm
            rcases ham with rfl | rfl | rfl <;> rcases hbm with rfl | rfl | rfl <;>
              simp [pathThreeGraph, Cslib.Complexity.Graph.toSimpleGraph_adj] at hadj ⊢
          | cons _ _ =>
            simp only [_root_.SimpleGraph.Walk.length_cons] at hlen
            omega
  refine ⟨hconn, ⟨by decide, hmeg⟩, hconn, ?_⟩
  let M : Finset {v // v ∈ pathThreeGraph.vertices} := {⟨0, by decide⟩, ⟨2, by decide⟩}
  refine ⟨M, ?_, by decide⟩
  have hset : (M : Set {v // v ∈ pathThreeGraph.vertices}) = {v | v.1 ∈ ([0, 2] : List ℕ)} := by
    ext ⟨v, hv⟩
    simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Subtype.mk.injEq]
  rwa [hset]

end Papers.arxiv_2506_12021
