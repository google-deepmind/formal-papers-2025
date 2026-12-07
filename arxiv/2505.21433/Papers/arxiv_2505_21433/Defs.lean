module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadym Mallek, Kirill Simonov, "Optimal
   Approximations for the Requirement Cut Problem on Sparse Graph Classes", arXiv:2505.21433,
   https://arxiv.org/abs/2505.21433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MinimumSpanningTree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Requirement Cut on Sparse Graph Classes

This module defines the fundamental combinatorial and optimization objects studied in Mallek and
Simonov, *Optimal Approximations for the Requirement Cut Problem on Sparse Graph Classes*
(`arXiv:2505.21433`, Section 2 and Section 4.1):

- Edge cuts, terminal-group separation, and Requirement Cut instances (`def:RCI`,
  `main.tex:240-247`)
- Steiner trees, minimal Steiner trees, and the minimal Steiner tree count `σ(G, S)`
  (`def:minsteiner`, `main.tex:248-257`)
- Spanning tree counts `τ(G)` via `SimpleGraph.IsSpanningTree` from `CslibFrontier`
- Terminal-clique graphs `G_{S_i}`, bounded `[0, 1]` semi-metrics, the exact integer program
  `IP-Steiner`, and the LP relaxation `Relaxed LP` (`main.tex:387-403`).

All proofs in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section CutsAndInstances

variable {V : Type*}

/-- The number of connected components of `G.deleteEdges C` that contain at least one vertex of
`S`. -/
noncomputable def terminalComponentCount (G : SimpleGraph V) (C : Set (Sym2 V))
    (S : Finset V) : ℕ := by
  classical
  exact (S.image (G.deleteEdges C).connectedComponentMk).card

/-- Evaluation of `terminalComponentCount` as the cardinality of the image of `S` in
`(G.deleteEdges C).ConnectedComponent`. -/
theorem terminalComponentCount_eq_card_image (G : SimpleGraph V) (C : Set (Sym2 V))
    (S : Finset V) [DecidableEq (G.deleteEdges C).ConnectedComponent] :
    terminalComponentCount G C S = (S.image (G.deleteEdges C).connectedComponentMk).card := by
  classical
  unfold terminalComponentCount
  congr 1
  ext x
  simp only [Finset.mem_image]

/-- A cut `C ⊆ G.edgeSet` separates a terminal set `S` when `S` intersects at least two distinct
connected components of `G.deleteEdges C` (`main.tex:240-242`). -/
def Separates (G : SimpleGraph V) (C : Set (Sym2 V)) (S : Finset V) : Prop :=
  C ⊆ G.edgeSet ∧ 2 ≤ terminalComponentCount G C S

/-- Characterization of `Separates`. -/
theorem separates_iff (G : SimpleGraph V) (C : Set (Sym2 V)) (S : Finset V) :
    Separates G C S ↔ C ⊆ G.edgeSet ∧ 2 ≤ terminalComponentCount G C S :=
  Iff.rfl

/-- An undirected Requirement Cut instance (`def:RCI`, `main.tex:244-247`): an undirected graph
`G = (V, E)`, nonnegative edge costs `cost : Sym2 V → ℝ`, `g` terminal sets `terminals i ⊆ V`, and
integer requirements `2 ≤ req i ≤ (terminals i).card`. -/
@[ext]
structure RequirementCutInstance (V : Type*) (g : ℕ) where
  /-- The underlying undirected graph `G = (V, E)`. -/
  G : SimpleGraph V
  /-- The edge cost function `c : E → ℝ≥0`. -/
  cost : Sym2 V → ℝ
  /-- Edge costs are nonnegative. -/
  cost_nonneg : ∀ e, 0 ≤ cost e
  /-- The collection of terminal groups `S₁, …, S_g ⊆ V`. -/
  terminals : Fin g → Finset V
  /-- The separation requirement `r_i` for each terminal group. -/
  req : Fin g → ℕ
  /-- Every requirement is at least `2`. -/
  two_le_req : ∀ i, 2 ≤ req i
  /-- Every requirement is bounded by the cardinality of its terminal set (`main.tex:434`). -/
  req_le_card : ∀ i, req i ≤ (terminals i).card

/-- Total cost `∑ e ∈ C, c e` of a finite edge cut `C`. -/
def cutCost (c : Sym2 V → ℝ) (C : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ C, c e

/-- Formula for `cutCost` as a finite sum over `C`. -/
theorem cutCost_eq_sum (c : Sym2 V → ℝ) (C : Finset (Sym2 V)) :
    cutCost c C = ∑ e ∈ C, c e := by
  rfl

/-- A finite edge set `C` is a feasible solution to a Requirement Cut instance `I` if
`C ⊆ I.G.edgeSet` and every terminal group `I.terminals i` is split into at least `I.req i`
connected components in `I.G.deleteEdges C` (`def:RCI`, `main.tex:244-247`). -/
def IsFeasibleCut {g : ℕ} (I : RequirementCutInstance V g) (C : Finset (Sym2 V)) : Prop :=
  (C : Set (Sym2 V)) ⊆ I.G.edgeSet ∧
    ∀ i : Fin g, I.req i ≤ terminalComponentCount I.G (C : Set (Sym2 V)) (I.terminals i)

/-- Characterization of `IsFeasibleCut`. -/
theorem isFeasibleCut_iff {g : ℕ} (I : RequirementCutInstance V g) (C : Finset (Sym2 V)) :
    IsFeasibleCut I C ↔
      (C : Set (Sym2 V)) ⊆ I.G.edgeSet ∧
        ∀ i : Fin g, I.req i ≤ terminalComponentCount I.G (C : Set (Sym2 V)) (I.terminals i) :=
  by rfl

/-- Every terminal group of a Requirement Cut instance is nonempty. -/
theorem RequirementCutInstance.terminals_nonempty {g : ℕ} (I : RequirementCutInstance V g)
    (i : Fin g) : (I.terminals i).Nonempty := by
  have hpos : 0 < (I.terminals i).card := by
    have h2 := I.two_le_req i
    have hle := I.req_le_card i
    omega
  exact Finset.card_pos.mp hpos

/-- `terminalComponentCount` is bounded above by the cardinality of `S`. -/
theorem terminalComponentCount_le_card (G : SimpleGraph V) (C : Set (Sym2 V)) (S : Finset V) :
    terminalComponentCount G C S ≤ S.card := by
  classical
  unfold terminalComponentCount
  exact Finset.card_image_le

/-- `terminalComponentCount` is positive whenever `S` is nonempty. -/
theorem terminalComponentCount_pos (G : SimpleGraph V) (C : Set (Sym2 V)) {S : Finset V}
    (hS : S.Nonempty) : 0 < terminalComponentCount G C S := by
  classical
  unfold terminalComponentCount
  exact Finset.card_pos.mpr (hS.image _)

/-- Adding more edges to a cut can only increase the number of terminal components. -/
theorem terminalComponentCount_mono {G : SimpleGraph V} {C₁ C₂ : Set (Sym2 V)}
    (hC : C₁ ⊆ C₂) (S : Finset V) :
    terminalComponentCount G C₁ S ≤ terminalComponentCount G C₂ S := by
  classical
  unfold terminalComponentCount
  have hle : G.deleteEdges C₂ ≤ G.deleteEdges C₁ :=
    SimpleGraph.deleteEdges_anti hC
  let f : (G.deleteEdges C₂).ConnectedComponent → (G.deleteEdges C₁).ConnectedComponent :=
    ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hcomp :
      S.image (G.deleteEdges C₁).connectedComponentMk =
        (S.image (G.deleteEdges C₂).connectedComponentMk).image f := by
    rw [Finset.image_image]
    rfl
  rw [hcomp]
  exact Finset.card_image_le

/-- The cut cost is nonnegative when the edge cost function is nonnegative. -/
theorem cutCost_nonneg {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) (C : Finset (Sym2 V)) :
    0 ≤ cutCost c C :=
  Finset.sum_nonneg fun e _ ↦ hc e

end CutsAndInstances

section SteinerAndSpanningTrees

variable {V : Type*}

/-- A subgraph `T` of `G` is an `S`-Steiner tree (`main.tex:248-250`) if `T.coe` is a tree and
every terminal vertex in `S` belongs to `T.verts`. -/
def IsSteinerTree (G : SimpleGraph V) (S : Finset V) (T : G.Subgraph) : Prop :=
  T.coe.IsTree ∧ (S : Set V) ⊆ T.verts

/-- Characterization of `IsSteinerTree`. -/
theorem isSteinerTree_iff (G : SimpleGraph V) (S : Finset V) (T : G.Subgraph) :
    IsSteinerTree G S T ↔ T.coe.IsTree ∧ (S : Set V) ⊆ T.verts :=
  Iff.rfl

/-- An `S`-Steiner tree `T` is minimal (`def:minsteiner`, `main.tex:254-257`) if every leaf
(vertex of degree `1` in `T.coe`) belongs to `S`. -/
def IsMinimalSteinerTree (G : SimpleGraph V) (S : Finset V) (T : G.Subgraph) : Prop :=
  IsSteinerTree G S T ∧
    ∀ v : T.verts, ∀ [Fintype (T.coe.neighborSet v)], T.coe.degree v = 1 → (v : V) ∈ S

/-- Characterization of `IsMinimalSteinerTree`. -/
theorem isMinimalSteinerTree_iff (G : SimpleGraph V) (S : Finset V) (T : G.Subgraph) :
    IsMinimalSteinerTree G S T ↔
      IsSteinerTree G S T ∧
        ∀ v : T.verts, ∀ [Fintype (T.coe.neighborSet v)], T.coe.degree v = 1 → (v : V) ∈ S :=
  Iff.rfl

/-- The length `∑ᶠ e ∈ T.edgeSet, d e` of a Steiner tree `T` under an edge-length function `d`
(`main.tex:252`). -/
noncomputable def steinerTreeLength {G : SimpleGraph V} (T : G.Subgraph)
    (d : Sym2 V → ℝ) : ℝ :=
  ∑ᶠ e ∈ T.edgeSet, d e

/-- For finite `T.edgeSet`, `steinerTreeLength` is the finite sum over `T.edgeSet.toFinset`. -/
theorem steinerTreeLength_eq_sum {G : SimpleGraph V} (T : G.Subgraph) [Fintype T.edgeSet]
    (d : Sym2 V → ℝ) :
    steinerTreeLength T d = ∑ e ∈ T.edgeSet.toFinset, d e := by
  unfold steinerTreeLength
  simpa only [Set.coe_toFinset] using finsum_mem_coe_finset d T.edgeSet.toFinset

/-- The number `τ(G)` of distinct spanning trees of `G` (`main.tex:263`). -/
noncomputable def spanningTreeCount (G : SimpleGraph V) : ℕ :=
  Nat.card {T : SimpleGraph V // G.IsSpanningTree T}

/-- Expression of `spanningTreeCount` as `Nat.card`. -/
theorem spanningTreeCount_eq_natCard (G : SimpleGraph V) :
    spanningTreeCount G = Nat.card {T : SimpleGraph V // G.IsSpanningTree T} := by
  rfl

/-- The number of distinct minimal `S`-Steiner trees in `G`. -/
noncomputable def minimalSteinerTreeCount (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card {T : G.Subgraph // IsMinimalSteinerTree G S T}

/-- Expression of `minimalSteinerTreeCount` as `Nat.card`. -/
theorem minimalSteinerTreeCount_eq_natCard (G : SimpleGraph V) (S : Finset V) :
    minimalSteinerTreeCount G S = Nat.card {T : G.Subgraph // IsMinimalSteinerTree G S T} := by
  rfl

/-- The total number `σ(G, S)` of minimal Steiner trees across all terminal groups
`S₁, …, S_g` (`def:minsteiner`, `main.tex:256`, `main.tex:633`). -/
noncomputable def sigma {g : ℕ} (G : SimpleGraph V) (S : Fin g → Finset V) : ℕ :=
  ∑ i : Fin g, minimalSteinerTreeCount G (S i)

/-- Expression of `sigma` as a sum over terminal groups. -/
theorem sigma_eq_sum {g : ℕ} (G : SimpleGraph V) (S : Fin g → Finset V) :
    sigma G S = ∑ i : Fin g, minimalSteinerTreeCount G (S i) := by
  rfl

/-- Every minimal Steiner tree is in particular a Steiner tree. -/
theorem IsMinimalSteinerTree.isSteinerTree {G : SimpleGraph V} {S : Finset V} {T : G.Subgraph}
    (hT : IsMinimalSteinerTree G S T) : IsSteinerTree G S T :=
  hT.1

/-- The underlying graph `T.coe` of an `S`-Steiner tree is a tree. -/
theorem IsSteinerTree.isTree {G : SimpleGraph V} {S : Finset V} {T : G.Subgraph}
    (hT : IsSteinerTree G S T) : T.coe.IsTree :=
  hT.1

/-- Every terminal vertex in `S` lies in `T.verts` for an `S`-Steiner tree `T`. -/
theorem IsSteinerTree.subset_verts {G : SimpleGraph V} {S : Finset V} {T : G.Subgraph}
    (hT : IsSteinerTree G S T) : (S : Set V) ⊆ T.verts :=
  hT.2

/-- Every leaf of a minimal `S`-Steiner tree belongs to `S`. -/
theorem IsMinimalSteinerTree.mem_of_degree_eq_one {G : SimpleGraph V} {S : Finset V}
    {T : G.Subgraph} (hT : IsMinimalSteinerTree G S T) (v : T.verts)
    [Fintype (T.coe.neighborSet v)] (hdeg : T.coe.degree v = 1) : (v : V) ∈ S :=
  hT.2 v hdeg

end SteinerAndSpanningTrees

section CliqueGraphAndLP

variable {V : Type*}

/-- The modified graph `G_S = (V, E_S)` obtained from `G` by adding edges between all distinct
pairs of vertices in `S`, making `S` a clique (`main.tex:387`, `lem:ILP`). -/
def cliqueGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {e | ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ e = s(u, v)}

/-- Adjacency characterization for `cliqueGraph G S`. -/
theorem cliqueGraph_adj_iff (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (cliqueGraph G S).Adj u v ↔ G.Adj u v ∨ (u ∈ S ∧ v ∈ S ∧ u ≠ v) := by
  unfold cliqueGraph
  simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, ne_eq]
  constructor
  · rintro (h | ⟨⟨a, ha, b, hb, hab, heq⟩, hne⟩)
    · exact Or.inl h
    · right
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha, hb, hne⟩
      · exact ⟨hb, ha, hne⟩
  · rintro (h | ⟨hu, hv, hne⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨u, hu, v, hv, hne, rfl⟩, hne⟩

/-- The original graph `G` is a subgraph of `cliqueGraph G S`. -/
theorem le_cliqueGraph (G : SimpleGraph V) (S : Finset V) : G ≤ cliqueGraph G S :=
  le_sup_left

/-- A `[0, 1]`-valued symmetric semi-metric `d : V → V → ℝ` satisfying `d(u, u) = 0`, symmetry,
`0 ≤ d(u, v) ≤ 1`, and the triangle inequality (`main.tex:400-401`). -/
structure IsBoundedSemiMetric (d : V → V → ℝ) : Prop where
  /-- Zero distance on the diagonal. -/
  self_eq_zero : ∀ u, d u u = 0
  /-- Symmetry of distances. -/
  symm : ∀ u v, d u v = d v u
  /-- Distances are nonnegative. -/
  nonneg : ∀ u v, 0 ≤ d u v
  /-- Distances are at most `1`. -/
  le_one : ∀ u v, d u v ≤ 1
  /-- Triangle inequality. -/
  triangle : ∀ u v w, d u w ≤ d u v + d v w

/-- Lift a distance function `d : V → V → ℝ` symmetrically to unordered vertex pairs
`Sym2 V → ℝ`. -/
noncomputable def sym2Dist (d : V → V → ℝ) (e : Sym2 V) : ℝ :=
  e.lift ⟨fun u v ↦ (d u v + d v u) / 2, fun u v ↦ by dsimp only; rw [add_comm]⟩

/-- Evaluation of `sym2Dist` on a symmetric function `d`. -/
theorem sym2Dist_mk_of_symm {d : V → V → ℝ} (hsym : ∀ u v, d u v = d v u) (u v : V) :
    sym2Dist d s(u, v) = d u v := by
  unfold sym2Dist
  simp only [Sym2.lift_mk]
  rw [hsym v u]
  linarith

/-- Evaluation of `sym2Dist` on a bounded semi-metric. -/
theorem IsBoundedSemiMetric.sym2Dist_mk {d : V → V → ℝ} (hd : IsBoundedSemiMetric d) (u v : V) :
    sym2Dist d s(u, v) = d u v :=
  sym2Dist_mk_of_symm hd.symm u v

/-- Every edge value of `sym2Dist d` lies in `[0, 1]` for a bounded semi-metric `d`. -/
theorem IsBoundedSemiMetric.sym2Dist_mem_Icc {d : V → V → ℝ} (hd : IsBoundedSemiMetric d)
    (e : Sym2 V) : sym2Dist d e ∈ Set.Icc (0 : ℝ) 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [hd.sym2Dist_mk]
    exact ⟨hd.nonneg u v, hd.le_one u v⟩

/-- The rescaled metric `d'(u, v) = min (2 * d(u, v)) 1` used in `main.tex:408-411`. -/
def scaledMetric (d : V → V → ℝ) (u v : V) : ℝ :=
  min (2 * d u v) 1

/-- Pointwise evaluation of `scaledMetric`. -/
theorem scaledMetric_apply (d : V → V → ℝ) (u v : V) :
    scaledMetric d u v = min (2 * d u v) 1 := by
  rfl

/-- Rescaling a bounded semi-metric by `min (2 * ·) 1` preserves `IsBoundedSemiMetric`. -/
theorem IsBoundedSemiMetric.scaledMetric {d : V → V → ℝ} (hd : IsBoundedSemiMetric d) :
    IsBoundedSemiMetric (scaledMetric d) where
  self_eq_zero u := by
    simp [scaledMetric_apply, hd.self_eq_zero u]
  symm u v := by
    simp [scaledMetric_apply, hd.symm u v]
  nonneg u v := le_min (by linarith [hd.nonneg u v]) zero_le_one
  le_one u v := min_le_right _ _
  triangle u v w := by
    simp only [scaledMetric_apply]
    have htri := hd.triangle u v w
    have h1 := hd.nonneg u v
    have h2 := hd.nonneg v w
    rcases le_total (2 * d u v) 1 with huv | huv <;>
      rcases le_total (2 * d v w) 1 with hvw | hvw
    · rw [min_eq_left huv, min_eq_left hvw]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_left huv, min_eq_right hvw]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right huv, min_eq_left hvw]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right huv, min_eq_right hvw]
      exact (min_le_right _ _).trans (by linarith)

/-- The canonical `{0, 1}`-valued cut semi-metric associated with an edge cut `C ⊆ G.edgeSet`:
`cutMetric G C u v = 0` if `u` and `v` lie in the same connected component of `G.deleteEdges C`,
and `1` otherwise. -/
noncomputable def cutMetric (G : SimpleGraph V) (C : Set (Sym2 V)) (u v : V) : ℝ := by
  classical
  exact if (G.deleteEdges C).Reachable u v then 0 else 1

/-- Evaluation of `cutMetric` when two vertices are reachable in `G.deleteEdges C`. -/
theorem cutMetric_eq_zero_of_reachable {G : SimpleGraph V} {C : Set (Sym2 V)} {u v : V}
    (h : (G.deleteEdges C).Reachable u v) : cutMetric G C u v = 0 := by
  classical
  simp [cutMetric, h]

/-- Evaluation of `cutMetric` when two vertices are not reachable in `G.deleteEdges C`. -/
theorem cutMetric_eq_one_of_not_reachable {G : SimpleGraph V} {C : Set (Sym2 V)} {u v : V}
    (h : ¬(G.deleteEdges C).Reachable u v) : cutMetric G C u v = 1 := by
  classical
  simp [cutMetric, h]

/-- `cutMetric G C` is always a `{0, 1}`-valued bounded semi-metric. -/
theorem cutMetric_isBoundedSemiMetric (G : SimpleGraph V) (C : Set (Sym2 V)) :
    IsBoundedSemiMetric (cutMetric G C) where
  self_eq_zero u := cutMetric_eq_zero_of_reachable (Reachable.refl u)
  symm u v := by
    by_cases h : (G.deleteEdges C).Reachable u v
    · rw [cutMetric_eq_zero_of_reachable h, cutMetric_eq_zero_of_reachable h.symm]
    · rw [cutMetric_eq_one_of_not_reachable h,
        cutMetric_eq_one_of_not_reachable (fun hr ↦ h hr.symm)]
  nonneg u v := by
    by_cases h : (G.deleteEdges C).Reachable u v
    · rw [cutMetric_eq_zero_of_reachable h]
    · rw [cutMetric_eq_one_of_not_reachable h]
      exact zero_le_one
  le_one u v := by
    by_cases h : (G.deleteEdges C).Reachable u v
    · rw [cutMetric_eq_zero_of_reachable h]
      exact zero_le_one
    · rw [cutMetric_eq_one_of_not_reachable h]
  triangle u v w := by
    by_cases huv : (G.deleteEdges C).Reachable u v
    · rw [cutMetric_eq_zero_of_reachable huv, zero_add]
      by_cases hvw : (G.deleteEdges C).Reachable v w
      · rw [cutMetric_eq_zero_of_reachable hvw, cutMetric_eq_zero_of_reachable (huv.trans hvw)]
      · rw [cutMetric_eq_one_of_not_reachable hvw]
        by_cases huw : (G.deleteEdges C).Reachable u w
        · rw [cutMetric_eq_zero_of_reachable huw]; exact zero_le_one
        · rw [cutMetric_eq_one_of_not_reachable huw]
    · rw [cutMetric_eq_one_of_not_reachable huv]
      have hvw0 : 0 ≤ cutMetric G C v w := by
        by_cases h : (G.deleteEdges C).Reachable v w
        · rw [cutMetric_eq_zero_of_reachable h]
        · rw [cutMetric_eq_one_of_not_reachable h]; exact zero_le_one
      have huw1 : cutMetric G C u w ≤ 1 := by
        by_cases h : (G.deleteEdges C).Reachable u w
        · rw [cutMetric_eq_zero_of_reachable h]; exact zero_le_one
        · rw [cutMetric_eq_one_of_not_reachable h]
      linarith

/-- Feasibility for the repaired LP relaxation `Relaxed LP` (`main.tex:397-402`, following
Nagarajan–Ravi 2010): `d` is a `[0, 1]`-valued semi-metric on `V` such that for every terminal
group `S_i`, every spanning tree `T` of the terminal clique `K_{S_i}` has total `d`-length at
least `r_i - 1`. (See `IsLiteralRelaxedLPFeasible` for the literal `G_{S_i}` wording printed at
`main.tex:399`.) -/
def IsRelaxedLPFeasible {g : ℕ} (I : RequirementCutInstance V g) (d : V → V → ℝ) : Prop :=
  IsBoundedSemiMetric d ∧
    ∀ i : Fin g, ∀ T : SimpleGraph (I.terminals i), T.IsTree →
      ((I.req i - 1 : ℕ) : ℝ) ≤
        ∑ᶠ e ∈ T.edgeSet, sym2Dist d (Sym2.map Subtype.val e)

/-- Characterization of `IsRelaxedLPFeasible`. -/
theorem isRelaxedLPFeasible_iff {g : ℕ} (I : RequirementCutInstance V g) (d : V → V → ℝ) :
    IsRelaxedLPFeasible I d ↔
      IsBoundedSemiMetric d ∧
        ∀ i : Fin g, ∀ T : SimpleGraph (I.terminals i), T.IsTree →
          ((I.req i - 1 : ℕ) : ℝ) ≤
            ∑ᶠ e ∈ T.edgeSet, sym2Dist d (Sym2.map Subtype.val e) :=
  by rfl

/-- The linear program objective value `∑ᶠ e ∈ G.edgeSet, c_e * d_e` (`main.tex:398`). -/
noncomputable def lpObj {g : ℕ} (I : RequirementCutInstance V g) (d : V → V → ℝ) : ℝ :=
  ∑ᶠ e ∈ I.G.edgeSet, I.cost e * sym2Dist d e

/-- For finite `I.G.edgeSet`, `lpObj` equals the finite sum over `I.G.edgeFinset`. -/
theorem lpObj_eq_sum {g : ℕ} (I : RequirementCutInstance V g) [Fintype I.G.edgeSet]
    (d : V → V → ℝ) :
    lpObj I d = ∑ e ∈ I.G.edgeFinset, I.cost e * sym2Dist d e := by
  unfold lpObj
  rw [← I.G.coe_edgeFinset, finsum_mem_coe_finset]

/-- Optimality of a feasible solution `d` to `Relaxed LP`. -/
def IsRelaxedLPOptimal {g : ℕ} (I : RequirementCutInstance V g) (d : V → V → ℝ) : Prop :=
  IsRelaxedLPFeasible I d ∧ ∀ d', IsRelaxedLPFeasible I d' → lpObj I d ≤ lpObj I d'

/-- Characterization of `IsRelaxedLPOptimal`. -/
theorem isRelaxedLPOptimal_iff {g : ℕ} (I : RequirementCutInstance V g) (d : V → V → ℝ) :
    IsRelaxedLPOptimal I d ↔
      IsRelaxedLPFeasible I d ∧ ∀ d', IsRelaxedLPFeasible I d' → lpObj I d ≤ lpObj I d' :=
  by rfl

/-- Literal feasibility for `Relaxed LP` as printed in `main.tex:397-402`: `d` is a
`[0, 1]`-valued semi-metric on `V` such that for every terminal group `S_i`, every spanning tree
`T` of `G_{S_i} = cliqueGraph I.G (I.terminals i)` has total `d`-length at least `r_i - 1`. -/
def IsLiteralRelaxedLPFeasible {g : ℕ} (I : RequirementCutInstance V g) (d : V → V → ℝ) :
    Prop :=
  IsBoundedSemiMetric d ∧
    ∀ i : Fin g, ∀ T : SimpleGraph V, (cliqueGraph I.G (I.terminals i)).IsSpanningTree T →
      ((I.req i - 1 : ℕ) : ℝ) ≤ ∑ᶠ e ∈ T.edgeSet, sym2Dist d e

/-- Characterization of `IsLiteralRelaxedLPFeasible`. -/
theorem isLiteralRelaxedLPFeasible_iff {g : ℕ} (I : RequirementCutInstance V g)
    (d : V → V → ℝ) :
    IsLiteralRelaxedLPFeasible I d ↔
      IsBoundedSemiMetric d ∧
        ∀ i : Fin g, ∀ T : SimpleGraph V,
          (cliqueGraph I.G (I.terminals i)).IsSpanningTree T →
          ((I.req i - 1 : ℕ) : ℝ) ≤ ∑ᶠ e ∈ T.edgeSet, sym2Dist d e :=
  by rfl

/-- Optimality of a feasible solution `d` to the literal `Relaxed LP` (`main.tex:397-402`). -/
def IsLiteralRelaxedLPOptimal {g : ℕ} (I : RequirementCutInstance V g) (d : V → V → ℝ) :
    Prop :=
  IsLiteralRelaxedLPFeasible I d ∧
    ∀ d', IsLiteralRelaxedLPFeasible I d' → lpObj I d ≤ lpObj I d'

/-- Characterization of `IsLiteralRelaxedLPOptimal`. -/
theorem isLiteralRelaxedLPOptimal_iff {g : ℕ} (I : RequirementCutInstance V g)
    (d : V → V → ℝ) :
    IsLiteralRelaxedLPOptimal I d ↔
      IsLiteralRelaxedLPFeasible I d ∧
        ∀ d', IsLiteralRelaxedLPFeasible I d' → lpObj I d ≤ lpObj I d' :=
  by rfl

/-- Feasibility for the integer program `IP-Steiner` on the complete graph `G_V = ⊤`
(`main.tex:389-394`), where all added `0`-cost edges outside `I.G.edgeSet` are included in the
cut by default (`main.tex:448`). -/
def IsIPSteinerFeasible {g : ℕ} (I : RequirementCutInstance V g) (C : Finset (Sym2 V)) : Prop :=
  (C : Set (Sym2 V)) ⊆ I.G.edgeSet ∧
    ∀ i : Fin g, ∀ T : (⊤ : SimpleGraph V).Subgraph,
      IsSteinerTree (⊤ : SimpleGraph V) (I.terminals i) T →
      I.req i - 1 ≤ (T.edgeSet ∩ ((C : Set (Sym2 V)) ∪ I.G.edgeSetᶜ)).ncard

/-- Characterization of `IsIPSteinerFeasible`. -/
theorem isIPSteinerFeasible_iff {g : ℕ} (I : RequirementCutInstance V g) (C : Finset (Sym2 V)) :
    IsIPSteinerFeasible I C ↔
      (C : Set (Sym2 V)) ⊆ I.G.edgeSet ∧
        ∀ i : Fin g, ∀ T : (⊤ : SimpleGraph V).Subgraph,
          IsSteinerTree (⊤ : SimpleGraph V) (I.terminals i) T →
          I.req i - 1 ≤ (T.edgeSet ∩ ((C : Set (Sym2 V)) ∪ I.G.edgeSetᶜ)).ncard :=
  by rfl

end CliqueGraphAndLP

end Papers.arxiv_2505_21433
