module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Buslov, "Splitting a graph by a
   given partition of the set of vertices based on the minimum weight of the induced trees",
   arXiv:2507.11909 (v2) (2025-09-21), https://arxiv.org/abs/2507.11909v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11909.MinimalPrincipals
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Undirected Graph Splitting and Potential Barriers (§3.1–3.3)

Formalization of Subsections 3.1–3.2 and the symmetric-digraph bridge of Subsection 3.3 from
V. A. Buslov, *Splitting a graph by a given partition of the set of vertices based on the minimum
weight of the induced trees* (`Splitting.tex`, `arXiv:2507.11909v2`):

* **§3.1 Definitions for undirected graphs**: `undirectedEdgeWeight`, `undirectedTotalWeight`
  (`Eq. vesp`), `kSimpleForests` (`F^k`), `minKSimpleForests` (`tilde F^k`),
  `SimpleSubgraph.IsSubsetTree` (`T_D`), `undirectedSubsetTreeWeight` (`nu_D`, `Eq. nu`),
  `SimpleSubgraph.IsPartitionEdgeTree` (`T_{XY}`), `undirectedPartitionEdgeTreeWeight` (`nu_{XY}`),
  and `undirectedOutSubsetTreeWeight` (`nu^circ_X`).
* **§3.2 Splitting an undirected graph**: `IsUndirectedTreeDivisibleBy`, `undirectedSplittingGraph`
  (`Phi|aleph`), `undirectedSplittingWeight` (`phi^aleph_{XY} = nu_{XY} - nu_X`, `Eq. weip`),
  `undirectedPartitionEdgeTreeWeight_eq` (`Eq. xy`), `undirectedSplittingWeight_eq_inf`
  (`Eq. weip'`), symmetry `undirectedSplittingWeight_symm`, reflexive loop weight
  `undirectedLoopWeight` (`Eq. loop`), and potential-barrier digraph weight
  `potentialBarrierWeight` (`Eq. 20`).
* **§3.3 Symmetric digraph lift `vec Phi`**: `SimpleGraph.toDigraph` and the weight identities
  relating undirected subset/partition-edge tree weights and splitting weights to `Phi.toDigraph`
  (`Eq. 21`).
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2507_11909

section UndirectedDefinitions

variable {V : Type*}

/-- Symmetrized edge-weight evaluator on `Sym2 V` agreeing with `φ u v` whenever `φ` is
symmetric. -/
noncomputable def symmEdgeFun (φ : V → V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (φ u v + φ v u) / 2, fun u v ↦ by ring⟩

@[simp]
theorem symmEdgeFun_mk_of_symm {φ : V → V → ℝ}
    (hφ : ∀ u v, φ u v = φ v u) (u v : V) :
    symmEdgeFun φ s(u, v) = φ u v := by
  simp [symmEdgeFun, hφ u v]

/-- Edge weight `Υ^G_S` of a subgraph `G : Φ.Subgraph` restricted to edges with both endpoints in
`S : Set V` (`Eq. vesp` in §3.1 line 884). -/
@[expose] noncomputable def undirectedEdgeWeight [Fintype V] {Φ : SimpleGraph V}
    (G : Φ.Subgraph) (φ : V → V → ℝ) (S : Set V) : ℝ :=
  @Finset.sum (Sym2 V) ℝ _
    (@Finset.filter (Sym2 V) (fun e : Sym2 V ↦ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S)
      (Classical.decPred _) Finset.univ)
    (symmEdgeFun φ)

/-- Total edge weight `Υ^G = Υ^G_V` of a subgraph `G : Φ.Subgraph` (`Eq. vesp`). -/
@[expose] noncomputable def undirectedTotalWeight [Fintype V] {Φ : SimpleGraph V}
    (G : Φ.Subgraph) (φ : V → V → ℝ) : ℝ :=
  undirectedEdgeWeight G φ Set.univ

lemma undirectedEdgeWeight_def [Fintype V] {Φ : SimpleGraph V} (G : Φ.Subgraph)
    (φ : V → V → ℝ) (S : Set V) :
    undirectedEdgeWeight G φ S =
      @Finset.sum (Sym2 V) ℝ _
        (@Finset.filter (Sym2 V) (fun e : Sym2 V ↦ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S)
          (Classical.decPred _) Finset.univ)
        (symmEdgeFun φ) := rfl

lemma undirectedTotalWeight_def [Fintype V] {Φ : SimpleGraph V} (G : Φ.Subgraph) (φ : V → V → ℝ) :
    undirectedTotalWeight G φ = undirectedEdgeWeight G φ Set.univ := rfl

/-- The set `F^k(Φ)` of spanning forests of `Φ` consisting of `k` connected components
(§3.1 line 888). -/
@[expose] def kSimpleForests (Φ : SimpleGraph V) (k : ℕ) : Set Φ.Subgraph :=
  {F : Φ.Subgraph | F.verts = Set.univ ∧ F.coe.IsAcyclic ∧ Nat.card F.coe.ConnectedComponent = k}

/-- The set `tilde F^k(Φ)` of minimum-weight spanning `k`-forests of `Φ` (§3.1 line 888). -/
@[expose] def minKSimpleForests [Fintype V] (Φ : SimpleGraph V) (φ : V → V → ℝ) (k : ℕ) :
    Set Φ.Subgraph :=
  {F ∈ kSimpleForests Φ k |
    ∀ G ∈ kSimpleForests Φ k, undirectedTotalWeight F φ ≤ undirectedTotalWeight G φ}

@[simp, grind =]
theorem mem_kSimpleForests_iff {Φ : SimpleGraph V} {k : ℕ} {F : Φ.Subgraph} :
    F ∈ kSimpleForests Φ k ↔
      F.verts = Set.univ ∧ F.coe.IsAcyclic ∧ Nat.card F.coe.ConnectedComponent = k := .rfl

@[simp, grind =]
theorem mem_minKSimpleForests_iff [Fintype V] {Φ : SimpleGraph V} {φ : V → V → ℝ} {k : ℕ}
    {F : Φ.Subgraph} :
    F ∈ minKSimpleForests Φ φ k ↔
      F ∈ kSimpleForests Φ k ∧
        ∀ G ∈ kSimpleForests Φ k, undirectedTotalWeight F φ ≤ undirectedTotalWeight G φ := .rfl

/-- `T ∈ T_D(Φ)` if `T : Φ.Subgraph` is a tree with vertex set `D` (§3.1 line 890). -/
@[expose] def SimpleSubgraph.IsSubsetTree {Φ : SimpleGraph V} (T : Φ.Subgraph) (D : Set V) : Prop :=
  T.verts = D ∧ T.coe.IsTree

lemma SimpleSubgraph.isSubsetTree_def {Φ : SimpleGraph V} (T : Φ.Subgraph) (D : Set V) :
    SimpleSubgraph.IsSubsetTree T D = (T.verts = D ∧ T.coe.IsTree) := rfl

@[simp, grind =]
theorem SimpleSubgraph.isSubsetTree_iff {Φ : SimpleGraph V} {T : Φ.Subgraph} {D : Set V} :
    SimpleSubgraph.IsSubsetTree T D ↔ T.verts = D ∧ T.coe.IsTree := .rfl

/-- `T ∈ T_{XY}(Φ)` if `T : Φ.Subgraph` contains `X`, induces a tree on `X`, has
`|V(T)| = |X| + 1`, meets `Y`, and is itself a tree (§3.1 line 898). -/
@[expose] def SimpleSubgraph.IsPartitionEdgeTree {Φ : SimpleGraph V} (T : Φ.Subgraph)
    (X Y : Set V) : Prop :=
  X ⊆ T.verts ∧
    SimpleSubgraph.IsSubsetTree (T.induce X) X ∧
    T.verts.ncard = X.ncard + 1 ∧
    (T.verts ∩ Y).Nonempty ∧
    T.coe.IsTree

lemma SimpleSubgraph.isPartitionEdgeTree_def {Φ : SimpleGraph V} (T : Φ.Subgraph) (X Y : Set V) :
    SimpleSubgraph.IsPartitionEdgeTree T X Y =
      (X ⊆ T.verts ∧
        SimpleSubgraph.IsSubsetTree (T.induce X) X ∧
        T.verts.ncard = X.ncard + 1 ∧
        (T.verts ∩ Y).Nonempty ∧
        T.coe.IsTree) := rfl

@[simp, grind =]
theorem SimpleSubgraph.isPartitionEdgeTree_iff {Φ : SimpleGraph V} {T : Φ.Subgraph}
    {X Y : Set V} :
    SimpleSubgraph.IsPartitionEdgeTree T X Y ↔
      X ⊆ T.verts ∧
        SimpleSubgraph.IsSubsetTree (T.induce X) X ∧
        T.verts.ncard = X.ncard + 1 ∧
        (T.verts ∩ Y).Nonempty ∧
        T.coe.IsTree := .rfl

/-- Canonical finite representation of `Φ.Subgraph` as a subtype of `Finset V × SimpleGraph V`. -/
noncomputable scoped instance instFintypeSimpleSubgraph [Fintype V] (Φ : SimpleGraph V) :
    Fintype Φ.Subgraph := by
  classical
  refine Fintype.ofEquiv
    {p : Finset V × SimpleGraph V //
      p.2 ≤ Φ ∧ (∀ u v, p.2.Adj u v → u ∈ p.1) ∧ (∀ u v, p.2.Adj u v → v ∈ p.1)}
    { toFun := fun ⟨⟨vs, G⟩, hle, hfst, _⟩ ↦
        ⟨vs, G.Adj, fun h ↦ hle h, fun h ↦ hfst _ _ h, ⟨fun _ _ h ↦ h.symm⟩⟩
      invFun := fun T ↦
        ⟨⟨T.verts.toFinset, T.spanningCoe⟩,
          fun _ _ h ↦ T.adj_sub h,
          fun _ _ h ↦ Set.mem_toFinset.mpr (T.edge_vert h),
          fun _ _ h ↦ Set.mem_toFinset.mpr (T.edge_vert h.symm)⟩
      left_inv := by
        rintro ⟨⟨vs, G⟩, hle, hfst, hsnd⟩
        apply Subtype.ext; ext <;> simp
      right_inv := by
        intro T; ext u <;> simp }

/-- Finite set of trees in `T_D(Φ)`. -/
@[expose] noncomputable def undirectedSubsetTreeFinset [Fintype V] (Φ : SimpleGraph V) (D : Set V) :
    Finset Φ.Subgraph := by
  classical exact Finset.univ.filter fun T ↦ SimpleSubgraph.IsSubsetTree T D

/-- Finite set of trees in `T_{XY}(Φ)`. -/
@[expose] noncomputable def undirectedPartitionEdgeTreeFinset [Fintype V] (Φ : SimpleGraph V)
    (X Y : Set V) : Finset Φ.Subgraph := by
  classical exact Finset.univ.filter fun T ↦ SimpleSubgraph.IsPartitionEdgeTree T X Y

@[simp]
theorem mem_undirectedSubsetTreeFinset [Fintype V] {Φ : SimpleGraph V} {D : Set V}
    {T : Φ.Subgraph} :
    T ∈ undirectedSubsetTreeFinset Φ D ↔ SimpleSubgraph.IsSubsetTree T D := by
  classical simp [undirectedSubsetTreeFinset]

@[simp]
theorem mem_undirectedPartitionEdgeTreeFinset [Fintype V] {Φ : SimpleGraph V} {X Y : Set V}
    {T : Φ.Subgraph} :
    T ∈ undirectedPartitionEdgeTreeFinset Φ X Y ↔ SimpleSubgraph.IsPartitionEdgeTree T X Y := by
  classical simp [undirectedPartitionEdgeTreeFinset]

/-- Minimum weight `ν_D(Φ) = inf_{T ∈ T_D} Υ^T` in `WithTop ℝ` (`Eq. nu` in §3.1 line 893). -/
@[expose] noncomputable def undirectedSubsetTreeWeight [Fintype V] (Φ : SimpleGraph V)
    (φ : V → V → ℝ) (D : Set V) : WithTop ℝ :=
  (undirectedSubsetTreeFinset Φ D).inf fun T ↦ (undirectedTotalWeight T φ : WithTop ℝ)

/-- Minimum weight `ν_{XY}(Φ) = inf_{T ∈ T_{XY}} Υ^T` in `WithTop ℝ` (§3.1 line 898). -/
@[expose] noncomputable def undirectedPartitionEdgeTreeWeight [Fintype V] (Φ : SimpleGraph V)
    (φ : V → V → ℝ) (X Y : Set V) : WithTop ℝ :=
  (undirectedPartitionEdgeTreeFinset Φ X Y).inf fun T ↦ (undirectedTotalWeight T φ : WithTop ℝ)

/-- Minimum weight `ν^circ_X(Φ) = inf_{Y ∈ P \ {X}} ν_{XY}` in `WithTop ℝ` (§3.1 line 900). -/
@[expose] noncomputable def undirectedOutSubsetTreeWeight [Fintype V] [DecidableEq V]
    (Φ : SimpleGraph V) (φ : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V))
    (X : Finset V) : WithTop ℝ :=
  (P.parts.erase X).inf fun Y ↦ undirectedPartitionEdgeTreeWeight Φ φ (X : Set V) (Y : Set V)

lemma undirectedSubsetTreeWeight_def [Fintype V] (Φ : SimpleGraph V) (φ : V → V → ℝ) (D : Set V) :
    undirectedSubsetTreeWeight Φ φ D =
      (undirectedSubsetTreeFinset Φ D).inf fun T ↦ (undirectedTotalWeight T φ : WithTop ℝ) := rfl

lemma undirectedPartitionEdgeTreeWeight_def [Fintype V] (Φ : SimpleGraph V) (φ : V → V → ℝ)
    (X Y : Set V) :
    undirectedPartitionEdgeTreeWeight Φ φ X Y =
      (undirectedPartitionEdgeTreeFinset Φ X Y).inf fun T ↦
        (undirectedTotalWeight T φ : WithTop ℝ) := rfl

theorem undirectedSubsetTreeWeight_le_of_mem [Fintype V] {Φ : SimpleGraph V} {φ : V → V → ℝ}
    {D : Set V} {T : Φ.Subgraph} (hT : SimpleSubgraph.IsSubsetTree T D) :
    undirectedSubsetTreeWeight Φ φ D ≤ (undirectedTotalWeight T φ : WithTop ℝ) :=
  Finset.inf_le (mem_undirectedSubsetTreeFinset.mpr hT)

theorem undirectedPartitionEdgeTreeWeight_le_of_mem [Fintype V] {Φ : SimpleGraph V}
    {φ : V → V → ℝ} {X Y : Set V} {T : Φ.Subgraph}
    (hT : SimpleSubgraph.IsPartitionEdgeTree T X Y) :
    undirectedPartitionEdgeTreeWeight Φ φ X Y ≤ (undirectedTotalWeight T φ : WithTop ℝ) :=
  Finset.inf_le (mem_undirectedPartitionEdgeTreeFinset.mpr hT)

end UndirectedDefinitions

section UndirectedSplittingAndDigraphView

variable {V : Type*}

/-- Viewing an undirected graph `Φ : SimpleGraph V` as a symmetric digraph `vec Φ`
(§3.3 line 950). -/
@[expose] def SimpleGraph.toDigraph (Φ : SimpleGraph V) : Digraph V where
  Adj := Φ.Adj

theorem SimpleGraph.toDigraph_adj {Φ : SimpleGraph V} (u v : V) :
    Φ.toDigraph.Adj u v ↔ Φ.Adj u v := .rfl

/-- An undirected graph `Φ` is *tree-divisible* by partition `P` if `T_X(Φ)` is nonempty for every
`X ∈ P.parts` (§3.2 line 907). -/
@[expose] def IsUndirectedTreeDivisibleBy [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ X ∈ P.parts, ∃ T : Φ.Subgraph, SimpleSubgraph.IsSubsetTree T (X : Set V)

/-- Undirected splitting graph `Φ|ℵ = Φ^ℵ : SimpleGraph P.parts` (§3.2 line 907): distinct parts
`X ≠ Y` are adjacent iff `T_{XY}(Φ) ≠ ∅` (equivalently `T_{YX}(Φ) ≠ ∅`). -/
@[expose] def undirectedSplittingGraph [Fintype V] [DecidableEq V] (Φ : SimpleGraph V)
    (P : Finpartition (Finset.univ : Finset V)) : SimpleGraph P.parts where
  Adj X Y := X ≠ Y ∧
    ((∃ T : Φ.Subgraph, SimpleSubgraph.IsPartitionEdgeTree T (X.1 : Set V) (Y.1 : Set V)) ∨
     (∃ T : Φ.Subgraph, SimpleSubgraph.IsPartitionEdgeTree T (Y.1 : Set V) (X.1 : Set V)))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Splitting edge weight `φ^ℵ_{XY} = ν_{XY} - ν_X` (`Eq. weip` in §3.2 line 914), zero off edges
of `Φ|ℵ`. -/
@[expose] noncomputable def undirectedSplittingWeight [Fintype V] [DecidableEq V]
    (Φ : SimpleGraph V) (φ : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V))
    (X Y : P.parts) : ℝ := by
  classical
  exact if h : (undirectedSplittingGraph Φ P).Adj X Y ∧
      undirectedPartitionEdgeTreeWeight Φ φ (X.1 : Set V) (Y.1 : Set V) ≠ ⊤ ∧
      undirectedSubsetTreeWeight Φ φ (X.1 : Set V) ≠ ⊤ then
    (undirectedPartitionEdgeTreeWeight Φ φ (X.1 : Set V) (Y.1 : Set V)).untop h.2.1 -
      (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop h.2.2
  else 0

/-- Reflexive loop weight `φ^ℵ_{XX} = min_{i ∈ X} φ_{ii}` (`Eq. loop` in §3.2 line 935). -/
@[expose] noncomputable def undirectedLoopWeight (φ : V → V → ℝ) (X : Finset V) : WithTop ℝ :=
  X.inf fun i ↦ (φ i i : WithTop ℝ)

/-- Directed graph of potential barriers `ψ_{ij} = φ_{ij} - φ_{ii}` induced by a reflexive
potential weight `φ` (`Eq. 20` in §3.2 line 942). -/
@[expose] def potentialBarrierWeight (φ : V → V → ℝ) (i j : V) : ℝ :=
  φ i j - φ i i

lemma potentialBarrierWeight_def (φ : V → V → ℝ) (i j : V) :
    potentialBarrierWeight φ i j = φ i j - φ i i := rfl

/-- Helper: every `T : Subdigraph Φ.toDigraph` satisfying `T.IsSubsetTree D` projects to an
undirected tree `T' : Φ.Subgraph` with `SimpleSubgraph.IsSubsetTree T' D` and identical total
weight (`Eq. 21` upper bound). -/
private lemma toSubgraph_of_subdigraph_isSubsetTree [Fintype V] {Φ : SimpleGraph V}
    {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u) {D : Set V} {T : Subdigraph Φ.toDigraph}
    (hT : T.IsSubsetTree D) :
    ∃ T' : Φ.Subgraph, SimpleSubgraph.IsSubsetTree T' D ∧
      undirectedTotalWeight T' φ = T.totalWeight φ ∧
      (∀ u v, T'.Adj u v ↔ T.Adj u v ∨ T.Adj v u) := by
  classical
  let T' : Φ.Subgraph :=
    { verts := T.verts
      Adj u v := T.Adj u v ∨ T.Adj v u
      adj_sub := by rintro u v (h | h); exacts [T.adj_sub h, (T.adj_sub h).symm]
      edge_vert := by rintro u v (h | h); exacts [T.fst_mem h, T.snd_mem h]
      symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hiso : T'.coe ≃g T.coe.toSimpleGraphInclusive :=
    { toFun := id
      invFun := id
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        change a ≠ b ∧ (T.coe.Adj a b ∨ T.coe.Adj b a) ↔
          (T.Adj a.1 b.1 ∨ T.Adj b.1 a.1)
        constructor
        · rintro ⟨_, h | h⟩
          · exact Or.inl ((Subdigraph.coe_adj T a b).mp h)
          · exact Or.inr ((Subdigraph.coe_adj T b a).mp h)
        · rintro (h | h)
          · refine ⟨fun heq ↦ ?_, Or.inl ((Subdigraph.coe_adj T a b).mpr h)⟩
            have heq' : a.1 = b.1 := congrArg Subtype.val heq
            exact hT.2.1.1 a
              (.single (by rw [Digraph.reverse_adj, Subdigraph.coe_adj]; exact heq' ▸ h))
          · refine ⟨fun heq ↦ ?_, Or.inr ((Subdigraph.coe_adj T b a).mpr h)⟩
            have heq' : a.1 = b.1 := congrArg Subtype.val heq
            exact hT.2.1.1 b
              (.single (by rw [Digraph.reverse_adj, Subdigraph.coe_adj]; exact heq' ▸ h)) }
  have hT'acyc : T'.coe.IsAcyclic := by
    rw [hiso.isAcyclic_iff]
    exact (hT.2.1 : T.coe.reverse.IsOutForest).isAcyclic_toSimpleGraphInclusive
  have hT'conn : T'.coe.Connected := hiso.connected_iff.mpr hT.2.2
  have hwt : undirectedTotalWeight T' φ = T.totalWeight φ := by
    symm
    simp only [undirectedTotalWeight_def, undirectedEdgeWeight_def,
      Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ by
        rw [@Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_, fun _ _ ↦ Set.mem_univ _⟩
        rw [SimpleGraph.Subgraph.mem_edgeSet]
        exact Or.inl hp.2.2)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rw [@Finset.mem_filter] at hp₁ hp₂
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          have hp₂' : T.Adj p₁.2 p₁.1 := h1 ▸ h2 ▸ hp₂.2.2
          let u₁ : T.verts := ⟨p₁.1, T.fst_mem hp₁.2.2⟩
          let u₂ : T.verts := ⟨p₁.2, T.snd_mem hp₁.2.2⟩
          exact hT.2.1.1 u₁
            ((TransGen.single (a := u₁) (b := u₂)
              (by rw [Digraph.reverse_adj, Subdigraph.coe_adj]; exact hp₂')).tail
              (by rw [Digraph.reverse_adj, Subdigraph.coe_adj]; exact hp₁.2.2)))
      (fun e he ↦ by
        rw [@Finset.mem_filter] at he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.Subgraph.mem_edgeSet] at he
          rcases he.2.1 with huv | hvu
          · refine ⟨(u, v), ?_, rfl⟩
            rw [@Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Set.mem_univ _, huv⟩
          · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
            rw [@Finset.mem_filter]
            exact ⟨Finset.mem_univ _, Set.mem_univ _, hvu⟩)
      (fun p _ ↦ (symmEdgeFun_mk_of_symm hφ p.1 p.2).symm)
  exact ⟨T', ⟨hT.1, ⟨hT'conn, hT'acyc⟩⟩, hwt, fun _ _ ↦ .rfl⟩

/-- Helper: orienting an undirected tree `T' : Φ.Subgraph` (`T'.IsSubsetTree D`) toward any chosen
root `q ∈ D` produces a rooted entering tree `T : Subdigraph Φ.toDigraph`
(`T.IsRootedSubsetTree D q`) with identical total weight (`Eq. 21` lower bound). -/
private lemma toSubdigraph_of_subgraph_isSubsetTree [Fintype V] {Φ : SimpleGraph V}
    {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u) {D : Set V} {T' : Φ.Subgraph}
    (hT' : SimpleSubgraph.IsSubsetTree T' D) {q : V} (hqD : q ∈ D) :
    ∃ T : Subdigraph Φ.toDigraph, T.IsRootedSubsetTree D q ∧
      T.totalWeight φ = undirectedTotalWeight T' φ ∧
      (∀ u v, T.Adj u v → T'.Adj u v) ∧
      (∀ u v, T'.Adj u v → T.Adj u v ∨ T.Adj v u) := by
  classical
  have hqT' : q ∈ T'.verts := hT'.1.symm ▸ hqD
  let r : T'.verts := ⟨q, hqT'⟩
  have hpath_uniq : ∀ u : T'.verts, ∃! p : T'.coe.Walk u r, p.IsPath :=
    fun u ↦ hT'.2.existsUnique_path u r
  let T : Subdigraph Φ.toDigraph :=
    { verts := D
      arcs := {p | ∃ (hu : p.1 ∈ T'.verts) (hv : p.2 ∈ T'.verts),
        ∃ (huv : T'.coe.Adj ⟨p.1, hu⟩ ⟨p.2, hv⟩) (w : T'.coe.Walk ⟨p.2, hv⟩ r) (_ : w.IsPath),
          (hpath_uniq ⟨p.1, hu⟩).choose = SimpleGraph.Walk.cons huv w}
      adj_sub' := by
        rintro u v ⟨_, _, huv, _⟩
        exact T'.adj_sub huv
      fst_mem' := by
        rintro u v ⟨hu, _⟩
        exact hT'.1 ▸ hu
      snd_mem' := by
        rintro u v ⟨_, hv, _⟩
        exact hT'.1 ▸ hv }
  have hq_sink : ∀ w, ¬ T.Adj q w := by
    rintro w ⟨hq, hw, hqw, p, hp, hchoose⟩
    have hnil : (hpath_uniq r).choose = SimpleGraph.Walk.nil :=
      (hpath_uniq r).unique (hpath_uniq r).choose_spec.1 SimpleGraph.Walk.IsPath.nil
    rw [hnil] at hchoose
    cases hchoose
  have hdist : ∀ {u v : T'.verts} {hu : u.1 ∈ T'.verts} {hv : v.1 ∈ T'.verts}
      (huv : T'.coe.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) (p : T'.coe.Walk ⟨v.1, hv⟩ r), p.IsPath →
      (hpath_uniq ⟨u.1, hu⟩).choose = SimpleGraph.Walk.cons huv p →
      (hpath_uniq v).choose.length + 1 = (hpath_uniq u).choose.length := by
    intro u v hu hv huv p hp hch
    have hp_eq : (hpath_uniq v).choose = p :=
      (hpath_uniq v).unique (hpath_uniq v).choose_spec.1 hp
    rw [hp_eq, hch, SimpleGraph.Walk.length_cons]
  have hT_forest : Papers.arxiv_2507_11909.IsEnteringForest T.toDigraph := by
    rw [isEnteringForest_iff]
    refine ⟨fun u huu ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
    · have hlen_lt : ∀ {a b : V}, TransGen T.toDigraph.Adj a b →
          ∃ (ha : a ∈ T'.verts) (hb : b ∈ T'.verts),
            (hpath_uniq ⟨b, hb⟩).choose.length < (hpath_uniq ⟨a, ha⟩).choose.length := by
        intro a b hab
        induction hab with
        | @single y h =>
          obtain ⟨ha, hy, hay, p, hp, hch⟩ := h
          refine ⟨ha, hy, ?_⟩
          have hl := hdist (u := ⟨a, ha⟩) (v := ⟨y, hy⟩) hay p hp hch
          omega
        | @tail d c _ hdc ih =>
          obtain ⟨ha, hd, h1⟩ := ih
          obtain ⟨hd', hc, hdc', p, hp, hch⟩ := hdc
          refine ⟨ha, hc, ?_⟩
          have hl := hdist (u := ⟨d, hd'⟩) (v := ⟨c, hc⟩) hdc' p hp hch
          omega
      obtain ⟨hu₁, hu₂, hlt⟩ := hlen_lt huu
      omega
    · obtain ⟨hu, hv₁, _, _, _, hch₁⟩ := h₁
      obtain ⟨_, hv₂, _, _, _, hch₂⟩ := h₂
      rw [hch₁] at hch₂
      cases hch₂
      rfl
  have hT_reach_q : ∀ u ∈ T'.verts, ReflTransGen T.toDigraph.Adj u q := by
    intro u hu
    have hind : ∀ (n : ℕ) (x : T'.verts), (hpath_uniq x).choose.length = n →
        ReflTransGen T.toDigraph.Adj x.1 q := by
      intro n
      induction n with
      | zero =>
        intro x hlen
        cases hpeq : (hpath_uniq x).choose with
        | nil => exact .refl
        | cons huv p' =>
          rw [hpeq, SimpleGraph.Walk.length_cons] at hlen
          omega
      | succ k ih =>
        intro x hlen
        cases hpeq : (hpath_uniq x).choose with
        | nil =>
          rw [hpeq, SimpleGraph.Walk.length_nil] at hlen
        | @cons _ y _ hxy p' =>
          have hspec := (hpath_uniq x).choose_spec.1
          rw [hpeq] at hspec
          have hp'_path : p'.IsPath := hspec.of_cons
          have hp'_eq : (hpath_uniq y).choose = p' :=
            (hpath_uniq y).unique (hpath_uniq y).choose_spec.1 hp'_path
          have hxy_adj : T.toDigraph.Adj x.1 y.1 := ⟨x.2, y.2, hxy, p', hp'_path, hpeq⟩
          have hylen : (hpath_uniq y).choose.length = k := by
            rw [hp'_eq]
            rw [hpeq, SimpleGraph.Walk.length_cons] at hlen
            omega
          exact ReflTransGen.head hxy_adj (ih y hylen)
    exact hind _ ⟨u, hu⟩ rfl
  have hT_conn : T.coe.toSimpleGraphInclusive.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨q, hqD⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    have hreach := hT_reach_q u (hT'.1.symm ▸ hu)
    have hlift : ∀ {a b : V}, ReflTransGen T.toDigraph.Adj a b →
        ∀ (ha : a ∈ T.verts) (hb : b ∈ T.verts),
        T.coe.toSimpleGraphInclusive.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b hab
      induction hab with
      | refl => intro _ _; exact SimpleGraph.Reachable.refl _
      | @tail x y _ hxy ih =>
        intro ha hy
        have hx : x ∈ T.verts := T.fst_mem hxy
        refine (ih ha hx).trans (SimpleGraph.Adj.reachable ?_)
        refine ⟨fun heq ↦ hT_forest.isLoopless x
          (by convert hxy using 2; exact congrArg Subtype.val heq), ?_⟩
        exact Or.inl ((Subdigraph.coe_adj T ⟨x, hx⟩ ⟨y, hy⟩).mpr hxy)
    exact (hlift hreach hu hqD).symm
  have hT_root : T.IsRootedSubsetTree D q :=
    ⟨rfl, ⟨Subdigraph.isEnteringForest_iff_toDigraph.mpr hT_forest, hT_conn⟩, hqD, hq_sink⟩
  have hedge_or : ∀ u v, T'.Adj u v → T.Adj u v ∨ T.Adj v u := by
    intro u v huv
    have huT' : u ∈ T'.verts := T'.edge_vert huv
    have hvT' : v ∈ T'.verts := T'.edge_vert huv.symm
    have hadj_coe : T'.coe.Adj ⟨u, huT'⟩ ⟨v, hvT'⟩ := huv
    have hpu := (hpath_uniq ⟨u, huT'⟩).choose_spec.1
    have hpv := (hpath_uniq ⟨v, hvT'⟩).choose_spec.1
    by_cases hmem : (⟨v, hvT'⟩ : T'.verts) ∈ (hpath_uniq ⟨u, huT'⟩).choose.support
    · left
      have hdrop : (hpath_uniq ⟨v, hvT'⟩).choose =
          (hpath_uniq ⟨u, huT'⟩).choose.dropUntil ⟨v, hvT'⟩ hmem :=
        (hpath_uniq ⟨v, hvT'⟩).unique hpv (hpu.dropUntil hmem)
      have htake : (hpath_uniq ⟨u, huT'⟩).choose.takeUntil ⟨v, hvT'⟩ hmem =
          SimpleGraph.Walk.cons hadj_coe SimpleGraph.Walk.nil :=
        (hT'.2.existsUnique_path ⟨u, huT'⟩ ⟨v, hvT'⟩).unique
          (hpu.takeUntil hmem)
          (SimpleGraph.Walk.IsPath.nil.cons (by simp [hadj_coe.ne]))
      have hcons : (hpath_uniq ⟨u, huT'⟩).choose =
          SimpleGraph.Walk.cons hadj_coe (hpath_uniq ⟨v, hvT'⟩).choose := by
        conv_lhs => rw [← SimpleGraph.Walk.take_spec (hpath_uniq ⟨u, huT'⟩).choose hmem]
        rw [htake, ← hdrop, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append]
      exact ⟨huT', hvT', hadj_coe, (hpath_uniq ⟨v, hvT'⟩).choose, hpv, hcons⟩
    · right
      let p' := SimpleGraph.Walk.cons hadj_coe.symm (hpath_uniq ⟨u, huT'⟩).choose
      have hp'_path : p'.IsPath := hpu.cons hmem
      refine ⟨hvT', huT', hadj_coe.symm, (hpath_uniq ⟨u, huT'⟩).choose, hpu, ?_⟩
      exact (hpath_uniq ⟨v, hvT'⟩).unique hpv hp'_path
  have hwt : T.totalWeight φ = undirectedTotalWeight T' φ := by
    simp only [undirectedTotalWeight_def, undirectedEdgeWeight_def,
      Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
    refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
      (fun p hp ↦ by
        rw [@Finset.mem_filter] at hp ⊢
        refine ⟨Finset.mem_univ _, ?_, fun _ _ ↦ Set.mem_univ _⟩
        rw [SimpleGraph.Subgraph.mem_edgeSet]
        obtain ⟨_, _, huv, _⟩ := hp.2.2
        exact huv)
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        rw [@Finset.mem_filter] at hp₁ hp₂
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          have hp₂' : T.toDigraph.Adj p₁.2 p₁.1 := h1 ▸ h2 ▸ hp₂.2.2
          exact hT_forest.isAcyclic p₁.1 ((TransGen.single hp₁.2.2).tail hp₂'))
      (fun e he ↦ by
        rw [@Finset.mem_filter] at he
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.Subgraph.mem_edgeSet] at he
          rcases hedge_or u v he.2.1 with huv | hvu
          · refine ⟨(u, v), ?_, rfl⟩
            rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, Set.mem_univ _, huv⟩
          · refine ⟨(v, u), ?_, Sym2.eq_swap⟩
            rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, Set.mem_univ _, hvu⟩)
      (fun p _ ↦ (symmEdgeFun_mk_of_symm hφ p.1 p.2).symm)
  exact ⟨T, hT_root, hwt, fun _ _ ⟨_, _, huv, _⟩ ↦ huv, hedge_or⟩

/-- **Equation 21 (Part 1)** (§3.3 line 955): for symmetric weights `φ` and any `D : Set V`,
`λ^•_D(vec Φ) = ν_D(Φ)`. -/
theorem subsetTreeWeight_toDigraph_eq [Fintype V] (Φ : SimpleGraph V) {φ : V → V → ℝ}
    (hφ : ∀ u v, φ u v = φ v u) (D : Set V) :
    subsetTreeWeight Φ.toDigraph φ D = undirectedSubsetTreeWeight Φ φ D := by
  apply le_antisymm
  · rw [undirectedSubsetTreeWeight_def, Finset.le_inf_iff]
    intro T' hT'mem
    have hT' := mem_undirectedSubsetTreeFinset.mp hT'mem
    obtain ⟨⟨q, hqT'⟩⟩ := hT'.2.nonempty
    have hqD : q ∈ D := hT'.1 ▸ hqT'
    obtain ⟨T, hT, hwt, _⟩ := toSubdigraph_of_subgraph_isSubsetTree hφ hT' hqD
    calc subsetTreeWeight Φ.toDigraph φ D
        ≤ (T.totalWeight φ : WithTop ℝ) := subsetTreeWeight_le_of_mem ⟨hT.1, hT.2.1⟩
      _ = (undirectedTotalWeight T' φ : WithTop ℝ) := by rw [hwt]
  · rw [subsetTreeWeight_def, Finset.le_inf_iff]
    intro T hTmem
    have hT := mem_subsetTreeFinset.mp hTmem
    obtain ⟨T', hT', hwt, _⟩ := toSubgraph_of_subdigraph_isSubsetTree hφ hT
    calc undirectedSubsetTreeWeight Φ φ D
        ≤ (undirectedTotalWeight T' φ : WithTop ℝ) := undirectedSubsetTreeWeight_le_of_mem hT'
      _ = (T.totalWeight φ : WithTop ℝ) := by rw [hwt]

/-- **Equation 21 (Part 2)** (§3.3 line 955): for symmetric weights `φ` and any `q ∈ D`,
`λ^{•q}_D(vec Φ) = ν_D(Φ)`. -/
theorem rootedSubsetTreeWeight_toDigraph_eq [Fintype V] (Φ : SimpleGraph V) {φ : V → V → ℝ}
    (hφ : ∀ u v, φ u v = φ v u) {D : Set V} {q : V} (hqD : q ∈ D) :
    rootedSubsetTreeWeight Φ.toDigraph φ D q = undirectedSubsetTreeWeight Φ φ D := by
  apply le_antisymm
  · rw [undirectedSubsetTreeWeight_def, Finset.le_inf_iff]
    intro T' hT'mem
    have hT' := mem_undirectedSubsetTreeFinset.mp hT'mem
    obtain ⟨T, hT, hwt, _⟩ := toSubdigraph_of_subgraph_isSubsetTree hφ hT' hqD
    calc rootedSubsetTreeWeight Φ.toDigraph φ D q
        ≤ (T.totalWeight φ : WithTop ℝ) := rootedSubsetTreeWeight_le_of_mem hT
      _ = (undirectedTotalWeight T' φ : WithTop ℝ) := by rw [hwt]
  · rw [← subsetTreeWeight_toDigraph_eq Φ hφ D]
    rw [rootedSubsetTreeWeight_def, Finset.le_inf_iff]
    intro T hTmem
    have hT := mem_rootedSubsetTreeFinset.mp hTmem
    exact subsetTreeWeight_le_of_mem ⟨hT.1, hT.2.1⟩

/-- **Equation 21 (Part 3)** (§3.3 line 954): for symmetric weights `φ` and disjoint `X, Y`,
`λ_{XY}(vec Φ) = ν_{XY}(Φ)`. -/
theorem partitionArcTreeWeight_toDigraph_eq [Fintype V] (Φ : SimpleGraph V) {φ : V → V → ℝ}
    (hφ : ∀ u v, φ u v = φ v u) {X Y : Set V} (hdisj : Disjoint X Y) :
    partitionArcTreeWeight Φ.toDigraph φ X Y = undirectedPartitionEdgeTreeWeight Φ φ X Y := by
  apply le_antisymm
  · rw [undirectedPartitionEdgeTreeWeight_def, Finset.le_inf_iff]
    intro T' hT'mem
    have hT' := mem_undirectedPartitionEdgeTreeFinset.mp hT'mem
    have hXT' : X ⊆ T'.verts := hT'.1
    have hdiff_ncard : (T'.verts \ X).ncard = 1 := by
      rw [Set.ncard_sdiff hXT' (Set.toFinite X), hT'.2.2.1]
      omega
    obtain ⟨r, hr_diff⟩ := Set.ncard_eq_one.mp hdiff_ncard
    have hrT' : r ∈ T'.verts := (hr_diff ▸ (Set.mem_singleton r : r ∈ ({r} : Set V))).1
    have hrX : r ∉ X := (hr_diff ▸ (Set.mem_singleton r : r ∈ ({r} : Set V))).2
    have hrY : r ∈ Y := by
      obtain ⟨y, hyT', hyY⟩ := hT'.2.2.2.1
      have hyX : y ∉ X := fun hyX ↦ Set.disjoint_left.mp hdisj hyX hyY
      have hy_diff : y ∈ T'.verts \ X := ⟨hyT', hyX⟩
      rw [hr_diff] at hy_diff
      exact (hy_diff : y = r) ▸ hyY
    obtain ⟨T, hT_root, hT_wt, hT_sub, hT_or⟩ :=
      toSubdigraph_of_subgraph_isSubsetTree hφ ⟨rfl, hT'.2.2.2.2⟩ hrT'
    have hT_ind_verts : (T.induce X).verts = X := by
      ext x; simp [Subdigraph.induce_verts, hT_root.1, hXT']
    have hT_ind_forest : (T.induce X).IsEnteringForest := by
      rw [Subdigraph.isEnteringForest_iff_toDigraph]
      exact (Subdigraph.isEnteringForest_iff_toDigraph.mp hT_root.2.1.1).anti
        (fun _ _ h ↦ h.1)
    have hT_ind_conn : (T.induce X).coe.toSimpleGraphInclusive.Connected := by
      have hiso : (T.induce X).coe.toSimpleGraphInclusive ≃g (T'.induce X).coe :=
        { toFun := fun ⟨x, hx⟩ ↦ ⟨x, hx.2⟩
          invFun := fun ⟨x, hx⟩ ↦ ⟨x, ⟨hT_root.1.symm ▸ hXT' hx, hx⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_rel_iff' := by
            intro ⟨a, ha⟩ ⟨b, hb⟩
            change (T'.induce X).Adj a b ↔
              (⟨a, ha⟩ : (T.induce X).verts) ≠ ⟨b, hb⟩ ∧
                ((T.induce X).coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∨ (T.induce X).coe.Adj ⟨b, hb⟩ ⟨a, ha⟩)
            simp only [Subdigraph.coe_adj, Subdigraph.induce_adj, SimpleGraph.Subgraph.induce_adj,
              ha.2, hb.2, and_true, ne_eq, Subtype.mk.injEq]
            constructor
            · intro hab
              have hadj := T'.adj_sub hab.2.2
              exact ⟨fun heq ↦ Φ.loopless.irrefl b (heq ▸ hadj), hT_or a b hab.2.2⟩
            · rintro ⟨_, h | h⟩
              exacts [⟨trivial, trivial, hT_sub a b h⟩, ⟨trivial, trivial, (hT_sub b a h).symm⟩] }
      exact hiso.connected_iff.mpr hT'.2.1.2.connected
    have hT_out : T.IsOutRootedSubsetTree X := by
      refine ⟨hT_root.2.1, hT_root.1.symm ▸ hXT', ⟨hT_ind_verts, hT_ind_forest, hT_ind_conn⟩,
        by rw [hT_root.1, hdiff_ncard], fun x hxX ↦ ?_⟩
      by_contra hno
      push Not at hno
      obtain ⟨q₀, _, huniq⟩ := hT_root.2.1.existsUnique_root
      have hxr : x = r :=
        (huniq x ⟨hT_root.1.symm ▸ hXT' hxX, fun y hxy ↦ hno y hxy⟩).trans
        (huniq r ⟨hT_root.1.symm ▸ hrT', fun y hry ↦ hT_root.2.2.2 y hry⟩).symm
      exact hrX (hxr ▸ hxX)
    have hT_part : T.IsPartitionArcTree X Y := by
      refine ⟨hdisj, hT_out, ?_⟩
      rw [hT_root.1, hr_diff, Set.singleton_subset_iff]
      exact hrY
    calc partitionArcTreeWeight Φ.toDigraph φ X Y
        ≤ (T.totalWeight φ : WithTop ℝ) := partitionArcTreeWeight_le_of_mem hT_part
      _ = (undirectedTotalWeight T' φ : WithTop ℝ) := by rw [hT_wt]
  · rw [partitionArcTreeWeight_def, Finset.le_inf_iff]
    intro T hTmem
    have hT := mem_partitionArcTreeFinset.mp hTmem
    obtain ⟨r, hrT, hrX, hTverts, _, _⟩ := hT.isOutRootedSubsetTree.existsUnique_arc_out
    obtain ⟨T', hT'_sub, hT'_wt, hT'_adj⟩ :=
      toSubgraph_of_subdigraph_isSubsetTree hφ ⟨rfl, hT.isOutRootedSubsetTree.1⟩
    have hT'_ind : SimpleSubgraph.IsSubsetTree (T'.induce X) X := by
      obtain ⟨T_ind', hT_ind'_sub, _, hT_ind'_adj⟩ :=
        toSubgraph_of_subdigraph_isSubsetTree hφ hT.isOutRootedSubsetTree.2.2.1
      have heq : T'.induce X = T_ind' := by
        ext u v
        · simp [hT_ind'_sub.1]
        · simp only [SimpleGraph.Subgraph.induce_adj, hT'_adj, hT_ind'_adj, Subdigraph.induce_adj]
          tauto
      rwa [heq]
    have hXT' : X ⊆ T'.verts := hT'_sub.1.symm ▸ hT.isOutRootedSubsetTree.2.1
    have hncard : T'.verts.ncard = X.ncard + 1 := by
      rw [hT'_sub.1, hTverts, Set.ncard_insert_of_notMem hrX]
    have hmeet : (T'.verts ∩ Y).Nonempty :=
      ⟨r, hT'_sub.1.symm ▸ hrT, hT.sdiff_subset ⟨hrT, hrX⟩⟩
    calc undirectedPartitionEdgeTreeWeight Φ φ X Y
        ≤ (undirectedTotalWeight T' φ : WithTop ℝ) :=
          undirectedPartitionEdgeTreeWeight_le_of_mem
            ⟨hXT', hT'_ind, hncard, hmeet, hT'_sub.2⟩
      _ = (T.totalWeight φ : WithTop ℝ) := by rw [hT'_wt]

/-- **Equation 21 (Part 4)** (§3.3 line 954): for symmetric weights `φ` and `X ∈ P.parts`,
`λ^∘_X(vec Φ) = ν^∘_X(Φ)`. -/
theorem outRootedSubsetTreeWeight_toDigraph_eq [Fintype V] [DecidableEq V]
    (Φ : SimpleGraph V) {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    (P : Finpartition (Finset.univ : Finset V)) {X : Finset V} (hXP : X ∈ P.parts) :
    outRootedSubsetTreeWeight Φ.toDigraph φ (X : Set V) =
      undirectedOutSubsetTreeWeight Φ φ P X := by
  rw [outRootedSubsetTreeWeight_eq_inf_partitionArcTreeWeight Φ.toDigraph φ P hXP,
    undirectedOutSubsetTreeWeight]
  refine Finset.inf_congr rfl fun Y hY ↦ ?_
  have hdisj : Disjoint (X : Set V) (Y : Set V) :=
    Finset.disjoint_coe.mpr
      (P.disjoint hXP (Finset.mem_of_mem_erase hY) (Finset.ne_of_mem_erase hY).symm)
  exact partitionArcTreeWeight_toDigraph_eq Φ hφ hdisj

/-- Minimum weight `min_{i ∈ X, j ∈ Y, Φ.Adj i j} φ i j` of a cross-edge between `X` and `Y`
(`Eqs. xy, weip'` in §3.2 lines 922–929). -/
@[expose] noncomputable def undirectedCrossEdgeWeight [Fintype V] (Φ : SimpleGraph V)
    (φ : V → V → ℝ) (X Y : Set V) : WithTop ℝ :=
  (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ X ∧ p.2 ∈ Y ∧ Φ.Adj p.1 p.2)
    (Classical.decPred _) Finset.univ).inf fun p ↦ (φ p.1 p.2 : WithTop ℝ)

lemma undirectedCrossEdgeWeight_def [Fintype V] (Φ : SimpleGraph V)
    (φ : V → V → ℝ) (X Y : Set V) :
    undirectedCrossEdgeWeight Φ φ X Y =
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ X ∧ p.2 ∈ Y ∧ Φ.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ).inf fun p ↦ (φ p.1 p.2 : WithTop ℝ) := rfl

/-- **Equation `xy`** (§3.2 line 922): for symmetric weights `φ` and disjoint `X, Y`,
`ν_{XY} = ν_X + min_{i ∈ X, j ∈ Y} φ_{ij}`. -/
theorem undirectedPartitionEdgeTreeWeight_eq [Fintype V] (Φ : SimpleGraph V) {φ : V → V → ℝ}
    (hφ : ∀ u v, φ u v = φ v u) {X Y : Set V} (hdisj : Disjoint X Y) :
    undirectedPartitionEdgeTreeWeight Φ φ X Y =
      undirectedSubsetTreeWeight Φ φ X + undirectedCrossEdgeWeight Φ φ X Y := by
  classical
  rw [← partitionArcTreeWeight_toDigraph_eq Φ hφ hdisj,
    partitionArcTreeWeight_eq Φ.toDigraph φ hdisj]
  apply le_antisymm
  · by_cases hsub_top : undirectedSubsetTreeWeight Φ φ X = ⊤
    · rw [hsub_top, WithTop.top_add]; exact le_top
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hsub_top
      rw [← hs]
      by_cases hcross_top : undirectedCrossEdgeWeight Φ φ X Y = ⊤
      · rw [hcross_top, WithTop.add_top]; exact le_top
      · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hcross_top
        rw [← hc, ← WithTop.coe_add]
        have hne_cross :
            (Finset.univ.filter fun p : V × V ↦ p.1 ∈ X ∧ p.2 ∈ Y ∧ Φ.Adj p.1 p.2).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [undirectedCrossEdgeWeight] at hc
          have hemp' :
              (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ X ∧ p.2 ∈ Y ∧ Φ.Adj p.1 p.2)
                (Classical.decPred _) Finset.univ) = ∅ := by
            ext p; rw [← hemp]; simp [Finset.mem_filter]
          rw [hemp', Finset.inf_empty] at hc
          exact WithTop.top_ne_coe hc.symm
        obtain ⟨p, hpmem, hp_eq⟩ := exists_mem_finset_eq_inf_withTop _ hne_cross (fun p ↦ φ p.1 p.2)
        have hp := (Finset.mem_filter.mp hpmem).2
        have hqmem : p.1 ∈ (Finset.univ.filter fun q : V ↦ q ∈ X) := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hp.1⟩
        refine (Finset.inf_le hqmem).trans ?_
        rw [rootedSubsetTreeWeight_toDigraph_eq Φ hφ hp.1, ← hs]
        have hrmem : p.2 ∈ (@Finset.filter V (fun r : V ↦ r ∈ Y ∧ Φ.toDigraph.Adj p.1 r)
            (Classical.decPred _) Finset.univ) := by
          rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, hp.2.1, hp.2.2⟩
        have hle_r := Finset.inf_le (f := fun r ↦ (φ p.1 r : WithTop ℝ)) hrmem
        have hle_c : (φ p.1 p.2 : WithTop ℝ) ≤ (c : WithTop ℝ) := by
          rw [hp_eq, hc, undirectedCrossEdgeWeight]
          refine Finset.le_inf fun x hx ↦ Finset.inf_le ?_
          rw [@Finset.mem_filter] at hx
          rw [@Finset.mem_filter]
          exact hx
        rw [WithTop.coe_add]
        exact add_le_add_right (hle_r.trans hle_c) (s : WithTop ℝ)
  · by_cases hsub_top : undirectedSubsetTreeWeight Φ φ X = ⊤
    · rw [hsub_top, WithTop.top_add]
      rw [Finset.le_inf_iff]
      intro q hqmem
      have hqX : q ∈ X := (Finset.mem_filter.mp hqmem).2
      rw [rootedSubsetTreeWeight_toDigraph_eq Φ hφ hqX, hsub_top, WithTop.top_add]
    · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hsub_top
      rw [← hs]
      by_cases hcross_top : undirectedCrossEdgeWeight Φ φ X Y = ⊤
      · rw [hcross_top, WithTop.add_top]
        rw [Finset.le_inf_iff]
        intro q hqmem
        have hqX : q ∈ X := (Finset.mem_filter.mp hqmem).2
        rw [rootedSubsetTreeWeight_toDigraph_eq Φ hφ hqX, ← hs]
        have hemp :
            (Finset.univ.filter fun r : V ↦ r ∈ Y ∧ Φ.toDigraph.Adj q r) = ∅ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hrY, hqr⟩
          have hpmem : (q, r) ∈ (@Finset.filter (V × V)
              (fun p : V × V ↦ p.1 ∈ X ∧ p.2 ∈ Y ∧ Φ.Adj p.1 p.2)
              (Classical.decPred _) Finset.univ) := by
            rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, hqX, hrY, hqr⟩
          have hle := Finset.inf_le (f := fun p : V × V ↦ (φ p.1 p.2 : WithTop ℝ)) hpmem
          change undirectedCrossEdgeWeight Φ φ X Y ≤ _ at hle
          rw [hcross_top] at hle
          exact WithTop.coe_ne_top (top_le_iff.mp hle)
        have hinf_top :
            ((@Finset.filter V (fun r : V ↦ r ∈ Y ∧ Φ.toDigraph.Adj q r)
              (Classical.decPred _) Finset.univ).inf
              fun r ↦ (φ q r : WithTop ℝ)) = ⊤ := by
          have hemp' :
              (@Finset.filter V (fun r : V ↦ r ∈ Y ∧ Φ.toDigraph.Adj q r)
                (Classical.decPred _) Finset.univ) = ∅ := by
            ext r; rw [← hemp]; simp [Finset.mem_filter]
          rw [hemp', Finset.inf_empty]
        rw [hinf_top, WithTop.add_top]
      · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hcross_top
        rw [← hc, ← WithTop.coe_add, Finset.le_inf_iff]
        intro q hqmem
        have hqX : q ∈ X := (Finset.mem_filter.mp hqmem).2
        rw [rootedSubsetTreeWeight_toDigraph_eq Φ hφ hqX, ← hs, WithTop.coe_add]
        refine add_le_add_right (Finset.le_inf_iff.mpr fun r hrmem ↦ ?_) (s : WithTop ℝ)
        have hr := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hrmem |>.2
        have hpmem : (q, r) ∈ (@Finset.filter (V × V)
            (fun p : V × V ↦ p.1 ∈ X ∧ p.2 ∈ Y ∧ Φ.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) := by
          rw [@Finset.mem_filter]; exact ⟨Finset.mem_univ _, hqX, hr.1, hr.2⟩
        have hle := Finset.inf_le (f := fun p : V × V ↦ (φ p.1 p.2 : WithTop ℝ)) hpmem
        change undirectedCrossEdgeWeight Φ φ X Y ≤ _ at hle
        rw [← hc] at hle
        exact hle

/-- Under tree-divisibility `IsUndirectedTreeDivisibleBy Φ P`, `T_{XY}(Φ)` is nonempty if and only
if `T_{YX}(Φ)` is nonempty (§3.2 line 907). -/
theorem exists_isPartitionEdgeTree_symm [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {P : Finpartition (Finset.univ : Finset V)}
    (hdiv : IsUndirectedTreeDivisibleBy Φ P) {X Y : P.parts} (hne : X ≠ Y) :
    (∃ T : Φ.Subgraph, SimpleSubgraph.IsPartitionEdgeTree T (X.1 : Set V) (Y.1 : Set V)) ↔
      (∃ T : Φ.Subgraph, SimpleSubgraph.IsPartitionEdgeTree T (Y.1 : Set V) (X.1 : Set V)) := by
  have haux : ∀ (A B : P.parts), A ≠ B →
      (∃ T : Φ.Subgraph, SimpleSubgraph.IsPartitionEdgeTree T (A.1 : Set V) (B.1 : Set V)) →
      (∃ T : Φ.Subgraph, SimpleSubgraph.IsPartitionEdgeTree T (B.1 : Set V) (A.1 : Set V)) := by
    intro A B hAB ⟨T, hT⟩
    have hdisj : Disjoint (A.1 : Set V) (B.1 : Set V) :=
      Finset.disjoint_coe.mpr (P.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hAB))
    have hAT : (A.1 : Set V) ⊆ T.verts := hT.1
    have hdiff_ncard : (T.verts \ (A.1 : Set V)).ncard = 1 := by
      rw [Set.ncard_sdiff hAT (Set.toFinite (A.1 : Set V)), hT.2.2.1]; omega
    obtain ⟨b, hb_diff⟩ := Set.ncard_eq_one.mp hdiff_ncard
    have hbT : b ∈ T.verts := (hb_diff ▸ (Set.mem_singleton b : b ∈ ({b} : Set V))).1
    have hbA : b ∉ (A.1 : Set V) := (hb_diff ▸ (Set.mem_singleton b : b ∈ ({b} : Set V))).2
    have hbB : b ∈ (B.1 : Set V) := by
      obtain ⟨y, hyT, hyB⟩ := hT.2.2.2.1
      have hyA : y ∉ (A.1 : Set V) := fun hyA ↦ Set.disjoint_left.mp hdisj hyA hyB
      have hy_diff : y ∈ T.verts \ (A.1 : Set V) := ⟨hyT, hyA⟩
      rw [hb_diff] at hy_diff
      exact (hy_diff : y = b) ▸ hyB
    obtain ⟨a₀, ha₀A⟩ := P.nonempty_of_mem_parts A.2
    have ha₀A' : a₀ ∈ (A.1 : Set V) := Finset.mem_coe.mpr ha₀A
    have hreach : T.coe.Reachable ⟨b, hbT⟩ ⟨a₀, hAT ha₀A'⟩ := hT.2.2.2.2.connected _ _
    obtain ⟨p⟩ := hreach
    have hbdry : ∀ {w₁ w₂ : T.verts} (q : T.coe.Walk w₁ w₂),
        w₁.1 ∉ (A.1 : Set V) → w₂.1 ∈ (A.1 : Set V) →
        ∃ u v : T.verts, T.coe.Adj u v ∧ u.1 ∉ (A.1 : Set V) ∧ v.1 ∈ (A.1 : Set V) := by
      intro w₁ w₂ q hw₁ hw₂
      induction q with
      | nil => exact (hw₁ hw₂).elim
      | @cons x y z hxy q' ih =>
        by_cases hyA : y.1 ∈ (A.1 : Set V)
        · exact ⟨x, y, hxy, hw₁, hyA⟩
        · exact ih hyA hw₂
    obtain ⟨u, v, huv_T, hu_notA, hvA⟩ := hbdry p hbA ha₀A'
    have hu_diff : u.1 ∈ T.verts \ (A.1 : Set V) := ⟨u.2, hu_notA⟩
    rw [hb_diff] at hu_diff
    have hub : u.1 = b := hu_diff
    obtain ⟨TB, hTB⟩ := hdiv B.1 B.2
    have hφ0 : ∀ x y : V, (0 : ℝ) = (0 : ℝ) := fun _ _ ↦ rfl
    obtain ⟨DB, hDB_root, _, _⟩ :=
      toSubdigraph_of_subgraph_isSubsetTree (φ := fun _ _ ↦ 0) hφ0 hTB (Finset.mem_coe.mpr hbB)
    obtain ⟨DBA, hDBA_part, _⟩ :=
      attachOutArc_isPartitionArcTree (fun _ _ ↦ (0 : ℝ)) hdisj.symm
        (Finset.mem_coe.mpr hbB) hvA (hub ▸ T.adj_sub huv_T) hDB_root
    obtain ⟨r, hrDBA, hrB, hDBAverts, _, _⟩ :=
      hDBA_part.isOutRootedSubsetTree.existsUnique_arc_out
    obtain ⟨TBA, hTBA_sub, _, hTBA_adj⟩ :=
      toSubgraph_of_subdigraph_isSubsetTree (φ := fun _ _ ↦ 0) hφ0
        ⟨rfl, hDBA_part.isOutRootedSubsetTree.1⟩
    have hTBA_ind : SimpleSubgraph.IsSubsetTree (TBA.induce (B.1 : Set V)) (B.1 : Set V) := by
      obtain ⟨TB_ind, hTB_ind, _, hTB_ind_adj⟩ :=
        toSubgraph_of_subdigraph_isSubsetTree (φ := fun _ _ ↦ 0) hφ0
          hDBA_part.isOutRootedSubsetTree.2.2.1
      have heq : TBA.induce (B.1 : Set V) = TB_ind := by
        ext x y
        · simp [hTB_ind.1]
        · simp only [SimpleGraph.Subgraph.induce_adj, hTBA_adj, hTB_ind_adj,
            Subdigraph.induce_adj]
          tauto
      rwa [heq]
    have hB_sub : (B.1 : Set V) ⊆ TBA.verts :=
      hTBA_sub.1.symm ▸ hDBA_part.isOutRootedSubsetTree.2.1
    have hncard' : TBA.verts.ncard = (B.1 : Set V).ncard + 1 := by
      rw [hTBA_sub.1, hDBAverts, Set.ncard_insert_of_notMem hrB]
    have hmeet' : (TBA.verts ∩ (A.1 : Set V)).Nonempty :=
      ⟨r, hTBA_sub.1.symm ▸ hrDBA, hDBA_part.sdiff_subset ⟨hrDBA, hrB⟩⟩
    exact ⟨TBA, hB_sub, hTBA_ind, hncard', hmeet', hTBA_sub.2⟩
  exact ⟨haux X Y hne, haux Y X hne.symm⟩

/-- **Equation `weip'`** (§3.2 line 928): for symmetric weights `φ` on a `P`-tree-divisible graph
`Φ` and an edge `(X, Y)` of `Φ|ℵ`, `φ^ℵ_{XY} = min_{i ∈ X, j ∈ Y, Φ.Adj i j} φ_{ij}`. -/
theorem undirectedSplittingWeight_eq_inf [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsUndirectedTreeDivisibleBy Φ P)
    {X Y : P.parts} (hXY : (undirectedSplittingGraph Φ P).Adj X Y) :
    (undirectedSplittingWeight Φ φ P X Y : WithTop ℝ) =
      undirectedCrossEdgeWeight Φ φ (X.1 : Set V) (Y.1 : Set V) := by
  have hdisj : Disjoint (X.1 : Set V) (Y.1 : Set V) :=
    Finset.disjoint_coe.mpr (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hXY.1))
  have hex_XY :
      ∃ T : Φ.Subgraph, SimpleSubgraph.IsPartitionEdgeTree T (X.1 : Set V) (Y.1 : Set V) := by
    rcases hXY.2 with h | h
    · exact h
    · exact (exists_isPartitionEdgeTree_symm hdiv hXY.1).mpr h
  obtain ⟨T_XY, hT_XY⟩ := hex_XY
  obtain ⟨T_X, hT_X⟩ := hdiv X.1 X.2
  have hpart_ne_top :
      undirectedPartitionEdgeTreeWeight Φ φ (X.1 : Set V) (Y.1 : Set V) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (undirectedPartitionEdgeTreeWeight_le_of_mem hT_XY)
  have hsub_ne_top :
      undirectedSubsetTreeWeight Φ φ (X.1 : Set V) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (undirectedSubsetTreeWeight_le_of_mem hT_X)
  have hsw : undirectedSplittingWeight Φ φ P X Y =
      (undirectedPartitionEdgeTreeWeight Φ φ (X.1 : Set V) (Y.1 : Set V)).untop hpart_ne_top -
        (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop hsub_ne_top := by
    unfold undirectedSplittingWeight
    split_ifs with h
    · rfl
    · exact (h ⟨hXY, hpart_ne_top, hsub_ne_top⟩).elim
  have heq := undirectedPartitionEdgeTreeWeight_eq Φ hφ hdisj
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hsub_ne_top
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hpart_ne_top
  rw [← hp, ← hs] at heq
  have hcross_ne_top : undirectedCrossEdgeWeight Φ φ (X.1 : Set V) (Y.1 : Set V) ≠ ⊤ := by
    intro htop
    rw [htop, WithTop.add_top] at heq
    exact WithTop.coe_ne_top heq
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hcross_ne_top
  rw [← hc, ← WithTop.coe_add, WithTop.coe_inj] at heq
  rw [hsw, ← hc, WithTop.coe_inj]
  have hp_untop :
      (undirectedPartitionEdgeTreeWeight Φ φ (X.1 : Set V) (Y.1 : Set V)).untop hpart_ne_top =
        p := by
    rw [← WithTop.coe_inj, WithTop.coe_untop, hp]
  have hs_untop :
      (undirectedSubsetTreeWeight Φ φ (X.1 : Set V)).untop hsub_ne_top = s := by
    rw [← WithTop.coe_inj, WithTop.coe_untop, hs]
  linarith

/-- Symmetry of undirected splitting edge weights `φ^ℵ_{XY} = φ^ℵ_{YX}` (§3.2 line 919). -/
theorem undirectedSplittingWeight_symm [Fintype V] [DecidableEq V]
    {Φ : SimpleGraph V} {φ : V → V → ℝ} (hφ : ∀ u v, φ u v = φ v u)
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsUndirectedTreeDivisibleBy Φ P)
    (X Y : P.parts) :
    undirectedSplittingWeight Φ φ P X Y = undirectedSplittingWeight Φ φ P Y X := by
  by_cases hXY : (undirectedSplittingGraph Φ P).Adj X Y
  · have hYX : (undirectedSplittingGraph Φ P).Adj Y X := hXY.symm
    rw [← WithTop.coe_inj,
      undirectedSplittingWeight_eq_inf hφ hdiv hXY,
      undirectedSplittingWeight_eq_inf hφ hdiv hYX]
    have hle_swap : ∀ (A B : Set V),
        undirectedCrossEdgeWeight Φ φ A B ≤ undirectedCrossEdgeWeight Φ φ B A := by
      intro A B
      rw [undirectedCrossEdgeWeight, undirectedCrossEdgeWeight, Finset.le_inf_iff]
      intro p hpmem
      have hp := (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hpmem |>.2
      have hswap : (p.2, p.1) ∈ (@Finset.filter (V × V)
          (fun q : V × V ↦ q.1 ∈ A ∧ q.2 ∈ B ∧ Φ.Adj q.1 q.2)
          (Classical.decPred _) Finset.univ) := by
        rw [@Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hp.2.1, hp.1, hp.2.2.symm⟩
      have hle := Finset.inf_le (f := fun q : V × V ↦ (φ q.1 q.2 : WithTop ℝ)) hswap
      exact hle.trans (by rw [hφ p.2 p.1])
    exact le_antisymm (hle_swap _ _) (hle_swap _ _)
  · have hYX : ¬ (undirectedSplittingGraph Φ P).Adj Y X := fun h ↦ hXY h.symm
    have h1 : undirectedSplittingWeight Φ φ P X Y = 0 := by
      unfold undirectedSplittingWeight; split_ifs with h; · exact (hXY h.1).elim
      · rfl
    have h2 : undirectedSplittingWeight Φ φ P Y X = 0 := by
      unfold undirectedSplittingWeight; split_ifs with h; · exact (hYX h.1).elim
      · rfl
    rw [h1, h2]

/-- Reflexive loop weight `φ^ℵ_{XX} = min_{i ∈ X} φ_{ii}` is bounded above by `φ_{xx}` for every
`x ∈ X` (`Eq. loop` in §3.2 line 935). -/
theorem undirectedLoopWeight_le (φ : V → V → ℝ) {X : Finset V} {x : V} (hx : x ∈ X) :
    undirectedLoopWeight φ X ≤ (φ x x : WithTop ℝ) :=
  Finset.inf_le hx

/-- Potential-barrier relation `φ_{ii} + ψ_{ij} = φ_{ij}` (`Eq. 20` in §3.2 line 942). -/
@[simp]
theorem potentialBarrierWeight_add_diag (φ : V → V → ℝ) (i j : V) :
    φ i i + potentialBarrierWeight φ i j = φ i j := by
  simp [potentialBarrierWeight]

end UndirectedSplittingAndDigraphView

end Papers.arxiv_2507_11909
