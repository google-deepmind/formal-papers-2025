module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Naik, Lorenz Biegler, Russell Bent,
   Robert Parker, "Variable aggregation for nonlinear optimization problems",
   arXiv:2502.13869 (v3), https://arxiv.org/abs/2502.13869. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13869.ExpressionTree
public import PaperLib.Combinatorics.Hall.BlockTriangular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases

/-!
# Variable-Constraint Bipartite Incidence Graphs and Block Triangularization

This module formalizes under standard Lean axioms the variable-constraint bipartite incidence
graphs, edge-induced subgraphs, bipartite and linear matchings, Duff–Reid / Dulmage–Mendelsohn
block triangularization, Strong Hall block irreducibility, lower-triangular Jacobian permutation
criteria, surjective incidence realization, and ordered aggregation lists from Sections 2.2, 2.3,
and Appendix A of `arXiv:2502.13869v3` ("Variable aggregation for nonlinear optimization
problems").

## Main declarations

* `Papers.«arxiv-2502.13869».bipartiteIncidence`, `Papers.«arxiv-2502.13869».bipartiteGraph`,
  `Papers.«arxiv-2502.13869».bipartiteGraph_isBipartiteWith`,
  `Papers.«arxiv-2502.13869».incidenceMatrix`, `Papers.«arxiv-2502.13869».linearIncidence`,
  `Papers.«arxiv-2502.13869».linearBipartiteGraph`,
  `Papers.«arxiv-2502.13869».linearBipartiteGraph_isBipartiteWith`,
  `Papers.«arxiv-2502.13869».linearBipartiteGraph_le_bipartiteGraph`.
* `Papers.«arxiv-2502.13869».incidentVerts`, `Papers.«arxiv-2502.13869».inducedSubgraph`,
  `Papers.«arxiv-2502.13869».matchingSubgraph`,
  `Papers.«arxiv-2502.13869».matchingSubgraph_isMatching`,
  `Papers.«arxiv-2502.13869».matchingOnInducedSubgraph_isPerfectMatching`,
  `Papers.«arxiv-2502.13869».IsBipartiteMatching`, `Papers.«arxiv-2502.13869».IsLinearMatching`,
  `Papers.«arxiv-2502.13869».twoByTwoSystem_multiple_perfect_matchings`.
* `Papers.«arxiv-2502.13869».card_edgeBlockCols_eq_of_injOn_fst`,
  `Papers.«arxiv-2502.13869».card_edgeBlockRows_eq_of_injOn_snd`,
  `Papers.«arxiv-2502.13869».matchingEquiv`,
  `Papers.«arxiv-2502.13869».isPerfectMatchingFor_matchingEquiv`,
  `Papers.«arxiv-2502.13869».incidenceProjectDigraph`,
  `Papers.«arxiv-2502.13869».incidenceBlockTriangularize`,
  `Papers.«arxiv-2502.13869».hasStrongHallProperty_of_mem_incidenceBlockTriangularize`,
  `Papers.«arxiv-2502.13869».length_incidenceBlockTriangularize_of_mem`,
  `Papers.«arxiv-2502.13869».algExprJacobian`,
  `Papers.«arxiv-2502.13869».exists_lowerTriangular_incidenceMatrix_iff_forall_card_eq_one`,
  `Papers.«arxiv-2502.13869».exists_lowerTriangular_incidence_and_jacobian_iff_forall_card_eq_one`.
* `Papers.«arxiv-2502.13869».realizeIncidence`, `Papers.«arxiv-2502.13869».IsValidAggregationList`.

## Source correspondence

* Section 2.2, Table 1 (`\label{tab:subroutines}`) and Section 2.3 (`\label{sec:bipartite}`):
  `Papers.«arxiv-2502.13869».bipartiteGraph`, `Papers.«arxiv-2502.13869».linearBipartiteGraph`,
  `Papers.«arxiv-2502.13869».inducedSubgraph`, `Papers.«arxiv-2502.13869».incidenceMatrix`,
  `Papers.«arxiv-2502.13869».IsBipartiteMatching`, `Papers.«arxiv-2502.13869».IsLinearMatching`,
  `Papers.«arxiv-2502.13869».matchingSubgraph_isMatching`,
  `Papers.«arxiv-2502.13869».matchingOnInducedSubgraph_isPerfectMatching`,
  `Papers.«arxiv-2502.13869».twoByTwoSystem_multiple_perfect_matchings`,
  `Papers.«arxiv-2502.13869».hasStrongHallProperty_of_mem_incidenceBlockTriangularize`,
  `Papers.«arxiv-2502.13869».length_incidenceBlockTriangularize_of_mem`,
  `Papers.«arxiv-2502.13869».exists_lowerTriangular_incidence_and_jacobian_iff_forall_card_eq_one`,
  `Papers.«arxiv-2502.13869».realizeIncidence`, `Papers.«arxiv-2502.13869».IsValidAggregationList`.
* Appendix A (`\label{sec:block-triang}`, Algorithms 7–9 `\label{alg:block-triangularize}`,
  `\label{alg:project}`, `\label{alg:compress}`): `Papers.«arxiv-2502.13869».matchingEquiv`,
  `Papers.«arxiv-2502.13869».incidenceProjectDigraph`,
  `Papers.«arxiv-2502.13869».isAcyclic_condensation_incidenceProjectDigraph`,
  `Papers.«arxiv-2502.13869».incidenceBlockTriangularize`.

-/

public section

namespace Papers.arxiv_2502_13869

open scoped Matrix Digraph

/-! ### Section 1: Variable-Constraint Bipartite and Linear Incidence Graphs -/

section BipartiteIncidence

variable {R X ι : Type*} [CommRing R] [DecidableEq X]

/-- Variable-constraint incidence relation: variable `x` participates in constraint `c`. -/
def bipartiteIncidence (C : ι → AlgExpr R X) (x : X) (c : ι) : Prop := x ∈ (C c).allVars

theorem bipartiteIncidence_def (C : ι → AlgExpr R X) (x : X) (c : ι) :
    bipartiteIncidence C x c ↔ x ∈ (C c).allVars := by rfl
@[simp, grind =] theorem bipartiteIncidence_iff {C : ι → AlgExpr R X} {x : X} {c : ι} :
    bipartiteIncidence C x c ↔ x ∈ (C c).allVars := by rfl

/-- Bipartite simple graph on `X ⊕ ι` connecting variable `.inl x` and constraint `.inr c` whenever
`x ∈ (C c).allVars`. -/
def bipartiteGraph (C : ι → AlgExpr R X) : SimpleGraph (X ⊕ ι) where
  Adj
    | .inl x, .inr c | .inr c, .inl x => bipartiteIncidence C x c
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp, grind =] theorem bipartiteGraph_adj_inl_inr (C : ι → AlgExpr R X) (x : X) (c : ι) :
    (bipartiteGraph C).Adj (.inl x) (.inr c) ↔ x ∈ (C c).allVars := by rfl
@[simp, grind =] theorem bipartiteGraph_adj_inr_inl (C : ι → AlgExpr R X) (c : ι) (x : X) :
    (bipartiteGraph C).Adj (.inr c) (.inl x) ↔ x ∈ (C c).allVars := by rfl
@[simp] theorem not_bipartiteGraph_adj_inl_inl (C : ι → AlgExpr R X) (x₁ x₂ : X) :
    ¬(bipartiteGraph C).Adj (.inl x₁) (.inl x₂) := by intro h; exact h
@[simp] theorem not_bipartiteGraph_adj_inr_inr (C : ι → AlgExpr R X) (c₁ c₂ : ι) :
    ¬(bipartiteGraph C).Adj (.inr c₁) (.inr c₂) := by intro h; exact h

/-- `bipartiteGraph C` is bipartite between variable nodes `Set.range Sum.inl` and constraint nodes
`Set.range Sum.inr`. -/
theorem bipartiteGraph_isBipartiteWith (C : ι → AlgExpr R X) :
    (bipartiteGraph C).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  ⟨Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ Sum.inl_ne_inr (ha.trans hb.symm),
    fun u v hadj ↦ by cases u <;> cases v <;> simp at hadj ⊢⟩

/-- Zero-one variable-constraint incidence matrix with rows indexed by constraints `ι` and columns
indexed by variables `X`. -/
def incidenceMatrix (C : ι → AlgExpr R X) : Matrix ι X ℕ :=
  Matrix.of fun c x ↦ if x ∈ (C c).allVars then 1 else 0

theorem incidenceMatrix_def (C : ι → AlgExpr R X) :
    incidenceMatrix C = Matrix.of fun c x ↦ if x ∈ (C c).allVars then 1 else 0 := by rfl
@[simp, grind =] theorem incidenceMatrix_apply (C : ι → AlgExpr R X) (c : ι) (x : X) :
    incidenceMatrix C c x = if x ∈ (C c).allVars then 1 else 0 := by rfl

/-- An entry of `incidenceMatrix C` equals `1` if and only if `x ∈ (C c).allVars`. -/
theorem incidenceMatrix_eq_one_iff (C : ι → AlgExpr R X) (c : ι) (x : X) :
    incidenceMatrix C c x = 1 ↔ x ∈ (C c).allVars := by simp

/-- An entry of `incidenceMatrix C` equals `0` if and only if `x ∉ (C c).allVars`. -/
theorem incidenceMatrix_eq_zero_iff (C : ι → AlgExpr R X) (c : ι) (x : X) :
    incidenceMatrix C c x = 0 ↔ x ∉ (C c).allVars := by simp

end BipartiteIncidence

section LinearBipartiteIncidence

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- Linear variable-constraint incidence relation: variable `x` participates linearly in constraint
`c`. -/
def linearIncidence (C : ι → AlgExpr R X) (x : X) (c : ι) : Prop := x ∈ (C c).linearVars

theorem linearIncidence_def (C : ι → AlgExpr R X) (x : X) (c : ι) :
    linearIncidence C x c ↔ x ∈ (C c).linearVars := by rfl
@[simp, grind =] theorem linearIncidence_iff {C : ι → AlgExpr R X} {x : X} {c : ι} :
    linearIncidence C x c ↔ x ∈ (C c).linearVars := by rfl

/-- Every linear variable-constraint edge is an edge of the full bipartite incidence relation. -/
theorem linearIncidence_imp_bipartiteIncidence {C : ι → AlgExpr R X} {x : X} {c : ι}
    (h : linearIncidence C x c) : bipartiteIncidence C x c :=
  bipartiteIncidence_iff.mpr ((C c).linearVars_subset_allVars (linearIncidence_iff.mp h))

/-- Linear bipartite simple graph on `X ⊕ ι` connecting variable `.inl x` and constraint `.inr c`
whenever `x ∈ (C c).linearVars`. -/
def linearBipartiteGraph (C : ι → AlgExpr R X) : SimpleGraph (X ⊕ ι) where
  Adj
    | .inl x, .inr c | .inr c, .inl x => linearIncidence C x c
    | .inl _, .inl _ | .inr _, .inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

@[simp, grind =] theorem linearBipartiteGraph_adj_inl_inr (C : ι → AlgExpr R X) (x : X) (c : ι) :
    (linearBipartiteGraph C).Adj (.inl x) (.inr c) ↔ x ∈ (C c).linearVars := by rfl
@[simp, grind =] theorem linearBipartiteGraph_adj_inr_inl (C : ι → AlgExpr R X) (c : ι) (x : X) :
    (linearBipartiteGraph C).Adj (.inr c) (.inl x) ↔ x ∈ (C c).linearVars := by rfl
@[simp] theorem not_linearBipartiteGraph_adj_inl_inl (C : ι → AlgExpr R X) (x₁ x₂ : X) :
    ¬(linearBipartiteGraph C).Adj (.inl x₁) (.inl x₂) := by intro h; exact h
@[simp] theorem not_linearBipartiteGraph_adj_inr_inr (C : ι → AlgExpr R X) (c₁ c₂ : ι) :
    ¬(linearBipartiteGraph C).Adj (.inr c₁) (.inr c₂) := by intro h; exact h

/-- `linearBipartiteGraph C` is bipartite between `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem linearBipartiteGraph_isBipartiteWith (C : ι → AlgExpr R X) :
    (linearBipartiteGraph C).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  ⟨Set.disjoint_left.mpr fun _ ⟨_, ha⟩ ⟨_, hb⟩ ↦ Sum.inl_ne_inr (ha.trans hb.symm),
    fun u v hadj ↦ by cases u <;> cases v <;> simp at hadj ⊢⟩

/-- The linear bipartite incidence graph is a spanning subgraph of the full bipartite incidence
graph. -/
theorem linearBipartiteGraph_le_bipartiteGraph (C : ι → AlgExpr R X) :
    linearBipartiteGraph C ≤ bipartiteGraph C := by
  intro u v hadj; cases u <;> cases v
  exacts [False.elim hadj, linearIncidence_imp_bipartiteIncidence hadj,
    linearIncidence_imp_bipartiteIncidence hadj, False.elim hadj]

end LinearBipartiteIncidence

/-! ### Section 2: Edge-Induced Subgraphs and Canonical Matching Subgraphs -/

section InducedAndMatchingSubgraph

variable {X ι : Type*}

/-- Set of vertices in `X ⊕ ι` incident to at least one variable-constraint pair in `M`. -/
def incidentVerts (M : Finset (X × ι)) : Set (X ⊕ ι) :=
  {v | match v with | .inl x => ∃ p ∈ M, p.1 = x | .inr c => ∃ p ∈ M, p.2 = c}

theorem incidentVerts_def (M : Finset (X × ι)) :
    incidentVerts M =
      {v | match v with | .inl x => ∃ p ∈ M, p.1 = x | .inr c => ∃ p ∈ M, p.2 = c} := by rfl
@[simp, grind =] theorem inl_mem_incidentVerts (M : Finset (X × ι)) (x : X) :
    Sum.inl x ∈ incidentVerts M ↔ ∃ p ∈ M, p.1 = x := by rfl
@[simp, grind =] theorem inr_mem_incidentVerts (M : Finset (X × ι)) (c : ι) :
    Sum.inr c ∈ incidentVerts M ↔ ∃ p ∈ M, p.2 = c := by rfl

/-- Subgraph of a bipartite graph `G : SimpleGraph (X ⊕ ι)` induced by the endpoints of a finite
edge set `M : Finset (X × ι)`. -/
def inducedSubgraph (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι)) : G.Subgraph :=
  (⊤ : G.Subgraph).induce (incidentVerts M)

theorem inducedSubgraph_def (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι)) :
    inducedSubgraph G M = (⊤ : G.Subgraph).induce (incidentVerts M) := by rfl
@[simp, grind =] theorem inducedSubgraph_verts (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι)) :
    (inducedSubgraph G M).verts = incidentVerts M := by rfl
@[simp, grind =] theorem inducedSubgraph_adj (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (u v : X ⊕ ι) :
    (inducedSubgraph G M).Adj u v ↔ u ∈ incidentVerts M ∧ v ∈ incidentVerts M ∧ G.Adj u v := by
  simp [inducedSubgraph_def]

/-- `inducedSubgraph G M` is an induced subgraph of `G`. -/
theorem inducedSubgraph_isInduced (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι)) :
    (inducedSubgraph G M).IsInduced :=
  SimpleGraph.Subgraph.isInduced_iff_exists_eq_induce_top _ |>.mpr
    ⟨incidentVerts M, inducedSubgraph_def G M⟩

/-- Subgraph of `G : SimpleGraph (X ⊕ ι)` with vertex set `incidentVerts M` and edges strictly
between `.inl p.1` and `.inr p.2` for `(p.1, p.2) ∈ M`. -/
def matchingSubgraph (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) : G.Subgraph where
  verts := incidentVerts M
  Adj
    | .inl x, .inr c | .inr c, .inl x => (x, c) ∈ M
    | .inl _, .inl _ | .inr _, .inr _ => False
  adj_sub := by
    intro u v hadj; cases u <;> cases v
    exacts [False.elim hadj, hM _ hadj, (hM _ hadj).symm, False.elim hadj]
  edge_vert := by
    intro u v hadj; cases u <;> cases v
    exacts [False.elim hadj, ⟨_, hadj, rfl⟩, ⟨_, hadj, rfl⟩, False.elim hadj]
  symm := ⟨fun u v hadj ↦ by cases u <;> cases v <;> exact hadj⟩

@[simp, grind =] theorem matchingSubgraph_verts (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) :
    (matchingSubgraph G M hM).verts = incidentVerts M := by rfl
@[simp, grind =] theorem matchingSubgraph_adj_inl_inr (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) (x : X) (c : ι) :
    (matchingSubgraph G M hM).Adj (.inl x) (.inr c) ↔ (x, c) ∈ M := by rfl
@[simp, grind =] theorem matchingSubgraph_adj_inr_inl (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) (c : ι) (x : X) :
    (matchingSubgraph G M hM).Adj (.inr c) (.inl x) ↔ (x, c) ∈ M := by rfl
@[simp] theorem not_matchingSubgraph_adj_inl_inl (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) (x₁ x₂ : X) :
    ¬(matchingSubgraph G M hM).Adj (.inl x₁) (.inl x₂) := by intro h; exact h
@[simp] theorem not_matchingSubgraph_adj_inr_inr (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) (c₁ c₂ : ι) :
    ¬(matchingSubgraph G M hM).Adj (.inr c₁) (.inr c₂) := by intro h; exact h

/-- `matchingSubgraph G M hM` is a subgraph of `inducedSubgraph G M`. -/
theorem matchingSubgraph_le_inducedSubgraph (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) :
    matchingSubgraph G M hM ≤ inducedSubgraph G M := by
  refine ⟨by simp, fun {u v} hadj ↦ ?_⟩
  rw [inducedSubgraph_adj]
  exact ⟨(matchingSubgraph G M hM).edge_vert hadj,
    (matchingSubgraph G M hM).edge_vert ((matchingSubgraph G M hM).adj_symm hadj),
    (matchingSubgraph G M hM).adj_sub hadj⟩

/-- `matchingSubgraph G M hM` and `inducedSubgraph G M` have identical vertex sets. -/
theorem matchingSubgraph_verts_eq_inducedSubgraph_verts (G : SimpleGraph (X ⊕ ι))
    (M : Finset (X × ι)) (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) :
    (matchingSubgraph G M hM).verts = (inducedSubgraph G M).verts := by simp

/-- Whenever `Prod.fst` and `Prod.snd` are injective on `M`, `matchingSubgraph G M hM` satisfies
`SimpleGraph.Subgraph.IsMatching`. -/
theorem matchingSubgraph_isMatching (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    (matchingSubgraph G M hM).IsMatching := by
  intro v hv; rw [matchingSubgraph_verts] at hv
  cases v with
  | inl x =>
    obtain ⟨⟨x', c⟩, hp, rfl⟩ := inl_mem_incidentVerts M x |>.mp hv
    refine ⟨.inr c, hp, fun w hw ↦ ?_⟩; cases w with
    | inl _ => exact False.elim hw
    | inr c' => exact congrArg Sum.inr (Prod.mk.inj (hfst hw hp rfl)).2
  | inr c =>
    obtain ⟨⟨x, c'⟩, hp, rfl⟩ := inr_mem_incidentVerts M c |>.mp hv
    refine ⟨.inl x, hp, fun w hw ↦ ?_⟩; cases w with
    | inl x' => exact congrArg Sum.inl (Prod.mk.inj (hsnd hw hp rfl)).1
    | inr _ => exact False.elim hw

/-- Spanning subgraph of `(inducedSubgraph G M).coe` formed by the edges of `M` itself. -/
def matchingOnInducedSubgraph (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2)) :
    (inducedSubgraph G M).coe.Subgraph where
  verts := Set.univ
  Adj u v := (matchingSubgraph G M hM).Adj u.1 v.1
  adj_sub hadj := (matchingSubgraph_le_inducedSubgraph G M hM).2 hadj
  edge_vert _ := Set.mem_univ _
  symm := ⟨fun _ _ hadj ↦ (matchingSubgraph G M hM).adj_symm hadj⟩

/-- Every subgraph induced by a matching `M` admits `M` itself as a perfect matching
(`SimpleGraph.Subgraph.IsPerfectMatching`). -/
theorem matchingOnInducedSubgraph_isPerfectMatching (G : SimpleGraph (X ⊕ ι)) (M : Finset (X × ι))
    (hM : ∀ p ∈ M, G.Adj (.inl p.1) (.inr p.2))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    (matchingOnInducedSubgraph G M hM).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]; intro u
  have hu : u.1 ∈ (matchingSubgraph G M hM).verts := by
    simpa [matchingSubgraph_verts_eq_inducedSubgraph_verts G M hM] using u.2
  obtain ⟨w, hadj, huniq⟩ := matchingSubgraph_isMatching G M hM hfst hsnd hu
  have hw : w ∈ (inducedSubgraph G M).verts := by
    rw [← matchingSubgraph_verts_eq_inducedSubgraph_verts G M hM]
    exact (matchingSubgraph G M hM).edge_vert ((matchingSubgraph G M hM).adj_symm hadj)
  exact ⟨⟨w, hw⟩, hadj, fun w' hw' ↦ Subtype.ext (huniq w'.1 hw')⟩

end InducedAndMatchingSubgraph

/-! ### Section 3: Variable-Constraint Bipartite and Linear Matchings -/

section BipartiteMatching

variable {R X ι : Type*} [CommRing R] [DecidableEq X]

/-- `M : Finset (X × ι)` is a bipartite variable-constraint matching on `(X_sub, C_sub)` for
`C : ι → AlgExpr R X` if every pair `(x, c) ∈ M` lies in `X_sub × C_sub` with `x ∈ (C c).allVars`
and `Prod.fst` and `Prod.snd` are injective on `M`. -/
def IsBipartiteMatching (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι)
    (M : Finset (X × ι)) : Prop :=
  (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).allVars) ∧
    Set.InjOn Prod.fst (M : Set (X × ι)) ∧ Set.InjOn Prod.snd (M : Set (X × ι))

theorem isBipartiteMatching_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι)
    (M : Finset (X × ι)) :
    IsBipartiteMatching C X_sub C_sub M ↔
      (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).allVars) ∧
        Set.InjOn Prod.fst (M : Set (X × ι)) ∧ Set.InjOn Prod.snd (M : Set (X × ι)) := by rfl

@[simp, grind =] theorem isBipartiteMatching_iff {C : ι → AlgExpr R X} {X_sub : Finset X}
    {C_sub : Finset ι} {M : Finset (X × ι)} :
    IsBipartiteMatching C X_sub C_sub M ↔
      (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).allVars) ∧
        Set.InjOn Prod.fst (M : Set (X × ι)) ∧ Set.InjOn Prod.snd (M : Set (X × ι)) := by rfl

theorem isBipartiteMatching_empty (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : IsBipartiteMatching C X_sub C_sub ∅ := by simp

namespace IsBipartiteMatching

variable {C : ι → AlgExpr R X} {X_sub : Finset X} {C_sub : Finset ι} {M : Finset (X × ι)}

theorem fst_mem (hM : IsBipartiteMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.1 ∈ X_sub := ((isBipartiteMatching_iff.mp hM).1 p hp).1
theorem snd_mem (hM : IsBipartiteMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.2 ∈ C_sub := ((isBipartiteMatching_iff.mp hM).1 p hp).2.1
theorem mem_allVars (hM : IsBipartiteMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.1 ∈ (C p.2).allVars := ((isBipartiteMatching_iff.mp hM).1 p hp).2.2
theorem bipartiteGraph_adj (hM : IsBipartiteMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    (bipartiteGraph C).Adj (.inl p.1) (.inr p.2) :=
  (bipartiteGraph_adj_inl_inr C p.1 p.2).mpr (hM.mem_allVars hp)
theorem injOn_fst (hM : IsBipartiteMatching C X_sub C_sub M) :
    Set.InjOn Prod.fst (M : Set (X × ι)) := (isBipartiteMatching_iff.mp hM).2.1
theorem injOn_snd (hM : IsBipartiteMatching C X_sub C_sub M) :
    Set.InjOn Prod.snd (M : Set (X × ι)) := (isBipartiteMatching_iff.mp hM).2.2

/-- Every `IsBipartiteMatching` induces a `SimpleGraph.Subgraph.IsMatching` subgraph of
`bipartiteGraph C`. -/
theorem isMatching (hM : IsBipartiteMatching C X_sub C_sub M) :
    (matchingSubgraph (bipartiteGraph C) M fun _ hp ↦ hM.bipartiteGraph_adj hp).IsMatching :=
  matchingSubgraph_isMatching (bipartiteGraph C) M (fun _ hp ↦ hM.bipartiteGraph_adj hp)
    hM.injOn_fst hM.injOn_snd

/-- Every `IsBipartiteMatching` spans a `SimpleGraph.Subgraph.IsPerfectMatching` on its induced
subgraph `inducedSubgraph (bipartiteGraph C) M`. -/
theorem isPerfectMatching_on_inducedSubgraph (hM : IsBipartiteMatching C X_sub C_sub M) :
    (matchingOnInducedSubgraph (bipartiteGraph C) M
      fun _ hp ↦ hM.bipartiteGraph_adj hp).IsPerfectMatching :=
  matchingOnInducedSubgraph_isPerfectMatching (bipartiteGraph C) M
    (fun _ hp ↦ hM.bipartiteGraph_adj hp) hM.injOn_fst hM.injOn_snd

/-- The cardinality of any bipartite matching on `(X_sub, C_sub)` is at most
`min X_sub.card C_sub.card`. -/
theorem card_le_min (hM : IsBipartiteMatching C X_sub C_sub M) :
    M.card ≤ min X_sub.card C_sub.card := by
  classical
  refine le_min ?_ ?_
  · rw [← Finset.card_image_of_injOn hM.injOn_fst]
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact hM.fst_mem hp
  · rw [← Finset.card_image_of_injOn hM.injOn_snd]
    refine Finset.card_le_card fun c hc ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc; exact hM.snd_mem hp

end IsBipartiteMatching

end BipartiteMatching

section LinearMatching

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- `M : Finset (X × ι)` is a linear variable-constraint matching on `(X_sub, C_sub)` for
`C : ι → AlgExpr R X` if every pair `(x, c) ∈ M` lies in `X_sub × C_sub` with
`x ∈ (C c).linearVars` and `Prod.fst` and `Prod.snd` are injective on `M`. -/
def IsLinearMatching (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι)
    (M : Finset (X × ι)) : Prop :=
  (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).linearVars) ∧
    Set.InjOn Prod.fst (M : Set (X × ι)) ∧ Set.InjOn Prod.snd (M : Set (X × ι))

theorem isLinearMatching_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι)
    (M : Finset (X × ι)) :
    IsLinearMatching C X_sub C_sub M ↔
      (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).linearVars) ∧
        Set.InjOn Prod.fst (M : Set (X × ι)) ∧ Set.InjOn Prod.snd (M : Set (X × ι)) := by rfl

@[simp, grind =] theorem isLinearMatching_iff {C : ι → AlgExpr R X} {X_sub : Finset X}
    {C_sub : Finset ι} {M : Finset (X × ι)} :
    IsLinearMatching C X_sub C_sub M ↔
      (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).linearVars) ∧
        Set.InjOn Prod.fst (M : Set (X × ι)) ∧ Set.InjOn Prod.snd (M : Set (X × ι)) := by rfl

theorem isLinearMatching_empty (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : IsLinearMatching C X_sub C_sub ∅ := by simp

namespace IsLinearMatching

variable {C : ι → AlgExpr R X} {X_sub : Finset X} {C_sub : Finset ι} {M : Finset (X × ι)}

/-- Every linear matching is also a bipartite matching of the full incidence graph. -/
theorem toIsBipartiteMatching (hM : IsLinearMatching C X_sub C_sub M) :
    IsBipartiteMatching C X_sub C_sub M := by
  obtain ⟨hmem, hfst, hsnd⟩ := isLinearMatching_iff.mp hM
  exact isBipartiteMatching_iff.mpr
    ⟨fun p hp ↦ ⟨(hmem p hp).1, (hmem p hp).2.1,
      (C p.2).linearVars_subset_allVars (hmem p hp).2.2⟩, hfst, hsnd⟩

theorem fst_mem (hM : IsLinearMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.1 ∈ X_sub := hM.toIsBipartiteMatching.fst_mem hp
theorem snd_mem (hM : IsLinearMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.2 ∈ C_sub := hM.toIsBipartiteMatching.snd_mem hp
theorem mem_linearVars (hM : IsLinearMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.1 ∈ (C p.2).linearVars := ((isLinearMatching_iff.mp hM).1 p hp).2.2
theorem mem_allVars (hM : IsLinearMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.1 ∈ (C p.2).allVars := hM.toIsBipartiteMatching.mem_allVars hp
theorem linearBipartiteGraph_adj (hM : IsLinearMatching C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    (linearBipartiteGraph C).Adj (.inl p.1) (.inr p.2) :=
  (linearBipartiteGraph_adj_inl_inr C p.1 p.2).mpr (hM.mem_linearVars hp)
theorem injOn_fst (hM : IsLinearMatching C X_sub C_sub M) :
    Set.InjOn Prod.fst (M : Set (X × ι)) := (isLinearMatching_iff.mp hM).2.1
theorem injOn_snd (hM : IsLinearMatching C X_sub C_sub M) :
    Set.InjOn Prod.snd (M : Set (X × ι)) := (isLinearMatching_iff.mp hM).2.2

/-- Every `IsLinearMatching` induces a `SimpleGraph.Subgraph.IsMatching` subgraph of
`linearBipartiteGraph C`. -/
theorem isMatching (hM : IsLinearMatching C X_sub C_sub M) :
    (matchingSubgraph (linearBipartiteGraph C) M
      fun _ hp ↦ hM.linearBipartiteGraph_adj hp).IsMatching :=
  matchingSubgraph_isMatching (linearBipartiteGraph C) M
    (fun _ hp ↦ hM.linearBipartiteGraph_adj hp) hM.injOn_fst hM.injOn_snd

/-- Every `IsLinearMatching` spans a `SimpleGraph.Subgraph.IsPerfectMatching` on its induced
subgraph `inducedSubgraph (linearBipartiteGraph C) M`. -/
theorem isPerfectMatching_on_inducedSubgraph (hM : IsLinearMatching C X_sub C_sub M) :
    (matchingOnInducedSubgraph (linearBipartiteGraph C) M
      fun _ hp ↦ hM.linearBipartiteGraph_adj hp).IsPerfectMatching :=
  matchingOnInducedSubgraph_isPerfectMatching (linearBipartiteGraph C) M
    (fun _ hp ↦ hM.linearBipartiteGraph_adj hp) hM.injOn_fst hM.injOn_snd

/-- The cardinality of any linear matching on `(X_sub, C_sub)` is at most
`min X_sub.card C_sub.card`. -/
theorem card_le_min (hM : IsLinearMatching C X_sub C_sub M) :
    M.card ≤ min X_sub.card C_sub.card := hM.toIsBipartiteMatching.card_le_min

end IsLinearMatching

end LinearMatching

/-! ### Section 4: Block Triangularization and Strong Hall Irreducibility Bridges -/

section MatchingEquiv

variable {X ι : Type*}

/-- When `Prod.fst` is injective on `M`, `Fintype.card (Digraph.edgeBlockCols M) = M.card`. -/
theorem card_edgeBlockCols_eq_of_injOn_fst [DecidableEq X] (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) :
    Fintype.card (Digraph.edgeBlockCols M) = M.card := by
  rw [Fintype.card_coe, Digraph.edgeBlockCols_def, Finset.card_image_of_injOn hfst]

/-- When `Prod.snd` is injective on `M`, `Fintype.card (Digraph.edgeBlockRows M) = M.card`. -/
theorem card_edgeBlockRows_eq_of_injOn_snd [DecidableEq ι] (M : Finset (X × ι))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    Fintype.card (Digraph.edgeBlockRows M) = M.card := by
  rw [Fintype.card_coe, Digraph.edgeBlockRows_def, Finset.card_image_of_injOn hsnd]

variable [DecidableEq X] [DecidableEq ι]

/-- Bijection between matched variables `Digraph.edgeBlockCols M` and matched constraints
`Digraph.edgeBlockRows M` sending each `a` to the unique `b` with `(a, b) ∈ M`. -/
noncomputable def matchingEquiv (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    Digraph.edgeBlockCols M ≃ Digraph.edgeBlockRows M where
  toFun a :=
    let p := Classical.choose (Digraph.mem_edgeBlockCols_iff.mp a.2)
    have hp := Classical.choose_spec (Digraph.mem_edgeBlockCols_iff.mp a.2)
    ⟨p.2, Digraph.mem_edgeBlockRows_iff.mpr ⟨p, hp.1, rfl⟩⟩
  invFun b :=
    let q := Classical.choose (Digraph.mem_edgeBlockRows_iff.mp b.2)
    have hq := Classical.choose_spec (Digraph.mem_edgeBlockRows_iff.mp b.2)
    ⟨q.1, Digraph.mem_edgeBlockCols_iff.mpr ⟨q, hq.1, rfl⟩⟩
  left_inv a := by
    apply Subtype.ext
    set p := Classical.choose (Digraph.mem_edgeBlockCols_iff.mp a.2)
    have hp := Classical.choose_spec (Digraph.mem_edgeBlockCols_iff.mp a.2)
    have hmem : p.2 ∈ Digraph.edgeBlockRows M := Digraph.mem_edgeBlockRows_iff.mpr ⟨p, hp.1, rfl⟩
    set q := Classical.choose (Digraph.mem_edgeBlockRows_iff.mp hmem)
    have hq := Classical.choose_spec (Digraph.mem_edgeBlockRows_iff.mp hmem)
    exact (congrArg Prod.fst (hsnd hq.1 hp.1 hq.2)).trans hp.2
  right_inv b := by
    apply Subtype.ext
    set q := Classical.choose (Digraph.mem_edgeBlockRows_iff.mp b.2)
    have hq := Classical.choose_spec (Digraph.mem_edgeBlockRows_iff.mp b.2)
    have hmem : q.1 ∈ Digraph.edgeBlockCols M := Digraph.mem_edgeBlockCols_iff.mpr ⟨q, hq.1, rfl⟩
    set p := Classical.choose (Digraph.mem_edgeBlockCols_iff.mp hmem)
    have hp := Classical.choose_spec (Digraph.mem_edgeBlockCols_iff.mp hmem)
    exact (congrArg Prod.snd (hfst hp.1 hq.1 hp.2)).trans hq.2

/-- Every matched variable `a : Digraph.edgeBlockCols M` forms a matched edge
`(a.1, (matchingEquiv M hfst hsnd a).1) ∈ M`. -/
@[simp] theorem matchingEquiv_mem (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) (a : Digraph.edgeBlockCols M) :
    (a.1, (matchingEquiv M hfst hsnd a).1) ∈ M := by
  change (a.1, (Classical.choose (Digraph.mem_edgeBlockCols_iff.mp a.2)).2) ∈ M
  have hp := Classical.choose_spec (Digraph.mem_edgeBlockCols_iff.mp a.2)
  have heq : (a.1, (Classical.choose (Digraph.mem_edgeBlockCols_iff.mp a.2)).2) =
      Classical.choose (Digraph.mem_edgeBlockCols_iff.mp a.2) := Prod.ext hp.2.symm rfl
  exact heq ▸ hp.1

/-- Every matched constraint `b : Digraph.edgeBlockRows M` forms a matched edge
`(((matchingEquiv M hfst hsnd).symm b).1, b.1) ∈ M`. -/
@[simp] theorem matchingEquiv_symm_mem (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) (b : Digraph.edgeBlockRows M) :
    (((matchingEquiv M hfst hsnd).symm b).1, b.1) ∈ M := by
  simpa using matchingEquiv_mem M hfst hsnd ((matchingEquiv M hfst hsnd).symm b)

/-- Characterization of `matchingEquiv` values by membership in `M`. -/
theorem matchingEquiv_apply_eq_iff (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) (a : Digraph.edgeBlockCols M) (c : ι) :
    (matchingEquiv M hfst hsnd a).1 = c ↔ (a.1, c) ∈ M :=
  ⟨fun h ↦ h ▸ matchingEquiv_mem M hfst hsnd a,
    fun hmem ↦ (Prod.mk.inj (hfst (matchingEquiv_mem M hfst hsnd a) hmem rfl)).2⟩

end MatchingEquiv

section IncidenceBlockTriangularize

variable {R X ι : Type*} [CommRing R] [DecidableEq X] [DecidableEq ι]

/-- Whenever every pair `(x, c) ∈ M` satisfies `x ∈ (C c).allVars`, `matchingEquiv M hfst hsnd` is
a perfect matching (`Digraph.IsPerfectMatchingFor`) for the restricted incidence relation on
`(Digraph.edgeBlockCols M, Digraph.edgeBlockRows M)`. -/
theorem isPerfectMatchingFor_matchingEquiv (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι)))
    (hinc : ∀ p ∈ M, p.1 ∈ (C p.2).allVars) :
    Digraph.IsPerfectMatchingFor
      (Digraph.restrictRel (bipartiteIncidence C)
        (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
      (matchingEquiv M hfst hsnd) :=
  fun a ↦ (Digraph.restrictRel_apply _ _ _ _ _).mpr
    (bipartiteIncidence_iff.mpr (hinc _ (matchingEquiv_mem M hfst hsnd a)))

/-- Duff–Reid directed projection graph on matched variables `Digraph.edgeBlockCols M` induced by
`C` and `matchingEquiv M hfst hsnd`. -/
noncomputable def incidenceProjectDigraph (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    Digraph (Digraph.edgeBlockCols M) :=
  Digraph.bipartiteProject
    (Digraph.restrictRel (bipartiteIncidence C) (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
    (matchingEquiv M hfst hsnd)

theorem incidenceProjectDigraph_def (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    incidenceProjectDigraph C M hfst hsnd =
      Digraph.bipartiteProject
        (Digraph.restrictRel (bipartiteIncidence C)
          (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
        (matchingEquiv M hfst hsnd) := by rfl

@[simp, grind =] theorem incidenceProjectDigraph_adj (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι)))
    (a₁ a₂ : Digraph.edgeBlockCols M) :
    (incidenceProjectDigraph C M hfst hsnd).Adj a₁ a₂ ↔
      a₁.1 ∈ (C (matchingEquiv M hfst hsnd a₂).1).allVars := by
  simp [incidenceProjectDigraph_def]

/-- Compressing the strongly connected components of `incidenceProjectDigraph C M hfst hsnd` yields
a directed acyclic condensation graph. -/
theorem isAcyclic_condensation_incidenceProjectDigraph (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    (incidenceProjectDigraph C M hfst hsnd).condensation.IsAcyclic :=
  Digraph.isAcyclic_condensation _

private theorem unrestrictPair_injective {A B : Type*} {pA : A → Prop} {pB : B → Prop} :
    Function.Injective (fun p : Subtype pA × Subtype pB ↦ (p.1.1, p.2.1)) :=
  fun _ _ h ↦ Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)

/-- Ordered irreducible block-lower-triangular partition of a variable-constraint matching `M`
induced by `Digraph.blockTriangularize` on `(Digraph.edgeBlockCols M, Digraph.edgeBlockRows M)`. -/
noncomputable def incidenceBlockTriangularize (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) : List (Finset (X × ι)) :=
  (Digraph.blockTriangularize
    (Digraph.restrictRel (bipartiteIncidence C) (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
    (matchingEquiv M hfst hsnd)).map (Finset.image fun p ↦ (p.1.1, p.2.1))

theorem incidenceBlockTriangularize_def (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    incidenceBlockTriangularize C M hfst hsnd =
      (Digraph.blockTriangularize
        (Digraph.restrictRel (bipartiteIncidence C)
          (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
        (matchingEquiv M hfst hsnd)).map (Finset.image fun p ↦ (p.1.1, p.2.1)) := by rfl

/-- The number of blocks in `incidenceBlockTriangularize C M hfst hsnd` equals the number of
strongly connected components of `incidenceProjectDigraph C M hfst hsnd`. -/
theorem length_incidenceBlockTriangularize (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    (incidenceBlockTriangularize C M hfst hsnd).length =
      Fintype.card (incidenceProjectDigraph C M hfst hsnd).SCC := by
  rw [incidenceBlockTriangularize_def, incidenceProjectDigraph_def, List.length_map,
    Digraph.length_blockTriangularize]; rfl

/-- Every block `T ∈ incidenceBlockTriangularize C M hfst hsnd` is a subset of `M`. -/
theorem subset_of_mem_incidenceBlockTriangularize {C : ι → AlgExpr R X} {M : Finset (X × ι)}
    {hfst : Set.InjOn Prod.fst (M : Set (X × ι))} {hsnd : Set.InjOn Prod.snd (M : Set (X × ι))}
    {T : Finset (X × ι)} (hT : T ∈ incidenceBlockTriangularize C M hfst hsnd) : T ⊆ M := by
  rw [incidenceBlockTriangularize_def, List.mem_map] at hT
  obtain ⟨B, hB, rfl⟩ := hT
  intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
  rw [Digraph.snd_eq_of_mem_blockTriangularize hB hp]; exact matchingEquiv_mem M hfst hsnd p.1

/-- Every block `T ∈ incidenceBlockTriangularize C M hfst hsnd` is nonempty. -/
theorem nonempty_of_mem_incidenceBlockTriangularize {C : ι → AlgExpr R X} {M : Finset (X × ι)}
    {hfst : Set.InjOn Prod.fst (M : Set (X × ι))} {hsnd : Set.InjOn Prod.snd (M : Set (X × ι))}
    {T : Finset (X × ι)} (hT : T ∈ incidenceBlockTriangularize C M hfst hsnd) : T.Nonempty := by
  rw [incidenceBlockTriangularize_def, List.mem_map] at hT
  obtain ⟨B, hB, rfl⟩ := hT; exact (Digraph.nonempty_of_mem_blockTriangularize hB).image _

/-- Every block `T ∈ incidenceBlockTriangularize C M hfst hsnd` has positive cardinality. -/
theorem card_pos_of_mem_incidenceBlockTriangularize {C : ι → AlgExpr R X} {M : Finset (X × ι)}
    {hfst : Set.InjOn Prod.fst (M : Set (X × ι))} {hsnd : Set.InjOn Prod.snd (M : Set (X × ι))}
    {T : Finset (X × ι)} (hT : T ∈ incidenceBlockTriangularize C M hfst hsnd) :
    0 < T.card := (nonempty_of_mem_incidenceBlockTriangularize hT).card_pos

/-- Blocks in `incidenceBlockTriangularize C M hfst hsnd` are pairwise disjoint. -/
theorem pairwise_disjoint_incidenceBlockTriangularize (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    (incidenceBlockTriangularize C M hfst hsnd).Pairwise Disjoint := by
  rw [incidenceBlockTriangularize_def, List.pairwise_map]
  refine (Digraph.pairwise_disjoint_blockTriangularize _ _).imp fun hd ↦
    Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
  obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
  obtain ⟨p₂, hp₂, heq⟩ := Finset.mem_image.mp hq₂
  exact Finset.disjoint_left.mp hd hp₁ (unrestrictPair_injective heq ▸ hp₂)

/-- The sum of block cardinalities in `incidenceBlockTriangularize C M hfst hsnd` equals `M.card`.
-/
theorem sum_map_card_incidenceBlockTriangularize (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    ((incidenceBlockTriangularize C M hfst hsnd).map Finset.card).sum = M.card := by
  rw [incidenceBlockTriangularize_def, List.map_map]
  have hmap :
      List.map (Finset.card ∘ Finset.image fun p ↦ (p.1.1, p.2.1))
        (Digraph.blockTriangularize
          (Digraph.restrictRel (bipartiteIncidence C)
            (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
          (matchingEquiv M hfst hsnd)) =
      List.map Finset.card
        (Digraph.blockTriangularize
          (Digraph.restrictRel (bipartiteIncidence C)
            (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
          (matchingEquiv M hfst hsnd)) :=
    List.map_congr_left fun B _ ↦ Finset.card_image_of_injective B unrestrictPair_injective
  rw [hmap, Digraph.sum_map_card_blockTriangularize]
  exact card_edgeBlockCols_eq_of_injOn_fst M hfst

private theorem mem_foldr_union_finset {α : Type*} [DecidableEq α] {l : List (Finset α)} {x : α} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

/-- The union of all blocks in `incidenceBlockTriangularize C M hfst hsnd` equals `M`. -/
theorem foldr_union_incidenceBlockTriangularize (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    (incidenceBlockTriangularize C M hfst hsnd).foldr (· ∪ ·) ∅ = M := by
  ext q; rw [mem_foldr_union_finset]
  refine ⟨fun ⟨T, hT, hq⟩ ↦ subset_of_mem_incidenceBlockTriangularize hT hq, fun hq ↦ ?_⟩
  let a : Digraph.edgeBlockCols M := ⟨q.1, Digraph.mem_edgeBlockCols_iff.mpr ⟨q, hq, rfl⟩⟩
  have hμa : (matchingEquiv M hfst hsnd a).1 = q.2 :=
    (matchingEquiv_apply_eq_iff M hfst hsnd a q.2).mpr hq
  have hmem_bt : (a, matchingEquiv M hfst hsnd a) ∈
      (Digraph.blockTriangularize
        (Digraph.restrictRel (bipartiteIncidence C)
          (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
        (matchingEquiv M hfst hsnd)).foldr (· ∪ ·) ∅ := by
    rw [Digraph.foldr_union_blockTriangularize]
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  obtain ⟨B, hB, hpB⟩ := mem_foldr_union_finset.mp hmem_bt
  refine ⟨B.image fun p ↦ (p.1.1, p.2.1), ?_,
    Finset.mem_image.mpr ⟨(a, matchingEquiv M hfst hsnd a), hpB, Prod.ext rfl hμa⟩⟩
  rw [incidenceBlockTriangularize_def, List.mem_map]; exact ⟨B, hB, rfl⟩

/-- Inter-block lower triangularity: for block indices `i < j`, no variable `pⱼ.1` in block `j`
participates in any constraint `pᵢ.2` in block `i`. -/
theorem notMem_allVars_of_lt_incidenceBlockTriangularize {C : ι → AlgExpr R X} {M : Finset (X × ι)}
    {hfst : Set.InjOn Prod.fst (M : Set (X × ι))} {hsnd : Set.InjOn Prod.snd (M : Set (X × ι))}
    {i j : ℕ} (hi : i < (incidenceBlockTriangularize C M hfst hsnd).length)
    (hj : j < (incidenceBlockTriangularize C M hfst hsnd).length) (hij : i < j) {pᵢ pⱼ : X × ι}
    (hpᵢ : pᵢ ∈ (incidenceBlockTriangularize C M hfst hsnd)[i])
    (hpⱼ : pⱼ ∈ (incidenceBlockTriangularize C M hfst hsnd)[j]) :
    pⱼ.1 ∉ (C pᵢ.2).allVars := by
  have hi' : i < (Digraph.blockTriangularize
      (Digraph.restrictRel (bipartiteIncidence C)
        (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
      (matchingEquiv M hfst hsnd)).length := by simpa [incidenceBlockTriangularize_def] using hi
  have hj' : j < (Digraph.blockTriangularize
      (Digraph.restrictRel (bipartiteIncidence C)
        (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
      (matchingEquiv M hfst hsnd)).length := by simpa [incidenceBlockTriangularize_def] using hj
  simp only [incidenceBlockTriangularize_def, List.getElem_map] at hpᵢ hpⱼ
  obtain ⟨qᵢ, hqᵢ, rfl⟩ := Finset.mem_image.mp hpᵢ
  obtain ⟨qⱼ, hqⱼ, rfl⟩ := Finset.mem_image.mp hpⱼ
  exact Digraph.not_rel_of_lt_blockTriangularize hi' hj' hij hqᵢ hqⱼ

private theorem isStronglyConnected_incidenceProjectDigraph_of_mem
    {C : ι → AlgExpr R X} {M : Finset (X × ι)}
    {hfst : Set.InjOn Prod.fst (M : Set (X × ι))}
    {hsnd : Set.InjOn Prod.snd (M : Set (X × ι))}
    {T : Finset (X × ι)} (hT : T ∈ incidenceBlockTriangularize C M hfst hsnd)
    (hfstT : Set.InjOn Prod.fst (T : Set (X × ι)))
    (hsndT : Set.InjOn Prod.snd (T : Set (X × ι))) :
    (incidenceProjectDigraph C T hfstT hsndT).IsStronglyConnected := by
  rw [incidenceBlockTriangularize_def, List.mem_map] at hT
  obtain ⟨B, hB, rfl⟩ := hT
  set T₀ : Finset (X × ι) := B.image fun p ↦ (p.1.1, p.2.1)
  let eCol : Digraph.edgeBlockCols B ≃ Digraph.edgeBlockCols T₀ :=
    { toFun := fun x ↦ ⟨x.1.1, by
        obtain ⟨p, hp, hpx⟩ := Digraph.mem_edgeBlockCols_iff.mp x.2
        exact Digraph.mem_edgeBlockCols_iff.mpr
          ⟨(p.1.1, p.2.1), Finset.mem_image_of_mem _ hp, congrArg Subtype.val hpx⟩⟩
      invFun := fun y ↦ by
        have hyM : y.1 ∈ Digraph.edgeBlockCols M := by
          obtain ⟨q, hq, hqy⟩ := Digraph.mem_edgeBlockCols_iff.mp y.2
          obtain ⟨p, -, hpq⟩ := Finset.mem_image.mp hq
          rw [← hqy, ← (Prod.mk.inj hpq).1]; exact p.1.2
        refine ⟨⟨y.1, hyM⟩, ?_⟩
        obtain ⟨q, hq, hqy⟩ := Digraph.mem_edgeBlockCols_iff.mp y.2
        obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
        exact Digraph.mem_edgeBlockCols_iff.mpr
          ⟨p, hp, Subtype.ext ((Prod.mk.inj hpq).1.trans hqy)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hmatch_eq : ∀ x : Digraph.edgeBlockCols B,
      (matchingEquiv T₀ hfstT hsndT (eCol x)).1 =
        ((Digraph.edgeBlockMatching hB x : Digraph.edgeBlockRows B) :
          Digraph.edgeBlockRows M).1 := by
    intro x
    rw [matchingEquiv_apply_eq_iff]
    obtain ⟨p, hp, hpx⟩ := Digraph.mem_edgeBlockCols_iff.mp x.2
    refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
    have hp2 := Digraph.snd_eq_of_mem_blockTriangularize hB hp
    rw [Digraph.coe_edgeBlockMatching_apply hB x]
    exact Prod.ext (congrArg Subtype.val hpx)
      (congrArg Subtype.val (hp2.trans (congrArg (matchingEquiv M hfst hsnd) hpx)))
  have hmap :
      (Digraph.bipartiteProject
        (Digraph.restrictRel
          (Digraph.restrictRel (bipartiteIncidence C)
            (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
          (Digraph.edgeBlockCols B) (Digraph.edgeBlockRows B))
        (Digraph.edgeBlockMatching hB)).mapEquiv eCol =
        incidenceProjectDigraph C T₀ hfstT hsndT := by
    ext y₁ y₂
    obtain ⟨x₁, rfl⟩ := eCol.surjective y₁
    obtain ⟨x₂, rfl⟩ := eCol.surjective y₂
    rw [Digraph.mapEquiv_adj, eCol.symm_apply_apply, eCol.symm_apply_apply,
      incidenceProjectDigraph_adj, hmatch_eq x₂]
    rfl
  rw [← hmap, Digraph.isStronglyConnected_mapEquiv_iff]
  exact Digraph.isStronglyConnected_bipartiteProject_edgeBlock hB

/-- **Strong Hall Irreducibility**: whenever every pair in `M` is an incidence edge of `C`, every
block `T ∈ incidenceBlockTriangularize C M hfst hsnd` satisfies `Digraph.HasStrongHallProperty` on
its restricted variable-constraint subsystem `(Digraph.edgeBlockCols T, Digraph.edgeBlockRows T)`.
-/
theorem hasStrongHallProperty_of_mem_incidenceBlockTriangularize
    {C : ι → AlgExpr R X} {M : Finset (X × ι)}
    {hfst : Set.InjOn Prod.fst (M : Set (X × ι))}
    {hsnd : Set.InjOn Prod.snd (M : Set (X × ι))}
    (hinc : ∀ p ∈ M, p.1 ∈ (C p.2).allVars)
    {T : Finset (X × ι)} (hT : T ∈ incidenceBlockTriangularize C M hfst hsnd) :
    Digraph.HasStrongHallProperty
      (Digraph.restrictRel (bipartiteIncidence C)
        (Digraph.edgeBlockCols T) (Digraph.edgeBlockRows T)) := by
  have hTM : T ⊆ M := subset_of_mem_incidenceBlockTriangularize hT
  have hfstT : Set.InjOn Prod.fst (T : Set (X × ι)) := hfst.mono (Finset.coe_subset.mpr hTM)
  have hsndT : Set.InjOn Prod.snd (T : Set (X × ι)) := hsnd.mono (Finset.coe_subset.mpr hTM)
  have hμT := isPerfectMatchingFor_matchingEquiv C T hfstT hsndT fun p hp ↦ hinc p (hTM hp)
  exact (Digraph.isStronglyConnected_bipartiteProject_iff_hasStrongHallProperty hμT).mp
    (isStronglyConnected_incidenceProjectDigraph_of_mem hT hfstT hsndT)

/-- **Block Triangularization Idempotence (`size(T_T) = 1`)**: for every block
`T ∈ incidenceBlockTriangularize C M hfst hsnd`, running `incidenceBlockTriangularize` on `T`
returns a single irreducible block (`length = 1`). -/
theorem length_incidenceBlockTriangularize_of_mem
    {C : ι → AlgExpr R X} {M : Finset (X × ι)}
    {hfst : Set.InjOn Prod.fst (M : Set (X × ι))}
    {hsnd : Set.InjOn Prod.snd (M : Set (X × ι))}
    {T : Finset (X × ι)} (hT : T ∈ incidenceBlockTriangularize C M hfst hsnd)
    (hfstT : Set.InjOn Prod.fst (T : Set (X × ι)))
    (hsndT : Set.InjOn Prod.snd (T : Set (X × ι))) :
    (incidenceBlockTriangularize C T hfstT hsndT).length = 1 := by
  have : Nonempty (Digraph.edgeBlockCols T) :=
    ((nonempty_of_mem_incidenceBlockTriangularize hT).image Prod.fst).to_subtype
  rw [length_incidenceBlockTriangularize, ← Digraph.isStronglyConnected_iff_card_scc_eq_one]
  exact isStronglyConnected_incidenceProjectDigraph_of_mem hT hfstT hsndT

/-- Permuting rows of `incidenceMatrix C` along `matchingEquiv M hfst hsnd` puts the matched
incidence submatrix into block-lower-triangular form (`Matrix.BlockTriangular`). -/
theorem blockTriangular_incidenceMatrix_submatrix (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) :
    ((incidenceMatrix C).submatrix
      (Subtype.val ∘ matchingEquiv M hfst hsnd) Subtype.val).BlockTriangular
      (OrderDual.toDual ∘
        Digraph.sccIdx
          (Digraph.restrictRel (bipartiteIncidence C)
            (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
          (matchingEquiv M hfst hsnd)) := by
  let A : Matrix (Digraph.edgeBlockRows M) (Digraph.edgeBlockCols M) ℕ :=
    (incidenceMatrix C).submatrix Subtype.val Subtype.val
  have hA : ∀ b a, A b a ≠ 0 →
      Digraph.restrictRel (bipartiteIncidence C)
        (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M) a b := by
    intro b a hne; rw [Digraph.restrictRel_apply, bipartiteIncidence_iff]
    by_contra hnot; exact hne (by simp [A, hnot])
  exact Matrix.blockTriangular_submatrix_bipartiteProject (matchingEquiv M hfst hsnd) hA

/-- **Lower-Triangular Incidence Permutation Criterion (block-size form)**: variable and constraint
permutations `(eX, eC)` making the matched submatrix of `incidenceMatrix C` lower-triangular exist
if and only if every block `T ∈ incidenceBlockTriangularize C M hfst hsnd` has `T.card = 1`. -/
theorem exists_lowerTriangular_incidenceMatrix_iff_forall_card_eq_one
    (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι)))
    (hinc : ∀ p ∈ M, p.1 ∈ (C p.2).allVars) :
    (∃ (eX : Fin M.card ≃ Digraph.edgeBlockCols M)
       (eC : Fin M.card ≃ Digraph.edgeBlockRows M),
       ((incidenceMatrix C).submatrix (Subtype.val ∘ eC) (Subtype.val ∘ eX)).IsLowerTriangular) ↔
      ∀ T ∈ incidenceBlockTriangularize C M hfst hsnd, T.card = 1 := by
  have hμ := isPerfectMatchingFor_matchingEquiv C M hfst hsnd hinc
  have hcard := card_edgeBlockCols_eq_of_injOn_fst M hfst
  let eFin : Fin (Fintype.card (Digraph.edgeBlockCols M)) ≃ Fin M.card := finCongr hcard
  have hleft :
      (∃ (eX : Fin M.card ≃ Digraph.edgeBlockCols M)
         (eC : Fin M.card ≃ Digraph.edgeBlockRows M),
         ((incidenceMatrix C).submatrix
           (Subtype.val ∘ eC) (Subtype.val ∘ eX)).IsLowerTriangular) ↔
      (∃ (eA : Fin (Fintype.card (Digraph.edgeBlockCols M)) ≃ Digraph.edgeBlockCols M)
         (eB : Fin (Fintype.card (Digraph.edgeBlockCols M)) ≃ Digraph.edgeBlockRows M),
         ∀ i j, i < j →
           ¬ Digraph.restrictRel (bipartiteIncidence C)
               (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M) (eA j) (eB i)) := by
    constructor
    · rintro ⟨eX, eC, hlow⟩
      refine ⟨eFin.trans eX, eFin.trans eC, fun i j hij hrel ↦ ?_⟩
      have hij' : eFin i < eFin j := by simpa [eFin] using hij
      have hzero : incidenceMatrix C (eC (eFin i)).1 (eX (eFin j)).1 = 0 := hlow hij'
      exact (incidenceMatrix_eq_zero_iff C _ _).mp hzero (by simpa using hrel)
    · rintro ⟨eA, eB, hlow⟩
      refine ⟨eFin.symm.trans eA, eFin.symm.trans eB, fun i j hij ↦ ?_⟩
      have hij' : eFin.symm i < eFin.symm j := by simpa [eFin] using hij
      exact (incidenceMatrix_eq_zero_iff C _ _).mpr
        (by simpa using hlow (eFin.symm i) (eFin.symm j) hij')
  refine hleft.trans
    ((Digraph.exists_lowerTriangular_equiv_iff_forall_mem_blockTriangularize_card_eq_one hμ).trans
      ?_)
  rw [incidenceBlockTriangularize_def]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun B _ ↦ by rw [Finset.card_image_of_injective B unrestrictPair_injective]

/-- **Lower-Triangular Incidence Permutation Criterion (block-count form)**: variable and
constraint permutations making the matched submatrix of `incidenceMatrix C` lower-triangular exist
if and only if `(incidenceBlockTriangularize C M hfst hsnd).length = M.card`. -/
theorem exists_lowerTriangular_incidenceMatrix_iff_length_eq_card
    (C : ι → AlgExpr R X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι))) (hsnd : Set.InjOn Prod.snd (M : Set (X × ι)))
    (hinc : ∀ p ∈ M, p.1 ∈ (C p.2).allVars) :
    (∃ (eX : Fin M.card ≃ Digraph.edgeBlockCols M)
       (eC : Fin M.card ≃ Digraph.edgeBlockRows M),
       ((incidenceMatrix C).submatrix (Subtype.val ∘ eC) (Subtype.val ∘ eX)).IsLowerTriangular) ↔
      (incidenceBlockTriangularize C M hfst hsnd).length = M.card := by
  have hμ := isPerfectMatchingFor_matchingEquiv C M hfst hsnd hinc
  rw [exists_lowerTriangular_incidenceMatrix_iff_forall_card_eq_one C M hfst hsnd hinc]
  have hrhs :
      (∀ T ∈ incidenceBlockTriangularize C M hfst hsnd, T.card = 1) ↔
        ∀ B ∈ Digraph.blockTriangularize
          (Digraph.restrictRel (bipartiteIncidence C)
            (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
          (matchingEquiv M hfst hsnd), B.card = 1 := by
    rw [incidenceBlockTriangularize_def]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun B _ ↦ by rw [Finset.card_image_of_injective B unrestrictPair_injective]
  rw [hrhs, ← Digraph.exists_lowerTriangular_equiv_iff_forall_mem_blockTriangularize_card_eq_one hμ,
    Digraph.exists_lowerTriangular_equiv_iff_length_blockTriangularize_eq_card hμ,
    incidenceBlockTriangularize_def, List.length_map]
  have hcard := card_edgeBlockCols_eq_of_injOn_fst M hfst
  exact ⟨fun h ↦ h.trans hcard, fun h ↦ h.trans hcard.symm⟩

end IncidenceBlockTriangularize

/-! ### Section 5: Jacobian Sparsity and Lower-Triangular Transposed Jacobian Criteria -/

section JacobianSparsity

variable {X ι : Type*}

/-- Variable-by-constraint Jacobian matrix of an algebraic constraint system
`C : ι → AlgExpr ℝ X` at `z : X → ℝ`, with rows indexed by variables `x : X`, columns indexed by
constraints `c : ι`, and `(x, c)` entry `∂(C c)/∂x (z)`. -/
noncomputable def algExprJacobian [DecidableEq X] (C : ι → AlgExpr ℝ X) (z : X → ℝ) :
    Matrix X ι ℝ :=
  Matrix.of fun x c ↦ fderiv ℝ (fun w : X → ℝ ↦ (C c).eval w) z (Pi.single x 1)

theorem algExprJacobian_def [DecidableEq X] (C : ι → AlgExpr ℝ X) (z : X → ℝ) :
    algExprJacobian C z =
      Matrix.of fun x c ↦ fderiv ℝ (fun w : X → ℝ ↦ (C c).eval w) z (Pi.single x 1) := by rfl
@[simp, grind =] theorem algExprJacobian_apply [DecidableEq X] (C : ι → AlgExpr ℝ X) (z : X → ℝ)
    (x : X) (c : ι) :
    algExprJacobian C z x c = fderiv ℝ (fun w : X → ℝ ↦ (C c).eval w) z (Pi.single x 1) := by rfl
@[grind =] theorem algExprJacobian_transpose_apply [DecidableEq X] (C : ι → AlgExpr ℝ X)
    (z : X → ℝ) (c : ι) (x : X) :
    (algExprJacobian C z)ᵀ c x =
      fderiv ℝ (fun w : X → ℝ ↦ (C c).eval w) z (Pi.single x 1) := by rfl

/-- Any nonzero Jacobian entry at a point implies a `1` entry in the variable-constraint incidence
matrix. -/
theorem incidenceMatrix_eq_one_of_fderiv_ne_zero [Finite X] [DecidableEq X]
    (C : ι → AlgExpr ℝ X) (c : ι) (x : X) (z : X → ℝ)
    (h : fderiv ℝ (fun w : X → ℝ ↦ (C c).eval w) z (Pi.single x 1) ≠ 0) :
    incidenceMatrix C c x = 1 := by
  rw [incidenceMatrix_eq_one_iff]
  by_contra hx
  exact h ((C c).fderiv_eval_single_of_notMem_allVars hx z)

/-- Any nonzero entry of the transposed Jacobian `(algExprJacobian C z)ᵀ` witnesses a variable
incidence `bipartiteIncidence C x c`. -/
theorem bipartiteIncidence_of_algExprJacobian_transpose_ne_zero [Finite X] [DecidableEq X]
    {C : ι → AlgExpr ℝ X} {z : X → ℝ} {c : ι} {x : X}
    (hne : (algExprJacobian C z)ᵀ c x ≠ 0) :
    bipartiteIncidence C x c := by
  rw [bipartiteIncidence_iff, ← incidenceMatrix_eq_one_iff]
  exact incidenceMatrix_eq_one_of_fderiv_ne_zero C c x z (by simpa using hne)

/-- Permuting rows of `(algExprJacobian C z)ᵀ` along `matchingEquiv M hfst hsnd` puts the matched
transposed Jacobian submatrix into block-lower-triangular form (`Matrix.BlockTriangular`) at every
point `z : X → ℝ`. -/
theorem blockTriangular_algExprJacobian_transpose_submatrix [Finite X] [DecidableEq X]
    [DecidableEq ι] (C : ι → AlgExpr ℝ X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι))) (z : X → ℝ) :
    (((algExprJacobian C z)ᵀ).submatrix
      (Subtype.val ∘ matchingEquiv M hfst hsnd) Subtype.val).BlockTriangular
      (OrderDual.toDual ∘
        Digraph.sccIdx
          (Digraph.restrictRel (bipartiteIncidence C)
            (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M))
          (matchingEquiv M hfst hsnd)) := by
  let J : Matrix (Digraph.edgeBlockRows M) (Digraph.edgeBlockCols M) ℝ :=
    ((algExprJacobian C z)ᵀ).submatrix Subtype.val Subtype.val
  have hJ : ∀ b a, J b a ≠ 0 →
      Digraph.restrictRel (bipartiteIncidence C)
        (Digraph.edgeBlockCols M) (Digraph.edgeBlockRows M) a b :=
    fun b a hne ↦ (Digraph.restrictRel_apply _ _ _ _ _).mpr
      (bipartiteIncidence_of_algExprJacobian_transpose_ne_zero hne)
  exact Matrix.blockTriangular_submatrix_bipartiteProject (matchingEquiv M hfst hsnd) hJ

/-- Any variable/constraint permutation making the matched submatrix of `incidenceMatrix C`
lower-triangular makes the matched submatrix of `(algExprJacobian C z)ᵀ` lower-triangular at every
point `z : X → ℝ`. -/
theorem isLowerTriangular_algExprJacobian_transpose_of_incidenceMatrix [Finite X] [DecidableEq X]
    {n : ℕ} {C : ι → AlgExpr ℝ X} {eX : Fin n → X} {eC : Fin n → ι}
    (hlow : ((incidenceMatrix C).submatrix eC eX).IsLowerTriangular) (z : X → ℝ) :
    (((algExprJacobian C z)ᵀ).submatrix eC eX).IsLowerTriangular := by
  intro i j hij
  have hnot : eX j ∉ (C (eC i)).allVars := (incidenceMatrix_eq_zero_iff C _ _).mp (hlow hij)
  simpa using (C (eC i)).fderiv_eval_single_of_notMem_allVars hnot z

/-- **Lower-Triangular Incidence and Transposed Jacobian Permutation Equivalence**: variable and
constraint permutations `(eX, eC)` making the matched incidence submatrix (and consequently the
transposed Jacobian `(algExprJacobian C z)ᵀ` at every `z : X → ℝ`) lower-triangular exist if and
only if every block `T ∈ incidenceBlockTriangularize C M hfst hsnd` has cardinality `1`. -/
theorem exists_lowerTriangular_incidence_and_jacobian_iff_forall_card_eq_one
    [Finite X] [DecidableEq X] [DecidableEq ι]
    (C : ι → AlgExpr ℝ X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι)))
    (hinc : ∀ p ∈ M, p.1 ∈ (C p.2).allVars) :
    (∃ (eX : Fin M.card ≃ Digraph.edgeBlockCols M)
       (eC : Fin M.card ≃ Digraph.edgeBlockRows M),
       ((incidenceMatrix C).submatrix (Subtype.val ∘ eC) (Subtype.val ∘ eX)).IsLowerTriangular ∧
         ∀ z : X → ℝ,
           (((algExprJacobian C z)ᵀ).submatrix
             (Subtype.val ∘ eC) (Subtype.val ∘ eX)).IsLowerTriangular) ↔
      ∀ T ∈ incidenceBlockTriangularize C M hfst hsnd, T.card = 1 := by
  rw [← exists_lowerTriangular_incidenceMatrix_iff_forall_card_eq_one C M hfst hsnd hinc]
  exact ⟨fun ⟨eX, eC, hlow, _⟩ ↦ ⟨eX, eC, hlow⟩,
    fun ⟨eX, eC, hlow⟩ ↦ ⟨eX, eC, hlow,
      isLowerTriangular_algExprJacobian_transpose_of_incidenceMatrix hlow⟩⟩

/-- When every syntactic incidence edge on `(Digraph.edgeBlockCols M, Digraph.edgeBlockRows M)` has
a point where the corresponding partial derivative is nonzero, existence of permutations making
`(algExprJacobian C z)ᵀ` lower-triangular for all `z : X → ℝ` is itself equivalent to all blocks in
`incidenceBlockTriangularize` having cardinality `1`. -/
theorem exists_lowerTriangular_algExprJacobian_transpose_iff_forall_card_eq_one
    [Finite X] [DecidableEq X] [DecidableEq ι]
    (C : ι → AlgExpr ℝ X) (M : Finset (X × ι))
    (hfst : Set.InjOn Prod.fst (M : Set (X × ι)))
    (hsnd : Set.InjOn Prod.snd (M : Set (X × ι)))
    (hinc : ∀ p ∈ M, p.1 ∈ (C p.2).allVars)
    (hact : ∀ x ∈ Digraph.edgeBlockCols M, ∀ c ∈ Digraph.edgeBlockRows M,
      x ∈ (C c).allVars → ∃ z : X → ℝ, (algExprJacobian C z)ᵀ c x ≠ 0) :
    (∃ (eX : Fin M.card ≃ Digraph.edgeBlockCols M)
       (eC : Fin M.card ≃ Digraph.edgeBlockRows M),
       ∀ z : X → ℝ,
         (((algExprJacobian C z)ᵀ).submatrix
           (Subtype.val ∘ eC) (Subtype.val ∘ eX)).IsLowerTriangular) ↔
      ∀ T ∈ incidenceBlockTriangularize C M hfst hsnd, T.card = 1 := by
  rw [← exists_lowerTriangular_incidenceMatrix_iff_forall_card_eq_one C M hfst hsnd hinc]
  constructor
  · rintro ⟨eX, eC, hJ⟩
    refine ⟨eX, eC, fun i j hij ↦ ?_⟩
    rw [Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply,
      incidenceMatrix_eq_zero_iff]
    intro hmem
    obtain ⟨z, hzne⟩ := hact (eX j).1 (eX j).2 (eC i).1 (eC i).2 hmem
    exact hzne (hJ z hij)
  · rintro ⟨eX, eC, hlow⟩
    exact ⟨eX, eC, isLowerTriangular_algExprJacobian_transpose_of_incidenceMatrix hlow⟩

end JacobianSparsity

/-! ### Section 6: Concrete 2×2 Witness of Non-Unique Maximum / Perfect Matchings -/

section MatchingNonUniquenessWitness

/-- Concrete `2 × 2` real algebraic constraint system with `C 0 = x₀ + x₁` and `C 1 = x₀ - x₁`. -/
def twoByTwoSystem : Fin 2 → AlgExpr ℝ (Fin 2)
  | 0 => .add (.var 0) (.var 1)
  | 1 => .sub (.var 0) (.var 1)

@[simp] theorem twoByTwoSystem_zero : twoByTwoSystem 0 = .add (.var 0) (.var 1) := by rfl
@[simp] theorem twoByTwoSystem_one : twoByTwoSystem 1 = .sub (.var 0) (.var 1) := by rfl

/-- Diagonal matching `{(0, 0), (1, 1)}` on `twoByTwoSystem`. -/
def twoByTwoMatchingDiag : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}

/-- Off-diagonal matching `{(0, 1), (1, 0)}` on `twoByTwoSystem`. -/
def twoByTwoMatchingSwap : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}

theorem twoByTwoMatchingDiag_def : twoByTwoMatchingDiag = {(0, 0), (1, 1)} := by rfl
theorem twoByTwoMatchingSwap_def : twoByTwoMatchingSwap = {(0, 1), (1, 0)} := by rfl

/-- Both variables `0` and `1` participate in both constraints of `twoByTwoSystem`. -/
@[simp] theorem mem_allVars_twoByTwoSystem (c x : Fin 2) :
    x ∈ (twoByTwoSystem c).allVars := by
  fin_cases c <;> fin_cases x <;> simp

private theorem mem_linearVars_twoByTwoSystem (c x : Fin 2) :
    x ∈ (twoByTwoSystem c).linearVars := by
  fin_cases c <;> fin_cases x <;> simp

private theorem injOn_twoElem_finset {α β : Type*} [DecidableEq α] {p₁ p₂ : α} (f : α → β)
    (hne : f p₁ ≠ f p₂) : Set.InjOn f (({p₁, p₂} : Finset α) : Set α) := by
  intro x hx y hy heq
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · exact absurd heq hne
  · exact absurd heq.symm hne
  · rfl

/-- `twoByTwoSystem` admits two distinct maximum-cardinality (`card = 2`) linear matchings
`twoByTwoMatchingDiag` and `twoByTwoMatchingSwap`, each spanning a genuine
`SimpleGraph.Subgraph.IsPerfectMatching` of `bipartiteGraph twoByTwoSystem`. -/
theorem twoByTwoSystem_multiple_perfect_matchings :
    twoByTwoMatchingDiag ≠ twoByTwoMatchingSwap ∧
      twoByTwoMatchingDiag.card = 2 ∧
      twoByTwoMatchingSwap.card = 2 ∧
      (∀ M : Finset (Fin 2 × Fin 2),
        IsBipartiteMatching twoByTwoSystem Finset.univ Finset.univ M → M.card ≤ 2) ∧
      IsLinearMatching twoByTwoSystem Finset.univ Finset.univ twoByTwoMatchingDiag ∧
      IsLinearMatching twoByTwoSystem Finset.univ Finset.univ twoByTwoMatchingSwap ∧
      (matchingSubgraph (bipartiteGraph twoByTwoSystem) twoByTwoMatchingDiag
        (fun p _ ↦ (bipartiteGraph_adj_inl_inr _ p.1 p.2).mpr
          (mem_allVars_twoByTwoSystem p.2 p.1))).IsPerfectMatching ∧
      (matchingSubgraph (bipartiteGraph twoByTwoSystem) twoByTwoMatchingSwap
        (fun p _ ↦ (bipartiteGraph_adj_inl_inr _ p.1 p.2).mpr
          (mem_allVars_twoByTwoSystem p.2 p.1))).IsPerfectMatching := by
  have hne : twoByTwoMatchingDiag ≠ twoByTwoMatchingSwap := by
    intro h
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ twoByTwoMatchingSwap :=
      h ▸ (by simp [twoByTwoMatchingDiag_def])
    simp [twoByTwoMatchingSwap_def] at h00
  have hfst1 : Set.InjOn Prod.fst (twoByTwoMatchingDiag : Set (Fin 2 × Fin 2)) := by
    rw [twoByTwoMatchingDiag_def]; exact injOn_twoElem_finset Prod.fst (by decide)
  have hsnd1 : Set.InjOn Prod.snd (twoByTwoMatchingDiag : Set (Fin 2 × Fin 2)) := by
    rw [twoByTwoMatchingDiag_def]; exact injOn_twoElem_finset Prod.snd (by decide)
  have hfst2 : Set.InjOn Prod.fst (twoByTwoMatchingSwap : Set (Fin 2 × Fin 2)) := by
    rw [twoByTwoMatchingSwap_def]; exact injOn_twoElem_finset Prod.fst (by decide)
  have hsnd2 : Set.InjOn Prod.snd (twoByTwoMatchingSwap : Set (Fin 2 × Fin 2)) := by
    rw [twoByTwoMatchingSwap_def]; exact injOn_twoElem_finset Prod.snd (by decide)
  have hlin1 : IsLinearMatching twoByTwoSystem Finset.univ Finset.univ twoByTwoMatchingDiag :=
    isLinearMatching_iff.mpr ⟨fun p _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _,
      mem_linearVars_twoByTwoSystem p.2 p.1⟩, hfst1, hsnd1⟩
  have hlin2 : IsLinearMatching twoByTwoSystem Finset.univ Finset.univ twoByTwoMatchingSwap :=
    isLinearMatching_iff.mpr ⟨fun p _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _,
      mem_linearVars_twoByTwoSystem p.2 p.1⟩, hfst2, hsnd2⟩
  have hpm1 :
      (matchingSubgraph (bipartiteGraph twoByTwoSystem) twoByTwoMatchingDiag
        (fun p _ ↦ (bipartiteGraph_adj_inl_inr _ p.1 p.2).mpr
          (mem_allVars_twoByTwoSystem p.2 p.1))).IsPerfectMatching := by
    refine ⟨matchingSubgraph_isMatching _ _ _ hfst1 hsnd1, fun v ↦ ?_⟩
    rw [matchingSubgraph_verts]; cases v with
    | inl x =>
      fin_cases x <;>
        [exact ⟨(0, 0), by simp [twoByTwoMatchingDiag_def], rfl⟩;
         exact ⟨(1, 1), by simp [twoByTwoMatchingDiag_def], rfl⟩]
    | inr c =>
      fin_cases c <;>
        [exact ⟨(0, 0), by simp [twoByTwoMatchingDiag_def], rfl⟩;
         exact ⟨(1, 1), by simp [twoByTwoMatchingDiag_def], rfl⟩]
  have hpm2 :
      (matchingSubgraph (bipartiteGraph twoByTwoSystem) twoByTwoMatchingSwap
        (fun p _ ↦ (bipartiteGraph_adj_inl_inr _ p.1 p.2).mpr
          (mem_allVars_twoByTwoSystem p.2 p.1))).IsPerfectMatching := by
    refine ⟨matchingSubgraph_isMatching _ _ _ hfst2 hsnd2, fun v ↦ ?_⟩
    rw [matchingSubgraph_verts]; cases v with
    | inl x =>
      fin_cases x <;>
        [exact ⟨(0, 1), by simp [twoByTwoMatchingSwap_def], rfl⟩;
         exact ⟨(1, 0), by simp [twoByTwoMatchingSwap_def], rfl⟩]
    | inr c =>
      fin_cases c <;>
        [exact ⟨(1, 0), by simp [twoByTwoMatchingSwap_def], rfl⟩;
         exact ⟨(0, 1), by simp [twoByTwoMatchingSwap_def], rfl⟩]
  exact ⟨hne, by decide, by decide, fun _ hM ↦ by simpa using hM.card_le_min,
    hlin1, hlin2, hpm1, hpm2⟩

end MatchingNonUniquenessWitness

/-! ### Section 7: Surjective Incidence Realization -/

section SurjectiveRealization

variable {R X ι : Type*}

/-- Construct an explicit algebraic constraint system `ι → AlgExpr R X` realizing prescribed linear
edges `linEdge c x` and nonlinear-only edges `!linEdge c x && nonlinOnlyEdge c x`. -/
noncomputable def realizeIncidence [Zero R] [Fintype X]
    (linEdge nonlinOnlyEdge : ι → X → Bool) (c : ι) : AlgExpr R X :=
  (Finset.univ : Finset X).toList.foldr
    (fun x acc ↦ AlgExpr.add
      (if linEdge c x then AlgExpr.var x
       else if nonlinOnlyEdge c x then AlgExpr.pow (AlgExpr.var x) 2
       else AlgExpr.const (0 : R)) acc)
    (AlgExpr.const (0 : R))

theorem realizeIncidence_def [Zero R] [Fintype X]
    (linEdge nonlinOnlyEdge : ι → X → Bool) (c : ι) :
    realizeIncidence linEdge nonlinOnlyEdge c =
      (Finset.univ : Finset X).toList.foldr
        (fun x acc ↦ AlgExpr.add
          (if linEdge c x then AlgExpr.var x
           else if nonlinOnlyEdge c x then AlgExpr.pow (AlgExpr.var x) 2
           else AlgExpr.const (0 : R)) acc)
        (AlgExpr.const (0 : R)) := by rfl

private theorem mem_allVars_foldr_add [CommRing R] [DecidableEq X]
    (L : List X) (f : X → AlgExpr R X) (y : X) :
    y ∈ (L.foldr (fun x acc ↦ AlgExpr.add (f x) acc) (AlgExpr.const (0 : R))).allVars ↔
      ∃ a ∈ L, y ∈ (f a).allVars := by
  induction L with
  | nil => simp
  | cons a tl ih => simp only [List.foldr_cons, AlgExpr.allVars_add, Finset.mem_union,
      List.mem_cons, exists_eq_or_imp, ih]

private theorem mem_nonlinVars_foldr_add [CommRing R] [DecidableEq X]
    (L : List X) (f : X → AlgExpr R X) (y : X) :
    y ∈ (L.foldr (fun x acc ↦ AlgExpr.add (f x) acc) (AlgExpr.const (0 : R))).nonlinVars ↔
      ∃ a ∈ L, y ∈ (f a).nonlinVars := by
  induction L with
  | nil => simp
  | cons a tl ih => simp only [List.foldr_cons, AlgExpr.nonlinVars_add, Finset.mem_union,
      List.mem_cons, exists_eq_or_imp, ih]

private theorem realizeTerm_linCoeff [CommRing R] [DecidableEq X]
    (lin nonlinOnly : Bool) (a y : X) :
    (if lin then AlgExpr.var a
     else if nonlinOnly then AlgExpr.pow (AlgExpr.var a) 2
     else AlgExpr.const (0 : R)).linCoeff y =
      if y = a then (if lin then 1 else 0) else 0 := by
  cases lin <;> cases nonlinOnly <;> simp [AlgExpr.linCoeff_pow]

private theorem foldr_realizeTerm_linCoeff_zero [CommRing R] [DecidableEq X]
    (lin nonlinOnly : X → Bool) {L : List X} {y : X} (hy : y ∉ L) :
    (L.foldr
      (fun a acc ↦ AlgExpr.add
        (if lin a then AlgExpr.var a
         else if nonlinOnly a then AlgExpr.pow (AlgExpr.var a) 2
         else AlgExpr.const (0 : R)) acc)
      (AlgExpr.const (0 : R))).linCoeff y = 0 := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.mem_cons, not_or] at hy
    rw [List.foldr_cons, AlgExpr.linCoeff_add, realizeTerm_linCoeff]
    simp only [hy.1, ↓reduceIte, zero_add]; exact ih hy.2

private theorem foldr_realizeTerm_linCoeff_of_nodup [CommRing R] [DecidableEq X]
    (lin nonlinOnly : X → Bool) {L : List X} (hnd : L.Nodup) {y : X} (hy : y ∈ L) :
    (L.foldr
      (fun a acc ↦ AlgExpr.add
        (if lin a then AlgExpr.var a
         else if nonlinOnly a then AlgExpr.pow (AlgExpr.var a) 2
         else AlgExpr.const (0 : R)) acc)
      (AlgExpr.const (0 : R))).linCoeff y = if lin y then 1 else 0 := by
  induction L with
  | nil => exact absurd hy List.not_mem_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd; rw [List.mem_cons] at hy
    rw [List.foldr_cons, AlgExpr.linCoeff_add, realizeTerm_linCoeff]
    by_cases hya : y = a
    · subst hya; simp only [↓reduceIte]
      rw [foldr_realizeTerm_linCoeff_zero lin nonlinOnly hnd.1, add_zero]
    · rcases hy with rfl | hytl
      · exact absurd rfl hya
      · simp only [hya, ↓reduceIte, zero_add]; exact ih hnd.2 hytl

/-- Every prescribed edge `(linEdge c x || nonlinOnlyEdge c x) = true` is realized exactly by
`allVars` of `realizeIncidence linEdge nonlinOnlyEdge c`. -/
@[simp, grind =] theorem mem_allVars_realizeIncidence [CommRing R] [Fintype X] [DecidableEq X]
    (linEdge nonlinOnlyEdge : ι → X → Bool) (c : ι) (x : X) :
    x ∈ (realizeIncidence (R := R) linEdge nonlinOnlyEdge c).allVars ↔
      (linEdge c x || nonlinOnlyEdge c x) = true := by
  rw [realizeIncidence_def, mem_allVars_foldr_add]
  have hterm : ∀ a : X,
      x ∈ (if linEdge c a then AlgExpr.var a
           else if nonlinOnlyEdge c a then AlgExpr.pow (AlgExpr.var a) 2
           else AlgExpr.const (0 : R)).allVars ↔
        x = a ∧ (linEdge c a || nonlinOnlyEdge c a) = true := by
    intro a; cases linEdge c a <;> cases nonlinOnlyEdge c a <;> simp
  simp [hterm]

/-- Over any nontrivial commutative ring `R`, `linearVars` of
`realizeIncidence linEdge nonlinOnlyEdge c` realizes `linEdge c x = true` exactly. -/
@[grind =] theorem mem_linearVars_realizeIncidence [CommRing R] [DecidableEq R] [Nontrivial R]
    [Fintype X] [DecidableEq X] (linEdge nonlinOnlyEdge : ι → X → Bool) (c : ι) (x : X) :
    x ∈ (realizeIncidence (R := R) linEdge nonlinOnlyEdge c).linearVars ↔
      linEdge c x = true := by
  rw [AlgExpr.mem_linearVars, mem_allVars_realizeIncidence]
  have hterm_nl : ∀ a : X,
      x ∈ (if linEdge c a then AlgExpr.var a
           else if nonlinOnlyEdge c a then AlgExpr.pow (AlgExpr.var a) 2
           else AlgExpr.const (0 : R)).nonlinVars ↔
        x = a ∧ linEdge c a = false ∧ nonlinOnlyEdge c a = true := by
    intro a; cases linEdge c a <;> cases nonlinOnlyEdge c a <;> simp [AlgExpr.nonlinVars_pow]
  have hnonlin :
      x ∈ (realizeIncidence (R := R) linEdge nonlinOnlyEdge c).nonlinVars ↔
        linEdge c x = false ∧ nonlinOnlyEdge c x = true := by
    rw [realizeIncidence_def, mem_nonlinVars_foldr_add]; simp [hterm_nl]
  have hcoeff :
      (realizeIncidence (R := R) linEdge nonlinOnlyEdge c).linCoeff x =
        if linEdge c x then 1 else 0 := by
    rw [realizeIncidence_def]
    exact foldr_realizeTerm_linCoeff_of_nodup (linEdge c) (nonlinOnlyEdge c)
      (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ x))
  rw [hnonlin, hcoeff]
  cases linEdge c x <;> simp [one_ne_zero]

end SurjectiveRealization

/-! ### Section 8: Ordered Aggregation Lists -/

section AggregationList

variable {R X ι : Type*} [CommRing R] [DecidableEq R] [DecidableEq X]

/-- An ordered list `M : List (X × ι)` of variable-constraint pairs is a valid aggregation
(elimination) order on `(X_sub, C_sub)` with respect to `C : ι → AlgExpr R X` if variables and
constraints in `M` are pairwise distinct, every pair `(x, c) ∈ M` lies in `X_sub × C_sub` with `x`
appearing linearly in `C c`, and no later eliminated variable `M[j].1` (`j > i`) participates in an
earlier defining constraint `C M[i].2` (strict lower triangularity). -/
def IsValidAggregationList (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι)
    (M : List (X × ι)) : Prop :=
  (M.map Prod.fst).Nodup ∧
    (M.map Prod.snd).Nodup ∧
    (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).linearVars) ∧
    ∀ ⦃i j : ℕ⦄ (hi : i < M.length) (hj : j < M.length),
      i < j → (M[j]'hj).1 ∉ (C (M[i]'hi).2).allVars

theorem isValidAggregationList_def (C : ι → AlgExpr R X) (X_sub : Finset X) (C_sub : Finset ι)
    (M : List (X × ι)) :
    IsValidAggregationList C X_sub C_sub M ↔
      (M.map Prod.fst).Nodup ∧
        (M.map Prod.snd).Nodup ∧
        (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).linearVars) ∧
        ∀ ⦃i j : ℕ⦄ (hi : i < M.length) (hj : j < M.length),
          i < j → (M[j]'hj).1 ∉ (C (M[i]'hi).2).allVars := by rfl

@[simp] theorem isValidAggregationList_nil (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) : IsValidAggregationList C X_sub C_sub [] :=
  isValidAggregationList_def C X_sub C_sub [] |>.mpr
    ⟨List.nodup_nil, List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil,
      fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

namespace IsValidAggregationList

variable {C : ι → AlgExpr R X} {X_sub : Finset X} {C_sub : Finset ι} {M : List (X × ι)}

theorem nodup_fst (h : IsValidAggregationList C X_sub C_sub M) : (M.map Prod.fst).Nodup :=
  (isValidAggregationList_def C X_sub C_sub M |>.mp h).1
theorem nodup_snd (h : IsValidAggregationList C X_sub C_sub M) : (M.map Prod.snd).Nodup :=
  (isValidAggregationList_def C X_sub C_sub M |>.mp h).2.1
theorem nodup (h : IsValidAggregationList C X_sub C_sub M) : M.Nodup :=
  h.nodup_fst.of_map Prod.fst
theorem fst_mem (h : IsValidAggregationList C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.1 ∈ X_sub := ((isValidAggregationList_def C X_sub C_sub M |>.mp h).2.2.1 p hp).1
theorem snd_mem (h : IsValidAggregationList C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.2 ∈ C_sub := ((isValidAggregationList_def C X_sub C_sub M |>.mp h).2.2.1 p hp).2.1
theorem mem_linearVars (h : IsValidAggregationList C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.1 ∈ (C p.2).linearVars :=
  ((isValidAggregationList_def C X_sub C_sub M |>.mp h).2.2.1 p hp).2.2
theorem mem_allVars (h : IsValidAggregationList C X_sub C_sub M) {p : X × ι} (hp : p ∈ M) :
    p.1 ∈ (C p.2).allVars := (C p.2).linearVars_subset_allVars (h.mem_linearVars hp)
theorem notMem_allVars_of_lt (h : IsValidAggregationList C X_sub C_sub M) {i j : ℕ}
    (hi : i < M.length) (hj : j < M.length) (hij : i < j) :
    (M[j]'hj).1 ∉ (C (M[i]'hi).2).allVars :=
  (isValidAggregationList_def C X_sub C_sub M |>.mp h).2.2.2 hi hj hij

private theorem injOn_toFinset_of_nodup_map [DecidableEq ι] {β : Type*} {f : X × ι → β}
    (hnd : (M.map f).Nodup) : Set.InjOn f (M.toFinset : Set (X × ι)) := by
  intro p hp q hq heq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hp))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hq))
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hij : i = j := Fin.val_eq_of_eq
    (@hinj ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ (by simpa using heq))
  subst hij; rfl

/-- Every valid ordered aggregation list induces a linear matching `M.toFinset` of cardinality
`M.length`. -/
theorem isLinearMatching_toFinset [DecidableEq ι] (h : IsValidAggregationList C X_sub C_sub M) :
    IsLinearMatching C X_sub C_sub M.toFinset :=
  isLinearMatching_iff.mpr
    ⟨fun _ hp ↦
      have hpM := List.mem_toFinset.mp hp
      ⟨h.fst_mem hpM, h.snd_mem hpM, h.mem_linearVars hpM⟩,
      injOn_toFinset_of_nodup_map h.nodup_fst,
      injOn_toFinset_of_nodup_map h.nodup_snd⟩

/-- Every valid aggregation list has `M.toFinset.card = M.length`. -/
theorem card_toFinset [DecidableEq ι] (h : IsValidAggregationList C X_sub C_sub M) :
    M.toFinset.card = M.length := List.toFinset_card_of_nodup h.nodup

/-- Every diagonal entry of the incidence submatrix ordered by `M` equals `1`. -/
theorem incidenceMatrix_diag_eq_one (h : IsValidAggregationList C X_sub C_sub M) {i : ℕ}
    (hi : i < M.length) : incidenceMatrix C (M[i]'hi).2 (M[i]'hi).1 = 1 :=
  (incidenceMatrix_eq_one_iff C _ _).mpr (h.mem_allVars (List.getElem_mem hi))

/-- Every superdiagonal entry (`i < j`) of the incidence submatrix ordered by `M` vanishes,
exhibiting lower triangularity of the induced submatrix. -/
theorem incidenceMatrix_eq_zero_of_lt (h : IsValidAggregationList C X_sub C_sub M) {i j : ℕ}
    (hi : i < M.length) (hj : j < M.length) (hij : i < j) :
    incidenceMatrix C (M[i]'hi).2 (M[j]'hj).1 = 0 :=
  (incidenceMatrix_eq_zero_iff C _ _).mpr (h.notMem_allVars_of_lt hi hj hij)

/-- The cardinality of any valid aggregation list on `(X_sub, C_sub)` is bounded by both
`X_sub.card` and `C_sub.card`. -/
theorem length_le_min (h : IsValidAggregationList C X_sub C_sub M) :
    M.length ≤ min X_sub.card C_sub.card := by
  classical
  rw [← h.card_toFinset]
  exact h.isLinearMatching_toFinset.card_le_min

end IsValidAggregationList

/-- Inductive snoc characterization for appending a pair `q` to the end of a valid aggregation list
(matching the greedy elimination step). -/
theorem isValidAggregationList_append_singleton (C : ι → AlgExpr R X) (X_sub : Finset X)
    (C_sub : Finset ι) (M : List (X × ι)) (q : X × ι) :
    IsValidAggregationList C X_sub C_sub (M ++ [q]) ↔
      IsValidAggregationList C X_sub C_sub M ∧ q.1 ∈ X_sub ∧ q.2 ∈ C_sub ∧
        q.1 ∈ (C q.2).linearVars ∧ (∀ p ∈ M, p.2 ≠ q.2) ∧ ∀ p ∈ M, q.1 ∉ (C p.2).allVars := by
  rw [isValidAggregationList_def, isValidAggregationList_def]
  constructor
  · intro h
    have hnd_fst := h.1; rw [List.map_append] at hnd_fst
    have hnd_snd := h.2.1; rw [List.map_append, List.map_singleton] at hnd_snd
    have hq_props := h.2.2.1 q (by simp)
    have hM :
        (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup ∧
          (∀ p ∈ M, p.1 ∈ X_sub ∧ p.2 ∈ C_sub ∧ p.1 ∈ (C p.2).linearVars) ∧
          ∀ ⦃i j : ℕ⦄ (hi : i < M.length) (hj : j < M.length),
            i < j → (M[j]'hj).1 ∉ (C (M[i]'hi).2).allVars := by
      refine ⟨(List.nodup_append.mp hnd_fst).1, (List.nodup_append.mp hnd_snd).1,
        fun p hp ↦ h.2.2.1 p (List.mem_append_left _ hp), fun i j hi hj hij ↦ ?_⟩
      have hi' : i < (M ++ [q]).length := by simp [Nat.lt_succ_of_lt hi]
      have hj' : j < (M ++ [q]).length := by simp [Nat.lt_succ_of_lt hj]
      simpa [List.getElem_append_left hi, List.getElem_append_left hj] using h.2.2.2 hi' hj' hij
    have hsnd_ne : ∀ p ∈ M, p.2 ≠ q.2 := fun p hp heq ↦
      (List.nodup_append.mp hnd_snd).2.2 p.2 (List.mem_map_of_mem hp) q.2
        (List.mem_singleton.mpr rfl) heq
    have htri_q : ∀ p ∈ M, q.1 ∉ (C p.2).allVars := by
      intro p hp; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < (M ++ [q]).length := by simp [Nat.lt_succ_of_lt hi]
      have hj' : M.length < (M ++ [q]).length := by simp
      simpa [List.getElem_append_left hi, List.getElem_append_right (le_refl M.length)] using
        h.2.2.2 hi' hj' hi
    exact ⟨hM, hq_props.1, hq_props.2.1, hq_props.2.2, hsnd_ne, htri_q⟩
  · rintro ⟨hM, hqX, hqC, hqLin, hsnd_ne, htri_q⟩
    have hfst_ne : ∀ p ∈ M, p.1 ≠ q.1 := fun p hp heq ↦
      htri_q p hp (heq ▸ (C p.2).linearVars_subset_allVars (hM.2.2.1 p hp).2.2)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hM.1, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      rw [List.mem_singleton] at hy; subst hy; exact hfst_ne p hp hxy
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hM.2.1, List.nodup_singleton _, fun c₁ hc₁ c₂ hc₂ hc ↦ ?_⟩
      rcases List.mem_map.mp hc₁ with ⟨p, hp, rfl⟩
      rw [List.mem_singleton] at hc₂; subst hc₂; exact hsnd_ne p hp hc
    · intro p hp; rw [List.mem_append, List.mem_singleton] at hp
      exact hp.elim (hM.2.2.1 p) fun h ↦ h ▸ ⟨hqX, hqC, hqLin⟩
    · intro i j hi hj hij
      rw [List.length_append, List.length_singleton] at hi hj
      have hiM : i < M.length := by omega
      rw [List.getElem_append_left hiM]
      by_cases hjM : j < M.length
      · rw [List.getElem_append_left hjM]; exact hM.2.2.2 hiM hjM hij
      · have hj_eq : j = M.length := by omega
        subst hj_eq
        simpa [List.getElem_append_right (le_refl M.length)] using
          htri_q M[i] (List.getElem_mem hiM)

end AggregationList

end Papers.arxiv_2502_13869
