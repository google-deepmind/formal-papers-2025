module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi, Edy Tri Baskoro, Nobuaki Obata,
   Aditya Purwa Santika, "Quadratic Embedding Constants of Corona Graphs", arXiv:2512.17258,
   https://arxiv.org/abs/2512.17258v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.GraphAlgebra.AdjacencyAlgebra
public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

/-!
# Distance Matrix, Kronecker Decomposition, and Isometric Subgraphs of Corona Graphs

This module formalizes the corona graph distance theory, Kronecker distance-matrix decomposition,
componentwise distance-matrix action, and canonical isometric subgraph embeddings for
Ferdi, Edy Tri Baskoro, Nobuaki Obata, and Aditya Purwa Santika,
*Quadratic Embedding Constants of Corona Graphs*
(`FBOS_QEC_CoronaGraph_20251219.tex`, Section 2.1 and the isometric
subgraph embeddings of Section 2.2), built directly on `SimpleGraph.corona`, `SimpleGraph.join`,
`SimpleGraph.distanceMatrix`, and `SimpleGraph.allOnesMatrix`.

## Main declarations

- **Cone join `K₁ + H` (`(completeGraph Unit).join H`)**:
  - `Papers.arxiv_2512_17258.connected_join_completeGraph_unit`: connectivity of
    `(completeGraph Unit).join H`.
  - `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inl_inl`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inl_inr`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inl`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inr_of_adj`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inr_of_ne_of_not_adj`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inr_nat`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inr`: exact pairwise distances in
    `K₁ + H`.
  - `Papers.arxiv_2512_17258.distanceMatrix_join_completeGraph_unit`,
    `Papers.arxiv_2512_17258.distanceMatrix_join_completeGraph_unit_eq_fromBlocks`: closed-form
    and `2 × 2` block expressions for the real distance matrix of `K₁ + H`.
- **Corona graph connectivity, Cartesian realization, and pairwise distances**:
  - `Papers.arxiv_2512_17258.connected_corona_iff`: `(G.corona H).Connected ↔ G.Connected`.
  - `Papers.arxiv_2512_17258.coronaProdEquiv`,
    `Papers.arxiv_2512_17258.corona_adj_coronaProdEquiv_symm`: canonical bijection
    `V₁ ⊕ (V₁ × V₂) ≃ V₁ × (Unit ⊕ V₂)` and transfer of adjacency in `G.corona H`.
  - `Papers.arxiv_2512_17258.edist_corona_inl_inl`,
    `Papers.arxiv_2512_17258.dist_corona_inl_inl`,
    `Papers.arxiv_2512_17258.edist_corona_inl_inr`,
    `Papers.arxiv_2512_17258.edist_corona_inr_inl`,
    `Papers.arxiv_2512_17258.reachable_dist_corona_inl_inr`,
    `Papers.arxiv_2512_17258.reachable_dist_corona_inr_inl`,
    `Papers.arxiv_2512_17258.dist_corona_inl_inr`,
    `Papers.arxiv_2512_17258.dist_corona_inr_inl`,
    `Papers.arxiv_2512_17258.edist_corona_inr_inr_same`,
    `Papers.arxiv_2512_17258.dist_corona_inr_inr_same`,
    `Papers.arxiv_2512_17258.edist_corona_inr_inr_of_ne`,
    `Papers.arxiv_2512_17258.reachable_dist_corona_inr_inr_of_ne`,
    `Papers.arxiv_2512_17258.dist_corona_inr_inr_of_ne`,
    `Papers.arxiv_2512_17258.dist_corona_coronaProdEquiv_symm`: exact extended and
    natural-number pairwise distances in `G.corona H`.
- **Kronecker decomposition and componentwise action of `D_{G ⊙ H}`**:
  - `Papers.arxiv_2512_17258.coronaApexMatrix`,
    `Papers.arxiv_2512_17258.allOnesMatrix_mul_one_sub_coronaApexMatrix_add`: apex matrix unit
    `J_o` on `Unit ⊕ V₂` and block-border identity for `B_{K₁ + H}`.
  - `Papers.arxiv_2512_17258.reindex_distanceMatrix_corona_eq_kronecker_fromBlocks`,
    `Papers.arxiv_2512_17258.reindex_distanceMatrix_corona`: Kronecker decompositions of
    `(G.corona H).distanceMatrix ℝ` along `coronaProdEquiv`.
  - `Papers.arxiv_2512_17258.distanceMatrix_corona_mulVec_inl`,
    `Papers.arxiv_2512_17258.distanceMatrix_corona_mulVec_inr`,
    `Papers.arxiv_2512_17258.distanceMatrix_corona_mulVec_inr_sub_inl`: base-component,
    fiber-component, and fiber-minus-base formulas for `(G.corona H).distanceMatrix ℝ *ᵥ f`.
- **Isometric embeddings into `G.corona H` and intended-domain witness**:
  - `Papers.arxiv_2512_17258.dist_coronaInl`: isometric base embedding `G ↪g G.corona H`.
  - `Papers.arxiv_2512_17258.coronaConeEmbedding`,
    `Papers.arxiv_2512_17258.dist_coronaConeEmbedding`: isometric cone embedding
    `(completeGraph Unit).join H ↪g G.corona H` at each base vertex.
  - `Papers.arxiv_2512_17258.coronaPathFourEmbedding`,
    `Papers.arxiv_2512_17258.dist_coronaPathFourEmbedding`,
    `Papers.arxiv_2512_17258.exists_isometric_pathGraph_four_embedding_corona`,
    `Papers.arxiv_2512_17258.exists_isometric_fin_four_embedding_corona`: isometric
    `pathGraph 4` embeddings.
  - `Papers.arxiv_2512_17258.corona_pathGraph_three_two_witness`: joint non-vacuity witness on
    `(pathGraph 3).corona (pathGraph 2)`.

## Source correspondence

Corresponds to `FBOS_QEC_CoronaGraph_20251219.tex`:
- Section `\label{01sec:Preliminaries}`, Subsection `\label{02subsec:Corona graph}`:
  - Corona connectedness (`lines 330–332`): `Papers.arxiv_2512_17258.connected_corona_iff`.
  - `\label{02eqn:Cartesian product vertex sets}`, and
    Cartesian-realization adjacency (`lines 339–392`):
    `Papers.arxiv_2512_17258.coronaProdEquiv`,
    `Papers.arxiv_2512_17258.corona_adj_coronaProdEquiv_symm`.
  - `\label{02eqn:in proof Lemma 2.1 (4)}` and `\label{02eqn:in proof Lemma 2.1 (5)}`
    (`lines 450–476`): `Papers.arxiv_2512_17258.connected_join_completeGraph_unit`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inl_inl`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inl_inr`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inl`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inr_of_adj`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inr_of_ne_of_not_adj`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inr_nat`,
    `Papers.arxiv_2512_17258.dist_join_completeGraph_unit_inr_inr`,
    `Papers.arxiv_2512_17258.distanceMatrix_join_completeGraph_unit`,
    `Papers.arxiv_2512_17258.distanceMatrix_join_completeGraph_unit_eq_fromBlocks`,
    `Papers.arxiv_2512_17258.allOnesMatrix_mul_one_sub_coronaApexMatrix_add`.
  - Pairwise corona distances (`lines 416–432`):
    `Papers.arxiv_2512_17258.dist_corona_inl_inl`,
    `Papers.arxiv_2512_17258.dist_corona_inl_inr`,
    `Papers.arxiv_2512_17258.dist_corona_inr_inl`,
    `Papers.arxiv_2512_17258.dist_corona_inr_inr_same`,
    `Papers.arxiv_2512_17258.dist_corona_inr_inr_of_ne`,
    `Papers.arxiv_2512_17258.dist_corona_coronaProdEquiv_symm`.
  - `\label{01lem:distance matrix in tensor form}`, `\label{02eqn:in proof Lemma 2.1 (3)}`
    (`lines 394–481`): `Papers.arxiv_2512_17258.coronaApexMatrix`,
    `Papers.arxiv_2512_17258.reindex_distanceMatrix_corona_eq_kronecker_fromBlocks`,
    `Papers.arxiv_2512_17258.reindex_distanceMatrix_corona`.
  - Block / componentwise action of $D_{G \odot H}$ (`lines 483–490`):
    `Papers.arxiv_2512_17258.distanceMatrix_corona_mulVec_inl`,
    `Papers.arxiv_2512_17258.distanceMatrix_corona_mulVec_inr`,
    `Papers.arxiv_2512_17258.distanceMatrix_corona_mulVec_inr_sub_inl`.
- Subsection 2.2 (`lines 514–535`, isometric subgraphs for `\label{01lem:lower bound}`):
  `Papers.arxiv_2512_17258.dist_coronaInl`,
  `Papers.arxiv_2512_17258.coronaConeEmbedding`,
  `Papers.arxiv_2512_17258.dist_coronaConeEmbedding`,
  `Papers.arxiv_2512_17258.coronaPathFourEmbedding`,
  `Papers.arxiv_2512_17258.dist_coronaPathFourEmbedding`,
  `Papers.arxiv_2512_17258.exists_isometric_pathGraph_four_embedding_corona`,
  `Papers.arxiv_2512_17258.exists_isometric_fin_four_embedding_corona`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_17258

open SimpleGraph Matrix
open scoped Matrix Kronecker

/-! ### 1. Cone Join `K₁ + H` (`(completeGraph Unit).join H`) -/

section ConeJoin

variable {V₂ : Type*}

/-- The cone graph `(completeGraph Unit).join H` on `Unit ⊕ V₂` is connected for every simple graph
`H` on `V₂`, since the apex vertex `Sum.inl ()` is adjacent to every fiber vertex `Sum.inr x`. -/
theorem connected_join_completeGraph_unit (H : SimpleGraph V₂) :
    ((completeGraph Unit).join H).Connected := by
  have hreach : ∀ z : Unit ⊕ V₂, ((completeGraph Unit).join H).Reachable (Sum.inl ()) z := by
    rintro (⟨⟩ | x)
    · exact Reachable.rfl
    · exact (join_adj_inl_inr () x).reachable
  refine ⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩

/-- Distance between apex vertices in `(completeGraph Unit).join H` vanishes. -/
theorem dist_join_completeGraph_unit_inl_inl (H : SimpleGraph V₂) (u v : Unit) :
    ((completeGraph Unit).join H).dist (Sum.inl u) (Sum.inl v) = 0 := by
  cases u; cases v; simp

/-- Every fiber vertex `Sum.inr x` has distance `1` from the apex `Sum.inl u` in
`(completeGraph Unit).join H`. -/
@[simp, grind =]
theorem dist_join_completeGraph_unit_inl_inr (H : SimpleGraph V₂) (u : Unit) (x : V₂) :
    ((completeGraph Unit).join H).dist (Sum.inl u) (Sum.inr x) = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inl_inr u x)

/-- Every fiber vertex `Sum.inr x` has distance `1` to the apex `Sum.inl u` in
`(completeGraph Unit).join H`. -/
@[simp, grind =]
theorem dist_join_completeGraph_unit_inr_inl (H : SimpleGraph V₂) (x : V₂) (u : Unit) :
    ((completeGraph Unit).join H).dist (Sum.inr x) (Sum.inl u) = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inr_inl x u)

/-- Adjacent vertices of `H` have distance `1` in the cone `(completeGraph Unit).join H`. -/
theorem dist_join_completeGraph_unit_inr_inr_of_adj {H : SimpleGraph V₂} {x y : V₂}
    (h : H.Adj x y) :
    ((completeGraph Unit).join H).dist (Sum.inr x) (Sum.inr y) = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inr.mpr h)

private lemma dist_eq_of_edist_eq_natCast {V : Type*} {G : SimpleGraph V} {u v : V} {n : ℕ}
    (h : G.edist u v = n) : G.dist u v = n := by
  have hr : G.Reachable u v := edist_ne_top_iff_reachable.mp (h ▸ ENat.natCast_ne_top n)
  exact Nat.cast_injective (hr.coe_dist_eq_edist.trans h)

private lemma edist_join_completeGraph_unit_inr_inr_of_ne_of_not_adj {H : SimpleGraph V₂}
    {x y : V₂} (hne : x ≠ y) (hnadj : ¬ H.Adj x y) :
    ((completeGraph Unit).join H).edist (Sum.inr x) (Sum.inr y) = 2 := by
  rw [edist_eq_two_iff]
  refine ⟨Sum.inr_injective.ne hne, fun h ↦ hnadj (join_adj_inr.mp h), ⟨Sum.inl (), ?_⟩⟩
  rw [mem_commonNeighbors]
  exact ⟨join_adj_inr_inl x (), join_adj_inr_inl y ()⟩

/-- Distinct non-adjacent vertices of `H` have distance `2` in `(completeGraph Unit).join H`
via the common apex neighbor `Sum.inl ()`. -/
theorem dist_join_completeGraph_unit_inr_inr_of_ne_of_not_adj {H : SimpleGraph V₂} {x y : V₂}
    (hne : x ≠ y) (hnadj : ¬ H.Adj x y) :
    ((completeGraph Unit).join H).dist (Sum.inr x) (Sum.inr y) = 2 :=
  dist_eq_of_edist_eq_natCast (edist_join_completeGraph_unit_inr_inr_of_ne_of_not_adj hne hnadj)

/-- Natural-number distance between fiber vertices `Sum.inr x` and `Sum.inr y` in
`(completeGraph Unit).join H`: `0` when `x = y`, `1` when `H.Adj x y`, and `2` otherwise. -/
theorem dist_join_completeGraph_unit_inr_inr_nat (H : SimpleGraph V₂)
    [DecidableEq V₂] [DecidableRel H.Adj] (x y : V₂) :
    ((completeGraph Unit).join H).dist (Sum.inr x) (Sum.inr y) =
      if x = y then 0 else if H.Adj x y then 1 else 2 := by
  split_ifs with hxy hadj
  · subst hxy; simp
  · exact dist_join_completeGraph_unit_inr_inr_of_adj hadj
  · exact dist_join_completeGraph_unit_inr_inr_of_ne_of_not_adj hxy hadj

/-- Real-cast distance between fiber vertices `Sum.inr x` and `Sum.inr y` in
`(completeGraph Unit).join H`: `0` when `x = y`, `1` when `H.Adj x y`, and `2` otherwise. -/
theorem dist_join_completeGraph_unit_inr_inr (H : SimpleGraph V₂)
    [DecidableEq V₂] [DecidableRel H.Adj] (x y : V₂) :
    (((completeGraph Unit).join H).dist (Sum.inr x) (Sum.inr y) : ℝ) =
      if x = y then 0 else if H.Adj x y then 1 else 2 := by
  rw [dist_join_completeGraph_unit_inr_inr_nat]
  split_ifs <;> norm_num

/-- The real distance matrix of `(completeGraph Unit).join H` equals `2 J - 2 I - A_{K₁ + H}` on
`Unit ⊕ V₂`. -/
theorem distanceMatrix_join_completeGraph_unit (H : SimpleGraph V₂)
    [DecidableEq V₂] [DecidableRel H.Adj] :
    ((completeGraph Unit).join H).distanceMatrix ℝ =
      2 • allOnesMatrix (Unit ⊕ V₂) ℝ -
        2 • (1 : Matrix (Unit ⊕ V₂) (Unit ⊕ V₂) ℝ) -
        ((completeGraph Unit).join H).adjMatrix ℝ := by
  rw [two_nsmul, two_nsmul]
  ext (⟨⟩ | x) (⟨⟩ | y)
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply]
  · simp only [distanceMatrix_apply, dist_join_completeGraph_unit_inr_inr,
      Matrix.sub_apply, Matrix.add_apply, allOnesMatrix_apply, Matrix.one_apply, Sum.inr.injEq,
      adjMatrix_apply, join_adj_inr]
    split_ifs with hxy hadj
    · subst hxy
      exact absurd hadj (H.loopless.irrefl x)
    · ring
    · ring
    · ring

/-- Block-matrix decomposition of `((completeGraph Unit).join H).distanceMatrix ℝ` along
`Unit ⊕ V₂`: $\begin{bmatrix} 0 & J \\ J & 2J - 2I - A_H \end{bmatrix}$. -/
theorem distanceMatrix_join_completeGraph_unit_eq_fromBlocks (H : SimpleGraph V₂)
    [DecidableEq V₂] [DecidableRel H.Adj] :
    ((completeGraph Unit).join H).distanceMatrix ℝ =
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (2 • allOnesMatrix V₂ ℝ - 2 • (1 : Matrix V₂ V₂ ℝ) - H.adjMatrix ℝ) := by
  rw [distanceMatrix_join_completeGraph_unit, two_nsmul, two_nsmul, two_nsmul, two_nsmul]
  ext (⟨⟩ | x) (⟨⟩ | y)
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply]
  · by_cases hxy : x = y
    · subst hxy; simp [adjMatrix_apply]
    · simp [hxy, adjMatrix_apply]

end ConeJoin

/-! ### 2. Connectedness, Cartesian Realization, and Pairwise Distances in `G.corona H` -/

section CoronaMetric

variable {V₁ V₂ : Type*}

/-- Projection `V₁ ⊕ (V₁ × V₂) → V₁` collapsing each fiber `{i} × V₂` onto its base vertex `i`. -/
private def coronaBaseProj : V₁ ⊕ (V₁ × V₂) → V₁ :=
  Sum.elim id Prod.fst

private lemma exists_base_walk_le_of_corona_walk {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    {x y : V₁ ⊕ (V₁ × V₂)} (p : (G.corona H).Walk x y) :
    ∃ q : G.Walk (coronaBaseProj x) (coronaBaseProj y), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨Walk.nil, le_rfl⟩
  | @cons x x' y h rest ih =>
    obtain ⟨q, hq⟩ := ih
    rcases x with a | ⟨a, v⟩ <;> rcases x' with b | ⟨b, w⟩
    · exact ⟨Walk.cons (corona_adj_inl_inl.mp h) q, Nat.succ_le_succ hq⟩
    · have hab : a = b := corona_adj_inl_inr.mp h
      subst hab
      exact ⟨q, hq.trans (Nat.le_succ _)⟩
    · have hab : a = b := corona_adj_inr_inl.mp h
      subst hab
      exact ⟨q, hq.trans (Nat.le_succ _)⟩
    · have hab : a = b := (corona_adj_inr_inr.mp h).1
      subst hab
      exact ⟨q, hq.trans (Nat.le_succ _)⟩

private lemma edist_coronaBaseProj_le_length {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    {x y : V₁ ⊕ (V₁ × V₂)} (p : (G.corona H).Walk x y) :
    G.edist (coronaBaseProj x) (coronaBaseProj y) ≤ p.length := by
  obtain ⟨q, hq⟩ := exists_base_walk_le_of_corona_walk p
  exact q.edist_le.trans (Nat.cast_le.mpr hq)

private lemma coronaBaseProj_eq_of_adj_inr {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    {i : V₁} {v : V₂} {z : V₁ ⊕ (V₁ × V₂)} (h : (G.corona H).Adj (Sum.inr (i, v)) z) :
    coronaBaseProj z = i := by
  rcases z with j | ⟨j, w⟩
  · exact (corona_adj_inr_inl.mp h).symm
  · exact (corona_adj_inr_inr.mp h).1.symm

/-- The corona graph `G.corona H` is connected if and only if the base graph `G` is connected. -/
theorem connected_corona_iff (G : SimpleGraph V₁) (H : SimpleGraph V₂) :
    (G.corona H).Connected ↔ G.Connected := by
  refine ⟨fun hconn ↦ ?_, fun hG ↦ hG.corona H⟩
  have hne : Nonempty V₁ := by
    obtain ⟨u | ⟨u, _⟩⟩ := hconn.nonempty <;> exact ⟨u⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨p⟩ := hconn.preconnected (Sum.inl u) (Sum.inl v)
  obtain ⟨q, -⟩ := exists_base_walk_le_of_corona_walk p
  exact ⟨q⟩

/-- Canonical equivalence `V₁ ⊕ (V₁ × V₂) ≃ V₁ × (Unit ⊕ V₂)` identifying each base vertex
`Sum.inl i` with `(i, Sum.inl ())` and each fiber vertex `Sum.inr (i, x)` with `(i, Sum.inr x)`. -/
@[expose]
def coronaProdEquiv (V₁ V₂ : Type*) : V₁ ⊕ (V₁ × V₂) ≃ V₁ × (Unit ⊕ V₂) where
  toFun
    | .inl i => (i, .inl ())
    | .inr (i, x) => (i, .inr x)
  invFun
    | (i, .inl _) => .inl i
    | (i, .inr x) => .inr (i, x)
  left_inv
    | .inl _ => rfl
    | .inr (_, _) => rfl
  right_inv
    | (_, .inl ()) => rfl
    | (_, .inr _) => rfl

/-- Definitional unfolding of `Papers.arxiv_2512_17258.coronaProdEquiv`. -/
theorem coronaProdEquiv_def (V₁ V₂ : Type*) (z : V₁ ⊕ (V₁ × V₂)) :
    coronaProdEquiv V₁ V₂ z = match z with
      | .inl i => (i, .inl ())
      | .inr (i, x) => (i, .inr x) := rfl

@[simp, grind =]
theorem coronaProdEquiv_apply_inl (i : V₁) :
    coronaProdEquiv V₁ V₂ (Sum.inl i) = (i, Sum.inl ()) := rfl

@[simp, grind =]
theorem coronaProdEquiv_apply_inr (p : V₁ × V₂) :
    coronaProdEquiv V₁ V₂ (Sum.inr p) = (p.1, Sum.inr p.2) := rfl

@[simp, grind =]
theorem coronaProdEquiv_symm_apply_inl (i : V₁) (u : Unit) :
    (coronaProdEquiv V₁ V₂).symm (i, Sum.inl u) = Sum.inl i := rfl

@[simp, grind =]
theorem coronaProdEquiv_symm_apply_inr (i : V₁) (x : V₂) :
    (coronaProdEquiv V₁ V₂).symm (i, Sum.inr x) = Sum.inr (i, x) := rfl

/-- Characterization of adjacency in `G.corona H` under the Cartesian vertex identification
`coronaProdEquiv`: `(i, x)` and `(j, y)` are adjacent if and only if either `i = j` and `x` is
adjacent to `y` in `(completeGraph Unit).join H`, or `G.Adj i j` with `x = y = Sum.inl ()`. -/
theorem corona_adj_coronaProdEquiv_symm (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (i j : V₁) (x y : Unit ⊕ V₂) :
    (G.corona H).Adj ((coronaProdEquiv V₁ V₂).symm (i, x))
        ((coronaProdEquiv V₁ V₂).symm (j, y)) ↔
      (i = j ∧ ((completeGraph Unit).join H).Adj x y) ∨
        (G.Adj i j ∧ x = Sum.inl () ∧ y = Sum.inl ()) := by
  rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
  · simp
  · simp
  · simp
  · simp

/-- Extended distance between base vertices in `G.corona H` coincides with `G.edist`. -/
@[simp, grind =]
theorem edist_corona_inl_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i j : V₁) :
    (G.corona H).edist (Sum.inl i) (Sum.inl j) = G.edist i j := by
  refine le_antisymm ?_ ?_
  · simpa using (Embedding.coronaInl G H).toHom.edist_le i j
  · refine le_iInf fun p ↦ ?_
    obtain ⟨q, hq⟩ := exists_base_walk_le_of_corona_walk p
    exact q.edist_le.trans (Nat.cast_le.mpr hq)

/-- Natural-number distance between base vertices in `G.corona H` coincides with `G.dist` for all
graphs `G` and `H`. -/
@[simp, grind =]
theorem dist_corona_inl_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i j : V₁) :
    (G.corona H).dist (Sum.inl i) (Sum.inl j) = G.dist i j := by
  by_cases hr : G.Reachable i j
  · have hr' : (G.corona H).Reachable (Sum.inl i) (Sum.inl j) :=
      hr.map (Embedding.coronaInl G H).toHom
    exact Nat.cast_injective
      (hr'.coe_dist_eq_edist.trans ((edist_corona_inl_inl G H i j).trans
        hr.coe_dist_eq_edist.symm))
  · have hr' : ¬ (G.corona H).Reachable (Sum.inl i) (Sum.inl j) := by
      rintro ⟨p⟩
      obtain ⟨q, -⟩ := exists_base_walk_le_of_corona_walk p
      exact hr ⟨q⟩
    rw [dist_eq_zero_of_not_reachable hr', dist_eq_zero_of_not_reachable hr]

/-- Extended distance from a fiber vertex `Sum.inr (i, v)` to a base vertex `Sum.inl j` in
`G.corona H` equals `G.edist i j + 1`. -/
theorem edist_corona_inr_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i j : V₁) (v : V₂) :
    (G.corona H).edist (Sum.inr (i, v)) (Sum.inl j) = G.edist i j + 1 := by
  refine le_antisymm ?_ ?_
  · have hadj : (G.corona H).edist (Sum.inr (i, v)) (Sum.inl i) = 1 :=
      edist_eq_one_iff_adj.mpr (corona_adj_inr_inl.mpr rfl)
    calc (G.corona H).edist (Sum.inr (i, v)) (Sum.inl j)
        ≤ (G.corona H).edist (Sum.inr (i, v)) (Sum.inl i) +
            (G.corona H).edist (Sum.inl i) (Sum.inl j) := SimpleGraph.edist_triangle
      _ = 1 + G.edist i j := by rw [hadj, edist_corona_inl_inl]
      _ = G.edist i j + 1 := add_comm _ _
  · refine le_iInf fun p ↦ ?_
    cases p with
    | @cons _ z _ h rest =>
      have hz : coronaBaseProj z = i := coronaBaseProj_eq_of_adj_inr h
      have hed : G.edist (coronaBaseProj z) j ≤ rest.length := edist_coronaBaseProj_le_length rest
      rw [hz] at hed
      rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left hed 1

/-- Extended distance from a base vertex `Sum.inl i` to a fiber vertex `Sum.inr (j, w)` in
`G.corona H` equals `G.edist i j + 1`. -/
theorem edist_corona_inl_inr (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i j : V₁) (w : V₂) :
    (G.corona H).edist (Sum.inl i) (Sum.inr (j, w)) = G.edist i j + 1 := by
  rw [edist_comm, edist_corona_inr_inl, edist_comm]

/-- When `G.Reachable i j`, the distance in `G.corona H` from `Sum.inl i` to `Sum.inr (j, w)` is
`G.dist i j + 1`. -/
theorem reachable_dist_corona_inl_inr {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    {i j : V₁} (h : G.Reachable i j) (w : V₂) :
    (G.corona H).dist (Sum.inl i) (Sum.inr (j, w)) = G.dist i j + 1 := by
  apply dist_eq_of_edist_eq_natCast
  rw [edist_corona_inl_inr, ← h.coe_dist_eq_edist, Nat.cast_add, Nat.cast_one]

/-- When `G.Reachable i j`, the distance in `G.corona H` from `Sum.inr (i, v)` to `Sum.inl j` is
`1 + G.dist i j`. -/
theorem reachable_dist_corona_inr_inl {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    {i j : V₁} (h : G.Reachable i j) (v : V₂) :
    (G.corona H).dist (Sum.inr (i, v)) (Sum.inl j) = 1 + G.dist i j := by
  rw [dist_comm, reachable_dist_corona_inl_inr H h.symm, G.dist_comm, add_comm]

/-- For connected `G`, the distance in `G.corona H` from `Sum.inl i` to `Sum.inr (j, w)` equals
`G.dist i j + 1`. -/
theorem dist_corona_inl_inr {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected)
    (i j : V₁) (w : V₂) :
    (G.corona H).dist (Sum.inl i) (Sum.inr (j, w)) = G.dist i j + 1 :=
  reachable_dist_corona_inl_inr H (hG i j) w

/-- For connected `G`, the distance in `G.corona H` from `Sum.inr (i, v)` to `Sum.inl j` equals
`1 + G.dist i j`. -/
theorem dist_corona_inr_inl {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected)
    (i j : V₁) (v : V₂) :
    (G.corona H).dist (Sum.inr (i, v)) (Sum.inl j) = 1 + G.dist i j :=
  reachable_dist_corona_inr_inl H (hG i j) v

/-- Extended distance between two vertices in the same fiber `{i} × V₂` of `G.corona H` coincides
with their extended distance in `(completeGraph Unit).join H`. -/
@[simp, grind =]
theorem edist_corona_inr_inr_same (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i : V₁)
    (x y : V₂) :
    (G.corona H).edist (Sum.inr (i, x)) (Sum.inr (i, y)) =
      ((completeGraph Unit).join H).edist (Sum.inr x) (Sum.inr y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hadj : H.Adj x y
    · have h1 : (G.corona H).edist (Sum.inr (i, x)) (Sum.inr (i, y)) = 1 :=
        edist_eq_one_iff_adj.mpr (corona_adj_inr_inr.mpr ⟨rfl, hadj⟩)
      have h2 : ((completeGraph Unit).join H).edist (Sum.inr x) (Sum.inr y) = 1 :=
        edist_eq_one_iff_adj.mpr (join_adj_inr.mpr hadj)
      rw [h1, h2]
    · rw [edist_join_completeGraph_unit_inr_inr_of_ne_of_not_adj hxy hadj, edist_eq_two_iff]
      refine ⟨fun h ↦ hxy (Prod.mk.inj (Sum.inr.inj h)).2,
        fun h ↦ hadj (corona_adj_inr_inr.mp h).2, ⟨Sum.inl i, ?_⟩⟩
      rw [mem_commonNeighbors]
      exact ⟨corona_adj_inr_inl.mpr rfl, corona_adj_inr_inl.mpr rfl⟩

/-- Natural-number distance between two vertices in the same fiber `{i} × V₂` of `G.corona H`
coincides with their distance in `(completeGraph Unit).join H` for all graphs `G` and `H`. -/
@[simp, grind =]
theorem dist_corona_inr_inr_same (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i : V₁)
    (x y : V₂) :
    (G.corona H).dist (Sum.inr (i, x)) (Sum.inr (i, y)) =
      ((completeGraph Unit).join H).dist (Sum.inr x) (Sum.inr y) := by
  have hr1 : ((completeGraph Unit).join H).Reachable (Sum.inr x) (Sum.inr y) :=
    connected_join_completeGraph_unit H _ _
  have hr2 : (G.corona H).Reachable (Sum.inr (i, x)) (Sum.inr (i, y)) :=
    (corona_adj_inr_inl.mpr (rfl : (i, x).1 = i)).reachable.trans
      (corona_adj_inl_inr.mpr (rfl : i = (i, y).1)).reachable
  exact Nat.cast_injective
    (hr2.coe_dist_eq_edist.trans ((edist_corona_inr_inr_same G H i x y).trans
      hr1.coe_dist_eq_edist.symm))

/-- Extended distance between vertices `Sum.inr (i, x)` and `Sum.inr (j, y)` in distinct fibers
`i ≠ j` of `G.corona H` equals `G.edist i j + 2`. -/
theorem edist_corona_inr_inr_of_ne (G : SimpleGraph V₁) (H : SimpleGraph V₂) {i j : V₁}
    (hij : i ≠ j) (x y : V₂) :
    (G.corona H).edist (Sum.inr (i, x)) (Sum.inr (j, y)) = G.edist i j + 2 := by
  refine le_antisymm ?_ ?_
  · have hadj : (G.corona H).edist (Sum.inr (i, x)) (Sum.inl i) = 1 :=
      edist_eq_one_iff_adj.mpr (corona_adj_inr_inl.mpr rfl)
    calc (G.corona H).edist (Sum.inr (i, x)) (Sum.inr (j, y))
        ≤ (G.corona H).edist (Sum.inr (i, x)) (Sum.inl i) +
            (G.corona H).edist (Sum.inl i) (Sum.inr (j, y)) := SimpleGraph.edist_triangle
      _ = 1 + (G.edist i j + 1) := by rw [hadj, edist_corona_inl_inr]
      _ = G.edist i j + (1 + 1) := by ac_rfl
      _ = G.edist i j + 2 := rfl
  · refine le_iInf fun p ↦ ?_
    cases p with
    | nil => exact absurd rfl hij
    | @cons _ z₁ _ h₁ rest₁ =>
      have hz₁ : coronaBaseProj z₁ = i := coronaBaseProj_eq_of_adj_inr h₁
      cases hrev : rest₁.reverse with
      | nil => exact absurd hz₁.symm hij
      | @cons _ z₂ _ h₂ rest₂ =>
        have hz₂ : coronaBaseProj z₂ = j := coronaBaseProj_eq_of_adj_inr h₂
        have hed : G.edist (coronaBaseProj z₁) (coronaBaseProj z₂) ≤ rest₂.reverse.length :=
          edist_coronaBaseProj_le_length rest₂.reverse
        rw [hz₁, hz₂, Walk.length_reverse] at hed
        have hlen : (Walk.cons h₁ rest₁).length = rest₂.length + 2 := by
          have hr := congrArg Walk.length hrev
          rw [Walk.length_reverse, Walk.length_cons] at hr
          rw [Walk.length_cons, hr]
        rw [hlen, Nat.cast_add, Nat.cast_ofNat]
        exact add_le_add_left hed 2

/-- When `G.Reachable i j` and `i ≠ j`, the distance in `G.corona H` between `Sum.inr (i, x)` and
`Sum.inr (j, y)` equals `G.dist i j + 2`. -/
theorem reachable_dist_corona_inr_inr_of_ne {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    {i j : V₁} (h : G.Reachable i j) (hij : i ≠ j) (x y : V₂) :
    (G.corona H).dist (Sum.inr (i, x)) (Sum.inr (j, y)) = G.dist i j + 2 := by
  apply dist_eq_of_edist_eq_natCast
  rw [edist_corona_inr_inr_of_ne G H hij, ← h.coe_dist_eq_edist, Nat.cast_add, Nat.cast_ofNat]

/-- For connected `G` and `i ≠ j`, the distance in `G.corona H` between `Sum.inr (i, x)` and
`Sum.inr (j, y)` equals `G.dist i j + 2`. -/
theorem dist_corona_inr_inr_of_ne {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected)
    {i j : V₁} (hij : i ≠ j) (x y : V₂) :
    (G.corona H).dist (Sum.inr (i, x)) (Sum.inr (j, y)) = G.dist i j + 2 :=
  reachable_dist_corona_inr_inr_of_ne H (hG i j) hij x y

/-- Unified pairwise distance formula in `G.corona H` under `coronaProdEquiv` for connected `G`:
if `i = j`, the distance equals `((completeGraph Unit).join H).dist x y`; if `i ≠ j`, it equals
`((completeGraph Unit).join H).dist x (Sum.inl ()) + G.dist i j +
((completeGraph Unit).join H).dist (Sum.inl ()) y`. -/
theorem dist_corona_coronaProdEquiv_symm {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    [DecidableEq V₁] (hG : G.Connected) (i j : V₁) (x y : Unit ⊕ V₂) :
    (G.corona H).dist ((coronaProdEquiv V₁ V₂).symm (i, x))
        ((coronaProdEquiv V₁ V₂).symm (j, y)) =
      if i = j then ((completeGraph Unit).join H).dist x y
      else ((completeGraph Unit).join H).dist x (Sum.inl ()) + G.dist i j +
        ((completeGraph Unit).join H).dist (Sum.inl ()) y := by
  by_cases hij : i = j
  · subst hij
    simp only [ ↓reduceIte]
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · simp
    · simp
    · simp [dist_corona_inr_inl H hG]
    · simp
  · simp only [hij, ↓reduceIte]
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
    · simp
    · simp [dist_corona_inl_inr H hG]
    · simp [dist_corona_inr_inl H hG, add_comm]
    · simp only [coronaProdEquiv_symm_apply_inr, dist_corona_inr_inr_of_ne H hG hij,
        dist_join_completeGraph_unit_inr_inl, dist_join_completeGraph_unit_inl_inr]
      omega

end CoronaMetric

/-! ### 3. Kronecker Decomposition and Componentwise Action of `D_{G ⊙ H}` -/

section KroneckerDistanceMatrix

variable {V₁ V₂ : Type*}

/-- The apex matrix unit `J_o` on `Unit ⊕ V₂` having entry `1` at `(Sum.inl (), Sum.inl ())` and
`0` everywhere else. -/
@[expose]
def coronaApexMatrix (V₂ : Type*) [DecidableEq V₂] : Matrix (Unit ⊕ V₂) (Unit ⊕ V₂) ℝ :=
  Matrix.single (Sum.inl ()) (Sum.inl ()) 1

/-- Definitional unfolding of `Papers.arxiv_2512_17258.coronaApexMatrix`. -/
theorem coronaApexMatrix_def (V₂ : Type*) [DecidableEq V₂] :
    coronaApexMatrix V₂ = Matrix.single (Sum.inl ()) (Sum.inl ()) 1 := rfl

@[simp, grind =]
theorem coronaApexMatrix_apply_inl_inl [DecidableEq V₂] (u v : Unit) :
    coronaApexMatrix V₂ (Sum.inl u) (Sum.inl v) = 1 := by
  cases u; cases v; simp [coronaApexMatrix]

@[simp, grind =]
theorem coronaApexMatrix_apply_inl_inr [DecidableEq V₂] (u : Unit) (y : V₂) :
    coronaApexMatrix V₂ (Sum.inl u) (Sum.inr y) = 0 := by
  cases u; simp [coronaApexMatrix]

@[simp, grind =]
theorem coronaApexMatrix_apply_inr_inl [DecidableEq V₂] (x : V₂) (u : Unit) :
    coronaApexMatrix V₂ (Sum.inr x) (Sum.inl u) = 0 := by
  cases u; simp [coronaApexMatrix]

@[simp, grind =]
theorem coronaApexMatrix_apply_inr_inr [DecidableEq V₂] (x y : V₂) :
    coronaApexMatrix V₂ (Sum.inr x) (Sum.inr y) = 0 := by
  simp [coronaApexMatrix]

/-- Block-matrix identity for $B_{\tilde{H}} = J(I - J_o) + (I - J_o)J =
\begin{bmatrix} 0 & J \\ J & 2J \end{bmatrix}$ on `Unit ⊕ V₂`, whose `(x, y)`-entry equals
`d_{K₁ + H}(x, o) + d_{K₁ + H}(o, y)`. -/
theorem allOnesMatrix_mul_one_sub_coronaApexMatrix_add [Fintype V₂] [DecidableEq V₂] :
    allOnesMatrix (Unit ⊕ V₂) ℝ * (1 - coronaApexMatrix V₂) +
      (1 - coronaApexMatrix V₂) * allOnesMatrix (Unit ⊕ V₂) ℝ =
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
        (2 • allOnesMatrix V₂ ℝ) := by
  rw [two_nsmul]
  ext (⟨⟩ | x) (⟨⟩ | y)
  · simp [Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]

/-- Kronecker-block decomposition of `(G.corona H).distanceMatrix ℝ` reindexed by `coronaProdEquiv`
for connected `G`:
$$D_{G \odot H} = D_G \otimes \begin{bmatrix} J & J \\ J & J \end{bmatrix}
  + I \otimes \begin{bmatrix} 0 & 0 \\ 0 & -2I - A_H \end{bmatrix}
  + J \otimes \begin{bmatrix} 0 & J \\ J & 2J \end{bmatrix}.$$ -/
theorem reindex_distanceMatrix_corona_eq_kronecker_fromBlocks
    [DecidableEq V₁] [DecidableEq V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (hG : G.Connected) :
    Matrix.reindex (coronaProdEquiv V₁ V₂) (coronaProdEquiv V₁ V₂)
        ((G.corona H).distanceMatrix ℝ) =
      G.distanceMatrix ℝ ⊗ₖ allOnesMatrix (Unit ⊕ V₂) ℝ +
        (1 : Matrix V₁ V₁ ℝ) ⊗ₖ
          Matrix.fromBlocks 0 0 0 (-2 • (1 : Matrix V₂ V₂ ℝ) - H.adjMatrix ℝ) +
        allOnesMatrix V₁ ℝ ⊗ₖ
          Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 1) (Matrix.of fun _ _ ↦ 1)
            (2 • allOnesMatrix V₂ ℝ) := by
  rw [neg_smul, two_zsmul, two_nsmul]
  ext ⟨i, ⟨⟩ | x⟩ ⟨j, ⟨⟩ | y⟩
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · by_cases hij : i = j
    · subst hij; simp [dist_corona_inl_inr H hG]
    · simp [hij, dist_corona_inl_inr H hG]
  · by_cases hij : i = j
    · subst hij; simp [dist_corona_inr_inl H hG]
    · simp [hij, dist_corona_inr_inl H hG, add_comm]
  · by_cases hij : i = j
    · subst hij
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, coronaProdEquiv_symm_apply_inr,
        distanceMatrix_apply, dist_corona_inr_inr_same, dist_join_completeGraph_unit_inr_inr,
        Matrix.add_apply, Matrix.kroneckerMap_apply, dist_self, Nat.cast_zero, allOnesMatrix_apply,
        Matrix.one_apply_eq, Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.neg_apply,
        Matrix.one_apply, mul_one, one_mul, adjMatrix_apply, zero_add]
      split_ifs with hxy hadj
      · subst hxy
        exact absurd hadj (H.loopless.irrefl x)
      · ring
      · ring
      · ring
    · simp [hij, dist_corona_inr_inr_of_ne H hG hij]
      ring

/-- Kronecker decomposition of `(G.corona H).distanceMatrix ℝ` along `coronaProdEquiv` in terms of
`G.distanceMatrix ℝ`, `(completeGraph Unit).join H`, and `coronaApexMatrix V₂`:
$$D_{G \odot H} = D_G \otimes J + I \otimes (2J - 2I - A_{K_1 + H})
  + (J - I) \otimes \bigl(J(I - J_o) + (I - J_o)J\bigr).$$ -/
theorem reindex_distanceMatrix_corona
    [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] {G : SimpleGraph V₁} (H : SimpleGraph V₂)
    [DecidableRel H.Adj] (hG : G.Connected) :
    Matrix.reindex (coronaProdEquiv V₁ V₂) (coronaProdEquiv V₁ V₂)
        ((G.corona H).distanceMatrix ℝ) =
      G.distanceMatrix ℝ ⊗ₖ allOnesMatrix (Unit ⊕ V₂) ℝ +
        (1 : Matrix V₁ V₁ ℝ) ⊗ₖ
          (2 • allOnesMatrix (Unit ⊕ V₂) ℝ -
            2 • (1 : Matrix (Unit ⊕ V₂) (Unit ⊕ V₂) ℝ) -
            ((completeGraph Unit).join H).adjMatrix ℝ) +
        (allOnesMatrix V₁ ℝ - 1) ⊗ₖ
          (allOnesMatrix (Unit ⊕ V₂) ℝ * (1 - coronaApexMatrix V₂) +
            (1 - coronaApexMatrix V₂) * allOnesMatrix (Unit ⊕ V₂) ℝ) := by
  rw [reindex_distanceMatrix_corona_eq_kronecker_fromBlocks H hG,
    ← distanceMatrix_join_completeGraph_unit H,
    distanceMatrix_join_completeGraph_unit_eq_fromBlocks H,
    allOnesMatrix_mul_one_sub_coronaApexMatrix_add,
    neg_smul, two_zsmul, two_nsmul, two_nsmul]
  ext ⟨i, ⟨⟩ | x⟩ ⟨j, ⟨⟩ | y⟩ <;> by_cases hij : i = j
  · subst hij; simp
  · simp [hij]
  · subst hij; simp
  · simp [hij]
  · subst hij; simp
  · simp [hij]
  · subst hij
    by_cases hxy : x = y
    · subst hxy; simp [adjMatrix_apply]
    · simp [hxy, adjMatrix_apply]; ring
  · simp [hij]

/-- Base-vertex component of `(G.corona H).distanceMatrix ℝ *ᵥ f` at `Sum.inl i` for connected `G`:
$$((D_{G \odot H}) f)(\mathrm{inl}\; i)
  = (D_G \xi_o)(i) + \sum_{y \in V_2} \bigl((D_G \xi_y)(i) + (J_{V_1} \xi_y)(i)\bigr),$$
where $\xi_o(j) = f(\mathrm{inl}\; j)$ and $\xi_y(j) = f(\mathrm{inr}(j, y))$. -/
theorem distanceMatrix_corona_mulVec_inl [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁}
    (H : SimpleGraph V₂) (hG : G.Connected) (f : V₁ ⊕ (V₁ × V₂) → ℝ) (i : V₁) :
    ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inl i) =
      (G.distanceMatrix ℝ *ᵥ fun j ↦ f (Sum.inl j)) i +
        ∑ y : V₂, ((G.distanceMatrix ℝ *ᵥ fun j ↦ f (Sum.inr (j, y))) i +
          (allOnesMatrix V₁ ℝ *ᵥ fun j ↦ f (Sum.inr (j, y))) i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    distanceMatrix_apply, dist_corona_inl_inl, dist_corona_inl_inr H hG, Nat.cast_add,
    Nat.cast_one, allOnesMatrix_apply, one_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Fiber-vertex component of `(G.corona H).distanceMatrix ℝ *ᵥ f` at `Sum.inr (i, x)` for
connected `G`:
$$((D_{G \odot H}) f)(\mathrm{inr}(i, x))
  = ((D_G + J_{V_1})\xi_o)(i)
    + \sum_{y \in V_2} \bigl((D_G \xi_y)(i) + 2 (J_{V_1} \xi_y)(i)\bigr)
    - 2 f(\mathrm{inr}(i, x)) - (A_H (y \mapsto f(\mathrm{inr}(i, y))))(x).$$ -/
theorem distanceMatrix_corona_mulVec_inr [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁}
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (hG : G.Connected) (f : V₁ ⊕ (V₁ × V₂) → ℝ)
    (i : V₁) (x : V₂) :
    ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inr (i, x)) =
      (G.distanceMatrix ℝ *ᵥ fun j ↦ f (Sum.inl j)) i +
        (allOnesMatrix V₁ ℝ *ᵥ fun j ↦ f (Sum.inl j)) i +
        ∑ y : V₂, ((G.distanceMatrix ℝ *ᵥ fun j ↦ f (Sum.inr (j, y))) i +
          2 * (allOnesMatrix V₁ ℝ *ᵥ fun j ↦ f (Sum.inr (j, y))) i) -
        2 * f (Sum.inr (i, x)) -
        (H.adjMatrix ℝ *ᵥ fun y ↦ f (Sum.inr (i, y))) x := by
  classical
  have hpoint : ∀ j : V₁, ∀ y : V₂,
      (((G.corona H).dist (Sum.inr (i, x)) (Sum.inr (j, y)) : ℝ) * f (Sum.inr (j, y))) =
        ((G.dist i j : ℝ) + 2) * f (Sum.inr (j, y)) -
          (if j = i then (if x = y then (2 : ℝ) else 0) + (if H.Adj x y then 1 else 0) else 0) *
            f (Sum.inr (j, y)) := by
    intro j y
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      rw [dist_corona_inr_inr_same, dist_join_completeGraph_unit_inr_inr, dist_self,
        Nat.cast_zero, zero_add]
      split_ifs with hxy hadj
      · subst hxy
        exact absurd hadj (H.loopless.irrefl x)
      · ring
      · ring
      · ring
    · simp only [hji, ↓reduceIte, zero_mul, sub_zero]
      rw [dist_corona_inr_inr_of_ne H hG (Ne.symm hji)]
      push_cast
      ring
  have hdiag : ∑ y : V₂, (if x = y then (2 : ℝ) else 0) * f (Sum.inr (i, y)) =
      2 * f (Sum.inr (i, x)) := by
    simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    simp only [↓reduceIte]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    distanceMatrix_apply, dist_corona_inr_inl H hG, Nat.cast_add, Nat.cast_one,
    allOnesMatrix_apply, one_mul, adjMatrix_apply]
  have hbase : ∑ j : V₁, (1 + (G.dist i j : ℝ)) * f (Sum.inl j) =
      (∑ j : V₁, (G.dist i j : ℝ) * f (Sum.inl j)) + ∑ j : V₁, f (Sum.inl j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hbase]
  simp_rw [hpoint, Finset.sum_sub_distrib]
  have hsum1 : ∑ j : V₁, ∑ y : V₂, ((G.dist i j : ℝ) + 2) * f (Sum.inr (j, y)) =
      ∑ y : V₂, ((∑ j : V₁, (G.dist i j : ℝ) * f (Sum.inr (j, y))) +
        2 * ∑ j : V₁, f (Sum.inr (j, y))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum2 : ∑ j : V₁, ∑ y : V₂,
      (if j = i then (if x = y then (2 : ℝ) else 0) + (if H.Adj x y then 1 else 0) else 0) *
        f (Sum.inr (j, y)) =
      2 * f (Sum.inr (i, x)) + ∑ y : V₂, (if H.Adj x y then 1 else 0) * f (Sum.inr (i, y)) := by
    trans ∑ y : V₂,
        ((if x = y then (2 : ℝ) else 0) + (if H.Adj x y then 1 else 0)) * f (Sum.inr (i, y))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
      simp only [↓reduceIte]
    · simp_rw [add_mul]
      rw [Finset.sum_add_distrib, hdiag]
  rw [hsum1, hsum2]
  ring

/-- Difference between the fiber component at `Sum.inr (i, x)` and the base component at
`Sum.inl i` of `(G.corona H).distanceMatrix ℝ *ᵥ f` for connected `G`: all `G.distanceMatrix`
terms cancel identically. -/
theorem distanceMatrix_corona_mulVec_inr_sub_inl [Fintype V₁] [Fintype V₂] {G : SimpleGraph V₁}
    (H : SimpleGraph V₂) [DecidableRel H.Adj] (hG : G.Connected) (f : V₁ ⊕ (V₁ × V₂) → ℝ)
    (i : V₁) (x : V₂) :
    ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inr (i, x)) -
        ((G.corona H).distanceMatrix ℝ *ᵥ f) (Sum.inl i) =
      (allOnesMatrix V₁ ℝ *ᵥ fun j ↦ f (Sum.inl j)) i +
        (∑ y : V₂, (allOnesMatrix V₁ ℝ *ᵥ fun j ↦ f (Sum.inr (j, y))) i) -
        2 * f (Sum.inr (i, x)) -
        (H.adjMatrix ℝ *ᵥ fun y ↦ f (Sum.inr (i, y))) x := by
  rw [distanceMatrix_corona_mulVec_inr H hG, distanceMatrix_corona_mulVec_inl H hG]
  simp_rw [two_mul, ← add_assoc, Finset.sum_add_distrib]
  ring

end KroneckerDistanceMatrix

/-! ### 4. Isometric Subgraph Embeddings into `G.corona H` -/

section IsometricEmbeddings

variable {V₁ V₂ : Type*}

/-- The canonical base embedding `Embedding.coronaInl G H : G ↪g G.corona H` is isometric for
every pair of simple graphs `G` and `H`. -/
theorem dist_coronaInl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i j : V₁) :
    (G.corona H).dist (Embedding.coronaInl G H i) (Embedding.coronaInl G H j) = G.dist i j :=
  dist_corona_inl_inl G H i j

/-- Canonical induced graph embedding of the cone `(completeGraph Unit).join H` into `G.corona H`
at a base vertex `i : V₁`, mapping `Sum.inl () ↦ Sum.inl i` and `Sum.inr x ↦ Sum.inr (i, x)`. -/
@[expose]
def coronaConeEmbedding (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i : V₁) :
    (completeGraph Unit).join H ↪g G.corona H where
  toFun
    | .inl _ => .inl i
    | .inr x => .inr (i, x)
  inj' := by
    rintro (⟨⟩ | x) (⟨⟩ | y) h
    · rfl
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj h)).2
  map_rel_iff' {x y} := by
    rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y <;> simp [Function.Embedding.coeFn_mk]

/-- Definitional unfolding of `Papers.arxiv_2512_17258.coronaConeEmbedding`. -/
theorem coronaConeEmbedding_def (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i : V₁)
    (x : Unit ⊕ V₂) :
    coronaConeEmbedding G H i x = match x with
      | .inl _ => .inl i
      | .inr y => .inr (i, y) := rfl

@[simp, grind =]
theorem coronaConeEmbedding_apply_inl (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i : V₁)
    (u : Unit) :
    coronaConeEmbedding G H i (Sum.inl u) = Sum.inl i := rfl

@[simp, grind =]
theorem coronaConeEmbedding_apply_inr (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i : V₁)
    (x : V₂) :
    coronaConeEmbedding G H i (Sum.inr x) = Sum.inr (i, x) := rfl

/-- At every base vertex `i : V₁`, `coronaConeEmbedding G H i` is an isometric embedding of
`(completeGraph Unit).join H` into `G.corona H`. -/
theorem dist_coronaConeEmbedding (G : SimpleGraph V₁) (H : SimpleGraph V₂) (i : V₁)
    (x y : Unit ⊕ V₂) :
    (G.corona H).dist (coronaConeEmbedding G H i x) (coronaConeEmbedding G H i y) =
      ((completeGraph Unit).join H).dist x y := by
  rcases x with ⟨⟩ | x <;> rcases y with ⟨⟩ | y
  · simp
  · simp [coronaConeEmbedding_apply_inl, coronaConeEmbedding_apply_inr]
  · simp [coronaConeEmbedding_apply_inl, coronaConeEmbedding_apply_inr]
  · simp

/-- Explicit induced graph embedding `pathGraph 4 ↪g G.corona H` associated with an edge
`hij : G.Adj i j` of `G` and a fiber vertex `w : V₂`, traversing
`Sum.inr (i, w) — Sum.inl i — Sum.inl j — Sum.inr (j, w)`. -/
@[expose]
def coronaPathFourEmbedding {G : SimpleGraph V₁} (H : SimpleGraph V₂) {i j : V₁}
    (hij : G.Adj i j) (w : V₂) : pathGraph 4 ↪g G.corona H where
  toFun
    | 0 => .inr (i, w)
    | 1 => .inl i
    | 2 => .inl j
    | 3 => .inr (j, w)
  inj' := by
    intro a b h
    have hne : i ≠ j := hij.ne
    fin_cases a <;> fin_cases b <;> simp_all
  map_rel_iff' {a b} := by
    have hne : i ≠ j := hij.ne
    have hji : j ≠ i := hij.ne.symm
    have hsymm : G.Adj j i := hij.symm
    fin_cases a <;> fin_cases b <;> simp_all [Function.Embedding.coeFn_mk, pathGraph_adj]

/-- Definitional unfolding of `Papers.arxiv_2512_17258.coronaPathFourEmbedding`. -/
theorem coronaPathFourEmbedding_def {G : SimpleGraph V₁} (H : SimpleGraph V₂) {i j : V₁}
    (hij : G.Adj i j) (w : V₂) (a : Fin 4) :
    coronaPathFourEmbedding H hij w a = match a with
      | 0 => .inr (i, w)
      | 1 => .inl i
      | 2 => .inl j
      | 3 => .inr (j, w) := rfl

@[simp, grind =]
theorem coronaPathFourEmbedding_zero {G : SimpleGraph V₁} (H : SimpleGraph V₂) {i j : V₁}
    (hij : G.Adj i j) (w : V₂) :
    coronaPathFourEmbedding H hij w 0 = Sum.inr (i, w) := rfl

@[simp, grind =]
theorem coronaPathFourEmbedding_one {G : SimpleGraph V₁} (H : SimpleGraph V₂) {i j : V₁}
    (hij : G.Adj i j) (w : V₂) :
    coronaPathFourEmbedding H hij w 1 = Sum.inl i := rfl

@[simp, grind =]
theorem coronaPathFourEmbedding_two {G : SimpleGraph V₁} (H : SimpleGraph V₂) {i j : V₁}
    (hij : G.Adj i j) (w : V₂) :
    coronaPathFourEmbedding H hij w 2 = Sum.inl j := rfl

@[simp, grind =]
theorem coronaPathFourEmbedding_three {G : SimpleGraph V₁} (H : SimpleGraph V₂) {i j : V₁}
    (hij : G.Adj i j) (w : V₂) :
    coronaPathFourEmbedding H hij w 3 = Sum.inr (j, w) := rfl

private lemma dist_pathGraph_four_zero_two : (pathGraph 4).dist 0 2 = 2 := by
  have hed : (pathGraph 4).edist 0 2 = 2 := by
    rw [edist_eq_two_iff]
    exact ⟨by decide, by decide, ⟨1, by rw [mem_commonNeighbors]; decide⟩⟩
  exact dist_eq_of_edist_eq_natCast hed

private lemma dist_pathGraph_four_one_three : (pathGraph 4).dist 1 3 = 2 := by
  have hed : (pathGraph 4).edist 1 3 = 2 := by
    rw [edist_eq_two_iff]
    exact ⟨by decide, by decide, ⟨2, by rw [mem_commonNeighbors]; decide⟩⟩
  exact dist_eq_of_edist_eq_natCast hed

private lemma dist_pathGraph_four_zero_three : (pathGraph 4).dist 0 3 = 3 := by
  have hle : (pathGraph 4).edist 0 3 ≤ 3 := by
    let p : (pathGraph 4).Walk 0 3 :=
      Walk.cons (by decide : (pathGraph 4).Adj 0 1)
        (Walk.cons (by decide : (pathGraph 4).Adj 1 2)
          (Walk.cons (by decide : (pathGraph 4).Adj 2 3) .nil))
    exact p.edist_le
  have hgt : 2 < (pathGraph 4).edist 0 3 := by
    rw [two_lt_edist_iff]
    refine ⟨by decide, by decide, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
    rw [mem_commonNeighbors] at hx
    fin_cases x <;> revert hx <;> decide
  have hge : (3 : ℕ∞) ≤ (pathGraph 4).edist 0 3 := Order.add_one_le_of_lt hgt
  have hed : (pathGraph 4).edist 0 3 = 3 := le_antisymm hle hge
  exact dist_eq_of_edist_eq_natCast hed

/-- For every edge `hij : G.Adj i j` and fiber vertex `w : V₂`, `coronaPathFourEmbedding H hij w`
is an isometric embedding of `pathGraph 4` into `G.corona H`. -/
theorem dist_coronaPathFourEmbedding {G : SimpleGraph V₁} (H : SimpleGraph V₂) {i j : V₁}
    (hij : G.Adj i j) (w : V₂) (a b : Fin 4) :
    (G.corona H).dist (coronaPathFourEmbedding H hij w a)
        (coronaPathFourEmbedding H hij w b) =
      (pathGraph 4).dist a b := by
  have hdist : G.dist i j = 1 := dist_eq_one_iff_adj.mpr hij
  have hdist' : G.dist j i = 1 := dist_eq_one_iff_adj.mpr hij.symm
  have hr : G.Reachable i j := hij.reachable
  have hr' : G.Reachable j i := hij.symm.reachable
  have hne : i ≠ j := hij.ne
  have hji : j ≠ i := hij.ne.symm
  have hp01 : (pathGraph 4).dist 0 1 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have hp10 : (pathGraph 4).dist 1 0 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have hp12 : (pathGraph 4).dist 1 2 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have hp21 : (pathGraph 4).dist 2 1 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have hp23 : (pathGraph 4).dist 2 3 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have hp32 : (pathGraph 4).dist 3 2 = 1 := dist_eq_one_iff_adj.mpr (by decide)
  have hp20 : (pathGraph 4).dist 2 0 = 2 := by rw [dist_comm, dist_pathGraph_four_zero_two]
  have hp31 : (pathGraph 4).dist 3 1 = 2 := by rw [dist_comm, dist_pathGraph_four_one_three]
  have hp30 : (pathGraph 4).dist 3 0 = 3 := by rw [dist_comm, dist_pathGraph_four_zero_three]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      coronaPathFourEmbedding_zero, coronaPathFourEmbedding_one,
      coronaPathFourEmbedding_two, coronaPathFourEmbedding_three,
      dist_self, dist_corona_inl_inl,
      reachable_dist_corona_inr_inl H Reachable.rfl,
      reachable_dist_corona_inl_inr H Reachable.rfl,
      reachable_dist_corona_inr_inl H hr,
      reachable_dist_corona_inl_inr H hr,
      reachable_dist_corona_inr_inl H hr',
      reachable_dist_corona_inl_inr H hr',
      reachable_dist_corona_inr_inr_of_ne H hr hne,
      reachable_dist_corona_inr_inr_of_ne H hr' hji,
      hdist, hdist', hp01, hp10, hp12, hp21, hp23, hp32,
      dist_pathGraph_four_zero_two, dist_pathGraph_four_one_three, dist_pathGraph_four_zero_three,
      hp20, hp31, hp30]

/-- Whenever `G` is connected on a nontrivial vertex type `V₁` and `V₂` is nonempty, `G.corona H`
contains an isometric induced copy `pathGraph 4 ↪g G.corona H`. -/
theorem exists_isometric_pathGraph_four_embedding_corona [Nontrivial V₁] [Nonempty V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) :
    ∃ e : pathGraph 4 ↪g G.corona H,
      ∀ a b : Fin 4, (G.corona H).dist (e a) (e b) = (pathGraph 4).dist a b := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V₁
  obtain ⟨w⟩ := ‹Nonempty V₂›
  obtain ⟨p⟩ := hG.preconnected u v
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ =>
    exact ⟨coronaPathFourEmbedding H hadj w, dist_coronaPathFourEmbedding H hadj w⟩

/-- Whenever `G` is connected on a nontrivial vertex type `V₁` and `V₂` is nonempty, there exists
an injective vertex embedding `Fin 4 ↪ V₁ ⊕ (V₁ × V₂)` preserving all pairwise distances from
`pathGraph 4` into `G.corona H`. -/
theorem exists_isometric_fin_four_embedding_corona [Nontrivial V₁] [Nonempty V₂]
    {G : SimpleGraph V₁} (H : SimpleGraph V₂) (hG : G.Connected) :
    ∃ e : Fin 4 ↪ V₁ ⊕ (V₁ × V₂),
      ∀ a b : Fin 4, (G.corona H).dist (e a) (e b) = (pathGraph 4).dist a b := by
  obtain ⟨e, he⟩ := exists_isometric_pathGraph_four_embedding_corona H hG
  exact ⟨e.toEmbedding, he⟩

/-- Concrete non-degenerate intended-domain witness on `(pathGraph 3).corona (pathGraph 2)`
(non-complete connected base with `3 ≥ 2` vertices and nontrivial fiber with an edge):
connectedness, exact distance `4` between opposite-end fiber vertices, Kronecker decomposition,
and isometric `pathGraph 4` embedding all hold jointly. -/
theorem corona_pathGraph_three_two_witness :
    ((pathGraph 3).corona (pathGraph 2)).Connected ∧
      ((pathGraph 3).corona (pathGraph 2)).dist (Sum.inr (0, 0)) (Sum.inr (2, 1)) = 4 ∧
      (∃ e : pathGraph 4 ↪g (pathGraph 3).corona (pathGraph 2),
        ∀ a b : Fin 4,
          ((pathGraph 3).corona (pathGraph 2)).dist (e a) (e b) = (pathGraph 4).dist a b) := by
  have hG : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  have hd02 : (pathGraph 3).dist 0 2 = 2 := by
    have hed : (pathGraph 3).edist 0 2 = 2 := by
      rw [edist_eq_two_iff]
      exact ⟨by decide, by decide, ⟨1, by rw [mem_commonNeighbors]; decide⟩⟩
    exact dist_eq_of_edist_eq_natCast hed
  refine ⟨hG.corona (pathGraph 2), ?_,
    exists_isometric_pathGraph_four_embedding_corona (pathGraph 2) hG⟩
  rw [dist_corona_inr_inr_of_ne (pathGraph 2) hG (by decide), hd02]

end IsometricEmbeddings

end Papers.arxiv_2512_17258
