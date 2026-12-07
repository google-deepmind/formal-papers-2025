module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrienne M. Propp, Jonas A. Actor, Elise
   Walker, Houman Owhadi, Nathaniel Trask, Daniel M. Tartakovsky, "Discovery of Probabilistic
   Dirichlet-to-Neumann Maps on Graphs", arXiv:2506.02337 (v2),
   https://arxiv.org/abs/2506.02337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Exterior Calculus on Directed Graphs

This module formalizes the discrete exterior calculus (DEC) operators on oriented graphs and the
observed/unobserved vertex-edge decomposition used to formulate conservation constraints in
Propp et al., *Discovery of Probabilistic Dirichlet-to-Neumann Maps on Graphs*
(`arXiv:2506.02337v2`).

## Main declarations

- `DirectedGraph`: finite directed graph `G = (V, E)` with source and target endpoint maps.
- `DirectedGraph.incidenceMatrix`: edge-by-vertex incidence matrix `D₀ ∈ ℝ^{E × V}`.
- `DirectedGraph.graphGrad`: discrete graph gradient `δ₀ : (V → ℝ) →ₗ[ℝ] (E → ℝ)`.
- `DirectedGraph.graphDiv`: discrete graph divergence `δ₀ᵀ : (E → ℝ) →ₗ[ℝ] (V → ℝ)`.
- `DirectedGraph.graphGrad_eq_incidenceMatrix_mulVec` and
  `DirectedGraph.graphDiv_eq_neg_transpose_mulVec`: matrix representations of `δ₀` and `δ₀ᵀ`.
- `DirectedGraph.sum_graphGrad_mul_eq_neg_sum_mul_graphDiv`: discrete adjointness between `δ₀`
  and `δ₀ᵀ`.
- `GraphPartition`: decomposition of vertices and edges into observed (`obs`) and unobserved
  (`un`) subsets together with the interior linear conservation equation `D₀ᵀ * F_un = b`.

## Source correspondence

- `DEC.tex:10-20` (Definition 1, incidence matrix): `DirectedGraph.incidenceMatrix`.
- `DEC.tex:23-28` (Definition 2, graph gradient operator): `DirectedGraph.graphGrad`.
- `DEC.tex:32-37` (Definition 3, graph divergence operator): `DirectedGraph.graphDiv`.
- `computation.tex:2-36` and `appendix.tex:91-98` (graph setup and block incidence matrix):
  `GraphPartition`, `GraphPartition.blockIncidenceMatrix`, and
  `GraphPartition.interiorDivergenceFree_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02337

open scoped Matrix

/-- A finite directed graph `G = (V, E)` where each oriented edge `e : E` has a source vertex
`src e : V` and a target vertex `dst e : V`. -/
@[ext]
structure DirectedGraph (V E : Type*) where
  /-- Source vertex of an oriented edge. -/
  src : E → V
  /-- Target vertex of an oriented edge. -/
  dst : E → V

namespace DirectedGraph

variable {V E : Type*}

/-- A directed graph is loop-free when no edge has identical source and target vertices. -/
def IsLoopFree (G : DirectedGraph V E) : Prop :=
  ∀ e : E, G.src e ≠ G.dst e

/-- **Definition 1 (`DEC.tex:10-20`)**: The edge-by-vertex incidence matrix `D₀ ∈ ℝ^{E × V}` of a
directed graph `G = (V, E)`. For loop-free edges `e = (v_a, v_b)`, `(D₀)_{e, v}` equals `-1` at
`v = v_a`, `1` at `v = v_b`, and `0` otherwise. -/
def incidenceMatrix [DecidableEq V] (G : DirectedGraph V E) : Matrix E V ℝ :=
  Matrix.of fun e v ↦ (if v = G.dst e then (1 : ℝ) else 0) - (if v = G.src e then 1 else 0)

theorem incidenceMatrix_def [DecidableEq V] (G : DirectedGraph V E) :
    G.incidenceMatrix =
      Matrix.of fun e v ↦
        (if v = G.dst e then (1 : ℝ) else 0) - (if v = G.src e then 1 else 0) := by
  rfl

@[simp]
theorem incidenceMatrix_apply [DecidableEq V] (G : DirectedGraph V E) (e : E) (v : V) :
    G.incidenceMatrix e v =
      (if v = G.dst e then (1 : ℝ) else 0) - (if v = G.src e then 1 else 0) := by
  rfl

/-- At the source vertex of a non-loop edge `e`, `(D₀)_{e, src e} = -1`. -/
theorem incidenceMatrix_apply_src [DecidableEq V] {G : DirectedGraph V E}
    (hG : G.IsLoopFree) (e : E) :
    G.incidenceMatrix e (G.src e) = -1 := by
  simp [hG e]

/-- At the target vertex of a non-loop edge `e`, `(D₀)_{e, dst e} = 1`. -/
theorem incidenceMatrix_apply_dst [DecidableEq V] {G : DirectedGraph V E}
    (hG : G.IsLoopFree) (e : E) :
    G.incidenceMatrix e (G.dst e) = 1 := by
  simp [Ne.symm (hG e)]

/-- At any vertex incident to neither endpoint of edge `e`, `(D₀)_{e, v} = 0`. -/
theorem incidenceMatrix_apply_of_ne [DecidableEq V] (G : DirectedGraph V E) {e : E} {v : V}
    (hsrc : v ≠ G.src e) (hdst : v ≠ G.dst e) :
    G.incidenceMatrix e v = 0 := by
  simp [hsrc, hdst]

/-- **Definition 2 (`DEC.tex:23-28`)**: The discrete graph gradient operator `δ₀`, mapping
vertex-valued discrete 0-forms `u : V → ℝ` to edge-valued discrete 1-forms `δ₀ u : E → ℝ` via
`(δ₀ u) e = u (dst e) - u (src e)`. -/
def graphGrad (G : DirectedGraph V E) : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun u e := u (G.dst e) - u (G.src e)
  map_add' u w := by
    ext e
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    ext e
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem graphGrad_def (G : DirectedGraph V E) :
    ⇑G.graphGrad = fun u e ↦ u (G.dst e) - u (G.src e) := by
  rfl

@[simp]
theorem graphGrad_apply (G : DirectedGraph V E) (u : V → ℝ) (e : E) :
    G.graphGrad u e = u (G.dst e) - u (G.src e) := by
  rfl

/-- Matrix-vector representation `δ₀ u = D₀ *ᵥ u` of the graph gradient (`DEC.tex:21`). -/
theorem graphGrad_eq_incidenceMatrix_mulVec [Fintype V] [DecidableEq V]
    (G : DirectedGraph V E) (u : V → ℝ) :
    G.graphGrad u = G.incidenceMatrix *ᵥ u := by
  ext e
  simp only [graphGrad_apply, Matrix.mulVec, dotProduct, incidenceMatrix_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **Definition 3 (`DEC.tex:32-37`)**: The discrete graph divergence operator `δ₀ᵀ`, mapping
edge-valued discrete 1-forms `F : E → ℝ` to vertex-valued discrete 0-forms `δ₀ᵀ F : V → ℝ` via
`(δ₀ᵀ F) v = ∑_{src e = v} F e - ∑_{dst e = v} F e`. -/
def graphDiv [Fintype E] [DecidableEq V] (G : DirectedGraph V E) : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun F v :=
    (∑ e : E, if G.src e = v then F e else 0) - (∑ e : E, if G.dst e = v then F e else 0)
  map_add' F H := by
    ext v
    simp only [Pi.add_apply]
    have h1 : (∑ e : E, if G.src e = v then F e + H e else 0) =
        (∑ e : E, if G.src e = v then F e else 0) + (∑ e : E, if G.src e = v then H e else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    have h2 : (∑ e : E, if G.dst e = v then F e + H e else 0) =
        (∑ e : E, if G.dst e = v then F e else 0) + (∑ e : E, if G.dst e = v then H e else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    linarith
  map_smul' c F := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have h1 : (∑ e : E, if G.src e = v then c * F e else 0) =
        c * (∑ e : E, if G.src e = v then F e else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    have h2 : (∑ e : E, if G.dst e = v then c * F e else 0) =
        c * (∑ e : E, if G.dst e = v then F e else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> ring
    linarith

theorem graphDiv_def [Fintype E] [DecidableEq V] (G : DirectedGraph V E) :
    ⇑G.graphDiv = fun F v ↦
      (∑ e : E, if G.src e = v then F e else 0) - (∑ e : E, if G.dst e = v then F e else 0) := by
  rfl

@[simp]
theorem graphDiv_apply [Fintype E] [DecidableEq V] (G : DirectedGraph V E) (F : E → ℝ) (v : V) :
    G.graphDiv F v =
      (∑ e : E, if G.src e = v then F e else 0) - (∑ e : E, if G.dst e = v then F e else 0) := by
  rfl

/-- Matrix-vector relationship between the graph divergence `δ₀ᵀ` of Definition 3 (`DEC.tex:35`)
and the transpose of the edge-vertex incidence matrix `D₀` of Definition 1 (`DEC.tex:13`):
`δ₀ᵀ F = -(D₀ᵀ *ᵥ F)`. -/
theorem graphDiv_eq_neg_transpose_mulVec [Fintype E] [DecidableEq V]
    (G : DirectedGraph V E) (F : E → ℝ) :
    G.graphDiv F = -(G.incidenceMatrixᵀ *ᵥ F) := by
  ext v
  simp only [graphDiv_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    incidenceMatrix_apply, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  have hsrc : (∑ e : E, if G.src e = v then F e else 0) =
      ∑ e : E, if v = G.src e then F e else 0 :=
    Finset.sum_congr rfl fun e _ ↦ by simp only [eq_comm]
  have hdst : (∑ e : E, if G.dst e = v then F e else 0) =
      ∑ e : E, if v = G.dst e then F e else 0 :=
    Finset.sum_congr rfl fun e _ ↦ by simp only [eq_comm]
  linarith

/-- A 1-form `F` is divergence-free (`δ₀ᵀ F = 0`) if and only if `D₀ᵀ *ᵥ F = 0`. -/
theorem graphDiv_eq_zero_iff_transpose_mulVec_eq_zero [Fintype E] [DecidableEq V]
    (G : DirectedGraph V E) (F : E → ℝ) :
    G.graphDiv F = 0 ↔ G.incidenceMatrixᵀ *ᵥ F = 0 := by
  rw [graphDiv_eq_neg_transpose_mulVec, neg_eq_zero]

/-- Discrete integration by parts (adjoint pairing between `δ₀` and `δ₀ᵀ`):
`∑_{e} (δ₀ u)_e F_e = - ∑_{v} u_v (δ₀ᵀ F)_v`. -/
theorem sum_graphGrad_mul_eq_neg_sum_mul_graphDiv [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedGraph V E) (u : V → ℝ) (F : E → ℝ) :
    ∑ e : E, G.graphGrad u e * F e = -∑ v : V, u v * G.graphDiv F v := by
  have h1 : (∑ v : V, u v * ∑ e : E, if G.src e = v then F e else 0) =
      ∑ e : E, u (G.src e) * F e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have : (∑ v : V, u v * if G.src e = v then F e else 0) =
        ∑ v : V, if v = G.src e then u v * F e else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v = G.src e
      · subst hv; simp
      · have hv' : G.src e ≠ v := Ne.symm hv
        simp [hv, hv']
    rw [this, Finset.sum_ite_eq']
    simp
  have h2 : (∑ v : V, u v * ∑ e : E, if G.dst e = v then F e else 0) =
      ∑ e : E, u (G.dst e) * F e := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have : (∑ v : V, u v * if G.dst e = v then F e else 0) =
        ∑ v : V, if v = G.dst e then u v * F e else 0 := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v = G.dst e
      · subst hv; simp
      · have hv' : G.dst e ≠ v := Ne.symm hv
        simp [hv, hv']
    rw [this, Finset.sum_ite_eq']
    simp
  simp only [graphGrad_apply, graphDiv_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  linarith

end DirectedGraph

/-- **Graph partition (`computation.tex:3-21`, `appendix.tex:93-98`)**: Partition of vertices into
observed (`V_obs`) and unobserved (`V_un`) sets, and of edges into observed (`E_obs`) and
unobserved (`E_un`) sets, on a directed graph with vertex set `V_obs ⊕ V_un` and edge set
`E_obs ⊕ E_un`. -/
abbrev GraphPartition (V_obs V_un E_obs E_un : Type*) :=
  DirectedGraph (V_obs ⊕ V_un) (E_obs ⊕ E_un)

namespace GraphPartition

variable {V_obs V_un E_obs E_un : Type*}

/-- Top-left `(E_obs × V_obs)` block of the incidence matrix `δ₀` (`appendix.tex:95`). -/
def obsObsIncidenceBlock [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) : Matrix E_obs V_obs ℝ :=
  G.incidenceMatrix.submatrix Sum.inl Sum.inl

/-- Top-right `(E_obs × V_un)` block `δ_{0, E_obs, V_un}` of `δ₀` (`appendix.tex:95`). -/
def obsUnobsIncidenceBlock [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) : Matrix E_obs V_un ℝ :=
  G.incidenceMatrix.submatrix Sum.inl Sum.inr

/-- Bottom-left `(E_un × V_obs)` block `δ_{0, E_un, V_obs}` of `δ₀` (`appendix.tex:96`). -/
def unobsObsIncidenceBlock [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) : Matrix E_un V_obs ℝ :=
  G.incidenceMatrix.submatrix Sum.inr Sum.inl

/-- Bottom-right `(E_un × V_un)` block `D₀ = δ_{0, E_un, V_un}` of `δ₀` (`computation.tex:60`,
`appendix.tex:96`). -/
def interiorIncidenceBlock [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) : Matrix E_un V_un ℝ :=
  G.incidenceMatrix.submatrix Sum.inr Sum.inr

@[simp]
theorem interiorIncidenceBlock_apply [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) (e : E_un) (v : V_un) :
    G.interiorIncidenceBlock e v = G.incidenceMatrix (Sum.inr e) (Sum.inr v) := by
  rfl

@[simp]
theorem obsUnobsIncidenceBlock_apply [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) (e : E_obs) (v : V_un) :
    G.obsUnobsIncidenceBlock e v = G.incidenceMatrix (Sum.inl e) (Sum.inr v) := by
  rfl

/-- Block decomposition of the full incidence matrix `δ₀` into observed/unobserved blocks
(`appendix.tex:94-97`). -/
theorem incidenceMatrix_eq_fromBlocks [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) :
    G.incidenceMatrix =
      Matrix.fromBlocks G.obsObsIncidenceBlock G.obsUnobsIncidenceBlock
        G.unobsObsIncidenceBlock G.interiorIncidenceBlock := by
  ext i j
  cases i <;> cases j <;> rfl

/-- Right-hand side matrix `b = - δ_{0, E_obs, V_un}ᵀ * F_obs ∈ ℝ^{V_un × N_data}` enforcing flow
conservation at all unobserved vertices (`computation.tex:62`). -/
def interiorFlowRhs [Fintype E_obs] [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) {N_data : Type*}
    (F_obs : Matrix E_obs N_data ℝ) : Matrix V_un N_data ℝ :=
  -(G.obsUnobsIncidenceBlockᵀ * F_obs)

theorem interiorFlowRhs_def [Fintype E_obs] [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) {N_data : Type*}
    (F_obs : Matrix E_obs N_data ℝ) :
    G.interiorFlowRhs F_obs = -(G.obsUnobsIncidenceBlockᵀ * F_obs) := by
  rfl

/-- Conservation of flow at every unobserved vertex `v ∈ V_un` across all `N_data` samples
(`(δ₀ᵀ F)_{V_un} = 0`) is equivalent to the linear system `D₀ᵀ * F_un = b`
(`computation.tex:34, 60-62`). -/
theorem interiorDivergenceFree_iff [Fintype E_obs] [Fintype E_un]
    [DecidableEq V_obs] [DecidableEq V_un]
    (G : GraphPartition V_obs V_un E_obs E_un) {N_data : Type*}
    (F_obs : Matrix E_obs N_data ℝ) (F_un : Matrix E_un N_data ℝ) :
    (∀ (v : V_un) (s : N_data),
      G.graphDiv (fun e ↦ Sum.elim F_obs F_un e s) (Sum.inr v) = 0) ↔
    G.interiorIncidenceBlockᵀ * F_un = G.interiorFlowRhs F_obs := by
  constructor
  · intro h
    ext v s
    have hv := h v s
    rw [DirectedGraph.graphDiv_eq_neg_transpose_mulVec, Pi.neg_apply, neg_eq_zero] at hv
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      Sum.elim] at hv
    simp only [interiorFlowRhs, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      interiorIncidenceBlock_apply, obsUnobsIncidenceBlock_apply]
    linarith
  · intro h v s
    have hv := congr_fun (congr_fun h v) s
    rw [DirectedGraph.graphDiv_eq_neg_transpose_mulVec, Pi.neg_apply, neg_eq_zero]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
      Sum.elim]
    simp only [interiorFlowRhs, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
      interiorIncidenceBlock_apply, obsUnobsIncidenceBlock_apply] at hv
    linarith

end GraphPartition

end Papers.arxiv_2506_02337
