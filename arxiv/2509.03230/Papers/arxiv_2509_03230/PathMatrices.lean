module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel, "Network
   connectivity analysis via shortest paths", arXiv:2509.03230 (v2),
   https://arxiv.org/abs/2509.03230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.NumericalAnalysis.LinearAlgebra.ExpTail

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# $K$-Path Length and $K$-Path Counter Matrices

This module formalizes Sections 1–2 of
Silvia Noschese and Lothar Reichel, *"Network connectivity analysis via shortest paths"*
(`arXiv:2509.03230v2`), on finite directed graphs (`Digraph V`) using canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers:

1. **Adjacency matrices, irreducibility, walk counts, communicability, and shortest paths**:
   directed walk counts `walkCount D k i j = #(D.finsetWalkLength k i j)` bridged to
   `(D.adjMatrix ℕ) ^ k` and `(D.adjMatrix ℝ) ^ k`, out- and in-degree row/column sums, strong
   connectivity vs. irreducibility of `D.adjMatrix ℝ`
   (`isStronglyConnected_iff_isIrreducible_adjMatrix`,
   `isStronglyConnected_iff_exists_pow_adjMatrix_pos`), the modified matrix exponential
   `\label{matfun}` / `\label{expcom}` via `NormedSpace.expTail 1`, and shortest directed walks
   (`IsShortestWalk`).
2. **$K$-path length matrix $L^{(K)}$ and $K$-path counter matrix $C^{(K)}$**:
   `kPathLength` / `kPathLengthMatrix` ($L^{(K)}$), `pathLengthMatrix` ($L = L^{(n-1)}$),
   `kPathCounter` / `kPathCounterMatrix` ($C^{(K)}$), `pathCounterMatrix` ($C = C^{(n-1)}$),
   and diameter characterizations `\label{d_G}` (`ediam_eq_sup_pathLength`,
   `graphDiameter_eq_sup_pathLength`, `graphDiameter_eq_univ_sup_pathLength`).
3. **First-nonzero power, monotonicity, triangle inequality, and weighted remark**:
   Propositions `\label{fnnz}`, and `\label{fnnz5}` (with a
   `Fin 3` triangle counterexample for $1 \le K < n - 1$), plus Remark `\label{rmk_1}`
   (`walkWeight`, `kWeightedPathLength`, `weightedDigraph_shortPath_nonmono`).

## Source correspondence

- `paperR5_after_galley_proof.tex` (`arXiv:2509.03230v2`):
  `\label{s1}` (lines 95–170), `\label{d_G}` (lines 215–230), `\label{fnnz}` (lines 275–295),
  `\label{fnnz2}` (lines 297–305), `\label{fnnz3}` (lines 309–324), `\label{fnnz5}`
  (lines 329–338), and `\label{rmk_1}` (lines 400–408).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation
open scoped Matrix

namespace Papers.arxiv_2509_03230

/-! ### Walk Counts, Degrees, Modified Matrix Exponential, and Shortest Paths -/

section ShortestWalks

variable {V : Type*}

/-- A directed walk `p` from `i` to `j` is a shortest walk if its length equals `D.edist i j`. -/
def IsShortestWalk (D : Digraph V) {i j : V} (p : TauCeti.ArrowWalk D.AdjHom i j) : Prop :=
  (p.length : ℕ∞) = D.edist i j

/-- Every shortest walk is a simple directed path (`TauCeti.ArrowWalk.IsPath`). -/
theorem IsShortestWalk.isPath {D : Digraph V} {i j : V} {p : TauCeti.ArrowWalk D.AdjHom i j}
    (hp : IsShortestWalk D p) : p.IsPath := by
  by_contra hnot
  obtain ⟨q, hqpath, hvsub⟩ := p.exists_isPath_vertices_subset
  have hqnodup : q.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def q).mp hqpath
  have hsubp : List.Subperm q.vertices p.vertices := hqnodup.subperm hvsub
  have hlt_vlen : q.vertices.length < p.vertices.length := by
    refine lt_of_le_of_ne hsubp.length_le fun heq ↦ hnot ?_
    rw [TauCeti.ArrowWalk.isPath_def]
    obtain ⟨l, hlperm, hlsub⟩ := hsubp
    have hleq : l = p.vertices := hlsub.eq_of_length (hlperm.length_eq.trans heq)
    exact hqnodup.perm (hleq ▸ hlperm.symm)
  have hqlen : q.vertices.length = q.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ i j q
  have hplen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ i j p
  have hlt : (q.length : ℕ∞) < (p.length : ℕ∞) := Nat.cast_lt.mpr (by omega)
  rw [hp] at hlt
  exact not_lt_of_ge (D.edist_le_length q) hlt

/-- The support digraph of `D.adjMatrix ℝ` equals `D`. -/
theorem supportDigraph_adjMatrix_eq (D : Digraph V) :
    (D.adjMatrix ℝ).supportDigraph = D := by
  ext i j; classical
  rw [Matrix.supportDigraph_adj, D.adjMatrix_apply]
  split_ifs with h <;> simp [h]

/-- A nontrivial digraph `D` is strongly connected iff `D.adjMatrix ℝ` is irreducible
(Section 1, lines 109–112). -/
theorem isStronglyConnected_iff_isIrreducible_adjMatrix [Nontrivial V] (D : Digraph V) :
    D.IsStronglyConnected ↔ (D.adjMatrix ℝ).IsIrreducible := by
  classical
  have hnonneg : ∀ i j : V, 0 ≤ D.adjMatrix ℝ i j := fun i j ↦ by
    rw [D.adjMatrix_apply]
    split_ifs <;> norm_num
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hnonneg,
    supportDigraph_adjMatrix_eq]

end ShortestWalks

section WalkCountsAndShortestPaths

variable {V : Type*} [Fintype V]

/-- Number of directed walks of length `k` from `i` to `j` in `D`. -/
noncomputable def walkCount (D : Digraph V) (k : ℕ) (i j : V) : ℕ :=
  #(D.finsetWalkLength k i j)

/-- Definitional unfolding of `walkCount`. -/
lemma walkCount_def (D : Digraph V) (k : ℕ) (i j : V) :
    walkCount D k i j = #(D.finsetWalkLength k i j) :=
  rfl

/-- `walkCount D k i j` equals the `(i, j)` entry of `(D.adjMatrix ℕ) ^ k`. -/
theorem walkCount_eq_adjMatrix_pow_nat [DecidableEq V] (D : Digraph V) (k : ℕ) (i j : V) :
    walkCount D k i j = (D.adjMatrix ℕ ^ k) i j := by
  rw [walkCount_def, D.adjMatrix_pow_apply_eq_card_finsetWalkLength ℕ k i j, Nat.cast_id]

/-- Over `ℝ`, `(walkCount D k i j : ℝ)` equals the `(i, j)` entry of `(D.adjMatrix ℝ) ^ k`. -/
theorem walkCount_cast_eq_adjMatrix_pow_real [DecidableEq V] (D : Digraph V) (k : ℕ) (i j : V) :
    (walkCount D k i j : ℝ) = (D.adjMatrix ℝ ^ k) i j := by
  rw [walkCount_def, D.adjMatrix_pow_apply_eq_card_finsetWalkLength ℝ k i j]

/-- For `k = 1`, `walkCount D 1 i j` equals `1` if `D.Adj i j` and `0` otherwise. -/
theorem walkCount_one (D : Digraph V) [DecidableRel D.Adj] (i j : V) :
    walkCount D 1 i j = if D.Adj i j then 1 else 0 := by
  classical
  rw [walkCount_eq_adjMatrix_pow_nat D 1 i j, pow_one, D.adjMatrix_apply]

/-- Out-degree of `i` cast to `ℝ` equals the `i`-th row sum of `D.adjMatrix ℝ`. -/
theorem outDegree_cast_eq_sum_adjMatrix (D : Digraph V) (i : V) :
    (D.outDegree i : ℝ) = ∑ k : V, D.adjMatrix ℝ i k := by
  classical
  rw [D.outDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [D.adjMatrix_apply ℝ i k]; split_ifs <;> simp

/-- In-degree of `i` cast to `ℝ` equals the `i`-th column sum of `D.adjMatrix ℝ`. -/
theorem inDegree_cast_eq_sum_adjMatrix (D : Digraph V) (i : V) :
    (D.inDegree i : ℝ) = ∑ k : V, D.adjMatrix ℝ k i := by
  classical
  rw [D.inDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [D.adjMatrix_apply ℝ k i]; split_ifs <;> simp

/-- A finite digraph `D` is strongly connected iff every ordered pair `(i, j)` has some power
`k` with `((D.adjMatrix ℕ) ^ k) i j > 0`. -/
theorem isStronglyConnected_iff_exists_pow_adjMatrix_pos [DecidableEq V] (D : Digraph V) :
    D.IsStronglyConnected ↔ ∀ i j : V, ∃ k : ℕ, 0 < ((D.adjMatrix ℕ) ^ k) i j := by
  have hsupp : (D.adjMatrix ℕ).supportDigraph = D := by
    ext i j; classical
    rw [Matrix.supportDigraph_adj, D.adjMatrix_apply]
    split_ifs with h <;> simp [h]
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]
  refine forall₂_congr fun i j ↦ ?_
  calc Relation.ReflTransGen D.Adj i j
      ↔ Relation.ReflTransGen (D.adjMatrix ℕ).supportDigraph.Adj i j := by rw [hsupp]
    _ ↔ ∃ k : ℕ, 0 < ((D.adjMatrix ℕ) ^ k) i j :=
        Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos (fun _ _ ↦ Nat.zero_le _) i j

section ModifiedExp

open scoped Matrix.Norms.Frobenius

/-- Modified matrix exponential $\exp_0(A) = \exp(A) - I = \sum_{k=1}^{\infty} \frac{1}{k!}
A^k$, defined via `NormedSpace.expTail 1`. -/
noncomputable def modifiedMatrixExp [DecidableEq V] (A : Matrix V V ℝ) : Matrix V V ℝ :=
  NormedSpace.expTail 1 A

/-- $\exp_0(A) = \exp(A) - I$. -/
theorem modifiedMatrixExp_eq_exp_sub_one [DecidableEq V] (A : Matrix V V ℝ) :
    modifiedMatrixExp A = NormedSpace.exp A - 1 := by
  rw [modifiedMatrixExp, NormedSpace.expTail_eq_sub_sum ℝ 1 A, Finset.sum_range_one]
  simp

private lemma hasSum_modifiedMatrixExp_entry [DecidableEq V] (A : Matrix V V ℝ) (i j : V) :
    HasSum (fun k : ℕ ↦ ((A ^ (k + 1)) i j) / ((k + 1).factorial : ℝ))
      (modifiedMatrixExp A i j) := by
  let evalLM : Matrix V V ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hentry := (NormedSpace.matrix_hasSum_expTail 1 A).map evalLM
    (LinearMap.continuous_of_finiteDimensional evalLM)
  rw [modifiedMatrixExp]
  convert hentry using 1
  ext k
  change ((A ^ (k + 1)) i j) / ((k + 1).factorial : ℝ) =
    ((((k + 1).factorial : ℚ)⁻¹) • A ^ (k + 1)) i j
  rw [Matrix.smul_apply, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_comm]

/-- Entrywise series summability for `modifiedMatrixExp`. -/
theorem summable_modifiedMatrixExp_entry [DecidableEq V] (A : Matrix V V ℝ) (i j : V) :
    Summable fun k : ℕ ↦ ((A ^ (k + 1)) i j) / ((k + 1).factorial : ℝ) :=
  (hasSum_modifiedMatrixExp_entry A i j).summable

/-- Entrywise infinite-series formula for `modifiedMatrixExp`. -/
theorem modifiedMatrixExp_eq_tsum [DecidableEq V] (A : Matrix V V ℝ) (i j : V) :
    modifiedMatrixExp A i j = ∑' k : ℕ, ((A ^ (k + 1)) i j) / ((k + 1).factorial : ℝ) :=
  (hasSum_modifiedMatrixExp_entry A i j).tsum_eq.symm

/-- Entry `(i, j)` of the modified matrix exponential of `D.adjMatrix ℝ` gives communicability
(`i ≠ j`) and subgraph centrality (`i = j`) in `\eqref{expcom}`. -/
theorem modifiedMatrixExp_apply [DecidableEq V] (D : Digraph V) (i j : V) :
    modifiedMatrixExp (D.adjMatrix ℝ) i j =
      ∑' k : ℕ, (walkCount D (k + 1) i j : ℝ) / ((k + 1).factorial : ℝ) := by
  rw [modifiedMatrixExp_eq_tsum]
  exact tsum_congr fun k ↦ by rw [walkCount_cast_eq_adjMatrix_pow_real]

/-- Every entry of the modified matrix exponential of a digraph adjacency matrix is nonnegative. -/
theorem modifiedMatrixExp_nonneg [DecidableEq V] (D : Digraph V) (i j : V) :
    0 ≤ modifiedMatrixExp (D.adjMatrix ℝ) i j := by
  rw [modifiedMatrixExp_apply]
  exact tsum_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end ModifiedExp

/-- Any simple directed path on a finite vertex set `V` has length at most `|V| - 1`. -/
theorem length_le_card_sub_one_of_isPath {D : Digraph V} {i j : V}
    {p : TauCeti.ArrowWalk D.AdjHom i j} (hp : p.IsPath) :
    p.length ≤ Fintype.card V - 1 := by
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp
  have hlen : p.vertices.length ≤ Fintype.card V := hnodup.length_le_card
  have hvlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ i j p
  omega

/-- Every shortest walk in a finite digraph has length at most `|V| - 1`. -/
theorem IsShortestWalk.length_le_card_sub_one {D : Digraph V} {i j : V}
    {p : TauCeti.ArrowWalk D.AdjHom i j} (hp : IsShortestWalk D p) :
    p.length ≤ Fintype.card V - 1 :=
  length_le_card_sub_one_of_isPath hp.isPath

/-- Whenever `D.edist i j ≠ ⊤` in a finite digraph, `D.edist i j ≤ Fintype.card V - 1`. -/
theorem edist_le_card_sub_one_of_ne_top {D : Digraph V} {i j : V} (h : D.edist i j ≠ ⊤) :
    D.edist i j ≤ (Fintype.card V - 1 : ℕ) := by
  obtain ⟨p, hp⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top h
  exact hp ▸ Nat.cast_le.mpr (IsShortestWalk.length_le_card_sub_one hp)

/-- `walkCount D k i j > 0` iff there exists a walk of length `k` from `i` to `j`. -/
theorem walkCount_pos_iff_exists_arrowWalk (D : Digraph V) (k : ℕ) (i j : V) :
    0 < walkCount D k i j ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom i j, p.length = k := by
  rw [walkCount_def, Finset.card_pos]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, D.mem_finsetWalkLength_iff.mp hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p, D.mem_finsetWalkLength_iff.mpr hp⟩⟩

/-- If `(k : ℕ∞) < D.edist i j`, then `walkCount D k i j = 0`. -/
theorem walkCount_eq_zero_of_lt_edist (D : Digraph V) {k : ℕ} {i j : V}
    (hk : (k : ℕ∞) < D.edist i j) : walkCount D k i j = 0 := by
  by_contra hne
  obtain ⟨p, hp⟩ := (walkCount_pos_iff_exists_arrowWalk D k i j).mp (Nat.pos_of_ne_zero hne)
  exact not_lt_of_ge (D.edist_le_length p) (hp ▸ hk)

/-- When `D.edist i j = (q : ℕ∞)`, every walk of length `q` from `i` to `j` is a shortest walk
(and hence a simple path). -/
theorem walkCount_eq_card_shortestPaths [DecidableEq V] (D : Digraph V) {q : ℕ} {i j : V}
    (hq : D.edist i j = q) :
    walkCount D q i j = #(D.finsetWalkLength q i j |>.filter fun p ↦ p.vertices.Nodup) := by
  rw [walkCount_def]; congr 1; ext p
  simp only [Finset.mem_filter, D.mem_finsetWalkLength_iff, iff_self_and]
  intro hlen
  exact (TauCeti.ArrowWalk.isPath_def p).mp
    (IsShortestWalk.isPath (show IsShortestWalk D p by rw [IsShortestWalk, hlen, hq]))

end WalkCountsAndShortestPaths

/-! ### The $K$-Path Length Matrix $L^{(K)}$ and $K$-Path Counter Matrix $C^{(K)}$ -/

section KPathLengthCore

variable {V : Type*}

/-- Entry `(i, j)` of the $K$-path length matrix $L^{(K)}$ in `ℕ∞` (where `⊤` represents `∞`):
equals `D.edist i j` when a shortest path of length `≤ K` exists (in particular `0` on the
diagonal), and `⊤` otherwise. -/
noncomputable def kPathLength (D : Digraph V) (K : ℕ) (i j : V) : ℕ∞ :=
  if D.edist i j ≤ (K : ℕ∞) then D.edist i j else ⊤

/-- Definitional unfolding of `kPathLength`. -/
lemma kPathLength_def (D : Digraph V) (K : ℕ) (i j : V) :
    kPathLength D K i j = if D.edist i j ≤ (K : ℕ∞) then D.edist i j else ⊤ := rfl

/-- Diagonal entries of $L^{(K)}$ are `0`. -/
@[simp] theorem kPathLength_self (D : Digraph V) (K : ℕ) (i : V) :
    kPathLength D K i i = 0 := by simp [kPathLength_def]

/-- When `D.edist i j ≤ (K : ℕ∞)`, `kPathLength D K i j = D.edist i j`. -/
theorem kPathLength_of_le {D : Digraph V} {K : ℕ} {i j : V} (h : D.edist i j ≤ (K : ℕ∞)) :
    kPathLength D K i j = D.edist i j := by simp [kPathLength_def, h]

/-- When `(K : ℕ∞) < D.edist i j`, `kPathLength D K i j = ⊤`. -/
theorem kPathLength_of_gt {D : Digraph V} {K : ℕ} {i j : V} (h : (K : ℕ∞) < D.edist i j) :
    kPathLength D K i j = ⊤ := by simp [kPathLength_def, not_le_of_gt h]

/-- `kPathLength D K i j ≤ (K : ℕ∞)` holds iff `D.edist i j ≤ (K : ℕ∞)`. -/
theorem kPathLength_le_iff {D : Digraph V} {K : ℕ} {i j : V} :
    kPathLength D K i j ≤ (K : ℕ∞) ↔ D.edist i j ≤ (K : ℕ∞) := by
  rw [kPathLength_def]; split_ifs with h <;> simp [h]

/-- `kPathLength D K i j ≠ ⊤` holds iff `D.edist i j ≤ (K : ℕ∞)`. -/
theorem kPathLength_ne_top_iff {D : Digraph V} {K : ℕ} {i j : V} :
    kPathLength D K i j ≠ ⊤ ↔ D.edist i j ≤ (K : ℕ∞) := by
  rw [kPathLength_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ ne_top_of_le_ne_top (ENat.natCast_ne_top K) h⟩
  · simp [h]

/-- For `i ≠ j` and `1 ≤ K`, `kPathLength D K i j = 1` iff `D.Adj i j`. -/
theorem kPathLength_eq_one_iff {D : Digraph V} {K : ℕ} (hK : 1 ≤ K) {i j : V} (hne : i ≠ j) :
    kPathLength D K i j = 1 ↔ D.Adj i j := by
  constructor
  · intro h
    have hle : D.edist i j ≤ (K : ℕ∞) := kPathLength_ne_top_iff.mp (by rw [h]; simp)
    rw [kPathLength_of_le hle, D.edist_eq_one_iff] at h
    exact h.1
  · intro hadj
    have hed : D.edist i j = 1 := D.edist_eq_one_of_adj_of_ne hadj hne
    have hle : D.edist i j ≤ (K : ℕ∞) := by rw [hed]; exact_mod_cast hK
    rw [kPathLength_of_le hle, hed]

/-- General antitone property of `kPathLength` for `K₁ ≤ K₂`. -/
theorem kPathLength_anti (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i j : V) :
    kPathLength D K₂ i j ≤ kPathLength D K₁ i j := by
  by_cases h1 : D.edist i j ≤ (K₁ : ℕ∞)
  · simp [kPathLength_def, h1, le_trans h1 (Nat.cast_le.mpr hK)]
  · simp [kPathLength_def, h1]

/-- The $K$-path length matrix $L^{(K)} = [\ell^{(K)}_{ij}] \in (\mathbb{N}\infty)^{V \times V}$.
-/
noncomputable def kPathLengthMatrix (D : Digraph V) (K : ℕ) : Matrix V V ℕ∞ :=
  Matrix.of (kPathLength D K)

end KPathLengthCore

section KPathMatrices

variable {V : Type*} [Fintype V]

/-- Entry `(i, j)` of the full path length matrix $L = L^{(n-1)}$. -/
noncomputable def pathLength (D : Digraph V) (i j : V) : ℕ∞ :=
  kPathLength D (Fintype.card V - 1) i j

/-- The full path length matrix $L = L^{(n-1)}$. -/
noncomputable def pathLengthMatrix (D : Digraph V) : Matrix V V ℕ∞ :=
  kPathLengthMatrix D (Fintype.card V - 1)

/-- On any finite digraph, `pathLength D i j` equals `D.edist i j` for all `i, j : V`. -/
@[simp] theorem pathLength_eq_edist (D : Digraph V) (i j : V) :
    pathLength D i j = D.edist i j := by
  rw [pathLength, kPathLength_def]
  split_ifs with h
  · rfl
  · by_cases htop : D.edist i j = ⊤
    · exact htop.symm
    · exact absurd (edist_le_card_sub_one_of_ne_top htop) h

/-- Entry `(i, j)` of the $K$-path counter matrix $C^{(K)}$: counts the shortest paths from `i`
to `j` of length at most `K` (`1` on the diagonal, `0` when no path of length `≤ K` exists). -/
noncomputable def kPathCounter (D : Digraph V) (K : ℕ) (i j : V) : ℕ :=
  if D.edist i j ≤ (K : ℕ∞) then walkCount D (D.dist i j) i j else 0

/-- Definitional unfolding of `kPathCounter`. -/
lemma kPathCounter_def (D : Digraph V) (K : ℕ) (i j : V) :
    kPathCounter D K i j =
      if D.edist i j ≤ (K : ℕ∞) then walkCount D (D.dist i j) i j else 0 := rfl

/-- Diagonal entries of $C^{(K)}$ are `1`. -/
@[simp] theorem kPathCounter_self (D : Digraph V) (K : ℕ) (i : V) :
    kPathCounter D K i i = 1 := by simp [kPathCounter_def, walkCount_def]

/-- When `D.edist i j ≤ (K : ℕ∞)`, `kPathCounter D K i j = walkCount D (D.dist i j) i j`. -/
theorem kPathCounter_of_le {D : Digraph V} {K : ℕ} {i j : V} (h : D.edist i j ≤ (K : ℕ∞)) :
    kPathCounter D K i j = walkCount D (D.dist i j) i j := by simp [kPathCounter_def, h]

/-- When `(K : ℕ∞) < D.edist i j`, `kPathCounter D K i j = 0`. -/
theorem kPathCounter_of_gt {D : Digraph V} {K : ℕ} {i j : V} (h : (K : ℕ∞) < D.edist i j) :
    kPathCounter D K i j = 0 := by simp [kPathCounter_def, not_le_of_gt h]

/-- `kPathCounter D K i j` equals the number of simple shortest directed paths from `i` to `j`
when `D.edist i j ≤ K`, and `0` otherwise (including `i = j`, where `D.dist i i = 0` and
`ArrowWalk.nil i` is a path). -/
theorem kPathCounter_eq_card_shortestPaths (D : Digraph V) (K : ℕ) (i j : V) :
    kPathCounter D K i j =
      if D.edist i j ≤ (K : ℕ∞) then
        by classical exact #(D.finsetWalkLength (D.dist i j) i j |>.filter fun p ↦ p.IsPath)
      else 0 := by
  rw [kPathCounter_def]
  split_ifs with h
  · rw [walkCount_def]; congr 1; ext p
    simp only [Finset.mem_filter, D.mem_finsetWalkLength_iff, iff_self_and]
    intro hlen
    have hcast : (D.dist i j : ℕ∞) = D.edist i j := by
      rw [D.dist_def, ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top K) h)]
    exact IsShortestWalk.isPath (show IsShortestWalk D p by rw [IsShortestWalk, hlen, hcast])
  · rfl

/-- Whenever `D.edist i j ≤ (K : ℕ∞)`, `1 ≤ kPathCounter D K i j`. -/
theorem one_le_kPathCounter_of_le {D : Digraph V} {K : ℕ} {i j : V}
    (h : D.edist i j ≤ (K : ℕ∞)) : 1 ≤ kPathCounter D K i j := by
  rw [kPathCounter_of_le h]
  obtain ⟨p, hp⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top K) h)
  have hlen : p.length = D.dist i j := by rw [D.dist_def, ← hp, ENat.toNat_natCast]
  exact Nat.succ_le_of_lt ((walkCount_pos_iff_exists_arrowWalk D (D.dist i j) i j).mpr ⟨p, hlen⟩)

/-- `0 < kPathCounter D K i j` holds iff `D.edist i j ≤ (K : ℕ∞)`. -/
theorem kPathCounter_pos_iff {D : Digraph V} {K : ℕ} {i j : V} :
    0 < kPathCounter D K i j ↔ D.edist i j ≤ (K : ℕ∞) := by
  refine ⟨fun hpos ↦ ?_, fun hle ↦ one_le_kPathCounter_of_le hle⟩
  by_contra hnot
  rw [kPathCounter_of_gt (lt_of_not_ge hnot)] at hpos
  omega

/-- For `i ≠ j` and `1 ≤ K`, `kPathCounter D K i j = 1` when `D.Adj i j`. -/
theorem kPathCounter_one_of_adj {D : Digraph V} {K : ℕ} (hK : 1 ≤ K) {i j : V} (hne : i ≠ j)
    (hadj : D.Adj i j) : kPathCounter D K i j = 1 := by
  classical
  have hed : D.edist i j = 1 := D.edist_eq_one_of_adj_of_ne hadj hne
  have hle : D.edist i j ≤ (K : ℕ∞) := by rw [hed]; exact_mod_cast hK
  have hdist : D.dist i j = 1 := by rw [D.dist_def, hed]; rfl
  simp [kPathCounter_of_le hle, hdist, walkCount_one, hadj]

/-- General monotonicity of `kPathCounter` for `K₁ ≤ K₂`. -/
theorem kPathCounter_mono (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i j : V) :
    kPathCounter D K₁ i j ≤ kPathCounter D K₂ i j := by
  rw [kPathCounter_def, kPathCounter_def]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (le_trans h1 (Nat.cast_le.mpr hK)) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- The $K$-path counter matrix $C^{(K)}$ with entries in any `[NatCast R]` semiring `R`. -/
noncomputable def kPathCounterMatrix (D : Digraph V) (K : ℕ) (R : Type*) [NatCast R] :
    Matrix V V R :=
  Matrix.of fun i j ↦ (kPathCounter D K i j : R)

/-- Entry `(i, j)` of the full path counter matrix $C = C^{(n-1)}$. -/
noncomputable def pathCounter (D : Digraph V) (i j : V) : ℕ :=
  kPathCounter D (Fintype.card V - 1) i j

/-- The full path counter matrix $C = C^{(n-1)}$. -/
noncomputable def pathCounterMatrix (D : Digraph V) (R : Type*) [NatCast R] : Matrix V V R :=
  kPathCounterMatrix D (Fintype.card V - 1) R

/-- Extended diameter characterization `\label{d_G}`: for any finite digraph `D` (connected or
disconnected), `D.ediam` equals the supremum of `pathLength D i j` over all pairs `(i, j)`. -/
theorem ediam_eq_sup_pathLength (D : Digraph V) :
    D.ediam = Finset.univ.sup fun p : V × V ↦ pathLength D p.1 p.2 := by
  rw [D.ediam_eq_iSup_prod]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ?_
    rw [← pathLength_eq_edist D p.1 p.2]
    exact Finset.le_sup (f := fun q : V × V ↦ pathLength D q.1 q.2) (Finset.mem_univ p)
  · refine Finset.sup_le fun p _ ↦ ?_
    rw [pathLength_eq_edist]
    exact le_iSup (fun q : V × V ↦ D.edist q.1 q.2) p

/-- Equation `\label{d_G}`: in a strongly connected finite digraph on `≥ 2` vertices, the diameter
`D.diam` equals the supremum of `(pathLength D i j).toNat` over all distinct pairs `i ≠ j`. -/
theorem graphDiameter_eq_sup_pathLength [DecidableEq V] [Nontrivial V] {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    D.diam = (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2).sup
      fun p ↦ (pathLength D p.1 p.2).toNat := by
  refine le_antisymm ?_ (Finset.sup_le fun p _ ↦ ?_)
  · obtain ⟨u, v, huv⟩ := hD.exists_dist_eq_diam
    have hne : u ≠ v := by
      rintro rfl; rw [D.dist_self] at huv
      obtain ⟨x, y, hxy⟩ := exists_pair_ne V
      have hpos : 0 < D.dist x y := hD.dist_pos_of_ne hxy
      have hle : D.dist x y ≤ D.diam := hD.dist_le_diam x y
      omega
    rw [← huv, D.dist_def, ← pathLength_eq_edist D u v]
    exact Finset.le_sup (f := fun p : V × V ↦ (pathLength D p.1 p.2).toNat)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), hne⟩)
  · rw [pathLength_eq_edist, ← D.dist_def]
    exact hD.dist_le_diam p.1 p.2

/-- Equation `\label{d_G}`: in a strongly connected finite digraph on `≥ 1` vertices, `D.diam`
equals `Finset.univ.sup fun p : V × V ↦ (pathLength D p.1 p.2).toNat`. -/
theorem graphDiameter_eq_univ_sup_pathLength [Nonempty V] {D : Digraph V}
    (hD : D.IsStronglyConnected) :
    D.diam = Finset.univ.sup fun p : V × V ↦ (pathLength D p.1 p.2).toNat := by
  refine le_antisymm ?_ (Finset.sup_le fun p _ ↦ ?_)
  · obtain ⟨u, v, huv⟩ := hD.exists_dist_eq_diam
    rw [← huv, D.dist_def, ← pathLength_eq_edist D u v]
    exact Finset.le_sup (f := fun p : V × V ↦ (pathLength D p.1 p.2).toNat)
      (Finset.mem_univ (u, v))
  · rw [pathLength_eq_edist, ← D.dist_def]
    exact hD.dist_le_diam p.1 p.2

end KPathMatrices

/-! ### Section 2 Propositions -/

section Section2Propositions

variable {V : Type*} [Fintype V]

/-- **Proposition 1 (`\label{fnnz}`, adjacent case)**: if `i ≠ j` and `e(i → j) ∈ E`, then there
exists a shortest path of length `q = 1`, and `ℓ^{(h)}_{ij} = 1` and `c^{(h)}_{ij} = 1` for all
`1 ≤ h`. -/
theorem prop_fnnz_of_adj {D : Digraph V} {i j : V} (hne : i ≠ j) (hadj : D.Adj i j)
    {h : ℕ} (hh : 1 ≤ h) :
    kPathLength D h i j = 1 ∧ kPathCounter D h i j = 1 :=
  ⟨(kPathLength_eq_one_iff hh hne).mpr hadj, kPathCounter_one_of_adj hh hne hadj⟩

/-- Helper for Proposition 1 and Proposition 2: if `i ≠ j` and `q` is the smallest positive power
with `(D.adjMatrix ℕ ^ q) i j = p > 0`, then `D.edist i j = q`, `ℓ^{(h)}_{ij} = ⊤` and
`c^{(h)}_{ij} = 0` for `1 ≤ h < q`, and `ℓ^{(h)}_{ij} = q` and `c^{(h)}_{ij} = p` for `q ≤ h`. -/
theorem kPathLength_kPathCounter_of_first_nonzero [DecidableEq V] (D : Digraph V)
    {i j : V} (hne : i ≠ j) {q p : ℕ}
    (hzero : ∀ r : ℕ, 1 ≤ r → r < q → (D.adjMatrix ℕ ^ r) i j = 0)
    (hq : (D.adjMatrix ℕ ^ q) i j = p) (hp : 0 < p) :
    D.edist i j = q ∧
      (∀ h : ℕ, 1 ≤ h → h < q → kPathLength D h i j = ⊤ ∧ kPathCounter D h i j = 0) ∧
      (∀ h : ℕ, q ≤ h → kPathLength D h i j = q ∧ kPathCounter D h i j = p) := by
  have hwalk_q : 0 < walkCount D q i j := by rw [walkCount_eq_adjMatrix_pow_nat, hq]; exact hp
  obtain ⟨w, hw⟩ := (walkCount_pos_iff_exists_arrowWalk D q i j).mp hwalk_q
  have hed_le : D.edist i j ≤ q := hw ▸ D.edist_le_length w
  have hed_ge : (q : ℕ∞) ≤ D.edist i j := by
    by_contra hlt; push Not at hlt
    obtain ⟨w', hw'⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top (ne_top_of_lt hlt)
    have hw'_lt : w'.length < q := Nat.cast_lt.mp (hw'.symm ▸ hlt)
    have hw'_pos : 1 ≤ w'.length := by
      have hne0 : w'.length ≠ 0 :=
        fun h0 ↦ hne (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ _ _ w' h0)
      omega
    have hpos_r : 0 < walkCount D w'.length i j :=
      (walkCount_pos_iff_exists_arrowWalk D w'.length i j).mpr ⟨w', rfl⟩
    rw [walkCount_eq_adjMatrix_pow_nat, hzero w'.length hw'_pos hw'_lt] at hpos_r
    omega
  have hed : D.edist i j = q := le_antisymm hed_le hed_ge
  have hdist : D.dist i j = q := by rw [D.dist_def, hed]; rfl
  refine ⟨hed, fun h _ hhq ↦ ?_, fun h hqh ↦ ?_⟩
  · have hgt : (h : ℕ∞) < D.edist i j := by rw [hed]; exact Nat.cast_lt.mpr hhq
    exact ⟨kPathLength_of_gt hgt, kPathCounter_of_gt hgt⟩
  · have hle : D.edist i j ≤ (h : ℕ∞) := by rw [hed]; exact Nat.cast_le.mpr hqh
    exact ⟨by rw [kPathLength_of_le hle, hed],
      by rw [kPathCounter_of_le hle, hdist, walkCount_eq_adjMatrix_pow_nat, hq]⟩

/-- Existence of the first positive power `1 < q < n` with `(D.adjMatrix ℕ ^ q) i j > 0` when `D`
is strongly connected, `i ≠ j`, and `¬ D.Adj i j`. -/
theorem exists_first_nonzero_pow_of_not_adj [DecidableEq V] {D : Digraph V}
    (hD : D.IsStronglyConnected) {i j : V} (hne : i ≠ j) (hnadj : ¬ D.Adj i j) :
    ∃ q p : ℕ, 1 < q ∧ q < Fintype.card V ∧
      (∀ r : ℕ, 1 < r → r < q → (D.adjMatrix ℕ ^ r) i j = 0) ∧
      (D.adjMatrix ℕ ^ q) i j = p ∧ 0 < p := by
  refine ⟨D.dist i j, (D.adjMatrix ℕ ^ D.dist i j) i j, ?_, ?_, ?_, rfl, ?_⟩
  · have hne0 : D.dist i j ≠ 0 := fun h0 ↦ hne (D.edist_eq_zero_iff.mp (by
      rw [← hD.natCast_dist_eq_edist i j, h0, Nat.cast_zero]))
    have hne1 : D.dist i j ≠ 1 := fun h1 ↦ hnadj ((D.edist_eq_one_iff).mp (by
      rw [← hD.natCast_dist_eq_edist i j, h1, Nat.cast_one])).1
    omega
  · have hle : (D.dist i j : ℕ∞) ≤ (Fintype.card V - 1 : ℕ) := by
      rw [hD.natCast_dist_eq_edist i j]
      exact edist_le_card_sub_one_of_ne_top (hD.edist_ne_top i j)
    have hlt_le : D.dist i j ≤ Fintype.card V - 1 := Nat.cast_le.mp hle
    have hpos_card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  · intro r _ hrq
    rw [← walkCount_eq_adjMatrix_pow_nat]
    apply walkCount_eq_zero_of_lt_edist
    rw [← hD.natCast_dist_eq_edist i j]
    exact Nat.cast_lt.mpr hrq
  · rw [← walkCount_eq_adjMatrix_pow_nat, walkCount_pos_iff_exists_arrowWalk]
    obtain ⟨w, hw⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top (hD.edist_ne_top i j)
    exact ⟨w, by rw [D.dist_def, ← hw, ENat.toNat_natCast]⟩

/-- **Proposition 1 (`\label{fnnz}`, non-adjacent case)**: in a strongly connected digraph `D` on
`n` vertices, if `i ≠ j`, `e(i → j) ∉ E`, and `q` is the smallest integer with `1 < q` and
`a^{(q)}_{ij} = p > 0`, then `1 < q < n`, `D.edist i j = q`, `ℓ^{(h)}_{ij} = ⊤` and
`c^{(h)}_{ij} = 0` for `1 ≤ h < q`, and `ℓ^{(h)}_{ij} = q` and `c^{(h)}_{ij} = p` for `q ≤ h`. -/
theorem prop_fnnz_of_not_adj [DecidableEq V] {D : Digraph V} (hD : D.IsStronglyConnected)
    {i j : V} (hne : i ≠ j) (hnadj : ¬ D.Adj i j) {q p : ℕ}
    (hzero : ∀ r : ℕ, 1 < r → r < q → (D.adjMatrix ℕ ^ r) i j = 0)
    (hq : (D.adjMatrix ℕ ^ q) i j = p) (hp : 0 < p) :
    1 < q ∧ q < Fintype.card V ∧ D.edist i j = q ∧
      (∀ h : ℕ, 1 ≤ h → h < q → kPathLength D h i j = ⊤ ∧ kPathCounter D h i j = 0) ∧
      (∀ h : ℕ, q ≤ h → kPathLength D h i j = q ∧ kPathCounter D h i j = p) := by
  have h1_lt : 1 < q := by
    have hne0 : q ≠ 0 := by rintro rfl; rw [pow_zero, Matrix.one_apply_ne hne] at hq; omega
    have hne1 : q ≠ 1 := by
      rintro rfl; classical
      rw [pow_one, D.adjMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnadj] at hq; omega
    omega
  have hzero1 : ∀ r : ℕ, 1 ≤ r → r < q → (D.adjMatrix ℕ ^ r) i j = 0 := by
    intro r hr1 hrq
    rcases eq_or_lt_of_le hr1 with rfl | hr1'
    · classical simp [hnadj]
    · exact hzero r hr1' hrq
  obtain ⟨hed, hlt_part, hge_part⟩ :=
    kPathLength_kPathCounter_of_first_nonzero D hne hzero1 hq hp
  have hq_lt : q < Fintype.card V := by
    have hle_sub : D.edist i j ≤ (Fintype.card V - 1 : ℕ) :=
      edist_le_card_sub_one_of_ne_top (hD.edist_ne_top i j)
    rw [hed] at hle_sub
    have hq_le : q ≤ Fintype.card V - 1 := Nat.cast_le.mp hle_sub
    have hpos_card : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  exact ⟨h1_lt, hq_lt, hed, hlt_part, hge_part⟩

/-- **Proposition 2 (`\label{fnnz2}`, existence case)**: in an arbitrary (not necessarily
connected) digraph `D`, for `1 ≤ K` and `i ≠ j`, if `q` (`1 ≤ q ≤ K`) is the smallest positive
integer with `(D.adjMatrix ℕ ^ q) i j = p > 0`, then `ℓ^{(K)}_{ij} = q` and `c^{(K)}_{ij} = p`.
-/
theorem prop_fnnz2_of_exists [DecidableEq V] (D : Digraph V) {K : ℕ} {i j : V} (hne : i ≠ j)
    {q p : ℕ} (hqK : q ≤ K)
    (hmin : ∀ r : ℕ, 1 ≤ r → r < q → (D.adjMatrix ℕ ^ r) i j = 0)
    (hq : (D.adjMatrix ℕ ^ q) i j = p) (hp : 0 < p) :
    kPathLength D K i j = q ∧ kPathCounter D K i j = p :=
  (kPathLength_kPathCounter_of_first_nonzero D hne hmin hq hp).2.2 K hqK

/-- **Proposition 2 (`\label{fnnz2}`, unreachable within `K` steps case)**: if no `1 ≤ q ≤ K` has
`(D.adjMatrix ℕ ^ q) i j > 0` for `i ≠ j`, then `ℓ^{(K)}_{ij} = ⊤` and `c^{(K)}_{ij} = 0`. -/
theorem prop_fnnz2_of_forall_zero [DecidableEq V] (D : Digraph V) {K : ℕ} {i j : V} (hne : i ≠ j)
    (hzero : ∀ q : ℕ, 1 ≤ q → q ≤ K → (D.adjMatrix ℕ ^ q) i j = 0) :
    kPathLength D K i j = ⊤ ∧ kPathCounter D K i j = 0 := by
  have hgt : (K : ℕ∞) < D.edist i j := by
    by_contra hle; push Not at hle
    obtain ⟨w, hw⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top K) hle)
    have hwK : w.length ≤ K := Nat.cast_le.mp (hw.symm ▸ hle)
    have hw1 : 1 ≤ w.length := by
      have hne0 : w.length ≠ 0 :=
        fun h0 ↦ hne (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ _ _ w h0)
      omega
    have hpos : 0 < walkCount D w.length i j :=
      (walkCount_pos_iff_exists_arrowWalk D w.length i j).mpr ⟨w, rfl⟩
    rw [walkCount_eq_adjMatrix_pow_nat, hzero w.length hw1 hwK] at hpos
    omega
  exact ⟨kPathLength_of_gt hgt, kPathCounter_of_gt hgt⟩

/-- **Proposition 3 (`\label{fnnz3}`, monotonicity in `h`)**: for any digraph `D` and `h ≤ n - 1`,
`ℓ_{ij} ≤ ℓ^{(h)}_{ij} ≤ ℓ^{(h-1)}_{ij} ≤ ⊤` and `0 ≤ c^{(h-1)}_{ij} ≤ c^{(h)}_{ij} ≤ c_{ij}`. -/
theorem prop_fnnz3_mono (D : Digraph V) {h : ℕ} (hhn : h ≤ Fintype.card V - 1) (i j : V) :
    (pathLength D i j ≤ kPathLength D h i j ∧
      kPathLength D h i j ≤ kPathLength D (h - 1) i j) ∧
    (kPathCounter D (h - 1) i j ≤ kPathCounter D h i j ∧
      kPathCounter D h i j ≤ pathCounter D i j) :=
  ⟨⟨kPathLength_anti D hhn i j, kPathLength_anti D (Nat.sub_le h 1) i j⟩,
   ⟨kPathCounter_mono D (Nat.sub_le h 1) i j, kPathCounter_mono D hhn i j⟩⟩

/-- **Proposition 3 (`\label{fnnz3}`, stabilization at diameter $d_{\mathcal{G}}$)**: if `D` is
strongly connected with diameter `d = D.diam`, then for all `h` with `d ≤ h < n`,
`ℓ^{(h)}_{ij} = ℓ^{(d)}_{ij} = ℓ_{ij} < ⊤` and `c^{(h)}_{ij} = c^{(d)}_{ij} = c_{ij} > 0`. -/
theorem prop_fnnz3_of_diam_le {D : Digraph V} (hD : D.IsStronglyConnected) {h : ℕ}
    (hdh : D.diam ≤ h) (i j : V) :
    (kPathLength D h i j = kPathLength D D.diam i j ∧
      kPathLength D D.diam i j = pathLength D i j ∧
      pathLength D i j ≠ ⊤) ∧
    (kPathCounter D h i j = kPathCounter D D.diam i j ∧
      kPathCounter D D.diam i j = pathCounter D i j ∧
      0 < pathCounter D i j) := by
  have hle_d : D.edist i j ≤ (D.diam : ℕ∞) := by
    rw [← hD.natCast_dist_eq_edist i j]; exact Nat.cast_le.mpr (hD.dist_le_diam i j)
  have hle_h : D.edist i j ≤ (h : ℕ∞) := hle_d.trans (Nat.cast_le.mpr hdh)
  have hne_top : pathLength D i j ≠ ⊤ := by
    rw [pathLength_eq_edist]; exact hD.edist_ne_top i j
  have hle_n : D.edist i j ≤ (Fintype.card V - 1 : ℕ) :=
    edist_le_card_sub_one_of_ne_top (hD.edist_ne_top i j)
  refine ⟨⟨?_, ?_, hne_top⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [kPathLength_of_le hle_h, kPathLength_of_le hle_d]
  · rw [kPathLength_of_le hle_d, pathLength_eq_edist]
  · rw [kPathCounter_of_le hle_h, kPathCounter_of_le hle_d]
  · rw [kPathCounter_of_le hle_d, pathCounter, kPathCounter_of_le hle_n]
  · rw [pathCounter]; exact one_le_kPathCounter_of_le hle_n

/-- **Proposition 4**: the entries of the full path length matrix $L$ satisfy
the triangle inequality `ℓ_{ij} ≤ ℓ_{ih} + ℓ_{hj}` for all `i, j, h : V`. -/
theorem prop_fnnz5_triangle (D : Digraph V) (i j h : V) :
    pathLength D i j ≤ pathLength D i h + pathLength D h j := by
  simpa only [pathLength_eq_edist] using D.edist_triangle i h j

/-- Counterexample to the triangle inequality for $L^{(K)}$ when $1 \le K < n - 1$ (Section 2,
lines 336–338): on the directed 2-path `0 → 1 → 2` in `Fin 3` (`n = 3`), for `K = 1` we have
`ℓ^{(1)}_{0,2} = ⊤` whereas `ℓ^{(1)}_{0,1} + ℓ^{(1)}_{1,2} = 2 < ⊤`. -/
theorem kPathLength_triangle_counterexample :
    ∃ (D : Digraph (Fin 3)),
      kPathLength D 1 0 2 = ⊤ ∧
      kPathLength D 1 0 1 + kPathLength D 1 1 2 = (2 : ℕ∞) := by
  let D : Digraph (Fin 3) := Digraph.ofArcSet {(0, 1), (1, 2)}
  refine ⟨D, kPathLength_of_gt ?_, ?_⟩
  · by_contra hle; push Not at hle
    obtain ⟨p, hp⟩ := D.exists_arrowWalk_length_eq_edist_of_ne_top
      (ne_top_of_le_ne_top (ENat.natCast_ne_top 1) hle)
    have hplen : p.length ≤ 1 := Nat.cast_le.mp (hp.symm ▸ hle)
    cases p with
    | cons q e =>
      cases q with
      | nil => exact absurd e.down (by simp [D])
      | cons r _ => change TauCeti.ArrowWalk.length r + 1 + 1 ≤ 1 at hplen; omega
  · have h01 : kPathLength D 1 0 1 = 1 :=
      (kPathLength_eq_one_iff le_rfl (by decide : (0 : Fin 3) ≠ 1)).mpr (by simp [D])
    have h12 : kPathLength D 1 1 2 = 1 :=
      (kPathLength_eq_one_iff le_rfl (by decide : (1 : Fin 3) ≠ 2)).mpr (by simp [D])
    rw [h01, h12]; rfl

end Section2Propositions

section WeightedPaths

/-- Total edge weight of a directed walk under weight matrix `w : V → V → ℕ`. -/
def walkWeight {V : Type*} (w : V → V → ℕ) {D : Digraph V} {i : V} :
    {j : V} → TauCeti.ArrowWalk D.AdjHom i j → ℕ
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ t x q _ => walkWeight w q + w t x

/-- The weight of the trivial empty walk is `0`. -/
@[simp] theorem walkWeight_nil {V : Type*} {D : Digraph V} (w : V → V → ℕ) (i : V) :
    walkWeight w (TauCeti.ArrowWalk.nil (Q := D.AdjHom) i) = 0 := rfl

/-- Appending an edge `(t, x)` adds `w t x` to the walk weight. -/
@[simp] theorem walkWeight_cons {V : Type*} {D : Digraph V} (w : V → V → ℕ) {i t x : V}
    (p : TauCeti.ArrowWalk D.AdjHom i t) (e : D.AdjHom t x) :
    walkWeight w (p.cons e) = walkWeight w p + w t x := rfl

/-- Minimum total weight among directed walks from `i` to `j` in `D` of at most `K` edges
(taking value `⊤` when no walk of length `≤ K` exists). -/
noncomputable def kWeightedPathLength {V : Type*} (D : Digraph V) (w : V → V → ℕ)
    (K : ℕ) (i j : V) : ℕ∞ :=
  ⨅ p : {p : TauCeti.ArrowWalk D.AdjHom i j // p.length ≤ K}, (walkWeight w p.1 : ℕ∞)

/-- **Remark 1**: in a positively weighted digraph, increasing the edge-count
bound `K` from `1` to `2` can strictly decrease the minimum path weight (from `5` to `2`),
showing why unweightedness is essential for Propositions 1–3. -/
theorem weightedDigraph_shortPath_nonmono :
    ∃ (D : Digraph (Fin 3)) (w : Fin 3 → Fin 3 → ℕ),
      (∀ u v, 0 < w u v) ∧
      kWeightedPathLength D w 2 0 2 = (2 : ℕ∞) ∧
      kWeightedPathLength D w 1 0 2 = (5 : ℕ∞) ∧
      kWeightedPathLength D w 2 0 2 < kWeightedPathLength D w 1 0 2 := by
  let D : Digraph (Fin 3) := Digraph.ofArcSet {(0, 1), (1, 2), (0, 2)}
  let w : Fin 3 → Fin 3 → ℕ :=
    fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1 else 5
  have h2 : kWeightedPathLength D w 2 0 2 = (2 : ℕ∞) := by
    refine le_antisymm ?_ (le_iInf fun ⟨p, _⟩ ↦ Nat.cast_le.mpr ?_)
    · let p₂ : TauCeti.ArrowWalk D.AdjHom 0 2 :=
        ((TauCeti.ArrowWalk.nil (Q := D.AdjHom) 0).cons (x := 1) ⟨by simp [D]⟩).cons
          ⟨by simp [D]⟩
      exact (iInf_le (fun p : {p : TauCeti.ArrowWalk D.AdjHom 0 2 // p.length ≤ 2} ↦
        (walkWeight w p.1 : ℕ∞)) ⟨p₂, le_rfl⟩).trans_eq rfl
    · cases p with
      | @cons t _ q e =>
        have hadj : D.Adj t 2 := e.down
        simp only [D, Digraph.ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
          Prod.mk.injEq] at hadj
        rcases hadj with ⟨rfl, h12⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact absurd h12 (by decide)
        · cases q with
          | @cons s _ r e' =>
            have hadj' : D.Adj s 1 := e'.down
            simp only [D, Digraph.ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
              Prod.mk.injEq] at hadj'
            rcases hadj' with ⟨rfl, _⟩ | ⟨_, h21⟩ | ⟨_, h21⟩
            · simp [w]
            · exact absurd h21 (by decide)
            · exact absurd h21 (by decide)
        · simp [w]
  have h1 : kWeightedPathLength D w 1 0 2 = (5 : ℕ∞) := by
    refine le_antisymm ?_ (le_iInf fun ⟨p, hp⟩ ↦ Nat.cast_le.mpr ?_)
    · let p₁ : TauCeti.ArrowWalk D.AdjHom 0 2 :=
        (TauCeti.ArrowWalk.nil (Q := D.AdjHom) 0).cons ⟨by simp [D]⟩
      exact (iInf_le (fun p : {p : TauCeti.ArrowWalk D.AdjHom 0 2 // p.length ≤ 1} ↦
        (walkWeight w p.1 : ℕ∞)) ⟨p₁, le_rfl⟩).trans_eq rfl
    · cases p with
      | cons q _ =>
        cases q with
        | nil => simp [w]
        | cons r _ => change TauCeti.ArrowWalk.length r + 1 + 1 ≤ 1 at hp; omega
  exact ⟨D, w, by decide, h2, h1, by rw [h2, h1]; decide⟩

end WeightedPaths

end Papers.arxiv_2509_03230
