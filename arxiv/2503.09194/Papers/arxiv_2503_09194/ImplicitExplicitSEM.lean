module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Sun, Alex Markham, Pratik Misra,
   Carsten Marr, "Addressing pitfalls in implicit unobserved confounding synthesis using
   explicit block hierarchical ancestral sampling", arXiv:2503.09194 (v2),
   https://arxiv.org/abs/2503.09194. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance

/-!
# Implicit and Explicit Structural Equation Models for Unobserved Confounding

This module formalizes Section 2 of Xudong Sun, Alex Markham, Pratik Misra, and Carsten Marr,
*"Addressing pitfalls in implicit unobserved confounding synthesis using explicit block
hierarchical ancestral sampling"* (`arXiv:2503.09194v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09194.IsStrictlyLowerTriangular`,
  `Papers.arxiv_2503_09194.permMatrix`,
  `Papers.arxiv_2503_09194.IsDAGWeightMatrix`:
  directed acyclic graph (DAG) edge-weight matrices $W = P L P^T$, existence of a zero source row,
  nilpotency $W^n = 0$, invertibility of $I - W$ with Neumann series
  $(I - W)^{-1} = \sum_{k < n} W^k$, and unit diagonal $[(I - W)^{-1}]_{i,i} = 1$.
* `Papers.arxiv_2503_09194.implicitObsCov`,
  `Papers.arxiv_2503_09194.secMomMat`,
  `Papers.arxiv_2503_09194.secMomMat_posSemidef`,
  `Papers.arxiv_2503_09194.implicitObsCov_eq_secMomMat`,
  `Papers.arxiv_2503_09194.implicitObsCov_eq_secMomMat_of_sem`,
  `Papers.arxiv_2503_09194.bidirectedPDCone`,
  `Papers.arxiv_2503_09194.HasImplicitConfounding`,
  `Papers.arxiv_2503_09194.generalJointSpace`,
  `Papers.arxiv_2503_09194.ancestralRestrictedJointSpace`,
  `Papers.arxiv_2503_09194.ancestralRestrictedResolventSpace`,
  `Papers.arxiv_2503_09194.generalJointSpace_diff_ancestralRestricted_nonempty`,
  `Papers.arxiv_2503_09194.generalJointSpace_diff_ancestralRestrictedResolvent_nonempty`:
  implicit structural equation model $Y = W Y + \epsilon_Y \iff Y = (I - W)^{-1}\epsilon_Y$,
  probability-space second-moment matrix $\mathbb{E}(Z Z^T)$ and observable covariance identity
  $\Sigma = \mathbb{E}(Y Y^T) = (I - W)^{-1}\Omega (I - W)^{-T}$, the bidirected positive
  definite cone $\mathcal{C}_B$, and strict inclusion $\mathcal{A}_B \subsetneq \mathcal{S}_B$ of
  both the power-vanishing and resolvent forms of the ancestral-restricted joint space for
  $n \ge 2$.
* `Papers.arxiv_2503_09194.directedWalkWeight`,
  `Papers.arxiv_2503_09194.IsDAGWeightMatrix.directedWalkWeight_eq_zero_of_not_injective`,
  `Papers.arxiv_2503_09194.trekTerm`,
  `Papers.arxiv_2503_09194.trekMonomial`,
  `Papers.arxiv_2503_09194.matrix_pow_apply_eq_sum_walks`,
  `Papers.arxiv_2503_09194.implicitObsCov_apply_eq_trek_sum`,
  `Papers.arxiv_2503_09194.implicitObsCov_apply_eq_sum_trekMonomials`,
  `Papers.arxiv_2503_09194.implicitObsCov_apply_eq_sum_injective_trekMonomials`:
  trek monomials and the trek rule expressing $\Sigma_{u,v}$ as a finite sum over walk-pair treks
  and, via vanishing of non-injective walks in a DAG, over simple directed path pairs.
* `Papers.arxiv_2503_09194.explicitIdioCov`,
  `Papers.arxiv_2503_09194.explicitIdioCov_posDef`,
  `Papers.arxiv_2503_09194.explicitIdioCov_posDef_of_indep`,
  `Papers.arxiv_2503_09194.explicitLatentGram_posSemidef_not_posDef_witness`,
  `Papers.arxiv_2503_09194.exists_explicitIdioCov_eq_of_posDef`,
  `Papers.arxiv_2503_09194.IsConfounderLoading`,
  `Papers.arxiv_2503_09194.explicitBlockAdj`,
  `Papers.arxiv_2503_09194.explicitBlockSEM_iff`,
  `Papers.arxiv_2503_09194.explicitDAG_zero_latent_rows_iff_source`,
  `Papers.arxiv_2503_09194.explicitDAG_zero_latent_rows_iff_edges_into_obs`,
  `Papers.arxiv_2503_09194.explicitDAG_bipartite_iff`,
  `Papers.arxiv_2503_09194.coro_explicit_dag_bipartite_counterexample`,
  `Papers.arxiv_2503_09194.explicitBlockCov_blocks_general`,
  `Papers.arxiv_2503_09194.explicitBlockCov_blocks`:
  explicit latent-confounder structural equation model
  $Y_O = W_o Y_O + \Lambda \xi + \epsilon_O$, probability-space Lemma 1 establishing diagonal
  factorization and positive definiteness of
  $\Omega = \mathbb{E}((\Lambda \xi + \epsilon_O)(\Lambda \xi + \epsilon_O)^T) =
  \Lambda \mathbb{E}(\xi\xi^T) \Lambda^T + \mathbb{E}(\epsilon_O\epsilon_O^T)$, witness showing
  $\Lambda \Sigma_\xi \Lambda^T$ need only be positive semidefinite when $|J_U| < |J_O|$,
  surjectivity onto positive definite matrices, block DAG reformulation, source-vertex / bipartite
  characterization, and explicit block covariance identities.

## Source correspondence

* Section 2.1 (`sem_intro_implicit.tex`, `trek.tex`, `proof_trek_rule.tex`):
  `IsStrictlyLowerTriangular`, `permMatrix`, `IsDAGWeightMatrix`, `implicitObsCov`,
  `secMomMat`, `secMomMat_posSemidef`, `implicitObsCov_eq_secMomMat`,
  `implicitObsCov_eq_secMomMat_of_sem`, `bidirectedPDCone`, `HasImplicitConfounding`,
  `generalJointSpace`, `ancestralRestrictedJointSpace`, `ancestralRestrictedResolventSpace`,
  `generalJointSpace_diff_ancestralRestricted_nonempty`,
  `generalJointSpace_diff_ancestralRestrictedResolvent_nonempty`, `trekMonomial`,
  `IsDAGWeightMatrix.directedWalkWeight_eq_zero_of_not_injective`,
  `implicitObsCov_apply_eq_trek_sum`, `implicitObsCov_apply_eq_sum_trekMonomials`,
  `implicitObsCov_apply_eq_sum_injective_trekMonomials`.
* Section 2.2 (`previous_dgp_admg_matrix_gen_problem.tex`):
  ancestral restriction exclusion formalized by
  `generalJointSpace_diff_ancestralRestricted_nonempty`,
  `generalJointSpace_diff_ancestralRestrictedResolvent_nonempty`, and
  `ancestralRestrictedJointSpace_iff_resolvent_of_nonneg`.
* Section 2.3 (`sem_explicit_reformulate.tex`, `thm_w_transform.tex`, `app_proof.tex`,
  `proof_explicit_always_psd.tex`):
  `explicitIdioCov_posDef`, `explicitIdioCov_posDef_of_indep`,
  `explicitLatentGram_posSemidef_not_posDef_witness`, `exists_explicitIdioCov_eq_of_posDef`,
  `IsConfounderLoading`, `explicitSEM_to_implicitSEM`,
  `explicitIdioCov_mem_bidirectedPDCone_of_unique`,
  `explicitIdioCov_mem_bidirectedPDCone_of_nonneg`, `prop_explicit_dgp_counterexample`,
  `prop_explicit_dgp_standing_nonempty`, `explicitBlockAdj`, `explicitBlockSEM_iff`,
  `explicitDAG_zero_latent_rows_iff_source`, `explicitDAG_bipartite_iff`,
  `coro_explicit_dag_bipartite_counterexample`, `inv_one_sub_explicitBlockAdj`,
  `explicitBlockCov_blocks_general`, `explicitBlockCov_blocks`.

## Formalization Notes

1. **Multi-confounder off-diagonal cancellation in Proposition 2**:
   When $|J_U| \ge 2$, `IsConfounderLoading Λ` alone does not imply $\Omega' \in \mathcal{C}_B$:
   `prop_explicit_dgp_counterexample` gives $\Lambda = \begin{pmatrix}1 & 1\\1 & -1\end{pmatrix}$
   with $\Omega' = 3 I_2 \notin \mathcal{C}_B$; repaired under $|J_U| = 1$ or $\Lambda \ge 0$.
2. **Bipartite graph bullet in Corollary 1 (`sem_explicit_reformulate.tex:82-91`)**:
   Zero latent rows ($W_{UO} = 0, W_{UU} = 0$) is equivalent to $\xi$ being source vertices, but
   bipartiteness across $(J_O, J_U)$ additionally requires $W_{OO} = 0$
   (`explicitDAG_bipartite_iff`, `coro_explicit_dag_bipartite_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2503_09194

open Matrix
open scoped BigOperators MeasureTheory

/-! ### Section 2.1: Implicit Parameterization of Unobserved Confounding -/

/-- A square matrix $L \in \mathbb{R}^{n \times n}$ is strictly lower triangular if $L_{i,j} = 0$
whenever $i \le j$. -/
def IsStrictlyLowerTriangular {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, i ≤ j → L i j = 0

theorem isStrictlyLowerTriangular_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    IsStrictlyLowerTriangular L ↔ ∀ i j : Fin n, i ≤ j → L i j = 0 := Iff.rfl

/-- Every diagonal entry of a strictly lower triangular matrix vanishes. -/
theorem IsStrictlyLowerTriangular.diag_zero {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsStrictlyLowerTriangular L) (i : Fin n) : L i i = 0 := hL i i le_rfl
/-- If $L$ is strictly lower triangular, then $(L^k)_{i,j} = 0$ whenever $i < j + k$. -/
theorem IsStrictlyLowerTriangular.pow_apply_eq_zero_of_lt {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsStrictlyLowerTriangular L) :
    ∀ (k : ℕ) (i j : Fin n), (i : ℕ) < (j : ℕ) + k → (L ^ k) i j = 0
  | 0, i, j, hij => by
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp [hne]
  | k + 1, i, j, hij => by
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hmj : m ≤ j
      · rw [hL m j hmj, mul_zero]
      · have hjm : (j : ℕ) < (m : ℕ) := not_le.mp hmj
        rw [hL.pow_apply_eq_zero_of_lt k i m (by omega), zero_mul]
/-- Any positive power of a strictly lower triangular matrix has zero diagonal entries. -/
theorem IsStrictlyLowerTriangular.pow_diag_zero {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsStrictlyLowerTriangular L) {k : ℕ} (hk : 1 ≤ k) (i : Fin n) : (L ^ k) i i = 0 :=
  hL.pow_apply_eq_zero_of_lt k i i (by omega)
/-- A strictly lower triangular $n \times n$ matrix is nilpotent of index at most $n$:
$L^n = 0$. -/
theorem IsStrictlyLowerTriangular.pow_self_eq_zero {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsStrictlyLowerTriangular L) : L ^ n = 0 := by
  ext i j; exact hL.pow_apply_eq_zero_of_lt n i j (by omega)
/-- The permutation matrix $P_\sigma \in \mathbb{R}^{n \times n}$ associated with
$\sigma \in S_n$. -/
def permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  σ.toPEquiv.toMatrix

theorem permMatrix_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMatrix σ = σ.toPEquiv.toMatrix := by rfl

@[simp]
theorem permMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permMatrix σ i j = if σ i = j then 1 else 0 := by
  simp [permMatrix, PEquiv.toMatrix_apply, eq_comm]

@[simp]
theorem permMatrix_one {n : ℕ} : permMatrix (1 : Equiv.Perm (Fin n)) = 1 := by
  change (Equiv.refl (Fin n)).toPEquiv.toMatrix = 1
  rw [Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
/-- The transpose of a permutation matrix is the permutation matrix of the inverse permutation. -/
theorem permMatrix_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᵀ = permMatrix σ.symm := by
  rw [permMatrix, permMatrix, ← PEquiv.toMatrix_symm, Equiv.toPEquiv_symm]

@[simp]
theorem permMatrix_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permMatrix σ * (permMatrix σ)ᵀ = 1 := by
  rw [permMatrix_transpose, permMatrix, permMatrix, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]

@[simp]
theorem permMatrix_transpose_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permMatrix σ)ᵀ * permMatrix σ = 1 := by
  rw [permMatrix_transpose, permMatrix, permMatrix, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.symm_trans_self, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
/-- Conjugating $M$ by $P_\sigma$ reindexes rows and columns by $\sigma$:
$(P_\sigma M P_\sigma^T)_{i,j} = M_{\sigma(i), \sigma(j)}$. -/
@[simp]
theorem permMatrix_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (permMatrix σ * M * (permMatrix σ)ᵀ) i j = M (σ i) (σ j) := by
  rw [permMatrix_transpose, permMatrix, permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  rfl
/-- Powers commute with permutation matrix conjugation:
$(P_\sigma M P_\sigma^T)^k = P_\sigma M^k P_\sigma^T$. -/
theorem permMatrix_conj_pow {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (permMatrix σ * M * (permMatrix σ)ᵀ) ^ k = permMatrix σ * (M ^ k) * (permMatrix σ)ᵀ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permMatrix σ)ᵀ, permMatrix_transpose_mul, Matrix.one_mul]
/-- A matrix $W \in \mathbb{R}^{n \times n}$ is a DAG edge-weight matrix if
$W = P_\sigma L P_\sigma^T$ for some permutation $\sigma \in S_n$ and strictly lower triangular
matrix $L$. -/
def IsDAGWeightMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ),
    IsStrictlyLowerTriangular L ∧ W = permMatrix σ * L * (permMatrix σ)ᵀ

theorem isDAGWeightMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    IsDAGWeightMatrix W ↔
      ∃ (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ),
        IsStrictlyLowerTriangular L ∧ W = permMatrix σ * L * (permMatrix σ)ᵀ := Iff.rfl
/-- Any strictly lower triangular matrix is a DAG edge-weight matrix. -/
theorem IsStrictlyLowerTriangular.isDAGWeightMatrix {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsStrictlyLowerTriangular L) : IsDAGWeightMatrix L := ⟨1, L, hL, by simp⟩
/-- Source-vertex property: every DAG edge-weight matrix of positive dimension $n > 0$ has at
least one row that is identically zero, corresponding to a root (source) vertex. -/
theorem IsDAGWeightMatrix.exists_zero_row {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) (hn : 0 < n) :
    ∃ i : Fin n, ∀ j : Fin n, W i j = 0 := by
  rcases hW with ⟨σ, L, hL, rfl⟩
  let z : Fin n := ⟨0, hn⟩
  refine ⟨σ.symm z, fun j ↦ ?_⟩
  rw [permMatrix_conj_apply, Equiv.apply_symm_apply]
  exact hL z (σ j) (Nat.zero_le _)
/-- Every positive power of a DAG edge-weight matrix has zero diagonal entries. -/
theorem IsDAGWeightMatrix.pow_diag_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) {k : ℕ} (hk : 1 ≤ k) (i : Fin n) : (W ^ k) i i = 0 := by
  rcases hW with ⟨σ, L, hL, rfl⟩
  rw [permMatrix_conj_pow, permMatrix_conj_apply]
  exact hL.pow_diag_zero hk (σ i)
/-- Every $n \times n$ DAG edge-weight matrix $W$ is nilpotent of index at most $n$: $W^n = 0$. -/
theorem IsDAGWeightMatrix.pow_self_eq_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) : W ^ n = 0 := by
  rcases hW with ⟨σ, L, hL, rfl⟩
  rw [permMatrix_conj_pow, hL.pow_self_eq_zero, Matrix.mul_zero, Matrix.zero_mul]
/-- Any power $W^k$ with $k \ge n$ of an $n \times n$ DAG edge-weight matrix vanishes. -/
theorem IsDAGWeightMatrix.pow_eq_zero_of_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) {k : ℕ} (hk : n ≤ k) : W ^ k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, hW.pow_self_eq_zero, zero_mul]
/-- For a DAG edge-weight matrix $W$, $(I - W)\sum_{k=0}^{n-1} W^k = I$. -/
theorem IsDAGWeightMatrix.one_sub_mul_geom_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) : (1 - W) * (∑ k ∈ Finset.range n, W ^ k) = 1 := by
  have h := mul_neg_geom_sum W n
  rw [hW.pow_self_eq_zero, sub_zero] at h
  exact h
/-- For a DAG edge-weight matrix $W$, $(\sum_{k=0}^{n-1} W^k)(I - W) = I$. -/
theorem IsDAGWeightMatrix.geom_sum_mul_one_sub {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) : (∑ k ∈ Finset.range n, W ^ k) * (1 - W) = 1 := by
  have h := geom_sum_mul_neg W n
  rw [hW.pow_self_eq_zero, sub_zero] at h
  exact h
/-- For a DAG edge-weight matrix $W$, $I - W$ is an invertible matrix unit. -/
theorem IsDAGWeightMatrix.isUnit_one_sub {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) : IsUnit (1 - W) :=
  ⟨⟨1 - W, ∑ k ∈ Finset.range n, W ^ k, hW.one_sub_mul_geom_sum, hW.geom_sum_mul_one_sub⟩, rfl⟩
/-- The resolvent $(I - W)^{-1}$ of a DAG edge-weight matrix $W$ equals $\sum_{k=0}^{n-1} W^k$. -/
theorem IsDAGWeightMatrix.inv_one_sub_eq_geom_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) : (1 - W)⁻¹ = ∑ k ∈ Finset.range n, W ^ k :=
  Matrix.inv_eq_right_inv hW.one_sub_mul_geom_sum
/-- For a DAG edge-weight matrix $W$, $(I - W)^{-1}(I - W) = I$. -/
theorem IsDAGWeightMatrix.inv_one_sub_mul_self {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) : (1 - W)⁻¹ * (1 - W) = 1 := by
  rw [hW.inv_one_sub_eq_geom_sum, hW.geom_sum_mul_one_sub]
/-- For a DAG edge-weight matrix $W$, $(I - W)(I - W)^{-1} = I$. -/
theorem IsDAGWeightMatrix.self_mul_inv_one_sub {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) : (1 - W) * (1 - W)⁻¹ = 1 := by
  rw [hW.inv_one_sub_eq_geom_sum, hW.one_sub_mul_geom_sum]
/-- Every diagonal entry of $(I - W)^{-1}$ for a DAG edge-weight matrix $W$ equals $1$. -/
theorem IsDAGWeightMatrix.inv_one_sub_diag_eq_one {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) (i : Fin n) : ((1 - W)⁻¹) i i = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · rw [hW.inv_one_sub_eq_geom_sum, Matrix.sum_apply, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; exact hW.pow_diag_zero (Nat.one_le_iff_ne_zero.mpr hk0) i
    · simp [hn]
/-- Equivalence of the implicit linear structural equation $Y = W Y + \epsilon_Y$ and its
reduced-form solution $Y = (I - W)^{-1}\epsilon_Y$ for any DAG edge-weight matrix $W$. -/
theorem implicitSEM_eq_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) (Y ε_Y : Fin n → ℝ) :
    Y = W *ᵥ Y + ε_Y ↔ Y = (1 - W)⁻¹ *ᵥ ε_Y := by
  have hsub : (1 - W) *ᵥ Y = Y - W *ᵥ Y := by rw [sub_mulVec, one_mulVec]
  constructor
  · intro hY
    have h1 : (1 - W) *ᵥ Y = ε_Y := by
      rw [hsub]; ext i
      have hi := congr_fun hY i
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linarith
    calc
      Y = ((1 - W)⁻¹ * (1 - W)) *ᵥ Y := by rw [hW.inv_one_sub_mul_self, one_mulVec]
      _ = (1 - W)⁻¹ *ᵥ ((1 - W) *ᵥ Y) := by rw [← mulVec_mulVec]
      _ = (1 - W)⁻¹ *ᵥ ε_Y := by rw [h1]
  · intro hY
    have h1 : (1 - W) *ᵥ Y = ε_Y := by
      calc
        (1 - W) *ᵥ Y = (1 - W) *ᵥ ((1 - W)⁻¹ *ᵥ ε_Y) := by rw [hY]
        _ = ((1 - W) * (1 - W)⁻¹) *ᵥ ε_Y := by rw [mulVec_mulVec]
        _ = ε_Y := by rw [hW.self_mul_inv_one_sub, one_mulVec]
    rw [hsub] at h1; ext i
    have hi := congr_fun h1 i
    simp only [Pi.sub_apply] at hi; simp only [Pi.add_apply]; linarith
/-- The observable covariance matrix $\Sigma = (I - W)^{-1}\Omega (I - W)^{-T}$ induced by a DAG
edge-weight matrix $W$ and idiosyncratic noise covariance $\Omega$. -/
def implicitObsCov {n : ℕ} (W Ω : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ

theorem implicitObsCov_def {n : ℕ} (W Ω : Matrix (Fin n) (Fin n) ℝ) :
    implicitObsCov W Ω = (1 - W)⁻¹ * Ω * ((1 - W)⁻¹)ᵀ := by rfl
/-- If $W$ is a DAG edge-weight matrix and $\Omega$ is positive definite, then the implied
observable covariance $\Sigma = (I - W)^{-1}\Omega (I - W)^{-T}$ is positive definite. -/
theorem implicitObsCov_posDef {n : ℕ} {W Ω : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) (hΩ : Ω.PosDef) : (implicitObsCov W Ω).PosDef := by
  have hU : IsUnit ((1 - W)⁻¹) := Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit_one_sub
  have hstar : star ((1 - W)⁻¹) = ((1 - W)⁻¹)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [implicitObsCov, ← hstar]
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hU).mpr hΩ
/-- The second-moment (uncentered covariance) matrix $\mathbb{E}(Z Z^T)$ of a random vector
$Z : \Omega_{\mathrm{prob}} \to \iota \to \mathbb{R}$ under a measure $P$. -/
def secMomMat {Ω_prob ι : Type*} [MeasurableSpace Ω_prob]
    (P : MeasureTheory.Measure Ω_prob) (Z : Ω_prob → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ ω, Z ω i * Z ω j ∂P

theorem secMomMat_def {Ω_prob ι : Type*} [MeasurableSpace Ω_prob]
    (P : MeasureTheory.Measure Ω_prob) (Z : Ω_prob → ι → ℝ) :
    secMomMat P Z = Matrix.of fun i j ↦ ∫ ω, Z ω i * Z ω j ∂P := by rfl

@[simp]
theorem secMomMat_apply {Ω_prob ι : Type*} [MeasurableSpace Ω_prob]
    (P : MeasureTheory.Measure Ω_prob) (Z : Ω_prob → ι → ℝ) (i j : ι) :
    secMomMat P Z i j = ∫ ω, Z ω i * Z ω j ∂P := by rfl
/-- The second-moment matrix $\mathbb{E}(Z Z^T)$ is symmetric. -/
theorem secMomMat_isSymm {Ω_prob ι : Type*} [MeasurableSpace Ω_prob]
    (P : MeasureTheory.Measure Ω_prob) (Z : Ω_prob → ι → ℝ) :
    (secMomMat P Z).IsSymm := by
  ext i j
  simp only [transpose_apply, secMomMat_apply, mul_comm]
/-- Almost-everywhere equal random vectors have identical second-moment matrices. -/
theorem secMomMat_congr_ae {Ω_prob ι : Type*} [MeasurableSpace Ω_prob]
    {P : MeasureTheory.Measure Ω_prob} {Z₁ Z₂ : Ω_prob → ι → ℝ} (h : Z₁ =ᵐ[P] Z₂) :
    secMomMat P Z₁ = secMomMat P Z₂ := by
  ext i j
  simp only [secMomMat_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]
/-- The second-moment matrix $\mathbb{E}(Z Z^T)$ of any square-integrable random vector $Z$ is
positive semidefinite. -/
theorem secMomMat_posSemidef {Ω_prob ι : Type*} [MeasurableSpace Ω_prob] [Finite ι]
    (P : MeasureTheory.Measure Ω_prob) (Z : Ω_prob → ι → ℝ)
    (hZ : ∀ i : ι, MeasureTheory.MemLp (fun ω ↦ Z ω i) 2 P) :
    (secMomMat P Z).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (secMomMat_isSymm P Z)) fun x ↦ ?_
  have hterm : ∀ i j : ι,
      MeasureTheory.Integrable (fun ω ↦ (x i * Z ω i) * (x j * Z ω j)) P := fun i j ↦
    ((hZ i).const_mul (x i)).integrable_mul ((hZ j).const_mul (x j))
  have hsum : ∀ i : ι,
      MeasureTheory.Integrable (fun ω ↦ ∑ j : ι, (x i * Z ω i) * (x j * Z ω j)) P := fun i ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
  have hquad : star x ⬝ᵥ (secMomMat P Z *ᵥ x) = ∫ ω, (∑ i : ι, x i * Z ω i) ^ 2 ∂P := by
    have hpt : (fun ω ↦ (∑ i : ι, x i * Z ω i) ^ 2) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, (x i * Z ω i) * (x j * Z ω j) := by
      funext ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [hpt, MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hsum i)]
    simp only [star_trivial, dotProduct, mulVec, secMomMat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hterm i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (fun ω ↦ (x i * Z ω i) * (x j * Z ω j)) =
        fun ω ↦ (x i * x j) * (Z ω i * Z ω j) := by
      funext ω; ring
    rw [hmul, MeasureTheory.integral_const_mul]
    ring
  rw [hquad]
  exact MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg _
/-- Linear transformation law for second-moment matrices: for any matrix $A$ and square-integrable
random vector $Z$, $\mathbb{E}((A Z)(A Z)^T) = A \mathbb{E}(Z Z^T) A^T$. -/
theorem secMomMat_mulVec {Ω_prob ι κ : Type*} [MeasurableSpace Ω_prob] [Fintype κ]
    (P : MeasureTheory.Measure Ω_prob) (A : Matrix ι κ ℝ) (Z : Ω_prob → κ → ℝ)
    (hZ : ∀ k : κ, MeasureTheory.MemLp (fun ω ↦ Z ω k) 2 P) :
    secMomMat P (fun ω ↦ A *ᵥ Z ω) = A * secMomMat P Z * Aᵀ := by
  ext i j
  rw [secMomMat_apply, Matrix.mul_apply]
  have hterm : ∀ k l : κ,
      MeasureTheory.Integrable (fun ω ↦ A i k * (Z ω k * Z ω l) * A j l) P := fun k l ↦
    (((hZ k).integrable_mul (hZ l)).const_mul (A i k)).mul_const (A j l)
  have hsum : ∀ k : κ,
      MeasureTheory.Integrable (fun ω ↦ ∑ l : κ, A i k * (Z ω k * Z ω l) * A j l) P := fun k ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ hterm k l
  have hpt : (fun ω ↦ (A *ᵥ Z ω) i * (A *ᵥ Z ω) j) =
      fun ω ↦ ∑ k : κ, ∑ l : κ, A i k * (Z ω k * Z ω l) * A j l := by
    funext ω
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hpt, MeasureTheory.integral_finsetSum Finset.univ (fun k _ ↦ hsum k)]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun l _ ↦ hterm k l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul, secMomMat_apply]
/-- Covariance identity for the implicit linear SEM: if $Y = (I - W)^{-1} \epsilon_Y$ almost
everywhere and each component of $\epsilon_Y$ is square-integrable under $P$, then
$\mathbb{E}(Y Y^T) = (I - W)^{-1} \mathbb{E}(\epsilon_Y \epsilon_Y^T) (I - W)^{-T}$. -/
theorem implicitObsCov_eq_secMomMat {Ω_prob : Type*} [MeasurableSpace Ω_prob] {n : ℕ}
    (P : MeasureTheory.Measure Ω_prob) (W : Matrix (Fin n) (Fin n) ℝ)
    (Y ε_Y : Ω_prob → Fin n → ℝ)
    (hY : Y =ᵐ[P] fun ω ↦ (1 - W)⁻¹ *ᵥ ε_Y ω)
    (hε : ∀ i : Fin n, MeasureTheory.MemLp (fun ω ↦ ε_Y ω i) 2 P) :
    secMomMat P Y = implicitObsCov W (secMomMat P ε_Y) := by
  rw [secMomMat_congr_ae hY, secMomMat_mulVec P (1 - W)⁻¹ ε_Y hε, implicitObsCov_def]
/-- Structural-equation form of `implicitObsCov_eq_secMomMat`: if $W$ is a DAG edge-weight matrix,
$Y = W Y + \epsilon_Y$ almost everywhere, and $\epsilon_Y$ is componentwise square-integrable, then
$\mathbb{E}(Y Y^T) = (I - W)^{-1} \mathbb{E}(\epsilon_Y \epsilon_Y^T) (I - W)^{-T}$. -/
theorem implicitObsCov_eq_secMomMat_of_sem {Ω_prob : Type*} [MeasurableSpace Ω_prob] {n : ℕ}
    (P : MeasureTheory.Measure Ω_prob) {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsDAGWeightMatrix W)
    (Y ε_Y : Ω_prob → Fin n → ℝ)
    (hSEM : ∀ᵐ ω ∂P, Y ω = W *ᵥ Y ω + ε_Y ω)
    (hε : ∀ i : Fin n, MeasureTheory.MemLp (fun ω ↦ ε_Y ω i) 2 P) :
    secMomMat P Y = implicitObsCov W (secMomMat P ε_Y) := by
  refine implicitObsCov_eq_secMomMat P W Y ε_Y ?_ hε
  filter_upwards [hSEM] with ω hω
  exact (implicitSEM_eq_iff hW (Y ω) (ε_Y ω)).mp hω
/-- The bidirected positive definite cone
$\mathcal{C}_B = \{\Omega \in \mathbb{R}^{n \times n} \mid \Omega \succ 0,\;
\exists i \ne j,\; \Omega_{i,j} = \Omega_{j,i} \ne 0\}$. -/
def bidirectedPDCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Ω | Ω.PosDef ∧ ∃ i j : Fin n, i ≠ j ∧ Ω i j = Ω j i ∧ Ω i j ≠ 0}

@[simp]
theorem mem_bidirectedPDCone_iff {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ} :
    Ω ∈ bidirectedPDCone n ↔
      Ω.PosDef ∧ ∃ i j : Fin n, i ≠ j ∧ Ω i j = Ω j i ∧ Ω i j ≠ 0 := Iff.rfl
/-- Variables $i$ and $j$ are implicitly confounded under idiosyncratic covariance $\Omega$ if
$i \ne j$ and $\Omega_{i,j} = \Omega_{j,i} \ne 0$. -/
def HasImplicitConfounding {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : Prop :=
  i ≠ j ∧ Ω i j = Ω j i ∧ Ω i j ≠ 0

theorem hasImplicitConfounding_def {n : ℕ} (Ω : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    HasImplicitConfounding Ω i j ↔ i ≠ j ∧ Ω i j = Ω j i ∧ Ω i j ≠ 0 := Iff.rfl

/-- A positive definite matrix $\Omega$ belongs to $\mathcal{C}_B$ iff some pair $(i, j)$ satisfies
`HasImplicitConfounding Ω i j`. -/
theorem mem_bidirectedPDCone_iff_hasImplicitConfounding {n : ℕ} {Ω : Matrix (Fin n) (Fin n) ℝ} :
    Ω ∈ bidirectedPDCone n ↔ Ω.PosDef ∧ ∃ i j : Fin n, HasImplicitConfounding Ω i j := Iff.rfl

/-- The general joint parameter space
$\mathcal{S}_B = \{(W, \Omega) \mid \Omega \in \mathcal{C}_B \text{ and }
W \text{ is a DAG weight matrix}\}$. -/
def generalJointSpace (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  {p | p.2 ∈ bidirectedPDCone n ∧ IsDAGWeightMatrix p.1}

@[simp]
theorem mem_generalJointSpace_iff {n : ℕ}
    {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ} :
    p ∈ generalJointSpace n ↔ p.2 ∈ bidirectedPDCone n ∧ IsDAGWeightMatrix p.1 := Iff.rfl

/-- The ancestral-restricted joint parameter space $\mathcal{A}_B \subseteq \mathcal{S}_B$, where
any implicitly confounded pair $(i, j)$ with $\Omega_{i,j} \ne 0$ ($i \ne j$) satisfies
$[W^k]_{i,j} = [W^k]_{j,i} = 0$ for all $k \ge 1$. -/
def ancestralRestrictedJointSpace (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  {p | p ∈ generalJointSpace n ∧
    ∀ i j : Fin n, i ≠ j → p.2 i j ≠ 0 →
      ∀ k : ℕ, 1 ≤ k → (p.1 ^ k) i j = 0 ∧ (p.1 ^ k) j i = 0}

@[simp]
theorem mem_ancestralRestrictedJointSpace_iff {n : ℕ}
    {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ} :
    p ∈ ancestralRestrictedJointSpace n ↔
      p ∈ generalJointSpace n ∧
        ∀ i j : Fin n, i ≠ j → p.2 i j ≠ 0 →
          ∀ k : ℕ, 1 ≤ k → (p.1 ^ k) i j = 0 ∧ (p.1 ^ k) j i = 0 := Iff.rfl

/-- The resolvent formulation of the ancestral-restricted joint space $\mathcal{A}_B$, requiring
$[(I - W)^{-1}]_{i,j} = [(I - W)^{-1}]_{j,i} = 0$ whenever $i \ne j$ and $\Omega_{i,j} \ne 0$. -/
def ancestralRestrictedResolventSpace (n : ℕ) :
    Set (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  {p | p ∈ generalJointSpace n ∧
    ∀ i j : Fin n, i ≠ j → p.2 i j ≠ 0 →
      ((1 - p.1)⁻¹) i j = 0 ∧ ((1 - p.1)⁻¹) j i = 0}

@[simp]
theorem mem_ancestralRestrictedResolventSpace_iff {n : ℕ}
    {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ} :
    p ∈ ancestralRestrictedResolventSpace n ↔
      p ∈ generalJointSpace n ∧
        ∀ i j : Fin n, i ≠ j → p.2 i j ≠ 0 →
          ((1 - p.1)⁻¹) i j = 0 ∧ ((1 - p.1)⁻¹) j i = 0 := Iff.rfl

/-- The power-vanishing ancestral restriction implies the resolvent-vanishing restriction. -/
theorem ancestralRestrictedJointSpace_subset_resolvent (n : ℕ) :
    ancestralRestrictedJointSpace n ⊆ ancestralRestrictedResolventSpace n := by
  rintro ⟨W, Ω⟩ ⟨hgen, hpow⟩
  refine ⟨hgen, fun i j hij hΩ ↦ ?_⟩
  rw [hgen.2.inv_one_sub_eq_geom_sum, Matrix.sum_apply, Matrix.sum_apply]
  constructor
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hij]
    · exact (hpow i j hij hΩ k (Nat.one_le_iff_ne_zero.mpr hk0)).1
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hij.symm]
    · exact (hpow i j hij hΩ k (Nat.one_le_iff_ne_zero.mpr hk0)).2

private theorem pow_nonneg_of_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) : ∀ (k : ℕ) (i j : Fin n), 0 ≤ (W ^ k) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (pow_nonneg_of_nonneg hW k i m) (hW m j)

/-- When $W_{a,b} \ge 0$, the power-vanishing ancestral restriction is equivalent to the resolvent
restriction $[(I - W)^{-1}]_{i,j} = [(I - W)^{-1}]_{j,i} = 0$. -/
theorem ancestralRestrictedJointSpace_iff_resolvent_of_nonneg {n : ℕ}
    {p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ}
    (hnonneg : ∀ a b : Fin n, 0 ≤ p.1 a b) :
    p ∈ ancestralRestrictedJointSpace n ↔ p ∈ ancestralRestrictedResolventSpace n := by
  refine ⟨fun h ↦ ancestralRestrictedJointSpace_subset_resolvent n h, ?_⟩
  rcases p with ⟨W, Ω⟩
  rintro ⟨hgen, hres⟩
  refine ⟨hgen, fun i j hij hΩ k hk1 ↦ ?_⟩
  by_cases hkn : n ≤ k
  · rw [hgen.2.pow_eq_zero_of_le hkn]; simp
  · have hkn' : k ∈ Finset.range n := Finset.mem_range.mpr (not_le.mp hkn)
    have ⟨h1, h2⟩ := hres i j hij hΩ
    rw [hgen.2.inv_one_sub_eq_geom_sum, Matrix.sum_apply] at h1 h2
    exact ⟨(Finset.sum_eq_zero_iff_of_nonneg
        (fun m _ ↦ pow_nonneg_of_nonneg hnonneg m i j)).mp h1 k hkn',
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun m _ ↦ pow_nonneg_of_nonneg hnonneg m j i)).mp h2 k hkn'⟩

/-- The ancestral-restricted joint space $\mathcal{A}_B$ is contained in $\mathcal{S}_B$. -/
theorem ancestralRestrictedJointSpace_subset_generalJointSpace (n : ℕ) :
    ancestralRestrictedJointSpace n ⊆ generalJointSpace n := fun _ h ↦ h.1

/-- Resolvent form of Proposition 1: for $n \ge 2$, the resolvent ancestral-restricted joint space
does not cover the general joint space $\mathcal{S}_B$. -/
theorem generalJointSpace_diff_ancestralRestrictedResolvent_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (generalJointSpace n \ ancestralRestrictedResolventSpace n).Nonempty := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by have : (1 : ℕ) = 0 := congr_arg Fin.val h; omega
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = i₁ ∧ j = i₀ then 1 else 0
  have hWL : IsStrictlyLowerTriangular W := by
    intro i j hij
    have : ¬(i = i₁ ∧ j = i₀) := by rintro ⟨rfl, rfl⟩; have hle : (1 : ℕ) ≤ 0 := hij; omega
    simp [W, this]
  have hW_dag : IsDAGWeightMatrix W := hWL.isDAGWeightMatrix
  have hW_sq : W * W = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i₀
    · subst hk; simp [W, hi₁₀.symm]
    · simp [W, hk]
  have hinv_eq : (1 - W)⁻¹ = 1 + W := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hW_sq, add_zero]
    abel
  have hnegWL : IsStrictlyLowerTriangular (-W) := fun i j hij ↦ by simp [hWL i j hij]
  have hUnit : IsUnit (1 + W) := by
    simpa [sub_neg_eq_add] using hnegWL.isDAGWeightMatrix.isUnit_one_sub
  let Ω : Matrix (Fin n) (Fin n) ℝ := (1 + W) * 1 * (1 + W)ᵀ
  have hΩ_pd : Ω.PosDef := by
    have hstar : star (1 + W) = (1 + W)ᵀ := by
      rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    dsimp [Ω]; rw [← hstar]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hUnit).mpr Matrix.PosDef.one
  have hΩ_entry : Ω i₁ i₀ = 1 := by
    dsimp [Ω]; rw [Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single i₀]
    · have h10 : (1 : Matrix (Fin n) (Fin n) ℝ) i₁ i₀ = 0 := Matrix.one_apply_ne hi₁₀
      have h00 : W i₀ i₀ = 0 := hWL.diag_zero i₀
      have hW10 : W i₁ i₀ = 1 := by simp [W]
      simp [h10, h00, hW10]
    · intro k _ hk₀
      have h0 : W i₀ k = 0 := by simp [W, hi₁₀.symm]
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) i₀ k = 0 := Matrix.one_apply_ne hk₀.symm
      simp [Matrix.transpose_apply, h0, h1]
    · simp
  have hΩ_symm : Ω i₁ i₀ = Ω i₀ i₁ := by
    have hH := hΩ_pd.isHermitian
    rw [isHermitian_iff_isSymm] at hH
    exact congr_fun (congr_fun hH.symm i₁) i₀
  have hΩ_cone : Ω ∈ bidirectedPDCone n :=
    ⟨hΩ_pd, i₁, i₀, hi₁₀, hΩ_symm, by rw [hΩ_entry]; exact one_ne_zero⟩
  refine ⟨(W, Ω), ⟨⟨hΩ_cone, hW_dag⟩, ?_⟩⟩
  intro hR
  have hΩ_ne : (W, Ω).2 i₁ i₀ ≠ 0 := by change Ω i₁ i₀ ≠ 0; rw [hΩ_entry]; exact one_ne_zero
  have hres := (hR.2 i₁ i₀ hi₁₀ hΩ_ne).1
  change ((1 - W)⁻¹) i₁ i₀ = 0 at hres
  rw [hinv_eq, Matrix.add_apply, Matrix.one_apply_ne hi₁₀, zero_add] at hres
  have hW1_eq : W i₁ i₀ = 1 := by simp [W]
  linarith

/-- For $n \ge 2$, $\mathcal{S}_B \setminus \mathcal{A}_B \ne \emptyset$: the ancestral-restricted
joint space does not cover the general joint space. -/
theorem generalJointSpace_diff_ancestralRestricted_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (generalJointSpace n \ ancestralRestrictedJointSpace n).Nonempty := by
  obtain ⟨p, hp_gen, hp_not_res⟩ := generalJointSpace_diff_ancestralRestrictedResolvent_nonempty hn
  exact ⟨p, hp_gen, fun hpA ↦ hp_not_res (ancestralRestrictedJointSpace_subset_resolvent n hpA)⟩

/-! ### Section 2.1.1: Trek Monomials and the Trek Rule -/

/-- The product of directed edge weights along a length-$r$ vertex sequence
$p : \{0, \ldots, r\} \to V$ in the graph with adjacency matrix $W$. -/
def directedWalkWeight {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {r : ℕ}
    (p : Fin (r + 1) → Fin n) : ℝ :=
  ∏ s : Fin r, W (p s.castSucc) (p s.succ)

theorem directedWalkWeight_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {r : ℕ}
    (p : Fin (r + 1) → Fin n) :
    directedWalkWeight W p = ∏ s : Fin r, W (p s.castSucc) (p s.succ) := by rfl

@[simp]
theorem directedWalkWeight_zero {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin 1 → Fin n) : directedWalkWeight W p = 1 := by simp [directedWalkWeight]

@[simp]
theorem directedWalkWeight_snoc {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) {r : ℕ}
    (q : Fin (r + 1) → Fin n) (m : Fin n) :
    directedWalkWeight W (Fin.snoc q m) =
      directedWalkWeight W q * W (q (Fin.last r)) m := by
  simp only [directedWalkWeight, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

/-- The $(u, t)$ entry of $W^r$ equals the sum of `directedWalkWeight W p` over all length-$r$
vertex sequences $p : \mathrm{Fin}(r + 1) \to \mathrm{Fin}\,n$ with $p(0) = u$ and $p(r) = t$. -/
theorem matrix_pow_apply_eq_sum_walks {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (r : ℕ) (u t : Fin n),
      (W ^ r) u t =
        ∑ p : Fin (r + 1) → Fin n with p 0 = u ∧ p (Fin.last r) = t,
          directedWalkWeight W p
  | 0, u, t => by
      classical
      have hfilter :
          (Finset.univ.filter fun p : Fin 1 → Fin n ↦ p 0 = u ∧ p (Fin.last 0) = t) =
            if u = t then {fun _ ↦ u} else ∅ := by
        ext p
        simp only [Fin.last_zero, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hut
        · subst hut
          simp only [and_self, Finset.mem_singleton]
          exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h], fun h ↦ by rw [h]⟩
        · simp only [Finset.notMem_empty, iff_false, not_and]
          intro h1 h2; exact hut (h1.symm.trans h2)
      rw [pow_zero, hfilter]
      split_ifs with hut <;> simp [Matrix.one_apply, hut]
  | r + 1, u, t => by
      classical
      have hLHS : (W ^ (r + 1)) u t =
          ∑ x : Fin n, ∑ q : Fin (r + 1) → Fin n,
            (if q 0 = u ∧ q (Fin.last r) = x then directedWalkWeight W q * W x t else 0) := by
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [matrix_pow_apply_eq_sum_walks W r u x, Finset.sum_mul, ← Finset.sum_filter]
      have hRHS :
          (∑ p : Fin (r + 2) → Fin n with p 0 = u ∧ p (Fin.last (r + 1)) = t,
            directedWalkWeight W p) =
          ∑ m : Fin n, ∑ q : Fin (r + 1) → Fin n,
            (if q 0 = u ∧ m = t then
              directedWalkWeight W q * W (q (Fin.last r)) m
            else 0) := by
        refine (Finset.sum_filter _ _).trans ?_
        refine (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (r + 2) ↦ Fin n)
          (fun p ↦ if p 0 = u ∧ p (Fin.last (r + 1)) = t then
            directedWalkWeight W p else 0)).symm.trans ?_
        refine (Fintype.sum_prod_type _).trans ?_
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Fin.snocEquiv_apply, Fin.snoc_last, directedWalkWeight_snoc,
          Fin.snoc_apply_zero]
      refine hLHS.trans ?_
      let f : (Fin (r + 1) → Fin n) → Fin n → ℝ := fun q x ↦
        if q 0 = u then directedWalkWeight W q * W x t else 0
      calc
        ∑ x : Fin n, ∑ q : Fin (r + 1) → Fin n,
            (if q 0 = u ∧ q (Fin.last r) = x then directedWalkWeight W q * W x t else 0)
          = ∑ q : Fin (r + 1) → Fin n, ∑ x : Fin n,
              (if q (Fin.last r) = x then f q x else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
            dsimp [f]
            split_ifs <;> tauto
        _ = ∑ q : Fin (r + 1) → Fin n, f q (q (Fin.last r)) := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [Finset.sum_ite_eq]
            split_ifs with h
            · rfl
            · exact False.elim (h (Finset.mem_univ _))
        _ = ∑ m : Fin n, ∑ q : Fin (r + 1) → Fin n,
              (if q 0 = u ∧ m = t then
                directedWalkWeight W q * W (q (Fin.last r)) m
              else 0) := by
            rw [Finset.sum_eq_single t]
            · refine Finset.sum_congr rfl fun q _ ↦ ?_
              dsimp [f]
              split_ifs <;> tauto
            · intro m _ hmt
              refine Finset.sum_eq_zero fun q _ ↦ ?_
              split_ifs with h
              · exact False.elim (hmt h.2)
              · rfl
            · intro ht; exact False.elim (ht (Finset.mem_univ t))
        _ = ∑ p : Fin (r + 2) → Fin n with p 0 = u ∧ p (Fin.last (r + 1)) = t,
              directedWalkWeight W p := hRHS.symm

/-- The trek term $[W^{r_1}]_{u, t_1}\, \Omega_{t_1, t_2}\, [(W^T)^{r_2}]_{t_2, v}$ summing over all
treks between $u$ and $v$ of branch lengths $r_1, r_2$ and top pair $(t_1, t_2)$. -/
def trekTerm {n : ℕ} (W Ω : Matrix (Fin n) (Fin n) ℝ)
    (r₁ r₂ : ℕ) (u v t₁ t₂ : Fin n) : ℝ :=
  (W ^ r₁) u t₁ * Ω t₁ t₂ * ((Wᵀ) ^ r₂) t₂ v

theorem trekTerm_def {n : ℕ} (W Ω : Matrix (Fin n) (Fin n) ℝ)
    (r₁ r₂ : ℕ) (u v t₁ t₂ : Fin n) :
    trekTerm W Ω r₁ r₂ u v t₁ t₂ = (W ^ r₁) u t₁ * Ω t₁ t₂ * ((Wᵀ) ^ r₂) t₂ v := by rfl

/-- The trek monomial associated with a pair of directed walks $p$ (from top $p(r_1)$ to $u$) and
$q$ (from top $q(r_2)$ to $v$) in the DAG with edge-weight matrix $W$ and idiosyncratic covariance
$\Omega$. -/
def trekMonomial {n : ℕ} (W Ω : Matrix (Fin n) (Fin n) ℝ) {r₁ r₂ : ℕ}
    (p : Fin (r₁ + 1) → Fin n) (q : Fin (r₂ + 1) → Fin n) : ℝ :=
  directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) * directedWalkWeight W q

theorem trekMonomial_def {n : ℕ} (W Ω : Matrix (Fin n) (Fin n) ℝ) {r₁ r₂ : ℕ}
    (p : Fin (r₁ + 1) → Fin n) (q : Fin (r₂ + 1) → Fin n) :
    trekMonomial W Ω p q =
      directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) *
        directedWalkWeight W q := by rfl

/-- The trek rule: for any DAG edge-weight matrix $W$ and idiosyncratic noise covariance $\Omega$,
each entry $\Sigma_{u,v}$ of the observable covariance $\Sigma = (I - W)^{-1}\Omega (I - W)^{-T}$
is the finite sum of trek terms over branch lengths $0 \le r_1, r_2 < n$ and top vertices
$t_1, t_2 \in V$. -/
theorem implicitObsCov_apply_eq_trek_sum {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) (Ω : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    implicitObsCov W Ω u v =
      ∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n,
        ∑ t₁ : Fin n, ∑ t₂ : Fin n, trekTerm W Ω r₁ r₂ u v t₁ t₂ := by
  have hWT : (((1 - W)⁻¹)ᵀ) = ∑ r₂ ∈ Finset.range n, (Wᵀ) ^ r₂ := by
    rw [hW.inv_one_sub_eq_geom_sum, transpose_sum]
    refine Finset.sum_congr rfl fun r₂ _ ↦ by rw [transpose_pow]
  have hexpand : implicitObsCov W Ω =
      ∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n, (W ^ r₁ * Ω * (Wᵀ) ^ r₂) := by
    rw [implicitObsCov, hWT, hW.inv_one_sub_eq_geom_sum, Matrix.sum_mul, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r₁ _ ↦ by rw [Matrix.mul_sum]
  rw [hexpand, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; rfl

private theorem sum_filter_end_eq {n r : ℕ} (u : Fin n) (f : (Fin (r + 1) → Fin n) → ℝ) :
    ∑ t : Fin n, ∑ p : Fin (r + 1) → Fin n with p 0 = u ∧ p (Fin.last r) = t, f p =
      ∑ p : Fin (r + 1) → Fin n with p 0 = u, f p := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp0 : p 0 = u
  · simp [hp0]
  · simp [hp0]

/-- Walk-pair trek monomial form of the trek rule: for any DAG edge-weight matrix $W$ and
idiosyncratic covariance $\Omega$, $\Sigma_{u,v}$ equals the finite sum over branch lengths
$r_1, r_2 < n$ and walk pairs $(p, q)$ anchored at $p(0) = u$ and $q(0) = v$ of the trek monomial
`directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) * directedWalkWeight W q`. -/
theorem implicitObsCov_apply_eq_sum_trekMonomials {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsDAGWeightMatrix W) (Ω : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    implicitObsCov W Ω u v =
      ∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n,
        ∑ p : Fin (r₁ + 1) → Fin n with p 0 = u,
          ∑ q : Fin (r₂ + 1) → Fin n with q 0 = v,
            directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) *
              directedWalkWeight W q := by
  classical
  rw [implicitObsCov_apply_eq_trek_sum hW Ω u v]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hterm : ∀ t₁ t₂ : Fin n,
      trekTerm W Ω r₁ r₂ u v t₁ t₂ =
        ∑ p : Fin (r₁ + 1) → Fin n with p 0 = u ∧ p (Fin.last r₁) = t₁,
          ∑ q : Fin (r₂ + 1) → Fin n with q 0 = v ∧ q (Fin.last r₂) = t₂,
            directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) *
              directedWalkWeight W q := by
    intro t₁ t₂
    have hT : ((Wᵀ) ^ r₂) t₂ v = (W ^ r₂) v t₂ := by
      rw [← transpose_pow, Matrix.transpose_apply]
    rw [trekTerm_def, hT, matrix_pow_apply_eq_sum_walks W r₁ u t₁,
      matrix_pow_apply_eq_sum_walks W r₂ v t₂, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hp' : p (Fin.last r₁) = t₁ := (Finset.mem_filter.mp hp).2.2
    have hq' : q (Fin.last r₂) = t₂ := (Finset.mem_filter.mp hq).2.2
    rw [hp', hq']
  simp_rw [hterm]
  calc
    ∑ t₁ : Fin n, ∑ t₂ : Fin n,
        ∑ p : Fin (r₁ + 1) → Fin n with p 0 = u ∧ p (Fin.last r₁) = t₁,
          ∑ q : Fin (r₂ + 1) → Fin n with q 0 = v ∧ q (Fin.last r₂) = t₂,
            directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) *
              directedWalkWeight W q
      = ∑ t₁ : Fin n,
          ∑ p : Fin (r₁ + 1) → Fin n with p 0 = u ∧ p (Fin.last r₁) = t₁,
            ∑ t₂ : Fin n,
              ∑ q : Fin (r₂ + 1) → Fin n with q 0 = v ∧ q (Fin.last r₂) = t₂,
                directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) *
                  directedWalkWeight W q := by
        refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_comm
    _ = ∑ t₁ : Fin n,
          ∑ p : Fin (r₁ + 1) → Fin n with p 0 = u ∧ p (Fin.last r₁) = t₁,
            ∑ q : Fin (r₂ + 1) → Fin n with q 0 = v,
              directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) *
                directedWalkWeight W q := by
        refine Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun p _ ↦
          sum_filter_end_eq v _
    _ = ∑ p : Fin (r₁ + 1) → Fin n with p 0 = u,
          ∑ q : Fin (r₂ + 1) → Fin n with q 0 = v,
            directedWalkWeight W p * Ω (p (Fin.last r₁)) (q (Fin.last r₂)) *
              directedWalkWeight W q := sum_filter_end_eq u _

/-- In a DAG with edge-weight matrix $W$, any walk $p : \mathrm{Fin}(r + 1) \to \mathrm{Fin}\,n$
that repeats a vertex (i.e., is not injective) has zero directed walk weight. -/
theorem IsDAGWeightMatrix.directedWalkWeight_eq_zero_of_not_injective {n r : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsDAGWeightMatrix W)
    {p : Fin (r + 1) → Fin n} (hnot : ¬ Function.Injective p) :
    directedWalkWeight W p = 0 := by
  by_contra hne
  rcases hW with ⟨σ, L, hL, rfl⟩
  have hstep : ∀ s : Fin r, σ (p s.succ) < σ (p s.castSucc) := by
    intro s
    have hfac : (permMatrix σ * L * (permMatrix σ)ᵀ) (p s.castSucc) (p s.succ) ≠ 0 := by
      intro h0
      exact hne (Finset.prod_eq_zero (Finset.mem_univ s) h0)
    rw [permMatrix_conj_apply] at hfac
    exact not_le.mp fun hle ↦ hfac (hL _ _ hle)
  have hanti : StrictAnti (σ ∘ p) := by
    intro a b hab
    induction b using Fin.induction with
    | zero => exact False.elim (Fin.not_lt_zero a hab)
    | succ s ih =>
        have hle : a ≤ s.castSucc := Fin.le_castSucc_iff.mpr hab
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact hstep s
        · exact (hstep s).trans (ih hlt)
  exact hnot hanti.injective.of_comp

/-- Simple-path trek monomial form of the trek rule: in a DAG, non-injective walks contribute zero,
so $\Sigma_{u,v}$ equals the finite sum of `trekMonomial W Ω p q` restricted to pairs of injective
(simple) directed paths $(p, q)$ anchored at $p(0) = u$ and $q(0) = v$. -/
theorem implicitObsCov_apply_eq_sum_injective_trekMonomials {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsDAGWeightMatrix W)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n) :
    implicitObsCov W Ω u v =
      ∑ r₁ ∈ Finset.range n, ∑ r₂ ∈ Finset.range n,
        ∑ p : Fin (r₁ + 1) → Fin n with p 0 = u ∧ Function.Injective p,
          ∑ q : Fin (r₂ + 1) → Fin n with q 0 = v ∧ Function.Injective q,
            trekMonomial W Ω p q := by
  rw [implicitObsCov_apply_eq_sum_trekMonomials hW Ω u v]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp_rw [← trekMonomial_def]
  symm
  refine (Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)).trans
    (Finset.sum_congr rfl fun p _ ↦ Finset.sum_subset (fun q hq ↦ ?_) (fun q hq hnot ↦ ?_))
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hnot
    have hnotinj : ¬ Function.Injective p := fun hinj ↦ hnot ⟨hp, hinj⟩
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [trekMonomial_def, hW.directedWalkWeight_eq_zero_of_not_injective hnotinj, zero_mul,
      zero_mul]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact hq.1
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq hnot
    have hnotinj : ¬ Function.Injective q := fun hinj ↦ hnot ⟨hq, hinj⟩
    rw [trekMonomial_def, hW.directedWalkWeight_eq_zero_of_not_injective hnotinj, mul_zero]

/-! ### Section 2.3: Explicit Reformulation of Implicit Unobserved Confounders in SEM -/

/-- The induced observable idiosyncratic noise covariance
$\Omega = \Lambda \Sigma_\xi \Lambda^T + \Sigma_\epsilon$ in the explicit latent-confounder SEM. -/
def explicitIdioCov {J_O J_U : Type*} [Fintype J_U]
    (Λ : Matrix J_O J_U ℝ) (S_ξ : Matrix J_U J_U ℝ) (S_ε : Matrix J_O J_O ℝ) :
    Matrix J_O J_O ℝ :=
  Λ * S_ξ * Λᵀ + S_ε

theorem explicitIdioCov_def {J_O J_U : Type*} [Fintype J_U]
    (Λ : Matrix J_O J_U ℝ) (S_ξ : Matrix J_U J_U ℝ) (S_ε : Matrix J_O J_O ℝ) :
    explicitIdioCov Λ S_ξ S_ε = Λ * S_ξ * Λᵀ + S_ε := by rfl

/-- For any loading matrix $\Lambda$, positive semidefinite latent covariance
$\Sigma_\xi \succeq 0$, and positive definite observable error covariance $\Sigma_\epsilon \succ 0$,
the induced idiosyncratic covariance $\Omega = \Lambda \Sigma_\xi \Lambda^T + \Sigma_\epsilon$ is
positive definite. -/
theorem explicitIdioCov_posDef {J_O J_U : Type*} [Fintype J_U]
    (Λ : Matrix J_O J_U ℝ) {S_ξ : Matrix J_U J_U ℝ} {S_ε : Matrix J_O J_O ℝ}
    (hξ : S_ξ.PosSemidef) (hε : S_ε.PosDef) :
    (explicitIdioCov Λ S_ξ S_ε).PosDef := by
  have hΛ : (Λ * S_ξ * Λᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hξ.mul_mul_conjTranspose_same Λ
  exact Matrix.PosDef.posSemidef_add hΛ hε

/-- When $\xi$ and $\epsilon_O$ have mutually independent components with positive variances
$d_\xi > 0$ and $d_\epsilon > 0$, $\Omega = \Lambda\,\mathrm{diag}(d_\xi)\,\Lambda^T +
\mathrm{diag}(d_\epsilon)$ is positive definite. -/
theorem explicitIdioCov_diagonal_posDef {J_O J_U : Type*}
    [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (Λ : Matrix J_O J_U ℝ) {d_ξ : J_U → ℝ} {d_ε : J_O → ℝ}
    (hξ : ∀ u : J_U, 0 < d_ξ u) (hε : ∀ v : J_O, 0 < d_ε v) :
    (explicitIdioCov Λ (Matrix.diagonal d_ξ) (Matrix.diagonal d_ε)).PosDef :=
  explicitIdioCov_posDef Λ ((Matrix.PosDef.diagonal hξ).posSemidef) (Matrix.PosDef.diagonal hε)

/-- For a zero-mean square-integrable random vector $Z$, each diagonal entry of the second-moment
matrix equals the variance $\mathrm{Var}(Z_i)$. -/
theorem secMomMat_diag_eq_variance {Ω_prob ι : Type*} [MeasurableSpace Ω_prob]
    (P : MeasureTheory.Measure Ω_prob) (Z : Ω_prob → ι → ℝ)
    (hZ_mem : ∀ i : ι, MeasureTheory.MemLp (fun ω ↦ Z ω i) 2 P)
    (hZ_mean : ∀ i : ι, ∫ ω, Z ω i ∂P = 0) (i : ι) :
    secMomMat P Z i i = ProbabilityTheory.variance (fun ω ↦ Z ω i) P := by
  rw [secMomMat_apply, ProbabilityTheory.variance_of_integral_eq_zero
    (hZ_mem i).aemeasurable (hZ_mean i)]
  simp_rw [sq]

/-- For a zero-mean square-integrable random vector with mutually independent components on a
probability space, the second-moment matrix is diagonal with entries
$\mathbb{E}(Z_i^2) = \mathrm{Var}(Z_i)$. -/
theorem secMomMat_eq_diagonal_of_iIndepFun {Ω_prob ι : Type*} [MeasurableSpace Ω_prob]
    [DecidableEq ι] (P : MeasureTheory.Measure Ω_prob) [MeasureTheory.IsProbabilityMeasure P]
    (Z : Ω_prob → ι → ℝ)
    (hZ_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ Z ω i) P)
    (hZ_mem : ∀ i : ι, MeasureTheory.MemLp (fun ω ↦ Z ω i) 2 P)
    (hZ_mean : ∀ i : ι, ∫ ω, Z ω i ∂P = 0) :
    secMomMat P Z = Matrix.diagonal (fun i ↦ ∫ ω, (Z ω i) ^ 2 ∂P) := by
  ext i j
  rw [secMomMat_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij; simp_rw [sq]
  · have hcov0 : ProbabilityTheory.covariance (fun ω ↦ Z ω i) (fun ω ↦ Z ω j) P = 0 :=
      (hZ_indep.indepFun hij).covariance_eq_zero (hZ_mem i) (hZ_mem j)
    have hsub := ProbabilityTheory.covariance_eq_sub (hZ_mem i) (hZ_mem j)
    simp only [hcov0, hZ_mean i, zero_mul, sub_zero] at hsub
    exact hsub.symm

/-- For independent zero-mean square-integrable random vectors $\xi \perp \epsilon_O$, the
second-moment matrix of $\Lambda \xi + \epsilon_O$ decomposes as
$\Lambda \mathbb{E}(\xi \xi^T) \Lambda^T + \mathbb{E}(\epsilon_O \epsilon_O^T)$. -/
theorem secMomMat_explicitIdio_eq {Ω_prob J_O J_U : Type*} [MeasurableSpace Ω_prob]
    [Fintype J_U] (P : MeasureTheory.Measure Ω_prob)
    (Λ : Matrix J_O J_U ℝ) (ξ : Ω_prob → J_U → ℝ) (ε_O : Ω_prob → J_O → ℝ)
    (h_cross : ProbabilityTheory.IndepFun ξ ε_O P)
    (hξ_mem : ∀ u : J_U, MeasureTheory.MemLp (fun ω ↦ ξ ω u) 2 P)
    (hε_mem : ∀ v : J_O, MeasureTheory.MemLp (fun ω ↦ ε_O ω v) 2 P)
    (hξ_mean : ∀ u : J_U, ∫ ω, ξ ω u ∂P = 0) :
    secMomMat P (fun ω ↦ Λ *ᵥ ξ ω + ε_O ω) =
      explicitIdioCov Λ (secMomMat P ξ) (secMomMat P ε_O) := by
  have hΛξ_mem : ∀ v : J_O, MeasureTheory.MemLp (fun ω ↦ (Λ *ᵥ ξ ω) v) 2 P := fun v ↦ by
    have h := MeasureTheory.memLp_finsetSum (Finset.univ : Finset J_U) fun u _ ↦
      (hξ_mem u).const_mul (Λ v u)
    simpa [mulVec, dotProduct] using h
  have hcross_zero : ∀ (i j : J_O), ∫ ω, (Λ *ᵥ ξ ω) i * ε_O ω j ∂P = 0 := by
    intro i j
    have hpt : (fun ω ↦ (Λ *ᵥ ξ ω) i * ε_O ω j) =
        fun ω ↦ ∑ u : J_U, Λ i u * (ξ ω u * ε_O ω j) := by
      funext ω
      simp only [mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    have hu : ∀ u : J_U, MeasureTheory.Integrable (fun ω ↦ Λ i u * (ξ ω u * ε_O ω j)) P :=
      fun u ↦ ((hξ_mem u).integrable_mul (hε_mem j)).const_mul (Λ i u)
    rw [hpt, MeasureTheory.integral_finsetSum Finset.univ (fun u _ ↦ hu u)]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    have hind : ProbabilityTheory.IndepFun (fun ω ↦ ξ ω u) (fun ω ↦ ε_O ω j) P :=
      h_cross.comp (measurable_pi_apply u) (measurable_pi_apply j)
    rw [hind.integral_fun_mul_eq_mul_integral (hξ_mem u).aestronglyMeasurable
      (hε_mem j).aestronglyMeasurable, hξ_mean u, zero_mul, mul_zero]
  ext i j
  rw [secMomMat_apply, explicitIdioCov_def, Matrix.add_apply, ← secMomMat_mulVec P Λ ξ hξ_mem,
    secMomMat_apply, secMomMat_apply]
  have h11 : MeasureTheory.Integrable (fun ω ↦ (Λ *ᵥ ξ ω) i * (Λ *ᵥ ξ ω) j) P :=
    (hΛξ_mem i).integrable_mul (hΛξ_mem j)
  have h12 : MeasureTheory.Integrable (fun ω ↦ (Λ *ᵥ ξ ω) i * ε_O ω j) P :=
    (hΛξ_mem i).integrable_mul (hε_mem j)
  have h21 : MeasureTheory.Integrable (fun ω ↦ (Λ *ᵥ ξ ω) j * ε_O ω i) P :=
    (hΛξ_mem j).integrable_mul (hε_mem i)
  have h22 : MeasureTheory.Integrable (fun ω ↦ ε_O ω i * ε_O ω j) P :=
    (hε_mem i).integrable_mul (hε_mem j)
  have h112 : MeasureTheory.Integrable
      (fun ω ↦ (Λ *ᵥ ξ ω) i * (Λ *ᵥ ξ ω) j + (Λ *ᵥ ξ ω) i * ε_O ω j) P := h11.add h12
  have h212 : MeasureTheory.Integrable
      (fun ω ↦ (Λ *ᵥ ξ ω) j * ε_O ω i + ε_O ω i * ε_O ω j) P := h21.add h22
  have hpt : (fun ω ↦ (Λ *ᵥ ξ ω + ε_O ω) i * (Λ *ᵥ ξ ω + ε_O ω) j) =
      fun ω ↦ ((Λ *ᵥ ξ ω) i * (Λ *ᵥ ξ ω) j + (Λ *ᵥ ξ ω) i * ε_O ω j) +
        ((Λ *ᵥ ξ ω) j * ε_O ω i + ε_O ω i * ε_O ω j) := by
    funext ω; simp only [Pi.add_apply]; ring
  rw [hpt, MeasureTheory.integral_add h112 h212,
    MeasureTheory.integral_add h11 h12, MeasureTheory.integral_add h21 h22,
    hcross_zero i j, hcross_zero j i, add_zero, zero_add]

/-- Probability-space Lemma 1: for zero-mean square-integrable random vectors $\xi$ and
$\epsilon_O$ with mutually independent components, $\xi \perp \epsilon_O$, and strictly positive
error variances $\mathbb{E}([\epsilon_O]_v^2) > 0$, both second-moment matrices are diagonal
($\mathbb{E}(\xi\xi^T) \succeq 0$ and $\mathbb{E}(\epsilon_O\epsilon_O^T) \succ 0$), and
$\Omega = \mathbb{E}((\Lambda\xi + \epsilon_O)(\Lambda\xi + \epsilon_O)^T) =
\Lambda\mathbb{E}(\xi\xi^T)\Lambda^T + \mathbb{E}(\epsilon_O\epsilon_O^T)$ is positive definite. -/
theorem explicitIdioCov_posDef_of_indep {Ω_prob J_O J_U : Type*} [MeasurableSpace Ω_prob]
    [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (P : MeasureTheory.Measure Ω_prob) [MeasureTheory.IsProbabilityMeasure P]
    (Λ : Matrix J_O J_U ℝ) (ξ : Ω_prob → J_U → ℝ) (ε_O : Ω_prob → J_O → ℝ)
    (hξ_indep : ProbabilityTheory.iIndepFun (fun u ω ↦ ξ ω u) P)
    (hε_indep : ProbabilityTheory.iIndepFun (fun v ω ↦ ε_O ω v) P)
    (h_cross : ProbabilityTheory.IndepFun ξ ε_O P)
    (hξ_mem : ∀ u : J_U, MeasureTheory.MemLp (fun ω ↦ ξ ω u) 2 P)
    (hε_mem : ∀ v : J_O, MeasureTheory.MemLp (fun ω ↦ ε_O ω v) 2 P)
    (hξ_mean : ∀ u : J_U, ∫ ω, ξ ω u ∂P = 0)
    (hε_mean : ∀ v : J_O, ∫ ω, ε_O ω v ∂P = 0)
    (hε_pos : ∀ v : J_O, 0 < ∫ ω, (ε_O ω v) ^ 2 ∂P) :
    secMomMat P ξ = Matrix.diagonal (fun u ↦ ∫ ω, (ξ ω u) ^ 2 ∂P) ∧
      (secMomMat P ξ).PosSemidef ∧
      secMomMat P ε_O = Matrix.diagonal (fun v ↦ ∫ ω, (ε_O ω v) ^ 2 ∂P) ∧
      (secMomMat P ε_O).PosDef ∧
      secMomMat P (fun ω ↦ Λ *ᵥ ξ ω + ε_O ω) =
        explicitIdioCov Λ (secMomMat P ξ) (secMomMat P ε_O) ∧
      (secMomMat P (fun ω ↦ Λ *ᵥ ξ ω + ε_O ω)).PosDef := by
  have hξ_diag := secMomMat_eq_diagonal_of_iIndepFun P ξ hξ_indep hξ_mem hξ_mean
  have hε_diag := secMomMat_eq_diagonal_of_iIndepFun P ε_O hε_indep hε_mem hε_mean
  have hξ_psd : (secMomMat P ξ).PosSemidef := by
    rw [hξ_diag]
    exact Matrix.PosSemidef.diagonal fun u ↦ MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg _
  have hε_pd : (secMomMat P ε_O).PosDef := by
    rw [hε_diag]
    exact Matrix.PosDef.diagonal hε_pos
  have hdecomp := secMomMat_explicitIdio_eq P Λ ξ ε_O h_cross hξ_mem hε_mem hξ_mean
  have hpd : (secMomMat P (fun ω ↦ Λ *ᵥ ξ ω + ε_O ω)).PosDef := by
    rw [hdecomp]
    exact explicitIdioCov_posDef Λ hξ_psd hε_pd
  exact ⟨hξ_diag, hξ_psd, hε_diag, hε_pd, hdecomp, hpd⟩

/-- Proof-nuance witness: when $|J_U| < |J_O|$, the latent Gram term $\Lambda \Sigma_\xi \Lambda^T$
is positive semidefinite but need not be positive definite (e.g., for $J_O = \mathrm{Fin}\,2$,
$J_U = \mathrm{Fin}\,1$, $\Lambda = [1, 1]^T$, $\Sigma_\xi = 1$), whereas adding
$\Sigma_\epsilon \succ 0$ still yields positive definiteness of
$\Lambda \Sigma_\xi \Lambda^T + \Sigma_\epsilon$. -/
theorem explicitLatentGram_posSemidef_not_posDef_witness :
    (!![(1 : ℝ); 1] * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (!![(1 : ℝ); 1])ᵀ).PosSemidef ∧
      ¬ (!![(1 : ℝ); 1] * (1 : Matrix (Fin 1) (Fin 1) ℝ) * (!![(1 : ℝ); 1])ᵀ).PosDef ∧
      (explicitIdioCov !![(1 : ℝ); 1] (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  let Λ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  have hpsd : (Λ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Λᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).posSemidef.mul_mul_conjTranspose_same Λ
  have hnotpd : ¬ (Λ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Λᵀ).PosDef := by
    intro hpd
    let x : Fin 2 → ℝ := ![1, -1]
    have hx : x ≠ 0 := by
      intro h0
      have := congr_fun h0 0
      norm_num [x] at this
    have hpos := hpd.dotProduct_mulVec_pos hx
    have hzero : star x ⬝ᵥ ((Λ * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Λᵀ) *ᵥ x) = 0 := by
      simp [Λ, x, dotProduct, mulVec, Fin.sum_univ_two]
    linarith
  exact ⟨hpsd, hnotpd, explicitIdioCov_posDef Λ Matrix.PosDef.one.posSemidef Matrix.PosDef.one⟩

/-- Remark after Lemma 1: the explicit idiosyncratic covariance parameterization
$\Lambda \Lambda^T + \varepsilon I$ spans the entire cone of symmetric positive definite matrices.
Every positive definite matrix $M$ admits a representation `explicitIdioCov Λ 1 (ε • 1) = M` with
$\varepsilon > 0$. -/
theorem exists_explicitIdioCov_eq_of_posDef {J_O : Type*} [Fintype J_O] [DecidableEq J_O]
    {M : Matrix J_O J_O ℝ} (hM : M.PosDef) :
    ∃ (Λ : Matrix J_O J_O ℝ) (ε : ℝ),
      0 < ε ∧ explicitIdioCov Λ (1 : Matrix J_O J_O ℝ) (ε • 1) = M := by
  by_cases hne : Nonempty J_O
  · have hH : M.IsHermitian := hM.isHermitian
    let lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
    have hlmin_pos : 0 < lmin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i
    let ε : ℝ := lmin / 2
    have hε_pos : 0 < ε := half_pos hlmin_pos
    have hsub_nonneg : ∀ i : J_O, 0 ≤ hH.eigenvalues i - ε := fun i ↦ by
      have hle : lmin ≤ hH.eigenvalues i := Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)
      have hε_le : ε ≤ lmin := half_le_self hlmin_pos.le
      linarith
    let U : Matrix J_O J_O ℝ := (hH.eigenvectorUnitary : Matrix J_O J_O ℝ)
    have hUU : U * Uᵀ = 1 := by
      have hmem := (Matrix.mem_unitaryGroup_iff).mp hH.eigenvectorUnitary.prop
      simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hmem
    let D : Matrix J_O J_O ℝ := Matrix.diagonal fun i ↦ Real.sqrt (hH.eigenvalues i - ε)
    refine ⟨U * D, ε, hε_pos, ?_⟩
    have hDT : Dᵀ = D := Matrix.diagonal_transpose _
    have hD_mul : D * D = Matrix.diagonal fun i ↦ hH.eigenvalues i - ε := by
      dsimp [D]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hsub_nonneg i)
    have hspec : U * Matrix.diagonal hH.eigenvalues * Uᵀ = M := by
      have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
        Function.comp_def] using hs.symm
    have hε_id : ε • (1 : Matrix J_O J_O ℝ) = U * Matrix.diagonal (fun _ : J_O ↦ ε) * Uᵀ := by
      have hdiag : Matrix.diagonal (fun _ : J_O ↦ ε) = ε • (1 : Matrix J_O J_O ℝ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    calc
      explicitIdioCov (U * D) (1 : Matrix J_O J_O ℝ) (ε • 1)
          = U * D * (U * D)ᵀ + ε • 1 := by rw [explicitIdioCov_def, Matrix.mul_one]
      _ = U * (D * D) * Uᵀ + U * Matrix.diagonal (fun _ : J_O ↦ ε) * Uᵀ := by
            rw [transpose_mul, hDT, hε_id]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ hH.eigenvalues i - ε) +
            Matrix.diagonal (fun _ : J_O ↦ ε)) * Uᵀ := by
            rw [hD_mul, Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
            congr 2; ext i j; by_cases h : i = j <;> simp [h]
      _ = M := hspec
  · have hEmpty : IsEmpty J_O := not_nonempty_iff.mp hne
    refine ⟨0, 1, zero_lt_one, ?_⟩
    ext i; exact hEmpty.elim i

/-- The confounder loading condition requiring every unobserved confounder $u \in J_U$ to have
nonzero direct loading onto at least two distinct observable variables $v_1 \ne v_2$ in $J_O$. -/
def IsConfounderLoading {J_O J_U : Type*} (Λ : Matrix J_O J_U ℝ) : Prop :=
  ∀ u : J_U, ∃ v₁ v₂ : J_O, v₁ ≠ v₂ ∧ Λ v₁ u ≠ 0 ∧ Λ v₂ u ≠ 0

theorem isConfounderLoading_def {J_O J_U : Type*} (Λ : Matrix J_O J_U ℝ) :
    IsConfounderLoading Λ ↔
      ∀ u : J_U, ∃ v₁ v₂ : J_O, v₁ ≠ v₂ ∧ Λ v₁ u ≠ 0 ∧ Λ v₂ u ≠ 0 := Iff.rfl

/-- Substituting $\epsilon_Y' = \Lambda \xi + \epsilon_O$ reformulates the explicit structural
equation $Y_O = W_o Y_O + \Lambda \xi + \epsilon_O$ into $Y_O = W_o Y_O + \epsilon_Y'$. -/
theorem explicitSEM_to_implicitSEM {J_O J_U : Type*} [Fintype J_O] [Fintype J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (Y_O ε_O : J_O → ℝ) (ξ : J_U → ℝ) :
    Y_O = W_o *ᵥ Y_O + Λ *ᵥ ξ + ε_O ↔ Y_O = W_o *ᵥ Y_O + (Λ *ᵥ ξ + ε_O) := by
  rw [add_assoc]

/-- Off-diagonal entries of $\Omega = \Lambda\,\mathrm{diag}(d_\xi)\,\Lambda^T +
\mathrm{diag}(d_\epsilon)$ for $v_1 \ne v_2$ equal
$\sum_{u \in J_U} \Lambda_{v_1, u}\, d_\xi(u)\, \Lambda_{v_2, u}$. -/
theorem explicitIdioCov_diagonal_apply_ne {J_O J_U : Type*}
    [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    (Λ : Matrix J_O J_U ℝ) (d_ξ : J_U → ℝ) (d_ε : J_O → ℝ)
    {v₁ v₂ : J_O} (hne : v₁ ≠ v₂) :
    explicitIdioCov Λ (Matrix.diagonal d_ξ) (Matrix.diagonal d_ε) v₁ v₂ =
      ∑ u : J_U, Λ v₁ u * d_ξ u * Λ v₂ u := by
  rw [explicitIdioCov, Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, add_zero,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mul_diagonal]; rfl

/-- When there is a single unobserved confounder ($|J_U| = 1$), `IsConfounderLoading Λ` with
$d_\xi > 0$ and $d_\epsilon > 0$ guarantees $\Omega \in \mathcal{C}_B$. -/
theorem explicitIdioCov_mem_bidirectedPDCone_of_unique {n : ℕ} {J_U : Type*}
    [Fintype J_U] [DecidableEq J_U] [Unique J_U]
    (Λ : Matrix (Fin n) J_U ℝ) {d_ξ : J_U → ℝ} {d_ε : Fin n → ℝ}
    (hΛ : IsConfounderLoading Λ)
    (hξ : ∀ u : J_U, 0 < d_ξ u) (hε : ∀ v : Fin n, 0 < d_ε v) :
    explicitIdioCov Λ (Matrix.diagonal d_ξ) (Matrix.diagonal d_ε) ∈ bidirectedPDCone n := by
  have hpd := explicitIdioCov_diagonal_posDef Λ hξ hε
  obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ := hΛ default
  refine ⟨hpd, v₁, v₂, hne, ?_, ?_⟩
  · have hH := hpd.isHermitian
    rw [isHermitian_iff_isSymm] at hH
    exact congr_fun (congr_fun hH.symm v₁) v₂
  · rw [explicitIdioCov_diagonal_apply_ne Λ d_ξ d_ε hne, Fintype.sum_unique]
    exact mul_ne_zero (mul_ne_zero hv₁ (hξ default).ne') hv₂

/-- When all loadings are nonnegative ($\Lambda_{v,u} \ge 0$) and $J_U$ is nonempty,
`IsConfounderLoading Λ` with $d_\xi > 0$ and $d_\epsilon > 0$ guarantees
$\Omega \in \mathcal{C}_B$. -/
theorem explicitIdioCov_mem_bidirectedPDCone_of_nonneg {n : ℕ} {J_U : Type*}
    [Fintype J_U] [DecidableEq J_U] [Nonempty J_U]
    (Λ : Matrix (Fin n) J_U ℝ) {d_ξ : J_U → ℝ} {d_ε : Fin n → ℝ}
    (hΛ : IsConfounderLoading Λ) (hΛ_nonneg : ∀ v u, 0 ≤ Λ v u)
    (hξ : ∀ u : J_U, 0 < d_ξ u) (hε : ∀ v : Fin n, 0 < d_ε v) :
    explicitIdioCov Λ (Matrix.diagonal d_ξ) (Matrix.diagonal d_ε) ∈ bidirectedPDCone n := by
  have hpd := explicitIdioCov_diagonal_posDef Λ hξ hε
  let u₀ : J_U := Classical.arbitrary J_U
  obtain ⟨v₁, v₂, hne, hv₁, hv₂⟩ := hΛ u₀
  refine ⟨hpd, v₁, v₂, hne, ?_, ?_⟩
  · have hH := hpd.isHermitian
    rw [isHermitian_iff_isSymm] at hH
    exact congr_fun (congr_fun hH.symm v₁) v₂
  · rw [explicitIdioCov_diagonal_apply_ne Λ d_ξ d_ε hne]
    have hpos : 0 < ∑ u : J_U, Λ v₁ u * d_ξ u * Λ v₂ u := by
      refine Finset.sum_pos' (fun u _ ↦ ?_) ⟨u₀, Finset.mem_univ u₀, ?_⟩
      · exact mul_nonneg (mul_nonneg (hΛ_nonneg v₁ u) (hξ u).le) (hΛ_nonneg v₂ u)
      · have h1 : 0 < Λ v₁ u₀ := lt_of_le_of_ne (hΛ_nonneg v₁ u₀) (Ne.symm hv₁)
        have h2 : 0 < Λ v₂ u₀ := lt_of_le_of_ne (hΛ_nonneg v₂ u₀) (Ne.symm hv₂)
        exact mul_pos (mul_pos h1 (hξ u₀)) h2
    exact hpos.ne'

/-- Counterexample loading matrix $\Lambda = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ for two
observables and two latent confounders with orthogonal columns. -/
def counterexampleLambda : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]

theorem counterexampleLambda_def :
    counterexampleLambda = !![(1 : ℝ), 1; 1, -1] := by rfl

/-- Multi-confounder off-diagonal cancellation counterexample:
`counterexampleLambda` satisfies `IsConfounderLoading counterexampleLambda` and $\Sigma_\xi = I_2$,
$\Sigma_\epsilon = I_2$ are positive definite diagonal matrices, yet
$\Omega' = \Lambda I_2 \Lambda^T + I_2 = 3 I_2 \notin \mathcal{C}_B$. -/
theorem prop_explicit_dgp_counterexample :
    IsConfounderLoading counterexampleLambda ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      explicitIdioCov counterexampleLambda 1 1 = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      explicitIdioCov counterexampleLambda 1 1 ∉ bidirectedPDCone 2 := by
  have hload : IsConfounderLoading counterexampleLambda := by
    intro u; fin_cases u
    · refine ⟨0, 1, by decide, by simp [counterexampleLambda], by simp [counterexampleLambda]⟩
    · refine ⟨0, 1, by decide, by simp [counterexampleLambda], by simp [counterexampleLambda]⟩
  have hcov :
      explicitIdioCov counterexampleLambda 1 1 = (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [explicitIdioCov, counterexampleLambda, Matrix.vecHead, Matrix.vecTail] <;> norm_num
  refine ⟨hload, Matrix.PosDef.one, hcov, ?_⟩
  rw [hcov, mem_bidirectedPDCone_iff]
  rintro ⟨_, i, j, hne, _, hne0⟩
  have h0 : ((3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j = 0 := by simp [hne]
  exact hne0 h0

/-- Standing-hypothesis non-vacuity witness for the explicit confounder DGP:
`Λ = !![1; 1]`, `d_ξ = 1`, `d_ε = 1` satisfy `IsConfounderLoading Λ`, strict positivity of
component variances, and `explicitIdioCov Λ (Matrix.diagonal d_ξ) (Matrix.diagonal d_ε) ∈
bidirectedPDCone 2`. -/
theorem prop_explicit_dgp_standing_nonempty :
    ∃ (Λ : Matrix (Fin 2) (Fin 1) ℝ) (d_ξ : Fin 1 → ℝ) (d_ε : Fin 2 → ℝ),
      IsConfounderLoading Λ ∧ (∀ u, 0 < d_ξ u) ∧ (∀ v, 0 < d_ε v) ∧
        explicitIdioCov Λ (Matrix.diagonal d_ξ) (Matrix.diagonal d_ε) ∈ bidirectedPDCone 2 := by
  let Λ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
  have hΛ : IsConfounderLoading Λ := fun u ↦ by
    fin_cases u
    exact ⟨0, 1, by decide, by simp [Λ], by simp [Λ]⟩
  refine ⟨Λ, fun _ ↦ 1, fun _ ↦ 1, hΛ, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, ?_⟩
  exact explicitIdioCov_mem_bidirectedPDCone_of_unique Λ hΛ
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_one)

/-- The global block adjacency matrix
$W' = \begin{bmatrix} W_o & \Lambda \\ 0 & 0 \end{bmatrix}$ on $J_O \oplus J_U$. -/
def explicitBlockAdj {J_O J_U : Type*}
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ) :
    Matrix (J_O ⊕ J_U) (J_O ⊕ J_U) ℝ :=
  Matrix.fromBlocks W_o Λ 0 0

theorem explicitBlockAdj_def {J_O J_U : Type*}
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ) :
    explicitBlockAdj W_o Λ = Matrix.fromBlocks W_o Λ 0 0 := by rfl

/-- Block SEM reformulation: the joint block system
$\begin{pmatrix} Y_O \\ \xi \end{pmatrix} = W' \begin{pmatrix} Y_O \\ \xi \end{pmatrix} +
\begin{pmatrix} \epsilon_O \\ \xi \end{pmatrix}$ holds iff
$Y_O = W_o Y_O + \Lambda \xi + \epsilon_O$. -/
theorem explicitBlockSEM_iff {J_O J_U : Type*} [Fintype J_O] [Fintype J_U]
    (W_o : Matrix J_O J_O ℝ) (Λ : Matrix J_O J_U ℝ)
    (Y_O ε_O : J_O → ℝ) (ξ : J_U → ℝ) :
    Sum.elim Y_O ξ =
      explicitBlockAdj W_o Λ *ᵥ Sum.elim Y_O ξ + Sum.elim ε_O ξ ↔
    Y_O = W_o *ᵥ Y_O + Λ *ᵥ ξ + ε_O := by
  rw [explicitBlockAdj, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero]
  constructor
  · intro h; ext v
    have hv := congr_fun h (Sum.inl v)
    simpa [Pi.add_apply, add_assoc] using hv
  · intro h; ext (v | u)
    · have hv := congr_fun h v
      simpa [Pi.add_apply, add_assoc] using hv
    · simp

/-- For a partitioned adjacency matrix
$W' = \begin{bmatrix} W_{OO} & W_{OU} \\ W_{UO} & W_{UU} \end{bmatrix}$,
the lower latent rows vanish ($W_{UO} = 0$ and $W_{UU} = 0$) iff every latent confounder
$u \in J_U$ is a source vertex with no incoming edges in $W'$. -/
theorem explicitDAG_zero_latent_rows_iff_source {J_O J_U : Type*}
    (W_OO : Matrix J_O J_O ℝ) (W_OU : Matrix J_O J_U ℝ)
    (W_UO : Matrix J_U J_O ℝ) (W_UU : Matrix J_U J_U ℝ) :
    (W_UO = 0 ∧ W_UU = 0) ↔
      ∀ (u : J_U) (z : J_O ⊕ J_U),
        Matrix.fromBlocks W_OO W_OU W_UO W_UU (Sum.inr u) z = 0 := by
  constructor
  · rintro ⟨rfl, rfl⟩ u (v | u') <;> simp
  · intro h
    exact ⟨Matrix.ext fun u v ↦ h u (Sum.inl v), Matrix.ext fun u u' ↦ h u (Sum.inr u')⟩

/-- For a partitioned adjacency matrix $W'$, the lower latent rows vanish ($W_{UO} = 0$ and
$W_{UU} = 0$) iff every nonzero directed edge $W'_{x,y} \ne 0$ has its head $x$ in the observable
partition $J_O$. -/
theorem explicitDAG_zero_latent_rows_iff_edges_into_obs {J_O J_U : Type*}
    (W_OO : Matrix J_O J_O ℝ) (W_OU : Matrix J_O J_U ℝ)
    (W_UO : Matrix J_U J_O ℝ) (W_UU : Matrix J_U J_U ℝ) :
    (W_UO = 0 ∧ W_UU = 0) ↔
      ∀ x y : J_O ⊕ J_U,
        Matrix.fromBlocks W_OO W_OU W_UO W_UU x y ≠ 0 → ∃ v : J_O, x = Sum.inl v := by
  rw [explicitDAG_zero_latent_rows_iff_source W_OO W_OU W_UO W_UU]
  constructor
  · intro h x y hne
    rcases x with v | u
    · exact ⟨v, rfl⟩
    · exact False.elim (hne (h u y))
  · intro h u z
    by_contra hne
    obtain ⟨v, hv⟩ := h (Sum.inr u) z hne
    exact Sum.inr_ne_inl hv

/-- When $W_{OO} = 0$ and the latent incoming rows vanish, every nonzero entry of
$W' = \mathrm{explicitBlockAdj}\, 0\, \Lambda$ is a bipartite directed edge from $J_U$ to $J_O$. -/
theorem explicitBlockAdj_zero_bipartite {J_O J_U : Type*}
    (Λ : Matrix J_O J_U ℝ) {x y : J_O ⊕ J_U}
    (hne : explicitBlockAdj (0 : Matrix J_O J_O ℝ) Λ x y ≠ 0) :
    (∃ v : J_O, x = Sum.inl v) ∧ (∃ u : J_U, y = Sum.inr u) := by
  rcases x with v | u <;> rcases y with v' | u'
  · exact False.elim (hne rfl)
  · exact ⟨⟨v, rfl⟩, ⟨u', rfl⟩⟩
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)

/-- Sharp bipartite characterization (Corollary 1): every nonzero entry of a partitioned adjacency
matrix `fromBlocks W_OO W_OU W_UO W_UU` is a directed edge from $J_U$ to $J_O$ iff
$W_{OO} = 0 \land W_{UO} = 0 \land W_{UU} = 0$. -/
theorem explicitDAG_bipartite_iff {J_O J_U : Type*}
    (W_OO : Matrix J_O J_O ℝ) (W_OU : Matrix J_O J_U ℝ)
    (W_UO : Matrix J_U J_O ℝ) (W_UU : Matrix J_U J_U ℝ) :
    (W_OO = 0 ∧ W_UO = 0 ∧ W_UU = 0) ↔
      ∀ x y : J_O ⊕ J_U, Matrix.fromBlocks W_OO W_OU W_UO W_UU x y ≠ 0 →
        (∃ v : J_O, x = Sum.inl v) ∧ (∃ u : J_U, y = Sum.inr u) := by
  constructor
  · rintro ⟨rfl, rfl, rfl⟩ x y hne
    exact explicitBlockAdj_zero_bipartite W_OU hne
  · intro h
    refine ⟨Matrix.ext fun i j ↦ ?_, Matrix.ext fun u v ↦ ?_, Matrix.ext fun u u' ↦ ?_⟩
    · by_contra hne; exact Sum.inl_ne_inr (h (Sum.inl i) (Sum.inl j) hne).2.choose_spec
    · by_contra hne; exact Sum.inr_ne_inl (h (Sum.inr u) (Sum.inl v) hne).1.choose_spec
    · by_contra hne; exact Sum.inr_ne_inl (h (Sum.inr u) (Sum.inr u') hne).1.choose_spec

/-- Counterexample to Bullet (3) of Corollary 1 (`sem_explicit_reformulate.tex:82-91`): for
$J_O = \mathrm{Fin}\,2$, $J_U = \mathrm{Fin}\,1$, DAG $W_o = \bigl(\begin{smallmatrix}0 & 0\\
1 & 0\end{smallmatrix}\bigr)$, and confounder loading $\Lambda = (1, 1)^T$, the latent rows
vanish and $\xi$ is a source vertex, yet `explicitBlockAdj W_o Λ` has an intra-$J_O$ edge and is
not bipartite across $(J_O, J_U)$. -/
theorem coro_explicit_dag_bipartite_counterexample :
    let W_o : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    let Λ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]
    IsDAGWeightMatrix W_o ∧ IsConfounderLoading Λ ∧
      (∀ (u : Fin 1) (z : Fin 2 ⊕ Fin 1), explicitBlockAdj W_o Λ (Sum.inr u) z = 0) ∧
      ¬ (∀ x y : Fin 2 ⊕ Fin 1, explicitBlockAdj W_o Λ x y ≠ 0 →
          ((∃ v : Fin 2, x = Sum.inl v) ∧ (∃ u : Fin 1, y = Sum.inr u)) ∨
          ((∃ u : Fin 1, x = Sum.inr u) ∧ (∃ v : Fin 2, y = Sum.inl v))) := by
  refine ⟨?_, fun u ↦ ⟨0, 1, by decide, by fin_cases u; simp, by fin_cases u; simp⟩,
    fun u z ↦ by cases z <;> rfl, fun hbip ↦ ?_⟩
  · exact IsStrictlyLowerTriangular.isDAGWeightMatrix (by
      rw [isStrictlyLowerTriangular_def]
      intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
  · rcases hbip (Sum.inl 1) (Sum.inl 0) (by simp [explicitBlockAdj_def]) with
      ⟨_, ⟨_, hu⟩⟩ | ⟨⟨_, hu⟩, _⟩
    · exact Sum.inl_ne_inr hu
    · exact Sum.inl_ne_inr hu

/-- Resolvent of the explicit block adjacency matrix: when $I - W_o$ is invertible,
$(I - W')^{-1} = \begin{bmatrix} (I - W_o)^{-1} & (I - W_o)^{-1}\Lambda \\ 0 & I \end{bmatrix}$
for $W' = \mathrm{explicitBlockAdj}\, W_o\, \Lambda$. -/
theorem inv_one_sub_explicitBlockAdj {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {W_o : Matrix J_O J_O ℝ} (Λ : Matrix J_O J_U ℝ) (hWo : IsUnit (1 - W_o)) :
    (1 - explicitBlockAdj W_o Λ)⁻¹ =
      Matrix.fromBlocks (1 - W_o)⁻¹ ((1 - W_o)⁻¹ * Λ) 0 1 := by
  have hmul : (1 - W_o) * (1 - W_o)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (1 - W_o) (Matrix.isUnit_iff_isUnit_det (1 - W_o) |>.mp hWo)
  have h11 : (1 - W_o)⁻¹ - W_o * (1 - W_o)⁻¹ = 1 := by
    simpa [Matrix.sub_mul, Matrix.one_mul] using hmul
  have h12 : (1 - W_o)⁻¹ * Λ - (W_o * ((1 - W_o)⁻¹ * Λ) + Λ) = 0 := by
    have h := congr_arg (· * Λ) h11
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc] at h
    rw [← sub_sub, h, sub_self]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.sub_mul, Matrix.one_mul, explicitBlockAdj_def, Matrix.fromBlocks_multiply,
    sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_one, neg_zero, ← sub_eq_add_neg,
    h11, h12, Matrix.fromBlocks_one]

/-- General block covariance identity for the explicit SEM $Y' = W' Y' + \epsilon'$ with
block-diagonal noise covariance $\mathrm{diag}(\Sigma_\epsilon, \Sigma_\xi)$:
$(I - W')^{-1}\,\mathrm{diag}(\Sigma_\epsilon, \Sigma_\xi)\,(I - W')^{-T}$ has blocks
$(I - W_o)^{-1}(\Lambda \Sigma_\xi \Lambda^T + \Sigma_\epsilon)(I - W_o)^{-T}$,
$(I - W_o)^{-1}\Lambda \Sigma_\xi$, $\Sigma_\xi \Lambda^T (I - W_o)^{-T}$, and $\Sigma_\xi$. -/
theorem explicitBlockCov_blocks_general {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {W_o : Matrix J_O J_O ℝ} (Λ : Matrix J_O J_U ℝ)
    (S_ε : Matrix J_O J_O ℝ) (S_ξ : Matrix J_U J_U ℝ) (hWo : IsUnit (1 - W_o)) :
    (1 - explicitBlockAdj W_o Λ)⁻¹ *
      Matrix.fromBlocks S_ε 0 0 S_ξ *
      ((1 - explicitBlockAdj W_o Λ)⁻¹)ᵀ =
      Matrix.fromBlocks
        ((1 - W_o)⁻¹ * explicitIdioCov Λ S_ξ S_ε * ((1 - W_o)⁻¹)ᵀ)
        ((1 - W_o)⁻¹ * Λ * S_ξ)
        (S_ξ * Λᵀ * ((1 - W_o)⁻¹)ᵀ)
        S_ξ := by
  rw [inv_one_sub_explicitBlockAdj Λ hWo]
  simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, transpose_one, transpose_zero,
    transpose_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul,
    Matrix.mul_one]
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, rfl, by simp [Matrix.mul_assoc], rfl⟩
  rw [explicitIdioCov_def, Matrix.mul_add, Matrix.add_mul, add_comm]
  simp [Matrix.mul_assoc]

/-- Standardized block covariance identity for the explicit SEM with unit idiosyncratic noise
covariances $\Sigma_\epsilon = I$ and $\Sigma_\xi = I$:
$(I - W')^{-1} (I - W')^{-T}$ has blocks
$(I - W_o)^{-1}(I + \Lambda\Lambda^T)(I - W_o)^{-T}$, $(I - W_o)^{-1}\Lambda$,
$\Lambda^T (I - W_o)^{-T}$, and $I$. -/
theorem explicitBlockCov_blocks {J_O J_U : Type*}
    [Fintype J_O] [Fintype J_U] [DecidableEq J_O] [DecidableEq J_U]
    {W_o : Matrix J_O J_O ℝ} (Λ : Matrix J_O J_U ℝ) (hWo : IsUnit (1 - W_o)) :
    (1 - explicitBlockAdj W_o Λ)⁻¹ *
      Matrix.fromBlocks (1 : Matrix J_O J_O ℝ) 0 0 (1 : Matrix J_U J_U ℝ) *
      ((1 - explicitBlockAdj W_o Λ)⁻¹)ᵀ =
      Matrix.fromBlocks
        ((1 - W_o)⁻¹ * (1 + Λ * Λᵀ) * ((1 - W_o)⁻¹)ᵀ)
        ((1 - W_o)⁻¹ * Λ)
        (Λᵀ * ((1 - W_o)⁻¹)ᵀ)
        1 := by
  rw [explicitBlockCov_blocks_general Λ 1 1 hWo]
  simp [explicitIdioCov_def, add_comm]

end Papers.arxiv_2503_09194

end
