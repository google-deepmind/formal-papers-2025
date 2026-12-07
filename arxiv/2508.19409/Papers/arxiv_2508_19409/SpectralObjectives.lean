module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Wei, Alec Dektor, Chungen Shen,
   Zaiwen Wen, Chao Yang, "Numerical Optimization for Tensor Disentanglement", arXiv:2508.19409,
   https://arxiv.org/abs/2508.19409v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SchattenNorm
public import Papers.arxiv_2508_19409.TensorOperators
public import TauCeti.Analysis.Matrix.Entropy

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Tensor Disentanglement: Spectral Costs, Threshold Discrepancy, and Entanglement Entropies

This module formalizes Equations (2.1)–(2.7) of Section 2 (*Problem Formulation and Notation*) of
Wei, Dektor, Shen, Wen, and Yang (`arXiv:2508.19409v1`, *Numerical Optimization for Tensor
Disentanglement*).

## Main declarations

* **Singular-value tail $c_k(Q)$, Frobenius conservation, and spectral cost $f(Q)$**:
  `Papers.arxiv_2508_19409.svTailCost`,
  `Papers.arxiv_2508_19409.svTailCost_eq_zero_iff_rank_le`,
  `Papers.arxiv_2508_19409.sum_sq_singularValues_disentangleMap_mul_of_transpose_mul_self`,
  `Papers.arxiv_2508_19409.spectralDisentangleCost`,
  `Papers.arxiv_2508_19409.exists_isMinOn_spectralDisentangleCost`.
* **Thresholded quadratic $\phi_\mu$ repair and $2 \times 2 \times 2 \times 2$ counterexamples**:
  `Papers.arxiv_2508_19409.paperThresholdFun`, `Papers.arxiv_2508_19409.tailThresholdFun`,
  `Papers.arxiv_2508_19409.spectralDisentangleCost_tailThresholdFun_eq_svTailCost`,
  `Papers.arxiv_2508_19409.spectralDisentangleCost_paperThresholdFun_eq_norm_sq_sub_svTailCost`,
  `Papers.arxiv_2508_19409.not_exists_threshold_between_singularValues`,
  `Papers.arxiv_2508_19409.paperThresholdFun_counterexample_value`,
  `Papers.arxiv_2508_19409.paperThresholdFun_counterexample_order_reversal`.
* **von Neumann & Rényi-$\alpha$ entanglement entropies and nuclear-norm bridge**:
  `Papers.arxiv_2508_19409.vonNeumannDisentangleCost`,
  `Papers.arxiv_2508_19409.vonNeumannDisentangleCost_eq_vonNeumannEntropy_transpose_mul`,
  `Papers.arxiv_2508_19409.renyiDisentangleEntropy`,
  `Papers.arxiv_2508_19409.isMinOn_renyiDisentangleEntropy_iff`,
  `Papers.arxiv_2508_19409.spectralDisentangleCost_half_eq_nuclearNorm`.

## Source correspondence

* Equation (2.1): `svTailCost` and its rank-$k$ / thin-SVD properties.
* Equation (2.2):
  `sum_sq_singularValues_disentangleMap_mul_of_transpose_mul_self`,
  `sum_sq_singularValues_disentangleMap_mul_of_mem_orthogonalGroup`.
* Equations (2.3)–(2.4):
  `spectralDisentangleCost`, `exists_isMinOn_spectralDisentangleCost`.
* Equation (2.5): `paperThresholdFun`, `tailThresholdFun`, and repaired
  threshold identities.
* Equation (2.6): `vonNeumannDisentangleCost` and its identification
  with `Matrix.vonNeumannEntropy`.
* Equation (2.7) (`\label{eqn:renyi}` and line 218): `renyiDisentangleEntropy`,
  `isMinOn_renyiDisentangleEntropy_iff`, `spectralDisentangleCost_half_eq_nuclearNorm`.

## Formalization Notes

In `arXiv:2508.19409v1`, Section 2, Equation (2.5) (`\label{eq:Heaviside}`, lines 195–205),
$\phi_\mu(t) = 0$ for $t \le \mu$ and $t^2$ for $t > \mu$ is stated for $\sigma_k < \mu <
\sigma_{k+1}$ as yielding an objective equivalent to $c_k(Q)$ in Equation (2.1). Under the
nonincreasing singular-value ordering $\sigma_1 \ge \dots \ge \sigma_m$ of Equation (2.1), no real
$\mu$ satisfies $\sigma_k < \mu < \sigma_{k+1}$ (`not_exists_threshold_between_singularValues`),
and for $\sigma_{k+1} \le \mu < \sigma_k$ the literal `paperThresholdFun` evaluates to
$\|X\|_F^2 - c_k(Q)$ rather than $c_k(Q)$, reversing the optimization order on $O(lr)$
(`paperThresholdFun_counterexample_value`, `paperThresholdFun_counterexample_order_reversal`).
Swapping the branches (`tailThresholdFun`) recovers $c_k(Q)$
(`spectralDisentangleCost_tailThresholdFun_eq_svTailCost`).
-/

public section

namespace Papers.arxiv_2508_19409

open scoped Matrix Kronecker InnerProductSpace

/-! ### 1. Singular-Value Tail $c_k(Q)$, Frobenius Conservation, and Spectral Cost $f(Q)$ -/

section SpectralObjectives

private lemma mem_unitaryGroup_iff_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} : U ∈ Matrix.unitaryGroup ι ℝ ↔ U ∈ Matrix.orthogonalGroup ι ℝ := Iff.rfl

/-- Reindexing rows and columns of a real matrix along bijections preserves singular values. -/
theorem singularValues_toEuclideanLin_reindex {m n m' n' : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype m'] [Fintype n'] [DecidableEq n']
    (em : m ≃ m') (en : n ≃ n') (A : Matrix m n ℝ) :
    (Matrix.toEuclideanLin (Matrix.reindex em en A)).singularValues =
      (Matrix.toEuclideanLin A).singularValues := by
  let um : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ em
  let un : EuclideanSpace ℝ n' ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ en.symm
  have hcomp : Matrix.toEuclideanLin (Matrix.reindex em en A) =
      um.toLinearIsometry.toLinearMap ∘ₗ Matrix.toEuclideanLin A ∘ₗ
        un.toLinearEquiv.toLinearMap := by
    ext x i'
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearMap.comp_apply,
      LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, um, un,
      LinearIsometryEquiv.piLpCongrLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]
    exact Fintype.sum_equiv en.symm _ (fun j ↦ A (em.symm i') j * x.ofLp (en j)) fun _ ↦ by simp
  have hun : Matrix.toEuclideanLin A ∘ₗ un.toLinearEquiv.toLinearMap =
      Matrix.toEuclideanLin A ∘ₗ (un : EuclideanSpace ℝ n' →ₗ[ℝ] EuclideanSpace ℝ n) := rfl
  rw [hcomp, hun, LinearMap.singularValues_linearIsometry_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]

private lemma sum_range_min_singularValues_eq_sum_fin {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (Y : Matrix ι κ ℝ) (g : ℝ → ℝ) (hg0 : g 0 = 0) :
    ∑ i ∈ Finset.range (min (Fintype.card ι) (Fintype.card κ)),
        g ((Matrix.toEuclideanLin Y).singularValues i) =
      ∑ i : Fin (Fintype.card κ), g ((Matrix.toEuclideanLin Y).singularValues i) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ g ((Matrix.toEuclideanLin Y).singularValues i))
    (Fintype.card κ)]
  refine Finset.sum_subset (Finset.range_subset_range.mpr (min_le_right _ _)) fun i hi hnot ↦ ?_
  have hge : Fintype.card ι ≤ i := by
    have hlt : i < Fintype.card κ := Finset.mem_range.mp hi
    have hnlt : ¬ i < min (Fintype.card ι) (Fintype.card κ) := Finset.mem_range.not.mp hnot
    omega
  rw [LinearMap.singularValues_of_finrank_le_right _
    (by simpa only [finrank_euclideanSpace] using hge), hg0]

open scoped Matrix.Norms.Frobenius in
private lemma sum_sq_singularValues_eq_norm_sq {l c r b : ℕ}
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    ∑ i ∈ Finset.range (min (l * c) (r * b)),
        ((Matrix.toEuclideanLin Y).singularValues i) ^ 2 = ‖Y‖ ^ 2 := by
  have h1 := sum_range_min_singularValues_eq_sum_fin Y (fun t ↦ t ^ 2) (by simp)
  simp only [Fintype.card_prod, Fintype.card_fin] at h1
  rw [h1, ← Matrix.schattenNorm_two_sq Y, Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
    RCLike.re_to_real, ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    real_inner_self_eq_norm_sq]

open scoped Matrix.Norms.Frobenius in
private lemma norm_mul_of_transpose_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Q : Matrix ι ι ℝ} (hQ : Qᵀ * Q = 1) (X : Matrix ι κ ℝ) : ‖Q * X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul]

section
variable {l r b c : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- Sum of the $m = \min(lc, rb)$ squared singular values of $\mathbf{A}(X)$ equals $\|X\|_F^2$. -/
theorem sum_sq_singularValues_disentangleMap (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ∑ i ∈ Finset.range (min (l * c) (r * b)),
        ((Matrix.toEuclideanLin (disentangleMap l r b c X)).singularValues i) ^ 2 = ‖X‖ ^ 2 := by
  rw [sum_sq_singularValues_eq_norm_sq, norm_disentangleMap]

open scoped Matrix.Norms.Frobenius in
/-- Left multiplication by $Q$ with $Q^\top Q = I$ preserves $\|\mathbf{A}(Q X)\|_F$. -/
theorem norm_disentangleMap_mul_of_transpose_mul_self
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ‖disentangleMap l r b c (Q * X)‖ = ‖disentangleMap l r b c X‖ := by
  rw [norm_disentangleMap, norm_disentangleMap, norm_mul_of_transpose_mul_self hQ]

open scoped Matrix.Norms.Frobenius in
/-- **Frobenius singular-value conservation**: if $Q^\top Q = I$, then
$\sum_{i=1}^m \sigma_i^2(\mathbf{A}(QX)) = \sum_{i=1}^m \sigma_i^2(\mathbf{A}(X))$. -/
theorem sum_sq_singularValues_disentangleMap_mul_of_transpose_mul_self
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ∑ i ∈ Finset.range (min (l * c) (r * b)),
        ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) ^ 2 =
      ∑ i ∈ Finset.range (min (l * c) (r * b)),
        ((Matrix.toEuclideanLin (disentangleMap l r b c X)).singularValues i) ^ 2 := by
  rw [sum_sq_singularValues_disentangleMap, sum_sq_singularValues_disentangleMap,
    norm_mul_of_transpose_mul_self hQ]

/-- Orthogonal-group form of squared singular-value conservation for $Q \in O(lr)$. -/
theorem sum_sq_singularValues_disentangleMap_mul_of_mem_orthogonalGroup
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ∑ i ∈ Finset.range (min (l * c) (r * b)),
        ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) ^ 2 =
      ∑ i ∈ Finset.range (min (l * c) (r * b)),
        ((Matrix.toEuclideanLin (disentangleMap l r b c X)).singularValues i) ^ 2 :=
  sum_sq_singularValues_disentangleMap_mul_of_transpose_mul_self
    ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ) X

/-- **Singular-value tail cost** $c_k(Q) = \sum_{i=k+1}^m \sigma_i^2(\mathbf{A}(QX))$ measuring the
squared Frobenius error of rank-$k$ truncation across the `(l, c) | (r, b)` cut. -/
@[expose] noncomputable def svTailCost (k : ℕ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico k (min (l * c) (r * b)),
    ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) ^ 2

/-- Definitional expansion of `svTailCost`. -/
theorem svTailCost_def (k : ℕ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    svTailCost k X Q = ∑ i ∈ Finset.Ico k (min (l * c) (r * b)),
      ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) ^ 2 := rfl

/-- The singular-value tail cost $c_k(Q)$ is nonnegative. -/
theorem svTailCost_nonneg (k : ℕ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : 0 ≤ svTailCost k X Q :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- At `k = 0`, `svTailCost 0 X Q` equals $\|\mathbf{A}(QX)\|_F^2$. -/
theorem svTailCost_zero_rank (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    svTailCost 0 X Q = ‖disentangleMap l r b c (Q * X)‖ ^ 2 := by
  rw [svTailCost_def, Nat.Ico_zero_eq_range, sum_sq_singularValues_eq_norm_sq]

/-- When `min (l * c) (r * b) ≤ k`, `svTailCost k X Q = 0`. -/
theorem svTailCost_of_ge {k : ℕ} (hk : min (l * c) (r * b) ≤ k)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : svTailCost k X Q = 0 := by
  rw [svTailCost_def, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

/-- `svTailCost k X Q` is antitone in the truncation rank `k`. -/
theorem svTailCost_antitone {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : svTailCost k₂ X Q ≤ svTailCost k₁ X Q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk) fun _ _ _ ↦ sq_nonneg _

/-- Exact disentangling characterization: `svTailCost k X Q = 0 ↔ rank(A(QX)) ≤ k`. -/
theorem svTailCost_eq_zero_iff_rank_le (k : ℕ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    svTailCost k X Q = 0 ↔ (disentangleMap l r b c (Q * X)).rank ≤ k := by
  let Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ := disentangleMap l r b c (Q * X)
  have hrank_eq : Y.rank = Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin Y)) :=
    Matrix.rank_eq_finrank_range_toEuclideanLin Y
  have hrank_le : Y.rank ≤ min (l * c) (r * b) :=
    le_min (by simpa [Fintype.card_prod] using Matrix.rank_le_card_height Y)
      (by simpa [Fintype.card_prod] using Matrix.rank_le_card_width Y)
  rw [svTailCost_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ ?_, fun hk i hi ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hi : k ∈ Finset.Ico k (min (l * c) (r * b)) :=
      Finset.mem_Ico.mpr ⟨le_rfl, lt_of_lt_of_le hlt hrank_le⟩
    have hpos : 0 < (Matrix.toEuclideanLin Y).singularValues k := by
      rwa [LinearMap.singularValues_pos_iff_lt_finrank_range, ← hrank_eq]
    exact hpos.ne' (sq_eq_zero_iff.mp (h k hi))
  · rw [sq_eq_zero_iff, LinearMap.singularValues_eq_zero_iff_le_finrank_range, ← hrank_eq]
    exact hk.trans (Finset.mem_Ico.mp hi).1

/-- Left-invariance of `svTailCost` under local Kronecker factors $(Q_l \otimes Q_r) Q$. -/
theorem svTailCost_kronecker_mul_left (k : ℕ)
    {Q_l : Matrix (Fin l) (Fin l) ℝ} {Q_r : Matrix (Fin r) (Fin r) ℝ}
    (hQl : Q_l ∈ Matrix.orthogonalGroup (Fin l) ℝ) (hQr : Q_r ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    svTailCost k X ((Q_l ⊗ₖ Q_r) * Q) = svTailCost k X Q := by
  simp only [svTailCost_def, Matrix.mul_assoc, singularValues_disentangleMap_kronecker_mul hQl hQr]

/-- Local Kronecker orthogonal invariance `svTailCost k X (Q_l ⊗ₖ Q_r) = svTailCost k X 1`. -/
theorem svTailCost_kronecker_mul (k : ℕ)
    {Q_l : Matrix (Fin l) (Fin l) ℝ} {Q_r : Matrix (Fin r) (Fin r) ℝ}
    (hQl : Q_l ∈ Matrix.orthogonalGroup (Fin l) ℝ) (hQr : Q_r ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    svTailCost k X (Q_l ⊗ₖ Q_r) = svTailCost k X 1 := by
  simpa only [Matrix.mul_one] using svTailCost_kronecker_mul_left k hQl hQr X 1

/-- Agreement of `svTailCost` with any ordered thin SVD `S` of reindexed $\mathbf{A}(QX)$. -/
theorem svTailCost_eq_sum_of_isOrderedThinSVD (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    {S : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    (hS : S.IsOrderedThinSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))) :
    svTailCost k X Q = ∑ i : Fin (min (l * c) (r * b)), if k ≤ i.1 then S.s i ^ 2 else 0 := by
  have hs (i : Fin (min (l * c) (r * b))) :
      S.s i = (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i := by
    rw [hS.singularValues_eq i, singularValues_toEuclideanLin_reindex]
  simp_rw [hs]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ if k ≤ i then
      ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) ^ 2 else 0)
    (min (l * c) (r * b)), Finset.sum_ite, Finset.sum_const_zero, add_zero, svTailCost_def]
  congr 1; ext i; simp [Finset.mem_Ico, Finset.mem_range, and_comm]

/-- **General spectral disentangle objective** $f(Q) = \sum_{i=1}^m \phi(\sigma_i(\mathbf{A}(QX)))$
for $m = \min(lc, rb)$ and scalar profile $\phi : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def spectralDisentangleCost (φ : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : ℝ :=
  ∑ i ∈ Finset.range (min (l * c) (r * b)),
    φ ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i)

/-- Definitional expansion of `spectralDisentangleCost`. -/
theorem spectralDisentangleCost_def (φ : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    spectralDisentangleCost φ X Q = ∑ i ∈ Finset.range (min (l * c) (r * b)),
      φ ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) := rfl

/-- Agreement of `spectralDisentangleCost` with any ordered thin SVD `S` of reindexed
$\mathbf{A}(QX)$. -/
theorem spectralDisentangleCost_eq_sum_of_isOrderedThinSVD (φ : ℝ → ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    {S : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b))}
    (hS : S.IsOrderedThinSVD
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap l r b c (Q * X)))) :
    spectralDisentangleCost φ X Q = ∑ i : Fin (min (l * c) (r * b)), φ (S.s i) := by
  have hs (i : Fin (min (l * c) (r * b))) :
      S.s i = (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i := by
    rw [hS.singularValues_eq i, singularValues_toEuclideanLin_reindex]
  simp_rw [hs]
  exact (Fin.sum_univ_eq_sum_range
    (fun i ↦ φ ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i))
    (min (l * c) (r * b))).symm

/-- Left-invariance of `spectralDisentangleCost` under $(Q_l \otimes Q_r) Q$. -/
theorem spectralDisentangleCost_kronecker_mul_left (φ : ℝ → ℝ)
    {Q_l : Matrix (Fin l) (Fin l) ℝ} {Q_r : Matrix (Fin r) (Fin r) ℝ}
    (hQl : Q_l ∈ Matrix.orthogonalGroup (Fin l) ℝ) (hQr : Q_r ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    spectralDisentangleCost φ X ((Q_l ⊗ₖ Q_r) * Q) = spectralDisentangleCost φ X Q := by
  simp only [spectralDisentangleCost_def, Matrix.mul_assoc,
    singularValues_disentangleMap_kronecker_mul hQl hQr]

/-- Local Kronecker orthogonal invariance `spectralDisentangleCost φ X (Q_l ⊗ₖ Q_r) =
spectralDisentangleCost φ X 1`. -/
theorem spectralDisentangleCost_kronecker_mul (φ : ℝ → ℝ)
    {Q_l : Matrix (Fin l) (Fin l) ℝ} {Q_r : Matrix (Fin r) (Fin r) ℝ}
    (hQl : Q_l ∈ Matrix.orthogonalGroup (Fin l) ℝ) (hQr : Q_r ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    spectralDisentangleCost φ X (Q_l ⊗ₖ Q_r) = spectralDisentangleCost φ X 1 := by
  simpa only [Matrix.mul_one] using spectralDisentangleCost_kronecker_mul_left φ hQl hQr X 1

open scoped Matrix.Norms.Frobenius in
private lemma continuous_singularValues_disentangleMap
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (i : ℕ) :
    Continuous fun Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
      (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i := by
  rcases lt_or_ge i (min (l * c) (r * b)) with hi | hi
  · have hcard : i < min (Fintype.card (Fin r × Fin b)) (Fintype.card (Fin l × Fin c)) := by
      simpa only [Fintype.card_prod, Fintype.card_fin, min_comm] using hi
    let idx : Fin (min (Fintype.card (Fin r × Fin b)) (Fintype.card (Fin l × Fin c))) := ⟨i, hcard⟩
    have hlip : LipschitzWith 1 (fun Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ ↦
        (Matrix.toEuclideanLin Y).singularValues idx) := by
      refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      have hle := Finset.single_le_sum
        (f := fun j : Fin (min (Fintype.card (Fin r × Fin b)) (Fintype.card (Fin l × Fin c))) ↦
          ((Matrix.toEuclideanLin A).singularValues j -
            (Matrix.toEuclideanLin B).singularValues j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx)
      have hsq := hle.trans
        (Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq A B)
      exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg _))
    have hdis : Continuous fun Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
        disentangleMap l r b c (Q * X) := by
      refine continuous_pi fun ⟨il, ic⟩ ↦ continuous_pi fun ⟨ir, ib⟩ ↦ ?_
      simp only [disentangleMap_apply, Matrix.mul_apply]; fun_prop
    exact hlip.continuous.comp hdis
  · have hzero : (fun Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
        (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) = fun _ ↦ 0 := by
      ext Q; rcases le_total (l * c) (r * b) with hle | hle
      · have hlc : l * c ≤ i := by omega
        exact LinearMap.singularValues_of_finrank_le_right _
          (by simpa [Fintype.card_prod] using hlc)
      · have hrb : r * b ≤ i := by omega
        exact LinearMap.singularValues_of_finrank_le _ (by simpa [Fintype.card_prod] using hrb)
    rw [hzero]; exact continuous_const

/-- Continuity of `spectralDisentangleCost φ X` whenever `φ` is continuous on `[0, ∞)`. -/
theorem continuous_spectralDisentangleCost {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ici 0))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    Continuous (spectralDisentangleCost φ X) := by
  suffices ∀ s : Finset ℕ, Continuous fun Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ ↦
      ∑ i ∈ s, φ ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) from
    this (Finset.range (min (l * c) (r * b)))
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (hφ.comp_continuous (continuous_singularValues_disentangleMap X i)
      fun _ ↦ LinearMap.singularValues_nonneg _ i).add ih

/-- **Existence of an optimal orthogonal disentangler**: if `φ` is continuous on `[0, ∞)`,
`spectralDisentangleCost φ X` attains a global minimum on $O(lr)$. -/
theorem exists_isMinOn_spectralDisentangleCost {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Ici 0))
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ,
      IsMinOn (spectralDisentangleCost φ X)
        (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q := by
  have heq : (Matrix.orthogonalGroup (Fin l × Fin r) ℝ :
      Set (Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)) =
      (Matrix.unitaryGroup (Fin l × Fin r) ℝ :
        Set (Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)) := by
    ext Q; exact mem_unitaryGroup_iff_orthogonal.symm
  have hcompact : IsCompact (Matrix.orthogonalGroup (Fin l × Fin r) ℝ :
      Set (Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)) := by
    rw [heq]; exact TauCeti.Matrix.isCompact_unitaryGroup
  exact hcompact.exists_isMinOn ⟨1, one_mem _⟩
    (continuous_spectralDisentangleCost hφ X).continuousOn

end

end SpectralObjectives

/-! ### 2. Thresholded Quadratic $\phi_\mu$ Discrepancy, Repair, and Counterexamples -/

section ThresholdDiscrepancy

/-- Upper-tail piecewise quadratic function $\phi_\mu(t) = 0$ if $t \le \mu$, else $t^2$. -/
@[expose] noncomputable def paperThresholdFun (μ t : ℝ) : ℝ := if t ≤ μ then 0 else t ^ 2

/-- Definitional expansion of `paperThresholdFun`. -/
theorem paperThresholdFun_def (μ t : ℝ) : paperThresholdFun μ t = if t ≤ μ then 0 else t ^ 2 := rfl
@[simp, grind =] theorem paperThresholdFun_of_le {μ t : ℝ} (h : t ≤ μ) :
    paperThresholdFun μ t = 0 := by simp [paperThresholdFun_def, h]
@[simp, grind =] theorem paperThresholdFun_of_gt {μ t : ℝ} (h : μ < t) :
    paperThresholdFun μ t = t ^ 2 := by simp [paperThresholdFun_def, not_le.mpr h]

/-- Repaired tail-threshold function $\widetilde{\phi}_\mu(t) = t^2$ if $t \le \mu$, else $0$. -/
@[expose] noncomputable def tailThresholdFun (μ t : ℝ) : ℝ := if t ≤ μ then t ^ 2 else 0

/-- Definitional expansion of `tailThresholdFun`. -/
theorem tailThresholdFun_def (μ t : ℝ) : tailThresholdFun μ t = if t ≤ μ then t ^ 2 else 0 := rfl
@[simp, grind =] theorem tailThresholdFun_of_le {μ t : ℝ} (h : t ≤ μ) :
    tailThresholdFun μ t = t ^ 2 := by simp [tailThresholdFun_def, h]
@[simp, grind =] theorem tailThresholdFun_of_gt {μ t : ℝ} (h : μ < t) :
    tailThresholdFun μ t = 0 := by simp [tailThresholdFun_def, not_le.mpr h]

/-- Pointwise complementarity `paperThresholdFun μ t + tailThresholdFun μ t = t ^ 2`. -/
theorem paperThresholdFun_add_tailThresholdFun (μ t : ℝ) :
    paperThresholdFun μ t + tailThresholdFun μ t = t ^ 2 := by
  by_cases h : t ≤ μ <;> simp [paperThresholdFun_def, tailThresholdFun_def, h]

section
variable {l r b c : ℕ}

/-- **Repaired threshold identity**: when $k \le m$ and $\sigma_k \le \mu < \sigma_{k-1}$ (0-based),
`spectralDisentangleCost (tailThresholdFun μ) X Q = svTailCost k X Q`. -/
theorem spectralDisentangleCost_tailThresholdFun_eq_svTailCost {k : ℕ} {μ : ℝ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (hk : k ≤ min (l * c) (r * b))
    (hk_hi : k < min (l * c) (r * b) →
      (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues k ≤ μ)
    (hk_lo : 0 < k →
      μ < (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues (k - 1)) :
    spectralDisentangleCost (tailThresholdFun μ) X Q = svTailCost k X Q := by
  let T := Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))
  rw [spectralDisentangleCost_def, ← Finset.sum_range_add_sum_Ico _ hk, svTailCost_def]
  have hhead : ∑ i ∈ Finset.range k, tailThresholdFun μ (T.singularValues i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ tailThresholdFun_of_gt ?_
    have hik : i < k := Finset.mem_range.mp hi
    exact (hk_lo (Nat.zero_lt_of_lt hik)).trans_le (T.singularValues_antitone (by omega))
  have htail : ∑ i ∈ Finset.Ico k (min (l * c) (r * b)), tailThresholdFun μ (T.singularValues i) =
      ∑ i ∈ Finset.Ico k (min (l * c) (r * b)), T.singularValues i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ tailThresholdFun_of_le ?_
    rcases Finset.mem_Ico.mp hi with ⟨hki, him⟩
    exact (T.singularValues_antitone hki).trans (hk_hi (lt_of_le_of_lt hki him))
  rw [hhead, zero_add, htail]

open scoped Matrix.Norms.Frobenius in
/-- **Complementarity identity for `paperThresholdFun`**: when $Q^\top Q = I$, $k \le m$, and
$\sigma_k \le \mu < \sigma_{k-1}$, `paperThresholdFun` evaluates to $\|X\|_F^2 - c_k(Q)$. -/
theorem spectralDisentangleCost_paperThresholdFun_eq_norm_sq_sub_svTailCost {k : ℕ} {μ : ℝ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    (hk : k ≤ min (l * c) (r * b))
    (hk_hi : k < min (l * c) (r * b) →
      (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues k ≤ μ)
    (hk_lo : 0 < k →
      μ < (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues (k - 1)) :
    spectralDisentangleCost (paperThresholdFun μ) X Q = ‖X‖ ^ 2 - svTailCost k X Q := by
  have hsum : spectralDisentangleCost (paperThresholdFun μ) X Q +
      spectralDisentangleCost (tailThresholdFun μ) X Q = ‖X‖ ^ 2 := by
    rw [spectralDisentangleCost_def, spectralDisentangleCost_def, ← Finset.sum_add_distrib]
    simp_rw [paperThresholdFun_add_tailThresholdFun]
    rw [sum_sq_singularValues_disentangleMap_mul_of_transpose_mul_self hQ,
      sum_sq_singularValues_disentangleMap]
  rw [spectralDisentangleCost_tailThresholdFun_eq_svTailCost X Q hk hk_hi hk_lo] at hsum
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Maximizing `paperThresholdFun μ` is equivalent to minimizing `svTailCost k` across any set of
orthogonal matrices where $\mu$ separates $\sigma_k$ and $\sigma_{k-1}$. -/
theorem isMaxOn_paperThresholdFun_iff_isMinOn_svTailCost {k : ℕ} {μ : ℝ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {S : Set (Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)}
    (hS_orth : ∀ Q ∈ S, Qᵀ * Q = 1) (hk : k ≤ min (l * c) (r * b))
    (hS_hi : ∀ Q ∈ S, k < min (l * c) (r * b) →
      (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues k ≤ μ)
    (hS_lo : ∀ Q ∈ S, 0 < k →
      μ < (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues (k - 1))
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ} (hQ : Q ∈ S) :
    IsMaxOn (spectralDisentangleCost (paperThresholdFun μ) X) S Q ↔
      IsMinOn (svTailCost k X) S Q := by
  have hval (Q' : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (hQ' : Q' ∈ S) :
      spectralDisentangleCost (paperThresholdFun μ) X Q' = ‖X‖ ^ 2 - svTailCost k X Q' :=
    spectralDisentangleCost_paperThresholdFun_eq_norm_sq_sub_svTailCost X (hS_orth Q' hQ') hk
      (hS_hi Q' hQ') (hS_lo Q' hQ')
  simp only [IsMaxOn, IsMaxFilter, IsMinOn, IsMinFilter, Filter.eventually_principal]
  refine forall₂_congr fun Q' hQ' ↦ ?_
  rw [hval Q hQ, hval Q' hQ']; exact sub_le_sub_iff_left (‖X‖ ^ 2)

/-- **Discrepancy (i)**: because singular values are nonincreasing, no real $\mu$ satisfies
$\sigma_{k-1} < \mu < \sigma_k$. -/
theorem not_exists_threshold_between_singularValues (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    ¬ ∃ μ : ℝ,
      (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues (k - 1) < μ ∧
        μ < (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues k := by
  rintro ⟨μ, h1, h2⟩
  linarith [LinearMap.singularValues_antitone
    (Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))) (Nat.sub_le k 1)]

end

/-- Explicit $2 \times 2 \times 2 \times 2$ tensor whose re-bipartitioned unfolding under
`disentangleMap 2 2 2 2` is diagonal with entries `(s₀, s₁, s₂, s₃)`. -/
@[expose] def twoQubitDiagTensor (s₀ s₁ s₂ s₃ : ℝ) : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun il ir ib ic ↦ if il = ir ∧ ic = ib then
    if il = 0 then (if ic = 0 then s₀ else s₁) else (if ic = 0 then s₂ else s₃) else 0

/-- Definitional expansion of `twoQubitDiagTensor`. -/
theorem twoQubitDiagTensor_def (s₀ s₁ s₂ s₃ : ℝ) :
    twoQubitDiagTensor s₀ s₁ s₂ s₃ = fun il ir ib ic ↦ if il = ir ∧ ic = ib then
      if il = 0 then (if ic = 0 then s₀ else s₁) else (if ic = 0 then s₂ else s₃) else 0 := rfl

private lemma finProdFinEquiv_two_eval :
    finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 ∧
      finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 ∧
      finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 ∧
      finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 :=
  ⟨Fin.ext rfl, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl⟩

private lemma singularValues_twoQubitDiagTensor_one {s₀ s₁ s₂ s₃ : ℝ}
    (h01 : s₁ ≤ s₀) (h12 : s₂ ≤ s₁) (h23 : s₃ ≤ s₂) (h3 : 0 ≤ s₃) :
    let X := tensorFlatten 2 2 2 2 (twoQubitDiagTensor s₀ s₁ s₂ s₃)
    let σ := (Matrix.toEuclideanLin (disentangleMap 2 2 2 2 (1 * X))).singularValues
    σ 0 = s₀ ∧ σ 1 = s₁ ∧ σ 2 = s₂ ∧ σ 3 = s₃ := by
  intro X σ; rcases finProdFinEquiv_two_eval with ⟨hf00, hf01, hf10, hf11⟩
  let d : Fin 4 → ℝ := fun i ↦
    if i.1 = 0 then s₀ else if i.1 = 1 then s₁ else if i.1 = 2 then s₂ else s₃
  have hd_nonneg : ∀ i : Fin 4, 0 ≤ d i := fun i ↦ by fin_cases i <;> dsimp [d] <;> linarith
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d] <;> linarith
  let F : Matrix.FullSVD 4 4 := ⟨1, d, 1⟩
  have hF : F.IsFullSVD (Matrix.diagonal d) := by
    refine ⟨one_mem _, one_mem _, hd_nonneg, hd_anti, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.FullSVD.eval_def, F, d]
  have hre : Matrix.reindex finProdFinEquiv finProdFinEquiv (disentangleMap 2 2 2 2 (1 * X)) =
      Matrix.diagonal d := by
    ext i j
    obtain ⟨⟨il, ic⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨ir, ib⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    fin_cases il <;> fin_cases ic <;> fin_cases ir <;> fin_cases ib <;>
      simp [X, twoQubitDiagTensor_def, d, hf00, hf01, hf10, hf11]
  have hval (i : Fin 4) : σ i.1 = d i := by
    have h1 := hF.singularValues_eq i
    rw [← hre, singularValues_toEuclideanLin_reindex] at h1; exact h1.symm
  exact ⟨hval 0, hval 1, hval 2, hval 3⟩

/-- **Discrepancy (ii)**: on `twoQubitDiagTensor 4 3 2 1` at $Q = I \in O(4)$, $k = 2$, and
$\mu = 5 / 2 \in (\sigma_2, \sigma_1)$, `paperThresholdFun` gives `25` while `svTailCost 2` gives
`5`. -/
theorem paperThresholdFun_counterexample_value :
    let X := tensorFlatten 2 2 2 2 (twoQubitDiagTensor 4 3 2 1)
    let Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let σ := (Matrix.toEuclideanLin (disentangleMap 2 2 2 2 (Q * X))).singularValues
    Q ∈ Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ ∧ σ 2 < (5 / 2 : ℝ) ∧ (5 / 2 : ℝ) < σ 1 ∧
      spectralDisentangleCost (paperThresholdFun (5 / 2)) X Q = 25 ∧ svTailCost 2 X Q = 5 ∧
      spectralDisentangleCost (paperThresholdFun (5 / 2)) X Q ≠ svTailCost 2 X Q := by
  dsimp only; set X := tensorFlatten 2 2 2 2 (twoQubitDiagTensor 4 3 2 1)
  obtain ⟨h0, h1, h2, h3⟩ := singularValues_twoQubitDiagTensor_one
    (s₀ := 4) (s₁ := 3) (s₂ := 2) (s₃ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hcost : spectralDisentangleCost (paperThresholdFun (5 / 2)) X 1 = 25 := by
    rw [spectralDisentangleCost_def, show min (2 * 2) (2 * 2) = 4 by decide,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, h2, h3]
    simp only [paperThresholdFun_def]; norm_num
  have htail : svTailCost 2 X 1 = 5 := by
    rw [svTailCost_def, show Finset.Ico 2 (min (2 * 2) (2 * 2)) = {2, 3} by decide,
      Finset.sum_pair (by decide), h2, h3]; norm_num
  exact ⟨one_mem _, by linarith, by linarith, hcost, htail, by linarith⟩

/-- Explicit non-Kronecker CNOT permutation matrix on `Fin 2 × Fin 2` swapping `(0, 1)` and
`(1, 1)`. -/
@[expose] def cnotDisentangler : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ if (if p.2 = 1 then (1 - p.1, p.2) else p) = q then 1 else 0

/-- Definitional expansion of `cnotDisentangler`. -/
theorem cnotDisentangler_def : cnotDisentangler = Matrix.of fun p q ↦
    if (if p.2 = 1 then (1 - p.1, p.2) else p) = q then 1 else 0 := rfl

/-- `cnotDisentangler` belongs to `Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ`. -/
theorem cnotDisentangler_mem_orthogonalGroup :
    cnotDisentangler ∈ Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext ⟨il, ir⟩ ⟨jl, jr⟩
  fin_cases il <;> fin_cases ir <;> fin_cases jl <;> fin_cases jr <;>
    simp [cnotDisentangler_def, Matrix.mul_apply]

/-- **Discrepancy (iii)**: on `twoQubitDiagTensor 15 12 8 5` with $Q_1 = I, Q_2 = \mathrm{CNOT} \in
O(4)$, $k = 2$, and $\mu = 10 \in (\sigma_2, \sigma_1)$ at both $Q_1, Q_2$, `paperThresholdFun 10`
prefers $Q_1$ (`369 < 458`) whereas `svTailCost 2` prefers $Q_2$ (`0 < 89`). -/
theorem paperThresholdFun_counterexample_order_reversal :
    let X := tensorFlatten 2 2 2 2 (twoQubitDiagTensor 15 12 8 5)
    let Q₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let Q₂ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := cnotDisentangler
    let σ₁ := (Matrix.toEuclideanLin (disentangleMap 2 2 2 2 (Q₁ * X))).singularValues
    let σ₂ := (Matrix.toEuclideanLin (disentangleMap 2 2 2 2 (Q₂ * X))).singularValues
    Q₁ ∈ Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ ∧
      Q₂ ∈ Matrix.orthogonalGroup (Fin 2 × Fin 2) ℝ ∧
      σ₁ 2 < 10 ∧ 10 < σ₁ 1 ∧ σ₂ 2 < 10 ∧ 10 < σ₂ 1 ∧
      spectralDisentangleCost (paperThresholdFun 10) X Q₁ <
        spectralDisentangleCost (paperThresholdFun 10) X Q₂ ∧
      svTailCost 2 X Q₂ < svTailCost 2 X Q₁ := by
  dsimp only; rcases finProdFinEquiv_two_eval with ⟨hf00, hf01, hf10, hf11⟩
  set X := tensorFlatten 2 2 2 2 (twoQubitDiagTensor 15 12 8 5)
  obtain ⟨h10, h11, h12, h13⟩ := singularValues_twoQubitDiagTensor_one
    (s₀ := 15) (s₁ := 12) (s₂ := 8) (s₃ := 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let s₂ : Fin 4 → ℝ := fun i ↦ if i.1 = 0 then 17 else if i.1 = 1 then 13 else 0
  let V₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then 15 / 17 else if i.1 = 2 ∧ j.1 = 0 then 8 / 17
    else if i.1 = 1 ∧ j.1 = 1 then 12 / 13 else if i.1 = 3 ∧ j.1 = 1 then 5 / 13
    else if i.1 = 0 ∧ j.1 = 2 then -(8 / 17) else if i.1 = 2 ∧ j.1 = 2 then 15 / 17
    else if i.1 = 1 ∧ j.1 = 3 then -(5 / 13) else if i.1 = 3 ∧ j.1 = 3 then 12 / 13 else 0
  have hV₂ : V₂ ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V₂, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hs₂_nonneg : ∀ i : Fin 4, 0 ≤ s₂ i := fun i ↦ by fin_cases i <;> simp [s₂]
  have hs₂_anti : Antitone s₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp [s₂]; norm_num)
  let F₂ : Matrix.FullSVD 4 4 := ⟨1, s₂, V₂⟩
  have hY₂_svd : F₂.IsFullSVD (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (disentangleMap 2 2 2 2 (cnotDisentangler * X))) := by
    refine ⟨one_mem _, hV₂, hs₂_nonneg, hs₂_anti, ?_⟩
    ext i j
    obtain ⟨⟨il, ic⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨ir, ib⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, disentangleMap_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases il <;> fin_cases ic <;> fin_cases ir <;> fin_cases ib <;>
      simp [F₂, V₂, s₂, Matrix.FullSVD.eval_def, Matrix.mul_apply, Fin.sum_univ_four, X,
        twoQubitDiagTensor_def, cnotDisentangler_def, hf00, hf01, hf10, hf11] <;> norm_num
  have h2val (i : Fin 4) :
      (Matrix.toEuclideanLin (disentangleMap 2 2 2 2 (cnotDisentangler * X))).singularValues i.1 =
        s₂ i := by
    have h := hY₂_svd.singularValues_eq i; rw [singularValues_toEuclideanLin_reindex] at h
    exact h.symm
  have h20 := h2val 0; have h21 := h2val 1; have h22 := h2val 2; have h23 := h2val 3
  dsimp [s₂] at h20 h21 h22 h23
  have hp1 : spectralDisentangleCost (paperThresholdFun 10) X 1 = 369 := by
    rw [spectralDisentangleCost_def, show min (2 * 2) (2 * 2) = 4 by decide,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h10, h11, h12, h13]; simp only [paperThresholdFun_def]; norm_num
  have hp2 : spectralDisentangleCost (paperThresholdFun 10) X cnotDisentangler = 458 := by
    rw [spectralDisentangleCost_def, show min (2 * 2) (2 * 2) = 4 by decide,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h20, h21, h22, h23]; simp only [paperThresholdFun_def]; norm_num
  have hIco : Finset.Ico 2 (min (2 * 2) (2 * 2)) = {2, 3} := by decide
  have ht1 : svTailCost 2 X 1 = 89 := by
    rw [svTailCost_def, hIco, Finset.sum_pair (by decide), h12, h13]; norm_num
  have ht2 : svTailCost 2 X cnotDisentangler = 0 := by
    rw [svTailCost_def, hIco, Finset.sum_pair (by decide), h22, h23]; norm_num
  exact ⟨one_mem _, cnotDisentangler_mem_orthogonalGroup,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end ThresholdDiscrepancy

/-! ### 3. von Neumann & Rényi-$\alpha$ Entanglement Entropies and the Nuclear-Norm Bridge -/

section EntanglementEntropies

private lemma vonNeumannEntropy_transpose_mul_eq_sum_singularValues {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (Y : Matrix ι κ ℝ) :
    Matrix.vonNeumannEntropy (Yᵀ * Y) =
      ∑ i ∈ Finset.range (min (Fintype.card ι) (Fintype.card κ)),
        -((Matrix.toEuclideanLin Y).singularValues i ^ 2) *
          Real.log ((Matrix.toEuclideanLin Y).singularValues i ^ 2) := by
  have hY : (Yᵀ * Y).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hY.vonNeumannEntropy_eq_sum_negMulLog]
  let e : κ ≃ Fin (Fintype.card κ) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have heig (j : κ) : hY.eigenvalues j = hY.eigenvalues₀ (e j) := rfl
  simp_rw [heig]
  rw [Fintype.sum_equiv e (fun j ↦ Real.negMulLog (hY.eigenvalues₀ (e j)))
    (fun k ↦ Real.negMulLog (hY.eigenvalues₀ k)) (fun _ ↦ rfl)]
  have hcomp : Matrix.toEuclideanLin (Yᵀ * Y) =
      LinearMap.adjoint (Matrix.toEuclideanLin Y) ∘ₗ Matrix.toEuclideanLin Y := by
    classical
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simpa only [Matrix.toEuclideanLin] using Matrix.toLpLin_mul_same (p := 2) Yᴴ Y
  have heig0 (k : Fin (Fintype.card κ)) :
      hY.eigenvalues₀ k = (Matrix.toEuclideanLin Y).singularValues k ^ 2 := by
    rw [Matrix.IsHermitian.eigenvalues₀,
      (Matrix.toEuclideanLin Y).sq_singularValues_fin finrank_euclideanSpace k]; congr 1
  simp_rw [heig0]
  rw [← sum_range_min_singularValues_eq_sum_fin Y (fun t ↦ Real.negMulLog (t ^ 2)) (by simp)]; rfl

section
variable {l r b c : ℕ}

/-- **von Neumann entanglement entropy cost**
$S_{\mathrm{vN}}(Q) = -\sum_{i=1}^m \sigma_i^2(\mathbf{A}(QX)) \ln \sigma_i^2(\mathbf{A}(QX))$. -/
@[expose] noncomputable def vonNeumannDisentangleCost (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : ℝ :=
  spectralDisentangleCost (fun t ↦ -(t ^ 2) * Real.log (t ^ 2)) X Q

/-- Definitional expansion of `vonNeumannDisentangleCost`. -/
theorem vonNeumannDisentangleCost_def (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    vonNeumannDisentangleCost X Q =
      spectralDisentangleCost (fun t ↦ -(t ^ 2) * Real.log (t ^ 2)) X Q := rfl

/-- `vonNeumannDisentangleCost X Q` equals `Matrix.vonNeumannEntropy` of
$\mathbf{A}(QX)^\top \mathbf{A}(QX)$. -/
theorem vonNeumannDisentangleCost_eq_vonNeumannEntropy_transpose_mul
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    vonNeumannDisentangleCost X Q =
      Matrix.vonNeumannEntropy
        ((disentangleMap l r b c (Q * X))ᵀ * disentangleMap l r b c (Q * X)) := by
  simpa only [vonNeumannDisentangleCost_def, spectralDisentangleCost_def, Fintype.card_prod,
    Fintype.card_fin] using
    (vonNeumannEntropy_transpose_mul_eq_sum_singularValues (disentangleMap l r b c (Q * X))).symm

/-- `vonNeumannDisentangleCost X Q` equals `Matrix.vonNeumannEntropy` of
$\mathbf{A}(QX) \mathbf{A}(QX)^\top$. -/
theorem vonNeumannDisentangleCost_eq_vonNeumannEntropy_mul_transpose
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    vonNeumannDisentangleCost X Q =
      Matrix.vonNeumannEntropy
        (disentangleMap l r b c (Q * X) * (disentangleMap l r b c (Q * X))ᵀ) := by
  let Y := disentangleMap l r b c (Q * X)
  have htr := vonNeumannEntropy_transpose_mul_eq_sum_singularValues Yᵀ
  have hadj : (Matrix.toEuclideanLin Yᵀ).singularValues =
      (Matrix.toEuclideanLin Y).singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  simpa only [Y, Matrix.transpose_transpose, Fintype.card_prod, Fintype.card_fin, min_comm (r * b),
    hadj, vonNeumannDisentangleCost_def, spectralDisentangleCost_def] using htr.symm

/-- Local Kronecker orthogonal invariance of `vonNeumannDisentangleCost`. -/
theorem vonNeumannDisentangleCost_kronecker_mul
    {Q_l : Matrix (Fin l) (Fin l) ℝ} {Q_r : Matrix (Fin r) (Fin r) ℝ}
    (hQl : Q_l ∈ Matrix.orthogonalGroup (Fin l) ℝ) (hQr : Q_r ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    vonNeumannDisentangleCost X (Q_l ⊗ₖ Q_r) = vonNeumannDisentangleCost X 1 :=
  spectralDisentangleCost_kronecker_mul _ hQl hQr X

/-- `vonNeumannDisentangleCost X` attains a global minimum on `Matrix.orthogonalGroup`. -/
theorem exists_isMinOn_vonNeumannDisentangleCost (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ,
      IsMinOn (vonNeumannDisentangleCost X)
        (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q := by
  have hcont : Continuous fun t : ℝ ↦ -(t ^ 2) * Real.log (t ^ 2) := by
    convert Real.continuous_negMulLog.comp (continuous_pow 2) using 1; ext t; rfl
  exact exists_isMinOn_spectralDisentangleCost hcont.continuousOn X

/-- **Rényi-$\alpha$ entanglement entropy**
$S^\alpha(Q) = \frac{1}{1 - \alpha} \ln \bigl(\sum_{i=1}^m
\sigma_i(\mathbf{A}(QX))^{2\alpha}\bigr)$. -/
@[expose] noncomputable def renyiDisentangleEntropy (α : ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) : ℝ :=
  (1 / (1 - α)) * Real.log (∑ i ∈ Finset.range (min (l * c) (r * b)),
    ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) ^ (2 * α))

/-- Definitional expansion of `renyiDisentangleEntropy`. -/
theorem renyiDisentangleEntropy_def (α : ℝ) (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    renyiDisentangleEntropy α X Q =
      (1 / (1 - α)) * Real.log (∑ i ∈ Finset.range (min (l * c) (r * b)),
        ((Matrix.toEuclideanLin (disentangleMap l r b c (Q * X))).singularValues i) ^ (2 * α)) :=
  rfl

/-- `renyiDisentangleEntropy α X Q` expressed directly via `spectralDisentangleCost`. -/
theorem renyiDisentangleEntropy_eq_log_spectralDisentangleCost (α : ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    renyiDisentangleEntropy α X Q =
      (1 / (1 - α)) * Real.log (spectralDisentangleCost (fun t ↦ t ^ (2 * α)) X Q) := rfl

/-- Local Kronecker orthogonal invariance of `renyiDisentangleEntropy`. -/
theorem renyiDisentangleEntropy_kronecker_mul (α : ℝ)
    {Q_l : Matrix (Fin l) (Fin l) ℝ} {Q_r : Matrix (Fin r) (Fin r) ℝ}
    (hQl : Q_l ∈ Matrix.orthogonalGroup (Fin l) ℝ) (hQr : Q_r ∈ Matrix.orthogonalGroup (Fin r) ℝ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) :
    renyiDisentangleEntropy α X (Q_l ⊗ₖ Q_r) = renyiDisentangleEntropy α X 1 := by
  rw [renyiDisentangleEntropy_eq_log_spectralDisentangleCost,
    renyiDisentangleEntropy_eq_log_spectralDisentangleCost,
    spectralDisentangleCost_kronecker_mul _ hQl hQr]

/-- Bridge to `Matrix.schattenNorm`: for `0 < α`, the power-sum objective equals
$\|\mathbf{A}(QX)\|_{S_{2\alpha}}^{2\alpha}$. -/
theorem spectralDisentangleCost_rpow_eq_schattenNorm_rpow {α : ℝ} (hα : 0 < α)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    spectralDisentangleCost (fun t ↦ t ^ (2 * α)) X Q =
      Matrix.schattenNorm (2 * α) (disentangleMap l r b c (Q * X)) ^ (2 * α) := by
  have hp : 0 < 2 * α := by positivity
  let Y := disentangleMap l r b c (Q * X)
  have hsum_nonneg : 0 ≤ ∑ i : Fin (Fintype.card (Fin r × Fin b)),
      ((Matrix.toEuclideanLin Y).singularValues i) ^ (2 * α) :=
    Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg ((Matrix.toEuclideanLin Y).singularValues_nonneg i) _
  rw [Matrix.schattenNorm_def, ← Real.rpow_mul hsum_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one, ← sum_range_min_singularValues_eq_sum_fin Y (fun t ↦ t ^ (2 * α))
      (Real.zero_rpow hp.ne')]
  simp only [Y, spectralDisentangleCost_def, Fintype.card_prod, Fintype.card_fin]

/-- Representation of `renyiDisentangleEntropy` via the Schatten $(2\alpha)$-quasinorm (`0 < α`). -/
theorem renyiDisentangleEntropy_eq_log_schattenNorm {α : ℝ} (hα : 0 < α)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    renyiDisentangleEntropy α X Q =
      (2 * α / (1 - α)) *
        Real.log (Matrix.schattenNorm (2 * α) (disentangleMap l r b c (Q * X))) := by
  have hp : 0 < 2 * α := by positivity
  rw [renyiDisentangleEntropy_eq_log_spectralDisentangleCost,
    spectralDisentangleCost_rpow_eq_schattenNorm_rpow hα]
  rcases (Matrix.schattenNorm_nonneg (2 * α) (disentangleMap l r b c (Q * X))).eq_or_lt with h0 | hs
  · rw [← h0, Real.zero_rpow hp.ne', Real.log_zero, mul_zero, mul_zero]
  · rw [Real.log_rpow hs]; ring

/-- Strict positivity of $\sum_{i=1}^m \sigma_i(\mathbf{A}(QX))^{2\alpha}$ whenever `0 < α`,
`X ≠ 0`, and `Qᵀ * Q = 1`. -/
theorem spectralDisentangleCost_rpow_pos {α : ℝ} (hα : 0 < α)
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ} (hX : X ≠ 0)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ} (hQ : Qᵀ * Q = 1) :
    0 < spectralDisentangleCost (fun t ↦ t ^ (2 * α)) X Q := by
  have hp : 0 < 2 * α := by positivity
  have hQX : Q * X ≠ 0 := fun h0 ↦ hX <| by
    calc X = 1 * X := (Matrix.one_mul X).symm
      _ = (Qᵀ * Q) * X := by rw [hQ]
      _ = Qᵀ * (Q * X) := Matrix.mul_assoc Qᵀ Q X
      _ = 0 := by rw [h0, Matrix.mul_zero]
  have hY : disentangleMap l r b c (Q * X) ≠ 0 := (disentangleMap l r b c).map_ne_zero_iff.mpr hQX
  have hs_pos : 0 < Matrix.schattenNorm (2 * α) (disentangleMap l r b c (Q * X)) :=
    lt_of_le_of_ne (Matrix.schattenNorm_nonneg _ _)
      (Ne.symm ((Matrix.schattenNorm_eq_zero_iff hp).not.mpr hY))
  rw [spectralDisentangleCost_rpow_eq_schattenNorm_rpow hα]
  exact Real.rpow_pos_of_pos hs_pos (2 * α)

/-- **Equivalence of Rényi-$\alpha$ minimization and power-sum minimization**:
for `0 < α < 1`, `X ≠ 0`, and `Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ`, `Q` minimizes
`renyiDisentangleEntropy α X` iff `Q` minimizes
`spectralDisentangleCost (fun t ↦ t ^ (2 * α)) X`. -/
theorem isMinOn_renyiDisentangleEntropy_iff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ} (hX : X ≠ 0)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    IsMinOn (renyiDisentangleEntropy α X) (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q ↔
      IsMinOn (spectralDisentangleCost (fun t ↦ t ^ (2 * α)) X)
        (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q := by
  have hc : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα₁)
  have hQ_pos :=
    spectralDisentangleCost_rpow_pos hα₀ hX ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ)
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal,
    renyiDisentangleEntropy_eq_log_spectralDisentangleCost]
  refine forall₂_congr fun Q' hQ' ↦ ?_
  have hQ'_pos :=
    spectralDisentangleCost_rpow_pos hα₀ hX ((Matrix.mem_orthogonalGroup_iff' _ _).mp hQ')
  rw [mul_le_mul_iff_right₀ hc, Real.log_le_log_iff hQ_pos hQ'_pos]

/-- **Nuclear-norm bridge at $\alpha = 1 / 2$**:
$\sum_{i=1}^m \sigma_i(\mathbf{A}(QX))^{2 \cdot (1/2)} = \|\mathbf{A}(QX)\|_*$. -/
theorem spectralDisentangleCost_half_eq_nuclearNorm
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ) (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    spectralDisentangleCost (fun t ↦ t ^ (2 * (1 / 2 : ℝ))) X Q =
      Matrix.nuclearNorm (disentangleMap l r b c (Q * X)) := by
  let Y := disentangleMap l r b c (Q * X)
  have hexp : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  simp only [spectralDisentangleCost_def, hexp, Real.rpow_one]
  rw [Matrix.nuclearNorm_eq_sum_singularValues]
  simpa only [Y, Fintype.card_prod, Fintype.card_fin] using
    sum_range_min_singularValues_eq_sum_fin Y (fun t ↦ t) rfl

/-- Minimizing the Rényi-$1/2$ entropy $S^{1/2}$ over $O(lr)$ (for $X \ne 0$) is equivalent to
minimizing the nuclear norm $\|\mathbf{A}(QX)\|_*$ over $O(lr)$. -/
theorem isMinOn_renyiDisentangleEntropy_half_iff_nuclearNorm
    {X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ} (hX : X ≠ 0)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    IsMinOn (renyiDisentangleEntropy (1 / 2) X)
        (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q ↔
      IsMinOn (fun Q' ↦ Matrix.nuclearNorm (disentangleMap l r b c (Q' * X)))
        (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _) Q := by
  have h := isMinOn_renyiDisentangleEntropy_iff (α := 1 / 2) (by norm_num) (by norm_num) hX hQ
  have hfun : spectralDisentangleCost (fun t ↦ t ^ (2 * (1 / 2 : ℝ))) X =
      fun Q' ↦ Matrix.nuclearNorm (disentangleMap l r b c (Q' * X)) :=
    funext (spectralDisentangleCost_half_eq_nuclearNorm X)
  rwa [hfun] at h

end

end EntanglementEntropies

end Papers.arxiv_2508_19409
