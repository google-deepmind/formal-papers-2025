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

public import Papers.arxiv_2508_19409.TensorOperators
public import Papers.arxiv_2508_19409.SpectralObjectives
public import PaperLib.Analysis.Matrix.CompactSVD
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Tensor Disentanglement: Alternating Optimization, Eckart–Young–Mirsky, and Orthogonal Procrustes

This module formalizes Section 5 (*Alternating optimization*, Equations (5.1)–(5.7) and
Algorithm 5) of Wei, Dektor, Shen, Wen, and Yang (`arXiv:2508.19409v1`, *Numerical Optimization
for Tensor Disentanglement*).

Given a flattened four-way real tensor $X \in \mathbb{R}^{lr \times bc}$ and target truncation
rank $k \in \mathbb{N}$, Section 5 reformulates minimization of the singular-value tail cost
$c_k(Q)$ over $Q \in O(lr)$ as the coupled least-squares problem
$\min_{(Q, M_k) \in O(lr) \times \mathbb{R}_k^{lc \times rb}} \|\mathbf{A}(QX) - M_k\|_F$ on the
product of the orthogonal group $O(lr)$ and the manifold $\mathbb{R}_k^{lc \times rb}$ of
matrices of rank at most $k$. Fixing $Q$ gives the rank-$k$ truncated singular value
decomposition $M_k = \texttt{SVD}_k(\mathbf{A}(QX))$, whose global Frobenius optimality is
established by the Eckart–Young–Mirsky theorem; fixing $M_k$ gives an orthogonal Procrustes
problem $\min_{Q \in O(lr)} \|QX - \mathbf{A}^{-1}(M_k)\|_F$, solved globally in closed form by
the polar factor $Q = U V^\top$ from the singular value decomposition
$U \Sigma V^\top = \mathbf{A}^{-1}(M_k) X^\top$. Alternating these two exact subproblem solvers
produces a sequence of orthogonal disentanglers along which both the joint objective and the
singular-value tail cost $c_k(Q^{(j)})$ decrease monotonically.

## Main declarations

* **Joint objective and rank-$k$ truncated SVD (Equations (5.1)–(5.3))**:
  `Papers.arxiv_2508_19409.jointDisentangleCost`,
  `Papers.arxiv_2508_19409.truncatedSVD`,
  `Papers.arxiv_2508_19409.truncatedSVD_rank_le`,
  `Papers.arxiv_2508_19409.norm_sub_truncatedSVD_sq`,
  `Papers.arxiv_2508_19409.jointDisentangleCost_truncatedSVD_eq_sqrt_svTailCost`,
  `Papers.arxiv_2508_19409.norm_truncatedSVD_le_of_rank_le`,
  `Papers.arxiv_2508_19409.isMinOn_jointDisentangleCost_truncatedSVD`.
* **Orthogonal Procrustes subproblem and polar solver (Equations (5.4)–(5.6))**:
  `Papers.arxiv_2508_19409.norm_disentangleMap_mul_sub_eq`,
  `Papers.arxiv_2508_19409.jointDisentangleCost_eq_norm_sub_symm`,
  `Papers.arxiv_2508_19409.procrustesOrthogonalSolver`,
  `Papers.arxiv_2508_19409.procrustesOrthogonalSolver_mem_orthogonalGroup`,
  `Papers.arxiv_2508_19409.norm_procrustesOrthogonalSolver_mul_sub_le`,
  `Papers.arxiv_2508_19409.jointDisentangleCost_procrustesOrthogonalSolver_le`,
  `Papers.arxiv_2508_19409.isMinOn_jointDisentangleCost_procrustesOrthogonalSolver`.
* **Alternating disentangler algorithm and monotone descent (Algorithm 5, line 622)**:
  `Papers.arxiv_2508_19409.alternatingStep`,
  `Papers.arxiv_2508_19409.alternatingStep_mem_orthogonalGroup`,
  `Papers.arxiv_2508_19409.jointDisentangleCost_alternatingStep_le`,
  `Papers.arxiv_2508_19409.svTailCost_alternatingStep_le`,
  `Papers.arxiv_2508_19409.alternatingIterate`,
  `Papers.arxiv_2508_19409.alternatingRun`,
  `Papers.arxiv_2508_19409.alternatingRun_mem_orthogonalGroup`,
  `Papers.arxiv_2508_19409.svTailCost_alternatingRun_le`,
  `Papers.arxiv_2508_19409.jointDisentangleCost_alternatingRun_le`.

## Source correspondence

* Section 5, Equation (5.1) (`\label{eq:opt_on_product_mfld}`,
  lines 585–589): `jointDisentangleCost`.
* Equations (5.2)–(5.3) (`\label{eq:opt_SVs}`, lines 590–606): `truncatedSVD`,
  `truncatedSVD_rank_le`, `norm_sub_truncatedSVD_sq`,
  `jointDisentangleCost_truncatedSVD_eq_sqrt_svTailCost`, `norm_truncatedSVD_le_of_rank_le`,
  `isMinOn_jointDisentangleCost_truncatedSVD`.
* Equations (5.4)–(5.6) (`\label{eq:procrustes_orth0}`,
  lines 607–622): `norm_disentangleMap_mul_sub_eq`, `jointDisentangleCost_eq_norm_sub_symm`,
  `procrustesOrthogonalSolver`, `procrustesOrthogonalSolver_mem_orthogonalGroup`,
  `norm_procrustesOrthogonalSolver_mul_sub_le`,
  `jointDisentangleCost_procrustesOrthogonalSolver_le`,
  `isMinOn_jointDisentangleCost_procrustesOrthogonalSolver`.
* Line 622 and Algorithm 5 (`\label{alg:alternating}`, lines 633–657): `alternatingStep`,
  `alternatingStep_mem_orthogonalGroup`, `jointDisentangleCost_alternatingStep_le`,
  `svTailCost_alternatingStep_le`, `alternatingIterate`, `alternatingRun`,
  `alternatingRun_mem_orthogonalGroup`, `svTailCost_alternatingRun_le`,
  `jointDisentangleCost_alternatingRun_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_19409

open scoped Matrix Kronecker InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Joint Optimization Formulation and Rank-$k$ Truncated SVD -/

section TruncatedSVDAndEckartYoung

/-- Joint Frobenius-norm objective $\|\mathbf{A}(QX) - M\|_F$ on
$O(lr) \times \mathbb{R}_k^{lc \times rb}$ from Equation (5.1). -/
@[expose] noncomputable def jointDisentangleCost {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) : ℝ :=
  ‖disentangleMap l r b c (Q * X) - M‖

/-- Definitional expansion of `jointDisentangleCost`. -/
theorem jointDisentangleCost_def {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    jointDisentangleCost X Q M = ‖disentangleMap l r b c (Q * X) - M‖ := rfl

/-- `jointDisentangleCost` is nonnegative. -/
theorem jointDisentangleCost_nonneg {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    0 ≤ jointDisentangleCost X Q M :=
  norm_nonneg (disentangleMap l r b c (Q * X) - M)

/-- `jointDisentangleCost X Q M = 0` if and only if $\mathbf{A}(QX) = M$. -/
theorem jointDisentangleCost_eq_zero_iff {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    jointDisentangleCost X Q M = 0 ↔ disentangleMap l r b c (Q * X) = M := by
  rw [jointDisentangleCost_def, norm_eq_zero, sub_eq_zero]

/-- Rank-$k$ truncated singular value decomposition $\texttt{SVD}_k(Y)$ obtained by summing the
first $\min(k, m)$ rank-one singular terms of `Matrix.canonicalThinSVD` after reindexing
`Fin l × Fin c` and `Fin r × Fin b`. -/
@[expose] noncomputable def truncatedSVD {l r b c : ℕ} (k : ℕ)
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ :=
  let D := Matrix.canonicalThinSVD (Matrix.reindex finProdFinEquiv finProdFinEquiv Y)
  Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
    (∑ i : Fin (min (l * c) (r * b)) with i.1 < k,
      D.s i • Matrix.vecMulVec (fun row ↦ D.U row i) (fun col ↦ D.V col i))

/-- Definitional expansion of `truncatedSVD`. -/
theorem truncatedSVD_def {l r b c : ℕ} (k : ℕ)
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    truncatedSVD k Y =
      let D := Matrix.canonicalThinSVD (Matrix.reindex finProdFinEquiv finProdFinEquiv Y)
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
        (∑ i ∈ Finset.univ.filter (fun i : Fin (min (l * c) (r * b)) ↦ i.1 < k),
          D.s i • Matrix.vecMulVec (fun row ↦ D.U row i) (fun col ↦ D.V col i)) := rfl

/-- Zero-rank truncation `truncatedSVD 0 Y` is the zero matrix. -/
@[simp, grind =] theorem truncatedSVD_zero {l r b c : ℕ}
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    truncatedSVD 0 Y = 0 := by
  simp [truncatedSVD_def]

/-- When $\min(lc, rb) \le k$, `truncatedSVD k Y` recovers `Y` identically. -/
theorem truncatedSVD_of_ge {l r b c : ℕ} {k : ℕ} (hk : min (l * c) (r * b) ≤ k)
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    truncatedSVD k Y = Y := by
  let Y₀ := Matrix.reindex finProdFinEquiv finProdFinEquiv Y
  let D := Matrix.canonicalThinSVD Y₀
  have hD : D.IsOrderedThinSVD Y₀ := Matrix.isOrderedThinSVD_canonicalThinSVD Y₀
  have hfilt : (Finset.univ.filter fun i : Fin (min (l * c) (r * b)) ↦ i.1 < k) = Finset.univ := by
    ext i; simp [lt_of_lt_of_le i.2 hk]
  rw [truncatedSVD_def]
  dsimp only
  rw [hfilt, ← hD.1.eq_sum_smul_vecMulVec]
  ext p q
  simp [Y₀]

private lemma norm_reindex {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (A : Matrix m n ℝ) :
    ‖Matrix.reindex em en A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Fintype.sum_equiv em.symm _ _ fun i' ↦ ?_
  refine Fintype.sum_equiv en.symm _ _ fun j' ↦ ?_
  simp

private lemma rank_reindex {m n m' n' : Type*}
    [Finite m] [Fintype n] [Finite m'] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (A : Matrix m n ℝ) :
    (Matrix.reindex em en A).rank = A.rank := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  let _ : Fintype m' := Fintype.ofFinite m'
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  let um : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m' :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ em
  let un : EuclideanSpace ℝ n' ≃ₗᵢ[ℝ] EuclideanSpace ℝ n :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ en.symm
  have hcomp : Matrix.toEuclideanLin (Matrix.reindex em en A) =
      um.toLinearEquiv.toLinearMap ∘ₗ Matrix.toEuclideanLin A ∘ₗ
        un.toLinearEquiv.toLinearMap := by
    ext x i'
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, um, un,
      LinearIsometryEquiv.piLpCongrLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.mulVec, dotProduct, WithLp.ofLp_toLp]
    exact Fintype.sum_equiv en.symm _ (fun j ↦ A (em.symm i') j * x.ofLp (en j)) fun _ ↦ by simp
  rw [hcomp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range (un.toLinearEquiv), Submodule.map_top]
  exact LinearEquiv.finrank_map_eq um.toLinearEquiv (LinearMap.range (Matrix.toEuclideanLin A))

private lemma rank_smul_vecMulVec_le_one {m n : ℕ} (s : ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (s • Matrix.vecMulVec u v).rank ≤ 1 := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
  let u₂ : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
  have hsub : LinearMap.range (Matrix.toEuclideanLin (s • Matrix.vecMulVec u v)) ≤
      Submodule.span ℝ ({u₂} : Set (EuclideanSpace ℝ (Fin m))) := by
    rintro _ ⟨x, rfl⟩
    have heq : Matrix.toEuclideanLin (s • Matrix.vecMulVec u v) x =
        (s * dotProduct v x.ofLp) • u₂ := by
      refine PiLp.ext fun i ↦ ?_
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.smul_apply, u₂,
        WithLp.ofLp_smul, WithLp.ofLp_toLp, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact Submodule.smul_mem
      (Submodule.span ℝ ({u₂} : Set (EuclideanSpace ℝ (Fin m)))) _ (Submodule.subset_span rfl)
  refine (Submodule.finrank_mono hsub).trans ?_
  simpa using finrank_span_le_card (R := ℝ) ({u₂} : Set (EuclideanSpace ℝ (Fin m)))

private lemma rank_add_le {m n : Type*} [Finite m] [Fintype n]
    (A B : Matrix m n ℝ) : (A + B).rank ≤ A.rank + B.rank := by
  classical
  let _ : Fintype m := Fintype.ofFinite m
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin,
    Matrix.rank_eq_finrank_range_toEuclideanLin]
  let rA : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range (Matrix.toEuclideanLin A)
  let rB : Submodule ℝ (EuclideanSpace ℝ m) := LinearMap.range (Matrix.toEuclideanLin B)
  have hsub : LinearMap.range (Matrix.toEuclideanLin (A + B)) ≤ rA ⊔ rB := by
    rintro _ ⟨x, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have hmono := Submodule.finrank_mono (M := EuclideanSpace ℝ m) hsub
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq rA rB
  linarith

/-- **Rank bound for truncated SVD**: `(truncatedSVD k Y).rank ≤ k` for every matrix `Y`. -/
theorem truncatedSVD_rank_le {l r b c : ℕ} (k : ℕ)
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    (truncatedSVD k Y).rank ≤ k := by
  let D := Matrix.canonicalThinSVD (Matrix.reindex finProdFinEquiv finProdFinEquiv Y)
  rw [truncatedSVD_def]
  dsimp only
  rw [rank_reindex]
  let s := Finset.univ.filter fun i : Fin (min (l * c) (r * b)) ↦ i.1 < k
  have hsum : (∑ i ∈ s,
      D.s i • Matrix.vecMulVec (fun row ↦ D.U row i) (fun col ↦ D.V col i)).rank ≤ s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t hit ih =>
      rw [Finset.sum_insert hit, Finset.card_insert_of_notMem hit, Nat.add_comm t.card 1]
      exact (rank_add_le _ _).trans
        (Nat.add_le_add (rank_smul_vecMulVec_le_one _ _ _) ih)
  refine hsum.trans ?_
  rw [Fin.card_filter_val_lt]
  exact min_le_right (min (l * c) (r * b)) k

/-- **Exact Frobenius truncation error**: $\|Y - \texttt{SVD}_k(Y)\|_F^2$ equals the sum of the
squares of the discarded singular values $\sigma_i(Y)^2$ for $i \ge k$. -/
theorem norm_sub_truncatedSVD_sq {l r b c : ℕ} (k : ℕ)
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    ‖Y - truncatedSVD k Y‖ ^ 2 =
      ∑ i ∈ Finset.Ico k (min (l * c) (r * b)),
        ((Matrix.toEuclideanLin Y).singularValues i) ^ 2 := by
  let Y₀ := Matrix.reindex finProdFinEquiv finProdFinEquiv Y
  let D := Matrix.canonicalThinSVD Y₀
  have hD : D.IsOrderedThinSVD Y₀ := Matrix.isOrderedThinSVD_canonicalThinSVD Y₀
  let T₀ := ∑ i ∈ Finset.univ.filter (fun i : Fin (min (l * c) (r * b)) ↦ i.1 < k),
    D.s i • Matrix.vecMulVec (fun row ↦ D.U row i) (fun col ↦ D.V col i)
  have hY_re : Y = Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm Y₀ := by
    ext p q; simp [Y₀]
  have hsub_re : Y - truncatedSVD k Y =
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (Y₀ - T₀) := by
    rw [truncatedSVD_def]
    dsimp only
    conv_lhs => rw [hY_re]
    ext p q
    simp [T₀, D, Y₀]
  rw [hsub_re, norm_reindex]
  let D' : Matrix.CompactSVD (l * c) (r * b) (min (l * c) (r * b)) :=
    ⟨D.U, fun i ↦ if k ≤ i.1 then D.s i else 0, D.V⟩
  have htail_eq : Y₀ - T₀ = D'.eval := by
    have hfull := hD.1.eq_sum_smul_vecMulVec
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin (min (l * c) (r * b)) ↦ i.1 < k)] at hfull
    have hdiff : Y₀ - T₀ =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (min (l * c) (r * b)) ↦ ¬ i.1 < k),
          D.s i • Matrix.vecMulVec (fun row ↦ D.U row i) (fun col ↦ D.V col i) := by
      rw [hfull]; simp [T₀]
    rw [hdiff, D'.eval_eq_sum_vecMulVec,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (min (l * c) (r * b)) ↦ ¬ i.1 < k)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin (min (l * c) (r * b)) ↦ ¬ ¬ i.1 < k),
        D'.s i • Matrix.vecMulVec (fun row ↦ D'.U row i) (fun col ↦ D'.V col i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i.1 < k := by simpa using (Finset.mem_filter.mp hi).2
      simp [D', not_le.mpr hik]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hki : k ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
    simp [D', hki]
  have hD' : D'.IsCompactSVD (Y₀ - T₀) := by
    refine ⟨hD.1.1, hD.1.2.1, fun i ↦ ?_, htail_eq⟩
    dsimp [D']
    split_ifs
    · exact hD.1.2.2.1 i
    · exact le_rfl
  have hnorm_sq : ‖Y₀ - T₀‖ ^ 2 = ∑ i : Fin (min (l * c) (r * b)), D'.s i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq]
    exact hD'.sum_sq_eq_sum_sq_entries.symm
  rw [hnorm_sq]
  have hs (i : Fin (min (l * c) (r * b))) :
      D.s i = (Matrix.toEuclideanLin Y).singularValues i := by
    rw [hD.singularValues_eq i, singularValues_toEuclideanLin_reindex]
  simp_rw [D', apply_ite (fun x : ℝ ↦ x ^ 2), zero_pow (by decide : 2 ≠ 0), hs]
  rw [Fin.sum_univ_eq_sum_range
    (fun i ↦ if k ≤ i then ((Matrix.toEuclideanLin Y).singularValues i) ^ 2 else 0)
    (min (l * c) (r * b)), Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1; ext i; simp [Finset.mem_Ico, Finset.mem_range, and_comm]

/-- Squared joint objective evaluated at the rank-$k$ truncated SVD equals `svTailCost k X Q`. -/
theorem jointDisentangleCost_truncatedSVD_sq_eq_svTailCost {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    (jointDisentangleCost X Q (truncatedSVD k (disentangleMap l r b c (Q * X)))) ^ 2 =
      svTailCost k X Q := by
  rw [jointDisentangleCost_def, norm_sub_truncatedSVD_sq, svTailCost_def]

/-- **Equation (5.2)–(5.3) objective reduction**: fixing $M_k = \texttt{SVD}_k(\mathbf{A}(QX))$
reduces the joint Frobenius objective to $\sqrt{c_k(Q)}$. -/
theorem jointDisentangleCost_truncatedSVD_eq_sqrt_svTailCost {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    jointDisentangleCost X Q (truncatedSVD k (disentangleMap l r b c (Q * X))) =
      Real.sqrt (svTailCost k X Q) := by
  rw [← jointDisentangleCost_truncatedSVD_sq_eq_svTailCost,
    Real.sqrt_sq (jointDisentangleCost_nonneg _ _ _)]

/-- **Eckart–Young–Mirsky Frobenius optimality theorem**: among all matrices $M$ of rank at
most $k$, the rank-$k$ truncated SVD `truncatedSVD k Y` minimizes the Frobenius distance
$\|Y - M\|_F$. -/
theorem norm_truncatedSVD_le_of_rank_le {l r b c : ℕ} (k : ℕ)
    (Y : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ)
    {M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ} (hM : M.rank ≤ k) :
    ‖Y - truncatedSVD k Y‖ ≤ ‖Y - M‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_truncatedSVD_sq]
  have hM_zero : ∀ i ∈ Finset.Ico k (min (l * c) (r * b)),
      (Matrix.toEuclideanLin M).singularValues i = 0 := by
    intro i hi
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact hM.trans (Finset.mem_Ico.mp hi).1
  have hrewrite :
      ∑ i ∈ Finset.Ico k (min (l * c) (r * b)), ((Matrix.toEuclideanLin Y).singularValues i) ^ 2 =
        ∑ i ∈ Finset.Ico k (min (l * c) (r * b)),
          ((Matrix.toEuclideanLin Y).singularValues i -
            (Matrix.toEuclideanLin M).singularValues i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hM_zero i hi, sub_zero]
  rw [hrewrite]
  have hsub_le :
      ∑ i ∈ Finset.Ico k (min (l * c) (r * b)),
          ((Matrix.toEuclideanLin Y).singularValues i -
            (Matrix.toEuclideanLin M).singularValues i) ^ 2 ≤
        ∑ i ∈ Finset.range (min (l * c) (r * b)),
          ((Matrix.toEuclideanLin Y).singularValues i -
            (Matrix.toEuclideanLin M).singularValues i) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) fun _ _ _ ↦ sq_nonneg _
  have hcard : min (Fintype.card (Fin r × Fin b)) (Fintype.card (Fin l × Fin c)) =
      min (l * c) (r * b) := by
    simp only [Fintype.card_prod, Fintype.card_fin, min_comm]
  have hfin_eq :
      ∑ i ∈ Finset.range (min (l * c) (r * b)),
          ((Matrix.toEuclideanLin Y).singularValues i -
            (Matrix.toEuclideanLin M).singularValues i) ^ 2 =
        ∑ i : Fin (min (Fintype.card (Fin r × Fin b)) (Fintype.card (Fin l × Fin c))),
          ((Matrix.toEuclideanLin Y).singularValues i -
            (Matrix.toEuclideanLin M).singularValues i) ^ 2 := by
    rw [← hcard, ← Fin.sum_univ_eq_sum_range]
  exact hsub_le.trans (hfin_eq ▸
    Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq Y M)

/-- Global minimality of `truncatedSVD k (disentangleMap l r b c (Q * X))` over all matrices of
rank at most $k$ for fixed $Q$. -/
theorem isMinOn_jointDisentangleCost_truncatedSVD {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    IsMinOn (jointDisentangleCost X Q) {M | M.rank ≤ k}
      (truncatedSVD k (disentangleMap l r b c (Q * X))) :=
  fun _ hM ↦ norm_truncatedSVD_le_of_rank_le k (disentangleMap l r b c (Q * X)) hM

/-- Pointwise optimality inequality for `truncatedSVD` over matrices of rank at most $k$. -/
theorem jointDisentangleCost_truncatedSVD_le_of_rank_le {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    {M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ} (hM : M.rank ≤ k) :
    jointDisentangleCost X Q (truncatedSVD k (disentangleMap l r b c (Q * X))) ≤
      jointDisentangleCost X Q M :=
  norm_truncatedSVD_le_of_rank_le k (disentangleMap l r b c (Q * X)) hM

end TruncatedSVDAndEckartYoung

/-! ### 2. Orthogonal Procrustes Subproblem and Polar Decomposition Solver -/

section OrthogonalProcrustes

/-- **Isometric equivalence between Equations (5.4) and (5.5)**:
$\|\mathbf{A}(QX) - M\|_F = \|QX - \mathbf{A}^{-1}(M)\|_F$. -/
theorem norm_disentangleMap_mul_sub_eq {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    ‖disentangleMap l r b c (Q * X) - M‖ = ‖Q * X - (disentangleMap l r b c).symm M‖ := by
  rw [← norm_disentangleMap (Q * X - (disentangleMap l r b c).symm M),
    map_sub, LinearEquiv.apply_symm_apply]

/-- `jointDisentangleCost X Q M` equals the Procrustes residual $\|QX - \mathbf{A}^{-1}(M)\|_F$. -/
theorem jointDisentangleCost_eq_norm_sub_symm {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    jointDisentangleCost X Q M = ‖Q * X - (disentangleMap l r b c).symm M‖ :=
  norm_disentangleMap_mul_sub_eq X Q M

/-- Closed-form polar-decomposition solver $Q^* = U V^\top \in O(lr)$ for the orthogonal
Procrustes problem $\min_{Q \in O(lr)} \|QX - \mathbf{A}^{-1}(M)\|_F$ (Equations (5.5)–(5.6)),
where $U \Sigma V^\top = \mathbf{A}^{-1}(M) X^\top$. -/
@[expose] noncomputable def procrustesOrthogonalSolver {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  let F := Matrix.canonicalFullSVD
    (Matrix.reindex finProdFinEquiv finProdFinEquiv ((disentangleMap l r b c).symm M * Xᵀ))
  Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (F.U * F.Vᵀ)

/-- Definitional expansion of `procrustesOrthogonalSolver`. -/
theorem procrustesOrthogonalSolver_def {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    procrustesOrthogonalSolver X M =
      let F := Matrix.canonicalFullSVD
        (Matrix.reindex finProdFinEquiv finProdFinEquiv ((disentangleMap l r b c).symm M * Xᵀ))
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (F.U * F.Vᵀ) := rfl

private lemma reindex_mul {m n k m' n' k' : Type*}
    [Fintype n] [Fintype n']
    (em : m ≃ m') (en : n ≃ n') (ek : k ≃ k')
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    Matrix.reindex em en A * Matrix.reindex en ek B = Matrix.reindex em ek (A * B) := by
  ext i' j'
  simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv en.symm _ _ fun j ↦ by simp

private lemma transpose_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) :
    Qᵀ ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ

private lemma mul_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q₁ Q₂ : Matrix n n ℝ} (h₁ : Q₁ ∈ Matrix.orthogonalGroup n ℝ)
    (h₂ : Q₂ ∈ Matrix.orthogonalGroup n ℝ) :
    Q₁ * Q₂ ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Q₂, (Matrix.mem_orthogonalGroup_iff _ _).mp h₂, Matrix.one_mul,
    (Matrix.mem_orthogonalGroup_iff _ _).mp h₁]

private lemma reindex_mem_orthogonalGroup {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) {Q : Matrix m m ℝ} (hQ : Q ∈ Matrix.orthogonalGroup m ℝ) :
    Matrix.reindex e e Q ∈ Matrix.orthogonalGroup n ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have htr : (Matrix.reindex e e Q)ᵀ = Matrix.reindex e e Qᵀ := by ext i j; simp
  rw [htr, reindex_mul, (Matrix.mem_orthogonalGroup_iff _ _).mp hQ]
  ext i j; simp [Matrix.one_apply]

/-- `procrustesOrthogonalSolver X M` lies in the orthogonal group $O(lr)$. -/
theorem procrustesOrthogonalSolver_mem_orthogonalGroup {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    procrustesOrthogonalSolver X M ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ := by
  have hF := Matrix.isFullSVD_canonicalFullSVD
    (Matrix.reindex finProdFinEquiv finProdFinEquiv ((disentangleMap l r b c).symm M * Xᵀ))
  rw [procrustesOrthogonalSolver_def]
  exact reindex_mem_orthogonalGroup finProdFinEquiv.symm
    (mul_mem_orthogonalGroup hF.1 (transpose_mem_orthogonalGroup hF.2.1))

private lemma norm_mul_sub_sq_eq_trace {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (X B : Matrix ι κ ℝ) :
    ‖Q * X - B‖ ^ 2 = (Xᵀ * X).trace + (Bᵀ * B).trace - 2 * (Qᵀ * (B * Xᵀ)).trace := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ
  have hexpand : (Q * X - B)ᵀ * (Q * X - B) =
      Xᵀ * X - Xᵀ * Qᵀ * B - Bᵀ * Q * X + Bᵀ * B := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc Qᵀ, hQtQ, Matrix.one_mul,
      ← Matrix.mul_assoc Bᵀ]
    abel
  have htr1 : (Xᵀ * Qᵀ * B).trace = (Qᵀ * (B * Xᵀ)).trace := by
    rw [Matrix.mul_assoc Xᵀ, Matrix.trace_mul_comm, ← Matrix.mul_assoc Qᵀ]
  have htr2 : (Bᵀ * Q * X).trace = (Qᵀ * (B * Xᵀ)).trace := by
    calc
      (Bᵀ * Q * X).trace = ((Bᵀ * Q * X)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Xᵀ * Qᵀ * B).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (Qᵀ * (B * Xᵀ)).trace := htr1
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hexpand, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_sub, htr1, htr2]
  ring

private lemma orthogonal_diag_le_one {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    W i i ≤ 1 := by
  have hWtW : (Wᵀ * W) i i = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff' _ _).mp hW, Matrix.one_apply_eq]
  have hmul : (Wᵀ * W) i i = ∑ j : Fin n, Wᵀ i j * W j i :=
    Matrix.mul_apply
  have hle : Wᵀ i i * W i i ≤ ∑ j : Fin n, Wᵀ i j * W j i :=
    Finset.single_le_sum (f := fun j : Fin n ↦ Wᵀ i j * W j i)
      (fun j _ ↦ by
        rw [Matrix.transpose_apply]
        exact mul_self_nonneg (W j i))
      (Finset.mem_univ i)
  have hsq : W i i ^ 2 ≤ 1 := by
    calc
      W i i ^ 2 = Wᵀ i i * W i i := by simp [sq]
      _ ≤ ∑ j : Fin n, Wᵀ i j * W j i := hle
      _ = (Wᵀ * W) i i := hmul.symm
      _ = 1 := hWtW
  nlinarith

private lemma trace_mul_sigmaMatrix_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin n) ℝ) {F : Matrix.FullSVD n n}
    (hs : ∀ i, 0 ≤ F.s i) :
    (W * F.sigmaMatrix).trace ≤ F.sigmaMatrix.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.FullSVD.sigmaMatrix_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_eq_single i
    (fun j _ hji ↦ by
      have hne : j.1 ≠ i.1 := fun hval ↦ hji (Fin.ext hval)
      simp [hne])
    (fun h ↦ False.elim (h (Finset.mem_univ i)))]
  simp only [↓reduceDIte]
  exact mul_le_of_le_one_left (hs _) (orthogonal_diag_le_one hW i)

private lemma trace_reindex {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (A : Matrix m m ℝ) :
    (Matrix.reindex e e A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun i ↦ by simp

/-- **Orthogonal Procrustes Global Optimality Theorem**: for every $Q \in O(lr)$, the polar
decomposition solution $Q^* = U V^\top$ satisfies
$\|Q^* X - \mathbf{A}^{-1}(M)\|_F \le \|Q X - \mathbf{A}^{-1}(M)\|_F$. -/
theorem norm_procrustesOrthogonalSolver_mul_sub_le {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    ‖procrustesOrthogonalSolver X M * X - (disentangleMap l r b c).symm M‖ ≤
      ‖Q * X - (disentangleMap l r b c).symm M‖ := by
  let B := (disentangleMap l r b c).symm M
  let C := B * Xᵀ
  let C₀ := Matrix.reindex finProdFinEquiv finProdFinEquiv C
  let F := Matrix.canonicalFullSVD C₀
  have hF : F.IsFullSVD C₀ := Matrix.isFullSVD_canonicalFullSVD C₀
  let Qstar := procrustesOrthogonalSolver X M
  have hQstar : Qstar ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ :=
    procrustesOrthogonalSolver_mem_orthogonalGroup X M
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_mul_sub_sq_eq_trace hQstar X B, norm_mul_sub_sq_eq_trace hQ X B]
  suffices htr : (Qᵀ * C).trace ≤ (Qstarᵀ * C).trace by linarith
  have hC₀ : C₀ = F.U * F.sigmaMatrix * F.Vᵀ := by
    rw [hF.2.2.2.2, Matrix.FullSVD.eval_def]
  have htr_re (P : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
      (Pᵀ * C).trace =
        ((F.Vᵀ * (Matrix.reindex finProdFinEquiv finProdFinEquiv P)ᵀ * F.U) *
          F.sigmaMatrix).trace := by
    have hre : Matrix.reindex finProdFinEquiv finProdFinEquiv (Pᵀ * C) =
        (Matrix.reindex finProdFinEquiv finProdFinEquiv P)ᵀ * C₀ := by
      rw [← reindex_mul finProdFinEquiv finProdFinEquiv finProdFinEquiv]
      congr 1
    rw [← trace_reindex finProdFinEquiv (Pᵀ * C), hre, hC₀]
    calc
      (((Matrix.reindex finProdFinEquiv finProdFinEquiv P)ᵀ) *
          (F.U * F.sigmaMatrix * F.Vᵀ)).trace
        = (((Matrix.reindex finProdFinEquiv finProdFinEquiv P)ᵀ * F.U * F.sigmaMatrix) *
            F.Vᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (F.Vᵀ *
            ((Matrix.reindex finProdFinEquiv finProdFinEquiv P)ᵀ * F.U * F.sigmaMatrix)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((F.Vᵀ * (Matrix.reindex finProdFinEquiv finProdFinEquiv P)ᵀ * F.U) *
            F.sigmaMatrix).trace := by simp only [Matrix.mul_assoc]
  rw [htr_re Q, htr_re Qstar]
  have hQstar_re : Matrix.reindex finProdFinEquiv finProdFinEquiv Qstar = F.U * F.Vᵀ := by
    rw [show Qstar = Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (F.U * F.Vᵀ) from rfl]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.apply_symm_apply]
  have hWstar : F.Vᵀ * (Matrix.reindex finProdFinEquiv finProdFinEquiv Qstar)ᵀ * F.U = 1 := by
    rw [hQstar_re, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc F.Vᵀ,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hF.2.1, Matrix.one_mul,
      (Matrix.mem_orthogonalGroup_iff' _ _).mp hF.1]
  rw [hWstar, Matrix.one_mul]
  let W := F.Vᵀ * (Matrix.reindex finProdFinEquiv finProdFinEquiv Q)ᵀ * F.U
  have hW : W ∈ Matrix.orthogonalGroup (Fin (l * r)) ℝ :=
    mul_mem_orthogonalGroup
      (mul_mem_orthogonalGroup (transpose_mem_orthogonalGroup hF.2.1)
        (transpose_mem_orthogonalGroup (reindex_mem_orthogonalGroup finProdFinEquiv hQ)))
      hF.1
  exact trace_mul_sigmaMatrix_le hW hF.2.2.1

/-- **Joint-objective optimality of `procrustesOrthogonalSolver`** for fixed $M$
(Equations (5.4)–(5.6)). -/
theorem jointDisentangleCost_procrustesOrthogonalSolver_le {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    jointDisentangleCost X (procrustesOrthogonalSolver X M) M ≤ jointDisentangleCost X Q M := by
  rw [jointDisentangleCost_eq_norm_sub_symm, jointDisentangleCost_eq_norm_sub_symm]
  exact norm_procrustesOrthogonalSolver_mul_sub_le X M hQ

/-- `procrustesOrthogonalSolver X M` is a global minimizer of `jointDisentangleCost X · M` on
$O(lr)$. -/
theorem isMinOn_jointDisentangleCost_procrustesOrthogonalSolver {l r b c : ℕ}
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (M : Matrix (Fin l × Fin c) (Fin r × Fin b) ℝ) :
    IsMinOn (fun Q ↦ jointDisentangleCost X Q M)
      (Matrix.orthogonalGroup (Fin l × Fin r) ℝ : Set _)
      (procrustesOrthogonalSolver X M) :=
  fun _ hQ ↦ jointDisentangleCost_procrustesOrthogonalSolver_le X M hQ

end OrthogonalProcrustes

/-! ### 3. Alternating Disentangler Algorithm (Algorithm 5) and Monotone Descent -/

section AlternatingAlgorithm

/-- Single iteration $Q^{(j)} \mapsto Q^{(j+1)}$ of Algorithm 5: form the rank-$k$ truncated SVD
$M_k^{(j)} = \texttt{SVD}_k(\mathbf{A}(Q^{(j)} X))$ and update $Q^{(j+1)} = U V^\top$ via the
orthogonal Procrustes solver for $\mathbf{A}^{-1}(M_k^{(j)}) X^\top$. -/
@[expose] noncomputable def alternatingStep {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  procrustesOrthogonalSolver X (truncatedSVD k (disentangleMap l r b c (Q * X)))

/-- Definitional expansion of `alternatingStep`. -/
theorem alternatingStep_def {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    alternatingStep k X Q =
      procrustesOrthogonalSolver X (truncatedSVD k (disentangleMap l r b c (Q * X))) := rfl

/-- Every iterate produced by `alternatingStep` lies in the orthogonal group $O(lr)$. -/
theorem alternatingStep_mem_orthogonalGroup {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    alternatingStep k X Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ :=
  procrustesOrthogonalSolver_mem_orthogonalGroup X _

/-- **Monotone descent of the joint objective** under a single step of Algorithm 5 (line 622). -/
theorem jointDisentangleCost_alternatingStep_le {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    jointDisentangleCost X (alternatingStep k X Q)
        (truncatedSVD k (disentangleMap l r b c (alternatingStep k X Q * X))) ≤
      jointDisentangleCost X Q (truncatedSVD k (disentangleMap l r b c (Q * X))) := by
  let M := truncatedSVD k (disentangleMap l r b c (Q * X))
  have hstep1 : jointDisentangleCost X (alternatingStep k X Q)
      (truncatedSVD k (disentangleMap l r b c (alternatingStep k X Q * X))) ≤
      jointDisentangleCost X (alternatingStep k X Q) M :=
    jointDisentangleCost_truncatedSVD_le_of_rank_le k X (alternatingStep k X Q)
      (truncatedSVD_rank_le k _)
  have hstep2 : jointDisentangleCost X (alternatingStep k X Q) M ≤ jointDisentangleCost X Q M :=
    jointDisentangleCost_procrustesOrthogonalSolver_le X M hQ
  exact hstep1.trans hstep2

/-- **Monotone descent of the singular-value tail cost** $c_k(Q)$ under a single step of
Algorithm 5 (line 622). -/
theorem svTailCost_alternatingStep_le {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) :
    svTailCost k X (alternatingStep k X Q) ≤ svTailCost k X Q := by
  have hjoint := jointDisentangleCost_alternatingStep_le k X hQ
  rw [jointDisentangleCost_truncatedSVD_eq_sqrt_svTailCost,
    jointDisentangleCost_truncatedSVD_eq_sqrt_svTailCost] at hjoint
  exact (Real.sqrt_le_sqrt_iff (svTailCost_nonneg k X Q)).mp hjoint

/-- Exact $j$-th iterate $Q^{(j)}$ of the alternating disentangler starting from $Q^{(0)}$. -/
@[expose] noncomputable def alternatingIterate {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (j : ℕ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  (alternatingStep k X)^[j] Q₀

/-- Definitional expansion of `alternatingIterate`. -/
theorem alternatingIterate_def {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (j : ℕ) :
    alternatingIterate k X Q₀ j = (alternatingStep k X)^[j] Q₀ := rfl

@[simp, grind =] theorem alternatingIterate_zero {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) :
    alternatingIterate k X Q₀ 0 = Q₀ := rfl

@[simp, grind =] theorem alternatingIterate_succ {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (j : ℕ) :
    alternatingIterate k X Q₀ (j + 1) = alternatingStep k X (alternatingIterate k X Q₀ j) := by
  simp [alternatingIterate_def, Function.iterate_succ_apply']

/-- Every iterate `alternatingIterate k X Q₀ j` stays in $O(lr)$ when $Q^{(0)} \in O(lr)$. -/
theorem alternatingIterate_mem_orthogonalGroup {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ) (j : ℕ) :
    alternatingIterate k X Q₀ j ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ := by
  induction j with
  | zero => exact hQ₀
  | succ j _ =>
    rw [alternatingIterate_succ]
    exact alternatingStep_mem_orthogonalGroup k X _

/-- Monotone nonincreasing property of `svTailCost` across arbitrary iteration indices $i \le j$. -/
theorem svTailCost_alternatingIterate_le_of_le {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    {i j : ℕ} (hij : i ≤ j) :
    svTailCost k X (alternatingIterate k X Q₀ j) ≤
      svTailCost k X (alternatingIterate k X Q₀ i) := by
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih =>
    rw [alternatingIterate_succ]
    exact (svTailCost_alternatingStep_le k X
      (alternatingIterate_mem_orthogonalGroup k X hQ₀ m)).trans ih

/-- Monotone nonincreasing property of the joint objective across arbitrary iteration indices
$i \le j$. -/
theorem jointDisentangleCost_alternatingIterate_le_of_le {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    {i j : ℕ} (hij : i ≤ j) :
    jointDisentangleCost X (alternatingIterate k X Q₀ j)
        (truncatedSVD k (disentangleMap l r b c (alternatingIterate k X Q₀ j * X))) ≤
      jointDisentangleCost X (alternatingIterate k X Q₀ i)
        (truncatedSVD k (disentangleMap l r b c (alternatingIterate k X Q₀ i * X))) := by
  rw [jointDisentangleCost_truncatedSVD_eq_sqrt_svTailCost,
    jointDisentangleCost_truncatedSVD_eq_sqrt_svTailCost]
  exact Real.sqrt_le_sqrt (svTailCost_alternatingIterate_le_of_le k X hQ₀ hij)

/-- **Algorithm 5**: starting from $Q^{(0)}$, execute up to `maxiter`
alternating iterations, terminating early and returning $Q^{(j+1)}$ whenever the Frobenius step
norm satisfies $\|Q^{(j+1)} - Q^{(j)}\|_F \le \varepsilon$. -/
@[expose] noncomputable def alternatingRun {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (maxiter : ℕ) (ε : ℝ) :
    Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ :=
  match maxiter with
  | 0 => Q₀
  | n + 1 =>
    let Q₁ := alternatingStep k X Q₀
    if ‖Q₁ - Q₀‖ ≤ ε then Q₁ else alternatingRun k X Q₁ n ε

/-- Definitional recursion equation for `alternatingRun`. -/
theorem alternatingRun_def {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (maxiter : ℕ) (ε : ℝ) :
    alternatingRun k X Q₀ maxiter ε =
      match maxiter with
      | 0 => Q₀
      | n + 1 =>
        let Q₁ := alternatingStep k X Q₀
        if ‖Q₁ - Q₀‖ ≤ ε then Q₁ else alternatingRun k X Q₁ n ε := by
  cases maxiter <;> rfl

@[simp, grind =] theorem alternatingRun_zero {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (ε : ℝ) :
    alternatingRun k X Q₀ 0 ε = Q₀ := rfl

@[simp, grind =] theorem alternatingRun_succ {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (n : ℕ) (ε : ℝ) :
    alternatingRun k X Q₀ (n + 1) ε =
      let Q₁ := alternatingStep k X Q₀
      if ‖Q₁ - Q₀‖ ≤ ε then Q₁ else alternatingRun k X Q₁ n ε :=
  alternatingRun_def k X Q₀ (n + 1) ε

private lemma alternatingIterate_add_one_shift {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ) (m : ℕ) :
    alternatingIterate k X (alternatingStep k X Q₀) m = alternatingIterate k X Q₀ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [alternatingIterate_succ, alternatingIterate_succ, ih]

/-- The output of `alternatingRun k X Q₀ maxiter ε` coincides with `alternatingIterate k X Q₀ m`
for some iteration count $m \le \texttt{maxiter}$. -/
theorem exists_alternatingIterate_eq_alternatingRun {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    (Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ)
    (maxiter : ℕ) (ε : ℝ) :
    ∃ m ≤ maxiter, alternatingRun k X Q₀ maxiter ε = alternatingIterate k X Q₀ m := by
  induction maxiter generalizing Q₀ with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
    rw [alternatingRun_succ]
    dsimp only
    split_ifs with hstop
    · exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), by simp⟩
    · obtain ⟨m, hm, heq⟩ := ih (alternatingStep k X Q₀)
      exact ⟨m + 1, Nat.succ_le_succ hm, heq.trans (alternatingIterate_add_one_shift k X Q₀ m)⟩

/-- **Feasibility of Algorithm 5 output**: if $Q^{(0)} \in O(lr)$, the output $Q^*$ of
`alternatingRun` belongs to $O(lr)$. -/
theorem alternatingRun_mem_orthogonalGroup {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (maxiter : ℕ) (ε : ℝ) :
    alternatingRun k X Q₀ maxiter ε ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ := by
  obtain ⟨m, _, heq⟩ := exists_alternatingIterate_eq_alternatingRun k X Q₀ maxiter ε
  rw [heq]
  exact alternatingIterate_mem_orthogonalGroup k X hQ₀ m

/-- **Global descent of `svTailCost` across Algorithm 5**: for any $Q^{(0)} \in O(lr)$,
`maxiter`, and tolerance $\varepsilon$, $c_k(Q^*) \le c_k(Q^{(0)})$. -/
theorem svTailCost_alternatingRun_le {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (maxiter : ℕ) (ε : ℝ) :
    svTailCost k X (alternatingRun k X Q₀ maxiter ε) ≤ svTailCost k X Q₀ := by
  obtain ⟨m, _, heq⟩ := exists_alternatingIterate_eq_alternatingRun k X Q₀ maxiter ε
  rw [heq]
  simpa using svTailCost_alternatingIterate_le_of_le k X hQ₀ (Nat.zero_le m)

/-- **Global descent of the joint objective across Algorithm 5**: for any $Q^{(0)} \in O(lr)$,
`maxiter`, and tolerance $\varepsilon$, the coupled objective at
$(Q^*, \texttt{SVD}_k(\mathbf{A}(Q^* X)))$ is bounded above by its value at
$(Q^{(0)}, \texttt{SVD}_k(\mathbf{A}(Q^{(0)} X)))$. -/
theorem jointDisentangleCost_alternatingRun_le {l r b c : ℕ} (k : ℕ)
    (X : Matrix (Fin l × Fin r) (Fin b × Fin c) ℝ)
    {Q₀ : Matrix (Fin l × Fin r) (Fin l × Fin r) ℝ}
    (hQ₀ : Q₀ ∈ Matrix.orthogonalGroup (Fin l × Fin r) ℝ)
    (maxiter : ℕ) (ε : ℝ) :
    jointDisentangleCost X (alternatingRun k X Q₀ maxiter ε)
        (truncatedSVD k (disentangleMap l r b c (alternatingRun k X Q₀ maxiter ε * X))) ≤
      jointDisentangleCost X Q₀ (truncatedSVD k (disentangleMap l r b c (Q₀ * X))) := by
  obtain ⟨m, _, heq⟩ := exists_alternatingIterate_eq_alternatingRun k X Q₀ maxiter ε
  rw [heq]
  simpa using jointDisentangleCost_alternatingIterate_le_of_le k X hQ₀ (Nat.zero_le m)

end AlternatingAlgorithm

end Papers.arxiv_2508_19409
