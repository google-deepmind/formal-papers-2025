module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Trifonov, Ekaterina Muravleva,
   Ivan Oseledets, "Message-Passing GNNs Fail to Approximate Sparse Triangular Factorizations",
   arXiv:2502.01397 (v1), https://arxiv.org/abs/2502.01397. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2502_01397.KCondition

import Mathlib.Analysis.Matrix.PosDef

/-!
# K-Optimal Sparse Triangular Preconditioners (Algorithm 1 and Global Optimality)

Formalizes the remainder of Section 4 and Appendix A.1 (`Algorithm 1`) of
Trifonov, Muravleva, and Oseledets (`arXiv:2502.01397v3`):
1. Lower-triangular sparsity patterns `LowerTriangularSparsity`, bridged directly to
   `Matrix.sparsitySubmodule ℝ S.toSet` and `Matrix.lowerTriangularSparsity (Fin n)` from
   `PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces`.
2. Column block-diagonal decoupling `Tr(Lᵀ B L) = ∑ⱼ zⱼᵀ B_{sⱼ, sⱼ} zⱼ` (`gnn_benchmark.tex:
   257–292`) and explicit Gram matrix characterization `C_{ll'} = Tr(B * (Ψ_l * Ψ_{l'}ᵀ))`
   (`gnn_benchmark.tex:262`).
3. Algorithm 1 (`kOptimalPreconditioner`) via column principal submatrices
   `Bⱼ = (A⁻¹)_{sⱼ, sⱼ}` and `vⱼ = Bⱼ⁻¹ e₁`, `L*_{sⱼ, j} = ((vⱼ)₁)^{-1/2} vⱼ`, together with
   global optimality (`kOptimalPreconditioner_isGlobalMin`), uniqueness under positive diagonal
   normalization (`kOptimalPreconditioner_isGlobalMin_posDiag`), and a concrete non-vacuous `3 × 3`
   witness (`kOptimalPreconditioner_fin_three_witness`).

## Main declarations

* `Papers.arxiv_2502_01397.LowerTriangularSparsity`,
  `Papers.arxiv_2502_01397.bidiagSparsity`,
  `Papers.arxiv_2502_01397.isSupportedOn_iff_mem_sparsitySubmodule`: lower-triangular sparsity
  patterns bridged to `Matrix.sparsitySubmodule`.
* `Papers.arxiv_2502_01397.trace_conj_eq_sum_colPrincipalSubmatrix`,
  `Papers.arxiv_2502_01397.gram_basis_trace_eq`: column block-diagonal decoupling.
* `Papers.arxiv_2502_01397.kOptimalPreconditioner`: Algorithm 1.
* `Papers.arxiv_2502_01397.kOptimalPreconditioner_isGlobalMin`,
  `Papers.arxiv_2502_01397.kOptimalPreconditioner_isGlobalMin_posDiag`: global optimality and
  uniqueness up to column sign flips / positive scalar multiples.
* `Papers.arxiv_2502_01397.kOptimalPreconditioner_fin_three_witness`: concrete non-vacuous
  `3 × 3` bidiagonal witness comparing `L*` against `1` (`K((L*)ᵀ A⁻¹ L*) < K(A⁻¹)`).

## Source correspondence

Corresponds to `gnn_benchmark.tex`, Section 4 (`K-optimal
preconditioner based on inverse matrix for sparse matrices`, lines 219–316, Equations
`\eqref{prec:koptinv}` and `\eqref{prec:kinv}`) and Appendix A.1 (`Algorithm 1`, lines 453–470).

## Formalization Notes

None.
-/

public section

open scoped Matrix
open Finset

namespace Papers.arxiv_2502_01397

/-! ### 1. Lower-triangular sparsity patterns and `Matrix.sparsitySubmodule` bridge -/

/-- A lower-triangular sparsity pattern on `n × n` matrices specifying for each column `j` a
subset `supp j ⊆ {i | j ≤ i}` containing the diagonal index `j`. -/
@[ext]
structure LowerTriangularSparsity (n : ℕ) where
  /-- Allowed nonzero row indices in column `j`. -/
  supp : Fin n → Finset (Fin n)
  /-- Every allowed entry lies on or below the main diagonal (`j ≤ i`). -/
  lower : ∀ j : Fin n, ∀ i ∈ supp j, j ≤ i
  /-- Every diagonal position `(j, j)` is included in the sparsity pattern. -/
  diag_mem : ∀ j : Fin n, j ∈ supp j

namespace LowerTriangularSparsity

/-- Underlying coordinate sparsity set `{(i, j) | i ∈ S.supp j} : Set (Fin n × Fin n)` for
`Matrix.sparsitySubmodule`. -/
def toSet {n : ℕ} (S : LowerTriangularSparsity n) : Set (Fin n × Fin n) :=
  {p | p.1 ∈ S.supp p.2}

theorem toSet_subset_lowerTriangularSparsity {n : ℕ} (S : LowerTriangularSparsity n) :
    S.toSet ⊆ Matrix.lowerTriangularSparsity (Fin n) :=
  fun ⟨i, j⟩ hij ↦ S.lower j i hij

theorem diagSparsity_subset_toSet {n : ℕ} (S : LowerTriangularSparsity n) :
    Matrix.diagSparsity (Fin n) ⊆ S.toSet := by
  rintro ⟨i, j⟩ (rfl : i = j)
  exact S.diag_mem i

end LowerTriangularSparsity

/-- Lower bidiagonal sparsity pattern (`(i, j)` with `i = j` or `i = j + 1`). -/
def bidiagSparsity (n : ℕ) : LowerTriangularSparsity n where
  supp j := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) = (j : ℕ) ∨ (i : ℕ) = (j : ℕ) + 1
  lower j i hi := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Fin.le_iff_val_le_val.mpr (by omega)
  diag_mem j := by simp

/-- Predicate that a matrix `L` belongs to `Matrix.sparsitySubmodule ℝ S.toSet`. -/
def IsSupportedOn {n : ℕ} (S : LowerTriangularSparsity n) (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L ∈ Matrix.sparsitySubmodule ℝ S.toSet

/-- `IsSupportedOn S L` is equivalent to membership in `Matrix.sparsitySubmodule ℝ S.toSet`. -/
theorem isSupportedOn_iff_mem_sparsitySubmodule {n : ℕ} (S : LowerTriangularSparsity n)
    (L : Matrix (Fin n) (Fin n) ℝ) :
    IsSupportedOn S L ↔ L ∈ Matrix.sparsitySubmodule ℝ S.toSet :=
  Iff.rfl

/-- Elementwise characterization of `IsSupportedOn`. -/
theorem isSupportedOn_iff {n : ℕ} (S : LowerTriangularSparsity n) (L : Matrix (Fin n) (Fin n) ℝ) :
    IsSupportedOn S L ↔ ∀ i j : Fin n, i ∉ S.supp j → L i j = 0 :=
  Matrix.mem_sparsitySubmodule_iff

/-- Every matrix supported on a `LowerTriangularSparsity` is lower triangular. -/
theorem IsSupportedOn.isLowerTriangular {n : ℕ} {S : LowerTriangularSparsity n}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsSupportedOn S L) : L.IsLowerTriangular :=
  Matrix.mem_sparsitySubmodule_lowerTriangular_iff.mp
    (Matrix.sparsitySubmodule_mono ℝ S.toSet_subset_lowerTriangularSparsity hL)

/-- Every matrix supported on `bidiagSparsity n` is lower bidiagonal. -/
theorem isSupportedOn_bidiagSparsity_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    IsSupportedOn (bidiagSparsity n) L ↔ L.IsLowerBidiagonal := by
  rw [isSupportedOn_iff, Matrix.isLowerBidiagonal_iff]
  simp only [bidiagSparsity, Finset.mem_filter, Finset.mem_univ, true_and, not_or]

/-- Restriction of column `j` of `L` to the support `S.supp j`. -/
def colOnSupp {n : ℕ} (S : LowerTriangularSparsity n) (L : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : ↥(S.supp j) → ℝ :=
  fun k ↦ L k.1 j

/-- Principal submatrix `B_{sⱼ, sⱼ}` of `B` indexed by the support `S.supp j` of column `j`
(`gnn_benchmark.tex:284`). -/
def colPrincipalSubmatrix {n : ℕ} (S : LowerTriangularSparsity n) (B : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) : Matrix ↥(S.supp j) ↥(S.supp j) ℝ :=
  B.submatrix Subtype.val Subtype.val

/-- If `B` is positive definite, then every column principal submatrix `B_{sⱼ, sⱼ}` is
positive definite. -/
theorem colPrincipalSubmatrix_posDef {n : ℕ} (S : LowerTriangularSparsity n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (j : Fin n) :
    (colPrincipalSubmatrix S B j).PosDef :=
  hB.submatrix Subtype.val_injective

/-- Gram-matrix entry formula `C_{(i,j), (i',j')} = ⟨B, E_{ij} E_{i'j'}ᵀ⟩_F = B_{i,i'}` if
`j = j'` and `0` otherwise (`gnn_benchmark.tex:262, 273–285`), explaining why the matrix `C` is
block diagonal across columns `j = 1, ..., n` with `j`-th block `B_{sⱼ, sⱼ}`. -/
theorem gram_basis_trace_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (i j i' j' : Fin n) :
    (Bᵀ * (Matrix.single i j (1 : ℝ) * (Matrix.single i' j' (1 : ℝ))ᵀ)).trace =
      if j = j' then B i i' else 0 := by
  by_cases hjj : j = j'
  · subst hjj
    simp only [↓reduceIte]
    have hprod : Matrix.single i j (1 : ℝ) * (Matrix.single i' j (1 : ℝ))ᵀ =
        Matrix.single i i' (1 : ℝ) := by
      ext r s
      rw [Matrix.mul_apply]
      by_cases hri : r = i
      · subst hri
        by_cases hsi : s = i'
        · subst hsi
          simp [Matrix.single]
        · have hs0 : Matrix.single r i' (1 : ℝ) r s = 0 := by
            simp [Matrix.single, Ne.symm hsi]
          rw [hs0]
          apply Finset.sum_eq_zero
          intro k _
          simp [Matrix.single, Ne.symm hsi]
      · have hr0 : Matrix.single i i' (1 : ℝ) r s = 0 := by
          simp [Matrix.single, Ne.symm hri]
        rw [hr0]
        apply Finset.sum_eq_zero
        intro k _
        simp [Matrix.single, Ne.symm hri]
    rw [hprod, Matrix.trace]
    have hdiag : ∀ k : Fin n, (Bᵀ * Matrix.single i i' (1 : ℝ)).diag k =
        if k = i' then B i i' else 0 := by
      intro k
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      by_cases hki : k = i'
      · subst hki
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [Matrix.single]
        · intro a _ hai
          simp [Matrix.single, Ne.symm hai]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      · simp only [hki, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro a _
        simp [Matrix.single, Ne.symm hki]
    have hsum : (∑ k : Fin n, (Bᵀ * Matrix.single i i' (1 : ℝ)).diag k) =
        ∑ k : Fin n, (if k = i' then B i i' else 0) :=
      Finset.sum_congr rfl fun k _ ↦ hdiag k
    rw [hsum, Finset.sum_ite_eq']
    simp
  · simp only [hjj, ↓reduceIte]
    have hprod0 : Matrix.single i j (1 : ℝ) * (Matrix.single i' j' (1 : ℝ))ᵀ = 0 := by
      ext r s
      rw [Matrix.mul_apply, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hkj : k = j
      · subst hkj
        simp [Matrix.single, Matrix.transpose_apply, Ne.symm hjj]
      · simp [Matrix.single, Ne.symm hkj]
    rw [hprod0, Matrix.mul_zero, Matrix.trace_zero]

/-- **Column Block-Diagonal Quadratic Form Decoupling (`gnn_benchmark.tex:257–292`)**:
for any matrix `L` supported on `S`, `Tr(Lᵀ B L) = ∑ j, zⱼᵀ B_{sⱼ, sⱼ} zⱼ` where `zⱼ` is the
restriction of column `j` of `L` to `S.supp j`. -/
theorem trace_conj_eq_sum_colPrincipalSubmatrix {n : ℕ} (S : LowerTriangularSparsity n)
    (B : Matrix (Fin n) (Fin n) ℝ) {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsSupportedOn S L) :
    (Lᵀ * B * L).trace =
      ∑ j : Fin n, colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S B j *ᵥ colOnSupp S L j) := by
  have hL' : ∀ i j : Fin n, i ∉ S.supp j → L i j = 0 := (isSupportedOn_iff S L).mp hL
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, colOnSupp, colPrincipalSubmatrix, Matrix.submatrix_apply]
  have hswap : ∑ k : Fin n, (∑ x : Fin n, L x j * B x k) * L k j =
      ∑ x : Fin n, L x j * ∑ k : Fin n, B x k * L k j := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hswap]
  have hinner_sum : ∀ x : Fin n,
      ∑ k : Fin n, B x k * L k j = ∑ i₁ : ↥(S.supp j), B x i₁.1 * L i₁.1 j := by
    intro x
    have hsub : ∑ k : Fin n, B x k * L k j = ∑ k ∈ S.supp j, B x k * L k j :=
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by rw [hL' k j hk, mul_zero]).symm
    rw [hsub, ← Finset.sum_coe_sort (S.supp j) (fun k ↦ B x k * L k j)]
  simp_rw [hinner_sum]
  have houter_sub : ∑ x : Fin n, L x j * ∑ i₁ : ↥(S.supp j), B x i₁.1 * L i₁.1 j =
      ∑ x ∈ S.supp j, L x j * ∑ i₁ : ↥(S.supp j), B x i₁.1 * L i₁.1 j :=
    (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by rw [hL' x j hx, zero_mul]).symm
  rw [houter_sub, ← Finset.sum_coe_sort (S.supp j)
    (fun x ↦ L x j * ∑ i₁ : ↥(S.supp j), B x i₁.1 * L i₁.1 j)]

/-! ### 2. Algorithm 1 and Global Optimality -/

/-- Unnormalized column inverse vector `vⱼ = B_{sⱼ, sⱼ}⁻¹ e₁` on the support `S.supp j`
(`gnn_benchmark.tex:302`, Algorithm 1 line 466). -/
noncomputable def rawColSolver {n : ℕ} (S : LowerTriangularSparsity n)
    (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ↥(S.supp j) → ℝ :=
  (colPrincipalSubmatrix S B j)⁻¹ *ᵥ Pi.single ⟨j, S.diag_mem j⟩ 1

private lemma rawColSolver_diag_pos {n : ℕ} (S : LowerTriangularSparsity n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (j : Fin n) :
    0 < rawColSolver S B j ⟨j, S.diag_mem j⟩ := by
  have hBj_inv : (colPrincipalSubmatrix S B j)⁻¹.PosDef :=
    Matrix.posDef_inv_iff.mpr (colPrincipalSubmatrix_posDef S hB j)
  have hval : rawColSolver S B j ⟨j, S.diag_mem j⟩ =
      (colPrincipalSubmatrix S B j)⁻¹ ⟨j, S.diag_mem j⟩ ⟨j, S.diag_mem j⟩ := by
    simp [rawColSolver, Matrix.mulVec_single]
  rw [hval]
  exact hBj_inv.diag_pos

private lemma colPrincipalSubmatrix_mulVec_rawColSolver {n : ℕ} (S : LowerTriangularSparsity n)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) (j : Fin n) :
    colPrincipalSubmatrix S B j *ᵥ rawColSolver S B j = Pi.single ⟨j, S.diag_mem j⟩ 1 := by
  have hBj : (colPrincipalSubmatrix S B j).PosDef := colPrincipalSubmatrix_posDef S hB j
  have hdet_u : IsUnit (colPrincipalSubmatrix S B j).det :=
    isUnit_iff_ne_zero.mpr hBj.det_pos.ne'
  rw [rawColSolver, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u, Matrix.one_mulVec]

/-- Optimal column vector `zⱼ* = ((vⱼ)₁)^{-1/2} vⱼ` on `S.supp j` where `vⱼ = (B_{sⱼ, sⱼ})⁻¹ e₁`
(`gnn_benchmark.tex:302–314`, Algorithm 1 line 467). -/
noncomputable def kOptimalColVec {n : ℕ} (S : LowerTriangularSparsity n)
    (B : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ↥(S.supp j) → ℝ :=
  (1 / Real.sqrt (rawColSolver S B j ⟨j, S.diag_mem j⟩)) • rawColSolver S B j

/-- **Algorithm 1 (`\label{alg:koptinv}`, `gnn_benchmark.tex:456–470`)**: given a symmetric
positive definite matrix `A` and lower-triangular sparsity pattern `S`, forms `B = A⁻¹` and sets
column `j` on `S.supp j` to `((vⱼ)₁)^{-1/2} vⱼ` where `vⱼ = B_{sⱼ, sⱼ}⁻¹ e₁`. -/
noncomputable def kOptimalPreconditioner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : LowerTriangularSparsity n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if hi : i ∈ S.supp j then kOptimalColVec S A⁻¹ j ⟨i, hi⟩ else 0

/-- `kOptimalPreconditioner A S` is supported on `S`. -/
theorem kOptimalPreconditioner_isSupportedOn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : LowerTriangularSparsity n) :
    IsSupportedOn S (kOptimalPreconditioner A S) := by
  rw [isSupportedOn_iff]
  intro i j hi
  simp [kOptimalPreconditioner, hi]

/-- `kOptimalPreconditioner A S` is lower triangular. -/
theorem kOptimalPreconditioner_isLowerTriangular {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : LowerTriangularSparsity n) :
    (kOptimalPreconditioner A S).IsLowerTriangular :=
  (kOptimalPreconditioner_isSupportedOn A S).isLowerTriangular

theorem colOnSupp_kOptimalPreconditioner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : LowerTriangularSparsity n) (j : Fin n) :
    colOnSupp S (kOptimalPreconditioner A S) j = kOptimalColVec S A⁻¹ j := by
  ext ⟨i, hi⟩
  simp [colOnSupp, kOptimalPreconditioner, hi]

/-- The diagonal entries of `L* = kOptimalPreconditioner A S` equal `√((vⱼ)₁)` and are strictly
positive (`gnn_benchmark.tex:312`). -/
theorem kOptimalPreconditioner_diag_eq_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (S : LowerTriangularSparsity n) (j : Fin n) :
    kOptimalPreconditioner A S j j =
      Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) := by
  have hB : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  have hv_pos := rawColSolver_diag_pos S hB j
  simp only [kOptimalPreconditioner, Matrix.of_apply, S.diag_mem j, ↓reduceDIte,
    kOptimalColVec, Pi.smul_apply, smul_eq_mul, one_div]
  rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hv_pos).ne', Real.mul_self_sqrt hv_pos.le]

/-- Every diagonal entry of `kOptimalPreconditioner A S` is strictly positive. -/
theorem kOptimalPreconditioner_diag_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (S : LowerTriangularSparsity n) (j : Fin n) :
    0 < kOptimalPreconditioner A S j j := by
  rw [kOptimalPreconditioner_diag_eq_sqrt hA S j]
  exact Real.sqrt_pos.mpr (rawColSolver_diag_pos S (Matrix.posDef_inv_iff.mpr hA) j)

/-- Column optimality system `Bⱼ zⱼ* = ((vⱼ)₁)^{-1/2} e₁` (`gnn_benchmark.tex:296`). -/
theorem kOptimalColVec_normal_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (S : LowerTriangularSparsity n) (j : Fin n) :
    colPrincipalSubmatrix S A⁻¹ j *ᵥ kOptimalColVec S A⁻¹ j =
      (1 / Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩)) •
        Pi.single ⟨j, S.diag_mem j⟩ 1 := by
  have hB : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  rw [kOptimalColVec, Matrix.mulVec_smul, colPrincipalSubmatrix_mulVec_rawColSolver S hB j]

/-- Each optimal column has unit `Bⱼ`-energy `zⱼ*ᵀ Bⱼ zⱼ* = 1`, hence `Tr((L*)ᵀ A⁻¹ L*) = n`. -/
theorem trace_kOptimalPreconditioner_conj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (S : LowerTriangularSparsity n) :
    ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).trace = (n : ℝ) := by
  have hB : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  rw [trace_conj_eq_sum_colPrincipalSubmatrix S A⁻¹ (kOptimalPreconditioner_isSupportedOn A S)]
  have hcol : ∀ j : Fin n,
      colOnSupp S (kOptimalPreconditioner A S) j ⬝ᵥ
        (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S (kOptimalPreconditioner A S) j) = 1 := by
    intro j
    rw [colOnSupp_kOptimalPreconditioner, kOptimalColVec_normal_eq hA S j, dotProduct_smul,
      dotProduct_single, mul_one, kOptimalColVec, Pi.smul_apply, smul_eq_mul]
    have hv_pos := rawColSolver_diag_pos S hB j
    have hsq : Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) *
        Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) =
        rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩ := Real.mul_self_sqrt hv_pos.le
    simp only [smul_eq_mul, one_div]
    calc (Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩))⁻¹ *
          ((Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩))⁻¹ *
            rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩)
        = (Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) *
            Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩))⁻¹ *
            rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩ := by ring
      _ = 1 := by rw [hsq, inv_mul_cancel₀ hv_pos.ne']
  simp [hcol]

private lemma prod_rpow_nonneg_kopt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (p : ℝ) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma col_quadratic_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (a : ι) (z : ι → ℝ) :
    let v := M⁻¹ *ᵥ Pi.single a 1
    (z a) ^ 2 / v a ≤ z ⬝ᵥ (M *ᵥ z) ∧
      (z ⬝ᵥ (M *ᵥ z) = (z a) ^ 2 / v a ↔ z = (z a / v a) • v) := by
  dsimp only
  set v := M⁻¹ *ᵥ Pi.single a 1
  have hMinv : M⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hM
  have hva : 0 < v a := by
    have : v a = M⁻¹ a a := by simp [v, Matrix.mulVec_single]
    rw [this]
    exact hMinv.diag_pos
  have hdet_u : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  have hMv : M *ᵥ v = Pi.single a 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u, Matrix.one_mulVec]
  set t := z a / v a
  set w := z - t • v
  have hsym : ∀ x y : ι → ℝ, x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
    intro x y
    have hHerm : Mᴴ = M := hM.isHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hHerm
    calc x ⬝ᵥ (M *ᵥ y) = (x ᵥ* M) ⬝ᵥ y := Matrix.dotProduct_mulVec x M y
      _ = (Mᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ (M *ᵥ x) := by rw [hHerm, dotProduct_comm]
  have hexpand : w ⬝ᵥ (M *ᵥ w) = z ⬝ᵥ (M *ᵥ z) - (z a) ^ 2 / v a := by
    have h1 : w ⬝ᵥ (M *ᵥ w) =
        z ⬝ᵥ (M *ᵥ z) - t * (z ⬝ᵥ (M *ᵥ v)) - t * (v ⬝ᵥ (M *ᵥ z)) + t ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]
      ring
    rw [h1, hsym v z, hMv, dotProduct_single, mul_one, dotProduct_single, mul_one]
    simp only [t]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · have hnonneg : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
      simpa using hM.posSemidef.dotProduct_mulVec_nonneg w
    linarith
  · rw [← sub_eq_zero, ← hexpand]
    constructor
    · intro hw0
      have hw_zero : w = 0 := by
        by_contra hne
        have hpos : 0 < w ⬝ᵥ (M *ᵥ w) := by
          simpa using Matrix.PosDef.dotProduct_mulVec_pos hM hne
        linarith
      exact sub_eq_zero.mp hw_zero
    · intro hz_eq
      have hw_zero : w = 0 := sub_eq_zero.mpr hz_eq
      simp [hw_zero]

/-- **Global Optimality Theorem for Algorithm 1 (`gnn_benchmark.tex:223, 302–315, 456–470`)**:
For any symmetric positive definite matrix `A` (`n ≥ 1`) and lower-triangular sparsity pattern `S`,
the preconditioner factor `L* = kOptimalPreconditioner A S` globally minimizes `K(Lᵀ A⁻¹ L)` over
all lower triangular matrices `L` supported on `S` with nonzero diagonal entries, and equality
holds if and only if each column `j` of `L` equals `±α • (col j L*)` for a single `α > 0`. -/
theorem kOptimalPreconditioner_isGlobalMin {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (S : LowerTriangularSparsity n) :
    let Lstar := kOptimalPreconditioner A S
    (∀ (L : Matrix (Fin n) (Fin n) ℝ), IsSupportedOn S L → (∀ j : Fin n, L j j ≠ 0) →
      kConditionNumber (Lstarᵀ * A⁻¹ * Lstar) ≤ kConditionNumber (Lᵀ * A⁻¹ * L)) ∧
    (∀ (L : Matrix (Fin n) (Fin n) ℝ), IsSupportedOn S L → (∀ j : Fin n, L j j ≠ 0) →
      (kConditionNumber (Lᵀ * A⁻¹ * L) = kConditionNumber (Lstarᵀ * A⁻¹ * Lstar) ↔
        ∃ α : ℝ, 0 < α ∧ ∀ j : Fin n,
          (∀ i : Fin n, L i j = α * Lstar i j) ∨
          (∀ i : Fin n, L i j = -α * Lstar i j))) := by
  dsimp only
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hB : A⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA
  have hLstar_pos : ∀ j : Fin n, 0 < kOptimalPreconditioner A S j j :=
    kOptimalPreconditioner_diag_pos hA S
  have htr_star :
      ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).trace = (n : ℝ) :=
    trace_kOptimalPreconditioner_conj hA S
  have hdet_star :
      ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det =
        A⁻¹.det * (∏ j : Fin n, kOptimalPreconditioner A S j j) ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_of_isLowerTriangular (kOptimalPreconditioner A S)
        (kOptimalPreconditioner_isLowerTriangular A S)]
    ring
  have hdet_star_pos :
      0 < ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det := by
    rw [hdet_star]
    exact mul_pos hB.det_pos (pow_pos (Finset.prod_pos fun j _ ↦ hLstar_pos j) 2)
  have hk_star :
      kConditionNumber ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S) =
        1 / (((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det ^
          ((1 : ℝ) / (n : ℝ))) := by
    rw [kConditionNumber_def, htr_star, div_self hn.ne']
  have hdiag_sq_all : ∀ j : Fin n,
      (kOptimalPreconditioner A S j j) ^ 2 = rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩ := by
    intro j
    rw [kOptimalPreconditioner_diag_eq_sqrt hA S j,
      Real.sq_sqrt (rawColSolver_diag_pos S hB j).le]
  have hcol_lb : ∀ (L : Matrix (Fin n) (Fin n) ℝ) (j : Fin n),
      (L j j / kOptimalPreconditioner A S j j) ^ 2 ≤
        colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j) := by
    intro L j
    have hcs := (col_quadratic_lower_bound (colPrincipalSubmatrix_posDef S hB j)
      ⟨j, S.diag_mem j⟩ (colOnSupp S L j)).1
    have hnum : (colOnSupp S L j ⟨j, S.diag_mem j⟩) ^ 2 /
        ((colPrincipalSubmatrix S A⁻¹ j)⁻¹ *ᵥ Pi.single ⟨j, S.diag_mem j⟩ 1) ⟨j, S.diag_mem j⟩ =
        (L j j / kOptimalPreconditioner A S j j) ^ 2 := by
      change (L j j) ^ 2 / rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩ =
        (L j j / kOptimalPreconditioner A S j j) ^ 2
      rw [← hdiag_sq_all j, div_pow]
    rwa [hnum] at hcs
  have hdetL_formula : ∀ (L : Matrix (Fin n) (Fin n) ℝ), IsSupportedOn S L →
      (Lᵀ * A⁻¹ * L).det = A⁻¹.det * (∏ j : Fin n, |L j j|) ^ 2 := by
    intro L hL
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_of_isLowerTriangular L hL.isLowerTriangular]
    have hsq : (∏ j : Fin n, L j j) * A⁻¹.det * ∏ j : Fin n, L j j =
        A⁻¹.det * (∏ j : Fin n, L j j) ^ 2 := by ring
    rw [hsq, ← Finset.prod_pow, ← Finset.prod_pow]
    simp_rw [sq_abs]
  have hdetL_pos_of : ∀ (L : Matrix (Fin n) (Fin n) ℝ), IsSupportedOn S L →
      (∀ j : Fin n, L j j ≠ 0) → 0 < (Lᵀ * A⁻¹ * L).det := by
    intro L hL hLdiag
    rw [hdetL_formula L hL]
    exact mul_pos hB.det_pos (pow_pos (Finset.prod_pos fun j _ ↦ abs_pos.mpr (hLdiag j)) 2)
  have hdet_ratio_of : ∀ (L : Matrix (Fin n) (Fin n) ℝ), IsSupportedOn S L →
      (Lᵀ * A⁻¹ * L).det /
        ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det =
        ∏ j : Fin n, (L j j / kOptimalPreconditioner A S j j) ^ 2 := by
    intro L hL
    rw [hdetL_formula L hL, hdet_star, mul_div_mul_left _ _ hB.det_pos.ne', ← div_pow,
      ← Finset.prod_div_distrib, ← Finset.prod_pow]
    simp_rw [div_pow, sq_abs]
  have hmain_ineq : ∀ (L : Matrix (Fin n) (Fin n) ℝ), IsSupportedOn S L →
      (∀ j : Fin n, L j j ≠ 0) →
      kConditionNumber ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S) ≤
        kConditionNumber (Lᵀ * A⁻¹ * L) := by
    intro L hL hLdiag
    have hdetL_pos := hdetL_pos_of L hL hLdiag
    have hgm_eq : ((Lᵀ * A⁻¹ * L).det /
        ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det) ^
          ((1 : ℝ) / (n : ℝ)) =
        ∏ j : Fin n, ((L j j / kOptimalPreconditioner A S j j) ^ 2) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [hdet_ratio_of L hL]
      exact prod_rpow_nonneg_kopt univ _ (fun j _ ↦ sq_nonneg _) _
    have hamgm := Real.geom_mean_le_arith_mean_weighted univ
      (fun _ : Fin n ↦ (1 : ℝ) / (n : ℝ))
      (fun j : Fin n ↦ (L j j / kOptimalPreconditioner A S j j) ^ 2)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_univ])
      (fun j _ ↦ sq_nonneg _)
    have htr_ge : ((Lᵀ * A⁻¹ * L).det /
        ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det) ^
          ((1 : ℝ) / (n : ℝ)) ≤
        (Lᵀ * A⁻¹ * L).trace / (n : ℝ) := by
      rw [hgm_eq, trace_conj_eq_sum_colPrincipalSubmatrix S A⁻¹ hL]
      calc ∏ j : Fin n, ((L j j / kOptimalPreconditioner A S j j) ^ 2) ^ ((1 : ℝ) / (n : ℝ))
          ≤ ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) *
              (L j j / kOptimalPreconditioner A S j j) ^ 2 := hamgm
        _ ≤ ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) *
              (colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j)) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hcol_lb L j) (by positivity)
        _ = (∑ j : Fin n,
              colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j)) / (n : ℝ) := by
            rw [← Finset.mul_sum]; ring
    rw [hk_star, kConditionNumber_def]
    rw [Real.div_rpow hdetL_pos.le hdet_star_pos.le] at htr_ge
    have hdenL_pos : 0 < (Lᵀ * A⁻¹ * L).det ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_pos_of_pos hdetL_pos _
    have hdenS_pos :
        0 < ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det ^
          ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_pos_of_pos hdet_star_pos _
    rw [div_le_div_iff₀ hdenS_pos hdenL_pos, one_mul]
    have hmul_le := (div_le_iff₀ hdenS_pos).mp htr_ge
    linarith
  refine ⟨hmain_ineq, ?_⟩
  intro L hL hLdiag
  constructor
  · intro heq
    have hdetL_pos := hdetL_pos_of L hL hLdiag
    have hdenL_pos : 0 < (Lᵀ * A⁻¹ * L).det ^ ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_pos_of_pos hdetL_pos _
    have hdenS_pos :
        0 < ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det ^
          ((1 : ℝ) / (n : ℝ)) :=
      Real.rpow_pos_of_pos hdet_star_pos _
    rw [hk_star, kConditionNumber_def, div_eq_div_iff hdenL_pos.ne' hdenS_pos.ne', one_mul] at heq
    have htr_eq : (Lᵀ * A⁻¹ * L).trace / (n : ℝ) =
        ((Lᵀ * A⁻¹ * L).det /
          ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det) ^
            ((1 : ℝ) / (n : ℝ)) := by
      rw [Real.div_rpow hdetL_pos.le hdet_star_pos.le, eq_div_iff hdenS_pos.ne']
      exact heq
    have hgm_eq : ((Lᵀ * A⁻¹ * L).det /
        ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det) ^
          ((1 : ℝ) / (n : ℝ)) =
        ∏ j : Fin n, ((L j j / kOptimalPreconditioner A S j j) ^ 2) ^ ((1 : ℝ) / (n : ℝ)) := by
      rw [hdet_ratio_of L hL]
      exact prod_rpow_nonneg_kopt univ _ (fun j _ ↦ sq_nonneg _) _
    have hamgm := Real.geom_mean_le_arith_mean_weighted univ
      (fun _ : Fin n ↦ (1 : ℝ) / (n : ℝ))
      (fun j : Fin n ↦ (L j j / kOptimalPreconditioner A S j j) ^ 2)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_univ])
      (fun j _ ↦ sq_nonneg _)
    rw [hgm_eq, trace_conj_eq_sum_colPrincipalSubmatrix S A⁻¹ hL] at htr_eq
    have hsum_eq : ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) *
        (colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j)) =
        (∑ j : Fin n,
          colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j)) / (n : ℝ) := by
      rw [← Finset.mul_sum]; ring
    have hsum_le : ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) *
        (L j j / kOptimalPreconditioner A S j j) ^ 2 ≤
        ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) *
          (colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcol_lb L j) (by positivity)
    have hchain_eq1 :
        ∏ j : Fin n, ((L j j / kOptimalPreconditioner A S j j) ^ 2) ^ ((1 : ℝ) / (n : ℝ)) =
          ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) *
            (L j j / kOptimalPreconditioner A S j j) ^ 2 := by
      linarith
    have hchain_eq2 :
        ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) * (L j j / kOptimalPreconditioner A S j j) ^ 2 =
          ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) *
            (colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j)) := by
      linarith
    have hcol_eq : ∀ j : Fin n,
        colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j) =
          (L j j / kOptimalPreconditioner A S j j) ^ 2 := by
      have hterm := (Finset.sum_eq_sum_iff_of_le
        (fun j _ ↦ mul_le_mul_of_nonneg_left (hcol_lb L j) (by positivity))).mp hchain_eq2
      intro j
      have hj := hterm j (mem_univ j)
      exact (mul_right_inj' (by positivity : ((1 : ℝ) / (n : ℝ)) ≠ 0)).mp hj.symm
    have hratio_eq := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos univ
      (fun _ : Fin n ↦ (1 : ℝ) / (n : ℝ))
      (fun j : Fin n ↦ (L j j / kOptimalPreconditioner A S j j) ^ 2)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_univ])
      (fun j _ ↦ sq_nonneg _)).mp hchain_eq1
    let j₀ : Fin n := ⟨0, NeZero.pos n⟩
    let α : ℝ := |L j₀ j₀ / kOptimalPreconditioner A S j₀ j₀|
    refine ⟨α, abs_pos.mpr (div_ne_zero (hLdiag j₀) (hLstar_pos j₀).ne'), ?_⟩
    intro j
    have hcs_eq := (col_quadratic_lower_bound (colPrincipalSubmatrix_posDef S hB j)
      ⟨j, S.diag_mem j⟩ (colOnSupp S L j)).2
    change colOnSupp S L j ⬝ᵥ (colPrincipalSubmatrix S A⁻¹ j *ᵥ colOnSupp S L j) =
        (colOnSupp S L j ⟨j, S.diag_mem j⟩) ^ 2 / rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩ ↔
      colOnSupp S L j =
        (colOnSupp S L j ⟨j, S.diag_mem j⟩ / rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) •
          rawColSolver S A⁻¹ j at hcs_eq
    have hcol_j : colOnSupp S L j =
        (L j j / kOptimalPreconditioner A S j j) • kOptimalColVec S A⁻¹ j := by
      have h1 : colOnSupp S L j =
          (colOnSupp S L j ⟨j, S.diag_mem j⟩ / rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) •
            rawColSolver S A⁻¹ j := by
        apply hcs_eq.mp
        rw [hcol_eq j, ← hdiag_sq_all j, div_pow]
        rfl
      rw [h1, kOptimalColVec, smul_smul]
      congr 1
      rw [kOptimalPreconditioner_diag_eq_sqrt hA S j]
      have hsq_rt : Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) *
          Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) =
          rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩ :=
        Real.mul_self_sqrt (rawColSolver_diag_pos S hB j).le
      calc (colOnSupp S L j ⟨j, S.diag_mem j⟩) / rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩
          = L j j / (Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩) *
              Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩)) := by rw [hsq_rt]; rfl
        _ = (L j j / Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩)) *
              (1 / Real.sqrt (rawColSolver S A⁻¹ j ⟨j, S.diag_mem j⟩)) := by ring
    have hEntry : ∀ i : Fin n,
        L i j = (L j j / kOptimalPreconditioner A S j j) * kOptimalPreconditioner A S i j := by
      intro i
      by_cases hi : i ∈ S.supp j
      · have := congrFun hcol_j ⟨i, hi⟩
        simpa [colOnSupp, kOptimalPreconditioner, hi] using this
      · have h0 : kOptimalPreconditioner A S i j = 0 :=
          (isSupportedOn_iff S (kOptimalPreconditioner A S)).mp
            (kOptimalPreconditioner_isSupportedOn A S) i j hi
        have hL0 : L i j = 0 := (isSupportedOn_iff S L).mp hL i j hi
        rw [hL0, h0, mul_zero]
    have hsq_j : (L j j / kOptimalPreconditioner A S j j) ^ 2 = α ^ 2 := by
      rw [sq_abs]
      exact hratio_eq j (mem_univ j) j₀ (mem_univ j₀)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_j with hpos_r | hneg_r
    · exact Or.inl fun i ↦ by rw [hEntry i, hpos_r]
    · exact Or.inr fun i ↦ by rw [hEntry i, hneg_r]
  · rintro ⟨α, hα, hcols⟩
    have htr_L : (Lᵀ * A⁻¹ * L).trace =
        α ^ 2 * ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).trace := by
      rw [trace_conj_eq_sum_colPrincipalSubmatrix S A⁻¹ hL,
        trace_conj_eq_sum_colPrincipalSubmatrix S A⁻¹ (kOptimalPreconditioner_isSupportedOn A S),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases hcols j with hpos | hneg
      · have hvec : colOnSupp S L j = α • colOnSupp S (kOptimalPreconditioner A S) j := by
          ext ⟨i, hi⟩; simp [colOnSupp, hpos i]
        rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      · have hvec : colOnSupp S L j = (-α) • colOnSupp S (kOptimalPreconditioner A S) j := by
          ext ⟨i, hi⟩; simp [colOnSupp, hneg i]
        rw [hvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
    have hdetL : (Lᵀ * A⁻¹ * L).det =
        α ^ (2 * n) * ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        Matrix.det_of_isLowerTriangular L hL.isLowerTriangular, hdet_star]
      have hprod_sq : (∏ j : Fin n, L j j) ^ 2 =
          α ^ (2 * n) * (∏ j : Fin n, kOptimalPreconditioner A S j j) ^ 2 := by
        rw [← Finset.prod_pow, ← Finset.prod_pow]
        have hterm : ∀ j : Fin n, L j j ^ 2 = α ^ 2 * (kOptimalPreconditioner A S j j) ^ 2 := by
          intro j
          rcases hcols j with hpos | hneg
          · rw [hpos j]; ring
          · rw [hneg j]; ring
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
      calc (∏ j : Fin n, L j j) * A⁻¹.det * ∏ j : Fin n, L j j
          = A⁻¹.det * (∏ j : Fin n, L j j) ^ 2 := by ring
        _ = A⁻¹.det * (α ^ (2 * n) * (∏ j : Fin n, kOptimalPreconditioner A S j j) ^ 2) := by
            rw [hprod_sq]
        _ = α ^ (2 * n) * (A⁻¹.det * (∏ j : Fin n, kOptimalPreconditioner A S j j) ^ 2) := by
            ring
    have hpow : (α ^ (2 * n) *
        ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det) ^
          ((1 : ℝ) / (n : ℝ)) =
        α ^ 2 * (((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det ^
          ((1 : ℝ) / (n : ℝ))) := by
      rw [Real.mul_rpow (pow_nonneg hα.le _) hdet_star_pos.le,
        ← Real.rpow_natCast α (2 * n), ← Real.rpow_mul hα.le]
      have hexp : ((2 * n : ℕ) : ℝ) * ((1 : ℝ) / (n : ℝ)) = 2 := by
        push_cast
        have hmul : (n : ℝ) * ((1 : ℝ) / (n : ℝ)) = 1 := mul_one_div_cancel hn.ne'
        linarith
      rw [hexp, Real.rpow_two]
    rw [kConditionNumber_def, kConditionNumber_def, htr_L, hdetL, hpow]
    have hden : ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S).det ^
        ((1 : ℝ) / (n : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hdet_star_pos _).ne'
    have hα2 : α ^ 2 ≠ 0 := (sq_pos_of_ne_zero hα.ne').ne'
    field_simp

/-- When restricted to lower-triangular factors with strictly positive diagonal entries (the
standard Cholesky / incomplete Cholesky normalization `Lⱼⱼ > 0`), the K-optimal preconditioner
`L* = kOptimalPreconditioner A S` is unique up to a positive scalar multiple `L = α • L*`
(`α > 0`). -/
theorem kOptimalPreconditioner_isGlobalMin_posDiag {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (S : LowerTriangularSparsity n)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsSupportedOn S L) (hLpos : ∀ j : Fin n, 0 < L j j) :
    kConditionNumber (Lᵀ * A⁻¹ * L) =
      kConditionNumber ((kOptimalPreconditioner A S)ᵀ * A⁻¹ * kOptimalPreconditioner A S) ↔
      ∃ α : ℝ, 0 < α ∧ L = α • kOptimalPreconditioner A S := by
  have hmain := (kOptimalPreconditioner_isGlobalMin hA S).2 L hL (fun j ↦ (hLpos j).ne')
  rw [hmain]
  have hLstar_pos := kOptimalPreconditioner_diag_pos hA S
  constructor
  · rintro ⟨α, hα, hcols⟩
    refine ⟨α, hα, ?_⟩
    ext i j
    rcases hcols j with hpos | hneg
    · simp [hpos i]
    · exfalso
      have h1 := hneg j
      have h2 := hLpos j
      have h3 := hLstar_pos j
      nlinarith
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α, hα, fun j ↦ Or.inl fun i ↦ by simp⟩

/-- **Concrete `3 × 3` Non-Vacuity Witness**: for the non-diagonal symmetric positive definite
matrix `M = B * Bᵀ` (where `B` is the unit lower bidiagonal matrix with subdiagonal `1`) and lower
bidiagonal sparsity `bidiagSparsity 3`, `L* = kOptimalPreconditioner M (bidiagSparsity 3)` is
lower bidiagonal with strictly positive diagonal entries and globally minimizes `K(Lᵀ M⁻¹ L)` over
bidiagonal preconditioners (in particular `K((L*)ᵀ M⁻¹ L*) ≤ K(M⁻¹)`), witnessing joint satisfaction
of all Algorithm 1 optimality hypotheses on `Fin 3`. -/
theorem kOptimalPreconditioner_fin_three_witness :
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
      if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
    let M : Matrix (Fin 3) (Fin 3) ℝ := B * Bᵀ
    let Lstar := kOptimalPreconditioner M (bidiagSparsity 3)
    M.PosDef ∧ IsSupportedOn (bidiagSparsity 3) Lstar ∧ Lstar.IsLowerBidiagonal ∧
      (∀ j : Fin 3, 0 < Lstar j j) ∧
      kConditionNumber (Lstarᵀ * M⁻¹ * Lstar) ≤ kConditionNumber ((1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
        M⁻¹ * (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  dsimp only
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if i = j then 1 else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0
  have hB_tri : B.IsLowerTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hval : (i : ℕ) ≠ (j : ℕ) + 1 := by
      have : (i : ℕ) < (j : ℕ) := hij
      omega
    simp [B, hne, hval]
  have hB_diag : ∀ i : Fin 3, B i i = 1 := fun i ↦ by simp [B]
  have hB_det : B.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular B hB_tri]
    simp [hB_diag]
  have hBt_unit : IsUnit Bᵀ := (Matrix.isUnit_iff_isUnit_det Bᵀ).mpr
    (by rw [Matrix.det_transpose, hB_det]; exact isUnit_one)
  have hBt_inj : Function.Injective Bᵀ.mulVec := Matrix.mulVec_injective_of_isUnit hBt_unit
  have hM : (B * Bᵀ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      simp [Matrix.mul_apply, mul_comm]
    · have hne : Bᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hBt_inj (h0.trans (Matrix.mulVec_zero Bᵀ).symm))
      have hvec : x ⬝ᵥ ((B * Bᵀ) *ᵥ x) = ∑ i : Fin 3, (Bᵀ *ᵥ x) i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.mul_sum, Finset.sum_mul, sq]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp only [star_trivial]
      rw [hvec]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, (Bᵀ *ᵥ x) i₀ ≠ 0 := Function.ne_iff.mp hne
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  have hone_supp : IsSupportedOn (bidiagSparsity 3) (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    intro i j hij
    simp only [LowerTriangularSparsity.toSet, Set.mem_ofPred_eq, bidiagSparsity, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or] at hij
    exact Matrix.one_apply_ne fun h ↦ hij.1 (congrArg Fin.val h)
  have hLstar_supp := kOptimalPreconditioner_isSupportedOn (B * Bᵀ) (bidiagSparsity 3)
  refine ⟨hM, hLstar_supp, (isSupportedOn_bidiagSparsity_iff _).mp hLstar_supp,
    kOptimalPreconditioner_diag_pos hM (bidiagSparsity 3), ?_⟩
  exact (kOptimalPreconditioner_isGlobalMin hM (bidiagSparsity 3)).1 1 hone_supp
    (fun j ↦ by simp)

end Papers.arxiv_2502_01397
