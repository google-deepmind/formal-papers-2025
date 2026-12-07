module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaze Tang, Tianren Peng, Shao-lun Huang,
   "On Theoretical Interpretations of Concept-Based In-Context Learning", arXiv:2509.20882 (v2),
   https://arxiv.org/abs/2509.20882v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20882.Model
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Bounds for Covariance Matrices in CB-ICL

This module formalizes the eigenvalue bounds of *On Theoretical Interpretations of Concept-Based
In-Context Learning* (`arXiv:2509.20882v2`) by Huaze Tang, Tianren Peng, and Shao-lun Huang:

1. **Spectral utilities for real symmetric and positive semidefinite matrices**:
   largest real eigenvalue `maxEigenvalue`, bridge `maxEigenvalue_eq_matrixMaxEigenvalue` to
   `Matrix.IsHermitian.maxEigenvalue`, top-`K` eigenvalue sum `topEigenvalueSum`, Rayleigh–Ritz
   quadratic form inequalities, characteristic-polynomial invariance of spectra, and
   symmetrization of products of positive semidefinite matrices via matrix square roots.
2. **Spectrum and largest-eigenvalue bounds for label covariance matrices**:
   positive semidefiniteness of `covA` and `blockCovA`, rank-one determinant factorization
   `det_sub_covA_eq`, the secular-equation dichotomy `eigenvalue_covA_dichotomy`, strict bound
   `secular_covA_lt_max` and unified Lemma A.1 `lemma_spectrum`, the upper bound
   `2 p_{\max} (1 - p_{\max})` on the largest eigenvalue of `covA`, and the block-diagonal
   supremum identity for `blockCovA`.

## Main declarations

* `Papers.arxiv_2509_20882.maxEigenvalue`,
  `Papers.arxiv_2509_20882.maxEigenvalue_eq_matrixMaxEigenvalue`,
  `Papers.arxiv_2509_20882.eigenvalues_le_maxEigenvalue`,
  `Papers.arxiv_2509_20882.maxEigenvalue_le_iff`,
  `Papers.arxiv_2509_20882.maxEigenvalue_eq_eigenvalues₀_zero`,
  `Papers.arxiv_2509_20882.dotProduct_mulVec_le_maxEigenvalue`,
  `Papers.arxiv_2509_20882.maxEigenvalue_le_of_dotProduct_mulVec_le`,
  `Papers.arxiv_2509_20882.maxEigenvalue_nonneg_of_posSemidef`,
  `Papers.arxiv_2509_20882.topEigenvalueSum`,
  `Papers.arxiv_2509_20882.topEigenvalueSum_le_card_mul_maxEigenvalue`,
  `Papers.arxiv_2509_20882.posSemidef_mul_mul_self_of_isHermitian`,
  `Papers.arxiv_2509_20882.charpoly_mul_eq_charpoly_sqrt_mul_mul_sqrt`,
  `Papers.arxiv_2509_20882.maxEigenvalue_mul_eq_maxEigenvalue_sqrt_mul_mul_sqrt`:
  largest real eigenvalue `\lambda_1(\mathbf{M})`, sum of top `K` sorted eigenvalues, and
  positive semidefinite matrix square-root conjugation utilities.
* `Papers.arxiv_2509_20882.posSemidef_covA`, `Papers.arxiv_2509_20882.posSemidef_blockCovA`,
  `Papers.arxiv_2509_20882.det_sub_covA_eq`,
  `Papers.arxiv_2509_20882.eigenvalue_covA_dichotomy`,
  `Papers.arxiv_2509_20882.secular_covA_lt_max`,
  `Papers.arxiv_2509_20882.eigenvalue_covA_le_max`,
  `Papers.arxiv_2509_20882.lemma_spectrum`,
  `Papers.arxiv_2509_20882.maxEigenvalue_covA_le`,
  `Papers.arxiv_2509_20882.maxEigenvalue_blockCovA_eq_sup`,
  `Papers.arxiv_2509_20882.lemma_lambda_1_ub`.

## Source correspondence

* Section 4.1 (`\label{sec:complete_sufficient}`, `main.tex`,
  lines 192–204):
  - Lemma 4.1 (`\label{lem:lambda_1_ub}`, lines 192–201): `posSemidef_covA`,
    `maxEigenvalue_covA_le`, `maxEigenvalue_blockCovA_eq_sup`, `lemma_lambda_1_ub`.
* Appendix A.1 (`\label{append:lemma1_proof}`, lines 447–564):
  - Lemma A.1 (`\label{lem:spectrum}`, lines 452–479): `det_sub_covA_eq`,
    `eigenvalue_covA_dichotomy`, `secular_covA_lt_max`, `eigenvalue_covA_le_max`,
    `lemma_spectrum`.
  - Lemma A.2 (`\label{lem:upper-bound}`, lines 482–534): `maxEigenvalue_covA_le`.
  - Lemma A.3 (`\label{lem:block}`, lines 537–561): `maxEigenvalue_blockCovA_eq_sup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_20882

open Matrix BigOperators
open scoped MatrixOrder

/-! ### 1. Spectral definitions and Hermitian matrix utilities -/

section SpectralUtilities

/-- Largest real eigenvalue `\lambda_1(\mathbf{M}) = \sup \sigma_{\mathbb{R}}(\mathbf{M})` of a
square real matrix `\mathbf{M}`. -/
noncomputable def maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : ℝ :=
  sSup (spectrum ℝ M)

/-- Definitional unfolding of `maxEigenvalue`. -/
theorem maxEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    maxEigenvalue M = sSup (spectrum ℝ M) := rfl

/-- Sum `\sum_{r < K} \lambda_r(\mathbf{A})` of the top `K` non-increasing eigenvalues
`hA.eigenvalues₀` of a real symmetric (`IsHermitian`) matrix `\mathbf{A}`. -/
noncomputable def topEigenvalueSum {N : Type*} [Fintype N] [DecidableEq N]
    (K : ℕ) (A : Matrix N N ℝ) (hA : A.IsHermitian) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin (Fintype.card N) ↦ (r : ℕ) < K), hA.eigenvalues₀ r

/-- Definitional unfolding of `topEigenvalueSum`. -/
theorem topEigenvalueSum_def {N : Type*} [Fintype N] [DecidableEq N]
    (K : ℕ) (A : Matrix N N ℝ) (hA : A.IsHermitian) :
    topEigenvalueSum K A hA =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (Fintype.card N) ↦ (r : ℕ) < K),
        hA.eigenvalues₀ r := rfl

/-- A real number `μ` belongs to the real spectrum of a matrix `M` if and only if `M` has a
nonzero eigenvector with eigenvalue `μ`. -/
theorem mem_spectrum_iff_exists_eigenvector {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (μ : ℝ) :
    μ ∈ spectrum ℝ M ↔ ∃ v : n → ℝ, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  rw [← Matrix.spectrum_toLin' M, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, and_comm]

/-- Two real square matrices with the same characteristic polynomial have the same real
spectrum. -/
theorem spectrum_eq_of_charpoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : A.charpoly = B.charpoly) :
    spectrum ℝ A = spectrum ℝ B := by
  ext μ
  rw [← Matrix.spectrum_toLin' A, ← Matrix.spectrum_toLin' B,
    Module.End.mem_spectrum_iff_isRoot_charpoly, Module.End.mem_spectrum_iff_isRoot_charpoly,
    Matrix.charpoly_toLin', Matrix.charpoly_toLin', h]

/-- Two real square matrices with the same characteristic polynomial have the same largest
eigenvalue. -/
theorem maxEigenvalue_eq_of_charpoly_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (h : A.charpoly = B.charpoly) :
    maxEigenvalue A = maxEigenvalue B := by
  rw [maxEigenvalue_def, maxEigenvalue_def, spectrum_eq_of_charpoly_eq h]

/-- The largest real eigenvalue is invariant under cyclic commutation `A * B ↔ B * A`. -/
theorem maxEigenvalue_mul_comm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) :
    maxEigenvalue (A * B) = maxEigenvalue (B * A) :=
  maxEigenvalue_eq_of_charpoly_eq (Matrix.charpoly_mul_comm A B)

/-- On a nonempty finite index type, `maxEigenvalue H` coincides with `hH.maxEigenvalue` from
`PaperLib.Analysis.Matrix.HermitianInverse`. -/
theorem maxEigenvalue_eq_matrixMaxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    maxEigenvalue H = hH.maxEigenvalue := by
  rw [maxEigenvalue_def, hH.spectrum_real_eq_range_eigenvalues,
    Matrix.IsHermitian.maxEigenvalue_eq_sSup_range]

/-- Every eigenvalue of a real Hermitian matrix `H` is at most `maxEigenvalue H`. -/
theorem eigenvalues_le_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (i : n) :
    hH.eigenvalues i ≤ maxEigenvalue H := by
  have : Nonempty n := ⟨i⟩
  rw [maxEigenvalue_eq_matrixMaxEigenvalue hH]
  exact hH.eigenvalues_le_maxEigenvalue i

/-- For a real Hermitian matrix on a nonempty index type, `maxEigenvalue H ≤ c` if and only if
every eigenvalue `hH.eigenvalues i` is at most `c`. -/
theorem maxEigenvalue_le_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) {c : ℝ} :
    maxEigenvalue H ≤ c ↔ ∀ i : n, hH.eigenvalues i ≤ c := by
  rw [maxEigenvalue_def, hH.spectrum_real_eq_range_eigenvalues,
    csSup_le_iff (Set.finite_range hH.eigenvalues).bddAbove (Set.range_nonempty hH.eigenvalues),
    Set.forall_mem_range]

/-- For a real Hermitian matrix on a nonempty index type, `maxEigenvalue H` equals the first
sorted eigenvalue `hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem maxEigenvalue_eq_eigenvalues₀_zero
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    maxEigenvalue H = hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  rw [maxEigenvalue_eq_matrixMaxEigenvalue hH, Matrix.IsHermitian.maxEigenvalue_def]

private theorem eigenvectorBasis_dotProduct_self {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (i : n) :
    (⇑(hH.eigenvectorBasis i) : n → ℝ) ⬝ᵥ (⇑(hH.eigenvectorBasis i) : n → ℝ) = 1 := by
  change ⇑(hH.eigenvectorBasis i) ⬝ᵥ star ⇑(hH.eigenvectorBasis i) = 1
  rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
    hH.eigenvectorBasis.orthonormal.1 i]
  simp

/-- Rayleigh–Ritz upper bound for a real Hermitian matrix:
`v ⬝ᵥ (H *ᵥ v) ≤ maxEigenvalue H * (v ⬝ᵥ v)` for every vector `v`. -/
theorem dotProduct_mulVec_le_maxEigenvalue
    {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) (v : n → ℝ) :
    v ⬝ᵥ (H *ᵥ v) ≤ maxEigenvalue H * (v ⬝ᵥ v) := by
  by_cases hne : Nonempty n
  · rw [maxEigenvalue_eq_matrixMaxEigenvalue hH]
    exact hH.dotProduct_le_maxEigenvalue_mul v
  · have : IsEmpty n := not_nonempty_iff.mp hne
    simp [dotProduct]

/-- Variational upper bound on `maxEigenvalue H`: if `v ⬝ᵥ (H *ᵥ v) ≤ c * (v ⬝ᵥ v)` for all `v`,
then `maxEigenvalue H ≤ c`. -/
theorem maxEigenvalue_le_of_dotProduct_mulVec_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) {c : ℝ}
    (hc : ∀ v : n → ℝ, v ⬝ᵥ (H *ᵥ v) ≤ c * (v ⬝ᵥ v)) :
    maxEigenvalue H ≤ c := by
  rw [maxEigenvalue_le_iff hH]
  intro i
  let u : n → ℝ := ⇑(hH.eigenvectorBasis i)
  have hu_eig : hH.eigenvalues i = u ⬝ᵥ (H *ᵥ u) := by
    simpa [u] using hH.eigenvalues_eq i
  have hu_norm : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_self hH i
  have hle := hc u
  rw [← hu_eig, hu_norm, mul_one] at hle
  exact hle

/-- The largest eigenvalue of a positive semidefinite matrix on a nonempty index type is
non-negative. -/
theorem maxEigenvalue_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {H : Matrix n n ℝ} (hH : H.PosSemidef) :
    0 ≤ maxEigenvalue H := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact (hH.eigenvalues_nonneg i).trans (eigenvalues_le_maxEigenvalue hH.isHermitian i)

/-- The sum of the top `K` eigenvalues of a positive semidefinite matrix `A` is at most
`K * maxEigenvalue A`. -/
theorem topEigenvalueSum_le_card_mul_maxEigenvalue
    {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    (K : ℕ) {A : Matrix N N ℝ} (hA : A.PosSemidef) :
    topEigenvalueSum K A hA.isHermitian ≤ (K : ℝ) * maxEigenvalue A := by
  rw [topEigenvalueSum_def]
  let S := Finset.univ.filter (fun r : Fin (Fintype.card N) ↦ (r : ℕ) < K)
  have hle : ∀ r ∈ S, hA.isHermitian.eigenvalues₀ r ≤ maxEigenvalue A := by
    intro r _
    rw [maxEigenvalue_eq_eigenvalues₀_zero hA.isHermitian]
    exact hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le r)
  have hcard : S.card ≤ K := by
    have hsub : S.image Fin.val ⊆ Finset.range K := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
    calc S.card
        = (S.image Fin.val).card :=
          (Finset.card_image_of_injective S Fin.val_injective).symm
      _ ≤ (Finset.range K).card := Finset.card_le_card hsub
      _ = K := Finset.card_range K
  calc ∑ r ∈ S, hA.isHermitian.eigenvalues₀ r
      ≤ ∑ _r ∈ S, maxEigenvalue A := Finset.sum_le_sum hle
    _ = (S.card : ℝ) * maxEigenvalue A := by simp
    _ ≤ (K : ℝ) * maxEigenvalue A := by
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (maxEigenvalue_nonneg_of_posSemidef hA)

/-- Symmetric conjugation `S * P * S` of a positive semidefinite matrix `P` by a Hermitian matrix
`S` is positive semidefinite. -/
theorem posSemidef_mul_mul_self_of_isHermitian {n : Type*} [Fintype n]
    {P S : Matrix n n ℝ} (hP : P.PosSemidef) (hS : S.IsHermitian) :
    (S * P * S).PosSemidef := by
  simpa only [hS.eq] using hP.mul_mul_conjTranspose_same S

/-- For a positive semidefinite matrix `Q`, `P * Q` and `CFC.sqrt Q * P * CFC.sqrt Q` have the
same characteristic polynomial. -/
theorem charpoly_mul_eq_charpoly_sqrt_mul_mul_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    (P * Q).charpoly = (CFC.sqrt Q * P * CFC.sqrt Q).charpoly := by
  have hQ_nn : 0 ≤ Q := hQ.nonneg
  conv_lhs => rw [← CFC.sq_sqrt Q, sq, ← Matrix.mul_assoc]
  rw [Matrix.charpoly_mul_comm, Matrix.mul_assoc]

/-- For a positive semidefinite matrix `Q`, `maxEigenvalue (P * Q)` coincides with the largest
eigenvalue of the symmetric matrix `CFC.sqrt Q * P * CFC.sqrt Q`. -/
theorem maxEigenvalue_mul_eq_maxEigenvalue_sqrt_mul_mul_sqrt
    {n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    maxEigenvalue (P * Q) = maxEigenvalue (CFC.sqrt Q * P * CFC.sqrt Q) :=
  maxEigenvalue_eq_of_charpoly_eq (charpoly_mul_eq_charpoly_sqrt_mul_mul_sqrt P hQ)

end SpectralUtilities

/-! ### 2. Covariance spectrum and upper bounds (Section 4.1 and Appendix A.1) -/

section CovarianceSpectrum

variable {X : Type*} {M n : ℕ}

/-- Quadratic form of the categorical label covariance matrix `covA P_Y x`. -/
theorem dotProduct_covA_mulVec (P_Y : X → Fin M → ℝ) (x : X) (v : Fin M → ℝ) :
    v ⬝ᵥ (covA P_Y x *ᵥ v) =
      (∑ y : Fin M, P_Y x y * (v y) ^ 2) - (∑ y : Fin M, P_Y x y * v y) ^ 2 := by
  rw [covA_def, sub_mulVec, dotProduct_sub]
  congr 1
  · simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  · simp only [dotProduct, mulVec, Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring

/-- The label covariance matrix `covA P_Y x` is positive semidefinite for every input `x`. -/
theorem posSemidef_covA {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y) (x : X) :
    (covA P_Y x).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_covA P_Y x) fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ (covA P_Y x *ᵥ v)
  rw [dotProduct_covA_mulVec, sub_nonneg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun y : Fin M ↦ Real.sqrt (P_Y x y))
    (fun y : Fin M ↦ Real.sqrt (P_Y x y) * v y)
  have h1 : (∑ y : Fin M, Real.sqrt (P_Y x y) * (Real.sqrt (P_Y x y) * v y)) =
      ∑ y : Fin M, P_Y x y * v y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (hP.nonneg x y)]
  have h2 : (∑ y : Fin M, (Real.sqrt (P_Y x y)) ^ 2) = 1 := by
    rw [← hP.sum_eq_one x]
    refine Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hP.nonneg x y)
  have h3 : (∑ y : Fin M, (Real.sqrt (P_Y x y) * v y) ^ 2) =
      ∑ y : Fin M, P_Y x y * (v y) ^ 2 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hP.nonneg x y)]
  rw [h1, h2, h3, one_mul] at hcs
  exact hcs

/-- Quadratic form of the block-diagonal covariance matrix `blockCovA P_Y xSeq` decomposes as the
sum of the block quadratic forms of `covA P_Y (xSeq i)`. -/
theorem dotProduct_blockCovA_mulVec (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X)
    (v : Fin n × Fin M → ℝ) :
    v ⬝ᵥ (blockCovA P_Y xSeq *ᵥ v) =
      ∑ i : Fin n, (fun y ↦ v (i, y)) ⬝ᵥ (covA P_Y (xSeq i) *ᵥ (fun y ↦ v (i, y))) := by
  simp only [dotProduct, mulVec, blockCovA_def, of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The block-diagonal covariance matrix `blockCovA P_Y xSeq` is positive semidefinite. -/
theorem posSemidef_blockCovA {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (xSeq : Fin n → X) :
    (blockCovA P_Y xSeq).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_blockCovA P_Y xSeq) fun v ↦ ?_
  change 0 ≤ v ⬝ᵥ (blockCovA P_Y xSeq *ᵥ v)
  rw [dotProduct_blockCovA_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ (posSemidef_covA hP (xSeq i)).dotProduct_mulVec_nonneg _

/-- Determinant factorization for `\lambda I - \mathbf{A}(x)` away from the diagonal entries
`P_Y x j`. -/
theorem det_sub_covA_eq (P_Y : X → Fin M → ℝ) (x : X) {μ : ℝ}
    (hμ : ∀ j : Fin M, μ ≠ P_Y x j) :
    (μ • (1 : Matrix (Fin M) (Fin M) ℝ) - covA P_Y x).det =
      (∏ j : Fin M, (μ - P_Y x j)) *
        (1 + ∑ j : Fin M, (P_Y x j) ^ 2 / (μ - P_Y x j)) := by
  let d : Fin M → ℝ := fun j ↦ μ - P_Y x j
  have hmat : μ • (1 : Matrix (Fin M) (Fin M) ℝ) - covA P_Y x =
      Matrix.diagonal d + Matrix.vecMulVec (P_Y x) (P_Y x) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, covA_def,
      Matrix.diagonal_apply, Matrix.add_apply, Matrix.vecMulVec_apply, d]
    split_ifs <;> ring
  have hdet_diag : (Matrix.diagonal d).det = ∏ j : Fin M, d j := Matrix.det_diagonal
  have hd_ne : ∀ j : Fin M, d j ≠ 0 := fun j ↦ sub_ne_zero.mpr (hμ j)
  have hdet_ne : (Matrix.diagonal d).det ≠ 0 := by
    rw [hdet_diag, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ hd_ne j
  have hunit : IsUnit (Matrix.diagonal d) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  have hD_inv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun j ↦ (d j)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hd_ne i]
      · simp [hij])
  rw [hmat, Matrix.det_add_vecMulVec hunit (P_Y x) (P_Y x), hdet_diag, hD_inv, dotProduct]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  dsimp [d]
  ring

/-- Secular-equation dichotomy for the eigenvalues of `covA P_Y x`: every real eigenvalue `μ` of
`covA P_Y x` either equals `P_Y x j` for some label `j`, or satisfies `μ ≠ P_Y x j` for all `j`
and the secular equation `1 + ∑ j, (P_Y x j)^2 / (μ - P_Y x j) = 0`. -/
theorem eigenvalue_covA_dichotomy (P_Y : X → Fin M → ℝ) (x : X) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (covA P_Y x)) :
    (∃ j : Fin M, μ = P_Y x j) ∨
      ((∀ j : Fin M, μ ≠ P_Y x j) ∧
        1 + ∑ j : Fin M, (P_Y x j) ^ 2 / (μ - P_Y x j) = 0) := by
  classical
  by_cases hex : ∃ j : Fin M, μ = P_Y x j
  · exact Or.inl hex
  · right
    push Not at hex
    refine ⟨hex, ?_⟩
    have hdet_zero : (μ • (1 : Matrix (Fin M) (Fin M) ℝ) - covA P_Y x).det = 0 := by
      rw [← Matrix.spectrum_toLin' (covA P_Y x), Module.End.mem_spectrum_iff_isRoot_charpoly,
        Matrix.charpoly_toLin', Polynomial.IsRoot.def, Matrix.eval_charpoly,
        Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hμ
      exact hμ
    rw [det_sub_covA_eq P_Y x hex, mul_eq_zero] at hdet_zero
    have hprod_ne : ∏ j : Fin M, (μ - P_Y x j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hex j)
    exact hdet_zero.resolve_left hprod_ne

/-- Every solution `μ` to the secular equation `1 + ∑ j, (P_Y x j)^2 / (μ - P_Y x j) = 0`
away from `{P_Y x j}` satisfies the strict inequality `μ < P_Y x y_max`. -/
theorem secular_covA_lt_max {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y) (x : X)
    {μ : ℝ} (hμ : ∀ j : Fin M, μ ≠ P_Y x j)
    (hsec : 1 + ∑ j : Fin M, (P_Y x j) ^ 2 / (μ - P_Y x j) = 0)
    {y_max : Fin M} (hmax : ∀ j : Fin M, P_Y x j ≤ P_Y x y_max) :
    μ < P_Y x y_max := by
  by_contra! hle
  have hsum_nonneg : 0 ≤ ∑ j : Fin M, (P_Y x j) ^ 2 / (μ - P_Y x j) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hden : 0 < μ - P_Y x j :=
      sub_pos.mpr (lt_of_le_of_ne ((hmax j).trans hle) (hμ j).symm)
    exact div_nonneg (pow_nonneg (hP.nonneg x j) 2) hden.le
  linarith

/-- Every eigenvalue `μ` of `covA P_Y x` is bounded above by the maximum label probability
`P_Y x y_max`. -/
theorem eigenvalue_covA_le_max {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y) (x : X)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (covA P_Y x)) {y_max : Fin M}
    (hmax : ∀ j : Fin M, P_Y x j ≤ P_Y x y_max) :
    μ ≤ P_Y x y_max := by
  rcases eigenvalue_covA_dichotomy P_Y x hμ with ⟨j, rfl⟩ | ⟨hμ_ne, hsec⟩
  · exact hmax j
  · exact (secular_covA_lt_max hP x hμ_ne hsec hmax).le

/-- Secular-equation dichotomy and maximum-probability upper bound for all real eigenvalues of
`covA P_Y x`. -/
theorem lemma_spectrum {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y) (x : X)
    {y_max : Fin M} (hmax : ∀ j : Fin M, P_Y x j ≤ P_Y x y_max) :
    (∀ μ ∈ spectrum ℝ (covA P_Y x),
      (∃ j : Fin M, μ = P_Y x j) ∨
        ((∀ j : Fin M, μ ≠ P_Y x j) ∧
          1 + ∑ j : Fin M, (P_Y x j) ^ 2 / (μ - P_Y x j) = 0)) ∧
    (∀ μ ∈ spectrum ℝ (covA P_Y x), μ ≤ P_Y x y_max) :=
  ⟨fun _ hμ ↦ eigenvalue_covA_dichotomy P_Y x hμ,
   fun _ hμ ↦ eigenvalue_covA_le_max hP x hμ hmax⟩

/-- Quadratic form upper bound for `covA P_Y x`:
`v ⬝ᵥ (covA P_Y x *ᵥ v) ≤ 2 * P_Y x y_max * (1 - P_Y x y_max) * (v ⬝ᵥ v)` for every vector `v`. -/
theorem dotProduct_covA_mulVec_le {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y) (x : X)
    {y_max : Fin M} (hmax : ∀ y : Fin M, P_Y x y ≤ P_Y x y_max) (v : Fin M → ℝ) :
    v ⬝ᵥ (covA P_Y x *ᵥ v) ≤ 2 * P_Y x y_max * (1 - P_Y x y_max) * (v ⬝ᵥ v) := by
  let p₀ : ℝ := P_Y x y_max
  let q : ℝ := 1 - p₀
  have hp₀_nonneg : 0 ≤ p₀ := hP.nonneg x y_max
  have hq_eq : ∑ y ∈ Finset.univ.erase y_max, P_Y x y = q := by
    have hsum := Finset.sum_erase_add Finset.univ (fun y ↦ P_Y x y) (Finset.mem_univ y_max)
    dsimp [q, p₀]
    linarith [hP.sum_eq_one x]
  have hq_nonneg : 0 ≤ q := by
    rw [← hq_eq]
    exact Finset.sum_nonneg fun y _ ↦ hP.nonneg x y
  by_cases hp₀_half : p₀ ≤ 1 / 2
  · have h1 : v ⬝ᵥ (covA P_Y x *ᵥ v) ≤ ∑ y : Fin M, P_Y x y * (v y) ^ 2 := by
      rw [dotProduct_covA_mulVec]
      linarith [sq_nonneg (∑ y : Fin M, P_Y x y * v y)]
    have h2 : ∑ y : Fin M, P_Y x y * (v y) ^ 2 ≤ p₀ * (v ⬝ᵥ v) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (hmax y) (sq_nonneg (v y))
    have h3 : p₀ * (v ⬝ᵥ v) ≤ 2 * p₀ * (1 - p₀) * (v ⬝ᵥ v) := by
      have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun y _ ↦ mul_self_nonneg (v y)
      have hp : p₀ ≤ 2 * p₀ * (1 - p₀) := by nlinarith
      exact mul_le_mul_of_nonneg_right hp hv_nn
    exact h1.trans (h2.trans h3)
  · push Not at hp₀_half
    let U := Finset.univ.erase y_max
    let R : ℝ := ∑ y ∈ U, P_Y x y * (v y) ^ 2
    let S : ℝ := ∑ y ∈ U, P_Y x y * v y
    let W : ℝ := ∑ y ∈ U, (v y) ^ 2
    have hR_nonneg : 0 ≤ R :=
      Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP.nonneg x y) (sq_nonneg (v y))
    have hR_le_qW : R ≤ q * W := by
      dsimp [R, W]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hy_le : P_Y x y ≤ q := by
        rw [← hq_eq]
        exact Finset.single_le_sum (fun y' _ ↦ hP.nonneg x y') hy
      exact mul_le_mul_of_nonneg_right hy_le (sq_nonneg (v y))
    have hCS : S ^ 2 ≤ q * R := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq U
        (fun y : Fin M ↦ Real.sqrt (P_Y x y))
        (fun y : Fin M ↦ Real.sqrt (P_Y x y) * v y)
      have h1 : (∑ y ∈ U, Real.sqrt (P_Y x y) * (Real.sqrt (P_Y x y) * v y)) = S := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hP.nonneg x y)]
      have h2 : (∑ y ∈ U, (Real.sqrt (P_Y x y)) ^ 2) = q := by
        rw [← hq_eq]
        refine Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hP.nonneg x y)
      have h3 : (∑ y ∈ U, (Real.sqrt (P_Y x y) * v y) ^ 2) = R := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hP.nonneg x y)]
      rwa [h1, h2, h3] at hcs
    have hv_split : v ⬝ᵥ v = (v y_max) ^ 2 + W := by
      have hsum := Finset.sum_erase_add Finset.univ (fun y ↦ (v y) ^ 2) (Finset.mem_univ y_max)
      have hdot : v ⬝ᵥ v = ∑ y : Fin M, (v y) ^ 2 := by
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      dsimp [W, U]
      linarith
    have hquad_split : v ⬝ᵥ (covA P_Y x *ᵥ v) =
        p₀ * (v y_max) ^ 2 + R - (p₀ * v y_max + S) ^ 2 := by
      rw [dotProduct_covA_mulVec]
      have hsum1 := Finset.sum_erase_add Finset.univ
        (fun y ↦ P_Y x y * (v y) ^ 2) (Finset.mem_univ y_max)
      have hsum2 := Finset.sum_erase_add Finset.univ
        (fun y ↦ P_Y x y * v y) (Finset.mem_univ y_max)
      dsimp [R, S, U, p₀]
      rw [← hsum1, ← hsum2]
      ring
    rw [hv_split, hquad_split]
    change p₀ * (v y_max) ^ 2 + R - (p₀ * v y_max + S) ^ 2 ≤
      2 * p₀ * q * ((v y_max) ^ 2 + W)
    rcases eq_or_lt_of_le hq_nonneg with hq0 | hq_pos
    · rw [← hq0, zero_mul] at hR_le_qW hCS
      have hR0 : R = 0 := le_antisymm hR_le_qW hR_nonneg
      have hS0 : S = 0 := sq_eq_zero_iff.mp (le_antisymm hCS (sq_nonneg S))
      have hp1 : p₀ = 1 := by dsimp [q] at hq0; linarith
      rw [← hq0, hR0, hS0, hp1]
      linarith
    · have hpq : q < p₀ := by dsimp [q]; linarith
      have hp₀_eq : p₀ = 1 - q := by dsimp [q]; ring
      have h_id : 2 * p₀ * q * ((v y_max) ^ 2 + W) -
          (p₀ * (v y_max) ^ 2 + R - (p₀ * v y_max + S) ^ 2) =
          p₀ * q * (v y_max + S / q) ^ 2 +
            ((p₀ - q) / q) * (q * R - S ^ 2) +
            2 * p₀ * (q * W - R) := by
        have hq_ne : q ≠ 0 := hq_pos.ne'
        rw [hp₀_eq]
        field_simp [hq_ne]
        ring
      have h_term1 : 0 ≤ p₀ * q * (v y_max + S / q) ^ 2 := by positivity
      have h_term2 : 0 ≤ ((p₀ - q) / q) * (q * R - S ^ 2) :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hpq.le) hq_pos.le) (sub_nonneg.mpr hCS)
      have h_term3 : 0 ≤ 2 * p₀ * (q * W - R) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr hR_le_qW)
      linarith

/-- Upper bound on the largest eigenvalue of the single-input label covariance matrix
`covA P_Y x`:
`\lambda_1(\mathbf{A}(x)) \le 2 P_{Y|X}(y_{\max} \mid x)(1 - P_{Y|X}(y_{\max} \mid x))`. -/
theorem maxEigenvalue_covA_le [NeZero M] {P_Y : X → Fin M → ℝ} (hP : IsCondProbDist P_Y)
    (x : X) {y_max : Fin M} (hmax : ∀ y : Fin M, P_Y x y ≤ P_Y x y_max) :
    maxEigenvalue (covA P_Y x) ≤ 2 * P_Y x y_max * (1 - P_Y x y_max) :=
  maxEigenvalue_le_of_dotProduct_mulVec_le (isHermitian_covA P_Y x)
    (dotProduct_covA_mulVec_le hP x hmax)

/-- The largest eigenvalue of the block-diagonal covariance matrix `blockCovA P_Y xSeq` equals the
maximum over `i : Fin n` of `maxEigenvalue (covA P_Y (xSeq i))`. -/
theorem maxEigenvalue_blockCovA_eq_sup [NeZero M] [NeZero n]
    (P_Y : X → Fin M → ℝ) (xSeq : Fin n → X) :
    maxEigenvalue (blockCovA P_Y xSeq) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin n ↦ maxEigenvalue (covA P_Y (xSeq i))) := by
  let C := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin n ↦ maxEigenvalue (covA P_Y (xSeq i)))
  refine le_antisymm ?_ ?_
  · refine maxEigenvalue_le_of_dotProduct_mulVec_le
      (isHermitian_blockCovA P_Y xSeq) fun v ↦ ?_
    rw [dotProduct_blockCovA_mulVec]
    have hnorm : v ⬝ᵥ v = ∑ i : Fin n, (fun y ↦ v (i, y)) ⬝ᵥ (fun y ↦ v (i, y)) := by
      simp [dotProduct, Fintype.sum_prod_type]
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let v_i : Fin M → ℝ := fun y ↦ v (i, y)
    have h1 := dotProduct_mulVec_le_maxEigenvalue (isHermitian_covA P_Y (xSeq i)) v_i
    have h2 : maxEigenvalue (covA P_Y (xSeq i)) ≤ C :=
      Finset.le_sup' (fun j : Fin n ↦ maxEigenvalue (covA P_Y (xSeq j))) (Finset.mem_univ i)
    have hv_nn : 0 ≤ v_i ⬝ᵥ v_i := Finset.sum_nonneg fun y _ ↦ mul_self_nonneg (v_i y)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hv_nn)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [maxEigenvalue_le_iff (isHermitian_covA P_Y (xSeq i))]
    intro j
    let hHi := isHermitian_covA P_Y (xSeq i)
    let u : Fin M → ℝ := ⇑(hHi.eigenvectorBasis j)
    let v : Fin n × Fin M → ℝ := fun p ↦ if p.1 = i then u p.2 else 0
    have hu_eig : hHi.eigenvalues j = u ⬝ᵥ (covA P_Y (xSeq i) *ᵥ u) := by
      simpa [u] using hHi.eigenvalues_eq j
    have hu_norm : u ⬝ᵥ u = 1 := eigenvectorBasis_dotProduct_self hHi j
    have hv_quad : v ⬝ᵥ (blockCovA P_Y xSeq *ᵥ v) = u ⬝ᵥ (covA P_Y (xSeq i) *ᵥ u) := by
      rw [dotProduct_blockCovA_mulVec, Finset.sum_eq_single i]
      · simp [v]
      · intro r _ hri
        simp [v, hri]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hsum : v ⬝ᵥ v = ∑ r : Fin n, (fun y ↦ v (r, y)) ⬝ᵥ (fun y ↦ v (r, y)) := by
        simp [dotProduct, Fintype.sum_prod_type]
      rw [hsum, Finset.sum_eq_single i]
      · simpa [v] using hu_norm
      · intro r _ hri
        simp [v, hri]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hle := dotProduct_mulVec_le_maxEigenvalue (isHermitian_blockCovA P_Y xSeq) v
    rw [hv_quad, ← hu_eig, hv_norm, mul_one] at hle
    exact hle

/-- Combined statement of the label covariance positive-semidefiniteness and largest-eigenvalue
bounds for `\mathbf{A}(x_i)` and `\mathbf{A}(x^n)`. -/
theorem lemma_lambda_1_ub [NeZero M] [NeZero n] {P_Y : X → Fin M → ℝ}
    (hP : IsCondProbDist P_Y) (xSeq : Fin n → X) (y_max : Fin n → Fin M)
    (hmax : ∀ i y, P_Y (xSeq i) y ≤ P_Y (xSeq i) (y_max i)) :
    (∀ i : Fin n, (covA P_Y (xSeq i)).PosSemidef) ∧
    (∀ i : Fin n,
      maxEigenvalue (covA P_Y (xSeq i)) ≤
        2 * P_Y (xSeq i) (y_max i) * (1 - P_Y (xSeq i) (y_max i))) ∧
    maxEigenvalue (blockCovA P_Y xSeq) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ maxEigenvalue (covA P_Y (xSeq i))) :=
  ⟨fun i ↦ posSemidef_covA hP (xSeq i),
   fun i ↦ maxEigenvalue_covA_le hP (xSeq i) (hmax i),
   maxEigenvalue_blockCovA_eq_sup P_Y xSeq⟩

end CovarianceSpectrum

end Papers.arxiv_2509_20882
