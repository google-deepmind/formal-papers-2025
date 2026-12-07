module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabiana Camattari, Sabrina Guastavino,
   Francesco Marchetti, and Emma Perracchione, "Feature Understanding and Sparsity Enhancement
   via 2-Layered kernel machines (2L-FUSE)", arXiv:2509.07806 (v1),
   https://arxiv.org/abs/2509.07806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2509_07806.KernelOps

import Mathlib.Analysis.Matrix.PosDef

/-!
# Spectral Feature Ranking and 2L-FUSE Dimensionality Reduction

Formalization of the spectral feature-ranking and dimensionality-reduction theory of two-layered
kernel machines (2L-FUSE) on `EuclideanSpace ℝ (Fin d)`: canonical decreasing spectral
decomposition of $\mathsf{\Theta} = S^{\intercal} S$, equivalence of two-layered and mapped
isotropic interpolation, rank-$p$ 2L-FUSE feature truncation, and isotropic / diagonal anisotropic
feature selection (Remark 3.1). Ridge regularization, the Remark 3.2 counterexample, and concrete
non-degenerate witnesses live in `Papers.arxiv_2509_07806.RidgeAndWitness`.

## Source correspondence

`MainArXive.tex` (`arXiv:2509.07806v1`, Subsec. 3.2, lines 377–430):
* Spectral decomposition (lines 379–383): `shapeEigenvalues`, `antitone_shapeEigenvalues`,
  `shapeEigenbasisMatrix`, `shapeMatrix_eq_eigen_decomp`.
* Proposition 3.2 (lines 385–409): `spectralFeatureLinearEquiv`,
  `injective_spectralFeatureMap_comp_iff`,
  `nodalInterpolant_twoLayeredKernel_eq_spectralFeatureMap`,
  `nodalInterpolant_twoLayeredKernel_eq_shapeEigen`.
* Rank-$p$ 2L-FUSE reduction and $p = 1$ case (lines 411–424): `truncatedShapeFactor`,
  `shapeMatrix_truncatedShapeFactor`, `nodalInterpolant_truncatedShapeFactor_eq_reducedFeatureMap`,
  `ridgePredictor_truncatedShapeFactor_eq_reducedFeatureMap`, `reducedFeatureMap_one_apply_zero`.
* Remark 3.1 (lines 427–430): `shapeEigenvalues_diagonal_of_antitone`,
  `nodalInterpolant_twoLayeredKernel_smul_one`, `twoLayeredKernel_diagonal_eq_coordPrefixProj`,
  `nodalInterpolant_diagonal_eq_coordPrefixProj`, `ridgePredictor_diagonal_eq_coordPrefixProj`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_07806

open Matrix Set Unitary
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Canonical Decreasing Spectral Decomposition of `shapeMatrix S` -/

section SpectralDecomposition
variable {d : ℕ}
/-- Eigenvalues $\lambda_0 \ge \dots \ge \lambda_{d-1}$ of $\mathsf{\Theta} = S^{\intercal} S$,
sorted in decreasing (`Antitone`) order via `Tuple.sortDesc`. -/
def shapeEigenvalues (S : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  (isHermitian_shapeMatrix S).eigenvalues ∘ Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues
/-- Definitional formula for `shapeEigenvalues`. -/
theorem shapeEigenvalues_def (S : Matrix (Fin d) (Fin d) ℝ) :
    shapeEigenvalues S = (isHermitian_shapeMatrix S).eigenvalues ∘
      Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues := by rfl
theorem shapeEigenvalues_apply (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    shapeEigenvalues S k = (isHermitian_shapeMatrix S).eigenvalues
      (Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues k) := by rfl
/-- The eigenvalues `shapeEigenvalues S` are decreasing (`Antitone`). -/
theorem antitone_shapeEigenvalues (S : Matrix (Fin d) (Fin d) ℝ) :
    Antitone (shapeEigenvalues S) := Tuple.antitone_sortDesc _
/-- Every eigenvalue in `shapeEigenvalues S` is nonnegative. -/
theorem shapeEigenvalues_nonneg (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    0 ≤ shapeEigenvalues S k := (posSemidef_shapeMatrix S).eigenvalues_nonneg _
/-- If `IsUnit S.det`, every eigenvalue in `shapeEigenvalues S` is strictly positive. -/
theorem shapeEigenvalues_pos_of_isUnit_det {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) (k : Fin d) : 0 < shapeEigenvalues S k :=
  ((posDef_shapeMatrix_iff_isUnit_det S).mpr hS).eigenvalues_pos _
/-- All eigenvalues in `shapeEigenvalues S` are strictly positive iff `IsUnit S.det`. -/
theorem forall_shapeEigenvalues_pos_iff_isUnit_det (S : Matrix (Fin d) (Fin d) ℝ) :
    (∀ k : Fin d, 0 < shapeEigenvalues S k) ↔ IsUnit S.det := by
  rw [← posDef_shapeMatrix_iff_isUnit_det, (isHermitian_shapeMatrix S).posDef_iff_eigenvalues_pos]
  let σ := Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues
  exact ⟨fun h i ↦ by simpa [shapeEigenvalues_apply, σ] using h (σ.symm i), fun h k ↦ h (σ k)⟩
/-- Sum of `shapeEigenvalues S` equals `(shapeMatrix S).trace`. -/
theorem sum_shapeEigenvalues (S : Matrix (Fin d) (Fin d) ℝ) :
    ∑ k : Fin d, shapeEigenvalues S k = (shapeMatrix S).trace := by
  simp only [shapeEigenvalues_apply]
  rw [Equiv.sum_comp (Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues)]
  simpa using ((isHermitian_shapeMatrix S).trace_eq_sum_eigenvalues).symm
/-- Product of `shapeEigenvalues S` equals `(shapeMatrix S).det`. -/
theorem prod_shapeEigenvalues (S : Matrix (Fin d) (Fin d) ℝ) :
    ∏ k : Fin d, shapeEigenvalues S k = (shapeMatrix S).det := by
  simp only [shapeEigenvalues_apply]
  rw [Equiv.prod_comp (Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues)]
  simpa using ((isHermitian_shapeMatrix S).det_eq_prod_eigenvalues).symm
/-- Orthogonal matrix $V \in \mathbb{R}^{d \times d}$ whose columns form an orthonormal eigenbasis
of `shapeMatrix S` ordered consistently with `shapeEigenvalues S`. -/
def shapeEigenbasisMatrix (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k ↦
    ((isHermitian_shapeMatrix S).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i
      (Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues k)
/-- Definitional formula for `shapeEigenbasisMatrix`. -/
theorem shapeEigenbasisMatrix_def (S : Matrix (Fin d) (Fin d) ℝ) :
    shapeEigenbasisMatrix S = Matrix.of fun i k ↦
      ((isHermitian_shapeMatrix S).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i
        (Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues k) := by rfl
theorem shapeEigenbasisMatrix_apply (S : Matrix (Fin d) (Fin d) ℝ) (i k : Fin d) :
    shapeEigenbasisMatrix S i k =
      ((isHermitian_shapeMatrix S).eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) i
        (Tuple.sortDesc (isHermitian_shapeMatrix S).eigenvalues k) := by rfl
@[simp, grind =] theorem shapeEigenbasisMatrix_mul_transpose (S : Matrix (Fin d) (Fin d) ℝ) :
    shapeEigenbasisMatrix S * (shapeEigenbasisMatrix S)ᵀ = 1 := by
  let hΘ := isHermitian_shapeMatrix S
  let U : Matrix (Fin d) (Fin d) ℝ := hΘ.eigenvectorUnitary
  let σ := Tuple.sortDesc hΘ.eigenvalues
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hΘ.eigenvectorUnitary
  ext i j
  calc (shapeEigenbasisMatrix S * (shapeEigenbasisMatrix S)ᵀ) i j
      = ∑ k : Fin d, U i (σ k) * U j (σ k) := by
          simp [Matrix.mul_apply, shapeEigenbasisMatrix_apply, U, σ]
    _ = ∑ m : Fin d, U i m * U j m := Equiv.sum_comp σ fun m ↦ U i m * U j m
    _ = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by simp [← hU, Matrix.mul_apply]
@[simp, grind =] theorem transpose_mul_shapeEigenbasisMatrix (S : Matrix (Fin d) (Fin d) ℝ) :
    (shapeEigenbasisMatrix S)ᵀ * shapeEigenbasisMatrix S = 1 :=
  mul_eq_one_comm.mp (shapeEigenbasisMatrix_mul_transpose S)
/-- `shapeEigenbasisMatrix S` has invertible determinant in $\mathbb{R}$. -/
theorem isUnit_det_shapeEigenbasisMatrix (S : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (shapeEigenbasisMatrix S).det := by
  have h : (shapeEigenbasisMatrix S).det * ((shapeEigenbasisMatrix S)ᵀ).det = 1 := by
    rw [← Matrix.det_mul, shapeEigenbasisMatrix_mul_transpose, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)
/-- Column `k` of `shapeEigenbasisMatrix S` is an eigenvector of `shapeMatrix S` with eigenvalue
`shapeEigenvalues S k`. -/
theorem shapeMatrix_mulVec_shapeEigenbasisMatrix_col (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    shapeMatrix S *ᵥ (fun j ↦ shapeEigenbasisMatrix S j k) =
      shapeEigenvalues S k • (fun j ↦ shapeEigenbasisMatrix S j k) := by
  let hΘ := isHermitian_shapeMatrix S
  let σ := Tuple.sortDesc hΘ.eigenvalues
  have hcol : (fun j ↦ shapeEigenbasisMatrix S j k) = ⇑(hΘ.eigenvectorBasis (σ k)) := by
    ext j; rw [shapeEigenbasisMatrix_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]
  rw [hcol, shapeEigenvalues_apply]; exact hΘ.mulVec_eigenvectorBasis (σ k)
/-- Canonical decreasing spectral decomposition $S^{\intercal} S = V \, \mathrm{diag}(\lambda) \,
V^{\intercal}$ of `shapeMatrix S`. -/
theorem shapeMatrix_eq_eigen_decomp (S : Matrix (Fin d) (Fin d) ℝ) :
    shapeMatrix S = shapeEigenbasisMatrix S * Matrix.diagonal (shapeEigenvalues S) *
      (shapeEigenbasisMatrix S)ᵀ := by
  let hΘ := isHermitian_shapeMatrix S
  let U : Matrix (Fin d) (Fin d) ℝ := hΘ.eigenvectorUnitary
  let σ := Tuple.sortDesc hΘ.eigenvalues
  have hspec : shapeMatrix S = U * Matrix.diagonal hΘ.eigenvalues * Uᵀ := by
    have h1 := hΘ.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h1
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using h1
  ext i j; rw [hspec, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, shapeEigenbasisMatrix_apply,
    shapeEigenvalues_apply]
  exact (Equiv.sum_comp σ fun m ↦ U i m * hΘ.eigenvalues m * U j m).symm
end SpectralDecomposition

/-! ### 2. Equivalence of Two-Layered Interpolation and Mapped Isotropic Interpolation -/

section MappedInterpolation
variable {d : ℕ}
private lemma isUnit_det_of_transpose_mul_self_eq_one {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : Vᵀ * V = 1) : IsUnit V.det := by
  have h : (Vᵀ).det * V.det = 1 := by rw [← Matrix.det_mul, hV, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h)
/-- Matrix-operator representation of `spectralFeatureMap V lam` as the Euclidean linear map of
$\mathrm{diag}(\sqrt{\lambda}) V^{\intercal}$. -/
theorem toEuclideanLin_diagonal_sqrt_mul_transpose (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (Matrix.diagonal (fun k ↦ Real.sqrt (lam k)) * Vᵀ) x =
      spectralFeatureMap V lam x := by
  ext k
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_mul,
    Matrix.transpose_apply, spectralFeatureMap_apply, Finset.mul_sum, mul_assoc]
private lemma diagonal_sqrt_inv_mul {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) :
    Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹) *
      Matrix.diagonal (fun k ↦ Real.sqrt (lam k)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one using 2
  ext k; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam k)).ne'
/-- Linear automorphism $\bar{x} = \mathrm{diag}(\sqrt{\lambda}) V^{\intercal} x$ of
`EuclideanSpace ℝ (Fin d)` induced by `spectralFeatureMap V lam` when `IsUnit V.det` and
`∀ k, 0 < lam k`. -/
def spectralFeatureLinearEquiv {V : Matrix (Fin d) (Fin d) ℝ} (hV : IsUnit V.det)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := spectralFeatureMap V lam
  map_add' x y := by simp only [← toEuclideanLin_diagonal_sqrt_mul_transpose, map_add]
  map_smul' r x := by
    simp only [← toEuclideanLin_diagonal_sqrt_mul_transpose, map_smul, RingHom.id_apply]
  invFun := Matrix.toEuclideanLin ((Vᵀ)⁻¹ * Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹))
  left_inv x := by
    have hVT : IsUnit (Vᵀ).det := by rwa [Matrix.det_transpose]
    have hmul : ((Vᵀ)⁻¹ * Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹)) *
        (Matrix.diagonal (fun k ↦ Real.sqrt (lam k)) * Vᵀ) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), diagonal_sqrt_inv_mul hlam,
        Matrix.one_mul, Matrix.nonsing_inv_mul Vᵀ hVT]
    rw [← toEuclideanLin_diagonal_sqrt_mul_transpose]; ext k
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  right_inv y := by
    have hVT : IsUnit (Vᵀ).det := by rwa [Matrix.det_transpose]
    have hmul : (Matrix.diagonal (fun k ↦ Real.sqrt (lam k)) * Vᵀ) *
        ((Vᵀ)⁻¹ * Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹)) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, Matrix.mul_nonsing_inv Vᵀ hVT, Matrix.one_mul,
        mul_eq_one_comm.mp (diagonal_sqrt_inv_mul hlam)]
    rw [← toEuclideanLin_diagonal_sqrt_mul_transpose]; ext k
    rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
/-- Definitional formula for `spectralFeatureLinearEquiv`. -/
theorem spectralFeatureLinearEquiv_def {V : Matrix (Fin d) (Fin d) ℝ} (hV : IsUnit V.det)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) (x : EuclideanSpace ℝ (Fin d)) :
    spectralFeatureLinearEquiv hV hlam x = spectralFeatureMap V lam x := by rfl
@[simp, grind =] theorem spectralFeatureLinearEquiv_apply {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : IsUnit V.det) {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k)
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralFeatureLinearEquiv hV hlam x = spectralFeatureMap V lam x := by rfl
@[simp, grind =] theorem spectralFeatureLinearEquiv_symm_apply {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : IsUnit V.det) {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k)
    (y : EuclideanSpace ℝ (Fin d)) :
    (spectralFeatureLinearEquiv hV hlam).symm y =
      Matrix.toEuclideanLin ((Vᵀ)⁻¹ * Matrix.diagonal (fun k ↦ (Real.sqrt (lam k))⁻¹)) y := by rfl
/-- Under `IsUnit V.det` and `∀ k, 0 < lam k`, `spectralFeatureMap V lam` preserves pairwise
distinctness (`Function.Injective`) of any node family `x`. -/
theorem injective_spectralFeatureMap_comp_iff {ι : Type*} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : IsUnit V.det) {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (spectralFeatureMap V lam ∘ x) ↔ Function.Injective x :=
  (spectralFeatureLinearEquiv hV hlam).injective.of_comp_iff x
/-- Orthogonal-matrix specialization (`Vᵀ * V = 1`) of
`injective_spectralFeatureMap_comp_iff`. -/
theorem injective_spectralFeatureMap_comp_iff_of_transpose_mul_self {ι : Type*}
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : Vᵀ * V = 1)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) (x : ι → EuclideanSpace ℝ (Fin d)) :
    Function.Injective (spectralFeatureMap V lam ∘ x) ↔ Function.Injective x :=
  injective_spectralFeatureMap_comp_iff (isUnit_det_of_transpose_mul_self_eq_one hV) hlam x
/-- Canonical eigenbasis specialization: when `IsUnit S.det`, mapping nodes by
`spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S)` preserves injectivity. -/
theorem injective_spectralFeatureMap_shapeEigen_comp_iff {ι : Type*}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) (x : ι → EuclideanSpace ℝ (Fin d)) :
    Function.Injective
        (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) ∘ x) ↔
      Function.Injective x :=
  injective_spectralFeatureMap_comp_iff (isUnit_det_shapeEigenbasisMatrix S)
    (shapeEigenvalues_pos_of_isUnit_det hS) x
/-- Kernel equivalence for any spectral factorization $\mathsf{\Theta} = V \, \mathrm{diag}(\lambda)
\, V^{\intercal}$ with `∀ k, 0 ≤ lam k`. -/
theorem twoLayeredKernel_eq_isotropicKernel_spectralFeatureMap (ϕ : ℝ → ℝ)
    {S V : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hΘ : shapeMatrix S = V * Matrix.diagonal lam * Vᵀ) (hlam : ∀ k, 0 ≤ lam k)
    (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ S x z =
      isotropicKernel ϕ 1 (spectralFeatureMap V lam x) (spectralFeatureMap V lam z) := by
  rw [twoLayeredKernel_def, hΘ, ← norm_spectralFeatureMap_sub V hlam x z, isotropicKernel_one_apply]
/-- Collocation matrix equality between `twoLayeredKernel ϕ S` on `x` and `isotropicKernel ϕ 1` on
`spectralFeatureMap V lam ∘ x`. -/
theorem kernelCollocMatrix_twoLayeredKernel_eq_spectralFeatureMap {ι : Type*} (ϕ : ℝ → ℝ)
    {S V : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hΘ : shapeMatrix S = V * Matrix.diagonal lam * Vᵀ) (hlam : ∀ k, 0 ≤ lam k)
    (x : ι → EuclideanSpace ℝ (Fin d)) :
    kernelCollocMatrix (twoLayeredKernel ϕ S) x =
      kernelCollocMatrix (isotropicKernel ϕ 1) (spectralFeatureMap V lam ∘ x) :=
  kernelCollocMatrix_congr fun i j ↦
    twoLayeredKernel_eq_isotropicKernel_spectralFeatureMap ϕ hΘ hlam (x i) (x j)
/-- Parameter-free kernel equivalence via `(shapeEigenbasisMatrix S, shapeEigenvalues S)`. -/
theorem twoLayeredKernel_eq_shapeEigen (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ S x z = isotropicKernel ϕ 1
      (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) x)
      (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) z) :=
  twoLayeredKernel_eq_isotropicKernel_spectralFeatureMap ϕ
    (shapeMatrix_eq_eigen_decomp S) (shapeEigenvalues_nonneg S) x z
/-- Parameter-free collocation matrix equality via
`(shapeEigenbasisMatrix S, shapeEigenvalues S)`. -/
theorem kernelCollocMatrix_twoLayeredKernel_eq_shapeEigen {ι : Type*} (ϕ : ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    kernelCollocMatrix (twoLayeredKernel ϕ S) x = kernelCollocMatrix (isotropicKernel ϕ 1)
      (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) ∘ x) :=
  kernelCollocMatrix_twoLayeredKernel_eq_spectralFeatureMap ϕ
    (shapeMatrix_eq_eigen_decomp S) (shapeEigenvalues_nonneg S) x
end MappedInterpolation

section MappedPredictors
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Nodal coefficients for `twoLayeredKernel ϕ S` on `x` equal those for `isotropicKernel ϕ 1` on
`spectralFeatureMap V lam ∘ x`. -/
theorem nodalCoeffs_twoLayeredKernel_eq_spectralFeatureMap (ϕ : ℝ → ℝ)
    {S V : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hΘ : shapeMatrix S = V * Matrix.diagonal lam * Vᵀ) (hlam : ∀ k, 0 ≤ lam k)
    (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ) :
    nodalCoeffs (twoLayeredKernel ϕ S) x fVec =
      nodalCoeffs (isotropicKernel ϕ 1) (spectralFeatureMap V lam ∘ x) fVec :=
  nodalCoeffs_congr
    (fun i j ↦ twoLayeredKernel_eq_isotropicKernel_spectralFeatureMap ϕ hΘ hlam (x i) (x j)) fVec
/-- Exact interpolant identity $s_{\mathsf{\Sigma}}(z) = s(\bar{z})$ between `twoLayeredKernel ϕ S`
on `x` and `isotropicKernel ϕ 1` on `spectralFeatureMap V lam ∘ x`. -/
theorem nodalInterpolant_twoLayeredKernel_eq_spectralFeatureMap (ϕ : ℝ → ℝ)
    {S V : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hΘ : shapeMatrix S = V * Matrix.diagonal lam * Vᵀ) (hlam : ∀ k, 0 ≤ lam k)
    (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    nodalInterpolant (twoLayeredKernel ϕ S) x fVec z =
      nodalInterpolant (isotropicKernel ϕ 1) (spectralFeatureMap V lam ∘ x) fVec
        (spectralFeatureMap V lam z) :=
  nodalInterpolant_map_eq_of_kernel_eq
    (fun i j ↦ twoLayeredKernel_eq_isotropicKernel_spectralFeatureMap ϕ hΘ hlam (x i) (x j))
    (fun i ↦ twoLayeredKernel_eq_isotropicKernel_spectralFeatureMap ϕ hΘ hlam z (x i)) fVec
/-- Ridge predictor equivalence between `twoLayeredKernel ϕ S` on `x` and `isotropicKernel ϕ 1` on
`spectralFeatureMap V lam ∘ x`. -/
theorem ridgePredictor_twoLayeredKernel_eq_spectralFeatureMap (ϕ : ℝ → ℝ)
    {S V : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hΘ : shapeMatrix S = V * Matrix.diagonal lam * Vᵀ) (hlam : ∀ k, 0 ≤ lam k)
    (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ridgePredictor (twoLayeredKernel ϕ S) x reg fVec z =
      ridgePredictor (isotropicKernel ϕ 1) (spectralFeatureMap V lam ∘ x) reg fVec
        (spectralFeatureMap V lam z) :=
  ridgePredictor_map_eq_of_kernel_eq
    (fun i j ↦ twoLayeredKernel_eq_isotropicKernel_spectralFeatureMap ϕ hΘ hlam (x i) (x j))
    (fun i ↦ twoLayeredKernel_eq_isotropicKernel_spectralFeatureMap ϕ hΘ hlam z (x i)) reg fVec
/-- Parameter-free nodal coefficient identity via
`(shapeEigenbasisMatrix S, shapeEigenvalues S)`. -/
theorem nodalCoeffs_twoLayeredKernel_eq_shapeEigen (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ) :
    nodalCoeffs (twoLayeredKernel ϕ S) x fVec = nodalCoeffs (isotropicKernel ϕ 1)
      (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) ∘ x) fVec :=
  nodalCoeffs_twoLayeredKernel_eq_spectralFeatureMap ϕ
    (shapeMatrix_eq_eigen_decomp S) (shapeEigenvalues_nonneg S) x fVec
/-- Parameter-free nodal interpolant identity $s_{\mathsf{\Sigma}}(z) = s(\bar{z})$ via
`(shapeEigenbasisMatrix S, shapeEigenvalues S)`. -/
theorem nodalInterpolant_twoLayeredKernel_eq_shapeEigen (ϕ : ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    nodalInterpolant (twoLayeredKernel ϕ S) x fVec z = nodalInterpolant (isotropicKernel ϕ 1)
      (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) ∘ x) fVec
      (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) z) :=
  nodalInterpolant_twoLayeredKernel_eq_spectralFeatureMap ϕ
    (shapeMatrix_eq_eigen_decomp S) (shapeEigenvalues_nonneg S) x fVec z
/-- Parameter-free ridge predictor identity via `(shapeEigenbasisMatrix S, shapeEigenvalues S)`. -/
theorem ridgePredictor_twoLayeredKernel_eq_shapeEigen (ϕ : ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ridgePredictor (twoLayeredKernel ϕ S) x reg fVec z = ridgePredictor (isotropicKernel ϕ 1)
      (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) ∘ x) reg fVec
      (spectralFeatureMap (shapeEigenbasisMatrix S) (shapeEigenvalues S) z) :=
  ridgePredictor_twoLayeredKernel_eq_spectralFeatureMap ϕ
    (shapeMatrix_eq_eigen_decomp S) (shapeEigenvalues_nonneg S) x reg fVec z
end MappedPredictors

/-! ### 3. 2L-FUSE Truncated $p$-Feature Dimensionality Reduction -/

section TruncatedReduction
variable {d p : ℕ}
/-- Spectrally truncated weight factor
$\tilde{\mathsf{\Sigma}} = \mathrm{diag}(\sqrt{\lambda_1}, \dots, \sqrt{\lambda_p}, 0, \dots, 0) \,
V^{\intercal} \in \mathbb{R}^{d \times d}$ retaining the leading `p` eigen-directions. -/
def truncatedShapeFactor (p : ℕ) (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun k : Fin d ↦ if k.1 < p then Real.sqrt (lam k) else 0) * Vᵀ
/-- Definitional formula for `truncatedShapeFactor`. -/
theorem truncatedShapeFactor_def (p : ℕ) (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    truncatedShapeFactor p V lam =
      Matrix.diagonal (fun k : Fin d ↦ if k.1 < p then Real.sqrt (lam k) else 0) * Vᵀ := by rfl
@[simp, grind =] theorem truncatedShapeFactor_zero_left (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : truncatedShapeFactor 0 V lam = 0 := by simp [truncatedShapeFactor_def]
@[simp, grind =] theorem truncatedShapeFactor_self (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) :
    truncatedShapeFactor d V lam = Matrix.diagonal (fun k ↦ Real.sqrt (lam k)) * Vᵀ := by
  rw [truncatedShapeFactor_def]; congr 1; ext i j; simp [Matrix.diagonal]
private lemma shapeMatrix_diagonal_mul_transpose (w : Fin d → ℝ) (V : Matrix (Fin d) (Fin d) ℝ) :
    shapeMatrix (Matrix.diagonal w * Vᵀ) = V * Matrix.diagonal (fun k ↦ (w k) ^ 2) * Vᵀ := by
  rw [shapeMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  calc V * Matrix.diagonal w * (Matrix.diagonal w * Vᵀ)
      = V * (Matrix.diagonal w * Matrix.diagonal w) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun k ↦ (w k) ^ 2) * Vᵀ := by
        rw [Matrix.diagonal_mul_diagonal]; simp only [sq]
/-- For `hp : p ≤ d` and nonnegative prefix eigenvalues,
`shapeMatrix (truncatedShapeFactor p V lam)` equals `truncatedShapeMatrix p V lam`. -/
theorem shapeMatrix_truncatedShapeFactor_of_le (hp : p ≤ d) (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ k : Fin p, 0 ≤ lam (Fin.castLE hp k)) :
    shapeMatrix (truncatedShapeFactor p V lam) = truncatedShapeMatrix p V lam := by
  rw [truncatedShapeFactor_def, shapeMatrix_diagonal_mul_transpose, truncatedShapeMatrix_def]
  congr 2; ext k j; by_cases hk : k.1 < p
  · simp [Matrix.diagonal, hk, Real.sq_sqrt (by simpa using hlam ⟨k.1, hk⟩)]
  · simp [Matrix.diagonal, hk]
/-- For nonnegative `lam`, `shapeMatrix (truncatedShapeFactor p V lam) = truncatedShapeMatrix p V
lam` for every `p : ℕ`. -/
theorem shapeMatrix_truncatedShapeFactor (p : ℕ) (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    shapeMatrix (truncatedShapeFactor p V lam) = truncatedShapeMatrix p V lam := by
  rw [truncatedShapeFactor_def, shapeMatrix_diagonal_mul_transpose, truncatedShapeMatrix_def]
  congr 2; ext k j; by_cases hk : k.1 < p <;> simp [Matrix.diagonal, hk, Real.sq_sqrt (hlam k)]
/-- Quadratic-form formula $\kappa_{\tilde{\mathsf{\Sigma}}}(x, z) = \phi\bigl(\sqrt{(x - z)^T
\tilde{\mathsf{\Theta}} (x - z)}\bigr)$ for the rank-`p` truncated two-layered kernel. -/
theorem twoLayeredKernel_truncatedShapeFactor_eq_sqrt_quadForm (ϕ : ℝ → ℝ) (hp : p ≤ d)
    (V : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ k : Fin p, 0 ≤ lam (Fin.castLE hp k)) (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ (truncatedShapeFactor p V lam) x z =
      ϕ (Real.sqrt (dotProduct (x.ofLp - z.ofLp)
        (truncatedShapeMatrix p V lam *ᵥ (x.ofLp - z.ofLp)))) := by
  rw [twoLayeredKernel_def, shapeMatrix_truncatedShapeFactor_of_le hp V hlam]
/-- Equivalence between `twoLayeredKernel ϕ (truncatedShapeFactor p V lam)` on $\mathbb{R}^d$ and
`isotropicKernel ϕ 1` on `reducedFeatureMap hp V lam` in $\mathbb{R}^p$. -/
theorem twoLayeredKernel_truncatedShapeFactor_eq_reducedFeatureMap (ϕ : ℝ → ℝ) (hp : p ≤ d)
    (V : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ k : Fin p, 0 ≤ lam (Fin.castLE hp k)) (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ (truncatedShapeFactor p V lam) x z =
      isotropicKernel ϕ 1 (reducedFeatureMap hp V lam x) (reducedFeatureMap hp V lam z) := by
  rw [twoLayeredKernel_truncatedShapeFactor_eq_sqrt_quadForm ϕ hp V hlam,
    ← norm_reducedFeatureMap_sub hp V hlam x z, isotropicKernel_one_apply]
/-- Single-feature specialization (`p = 1`, `1 ≤ d`) of `reducedFeatureMap`: the retained
coordinate equals $\sum_{j=1}^d \sqrt{\lambda_0} \, V_{j,0} \, u_j$. -/
theorem reducedFeatureMap_one_apply_zero (hp1 : 1 ≤ d) (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    reducedFeatureMap hp1 V lam u 0 =
      ∑ j : Fin d, Real.sqrt (lam ⟨0, hp1⟩) * V j ⟨0, hp1⟩ * u j := by
  have h0 : Fin.castLE hp1 (0 : Fin 1) = ⟨0, hp1⟩ := rfl
  rw [reducedFeatureMap_apply, h0, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
end TruncatedReduction

section TruncatedPredictors
variable {d p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Exact 2L-FUSE dimensionality-reduction identity $s_{\tilde{\mathsf{\Sigma}}}(z) = s(\tilde{z})$
for `nodalInterpolant` between $\mathbb{R}^d$ and $\mathbb{R}^p$. -/
theorem nodalInterpolant_truncatedShapeFactor_eq_reducedFeatureMap (ϕ : ℝ → ℝ) (hp : p ≤ d)
    (V : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ k : Fin p, 0 ≤ lam (Fin.castLE hp k))
    (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    nodalInterpolant (twoLayeredKernel ϕ (truncatedShapeFactor p V lam)) x fVec z =
      nodalInterpolant (isotropicKernel ϕ 1) (reducedFeatureMap hp V lam ∘ x) fVec
        (reducedFeatureMap hp V lam z) :=
  nodalInterpolant_map_eq_of_kernel_eq
    (fun i j ↦ twoLayeredKernel_truncatedShapeFactor_eq_reducedFeatureMap ϕ hp V hlam (x i) (x j))
    (fun i ↦ twoLayeredKernel_truncatedShapeFactor_eq_reducedFeatureMap ϕ hp V hlam z (x i)) fVec
/-- Exact 2L-FUSE dimensionality-reduction identity for `ridgePredictor` between $\mathbb{R}^d$ and
$\mathbb{R}^p$. -/
theorem ridgePredictor_truncatedShapeFactor_eq_reducedFeatureMap (ϕ : ℝ → ℝ) (hp : p ≤ d)
    (V : Matrix (Fin d) (Fin d) ℝ) {lam : Fin d → ℝ}
    (hlam : ∀ k : Fin p, 0 ≤ lam (Fin.castLE hp k))
    (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ridgePredictor (twoLayeredKernel ϕ (truncatedShapeFactor p V lam)) x reg fVec z =
      ridgePredictor (isotropicKernel ϕ 1) (reducedFeatureMap hp V lam ∘ x) reg fVec
        (reducedFeatureMap hp V lam z) :=
  ridgePredictor_map_eq_of_kernel_eq
    (fun i j ↦ twoLayeredKernel_truncatedShapeFactor_eq_reducedFeatureMap ϕ hp V hlam (x i) (x j))
    (fun i ↦ twoLayeredKernel_truncatedShapeFactor_eq_reducedFeatureMap ϕ hp V hlam z (x i))
    reg fVec
/-- Canonical parameter-free 2L-FUSE nodal interpolant reduction using
`(shapeEigenbasisMatrix S, shapeEigenvalues S)`. -/
theorem nodalInterpolant_truncatedShapeFactor_shapeEigen (ϕ : ℝ → ℝ) (hp : p ≤ d)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    nodalInterpolant
        (twoLayeredKernel ϕ
          (truncatedShapeFactor p (shapeEigenbasisMatrix S) (shapeEigenvalues S))) x fVec z =
      nodalInterpolant (isotropicKernel ϕ 1)
        (reducedFeatureMap hp (shapeEigenbasisMatrix S) (shapeEigenvalues S) ∘ x) fVec
        (reducedFeatureMap hp (shapeEigenbasisMatrix S) (shapeEigenvalues S) z) :=
  nodalInterpolant_truncatedShapeFactor_eq_reducedFeatureMap ϕ hp (shapeEigenbasisMatrix S)
    (fun k ↦ shapeEigenvalues_nonneg S (Fin.castLE hp k)) x fVec z
/-- Canonical parameter-free 2L-FUSE ridge predictor reduction using
`(shapeEigenbasisMatrix S, shapeEigenvalues S)`. -/
theorem ridgePredictor_truncatedShapeFactor_shapeEigen (ϕ : ℝ → ℝ) (hp : p ≤ d)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ridgePredictor
        (twoLayeredKernel ϕ
          (truncatedShapeFactor p (shapeEigenbasisMatrix S) (shapeEigenvalues S))) x reg fVec z =
      ridgePredictor (isotropicKernel ϕ 1)
        (reducedFeatureMap hp (shapeEigenbasisMatrix S) (shapeEigenvalues S) ∘ x) reg fVec
        (reducedFeatureMap hp (shapeEigenbasisMatrix S) (shapeEigenvalues S) z) :=
  ridgePredictor_truncatedShapeFactor_eq_reducedFeatureMap ϕ hp (shapeEigenbasisMatrix S)
    (fun k ↦ shapeEigenvalues_nonneg S (Fin.castLE hp k)) x reg fVec z
end TruncatedPredictors

/-! ### 4. Isotropic and Diagonal Anisotropic Feature Selection -/

section DiagonalFeatureSelection
variable {d p : ℕ}
private lemma roots_prod_X_sub_C (f : Fin d → ℝ) :
    (∏ i : Fin d, (Polynomial.X - Polynomial.C (f i))).roots = Finset.univ.val.map f := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Polynomial.X_sub_C_ne_zero (f i))]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
private lemma antitone_le_of_map_eq {f g : Fin d → ℝ} (hf : Antitone f) (hg : Antitone g)
    (hmap : Finset.univ.val.map f = Finset.univ.val.map g) (k : Fin d) : g k ≤ f k := by
  by_contra hlt
  push Not at hlt
  have hcard : (Finset.univ.filter fun i : Fin d ↦ g k ≤ f i).card =
      (Finset.univ.filter fun i : Fin d ↦ g k ≤ g i).card := by
    have hc := congr_arg (Multiset.countP fun r : ℝ ↦ g k ≤ r) hmap
    simp only [Multiset.countP_map] at hc
    exact hc
  have hsub : (Finset.univ.filter fun i : Fin d ↦ g k ≤ f i) ⊂
      (Finset.univ.filter fun i : Fin d ↦ g k ≤ g i) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hg (le_of_not_ge fun hki ↦ not_le_of_gt hlt (hi.trans (hf hki)))
    · have hk : k ∈ Finset.univ.filter fun i : Fin d ↦ g k ≤ g i := by simp
      rw [← heq] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact not_lt_of_ge hk hlt
  exact (Finset.card_lt_card hsub).ne hcard
/-- For a diagonal weight matrix `Matrix.diagonal w` whose squared weights `k ↦ (w k) ^ 2` are
decreasing (`Antitone`), the sorted shape eigenvalues `shapeEigenvalues (Matrix.diagonal w)`
recover `(w k) ^ 2` verbatim. -/
theorem shapeEigenvalues_diagonal_of_antitone {w : Fin d → ℝ}
    (hw : Antitone fun k : Fin d ↦ (w k) ^ 2) (k : Fin d) :
    shapeEigenvalues (Matrix.diagonal w) k = (w k) ^ 2 := by
  let f := shapeEigenvalues (Matrix.diagonal w)
  let g : Fin d → ℝ := fun i ↦ (w i) ^ 2
  let hΘ := isHermitian_shapeMatrix (Matrix.diagonal w)
  have hcp : (∏ i : Fin d, (Polynomial.X - Polynomial.C (f i))) =
      ∏ i : Fin d, (Polynomial.X - Polynomial.C (g i)) := by
    have h1 : (shapeMatrix (Matrix.diagonal w)).charpoly =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (hΘ.eigenvalues i)) := by
      simpa using hΘ.charpoly_eq
    have h2 : (shapeMatrix (Matrix.diagonal w)).charpoly =
        ∏ i : Fin d, (Polynomial.X - Polynomial.C (g i)) := by
      rw [shapeMatrix_diagonal, Matrix.charpoly_diagonal]
    calc (∏ i : Fin d, (Polynomial.X - Polynomial.C (f i)))
        = ∏ i : Fin d, (Polynomial.X - Polynomial.C (hΘ.eigenvalues i)) :=
          Equiv.prod_comp (Tuple.sortDesc hΘ.eigenvalues)
            fun i ↦ Polynomial.X - Polynomial.C (hΘ.eigenvalues i)
      _ = ∏ i : Fin d, (Polynomial.X - Polynomial.C (g i)) := h1.symm.trans h2
  have hmap : Finset.univ.val.map f = Finset.univ.val.map g := by
    have hr := congr_arg Polynomial.roots hcp
    rwa [roots_prod_X_sub_C, roots_prod_X_sub_C] at hr
  exact le_antisymm
    (antitone_le_of_map_eq hw (antitone_shapeEigenvalues (Matrix.diagonal w)) hmap.symm k)
    (antitone_le_of_map_eq (antitone_shapeEigenvalues (Matrix.diagonal w)) hw hmap k)
/-- For a diagonal scaling matrix vanishing past index `p`, `twoLayeredKernel ϕ (Matrix.diagonal w)`
on $\mathbb{R}^d$ equals the restricted `p × p` diagonal two-layered kernel on `coordPrefixProj hp`
in $\mathbb{R}^p$. -/
theorem twoLayeredKernel_diagonal_eq_coordPrefixProj (ϕ : ℝ → ℝ) (hp : p ≤ d)
    {w : Fin d → ℝ} (hw : ∀ i : Fin d, p ≤ i.1 → w i = 0)
    (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ (Matrix.diagonal w) x z =
      twoLayeredKernel ϕ (Matrix.diagonal fun k : Fin p ↦ w (Fin.castLE hp k))
        (coordPrefixProj hp x) (coordPrefixProj hp z) := by
  rw [twoLayeredKernel_eq_norm, twoLayeredKernel_eq_norm, ← coordPrefixProj_sub,
    norm_toEuclideanLin_diagonal_eq_coordPrefixProj hp hw (x - z)]

section FintypeNodes
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- For `0 ≤ ε`, the two-layered nodal interpolant with scalar weight matrix $\varepsilon I_d$
reduces to the isotropic radial kernel interpolant with shape parameter $\varepsilon$. -/
theorem nodalInterpolant_twoLayeredKernel_smul_one (ϕ : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    nodalInterpolant (twoLayeredKernel ϕ (ε • (1 : Matrix (Fin d) (Fin d) ℝ))) x fVec z =
      nodalInterpolant (isotropicKernel ϕ ε) x fVec z :=
  nodalInterpolant_map_eq_of_kernel_eq
    (fun i j ↦ twoLayeredKernel_smul_one ϕ hε (x i) (x j))
    (fun i ↦ twoLayeredKernel_smul_one ϕ hε z (x i)) fVec
/-- For `0 ≤ ε`, the two-layered ridge predictor with scalar weight matrix $\varepsilon I_d$
reduces to the isotropic ridge predictor with shape parameter $\varepsilon$. -/
theorem ridgePredictor_twoLayeredKernel_smul_one (ϕ : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ridgePredictor (twoLayeredKernel ϕ (ε • (1 : Matrix (Fin d) (Fin d) ℝ))) x reg fVec z =
      ridgePredictor (isotropicKernel ϕ ε) x reg fVec z :=
  ridgePredictor_map_eq_of_kernel_eq
    (fun i j ↦ twoLayeredKernel_smul_one ϕ hε (x i) (x j))
    (fun i ↦ twoLayeredKernel_smul_one ϕ hε z (x i)) reg fVec
/-- Diagonal feature-discarding equivalence for `nodalInterpolant` onto the first `p` coordinates
in $\mathbb{R}^p$. -/
theorem nodalInterpolant_diagonal_eq_coordPrefixProj (ϕ : ℝ → ℝ) (hp : p ≤ d)
    {w : Fin d → ℝ} (hw : ∀ i : Fin d, p ≤ i.1 → w i = 0)
    (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    nodalInterpolant (twoLayeredKernel ϕ (Matrix.diagonal w)) x fVec z =
      nodalInterpolant
        (twoLayeredKernel ϕ (Matrix.diagonal fun k : Fin p ↦ w (Fin.castLE hp k)))
        (coordPrefixProj hp ∘ x) fVec (coordPrefixProj hp z) :=
  nodalInterpolant_map_eq_of_kernel_eq
    (fun i j ↦ twoLayeredKernel_diagonal_eq_coordPrefixProj ϕ hp hw (x i) (x j))
    (fun i ↦ twoLayeredKernel_diagonal_eq_coordPrefixProj ϕ hp hw z (x i)) fVec
/-- Diagonal feature-discarding equivalence for `ridgePredictor` onto the first `p` coordinates in
$\mathbb{R}^p$. -/
theorem ridgePredictor_diagonal_eq_coordPrefixProj (ϕ : ℝ → ℝ) (hp : p ≤ d)
    {w : Fin d → ℝ} (hw : ∀ i : Fin d, p ≤ i.1 → w i = 0)
    (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ridgePredictor (twoLayeredKernel ϕ (Matrix.diagonal w)) x reg fVec z =
      ridgePredictor
        (twoLayeredKernel ϕ (Matrix.diagonal fun k : Fin p ↦ w (Fin.castLE hp k)))
        (coordPrefixProj hp ∘ x) reg fVec (coordPrefixProj hp z) :=
  ridgePredictor_map_eq_of_kernel_eq
    (fun i j ↦ twoLayeredKernel_diagonal_eq_coordPrefixProj ϕ hp hw (x i) (x j))
    (fun i ↦ twoLayeredKernel_diagonal_eq_coordPrefixProj ϕ hp hw z (x i)) reg fVec
end FintypeNodes
end DiagonalFeatureSelection

end Papers.arxiv_2509_07806
