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

public import Papers.arxiv_2509_07806.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.Star.Real

/-!
# Algebraic Identities for Two-Layered Kernels, Nodal & Ridge Operators, and 2L-FUSE Feature Maps

Algebraic properties, positive-(semi)definiteness theorems, pullback equivariance identities,
spectral feature-map quadratic-form formulas, unit-cube geometry, error-metric identities, and
positivity bounds for the synthetic benchmark targets defined in `Papers.arxiv_2509_07806.Defs`.

## Source correspondence

`MainArXive.tex` (`arXiv:2509.07806v1`):
* Section 2 (lines 233–269):
  `isotropicKernel_eq_sqrt_quadForm`, `nodalInterpolant_eval_node`.
* Section 3 (lines 296–326):
  `posDef_shapeMatrix_iff_isUnit_det`, `sqrt_dotProduct_shapeMatrix_eq_norm`,
  `twoLayeredKernel_eq_norm`, `twoLayeredKernel_eq_isotropicKernel_one`,
  `pullbackKernel_isotropicKernel_one`, `kernelCollocMatrix_pullbackKernel`,
  `nodalInterpolant_pullbackKernel`, `nodalInterpolant_eq_fVec_dotProduct_inv_mulVec`.
* Subsection 3.2 & Remark 3.1 (lines 380–430): `norm_spectralFeatureMap_sub`,
  `posSemidef_truncatedShapeMatrix`, `norm_reducedFeatureMap_sub`, `shapeMatrix_smul_one`,
  `twoLayeredKernel_smul_one`, `shapeMatrix_diagonal`,
  `norm_toEuclideanLin_diagonal_eq_coordPrefixProj`.
* Remark 3.2 (lines 434–440): `posDef_ridgeMatrix`,
  `nodalInterpolant_smoothedData_eq_ridgePredictor`.
* Section 4 (lines 454–473): `isCompact_unitCube`, `convex_unitCube`,
  `syntheticTargetF2_pos_of_mem_unitCube`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_07806

open Matrix Set
open scoped BigOperators Matrix

/-! ### 1. Isotropic Radial Kernels -/

section Isotropic
variable {d : ℕ}
private lemma dotProduct_ofLp_self_eq_norm_sq (u : EuclideanSpace ℝ (Fin d)) :
    dotProduct u.ofLp u.ofLp = ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]
private lemma ofLp_sub_eq (x z : EuclideanSpace ℝ (Fin d)) :
    (x - z).ofLp = x.ofLp - z.ofLp := by rfl
/-- Symmetry of `isotropicKernel` in its spatial arguments. -/
theorem isotropicKernel_comm (ϕ : ℝ → ℝ) (ε : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    isotropicKernel ϕ ε x z = isotropicKernel ϕ ε z x := by
  rw [isotropicKernel_def, isotropicKernel_def, norm_sub_rev]
@[simp, grind =] theorem isotropicKernel_self (ϕ : ℝ → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isotropicKernel ϕ ε x x = ϕ 0 := by simp [isotropicKernel_def]
/-- Specialization of `isotropicKernel` at unit shape parameter `ε = 1`. -/
theorem isotropicKernel_one_apply (ϕ : ℝ → ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    isotropicKernel ϕ 1 x z = ϕ ‖x - z‖ := by simp [isotropicKernel_def]
@[simp, grind =] theorem isotropicKernel_zero_left (ϕ : ℝ → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : isotropicKernel ϕ 0 x z = ϕ 0 := by
  simp [isotropicKernel_def]
@[simp, grind =] theorem isotropicKernel_add_right (ϕ : ℝ → ℝ) (ε : ℝ)
    (x z v : EuclideanSpace ℝ (Fin d)) :
    isotropicKernel ϕ ε (x + v) (z + v) = isotropicKernel ϕ ε x z := by
  rw [isotropicKernel_def, isotropicKernel_def, add_sub_add_right_eq_sub]
/-- Invariance of `isotropicKernel` under any Euclidean linear isometry. -/
theorem isotropicKernel_linearIsometry {p : ℕ} (ϕ : ℝ → ℝ) (ε : ℝ)
    (L : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p))
    (x z : EuclideanSpace ℝ (Fin d)) :
    isotropicKernel ϕ ε (L x) (L z) = isotropicKernel ϕ ε x z := by
  rw [isotropicKernel_def, isotropicKernel_def, ← map_sub, L.norm_map]
/-- For `0 ≤ ε`, `isotropicKernel` agrees with $\phi$ applied to the square root of the
scaled-identity quadratic form $(x - z)^{\intercal} (\varepsilon^2 I_d) (x - z)$. -/
theorem isotropicKernel_eq_sqrt_quadForm (ϕ : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x z : EuclideanSpace ℝ (Fin d)) :
    isotropicKernel ϕ ε x z =
      ϕ (Real.sqrt (dotProduct (x.ofLp - z.ofLp)
        (((ε ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (x.ofLp - z.ofLp)))) := by
  rw [isotropicKernel_def, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    ← ofLp_sub_eq, dotProduct_ofLp_self_eq_norm_sq, ← mul_pow,
    Real.sqrt_sq (mul_nonneg hε (norm_nonneg _))]
end Isotropic

/-! ### 2. Shape Matrix, Two-Layered Mahalanobis Kernels, and Base-Kernel Pullback -/

section TwoLayered
variable {d : ℕ}
/-- Entrywise inner-product formula for `shapeMatrix`. -/
theorem shapeMatrix_apply (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    shapeMatrix S i j = ∑ k : Fin d, S k i * S k j := by
  simp [shapeMatrix_def, Matrix.mul_apply]
@[simp, grind =] theorem shapeMatrix_zero : shapeMatrix (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [shapeMatrix_def]
@[simp, grind =] theorem shapeMatrix_one : shapeMatrix (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  simp [shapeMatrix_def]
@[simp, grind =] theorem shapeMatrix_neg (S : Matrix (Fin d) (Fin d) ℝ) :
    shapeMatrix (-S) = shapeMatrix S := by simp [shapeMatrix_def]
@[simp, grind =] theorem shapeMatrix_smul (c : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    shapeMatrix (c • S) = (c ^ 2) • shapeMatrix S := by
  rw [shapeMatrix_def, shapeMatrix_def, transpose_smul, smul_mul, mul_smul_comm, smul_smul, ← sq]
/-- For a scalar multiple $\varepsilon I_d$ of the identity matrix, the induced shape matrix is
$\varepsilon^2 I_d$. -/
theorem shapeMatrix_smul_one (ε : ℝ) :
    shapeMatrix (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (ε ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [shapeMatrix_smul, shapeMatrix_one]
/-- For a diagonal scaling matrix $\mathrm{diag}(w_1, \dots, w_d)$, the induced shape matrix is
$\mathrm{diag}(w_1^2, \dots, w_d^2)$. -/
@[simp, grind =] theorem shapeMatrix_diagonal (w : Fin d → ℝ) :
    shapeMatrix (Matrix.diagonal w) = Matrix.diagonal (fun i ↦ (w i) ^ 2) := by
  ext i j; simp only [shapeMatrix_def, diagonal_transpose, diagonal_mul_diagonal, sq]
/-- Determinant factorization $\det(S^{\intercal} S) = (\det S)^2$ for `shapeMatrix`. -/
theorem det_shapeMatrix (S : Matrix (Fin d) (Fin d) ℝ) : (shapeMatrix S).det = S.det ^ 2 := by
  rw [shapeMatrix_def, det_mul, det_transpose, sq]
/-- Every shape matrix $S^{\intercal} S$ is symmetric. -/
theorem isSymm_shapeMatrix (S : Matrix (Fin d) (Fin d) ℝ) : (shapeMatrix S).IsSymm := by
  rw [shapeMatrix_def]; exact Matrix.isSymm_transpose_mul_self S
/-- Every shape matrix $S^{\intercal} S$ is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_shapeMatrix (S : Matrix (Fin d) (Fin d) ℝ) : (shapeMatrix S).IsHermitian := by
  simpa [shapeMatrix_def] using Matrix.isHermitian_conjTranspose_mul_self S
/-- Every shape matrix $S^{\intercal} S$ is positive semidefinite. -/
theorem posSemidef_shapeMatrix (S : Matrix (Fin d) (Fin d) ℝ) : (shapeMatrix S).PosSemidef := by
  simpa [shapeMatrix_def] using Matrix.posSemidef_conjTranspose_mul_self S
/-- The shape matrix $S^{\intercal} S$ is strictly positive definite if and only if $\det S$ is a
unit in $\mathbb{R}$. -/
theorem posDef_shapeMatrix_iff_isUnit_det (S : Matrix (Fin d) (Fin d) ℝ) :
    (shapeMatrix S).PosDef ↔ IsUnit S.det := by
  constructor
  · intro hPD
    have hdet : IsUnit (shapeMatrix S).det := (Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit
    rwa [det_shapeMatrix, sq, IsUnit.mul_iff, and_self] at hdet
  · intro hdet
    have hinj : Function.Injective S.mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det S).mpr hdet)
    simpa [shapeMatrix_def] using Matrix.PosDef.conjTranspose_mul_self S hinj
/-- Over $\mathbb{R}$, `shapeMatrix S` is strictly positive definite if and only if `S.det ≠ 0`. -/
theorem posDef_shapeMatrix_iff_det_ne_zero (S : Matrix (Fin d) (Fin d) ℝ) :
    (shapeMatrix S).PosDef ↔ S.det ≠ 0 := by
  rw [posDef_shapeMatrix_iff_isUnit_det, isUnit_iff_ne_zero]
/-- Quadratic-form identity $u^{\intercal} (S^{\intercal} S) u = \|S u\|_2^2$ on
`EuclideanSpace ℝ (Fin d)`. -/
theorem dotProduct_shapeMatrix_mulVec_self (S : Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    dotProduct u.ofLp (shapeMatrix S *ᵥ u.ofLp) = ‖Matrix.toEuclideanLin S u‖ ^ 2 := by
  rw [shapeMatrix_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa [Matrix.toLpLin_apply] using dotProduct_ofLp_self_eq_norm_sq (Matrix.toEuclideanLin S u)
/-- The square root of $(x - z)^{\intercal} (S^{\intercal} S) (x - z)$ equals the Euclidean
distance $\|S x - S z\|_2$ in the linearly transformed space. -/
theorem sqrt_dotProduct_shapeMatrix_eq_norm (S : Matrix (Fin d) (Fin d) ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (dotProduct (x.ofLp - z.ofLp) (shapeMatrix S *ᵥ (x.ofLp - z.ofLp))) =
      ‖Matrix.toEuclideanLin S x - Matrix.toEuclideanLin S z‖ := by
  rw [← ofLp_sub_eq, dotProduct_shapeMatrix_mulVec_self, map_sub, Real.sqrt_sq (norm_nonneg _)]
/-- Representation of `twoLayeredKernel` directly via the Euclidean norm $\|S(x - z)\|_2$. -/
theorem twoLayeredKernel_eq_norm (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ S x z = ϕ ‖Matrix.toEuclideanLin S (x - z)‖ := by
  rw [twoLayeredKernel_def, sqrt_dotProduct_shapeMatrix_eq_norm, ← map_sub]
/-- Symmetry of `twoLayeredKernel` in its spatial arguments. -/
theorem twoLayeredKernel_comm (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ S x z = twoLayeredKernel ϕ S z x := by
  rw [twoLayeredKernel_eq_norm, twoLayeredKernel_eq_norm, map_sub, map_sub, norm_sub_rev]
@[simp, grind =] theorem twoLayeredKernel_self (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : twoLayeredKernel ϕ S x x = ϕ 0 := by
  rw [twoLayeredKernel_eq_norm, sub_self, map_zero, norm_zero]
@[simp, grind =] theorem twoLayeredKernel_add_right (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x z v : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ S (x + v) (z + v) = twoLayeredKernel ϕ S x z := by
  rw [twoLayeredKernel_eq_norm, twoLayeredKernel_eq_norm, add_sub_add_right_eq_sub]
/-- Exact equivalence between `twoLayeredKernel ϕ S` and the unit-scale isotropic radial kernel
evaluated at the transformed vectors $S x$ and $S z$. -/
theorem twoLayeredKernel_eq_isotropicKernel_one (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ S x z =
      isotropicKernel ϕ 1 (Matrix.toEuclideanLin S x) (Matrix.toEuclideanLin S z) := by
  rw [twoLayeredKernel_def, sqrt_dotProduct_shapeMatrix_eq_norm, isotropicKernel_def, one_mul]
/-- For `0 ≤ ε`, the two-layered kernel with scalar weight matrix $\varepsilon I_d$ reduces to the
isotropic radial kernel with shape parameter $\varepsilon$. -/
theorem twoLayeredKernel_smul_one (ϕ : ℝ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) x z = isotropicKernel ϕ ε x z := by
  rw [twoLayeredKernel_eq_norm, isotropicKernel_def, map_smul, Matrix.toLpLin_one,
    LinearMap.smul_apply, LinearMap.id_apply, norm_smul, Real.norm_of_nonneg hε]
@[simp, grind =] theorem twoLayeredKernel_one_matrix (ϕ : ℝ → ℝ) :
    twoLayeredKernel ϕ (1 : Matrix (Fin d) (Fin d) ℝ) = isotropicKernel ϕ 1 := by
  ext x z; simpa using twoLayeredKernel_smul_one ϕ zero_le_one x z
@[simp, grind =] theorem pullbackKernel_one
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    pullbackKernel κ (1 : Matrix (Fin d) (Fin d) ℝ) = κ := by ext x z; simp [pullbackKernel_def]
/-- Contravariant composition law $(S_1 S_2)^* \kappa = S_2^* (S_1^* \kappa)$ for
`pullbackKernel`. -/
theorem pullbackKernel_mul (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    pullbackKernel κ (S₁ * S₂) = pullbackKernel (pullbackKernel κ S₁) S₂ := by
  ext x z; simp [pullbackKernel_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
/-- Pulling back the unit-scale isotropic radial kernel `isotropicKernel ϕ 1` along `S` yields
`twoLayeredKernel ϕ S`. -/
@[simp, grind =] theorem pullbackKernel_isotropicKernel_one (ϕ : ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    pullbackKernel (isotropicKernel ϕ 1) S = twoLayeredKernel ϕ S := by
  ext x z; rw [pullbackKernel_def]; exact (twoLayeredKernel_eq_isotropicKernel_one ϕ S x z).symm
/-- Pulling back a positive-semidefinite kernel along `S` preserves positive semidefiniteness. -/
theorem posSemidef_pullbackKernel
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hκ : Matrix.PosSemidef κ)
    (S : Matrix (Fin d) (Fin d) ℝ) : Matrix.PosSemidef (pullbackKernel κ S) := by
  have heq : pullbackKernel κ S = Matrix.submatrix κ (toEuclideanLin S) (toEuclideanLin S) :=
    Matrix.ext fun x z ↦ pullbackKernel_def κ S x z
  rw [heq]; exact hκ.submatrix (Matrix.toEuclideanLin S)
/-- Pulling back a strictly positive-definite kernel along an invertible matrix `S` preserves
strict positive definiteness. -/
theorem posDef_pullbackKernel_of_isUnit_det
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hκ : Matrix.PosDef κ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : IsUnit S.det) :
    Matrix.PosDef (pullbackKernel κ S) := by
  have hdet : S.det ≠ 0 := isUnit_iff_ne_zero.mp hS
  have hinj : Function.Injective (Matrix.toEuclideanLin S) := fun u v huv ↦
    (S.toEuclideanCLE hdet).injective (by simpa [Matrix.toEuclideanCLE_apply] using huv)
  have heq : pullbackKernel κ S = Matrix.submatrix κ (toEuclideanLin S) (toEuclideanLin S) :=
    Matrix.ext fun x z ↦ pullbackKernel_def κ S x z
  rw [heq]; exact hκ.submatrix hinj
end TwoLayered

/-! ### 3. Nodal Collocation and Tikhonov / Ridge Operators -/

section Colloc
/-- Collocation matrix equivariance under `pullbackKernel`. -/
@[simp, grind =] theorem kernelCollocMatrix_pullbackKernel {d : ℕ} {ι : Type*}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    kernelCollocMatrix (pullbackKernel κ S) x =
      kernelCollocMatrix κ (Matrix.toEuclideanLin S ∘ x) := by
  ext i j; simp [pullbackKernel_def]
/-- Specialization of `kernelCollocMatrix_pullbackKernel` to `twoLayeredKernel`. -/
theorem kernelCollocMatrix_twoLayeredKernel {d : ℕ} {ι : Type*} (ϕ : ℝ → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) :
    kernelCollocMatrix (twoLayeredKernel ϕ S) x =
      kernelCollocMatrix (isotropicKernel ϕ 1) (Matrix.toEuclideanLin S ∘ x) := by
  rw [← pullbackKernel_isotropicKernel_one, kernelCollocMatrix_pullbackKernel]
/-- Congruence for `kernelCollocMatrix` when all pairwise kernel evaluations match. -/
theorem kernelCollocMatrix_congr {Ω₁ Ω₂ ι : Type*} {κ₁ : Ω₁ → Ω₁ → ℝ} {κ₂ : Ω₂ → Ω₂ → ℝ}
    {x : ι → Ω₁} {y : ι → Ω₂} (h : ∀ i j, κ₁ (x i) (x j) = κ₂ (y i) (y j)) :
    kernelCollocMatrix κ₁ x = kernelCollocMatrix κ₂ y := by
  ext i j; simp [h]
/-- Symmetry of `kernelCollocMatrix` for any symmetric kernel. -/
theorem isSymm_kernelCollocMatrix {Ω ι : Type*} {κ : Ω → Ω → ℝ}
    (hκ : ∀ a b, κ a b = κ b a) (x : ι → Ω) : (kernelCollocMatrix κ x).IsSymm := by
  ext i j; simp [hκ]
/-- Positive semidefiniteness of `kernelCollocMatrix` for any positive-semidefinite kernel. -/
theorem posSemidef_kernelCollocMatrix {Ω ι : Type*} {κ : Ω → Ω → ℝ}
    (hκ : Matrix.PosSemidef κ) (x : ι → Ω) : (kernelCollocMatrix κ x).PosSemidef := by
  have heq : kernelCollocMatrix κ x = Matrix.submatrix κ x x := by
    ext i j; exact kernelCollocMatrix_apply κ x i j
  rw [heq]; exact hκ.submatrix x
/-- Strict positive definiteness of `kernelCollocMatrix` for a strictly positive-definite kernel on
pairwise distinct nodes (`Function.Injective x`). -/
theorem posDef_kernelCollocMatrix {Ω ι : Type*} {κ : Ω → Ω → ℝ}
    (hκ : Matrix.PosDef κ) {x : ι → Ω} (hx : Function.Injective x) :
    (kernelCollocMatrix κ x).PosDef := by
  have heq : kernelCollocMatrix κ x = Matrix.submatrix κ x x := by
    ext i j; exact kernelCollocMatrix_apply κ x i j
  rw [heq]; exact hκ.submatrix hx
end Colloc

section Nodal
variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
@[simp, grind =] theorem nodalCoeffs_zero (κ : Ω → Ω → ℝ) (x : ι → Ω) :
    nodalCoeffs κ x 0 = 0 := by simp [nodalCoeffs_def]
/-- When the collocation matrix is nonsingular, `nodalCoeffs` solves
$\mathsf{K} \boldsymbol{c} = \boldsymbol{f}$. -/
theorem kernelCollocMatrix_mulVec_nodalCoeffs {κ : Ω → Ω → ℝ} {x : ι → Ω}
    (hK : IsUnit (kernelCollocMatrix κ x).det) (fVec : ι → ℝ) :
    kernelCollocMatrix κ x *ᵥ nodalCoeffs κ x fVec = fVec := by
  rw [nodalCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hK, Matrix.one_mulVec]
/-- Unique-solution characterization of `nodalCoeffs` when the collocation matrix is
nonsingular. -/
theorem eq_nodalCoeffs_iff_mulVec_eq {κ : Ω → Ω → ℝ} {x : ι → Ω}
    (hK : IsUnit (kernelCollocMatrix κ x).det) (c fVec : ι → ℝ) :
    c = nodalCoeffs κ x fVec ↔ kernelCollocMatrix κ x *ᵥ c = fVec := by
  refine ⟨fun h ↦ h ▸ kernelCollocMatrix_mulVec_nodalCoeffs hK fVec, fun h ↦ ?_⟩
  rw [← h, nodalCoeffs_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hK, Matrix.one_mulVec]
/-- Congruence for `nodalCoeffs` when all pairwise node kernel values agree. -/
theorem nodalCoeffs_congr {Ω' : Type*} {κ₁ : Ω → Ω → ℝ} {κ₂ : Ω' → Ω' → ℝ}
    {x : ι → Ω} {y : ι → Ω'} (h : ∀ i j, κ₁ (x i) (x j) = κ₂ (y i) (y j)) (fVec : ι → ℝ) :
    nodalCoeffs κ₁ x fVec = nodalCoeffs κ₂ y fVec := by
  rw [nodalCoeffs_def, nodalCoeffs_def, kernelCollocMatrix_congr h]
@[simp, grind =] theorem nodalInterpolant_zero (κ : Ω → Ω → ℝ) (x : ι → Ω) (z : Ω) :
    nodalInterpolant κ x 0 z = 0 := by simp [nodalInterpolant_def]
/-- Nodal bilinear form $s(z) = \boldsymbol{\kappa}(z)^{\intercal} \mathsf{K}^{-1} \boldsymbol{f}$
of `nodalInterpolant`. -/
theorem nodalInterpolant_eq_dotProduct_mulVec (κ : Ω → Ω → ℝ) (x : ι → Ω) (fVec : ι → ℝ)
    (z : Ω) : nodalInterpolant κ x fVec z =
      dotProduct (fun i ↦ κ z (x i)) ((kernelCollocMatrix κ x)⁻¹ *ᵥ fVec) := by
  rw [nodalInterpolant_def, nodalCoeffs_def, dotProduct_comm]; rfl
/-- Dual nodal bilinear form $s(z) = \boldsymbol{f}^{\intercal} \mathsf{K}^{-1}
\boldsymbol{\kappa}(z)$ when $\kappa$ is symmetric. -/
theorem nodalInterpolant_eq_fVec_dotProduct_inv_mulVec {κ : Ω → Ω → ℝ}
    (hκ : ∀ a b, κ a b = κ b a) (x : ι → Ω) (fVec : ι → ℝ) (z : Ω) :
    nodalInterpolant κ x fVec z =
      dotProduct fVec ((kernelCollocMatrix κ x)⁻¹ *ᵥ fun i ↦ κ z (x i)) := by
  have hsymm : (kernelCollocMatrix κ x)⁻¹ᵀ = (kernelCollocMatrix κ x)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_kernelCollocMatrix hκ x).eq]
  rw [nodalInterpolant_eq_dotProduct_mulVec, Matrix.dotProduct_mulVec, dotProduct_comm]
  congr 1; rw [← hsymm, Matrix.vecMul_transpose, hsymm]
/-- Exact nodal interpolation $s(x_j) = f_j$ whenever the collocation matrix is nonsingular. -/
theorem nodalInterpolant_eval_node {κ : Ω → Ω → ℝ} {x : ι → Ω}
    (hK : IsUnit (kernelCollocMatrix κ x).det) (fVec : ι → ℝ) (j : ι) :
    nodalInterpolant κ x fVec (x j) = fVec j := by
  have hrow : nodalInterpolant κ x fVec (x j) =
      (kernelCollocMatrix κ x *ᵥ nodalCoeffs κ x fVec) j := by
    simp only [nodalInterpolant_def, Matrix.mulVec, dotProduct, kernelCollocMatrix_apply, mul_comm]
  rw [hrow, kernelCollocMatrix_mulVec_nodalCoeffs hK]
/-- Transfer identity for `nodalInterpolant` across spaces whenever pairwise node kernel values and
query-to-node kernel values match. -/
theorem nodalInterpolant_map_eq_of_kernel_eq {Ω' : Type*} {κ₁ : Ω → Ω → ℝ} {κ₂ : Ω' → Ω' → ℝ}
    {x : ι → Ω} {y : ι → Ω'} {z : Ω} {w : Ω'}
    (hnodes : ∀ i j, κ₁ (x i) (x j) = κ₂ (y i) (y j))
    (heval : ∀ i, κ₁ z (x i) = κ₂ w (y i)) (fVec : ι → ℝ) :
    nodalInterpolant κ₁ x fVec z = nodalInterpolant κ₂ y fVec w := by
  simp only [nodalInterpolant_def, nodalCoeffs_congr hnodes, heval]
end Nodal

section RidgeMatrix
variable {ι : Type*} [DecidableEq ι]
@[simp, grind =] theorem ridgeMatrix_zero_right (K : Matrix ι ι ℝ) : ridgeMatrix K 0 = K := by
  simp [ridgeMatrix_def]
/-- If `K` is positive semidefinite and `0 ≤ reg`, then `ridgeMatrix K reg` is positive
semidefinite. -/
theorem posSemidef_ridgeMatrix {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 ≤ reg) :
    (ridgeMatrix K reg).PosSemidef := by
  rw [ridgeMatrix_def]; exact hK.add (Matrix.PosSemidef.one.smul hreg)
/-- If `K` is positive semidefinite and `0 < reg`, then `ridgeMatrix K reg` is strictly positive
definite. -/
theorem posDef_ridgeMatrix {K : Matrix ι ι ℝ} (hK : K.PosSemidef) {reg : ℝ} (hreg : 0 < reg) :
    (ridgeMatrix K reg).PosDef := by
  rw [ridgeMatrix_def]; exact Matrix.PosDef.posSemidef_add hK (Matrix.PosDef.one.smul hreg)
/-- If `K` is strictly positive definite and `0 ≤ reg`, then `ridgeMatrix K reg` is strictly
positive definite. -/
theorem posDef_ridgeMatrix_of_posDef {K : Matrix ι ι ℝ} (hK : K.PosDef) {reg : ℝ}
    (hreg : 0 ≤ reg) : (ridgeMatrix K reg).PosDef := by
  rw [ridgeMatrix_def]; exact hK.add_posSemidef (Matrix.PosSemidef.one.smul hreg)
end RidgeMatrix

section RidgeOps
variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Every square matrix commutes with its scalar shift `ridgeMatrix K reg`. -/
theorem commute_ridgeMatrix (K : Matrix ι ι ℝ) (reg : ℝ) : Commute K (ridgeMatrix K reg) := by
  rw [ridgeMatrix_def]; exact (Commute.refl K).add_right ((Commute.one_right K).smul_right reg)
@[simp, grind =] theorem ridgeCoeffs_zero_reg (κ : Ω → Ω → ℝ) (x : ι → Ω) (fVec : ι → ℝ) :
    ridgeCoeffs κ x 0 fVec = nodalCoeffs κ x fVec := by simp [ridgeCoeffs_def, nodalCoeffs_def]
/-- When `ridgeMatrix (kernelCollocMatrix κ x) reg` is nonsingular, `ridgeCoeffs` solves
$(\mathsf{K} + \lambda \mathsf{I}) \boldsymbol{c} = \boldsymbol{f}$. -/
theorem ridgeMatrix_mulVec_ridgeCoeffs {κ : Ω → Ω → ℝ} {x : ι → Ω} {reg : ℝ}
    (hR : IsUnit (ridgeMatrix (kernelCollocMatrix κ x) reg).det) (fVec : ι → ℝ) :
    ridgeMatrix (kernelCollocMatrix κ x) reg *ᵥ ridgeCoeffs κ x reg fVec = fVec := by
  rw [ridgeCoeffs_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR, Matrix.one_mulVec]
/-- Unique-solution characterization of `ridgeCoeffs` when the shifted collocation matrix is
nonsingular. -/
theorem eq_ridgeCoeffs_iff_mulVec_eq {κ : Ω → Ω → ℝ} {x : ι → Ω} {reg : ℝ}
    (hR : IsUnit (ridgeMatrix (kernelCollocMatrix κ x) reg).det) (c fVec : ι → ℝ) :
    c = ridgeCoeffs κ x reg fVec ↔
      ridgeMatrix (kernelCollocMatrix κ x) reg *ᵥ c = fVec := by
  refine ⟨fun h ↦ h ▸ ridgeMatrix_mulVec_ridgeCoeffs hR fVec, fun h ↦ ?_⟩
  rw [← h, ridgeCoeffs_def, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]
/-- Congruence for `ridgeCoeffs` when all pairwise node kernel values agree. -/
theorem ridgeCoeffs_congr {Ω' : Type*} {κ₁ : Ω → Ω → ℝ} {κ₂ : Ω' → Ω' → ℝ}
    {x : ι → Ω} {y : ι → Ω'} (h : ∀ i j, κ₁ (x i) (x j) = κ₂ (y i) (y j))
    (reg : ℝ) (fVec : ι → ℝ) :
    ridgeCoeffs κ₁ x reg fVec = ridgeCoeffs κ₂ y reg fVec := by
  rw [ridgeCoeffs_def, ridgeCoeffs_def, kernelCollocMatrix_congr h]
/-- Nodal interpolation coefficients for `smoothedData` coincide with `ridgeCoeffs` whenever both
$\mathsf{K}$ and $\mathsf{K} + \lambda \mathsf{I}$ are nonsingular. -/
theorem nodalCoeffs_smoothedData_eq_ridgeCoeffs {κ : Ω → Ω → ℝ} {x : ι → Ω} {reg : ℝ}
    (hK : IsUnit (kernelCollocMatrix κ x).det)
    (hR : IsUnit (ridgeMatrix (kernelCollocMatrix κ x) reg).det) (fVec : ι → ℝ) :
    nodalCoeffs κ x (smoothedData κ x reg fVec) = ridgeCoeffs κ x reg fVec := by
  let K := kernelCollocMatrix κ x
  let R := ridgeMatrix K reg
  have hcomm : R⁻¹ * K = K * R⁻¹ := by
    calc R⁻¹ * K = R⁻¹ * K * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv _ hR, mul_one]
      _ = R⁻¹ * (K * R) * R⁻¹ := by simp only [mul_assoc]
      _ = R⁻¹ * (R * K) * R⁻¹ := by rw [(commute_ridgeMatrix K reg).eq]
      _ = K * R⁻¹ := by rw [← mul_assoc R⁻¹ R K, Matrix.nonsing_inv_mul _ hR, one_mul]
  rw [nodalCoeffs_def, smoothedData_def, ridgeCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  change ((K⁻¹ * R⁻¹) * K) *ᵥ fVec = R⁻¹ *ᵥ fVec
  rw [mul_assoc, hcomm, ← mul_assoc, Matrix.nonsing_inv_mul _ hK, one_mul]
@[simp, grind =] theorem ridgePredictor_zero_reg (κ : Ω → Ω → ℝ) (x : ι → Ω) (fVec : ι → ℝ)
    (z : Ω) : ridgePredictor κ x 0 fVec z = nodalInterpolant κ x fVec z := by
  simp [ridgePredictor_def, nodalInterpolant_def]
/-- Transfer identity for `ridgePredictor` across spaces whenever pairwise node kernel values and
query-to-node kernel values match. -/
theorem ridgePredictor_map_eq_of_kernel_eq {Ω' : Type*} {κ₁ : Ω → Ω → ℝ} {κ₂ : Ω' → Ω' → ℝ}
    {x : ι → Ω} {y : ι → Ω'} {z : Ω} {w : Ω'}
    (hnodes : ∀ i j, κ₁ (x i) (x j) = κ₂ (y i) (y j))
    (heval : ∀ i, κ₁ z (x i) = κ₂ w (y i)) (reg : ℝ) (fVec : ι → ℝ) :
    ridgePredictor κ₁ x reg fVec z = ridgePredictor κ₂ y reg fVec w := by
  simp only [ridgePredictor_def, ridgeCoeffs_congr hnodes, heval]
/-- Equivalence between Tikhonov / ridge prediction on `fVec` and exact nodal interpolation of the
smoothed target vector `smoothedData κ x reg fVec`. -/
theorem nodalInterpolant_smoothedData_eq_ridgePredictor {κ : Ω → Ω → ℝ} {x : ι → Ω} {reg : ℝ}
    (hK : IsUnit (kernelCollocMatrix κ x).det)
    (hR : IsUnit (ridgeMatrix (kernelCollocMatrix κ x) reg).det) (fVec : ι → ℝ) (z : Ω) :
    nodalInterpolant κ x (smoothedData κ x reg fVec) z = ridgePredictor κ x reg fVec z := by
  rw [nodalInterpolant_def, ridgePredictor_def, nodalCoeffs_smoothedData_eq_ridgeCoeffs hK hR]
end RidgeOps

section PullbackEquivariance
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
@[simp, grind =] theorem nodalCoeffs_pullbackKernel
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ) :
    nodalCoeffs (pullbackKernel κ S) x fVec =
      nodalCoeffs κ (Matrix.toEuclideanLin S ∘ x) fVec := by
  simp only [nodalCoeffs_def, kernelCollocMatrix_pullbackKernel]
/-- Pullback equivariance $s_S(z) = s(S z)$ for `nodalInterpolant`. -/
@[simp, grind =] theorem nodalInterpolant_pullbackKernel
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    nodalInterpolant (pullbackKernel κ S) x fVec z =
      nodalInterpolant κ (Matrix.toEuclideanLin S ∘ x) fVec (Matrix.toEuclideanLin S z) := by
  simp only [nodalInterpolant_def, nodalCoeffs_pullbackKernel, pullbackKernel_def,
    Function.comp_apply]
/-- Specialization of `nodalInterpolant_pullbackKernel` to `twoLayeredKernel`. -/
theorem nodalInterpolant_twoLayeredKernel (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (fVec : ι → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    nodalInterpolant (twoLayeredKernel ϕ S) x fVec z =
      nodalInterpolant (isotropicKernel ϕ 1) (Matrix.toEuclideanLin S ∘ x) fVec
        (Matrix.toEuclideanLin S z) := by
  rw [← pullbackKernel_isotropicKernel_one, nodalInterpolant_pullbackKernel]
@[simp, grind =] theorem ridgeCoeffs_pullbackKernel
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ) :
    ridgeCoeffs (pullbackKernel κ S) x reg fVec =
      ridgeCoeffs κ (Matrix.toEuclideanLin S ∘ x) reg fVec := by
  simp only [ridgeCoeffs_def, kernelCollocMatrix_pullbackKernel]
@[simp, grind =] theorem smoothedData_pullbackKernel
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ) :
    smoothedData (pullbackKernel κ S) x reg fVec =
      smoothedData κ (Matrix.toEuclideanLin S ∘ x) reg fVec := by
  simp only [smoothedData_def, kernelCollocMatrix_pullbackKernel]
@[simp, grind =] theorem ridgePredictor_pullbackKernel
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ridgePredictor (pullbackKernel κ S) x reg fVec z =
      ridgePredictor κ (Matrix.toEuclideanLin S ∘ x) reg fVec (Matrix.toEuclideanLin S z) := by
  simp only [ridgePredictor_def, ridgeCoeffs_pullbackKernel, pullbackKernel_def,
    Function.comp_apply]
/-- Specialization of `ridgePredictor_pullbackKernel` to `twoLayeredKernel`. -/
theorem ridgePredictor_twoLayeredKernel (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x : ι → EuclideanSpace ℝ (Fin d)) (reg : ℝ) (fVec : ι → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    ridgePredictor (twoLayeredKernel ϕ S) x reg fVec z =
      ridgePredictor (isotropicKernel ϕ 1) (Matrix.toEuclideanLin S ∘ x) reg fVec
        (Matrix.toEuclideanLin S z) := by
  rw [← pullbackKernel_isotropicKernel_one, ridgePredictor_pullbackKernel]
end PullbackEquivariance

/-! ### 4. Spectral Feature Map, Truncated 2L-FUSE Feature Map, and Coordinate Selection -/

section SpectralFeatures
variable {d p : ℕ}
@[simp, grind =] theorem spectralFeatureMap_zero (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    spectralFeatureMap V lam 0 = 0 := by ext k; simp
theorem spectralFeatureMap_sub (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    spectralFeatureMap V lam (x - z) =
      spectralFeatureMap V lam x - spectralFeatureMap V lam z := by
  ext k; simp only [spectralFeatureMap_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
private lemma dotProduct_mul_diagonal_mul_transpose_self (V : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin d → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    dotProduct u.ofLp ((V * Matrix.diagonal w * Vᵀ) *ᵥ u.ofLp) =
      ∑ k : Fin d, w k * (∑ j : Fin d, V j k * u j) ^ 2 := by
  have h1 : dotProduct u.ofLp ((V * Matrix.diagonal w * Vᵀ) *ᵥ u.ofLp) =
      dotProduct (Vᵀ *ᵥ u.ofLp) (Matrix.diagonal w *ᵥ (Vᵀ *ᵥ u.ofLp)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    congr 1; ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  rw [h1]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by ring
/-- For nonnegative weights `lam`, the squared Euclidean norm of `spectralFeatureMap V lam u`
equals the quadratic form $u^{\intercal} (V \, \mathrm{diag}(\lambda) \, V^{\intercal}) u$. -/
theorem norm_spectralFeatureMap_sq (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 ≤ lam k) (u : EuclideanSpace ℝ (Fin d)) :
    ‖spectralFeatureMap V lam u‖ ^ 2 =
      dotProduct u.ofLp ((V * Matrix.diagonal lam * Vᵀ) *ᵥ u.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct_mul_diagonal_mul_transpose_self]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [spectralFeatureMap_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hlam k)]
/-- For nonnegative weights `lam`, the Euclidean distance between `spectralFeatureMap V lam x` and
`spectralFeatureMap V lam z` equals the square root of
$(x - z)^{\intercal} (V \, \mathrm{diag}(\lambda) \, V^{\intercal}) (x - z)$. -/
theorem norm_spectralFeatureMap_sub (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 ≤ lam k) (x z : EuclideanSpace ℝ (Fin d)) :
    ‖spectralFeatureMap V lam x - spectralFeatureMap V lam z‖ =
      Real.sqrt (dotProduct (x.ofLp - z.ofLp)
        ((V * Matrix.diagonal lam * Vᵀ) *ᵥ (x.ofLp - z.ofLp))) := by
  rw [← spectralFeatureMap_sub, ← ofLp_sub_eq, ← norm_spectralFeatureMap_sq V hlam (x - z),
    Real.sqrt_sq (norm_nonneg _)]
@[simp, grind =] theorem reducedFeatureMap_zero (hp : p ≤ d) (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : reducedFeatureMap hp V lam 0 = 0 := by ext k; simp
theorem reducedFeatureMap_sub (hp : p ≤ d) (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    reducedFeatureMap hp V lam (x - z) =
      reducedFeatureMap hp V lam x - reducedFeatureMap hp V lam z := by
  ext k; simp only [reducedFeatureMap_apply, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
@[simp, grind =] theorem truncatedShapeMatrix_zero_left (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : truncatedShapeMatrix 0 V lam = 0 := by simp [truncatedShapeMatrix_def]
/-- When `d ≤ p`, no spectral components are zeroed out by `truncatedShapeMatrix`. -/
theorem truncatedShapeMatrix_of_ge (hp : d ≤ p) (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : truncatedShapeMatrix p V lam = V * Matrix.diagonal lam * Vᵀ := by
  rw [truncatedShapeMatrix_def]; congr 2; ext i j
  simp [Matrix.diagonal, lt_of_lt_of_le i.2 hp]
@[simp, grind =] theorem truncatedShapeMatrix_self (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) : truncatedShapeMatrix d V lam = V * Matrix.diagonal lam * Vᵀ :=
  truncatedShapeMatrix_of_ge le_rfl V lam
/-- Every truncated shape matrix `truncatedShapeMatrix p V lam` is symmetric. -/
theorem isSymm_truncatedShapeMatrix (p : ℕ) (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    (truncatedShapeMatrix p V lam).IsSymm := by
  rw [Matrix.IsSymm, truncatedShapeMatrix_def, transpose_mul, transpose_transpose,
    transpose_mul, diagonal_transpose, Matrix.mul_assoc]
/-- Whenever `∀ k, 0 ≤ lam k`, `truncatedShapeMatrix p V lam` is positive semidefinite. -/
theorem posSemidef_truncatedShapeMatrix (p : ℕ) (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    (truncatedShapeMatrix p V lam).PosSemidef := by
  have hdiag : (Matrix.diagonal fun k : Fin d ↦ if k.1 < p then lam k else 0).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k ↦ by split_ifs <;> [exact hlam k; exact le_rfl]
  simpa [truncatedShapeMatrix_def] using hdiag.mul_mul_conjTranspose_same V
private lemma sum_fin_ite_lt_eq_sum_castLE (hp : p ≤ d) (g : Fin d → ℝ) :
    (∑ k : Fin d, if k.1 < p then g k else 0) = ∑ k : Fin p, g (Fin.castLE hp k) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun (k : Fin p) _ ↦ Fin.castLE hp k) (fun k _ ↦ by simp [k.2])
    (fun a _ b _ hab ↦ (Fin.castLE_injective hp) hab) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
/-- For `hp : p ≤ d` and nonnegative prefix eigenvalues, the squared Euclidean norm of
`reducedFeatureMap hp V lam u` equals the quadratic form of `truncatedShapeMatrix p V lam`. -/
theorem norm_reducedFeatureMap_sq (hp : p ≤ d) (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ k : Fin p, 0 ≤ lam (Fin.castLE hp k))
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖reducedFeatureMap hp V lam u‖ ^ 2 =
      dotProduct u.ofLp (truncatedShapeMatrix p V lam *ᵥ u.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq, truncatedShapeMatrix_def,
    dotProduct_mul_diagonal_mul_transpose_self]
  have hite : (∑ k : Fin d, (if k.1 < p then lam k else 0) * (∑ j : Fin d, V j k * u j) ^ 2) =
      ∑ k : Fin d, if k.1 < p then lam k * (∑ j : Fin d, V j k * u j) ^ 2 else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hite, sum_fin_ite_lt_eq_sum_castLE hp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [reducedFeatureMap_apply, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hlam k)]
/-- For `hp : p ≤ d` and nonnegative prefix eigenvalues, the Euclidean distance between
`reducedFeatureMap hp V lam x` and `reducedFeatureMap hp V lam z` equals the square root of
$(x - z)^{\intercal} \tilde{\mathsf{\Theta}} (x - z)$. -/
theorem norm_reducedFeatureMap_sub (hp : p ≤ d) (V : Matrix (Fin d) (Fin d) ℝ)
    {lam : Fin d → ℝ} (hlam : ∀ k : Fin p, 0 ≤ lam (Fin.castLE hp k))
    (x z : EuclideanSpace ℝ (Fin d)) :
    ‖reducedFeatureMap hp V lam x - reducedFeatureMap hp V lam z‖ =
      Real.sqrt (dotProduct (x.ofLp - z.ofLp)
        (truncatedShapeMatrix p V lam *ᵥ (x.ofLp - z.ofLp))) := by
  rw [← reducedFeatureMap_sub, ← ofLp_sub_eq, ← norm_reducedFeatureMap_sq hp V hlam (x - z),
    Real.sqrt_sq (norm_nonneg _)]
@[simp, grind =] theorem coordPrefixProj_zero (hp : p ≤ d) :
    coordPrefixProj hp (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext k; simp
theorem coordPrefixProj_sub (hp : p ≤ d) (x z : EuclideanSpace ℝ (Fin d)) :
    coordPrefixProj hp (x - z) = coordPrefixProj hp x - coordPrefixProj hp z := by ext k; simp
/-- Projecting `spectralFeatureMap` onto its first `p ≤ d` coordinates recovers
`reducedFeatureMap`. -/
@[simp, grind =] theorem coordPrefixProj_spectralFeatureMap (hp : p ≤ d)
    (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coordPrefixProj hp (spectralFeatureMap V lam x) = reducedFeatureMap hp V lam x := by
  ext k; simp
/-- Coordinate prefix projection is $1$-Lipschitz (`‖coordPrefixProj hp x‖ ≤ ‖x‖`). -/
theorem norm_coordPrefixProj_le (hp : p ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖coordPrefixProj hp x‖ ≤ ‖x‖ := by
  have hsq : ‖coordPrefixProj hp x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simpa [coordPrefixProj_apply] using
      Finset.sum_le_univ_sum_of_nonneg (f := fun i : Fin d ↦ ‖x i‖ ^ 2)
        (fun _ ↦ sq_nonneg _) (s := Finset.univ.map (Fin.castLEEmb hp))
  exact le_of_sq_le_sq hsq (norm_nonneg _)
/-- In the diagonal anisotropic case where `w i = 0` for all `p ≤ i.1`, applying `Matrix.diagonal w`
in dimension `d` has the same Euclidean norm as applying the restricted `p × p` diagonal matrix to
`coordPrefixProj hp u`. -/
theorem norm_toEuclideanLin_diagonal_eq_coordPrefixProj (hp : p ≤ d)
    {w : Fin d → ℝ} (hw : ∀ i : Fin d, p ≤ i.1 → w i = 0) (u : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.toEuclideanLin (Matrix.diagonal w) u‖ =
      ‖Matrix.toEuclideanLin (Matrix.diagonal fun k : Fin p ↦ w (Fin.castLE hp k))
        (coordPrefixProj hp u)‖ := by
  have hsq : ‖Matrix.toEuclideanLin (Matrix.diagonal w) u‖ ^ 2 =
      ‖Matrix.toEuclideanLin (Matrix.diagonal fun k : Fin p ↦ w (Fin.castLE hp k))
        (coordPrefixProj hp u)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      coordPrefixProj_apply]
    rw [← sum_fin_ite_lt_eq_sum_castLE hp (fun i : Fin d ↦ ‖w i * u i‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.1 < p
    · simp [hi]
    · simp [hi, hw i (not_lt.mp hi)]
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
end SpectralFeatures

/-! ### 5. Unit-Cube Domain, Error Metrics, and Synthetic Benchmark Functions -/

section DomainAndBenchmarks
/-- The origin belongs to `unitCube d` in every dimension `d`. -/
theorem zero_mem_unitCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ unitCube d := by
  rw [mem_unitCube_iff]; exact fun _ ↦ ⟨le_rfl, zero_le_one⟩
/-- `unitCube d` is nonempty in every dimension `d`. -/
theorem nonempty_unitCube (d : ℕ) : (unitCube d).Nonempty := ⟨0, zero_mem_unitCube d⟩
/-- `unitCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_unitCube (d : ℕ) : IsCompact (unitCube d) := by
  have hpre : unitCube d =
      (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    ext x; simp only [mem_unitCube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre]
  exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
/-- `unitCube d` is convex over $\mathbb{R}$. -/
theorem convex_unitCube (d : ℕ) : Convex ℝ (unitCube d) := by
  intro x hx y hy a b ha hb hab
  rw [mem_unitCube_iff] at hx hy ⊢
  exact fun i ↦ (convex_Icc (0 : ℝ) 1) (hx i) (hy i) ha hb hab
/-- Nonnegativity of `rmse`. -/
theorem rmse_nonneg {n : ℕ} (F Fhat : Fin n → ℝ) : 0 ≤ rmse F Fhat := by
  rw [rmse_def]; exact Real.sqrt_nonneg _
@[simp, grind =] theorem rmse_self {n : ℕ} (F : Fin n → ℝ) : rmse F F = 0 := by simp [rmse_def]
/-- Symmetry of `rmse`. -/
theorem rmse_comm {n : ℕ} (F Fhat : Fin n → ℝ) : rmse F Fhat = rmse Fhat F := by
  rw [rmse_def, rmse_def]; congr 2; refine Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Squared `rmse` recovers the mean squared error. -/
theorem rmse_sq {n : ℕ} (F Fhat : Fin n → ℝ) :
    (rmse F Fhat) ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, (F i - Fhat i) ^ 2 := by
  rw [rmse_def]
  exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
/-- `rmse F Fhat = 0` if and only if `F = Fhat`. -/
theorem rmse_eq_zero_iff {n : ℕ} (F Fhat : Fin n → ℝ) : rmse F Fhat = 0 ↔ F = Fhat := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim F Fhat]
  · have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    have hsum : 0 ≤ ∑ i : Fin n, (F i - Fhat i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [rmse_def, Real.sqrt_eq_zero (mul_nonneg hpos.le hsum), mul_eq_zero_iff_left hpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine ⟨fun h ↦ funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
      by rintro rfl _ _; simp⟩
/-- Nonnegativity of `rmsre`. -/
theorem rmsre_nonneg {n : ℕ} (F Fhat : Fin n → ℝ) : 0 ≤ rmsre F Fhat := by
  rw [rmsre_def]; exact Real.sqrt_nonneg _
@[simp, grind =] theorem rmsre_self {n : ℕ} (F : Fin n → ℝ) : rmsre F F = 0 := by
  simp [rmsre_def]
/-- Scale invariance of `rmsre` under simultaneous nonzero scalar multiplication of ground truth
and predictions. -/
theorem rmsre_smul_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0) (F Fhat : Fin n → ℝ) :
    rmsre (c • F) (c • Fhat) = rmsre F Fhat := by
  rw [rmsre_def, rmsre_def]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_div_mul_left _ _ hc]
/-- For nowhere-vanishing ground truth (`∀ i, F i ≠ 0`), `rmsre F Fhat = 0` holds if and only if
`F = Fhat`. -/
theorem rmsre_eq_zero_iff {n : ℕ} {F Fhat : Fin n → ℝ} (hF : ∀ i, F i ≠ 0) :
    rmsre F Fhat = 0 ↔ F = Fhat := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Subsingleton.elim F Fhat]
  · have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn)
    have hsum : 0 ≤ ∑ i : Fin n, ((F i - Fhat i) / F i) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [rmsre_def, Real.sqrt_eq_zero (mul_nonneg hpos.le hsum), mul_eq_zero_iff_left hpos.ne',
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    refine ⟨fun h ↦ funext fun i ↦ ?_, by rintro rfl _ _; simp⟩
    have hdiv : (F i - Fhat i) / F i = 0 := sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right (hF i))
/-- Strict positivity of `syntheticTargetF1` across $\mathbb{R}^{35}$. -/
theorem syntheticTargetF1_pos (x : EuclideanSpace ℝ (Fin 35)) : 0 < syntheticTargetF1 x := by
  rw [syntheticTargetF1_def]; exact Real.exp_pos _
/-- Upper bound `syntheticTargetF1 x ≤ 1` across $\mathbb{R}^{35}$. -/
theorem syntheticTargetF1_le_one (x : EuclideanSpace ℝ (Fin 35)) : syntheticTargetF1 x ≤ 1 := by
  rw [syntheticTargetF1_def, Real.exp_le_one_iff, neg_nonpos]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `syntheticTargetF1` depends on `x` solely through its 6-coordinate prefix
`coordPrefixProj (by decide : 6 ≤ 35) x`. -/
theorem syntheticTargetF1_eq_of_coordPrefixProj_eq {x y : EuclideanSpace ℝ (Fin 35)}
    (hxy : coordPrefixProj (by decide : 6 ≤ 35) x = coordPrefixProj (by decide : 6 ≤ 35) y) :
    syntheticTargetF1 x = syntheticTargetF1 y := by
  rw [syntheticTargetF1_def, syntheticTargetF1_def]; congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : x (Fin.castLE (by decide) j) = y (Fin.castLE (by decide) j) := by
    simpa [coordPrefixProj_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v j) hxy
  rw [hj]
/-- Equivalence between the `Fin 7` shifted tail sum in `syntheticTargetF2` and the
`Finset.Icc (8 : Fin 15) 14` interval sum. -/
theorem sum_fin_seven_shift_eq_sum_Icc (x : EuclideanSpace ℝ (Fin 15)) :
    (∑ k : Fin 7, x ⟨k.1 + 8, by omega⟩) = ∑ j ∈ Finset.Icc (8 : Fin 15) 14, x j := by
  refine Finset.sum_bij (fun (k : Fin 7) _ ↦ (⟨k.1 + 8, by omega⟩ : Fin 15))
    (fun k _ ↦ by simp only [Finset.mem_Icc, Fin.le_def]; change 8 ≤ k.1 + 8 ∧ k.1 + 8 ≤ 14; omega)
    (fun a _ b _ hab ↦ Fin.ext (by have hval : a.1 + 8 = b.1 + 8 := congr_arg Fin.val hab; omega))
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_Icc, Fin.le_def] at hj
  have hj8 : 8 ≤ j.1 := hj.1
  have hj14 : j.1 ≤ 14 := hj.2
  exact ⟨⟨j.1 - 8, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
/-- On the unit cube $[0, 1]^{15}$, both logarithmic arguments in `syntheticTargetF2` are strictly
positive and $f_2^\alpha(x) > 1$ for every $\alpha \in \mathbb{Z}$. -/
theorem one_lt_syntheticTargetF2_of_mem_unitCube (α : ℤ) {x : EuclideanSpace ℝ (Fin 15)}
    (hx : x ∈ unitCube 15) :
    1 < syntheticTargetF2 α x := by
  have hx1 : 0 ≤ x 1 := (mem_unitCube_iff.mp hx 1).1
  have hx2 : 0 ≤ x 2 := (mem_unitCube_iff.mp hx 2).1
  have hx6 : 0 ≤ x 6 := (mem_unitCube_iff.mp hx 6).1
  have hx7 : 0 ≤ x 7 := (mem_unitCube_iff.mp hx 7).1
  have hexp0 : 1 ≤ Real.exp ((x 0) ^ 2) := Real.one_le_exp (sq_nonneg _)
  have hexp1 : 1 ≤ Real.exp (x 1) := Real.one_le_exp hx1
  have hcos : -1 ≤ Real.cos (x 3 * x 4) := Real.neg_one_le_cos _
  have hlog_term : 0 < (10 : ℝ) ^ α * (Real.log (x 6 + 2) + Real.log (x 7 + 2)) :=
    mul_pos (zpow_pos (by norm_num) α)
      (add_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith)))
  have htail : 0 ≤ (10 : ℝ) ^ (-8 : ℤ) * ∑ k : Fin 7, x ⟨k.1 + 8, by omega⟩ :=
    mul_nonneg (zpow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun k _ ↦ (mem_unitCube_iff.mp hx ⟨k.1 + 8, by omega⟩).1)
  have hsq5 : 0 ≤ 4 * (x 5) ^ 2 := by positivity
  rw [syntheticTargetF2_def]
  linarith
/-- On `unitCube 15`, `syntheticTargetF2 α x` is strictly positive for all `α : ℤ`, ensuring that
`rmsre` is free of division by zero on unit-cube samples. -/
theorem syntheticTargetF2_pos_of_mem_unitCube (α : ℤ) {x : EuclideanSpace ℝ (Fin 15)}
    (hx : x ∈ unitCube 15) :
    0 < syntheticTargetF2 α x :=
  zero_lt_one.trans (one_lt_syntheticTargetF2_of_mem_unitCube α hx)
end DomainAndBenchmarks

end Papers.arxiv_2509_07806
