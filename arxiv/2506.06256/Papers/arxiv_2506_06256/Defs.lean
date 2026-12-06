module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Servadio, Chiran Cherian, "Quadratic
   Extended and Unscented Kalman Filter Updates", arXiv:2506.06256 (v1),
   https://arxiv.org/abs/2506.06256. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Kronecker Algebra, Matricization, and Higher-Order Central Moments

This module formalizes the foundational vector/matrix Kronecker products, column-stack
vectorization (`Matrix.vec`), matricization reshaping (`matReshape`), canonical probabilistic
expectation and covariance operators (reusing `ProbabilityTheory.vecMean` and
`ProbabilityTheory.vecCov`), the third- and fourth-order central moment tensors (skewness and
kurtosis), and the shared 8-term additive-noise fourth-moment operator used in `arXiv:2506.06256v1`.

## Main declarations

* `Papers.arxiv_2506_06256.vecKronecker`: Kronecker product `u ⊗ v : m × n → ℝ` of vectors.
* `Papers.arxiv_2506_06256.vecSq`: Kronecker square `v^[2] = v ⊗ v : m × m → ℝ` of a vector.
* `Papers.arxiv_2506_06256.matSq`: Kronecker square `H^[2] = H ⊗ₖ H` of a matrix.
* `Papers.arxiv_2506_06256.matReshape`: Matricization operator `m(·)` reshaping an
  `((m × m) × m) × m` matrix into an `(m × m) × (m × m)` matrix (column-major inverse to `v(·)`).
* `Papers.arxiv_2506_06256.expectVec`, `Papers.arxiv_2506_06256.expectMat`: Coordinatewise
  Bochner expectation of random vectors (aliasing canonical `ProbabilityTheory.vecMean`) and random
  matrices.
* `Papers.arxiv_2506_06256.devVec`, `Papers.arxiv_2506_06256.devVecSq`: Centered deviation
  vector `δy = y - E[y]` and its Kronecker square `δy^[2] = δy ⊗ δy`.
* `Papers.arxiv_2506_06256.covXY`, `Papers.arxiv_2506_06256.covXY2`,
  `Papers.arxiv_2506_06256.covYY`, `Papers.arxiv_2506_06256.covYY2`,
  `Papers.arxiv_2506_06256.covY2Y`, `Papers.arxiv_2506_06256.covY2Y2`: Second-, third-, and
  fourth-order covariance and cross-covariance matrices `P_{xy}`, `P_{xy^[2]}`, `P_{yy}`,
  `P_{yy^[2]}`, `P_{y^[2]y}`, and `P_{y^[2]y^[2]}` (with `covYY_eq_vecCov` and `covYY_posSemidef`).
* `Papers.arxiv_2506_06256.skewnessTensor`, `Papers.arxiv_2506_06256.kurtosisTensor`:
  Matricized skewness tensor `S_{xxx} : Matrix (n × n) n ℝ` and kurtosis tensor
  `K_{xxxx} : Matrix (n × n) (n × n) ℝ`, together with `S_{xxx} = P_{x^[2]x} = P_{xx^[2]}^T` and
  `K_{xxxx} = P_{x^[2]x^[2]}`.
* `Papers.arxiv_2506_06256.additiveNoiseCovY2Y2`: Shared 8-term fourth-order measurement moment
  operator under independent zero-mean additive noise (Sections IV–V).

## Source correspondence

* `main.tex:131-135` (Eqs. (3)-(4)): residual `δy` and Kronecker square `δy^[2]` (`devVec`,
  `vecSq`, `devVecSq`).
* `main.tex:167-178` (`\label{eq:set_in}` to `\label{eq:set_fin}`, Eqs. (12)-(18)): covariances
  `P_{xy}`, `P_{xy^[2]}`, `P_{yy}`, `P_{yy^[2]}`, `P_{y^[2]y}`, `P_{y^[2]y^[2]}` (`covXY`,
  `covXY2`, `covYY`, `covYY2`, `covY2Y`, `covY2Y2`).
* `main.tex:212-222` (Section III, Eqs. (24)-(25)): skewness tensor `S_{xxx}`, kurtosis tensor
  `K_{xxxx}`, and the null-mean / centered moment identities `S_{xxx} = P_{x^[2]x} = P_{xx^[2]}^T`
  and `K_{xxxx} = P_{x^[2]x^[2]}`.
* `main.tex:273, 286-291, 353-358`: matrix Kronecker square `H^[2] = H ⊗ H` (`matSq`),
  matricization operator `m(·)` (`matReshape`, `vec_matReshape`,
  `matReshape_vecKroneckerId_mul_kronecker_one`), and the 8-term additive-noise fourth-order
  moment formula (`additiveNoiseCovY2Y2`).
-/

public section

namespace Papers.arxiv_2506_06256

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker

variable {Ω l m n p : Type*}

/-! ### Vector and Matrix Kronecker Squares -/

/-- The Kronecker product `u ⊗ v : m × n → ℝ` of two vectors `u : m → ℝ` and `v : n → ℝ`. -/
def vecKronecker (u : m → ℝ) (v : n → ℝ) : m × n → ℝ :=
  fun ij ↦ u ij.1 * v ij.2

theorem vecKronecker_def (u : m → ℝ) (v : n → ℝ) :
    vecKronecker u v = fun ij ↦ u ij.1 * v ij.2 := by
  rfl

@[simp]
theorem vecKronecker_apply (u : m → ℝ) (v : n → ℝ) (ij : m × n) :
    vecKronecker u v ij = u ij.1 * v ij.2 := by
  rfl

@[simp]
theorem vecKronecker_zero_left (v : n → ℝ) :
    vecKronecker (0 : m → ℝ) v = 0 := by
  ext ij
  simp

@[simp]
theorem vecKronecker_zero_right (u : m → ℝ) :
    vecKronecker u (0 : n → ℝ) = 0 := by
  ext ij
  simp

theorem vecKronecker_add_left (u₁ u₂ : m → ℝ) (v : n → ℝ) :
    vecKronecker (u₁ + u₂) v = vecKronecker u₁ v + vecKronecker u₂ v := by
  ext ij
  simp [add_mul]

theorem vecKronecker_add_right (u : m → ℝ) (v₁ v₂ : n → ℝ) :
    vecKronecker u (v₁ + v₂) = vecKronecker u v₁ + vecKronecker u v₂ := by
  ext ij
  simp [mul_add]

theorem vecKronecker_sub_left (u₁ u₂ : m → ℝ) (v : n → ℝ) :
    vecKronecker (u₁ - u₂) v = vecKronecker u₁ v - vecKronecker u₂ v := by
  ext ij
  simp [sub_mul]

theorem vecKronecker_sub_right (u : m → ℝ) (v₁ v₂ : n → ℝ) :
    vecKronecker u (v₁ - v₂) = vecKronecker u v₁ - vecKronecker u v₂ := by
  ext ij
  simp [mul_sub]

theorem vecKronecker_smul_left (c : ℝ) (u : m → ℝ) (v : n → ℝ) :
    vecKronecker (c • u) v = c • vecKronecker u v := by
  ext ij
  simp [mul_assoc]

theorem vecKronecker_smul_right (c : ℝ) (u : m → ℝ) (v : n → ℝ) :
    vecKronecker u (c • v) = c • vecKronecker u v := by
  ext ij
  simp [mul_left_comm]

theorem vecKronecker_neg_left (u : m → ℝ) (v : n → ℝ) :
    vecKronecker (-u) v = -vecKronecker u v := by
  ext ij
  simp

theorem vecKronecker_neg_right (u : m → ℝ) (v : n → ℝ) :
    vecKronecker u (-v) = -vecKronecker u v := by
  ext ij
  simp

/-- Column-stacking the outer product `u v^T` swaps the Kronecker factors:
`v(u v^T) = v ⊗ u`. -/
theorem vec_vecMulVec (u : m → ℝ) (v : n → ℝ) :
    Matrix.vec (Matrix.vecMulVec u v) = vecKronecker v u := by
  ext ⟨j, i⟩
  simp [Matrix.vec, Matrix.vecMulVec_apply, mul_comm]

/-- Mixed-product action of a Kronecker matrix product on a vector Kronecker product:
`(A ⊗ₖ B) (u ⊗ v) = (A u) ⊗ (B v)`. -/
theorem kronecker_mulVec_vecKronecker [Fintype m] [Fintype p]
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) (u : m → ℝ) (v : p → ℝ) :
    (A ⊗ₖ B) *ᵥ vecKronecker u v = vecKronecker (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, vecKronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The outer product of two Kronecker products equals the Kronecker product of the outer products:
`(u₁ ⊗ v₁)(u₂ ⊗ v₂)^T = (u₁ u₂^T) ⊗ₖ (v₁ v₂^T)`. -/
theorem vecMulVec_vecKronecker_vecKronecker
    (u₁ : l → ℝ) (v₁ : n → ℝ) (u₂ : m → ℝ) (v₂ : p → ℝ) :
    Matrix.vecMulVec (vecKronecker u₁ v₁) (vecKronecker u₂ v₂) =
      Matrix.vecMulVec u₁ u₂ ⊗ₖ Matrix.vecMulVec v₁ v₂ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [Matrix.vecMulVec_apply, vecKronecker_apply, kroneckerMap_apply]
  ring

/-- The Kronecker square `v^[2] = v ⊗ v : m × m → ℝ` of a vector `v : m → ℝ`. -/
def vecSq (v : m → ℝ) : m × m → ℝ :=
  vecKronecker v v

theorem vecSq_def (v : m → ℝ) :
    vecSq v = vecKronecker v v := by
  rfl

@[simp]
theorem vecSq_apply (v : m → ℝ) (ij : m × m) :
    vecSq v ij = v ij.1 * v ij.2 := by
  rfl

@[simp]
theorem vecSq_zero :
    vecSq (0 : m → ℝ) = 0 := by
  ext ij
  simp

@[simp]
theorem vecSq_neg (v : m → ℝ) :
    vecSq (-v) = vecSq v := by
  ext ij
  simp

theorem vecSq_smul (c : ℝ) (v : m → ℝ) :
    vecSq (c • v) = (c * c) • vecSq v := by
  ext ij
  simp only [vecSq_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of the Kronecker square: `v^[2] (i, j) = v^[2] (j, i)`. -/
theorem vecSq_swap (v : m → ℝ) (i j : m) :
    vecSq v (i, j) = vecSq v (j, i) := by
  simp [mul_comm]

/-- For any vector `v : m → ℝ`, its Kronecker square `v^[2]` coincides with the column stack
`v(v v^T)` of its outer product `v v^T`. -/
theorem vecSq_eq_vec_vecMulVec (v : m → ℝ) :
    vecSq v = Matrix.vec (Matrix.vecMulVec v v) :=
  (vec_vecMulVec v v).symm

/-- Bilinear expansion of the Kronecker square of a sum of two vectors:
`(u + v)^[2] = u^[2] + u ⊗ v + v ⊗ u + v^[2]`. -/
theorem vecSq_add (u v : m → ℝ) :
    vecSq (u + v) = vecSq u + vecKronecker u v + vecKronecker v u + vecSq v := by
  ext ij
  simp only [vecSq_apply, vecKronecker_apply, Pi.add_apply]
  ring

/-- The outer product of a vector's Kronecker square with itself equals the Kronecker square of its
outer product: `v^[2] (v^[2])^T = (v v^T) ⊗ₖ (v v^T)`. -/
theorem vecMulVec_vecSq_self (v : m → ℝ) :
    Matrix.vecMulVec (vecSq v) (vecSq v) =
      Matrix.vecMulVec v v ⊗ₖ Matrix.vecMulVec v v :=
  vecMulVec_vecKronecker_vecKronecker v v v v

/-- The Kronecker square `H^[2] = H ⊗ₖ H` of a matrix `H : Matrix m n ℝ`. -/
def matSq (H : Matrix m n ℝ) : Matrix (m × m) (n × n) ℝ :=
  H ⊗ₖ H

theorem matSq_def (H : Matrix m n ℝ) :
    matSq H = H ⊗ₖ H := by
  rfl

@[simp]
theorem matSq_apply (H : Matrix m n ℝ) (ij : m × m) (kl : n × n) :
    matSq H ij kl = H ij.1 kl.1 * H ij.2 kl.2 := by
  rfl

/-- Transpose commutes with the matrix Kronecker square: `(H^[2])^T = (H^T)^[2]`. -/
theorem matSq_transpose (H : Matrix m n ℝ) :
    (matSq H)ᵀ = matSq Hᵀ := by
  ext ij kl
  simp

/-- Action of a matrix Kronecker square `H^[2]` on a vector Kronecker square `v^[2]`:
`H^[2] v^[2] = (H v)^[2]`. -/
theorem matSq_mulVec_vecSq [Fintype n] (H : Matrix m n ℝ) (v : n → ℝ) :
    matSq H *ᵥ vecSq v = vecSq (H *ᵥ v) := by
  rw [matSq_def, vecSq_def, vecSq_def]
  exact kronecker_mulVec_vecKronecker H H v v

/-- Action of a matrix Kronecker square `H^[2]` on a vectorized matrix `v(P)`:
`H^[2] v(P) = v(H P H^T)`. -/
theorem matSq_mulVec_vec [Fintype n] (H : Matrix m n ℝ) (P : Matrix n n ℝ) :
    matSq H *ᵥ Matrix.vec P = Matrix.vec (H * P * Hᵀ) := by
  rw [matSq_def]
  exact Matrix.kronecker_mulVec_vec H P H

/-! ### Matricization Operator `m(·)` Inverse to Vectorization `v(·)` -/

/-- The matricization reshape operator `m(·)` transforming an `((m × m) × m) × m` matrix into an
`(m × m) × (m × m)` matrix via column-major unstacking (preserving `Matrix.vec`). -/
def matReshape (N : Matrix ((m × m) × m) m ℝ) : Matrix (m × m) (m × m) ℝ :=
  Matrix.of fun ij pl ↦ N ((pl.2, ij.1), ij.2) pl.1

theorem matReshape_def (N : Matrix ((m × m) × m) m ℝ) :
    matReshape N = Matrix.of fun ij pl ↦ N ((pl.2, ij.1), ij.2) pl.1 := by
  rfl

@[simp]
theorem matReshape_apply (N : Matrix ((m × m) × m) m ℝ) (ij pl : m × m) :
    matReshape N ij pl = N ((pl.2, ij.1), ij.2) pl.1 := by
  rfl

/-- The inverse reshape operator sending an `(m × m) × (m × m)` matrix back to
`Matrix ((m × m) × m) m ℝ`. -/
def matUnreshape (M : Matrix (m × m) (m × m) ℝ) : Matrix ((m × m) × m) m ℝ :=
  Matrix.of fun l_i_j p ↦ M (l_i_j.1.2, l_i_j.2) (p, l_i_j.1.1)

@[simp]
theorem matReshape_matUnreshape (M : Matrix (m × m) (m × m) ℝ) :
    matReshape (matUnreshape M) = M := by
  ext ij pl
  rfl

@[simp]
theorem matUnreshape_matReshape (N : Matrix ((m × m) × m) m ℝ) :
    matUnreshape (matReshape N) = N := by
  ext ⟨⟨l, i⟩, j⟩ p
  rfl

/-- `matReshape` is the exact column-major inverse to the stack operator `Matrix.vec`: the stacked
entries of `matReshape N` match `Matrix.vec N` under the canonical product reassociation
`((r, s), (p, q)) ↦ (r, ((s, p), q))`. -/
theorem vec_matReshape (N : Matrix ((m × m) × m) m ℝ) (r s p q : m) :
    Matrix.vec (matReshape N) ((r, s), (p, q)) = Matrix.vec N (r, ((s, p), q)) := by
  rfl

/-- The Kronecker product `v ⊗ I_m : Matrix ((m × m) × m) m ℝ` of a column vector `v : m × m → ℝ`
with the `m × m` identity matrix `I_m`. -/
def vecKroneckerId [DecidableEq m] (v : m × m → ℝ) : Matrix ((m × m) × m) m ℝ :=
  Matrix.of fun ijk p ↦ v ijk.1 * (1 : Matrix m m ℝ) ijk.2 p

theorem vecKroneckerId_def [DecidableEq m] (v : m × m → ℝ) :
    vecKroneckerId v = Matrix.of fun ijk p ↦ v ijk.1 * (1 : Matrix m m ℝ) ijk.2 p := by
  rfl

@[simp]
theorem vecKroneckerId_apply [DecidableEq m] (v : m × m → ℝ) (ijk : (m × m) × m) (p : m) :
    vecKroneckerId v ijk p = v ijk.1 * (1 : Matrix m m ℝ) ijk.2 p := by
  rfl

/-- Compatibility of `vecKroneckerId` with `Matrix.kronecker` via `Matrix.replicateCol Unit v`. -/
theorem vecKroneckerId_eq_submatrix_kronecker [DecidableEq m] (v : m × m → ℝ) :
    vecKroneckerId v =
      (Matrix.replicateCol Unit v ⊗ₖ (1 : Matrix m m ℝ)).submatrix id (fun p ↦ ((), p)) := by
  ext ⟨ij, k⟩ p
  rfl

/-- Entrywise evaluation of `m(v(A) ⊗ I_m) (B^T ⊗ I_m)`: at index `((i, j), (k, l))`, this matrix
product evaluates to `A i l * B k j`. -/
theorem matReshape_vecKroneckerId_mul_kronecker_one [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℝ) (ij kl : m × m) :
    (matReshape (vecKroneckerId (Matrix.vec A)) * (Bᵀ ⊗ₖ (1 : Matrix m m ℝ))) ij kl =
      A ij.1 kl.2 * B kl.1 ij.2 := by
  rcases ij with ⟨i, j⟩
  rcases kl with ⟨k, l⟩
  simp only [Matrix.mul_apply, matReshape_apply, vecKroneckerId_apply, Matrix.vec,
    kroneckerMap_apply, transpose_apply, Fintype.sum_prod_type, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single l]
    · simp
    · intro q _ hql
      simp [hql]
    · intro hl
      exact False.elim (hl (Finset.mem_univ l))
  · intro p _ hpj
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [Ne.symm hpj]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- When `B` is symmetric (`B.IsSymm`), the `((i, j), (k, l))` entry of
`m(v(A) ⊗ I_m) (B^T ⊗ I_m)` equals `A i l * B j k`. -/
theorem matReshape_vecKroneckerId_mul_kronecker_one_of_isSymm [Fintype m] [DecidableEq m]
    (A : Matrix m m ℝ) {B : Matrix m m ℝ} (hB : B.IsSymm) (ij kl : m × m) :
    (matReshape (vecKroneckerId (Matrix.vec A)) * (Bᵀ ⊗ₖ (1 : Matrix m m ℝ))) ij kl =
      A ij.1 kl.2 * B ij.2 kl.1 := by
  rw [matReshape_vecKroneckerId_mul_kronecker_one]
  congr 1
  exact hB.apply ij.2 kl.1

/-! ### Probabilistic Expectation, Deviation Vectors, and Higher-Order Covariances -/

/-- Coordinatewise Bochner expectation `E[X] : l → ℝ` of a random vector `X : Ω → (l → ℝ)`,
aliasing the canonical shared `ProbabilityTheory.vecMean`. -/
noncomputable abbrev expectVec {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (l → ℝ)) : l → ℝ :=
  ProbabilityTheory.vecMean μ X

theorem expectVec_def {_ : MeasurableSpace Ω} (μ : Measure Ω) (X : Ω → (l → ℝ)) :
    expectVec μ X = fun i ↦ ∫ ω, X ω i ∂μ := by
  rfl

theorem expectVec_apply {_ : MeasurableSpace Ω} (μ : Measure Ω) (X : Ω → (l → ℝ)) (i : l) :
    expectVec μ X i = ∫ ω, X ω i ∂μ := by
  rfl

theorem expectVec_zero {_ : MeasurableSpace Ω} (μ : Measure Ω) :
    expectVec μ (0 : Ω → (l → ℝ)) = 0 :=
  ProbabilityTheory.vecMean_zero μ

theorem expectVec_const {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : l → ℝ) :
    expectVec μ (fun _ ↦ c) = c :=
  ProbabilityTheory.vecMean_const μ c

/-- Entrywise Bochner expectation `E[M] : Matrix l m ℝ` of a random matrix
`M : Ω → Matrix l m ℝ`. -/
noncomputable def expectMat {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (M : Ω → Matrix l m ℝ) : Matrix l m ℝ :=
  Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ

theorem expectMat_def {_ : MeasurableSpace Ω} (μ : Measure Ω) (M : Ω → Matrix l m ℝ) :
    expectMat μ M = Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ := by
  rfl

@[simp]
theorem expectMat_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (M : Ω → Matrix l m ℝ) (i : l) (j : m) :
    expectMat μ M i j = ∫ ω, M ω i j ∂μ := by
  rfl

@[simp]
theorem expectMat_zero {_ : MeasurableSpace Ω} (μ : Measure Ω) :
    expectMat μ (0 : Ω → Matrix l m ℝ) = 0 := by
  ext i j
  simp

theorem expectMat_const {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : Matrix l m ℝ) :
    expectMat μ (fun _ ↦ C) = C := by
  ext i j
  simp

theorem expectMat_transpose {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (M : Ω → Matrix l m ℝ) :
    (expectMat μ M)ᵀ = expectMat μ (fun ω ↦ (M ω)ᵀ) := by
  ext i j
  simp

theorem expectMat_add {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {M₁ M₂ : Ω → Matrix l p ℝ}
    (h₁ : ∀ i j, Integrable (fun ω ↦ M₁ ω i j) μ)
    (h₂ : ∀ i j, Integrable (fun ω ↦ M₂ ω i j) μ) :
    expectMat μ (fun ω ↦ M₁ ω + M₂ ω) = expectMat μ M₁ + expectMat μ M₂ := by
  ext i j
  simp only [expectMat_apply, Matrix.add_apply]
  exact integral_add (h₁ i j) (h₂ i j)

theorem expectMat_sub {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {M₁ M₂ : Ω → Matrix l p ℝ}
    (h₁ : ∀ i j, Integrable (fun ω ↦ M₁ ω i j) μ)
    (h₂ : ∀ i j, Integrable (fun ω ↦ M₂ ω i j) μ) :
    expectMat μ (fun ω ↦ M₁ ω - M₂ ω) = expectMat μ M₁ - expectMat μ M₂ := by
  ext i j
  simp only [expectMat_apply, Matrix.sub_apply]
  exact integral_sub (h₁ i j) (h₂ i j)

/-- Left matrix multiplication commutes with `expectMat` when each entry of `M` is integrable. -/
theorem mul_expectMat {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    (A : Matrix l m ℝ) {M : Ω → Matrix m n ℝ}
    (hM : ∀ j k, Integrable (fun ω ↦ M ω j k) μ) :
    A * expectMat μ M = expectMat μ (fun ω ↦ A * M ω) := by
  ext i k
  simp only [Matrix.mul_apply, expectMat_apply]
  simp_rw [← integral_const_mul]
  rw [← MeasureTheory.integral_finsetSum]
  intro j _
  exact (hM j k).const_mul (A i j)

/-- Right matrix multiplication commutes with `expectMat` when each entry of `M` is integrable. -/
theorem expectMat_mul {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    {M : Ω → Matrix l m ℝ} (B : Matrix m n ℝ)
    (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    expectMat μ M * B = expectMat μ (fun ω ↦ M ω * B) := by
  ext i k
  simp only [Matrix.mul_apply, expectMat_apply]
  simp_rw [← integral_mul_const]
  rw [← MeasureTheory.integral_finsetSum]
  intro j _
  exact (hM i j).mul_const (B j k)

/-- Matrix-vector multiplication commutes with `expectVec` when each coordinate of `X` is
integrable. -/
theorem mulVec_expectVec {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    (A : Matrix l m ℝ) {X : Ω → (m → ℝ)}
    (hX : ∀ j, Integrable (fun ω ↦ X ω j) μ) :
    A *ᵥ expectVec μ X = expectVec μ (fun ω ↦ A *ᵥ X ω) :=
  (ProbabilityTheory.vecMean_mulVec A hX).symm

/-- The expectation of an outer product `X c^T` with a deterministic vector `c` equals
`(E[X]) c^T`. -/
theorem expectMat_vecMulVec_const_right {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (l → ℝ)) (c : m → ℝ) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec (X ω) c) = Matrix.vecMulVec (expectVec μ X) c := by
  ext i j
  simp [Matrix.vecMulVec_apply, integral_mul_const]

/-- The expectation of an outer product `c Y^T` with a deterministic vector `c` equals
`c (E[Y])^T`. -/
theorem expectMat_vecMulVec_const_left {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (c : l → ℝ) (Y : Ω → (m → ℝ)) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec c (Y ω)) = Matrix.vecMulVec c (expectVec μ Y) := by
  ext i j
  simp [Matrix.vecMulVec_apply, integral_const_mul]

/-- The deviation (residual) vector `δX(ω) = X(ω) - E[X]`. -/
noncomputable def devVec {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (l → ℝ)) (ω : Ω) : l → ℝ :=
  X ω - expectVec μ X

theorem devVec_def {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (l → ℝ)) (ω : Ω) :
    devVec μ X ω = X ω - expectVec μ X := by
  rfl

@[simp]
theorem devVec_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (l → ℝ)) (ω : Ω) (i : l) :
    devVec μ X ω i = X ω i - expectVec μ X i := by
  rfl

/-- The deviation vector `δX = X - E[X]` has zero expectation under any probability measure `μ`. -/
theorem expectVec_devVec {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → (l → ℝ)} (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ) :
    expectVec μ (devVec μ X) = 0 := by
  ext i
  simp only [expectVec_apply, devVec_apply, Pi.zero_apply]
  rw [integral_sub (hX i) (integrable_const _)]
  simp

/-- The Kronecker square of the deviation vector: `δY^[2](ω) = δY(ω) ⊗ δY(ω)`. -/
noncomputable def devVecSq {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) (ω : Ω) : m × m → ℝ :=
  vecSq (devVec μ Y ω)

theorem devVecSq_def {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) (ω : Ω) :
    devVecSq μ Y ω = vecSq (devVec μ Y ω) := by
  rfl

@[simp]
theorem devVecSq_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) (ω : Ω) (ij : m × m) :
    devVecSq μ Y ω ij = devVec μ Y ω ij.1 * devVec μ Y ω ij.2 := by
  rfl

/-- Cross-covariance matrix `P_{xy} = E[δx δy^T]`. -/
noncomputable def covXY {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) : Matrix n m ℝ :=
  expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (devVec μ Y ω))

theorem covXY_def {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) :
    covXY μ X Y = expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (devVec μ Y ω)) := by
  rfl

@[simp]
theorem covXY_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) (i : n) (j : m) :
    covXY μ X Y i j = ∫ ω, devVec μ X ω i * devVec μ Y ω j ∂μ := by
  rfl

/-- State-to-squared-measurement cross-covariance matrix `P_{xy^[2]} = E[δx (δy^[2])^T]`. -/
noncomputable def covXY2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) : Matrix n (m × m) ℝ :=
  expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (devVecSq μ Y ω))

theorem covXY2_def {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) :
    covXY2 μ X Y = expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (devVecSq μ Y ω)) := by
  rfl

@[simp]
theorem covXY2_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) (i : n) (jk : m × m) :
    covXY2 μ X Y i jk = ∫ ω, devVec μ X ω i * (devVec μ Y ω jk.1 * devVec μ Y ω jk.2) ∂μ := by
  rfl

/-- Auto-covariance matrix `P_{yy} = E[δy δy^T]`. -/
noncomputable def covYY {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) : Matrix m m ℝ :=
  expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ Y ω) (devVec μ Y ω))

theorem covYY_def {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ)) :
    covYY μ Y = expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ Y ω) (devVec μ Y ω)) := by
  rfl

@[simp]
theorem covYY_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) (i j : m) :
    covYY μ Y i j = ∫ ω, devVec μ Y ω i * devVec μ Y ω j ∂μ := by
  rfl

/-- `covYY μ Y` coincides identically with the canonical shared covariance matrix
`ProbabilityTheory.vecCov μ Y`. -/
theorem covYY_eq_vecCov {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ)) :
    covYY μ Y = ProbabilityTheory.vecCov μ Y := by
  ext i j
  rfl

/-- `covYY μ Y` is positive semidefinite for any square-integrable random vector `Y`. -/
theorem covYY_posSemidef {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsFiniteMeasure μ] [Finite m]
    {Y : Ω → (m → ℝ)} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    (covYY μ Y).PosSemidef := by
  rw [covYY_eq_vecCov]
  exact ProbabilityTheory.posSemidef_vecCov hY

/-- Third-order auto-covariance matrix `P_{yy^[2]} = E[δy (δy^[2])^T]`. -/
noncomputable def covYY2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) : Matrix m (m × m) ℝ :=
  expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ Y ω) (devVecSq μ Y ω))

theorem covYY2_def {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ)) :
    covYY2 μ Y = expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ Y ω) (devVecSq μ Y ω)) := by
  rfl

@[simp]
theorem covYY2_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) (i : m) (jk : m × m) :
    covYY2 μ Y i jk = ∫ ω, devVec μ Y ω i * (devVec μ Y ω jk.1 * devVec μ Y ω jk.2) ∂μ := by
  rfl

/-- Transposed third-order auto-covariance matrix `P_{y^[2]y} = E[δy^[2] δy^T]`. -/
noncomputable def covY2Y {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) : Matrix (m × m) m ℝ :=
  expectMat μ (fun ω ↦ Matrix.vecMulVec (devVecSq μ Y ω) (devVec μ Y ω))

theorem covY2Y_def {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ)) :
    covY2Y μ Y = expectMat μ (fun ω ↦ Matrix.vecMulVec (devVecSq μ Y ω) (devVec μ Y ω)) := by
  rfl

@[simp]
theorem covY2Y_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) (ij : m × m) (k : m) :
    covY2Y μ Y ij k = ∫ ω, (devVec μ Y ω ij.1 * devVec μ Y ω ij.2) * devVec μ Y ω k ∂μ := by
  rfl

/-- Fourth-order auto-covariance matrix `P_{y^[2]y^[2]} = E[δy^[2] (δy^[2])^T]`. -/
noncomputable def covY2Y2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) : Matrix (m × m) (m × m) ℝ :=
  expectMat μ (fun ω ↦ Matrix.vecMulVec (devVecSq μ Y ω) (devVecSq μ Y ω))

theorem covY2Y2_def {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ)) :
    covY2Y2 μ Y = expectMat μ (fun ω ↦ Matrix.vecMulVec (devVecSq μ Y ω) (devVecSq μ Y ω)) := by
  rfl

@[simp]
theorem covY2Y2_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) (ij kl : m × m) :
    covY2Y2 μ Y ij kl =
      ∫ ω, (devVec μ Y ω ij.1 * devVec μ Y ω ij.2) *
        (devVec μ Y ω kl.1 * devVec μ Y ω kl.2) ∂μ := by
  rfl

/-- The covariance matrix `P_{yy}` is symmetric. -/
theorem covYY_isSymm {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ)) :
    (covYY μ Y).IsSymm := by
  ext i j
  simp [transpose_apply, mul_comm]

/-- The third-order moment matrices satisfy `P_{y^[2]y} = P_{yy^[2]}^T`. -/
theorem covY2Y_eq_transpose_covYY2 {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ)) :
    covY2Y μ Y = (covYY2 μ Y)ᵀ := by
  ext ij k
  simp [transpose_apply, mul_comm]

/-- The fourth-order moment matrix `P_{y^[2]y^[2]}` is symmetric. -/
theorem covY2Y2_isSymm {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ)) :
    (covY2Y2 μ Y).IsSymm := by
  ext ij kl
  simp [transpose_apply, mul_comm]

/-- The expected Kronecker square `E[δy^[2]]` equals the vectorized covariance `v(P_{yy})`. -/
theorem expectVec_devVecSq_eq_vec_covYY {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → (m → ℝ)) :
    expectVec μ (devVecSq μ Y) = Matrix.vec (covYY μ Y) := by
  ext ⟨i, j⟩
  simp [Matrix.vec, mul_comm]

/-! ### Section III: High-Order Central Moments (Skewness and Kurtosis Tensors) -/

/-- The matricized third-order moment (skewness) tensor
`S_{xxx} = E[(x - x̂) ⊗ ((x - x̂)(x - x̂)^T)]` centered at `xHat : n → ℝ`, represented as a
`Matrix (n × n) n ℝ` via the canonical identification `(n × n) × (Unit × n) ≃ (n × n) × n`. -/
noncomputable def skewnessTensor {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (xHat : n → ℝ) : Matrix (n × n) n ℝ :=
  expectMat μ (fun ω ↦
    (Matrix.replicateCol Unit (X ω - xHat) ⊗ₖ
      Matrix.vecMulVec (X ω - xHat) (X ω - xHat)).submatrix id (fun k ↦ ((), k)))

theorem skewnessTensor_def {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (xHat : n → ℝ) :
    skewnessTensor μ X xHat =
      expectMat μ (fun ω ↦
        (Matrix.replicateCol Unit (X ω - xHat) ⊗ₖ
          Matrix.vecMulVec (X ω - xHat) (X ω - xHat)).submatrix id (fun k ↦ ((), k))) := by
  rfl

@[simp]
theorem skewnessTensor_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (xHat : n → ℝ) (ij : n × n) (k : n) :
    skewnessTensor μ X xHat ij k =
      ∫ ω, (X ω ij.1 - xHat ij.1) * ((X ω ij.2 - xHat ij.2) * (X ω k - xHat k)) ∂μ := by
  rfl

/-- The matricized fourth-order moment (kurtosis) tensor
`K_{xxxx} = E[((x - x̂)(x - x̂)^T)^T ⊗ ((x - x̂)(x - x̂)^T)]` centered at `xHat : n → ℝ`. -/
noncomputable def kurtosisTensor {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (xHat : n → ℝ) : Matrix (n × n) (n × n) ℝ :=
  expectMat μ (fun ω ↦
    (Matrix.vecMulVec (X ω - xHat) (X ω - xHat))ᵀ ⊗ₖ
      Matrix.vecMulVec (X ω - xHat) (X ω - xHat))

theorem kurtosisTensor_def {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (xHat : n → ℝ) :
    kurtosisTensor μ X xHat =
      expectMat μ (fun ω ↦
        (Matrix.vecMulVec (X ω - xHat) (X ω - xHat))ᵀ ⊗ₖ
          Matrix.vecMulVec (X ω - xHat) (X ω - xHat)) := by
  rfl

@[simp]
theorem kurtosisTensor_apply {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) (xHat : n → ℝ) (ij kl : n × n) :
    kurtosisTensor μ X xHat ij kl =
      ∫ ω, ((X ω kl.1 - xHat kl.1) * (X ω ij.1 - xHat ij.1)) *
        ((X ω ij.2 - xHat ij.2) * (X ω kl.2 - xHat kl.2)) ∂μ := by
  rfl

/-- Section III identity (`main.tex:221`): when centered at `x̂ = E[x]`, the skewness tensor
satisfies `S_{xxx} = P_{x^[2]x}`. -/
theorem skewnessTensor_eq_covY2Y {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) :
    skewnessTensor μ X (expectVec μ X) = covY2Y μ X := by
  ext ⟨i, j⟩ k
  simp [mul_assoc]

/-- Section III identity (`main.tex:221`): when centered at `x̂ = E[x]`, the skewness tensor
satisfies `S_{xxx} = P_{xx^[2]}^T`. -/
theorem skewnessTensor_eq_transpose_covYY2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) :
    skewnessTensor μ X (expectVec μ X) = (covYY2 μ X)ᵀ := by
  rw [skewnessTensor_eq_covY2Y, covY2Y_eq_transpose_covYY2]

/-- Transposed Section III skewness identity: `S_{xxx}^T = P_{xx^[2]}`. -/
theorem transpose_skewnessTensor_eq_covYY2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) :
    (skewnessTensor μ X (expectVec μ X))ᵀ = covYY2 μ X := by
  rw [skewnessTensor_eq_transpose_covYY2, transpose_transpose]

/-- Section III identity (`main.tex:221`): when centered at `x̂ = E[x]`, the kurtosis tensor
satisfies `K_{xxxx} = P_{x^[2]x^[2]}`. -/
theorem kurtosisTensor_eq_covY2Y2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) :
    kurtosisTensor μ X (expectVec μ X) = covY2Y2 μ X := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [kurtosisTensor_apply, covY2Y2_apply, devVec_apply]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  ring

/-- For a null-mean distribution (`E[x] = 0`), where raw moments and central moments coincide,
`S_{xxx}` evaluated at `0` satisfies `S_{xxx} = P_{x^[2]x} = P_{xx^[2]}^T` (`main.tex:221`). -/
theorem skewnessTensor_zero_eq_covY2Y_of_expectVec_eq_zero {_ : MeasurableSpace Ω}
    (μ : Measure Ω) (X : Ω → (n → ℝ)) (h0 : expectVec μ X = 0) :
    skewnessTensor μ X 0 = covY2Y μ X ∧ skewnessTensor μ X 0 = (covYY2 μ X)ᵀ := by
  rw [← h0]
  exact ⟨skewnessTensor_eq_covY2Y μ X, skewnessTensor_eq_transpose_covYY2 μ X⟩

/-- For a null-mean distribution (`E[x] = 0`), where raw moments and central moments coincide,
`K_{xxxx}` evaluated at `0` satisfies `K_{xxxx} = P_{x^[2]x^[2]}` (`main.tex:221`). -/
theorem kurtosisTensor_zero_eq_covY2Y2_of_expectVec_eq_zero {_ : MeasurableSpace Ω}
    (μ : Measure Ω) (X : Ω → (n → ℝ)) (h0 : expectVec μ X = 0) :
    kurtosisTensor μ X 0 = covY2Y2 μ X := by
  rw [← h0]
  exact kurtosisTensor_eq_covY2Y2 μ X

/-! ### Shared 8-Term Additive-Noise Fourth-Order Moment Operator -/

/-- General 8-term fourth-order measurement moment matrix `P_{y^[2]y^[2]}` under independent
zero-mean additive noise `η` with second moment `Pη` and fourth moment `Kη`, applied to a
noise-free measurement deviation with second moment `PyyBar` and fourth moment `Py2y2Bar`
(`main.tex:285-290`, `main.tex:353-358`). -/
def additiveNoiseCovY2Y2 [Fintype m] [DecidableEq m]
    (PyyBar : Matrix m m ℝ) (Py2y2Bar : Matrix (m × m) (m × m) ℝ)
    (Pη : Matrix m m ℝ) (Kη : Matrix (m × m) (m × m) ℝ) :
    Matrix (m × m) (m × m) ℝ :=
  Py2y2Bar + Kη +
    (PyyBar ⊗ₖ Pη) +
    matReshape (vecKroneckerId (Matrix.vec PyyBar)) * (Pηᵀ ⊗ₖ (1 : Matrix m m ℝ)) +
    (Pη ⊗ₖ PyyBar) +
    matReshape (vecKroneckerId (Matrix.vec Pη)) * (PyyBarᵀ ⊗ₖ (1 : Matrix m m ℝ)) +
    Matrix.vecMulVec (Matrix.vec PyyBar) (Matrix.vec Pη) +
    Matrix.vecMulVec (Matrix.vec Pη) (Matrix.vec PyyBar)

theorem additiveNoiseCovY2Y2_def [Fintype m] [DecidableEq m]
    (PyyBar : Matrix m m ℝ) (Py2y2Bar : Matrix (m × m) (m × m) ℝ)
    (Pη : Matrix m m ℝ) (Kη : Matrix (m × m) (m × m) ℝ) :
    additiveNoiseCovY2Y2 PyyBar Py2y2Bar Pη Kη =
      Py2y2Bar + Kη +
        (PyyBar ⊗ₖ Pη) +
        matReshape (vecKroneckerId (Matrix.vec PyyBar)) * (Pηᵀ ⊗ₖ (1 : Matrix m m ℝ)) +
        (Pη ⊗ₖ PyyBar) +
        matReshape (vecKroneckerId (Matrix.vec Pη)) * (PyyBarᵀ ⊗ₖ (1 : Matrix m m ℝ)) +
        Matrix.vecMulVec (Matrix.vec PyyBar) (Matrix.vec Pη) +
        Matrix.vecMulVec (Matrix.vec Pη) (Matrix.vec PyyBar) := by
  rfl

/-- Explicit coordinatewise evaluation of `additiveNoiseCovY2Y2` at `((i, j), (k, l))`. -/
theorem additiveNoiseCovY2Y2_apply [Fintype m] [DecidableEq m]
    (PyyBar : Matrix m m ℝ) (Py2y2Bar : Matrix (m × m) (m × m) ℝ)
    (Pη : Matrix m m ℝ) (Kη : Matrix (m × m) (m × m) ℝ) (ij kl : m × m) :
    additiveNoiseCovY2Y2 PyyBar Py2y2Bar Pη Kη ij kl =
      Py2y2Bar ij kl + Kη ij kl +
        PyyBar ij.1 kl.1 * Pη ij.2 kl.2 +
        PyyBar ij.1 kl.2 * Pη kl.1 ij.2 +
        Pη ij.1 kl.1 * PyyBar ij.2 kl.2 +
        Pη ij.1 kl.2 * PyyBar kl.1 ij.2 +
        PyyBar ij.2 ij.1 * Pη kl.2 kl.1 +
        Pη ij.2 ij.1 * PyyBar kl.2 kl.1 := by
  simp only [additiveNoiseCovY2Y2, Matrix.add_apply, kroneckerMap_apply,
    matReshape_vecKroneckerId_mul_kronecker_one, Matrix.vecMulVec_apply, Matrix.vec]

/-- Entrywise evaluation of `additiveNoiseCovY2Y2` when `PyyBar` and `Pη` are symmetric: the
`(ij, kl)` entry is the sum of the noise-free fourth moment, the noise fourth moment, and the 6
pairings of second moments across `(ij.1, ij.2, kl.1, kl.2)`. -/
theorem additiveNoiseCovY2Y2_apply_of_isSymm [Fintype m] [DecidableEq m]
    {PyyBar : Matrix m m ℝ} (Py2y2Bar : Matrix (m × m) (m × m) ℝ)
    {Pη : Matrix m m ℝ} (Kη : Matrix (m × m) (m × m) ℝ)
    (hPyy : PyyBar.IsSymm) (hPη : Pη.IsSymm) (ij kl : m × m) :
    additiveNoiseCovY2Y2 PyyBar Py2y2Bar Pη Kη ij kl =
      Py2y2Bar ij kl + Kη ij kl +
        PyyBar ij.1 kl.1 * Pη ij.2 kl.2 +
        PyyBar ij.1 kl.2 * Pη ij.2 kl.1 +
        Pη ij.1 kl.1 * PyyBar ij.2 kl.2 +
        Pη ij.1 kl.2 * PyyBar ij.2 kl.1 +
        PyyBar ij.1 ij.2 * Pη kl.1 kl.2 +
        Pη ij.1 ij.2 * PyyBar kl.1 kl.2 := by
  rw [additiveNoiseCovY2Y2_apply, hPη.apply ij.2 kl.1, hPyy.apply ij.2 kl.1,
    hPyy.apply ij.2 ij.1, hPyy.apply kl.2 kl.1, hPη.apply ij.2 ij.1, hPη.apply kl.2 kl.1]

end Papers.arxiv_2506_06256

end
