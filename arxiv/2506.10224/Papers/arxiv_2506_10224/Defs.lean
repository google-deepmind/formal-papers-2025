module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro N Diaz, Shane A McQuarrie, John T
   Tencer, Patrick J Blonigan, "Interpretable and flexible non-intrusive reduced-order models
   using reproducing kernel Hilbert spaces", arXiv:2506.10224 (v1),
   https://arxiv.org/abs/2506.10224, DOI: https://doi.org/10.1016/j.cma.2026.118734. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Shared Algebraic Definitions, Kronecker Calculus, and State Structures (`arXiv:2506.10224v1`)

This module collects the shared definitions and algebraic identities reused across the kernel
selection, reduced-order modeling, intrusive polynomial structure, and *a posteriori* error
estimate modules of Diaz, McQuarrie, Tencer, and Blonigan (`arXiv:2506.10224v1`):

- Vector and mixed Kronecker products (`vecKronecker`, `vecKronecker3`, `vecKronecker4`,
  `vecMatKronecker`, `matVecKronecker`, `matKroneckerAssocLeft`, `matKroneckerQuad`) and their
  mixed-product identities with Mathlib's `Matrix.kronecker` (`⊗ₖ`).
- Polynomial and state-input feature maps (`linQuadFeatureMap`, `quarticFeatureMap`,
  `affineFeatureMap`, `affineQuadFeatureMap`, `concatInputFeatureMap`) paired with Mathlib's
  horizontal block matrix `Matrix.fromCols`.
- Conservative and lifted specific-volume state records for the 2D compressible Euler equations
  (`EulerConservativeState`, `EulerSpecificVolumeState`).

## Main declarations

- `Papers.arxiv_2506_10224.vecKronecker`, `Papers.arxiv_2506_10224.vecKronecker3`,
  `Papers.arxiv_2506_10224.vecKronecker4`
- `Papers.arxiv_2506_10224.vecMatKronecker`, `Papers.arxiv_2506_10224.matVecKronecker`,
  `Papers.arxiv_2506_10224.matKroneckerAssocLeft`, `Papers.arxiv_2506_10224.matKroneckerQuad`,
  `Papers.arxiv_2506_10224.kronecker_mulVec_vecKronecker`
- `Papers.arxiv_2506_10224.linQuadFeatureMap`, `Papers.arxiv_2506_10224.quarticFeatureMap`,
  `Papers.arxiv_2506_10224.affineFeatureMap`, `Papers.arxiv_2506_10224.affineQuadFeatureMap`,
  `Papers.arxiv_2506_10224.concatInputFeatureMap`,
  `Papers.arxiv_2506_10224.fromCols_mulVec_linQuadFeatureMap`,
  `Papers.arxiv_2506_10224.fromCols_mulVec_quarticFeatureMap`,
  `Papers.arxiv_2506_10224.fromCols_mulVec_concatInputFeatureMap`
- `Papers.arxiv_2506_10224.EulerConservativeState`,
  `Papers.arxiv_2506_10224.EulerSpecificVolumeState`

## Source correspondence

- `main.tex`: Sections 2.3, 3.2–3.3,
  4.1–4.2 (`\label{eq:quartic-kernel-rom}`, Remark 4.2 `\label{rmk:input_terms}`), Section 6.3,
  and Appendix A–B.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_10224

open Matrix BigOperators
open scoped Kronecker

/-! ### 1. Vector, Matrix, and Mixed Kronecker Products -/

/-- Kronecker product `u ⊗ v` of two vectors `u : m → ℝ` and `v : n → ℝ`, indexed by `m × n`. -/
def vecKronecker {m n : Type*} (u : m → ℝ) (v : n → ℝ) : m × n → ℝ :=
  fun p ↦ u p.1 * v p.2

/-- Unfolded definition of `vecKronecker`. -/
theorem vecKronecker_def {m n : Type*} (u : m → ℝ) (v : n → ℝ) :
    vecKronecker u v = fun p ↦ u p.1 * v p.2 := by rfl

@[simp, grind =]
theorem vecKronecker_apply {m n : Type*} (u : m → ℝ) (v : n → ℝ) (p : m × n) :
    vecKronecker u v p = u p.1 * v p.2 := by rfl

/-- Three-fold vector Kronecker product `(u ⊗ v) ⊗ w`. -/
def vecKronecker3 {n₁ n₂ n₃ : Type*} (u : n₁ → ℝ) (v : n₂ → ℝ) (w : n₃ → ℝ) :
    (n₁ × n₂) × n₃ → ℝ :=
  vecKronecker (vecKronecker u v) w

/-- Unfolded definition of `vecKronecker3`. -/
theorem vecKronecker3_def {n₁ n₂ n₃ : Type*} (u : n₁ → ℝ) (v : n₂ → ℝ) (w : n₃ → ℝ) :
    vecKronecker3 u v w = vecKronecker (vecKronecker u v) w := by rfl

@[simp, grind =]
theorem vecKronecker3_apply {n₁ n₂ n₃ : Type*} (u : n₁ → ℝ) (v : n₂ → ℝ) (w : n₃ → ℝ)
    (p : (n₁ × n₂) × n₃) :
    vecKronecker3 u v w p = u p.1.1 * v p.1.2 * w p.2 := by rfl

/-- Four-fold vector Kronecker product `((u ⊗ v) ⊗ w) ⊗ z`. -/
def vecKronecker4 {n₁ n₂ n₃ n₄ : Type*} (u : n₁ → ℝ) (v : n₂ → ℝ) (w : n₃ → ℝ) (z : n₄ → ℝ) :
    ((n₁ × n₂) × n₃) × n₄ → ℝ :=
  vecKronecker (vecKronecker3 u v w) z

/-- Unfolded definition of `vecKronecker4`. -/
theorem vecKronecker4_def {n₁ n₂ n₃ n₄ : Type*}
    (u : n₁ → ℝ) (v : n₂ → ℝ) (w : n₃ → ℝ) (z : n₄ → ℝ) :
    vecKronecker4 u v w z = vecKronecker (vecKronecker3 u v w) z := by rfl

@[simp, grind =]
theorem vecKronecker4_apply {n₁ n₂ n₃ n₄ : Type*} (u : n₁ → ℝ) (v : n₂ → ℝ) (w : n₃ → ℝ)
    (z : n₄ → ℝ) (p : ((n₁ × n₂) × n₃) × n₄) :
    vecKronecker4 u v w z p = u p.1.1.1 * v p.1.1.2 * w p.1.2 * z p.2 := by rfl

@[simp]
theorem vecKronecker_add_left {m n : Type*} (u₁ u₂ : m → ℝ) (v : n → ℝ) :
    vecKronecker (u₁ + u₂) v = vecKronecker u₁ v + vecKronecker u₂ v := by
  ext p; simp [vecKronecker, add_mul]

@[simp]
theorem vecKronecker_add_right {m n : Type*} (u : m → ℝ) (v₁ v₂ : n → ℝ) :
    vecKronecker u (v₁ + v₂) = vecKronecker u v₁ + vecKronecker u v₂ := by
  ext p; simp [vecKronecker, mul_add]

@[simp]
theorem vecKronecker_zero_left {m n : Type*} (v : n → ℝ) :
    vecKronecker (0 : m → ℝ) v = 0 := by
  ext p; simp [vecKronecker]

@[simp]
theorem vecKronecker_zero_right {m n : Type*} (u : m → ℝ) :
    vecKronecker u (0 : n → ℝ) = 0 := by
  ext p; simp [vecKronecker]

@[simp]
theorem vecKronecker_smul_left {m n : Type*} (c : ℝ) (u : m → ℝ) (v : n → ℝ) :
    vecKronecker (c • u) v = c • vecKronecker u v := by
  ext p; simp [vecKronecker, mul_assoc]

@[simp]
theorem vecKronecker_smul_right {m n : Type*} (c : ℝ) (u : m → ℝ) (v : n → ℝ) :
    vecKronecker u (c • v) = c • vecKronecker u v := by
  ext p; simp [vecKronecker, mul_left_comm]

@[simp]
theorem vecKronecker_neg_left {m n : Type*} (u : m → ℝ) (v : n → ℝ) :
    vecKronecker (-u) v = -vecKronecker u v := by
  ext p; simp [vecKronecker]

@[simp]
theorem vecKronecker_neg_right {m n : Type*} (u : m → ℝ) (v : n → ℝ) :
    vecKronecker u (-v) = -vecKronecker u v := by
  ext p; simp [vecKronecker]

@[simp]
theorem vecKronecker_sub_left {m n : Type*} (u₁ u₂ : m → ℝ) (v : n → ℝ) :
    vecKronecker (u₁ - u₂) v = vecKronecker u₁ v - vecKronecker u₂ v := by
  ext p; simp [vecKronecker, sub_mul]

@[simp]
theorem vecKronecker_sub_right {m n : Type*} (u : m → ℝ) (v₁ v₂ : n → ℝ) :
    vecKronecker u (v₁ - v₂) = vecKronecker u v₁ - vecKronecker u v₂ := by
  ext p; simp [vecKronecker, mul_sub]

/-- The Euclidean inner product of two Kronecker products factors as the product of their inner
products. -/
theorem dotProduct_vecKronecker {m n : Type*} [Fintype m] [Fintype n]
    (u₁ u₂ : m → ℝ) (v₁ v₂ : n → ℝ) :
    dotProduct (vecKronecker u₁ v₁) (vecKronecker u₂ v₂) =
      dotProduct u₁ u₂ * dotProduct v₁ v₂ := by
  simp only [dotProduct, vecKronecker_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The squared Euclidean norm of a vector Kronecker product factors as the product of the squared
Euclidean norms. -/
theorem dotProduct_vecKronecker_self {m n : Type*} [Fintype m] [Fintype n]
    (u : m → ℝ) (v : n → ℝ) :
    dotProduct (vecKronecker u v) (vecKronecker u v) =
      dotProduct u u * dotProduct v v :=
  dotProduct_vecKronecker u u v v

/-- Mixed Kronecker product `u ⊗ B` of a column vector `u : m₁ → ℝ` and a matrix
`B : Matrix m₂ n ℝ`, acting on `x : n → ℝ` by `(u ⊗ B) x = u ⊗ (B x)`. -/
def vecMatKronecker {m₁ m₂ n : Type*} (u : m₁ → ℝ) (B : Matrix m₂ n ℝ) :
    Matrix (m₁ × m₂) n ℝ :=
  Matrix.of fun p j ↦ u p.1 * B p.2 j

@[simp, grind =]
theorem vecMatKronecker_apply {m₁ m₂ n : Type*} (u : m₁ → ℝ) (B : Matrix m₂ n ℝ)
    (p : m₁ × m₂) (j : n) :
    vecMatKronecker u B p j = u p.1 * B p.2 j := by rfl

/-- Mixed Kronecker product `A ⊗ v` of a matrix `A : Matrix m₁ n ℝ` and a column vector
`v : m₂ → ℝ`, acting on `x : n → ℝ` by `(A ⊗ v) x = (A x) ⊗ v`. -/
def matVecKronecker {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (v : m₂ → ℝ) :
    Matrix (m₁ × m₂) n ℝ :=
  Matrix.of fun p j ↦ A p.1 j * v p.2

@[simp, grind =]
theorem matVecKronecker_apply {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (v : m₂ → ℝ)
    (p : m₁ × m₂) (j : n) :
    matVecKronecker A v p j = A p.1 j * v p.2 := by rfl

/-- Left-associated matrix Kronecker product `A ⊗ B` when `B : Matrix m₂ (n₂ × n₃) ℝ`, indexed
on columns by `(n₁ × n₂) × n₃` to match `vecKronecker3`. -/
def matKroneckerAssocLeft {m₁ n₁ m₂ n₂ n₃ : Type*}
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ (n₂ × n₃) ℝ) :
    Matrix (m₁ × m₂) ((n₁ × n₂) × n₃) ℝ :=
  Matrix.of fun p q ↦ A p.1 q.1.1 * B p.2 (q.1.2, q.2)

@[simp, grind =]
theorem matKroneckerAssocLeft_apply {m₁ n₁ m₂ n₂ n₃ : Type*}
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ (n₂ × n₃) ℝ)
    (p : m₁ × m₂) (q : (n₁ × n₂) × n₃) :
    matKroneckerAssocLeft A B p q = A p.1 q.1.1 * B p.2 (q.1.2, q.2) := by rfl

/-- Four-factor associated matrix Kronecker product `W₁ ⊗ W₂` for quadratic operators
`W₁ : Matrix m₁ (n₁ × n₂) ℝ` and `W₂ : Matrix m₂ (n₃ × n₄) ℝ`, indexed on columns by
`((n₁ × n₂) × n₃) × n₄` to match `vecKronecker4`. -/
def matKroneckerQuad {m₁ n₁ n₂ m₂ n₃ n₄ : Type*}
    (W₁ : Matrix m₁ (n₁ × n₂) ℝ) (W₂ : Matrix m₂ (n₃ × n₄) ℝ) :
    Matrix (m₁ × m₂) (((n₁ × n₂) × n₃) × n₄) ℝ :=
  Matrix.of fun p q ↦ W₁ p.1 q.1.1 * W₂ p.2 (q.1.2, q.2)

@[simp, grind =]
theorem matKroneckerQuad_apply {m₁ n₁ n₂ m₂ n₃ n₄ : Type*}
    (W₁ : Matrix m₁ (n₁ × n₂) ℝ) (W₂ : Matrix m₂ (n₃ × n₄) ℝ)
    (p : m₁ × m₂) (q : ((n₁ × n₂) × n₃) × n₄) :
    matKroneckerQuad W₁ W₂ p q = W₁ p.1 q.1.1 * W₂ p.2 (q.1.2, q.2) := by rfl

/-- Mixed-product rule `(X ⊗ₖ Y) (z ⊗ u) = (X z) ⊗ (Y u)` for `Matrix.kronecker` acting on
`vecKronecker`. -/
@[simp]
theorem kronecker_mulVec_vecKronecker {m₁ n₁ m₂ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (X : Matrix m₁ n₁ ℝ) (Y : Matrix m₂ n₂ ℝ) (z : n₁ → ℝ) (u : n₂ → ℝ) :
    (X ⊗ₖ Y) *ᵥ vecKronecker z u = vecKronecker (X *ᵥ z) (Y *ᵥ u) := by
  ext ⟨i₁, i₂⟩
  simp only [mulVec, dotProduct, kroneckerMap_apply, vecKronecker_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  ring

/-- Action of `u ⊗ B` on a vector `x`: `(u ⊗ B) x = u ⊗ (B x)`. -/
@[simp]
theorem vecMatKronecker_mulVec {m₁ m₂ n : Type*} [Fintype n]
    (u : m₁ → ℝ) (B : Matrix m₂ n ℝ) (x : n → ℝ) :
    vecMatKronecker u B *ᵥ x = vecKronecker u (B *ᵥ x) := by
  ext ⟨i₁, i₂⟩
  simp only [mulVec, dotProduct, vecMatKronecker_apply, vecKronecker_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Action of `A ⊗ v` on a vector `x`: `(A ⊗ v) x = (A x) ⊗ v`. -/
@[simp]
theorem matVecKronecker_mulVec {m₁ m₂ n : Type*} [Fintype n]
    (A : Matrix m₁ n ℝ) (v : m₂ → ℝ) (x : n → ℝ) :
    matVecKronecker A v *ᵥ x = vecKronecker (A *ᵥ x) v := by
  ext ⟨i₁, i₂⟩
  simp only [mulVec, dotProduct, matVecKronecker_apply, vecKronecker_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Action of `matKroneckerAssocLeft A B` on a three-fold Kronecker product `u ⊗ v ⊗ w`. -/
@[simp]
theorem matKroneckerAssocLeft_mulVec_vecKronecker3 {m₁ n₁ m₂ n₂ n₃ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃]
    (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ (n₂ × n₃) ℝ)
    (u : n₁ → ℝ) (v : n₂ → ℝ) (w : n₃ → ℝ) :
    matKroneckerAssocLeft A B *ᵥ vecKronecker3 u v w =
      vecKronecker (A *ᵥ u) (B *ᵥ vecKronecker v w) := by
  ext ⟨i₁, i₂⟩
  simp only [mulVec, dotProduct, matKroneckerAssocLeft_apply, vecKronecker3_apply,
    vecKronecker_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun j₃ _ ↦ ?_
  ring

/-- Action of `matKroneckerQuad W₁ W₂` on a four-fold Kronecker product `u ⊗ v ⊗ w ⊗ z`. -/
@[simp]
theorem matKroneckerQuad_mulVec_vecKronecker4 {m₁ n₁ n₂ m₂ n₃ n₄ : Type*}
    [Fintype n₁] [Fintype n₂] [Fintype n₃] [Fintype n₄]
    (W₁ : Matrix m₁ (n₁ × n₂) ℝ) (W₂ : Matrix m₂ (n₃ × n₄) ℝ)
    (u : n₁ → ℝ) (v : n₂ → ℝ) (w : n₃ → ℝ) (z : n₄ → ℝ) :
    matKroneckerQuad W₁ W₂ *ᵥ vecKronecker4 u v w z =
      vecKronecker (W₁ *ᵥ vecKronecker u v) (W₂ *ᵥ vecKronecker w z) := by
  ext ⟨i₁, i₂⟩
  simp only [mulVec, dotProduct, matKroneckerQuad_apply, vecKronecker4_apply,
    vecKronecker_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
    Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₄ _ ↦ ?_
  ring

/-! ### 2. Polynomial and State-Input Feature Maps -/

/-- Linear-quadratic feature map `φ(x) = [x ; x ⊗ x] : r ⊕ (r × r) → ℝ`. -/
def linQuadFeatureMap {r : Type*} (x : r → ℝ) : r ⊕ (r × r) → ℝ :=
  Sum.elim x (vecKronecker x x)

/-- Unfolded definition of `linQuadFeatureMap`. -/
theorem linQuadFeatureMap_def {r : Type*} (x : r → ℝ) :
    linQuadFeatureMap x = Sum.elim x (vecKronecker x x) := by rfl

/-- Quartic polynomial feature map
`φ(x) = [x ; x ⊗ x ; x ⊗ x ⊗ x ; x ⊗ x ⊗ x ⊗ x]`. -/
def quarticFeatureMap {r : Type*} (x : r → ℝ) :
    ((r ⊕ (r × r)) ⊕ ((r × r) × r)) ⊕ (((r × r) × r) × r) → ℝ :=
  Sum.elim (Sum.elim (linQuadFeatureMap x) (vecKronecker3 x x x)) (vecKronecker4 x x x x)

/-- Affine feature map `φ(x) = [1 ; x] : Unit ⊕ r → ℝ` used for uncentered POD ROMs of linear
full-order models. -/
def affineFeatureMap {r : Type*} (x : r → ℝ) : Unit ⊕ r → ℝ :=
  Sum.elim (fun _ ↦ 1) x

/-- Affine-quadratic feature map `φ(x) = [1 ; x ; x ⊗ x] : (Unit ⊕ r) ⊕ (r × r) → ℝ` used for
uncentered QM ROMs of linear full-order models. -/
def affineQuadFeatureMap {r : Type*} (x : r → ℝ) : (Unit ⊕ r) ⊕ (r × r) → ℝ :=
  Sum.elim (affineFeatureMap x) (vecKronecker x x)

/-- Concatenated state-input feature map `φ(q̂; u) = [φ_q(q̂) ; φ_u(u)]` for non-autonomous ROMs
with input terms. -/
def concatInputFeatureMap {r n_u n_φq n_φu : Type*}
    (φ_q : (r → ℝ) → n_φq → ℝ) (φ_u : (n_u → ℝ) → n_φu → ℝ)
    (q_hat : r → ℝ) (u : n_u → ℝ) : n_φq ⊕ n_φu → ℝ :=
  Sum.elim (φ_q q_hat) (φ_u u)

/-- Evaluating a two-block coefficient matrix `Matrix.fromCols C₁ C₂` on `linQuadFeatureMap x`
produces the linear-quadratic vector field `C₁ *ᵥ x + C₂ *ᵥ (x ⊗ x)`. -/
theorem fromCols_mulVec_linQuadFeatureMap {m r : Type*} [Fintype r]
    (C₁ : Matrix m r ℝ) (C₂ : Matrix m (r × r) ℝ) (x : r → ℝ) :
    Matrix.fromCols C₁ C₂ *ᵥ linQuadFeatureMap x =
      C₁ *ᵥ x + C₂ *ᵥ vecKronecker x x := by
  rw [linQuadFeatureMap_def, Matrix.fromCols_mulVec_sumElim]

/-- Evaluating a four-block coefficient matrix `[Â | Ĥ₂ | Ĥ₃ | Ĥ₄]` on `quarticFeatureMap q_hat`
produces the quartic ROM right-hand side. -/
theorem fromCols_mulVec_quarticFeatureMap {m r : Type*} [Fintype r]
    (A_hat : Matrix m r ℝ) (H₂_hat : Matrix m (r × r) ℝ)
    (H₃_hat : Matrix m ((r × r) × r) ℝ) (H₄_hat : Matrix m (((r × r) × r) × r) ℝ)
    (q_hat : r → ℝ) :
    Matrix.fromCols (Matrix.fromCols (Matrix.fromCols A_hat H₂_hat) H₃_hat) H₄_hat *ᵥ
        quarticFeatureMap q_hat =
      A_hat *ᵥ q_hat + H₂_hat *ᵥ vecKronecker q_hat q_hat +
        H₃_hat *ᵥ vecKronecker3 q_hat q_hat q_hat +
        H₄_hat *ᵥ vecKronecker4 q_hat q_hat q_hat q_hat := by
  rw [quarticFeatureMap, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
    fromCols_mulVec_linQuadFeatureMap]

/-- Evaluating a two-block coefficient matrix `Matrix.fromCols C_q C_u` on
`concatInputFeatureMap φ_q φ_u q_hat u` separates into the autonomous state term
`C_q *ᵥ φ_q q_hat` and the input term `C_u *ᵥ φ_u u`. -/
theorem fromCols_mulVec_concatInputFeatureMap {r n_u n_φq n_φu : Type*}
    [Fintype n_φq] [Fintype n_φu]
    (C_q : Matrix r n_φq ℝ) (C_u : Matrix r n_φu ℝ)
    (φ_q : (r → ℝ) → n_φq → ℝ) (φ_u : (n_u → ℝ) → n_φu → ℝ)
    (q_hat : r → ℝ) (u : n_u → ℝ) :
    Matrix.fromCols C_q C_u *ᵥ concatInputFeatureMap φ_q φ_u q_hat u =
      C_q *ᵥ φ_q q_hat + C_u *ᵥ φ_u u := by
  rw [concatInputFeatureMap, Matrix.fromCols_mulVec_sumElim]

/-! ### 3. 2D Compressible Euler State Structures (Section 6.3) -/

/-- Conservative state vector `(ρ, ρu, ρv, ρE)` of the 2D compressible Euler equations. -/
@[ext]
structure EulerConservativeState where
  /-- Fluid density `ρ`. -/
  ρ : ℝ
  /-- Horizontal momentum density `ρ u`. -/
  ρu : ℝ
  /-- Vertical momentum density `ρ v`. -/
  ρv : ℝ
  /-- Total energy density `ρ E`. -/
  ρE : ℝ

/-- Lifted specific-volume state vector `(u, v, p, ζ)` of the 2D compressible Euler equations,
where `ζ = 1 / ρ` is the specific volume. -/
@[ext]
structure EulerSpecificVolumeState where
  /-- Horizontal velocity `u`. -/
  u : ℝ
  /-- Vertical velocity `v`. -/
  v : ℝ
  /-- Pressure `p`. -/
  p : ℝ
  /-- Specific volume `ζ = 1 / ρ`. -/
  ζ : ℝ

end Papers.arxiv_2506_10224
