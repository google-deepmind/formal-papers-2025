module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phanindra Tallapragada, "Flow primitives
   and infinitesimal generators of Perron-Frobenius and Koopman operators", arXiv:2511.07832
   (v1), https://arxiv.org/abs/2511.07832. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.Normed

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Extended Dynamic Mode Decomposition and Adjoint Compatibility

This module formalizes under standard Lean axioms the finite-dimensional Extended Dynamic Mode
Decomposition (EDMD) formulation of the Koopman and Perron–Frobenius operators via Frobenius
least-squares minimization and Moore–Penrose pseudoinverses:

1. **Dictionary evaluation and snapshot matrices**: evaluation of finite dictionaries of scalar
   observables, state and lifted snapshot matrices, linear-combination observable expansions, and
   forward flow-map snapshot relations.
2. **Frobenius least-squares characterization via `Matrix.pinv`**: columnwise Euclidean splitting
   of the squared Frobenius norm, the Pythagorean residual decomposition for `‖B - A * X‖ ^ 2`,
   the Pythagorean minimum-norm decomposition among Frobenius least-squares minimizers, and left
   and right Frobenius least-squares predicates (`IsFrobeniusLeastSquaresLeft` and
   `IsFrobeniusLeastSquaresRight`).
3. **EDMD Koopman matrix**: definition of `edmdKoopmanMatrix ΨX ΨY = (ΨY * ΨX.pinv)ᵀ`, proof
   that it minimizes `‖ΨY - Kᵀ * ΨX‖ ^ 2`, and proof that it is the unique minimum-norm
   Frobenius least-squares minimizer.
4. **Adjoint compatibility and EDMD Perron–Frobenius matrix**: the unconditional Moore–Penrose
   identity `A.pinv * A * Aᵀ = Aᵀ` yielding `(edmdKoopmanMatrix ΨX ΨY)ᵀ * (ΨX * ΨXᵀ) = ΨY * ΨXᵀ`,
   the bilinear snapshot symmetry equation, definition and unique minimum-norm optimality of
   `edmdPFMatrix ΨX ΨY = (ΨX * ΨXᵀ).pinv * (ΨY * ΨXᵀ)`, exact Gram-adjoint specialization when
   `ΨX * ΨXᵀ` is invertible, the continuous $L^2$ adjoint bridge via
   `MeasureTheory.koopmanL2CLM`, and an overdetermined `Fin 2` / `Fin 3` EDMD witness.

## Main declarations

- `dictEval`, `snapshotMatrix`, `dictSnapshotMatrix`, `dictExpansion`,
  `dictSnapshotMatrix_flow_apply`: EDMD dictionary, snapshot matrices, and observable lifting.
- `frobenius_norm_sq_eq_sum_cols`, `frobenius_norm_toEuclideanLin_sub_sq_eq_pinv`,
  `frobenius_norm_sq_eq_norm_pinv_mul_sq_add_norm_sub_sq`, `IsFrobeniusLeastSquaresLeft`,
  `IsFrobeniusLeastSquaresRight`: Frobenius least-squares variational and minimum-norm theory.
- `edmdKoopmanMatrix`, `isFrobeniusLeastSquaresLeft_edmdKoopmanMatrix`,
  `existsUnique_edmdKoopmanMatrix_minNorm`: optimal minimum-norm EDMD Koopman matrix.
- `pinv_mul_self_mul_transpose`, `edmdKoopmanMatrix_transpose_mul_gram`,
  `transpose_mul_gram_eq_gram_mul_of_bilinear`,
  `transpose_mul_gram_eq_gram_mul_of_snapshot_bilinear`, `edmdPFMatrix`,
  `isFrobeniusLeastSquaresRight_edmdPFMatrix`, `existsUnique_edmdPFMatrix_minNorm`,
  `gram_mul_edmdPFMatrix_eq_of_isUnit`, `edmdPFMatrix_eq_inv_mul_of_isUnit`: Perron–Frobenius
  EDMD matrix and finite-dimensional adjoint compatibility.
- `adjoint_koopmanL2CLM_eq`, `inner_koopmanL2CLM_integral_eq`: $L^2$ adjoint bridge.
- `edmd_fin_two_three_witness`: explicit overdetermined nonlinear EDMD witness.

## Source correspondence

Corresponds to Section 4 (Examples: EDMD review), lines 444–513, of
`PFK_tallapragada_srep.tex` (`arXiv:2511.07832v1`):

- Lines 446–456 (including Eq. `\eqref{eq:Kapproxdef}`): `dictEval`, `dictExpansion`,
  `vecMul_transpose_mul_dictSnapshotMatrix`.
- Lines 458–470: `snapshotMatrix`, `dictSnapshotMatrix`, `dictSnapshotMatrix_flow_apply`.
- Lines 474 and 478: `IsFrobeniusLeastSquaresLeft`, `edmdKoopmanMatrix`,
  `isFrobeniusLeastSquaresLeft_edmdKoopmanMatrix`, `existsUnique_edmdKoopmanMatrix_minNorm`,
  `edmdKoopmanMatrix_transpose_eq_of_isUnit`, `edmdKoopmanMatrix_eq_of_isUnit`.
- Eq. `\eqref{eq:adjoint}` (line 484): `adjoint_koopmanL2CLM_eq`, `inner_koopmanL2CLM_integral_eq`.
- Lines 494–503: `pinv_mul_self_mul_transpose`, `edmdKoopmanMatrix_transpose_mul_gram`,
  `sum_snapshot_bilinear_left`, `sum_snapshot_bilinear_right`,
  `transpose_mul_gram_eq_gram_mul_of_bilinear`,
  `transpose_mul_gram_eq_gram_mul_of_snapshot_bilinear`.
- Lines 507 and 511: `IsFrobeniusLeastSquaresRight`, `edmdPFMatrix`,
  `isFrobeniusLeastSquaresRight_edmdPFMatrix`, `existsUnique_edmdPFMatrix_minNorm`,
  `gram_mul_edmdPFMatrix_eq_of_isUnit`, `edmdPFMatrix_eq_inv_mul_of_isUnit`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder InnerProductSpace

namespace Papers.arxiv_2511_07832

/-! ### 1. EDMD Dictionary and Snapshot Matrices -/

section DictionaryAndSnapshots

/-- Evaluates a finite dictionary `ψ : Fin k → X → ℝ` of scalar observables at a state `x : X` as
a vector in `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def dictEval {X : Type*} {k : ℕ} (ψ : Fin k → X → ℝ) (x : X) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ ψ i x

/-- Definitional unfolding of `dictEval`. -/
lemma dictEval_def {X : Type*} {k : ℕ} (ψ : Fin k → X → ℝ) (x : X) :
    dictEval ψ x = WithLp.toLp 2 fun i ↦ ψ i x :=
  rfl

/-- Coordinatewise evaluation of `dictEval`: the `i`-th entry of `dictEval ψ x` is `ψ i x`. -/
@[simp, grind =]
lemma dictEval_apply {X : Type*} {k : ℕ} (ψ : Fin k → X → ℝ) (x : X) (i : Fin k) :
    dictEval ψ x i = ψ i x :=
  rfl

/-- Assembles `m` state vectors `xs : Fin m → EuclideanSpace ℝ (Fin n)` as columns of an `n × m`
snapshot matrix. -/
def snapshotMatrix {n m : ℕ} (xs : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ xs j i

/-- Definitional unfolding of `snapshotMatrix`. -/
lemma snapshotMatrix_def {n m : ℕ} (xs : Fin m → EuclideanSpace ℝ (Fin n)) :
    snapshotMatrix xs = Matrix.of fun i j ↦ xs j i :=
  rfl

/-- Entrywise evaluation of `snapshotMatrix`. -/
@[simp, grind =]
lemma snapshotMatrix_apply {n m : ℕ} (xs : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin m) :
    snapshotMatrix xs i j = xs j i :=
  rfl

/-- Lifts `m` state snapshots `xs : Fin m → EuclideanSpace ℝ (Fin n)` through a dictionary
`Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` to form the `k × m` dictionary snapshot
matrix whose `j`-th column is `Ψ (xs j)`. -/
def dictSnapshotMatrix {n k m : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xs : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin k) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Ψ (xs j) i

/-- Definitional unfolding of `dictSnapshotMatrix`. -/
lemma dictSnapshotMatrix_def {n k m : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xs : Fin m → EuclideanSpace ℝ (Fin n)) :
    dictSnapshotMatrix Ψ xs = Matrix.of fun i j ↦ Ψ (xs j) i :=
  rfl

/-- Entrywise evaluation of `dictSnapshotMatrix`. -/
@[simp, grind =]
lemma dictSnapshotMatrix_apply {n k m : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xs : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin k) (j : Fin m) :
    dictSnapshotMatrix Ψ xs i j = Ψ (xs j) i :=
  rfl

/-- The state snapshot matrix coincides with the dictionary snapshot matrix for `id`. -/
lemma snapshotMatrix_eq_dictSnapshotMatrix_id {n m : ℕ}
    (xs : Fin m → EuclideanSpace ℝ (Fin n)) :
    snapshotMatrix xs = dictSnapshotMatrix id xs :=
  rfl

/-- Evaluates the linear-combination observable `c ⬝ᵥ (Ψ x).ofLp` with coefficient vector
`c : Fin k → ℝ` at state `x`. -/
def dictExpansion {X : Type*} {k : ℕ} (c : Fin k → ℝ)
    (Ψ : X → EuclideanSpace ℝ (Fin k)) (x : X) : ℝ :=
  c ⬝ᵥ (Ψ x).ofLp

/-- Definitional unfolding of `dictExpansion`. -/
lemma dictExpansion_def {X : Type*} {k : ℕ} (c : Fin k → ℝ)
    (Ψ : X → EuclideanSpace ℝ (Fin k)) (x : X) :
    dictExpansion c Ψ x = c ⬝ᵥ (Ψ x).ofLp :=
  rfl

/-- Simplification form of `dictExpansion` as a dot product. -/
@[simp, grind =]
lemma dictExpansion_apply {X : Type*} {k : ℕ} (c : Fin k → ℝ)
    (Ψ : X → EuclideanSpace ℝ (Fin k)) (x : X) :
    dictExpansion c Ψ x = c ⬝ᵥ (Ψ x).ofLp :=
  rfl

/-- Sum representation of `dictExpansion`. -/
lemma dictExpansion_eq_sum {X : Type*} {k : ℕ} (c : Fin k → ℝ)
    (Ψ : X → EuclideanSpace ℝ (Fin k)) (x : X) :
    dictExpansion c Ψ x = ∑ i : Fin k, c i * Ψ x i :=
  rfl

/-- Evaluation of `dictExpansion` on a coordinate dictionary `dictEval ψ`. -/
lemma dictExpansion_dictEval {X : Type*} {k : ℕ} (c : Fin k → ℝ)
    (ψ : Fin k → X → ℝ) (x : X) :
    dictExpansion c (dictEval ψ) x = ∑ i : Fin k, c i * ψ i x :=
  rfl

/-- Forward snapshot dictionary relation: if `ys j = Φ t (xs j)` for a flow `Φ`, then the `(i, j)`
entry of `dictSnapshotMatrix Ψ ys` equals `(fun x ↦ Ψ (Φ t x) i) (xs j)`. -/
theorem dictSnapshotMatrix_flow_apply {n k m : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xs ys : Fin m → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hys : ∀ j, ys j = Φ t (xs j)) (i : Fin k) (j : Fin m) :
    dictSnapshotMatrix Ψ ys i j = (fun x ↦ Ψ (Φ t x) i) (xs j) := by
  rw [dictSnapshotMatrix_apply, hys j]

/-- Matrix form of the forward snapshot dictionary relation under `ys j = Φ t (xs j)`. -/
theorem dictSnapshotMatrix_flow {n k m : ℕ}
    (Φ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xs ys : Fin m → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hys : ∀ j, ys j = Φ t (xs j)) :
    dictSnapshotMatrix Ψ ys = dictSnapshotMatrix (fun x ↦ Ψ (Φ t x)) xs := by
  ext i j
  exact dictSnapshotMatrix_flow_apply Φ Ψ xs ys t hys i j

/-- Acting on the dictionary snapshot matrix on the left by `Kᵀ` evaluates the Koopman-propagated
linear-combination observable `dictExpansion (K *ᵥ c) Ψ (xs j)` at each snapshot `xs j`. -/
theorem vecMul_transpose_mul_dictSnapshotMatrix {n k m : ℕ}
    (Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (xs : Fin m → EuclideanSpace ℝ (Fin n))
    (K : Matrix (Fin k) (Fin k) ℝ) (c : Fin k → ℝ) (j : Fin m) :
    (c ᵥ* (Kᵀ * dictSnapshotMatrix Ψ xs)) j = dictExpansion (K *ᵥ c) Ψ (xs j) := by
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_transpose]
  rfl

end DictionaryAndSnapshots

/-! ### 2. Frobenius Least-Squares Characterization via `Matrix.pinv` -/

section FrobeniusLeastSquares

/-- **Columnwise Frobenius norm identity**: the squared Frobenius norm of `M : Matrix m n ℝ`
equals the sum of the squared Euclidean norms of its columns. -/
theorem frobenius_norm_sq_eq_sum_cols {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i ↦ M i j)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

private lemma toEuclideanLin_col_eq {m n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (X : Matrix n p ℝ) (j : p) :
    A.toEuclideanLin (WithLp.toLp 2 fun l ↦ X l j) = WithLp.toLp 2 fun i ↦ (A * X) i j := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- **Pythagorean Frobenius residual splitting**: for any `A : Matrix m n ℝ`, `B : Matrix m p ℝ`,
and `X : Matrix n p ℝ`, `‖B - A * X‖ ^ 2 = ‖A * (X - A.pinv * B)‖ ^ 2 + ‖B - A * (A.pinv * B)‖ ^ 2`.
-/
theorem frobenius_norm_toEuclideanLin_sub_sq_eq_pinv {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (X : Matrix n p ℝ) :
    ‖B - A * X‖ ^ 2 = ‖A * (X - A.pinv * B)‖ ^ 2 + ‖B - A * (A.pinv * B)‖ ^ 2 := by
  classical
  rw [frobenius_norm_sq_eq_sum_cols, frobenius_norm_sq_eq_sum_cols,
    frobenius_norm_sq_eq_sum_cols, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let b : EuclideanSpace ℝ m := WithLp.toLp 2 fun i ↦ B i j
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun l ↦ X l j
  have hL : WithLp.toLp 2 (fun i ↦ (B - A * X) i j) = -(A.toEuclideanLin x - b) := by
    ext i
    simp [b, x, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have h1 : WithLp.toLp 2 (fun i ↦ (A * (X - A.pinv * B)) i j) =
      A.toEuclideanLin (x - A.pinv.toEuclideanLin b) := by
    rw [← toEuclideanLin_col_eq]
    congr 1
  have h2 : WithLp.toLp 2 (fun i ↦ (B - A * (A.pinv * B)) i j) =
      ((1 : Matrix m m ℝ) - A * A.pinv).toEuclideanLin b := by
    ext i
    simp only [PiLp.toLp_apply, Matrix.sub_apply, Matrix.toLpLin_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec, b]
    rw [← Matrix.mul_assoc]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hL, norm_neg, h1, h2]
  exact Matrix.norm_toEuclideanLin_sub_sq_eq_pinv A b x

/-- A square matrix `K : Matrix k k ℝ` is a *left Frobenius least-squares minimizer* for
`A, B : Matrix k m ℝ` if it minimizes `‖B - Lᵀ * A‖ ^ 2` over all `L : Matrix k k ℝ`. -/
def IsFrobeniusLeastSquaresLeft {k m : Type*} [Fintype k] [Fintype m]
    (A : Matrix k m ℝ) (B : Matrix k m ℝ) (K : Matrix k k ℝ) : Prop :=
  ∀ L : Matrix k k ℝ, ‖B - Kᵀ * A‖ ^ 2 ≤ ‖B - Lᵀ * A‖ ^ 2

/-- Definitional unfolding of `IsFrobeniusLeastSquaresLeft`. -/
lemma isFrobeniusLeastSquaresLeft_def {k m : Type*} [Fintype k] [Fintype m]
    (A : Matrix k m ℝ) (B : Matrix k m ℝ) (K : Matrix k k ℝ) :
    IsFrobeniusLeastSquaresLeft A B K ↔ ∀ L : Matrix k k ℝ, ‖B - Kᵀ * A‖ ^ 2 ≤ ‖B - Lᵀ * A‖ ^ 2 :=
  Iff.rfl

/-- Simplification characterization of `IsFrobeniusLeastSquaresLeft`. -/
@[simp, grind =]
lemma isFrobeniusLeastSquaresLeft_iff {k m : Type*} [Fintype k] [Fintype m]
    {A : Matrix k m ℝ} {B : Matrix k m ℝ} {K : Matrix k k ℝ} :
    IsFrobeniusLeastSquaresLeft A B K ↔ ∀ L : Matrix k k ℝ, ‖B - Kᵀ * A‖ ^ 2 ≤ ‖B - Lᵀ * A‖ ^ 2 :=
  Iff.rfl

/-- A matrix `P : Matrix n p ℝ` is a *right Frobenius least-squares minimizer* for
`A : Matrix m n ℝ` and `B : Matrix m p ℝ` if it minimizes `‖B - A * Q‖ ^ 2` over all
`Q : Matrix n p ℝ`. -/
def IsFrobeniusLeastSquaresRight {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (P : Matrix n p ℝ) : Prop :=
  ∀ Q : Matrix n p ℝ, ‖B - A * P‖ ^ 2 ≤ ‖B - A * Q‖ ^ 2

/-- Definitional unfolding of `IsFrobeniusLeastSquaresRight`. -/
lemma isFrobeniusLeastSquaresRight_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) (P : Matrix n p ℝ) :
    IsFrobeniusLeastSquaresRight A B P ↔ ∀ Q : Matrix n p ℝ, ‖B - A * P‖ ^ 2 ≤ ‖B - A * Q‖ ^ 2 :=
  Iff.rfl

/-- Simplification characterization of `IsFrobeniusLeastSquaresRight`. -/
@[simp, grind =]
lemma isFrobeniusLeastSquaresRight_iff {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix m p ℝ} {P : Matrix n p ℝ} :
    IsFrobeniusLeastSquaresRight A B P ↔ ∀ Q : Matrix n p ℝ, ‖B - A * P‖ ^ 2 ≤ ‖B - A * Q‖ ^ 2 :=
  Iff.rfl

/-- `A.pinv * B` is a right Frobenius least-squares minimizer for `(A, B)`. -/
theorem isFrobeniusLeastSquaresRight_pinv {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) :
    IsFrobeniusLeastSquaresRight A B (A.pinv * B) := fun Q ↦ by
  rw [frobenius_norm_toEuclideanLin_sub_sq_eq_pinv A B Q]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- A matrix `X` is a right Frobenius least-squares minimizer for `(A, B)` if and only if
`A * X = A * (A.pinv * B)`. -/
theorem isFrobeniusLeastSquaresRight_iff_mul_eq {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix m p ℝ} {X : Matrix n p ℝ} :
    IsFrobeniusLeastSquaresRight A B X ↔ A * X = A * (A.pinv * B) := by
  refine ⟨fun hX ↦ ?_, fun hX Q ↦ ?_⟩
  · have hle := hX (A.pinv * B)
    rw [frobenius_norm_toEuclideanLin_sub_sq_eq_pinv A B X] at hle
    have hzero : ‖A * (X - A.pinv * B)‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    exact sub_eq_zero.mp (by simpa [Matrix.mul_sub] using norm_eq_zero.mp hzero)
  · rw [hX]
    exact isFrobeniusLeastSquaresRight_pinv A B Q

/-- **Pythagorean minimum-norm decomposition for Frobenius least squares**: whenever `X` minimizes
`‖B - A * X‖ ^ 2`, `‖X‖ ^ 2 = ‖A.pinv * B‖ ^ 2 + ‖X - A.pinv * B‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_norm_pinv_mul_sq_add_norm_sub_sq {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix m p ℝ} {X : Matrix n p ℝ}
    (hX : IsFrobeniusLeastSquaresRight A B X) :
    ‖X‖ ^ 2 = ‖A.pinv * B‖ ^ 2 + ‖X - A.pinv * B‖ ^ 2 := by
  classical
  have hmul : A * X = A * (A.pinv * B) := isFrobeniusLeastSquaresRight_iff_mul_eq.mp hX
  rw [frobenius_norm_sq_eq_sum_cols, frobenius_norm_sq_eq_sum_cols,
    frobenius_norm_sq_eq_sum_cols, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let b : EuclideanSpace ℝ m := WithLp.toLp 2 fun i ↦ B i j
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 fun l ↦ X l j
  have hcol : A.toEuclideanLin x = (A * A.pinv).toEuclideanLin b := by
    rw [toEuclideanLin_col_eq, hmul, ← Matrix.mul_assoc, ← toEuclideanLin_col_eq (A * A.pinv) B j]
  have hsol : A.IsLeastSquaresSol b x := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mpr hcol
  have hpyth := Matrix.norm_sq_eq_norm_pinv_sq_add_norm_sub_sq hsol
  have hp : WithLp.toLp 2 (fun l ↦ (A.pinv * B) l j) = A.pinv.toEuclideanLin b :=
    (toEuclideanLin_col_eq A.pinv B j).symm
  have hd : WithLp.toLp 2 (fun l ↦ (X - A.pinv * B) l j) = x - A.pinv.toEuclideanLin b := by
    rw [← hp]
    ext l
    simp [x]
  rw [hp, hd]
  exact hpyth

/-- Every right Frobenius least-squares minimizer `X` satisfies `‖A.pinv * B‖ ≤ ‖X‖`. -/
theorem norm_pinv_mul_le_of_isFrobeniusLeastSquaresRight {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix m p ℝ} {X : Matrix n p ℝ}
    (hX : IsFrobeniusLeastSquaresRight A B X) :
    ‖A.pinv * B‖ ≤ ‖X‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_norm_pinv_mul_sq_add_norm_sub_sq hX]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Among right Frobenius least-squares minimizers, equality `‖X‖ = ‖A.pinv * B‖` holds if and
only if `X = A.pinv * B`. -/
theorem norm_eq_norm_pinv_mul_iff_of_isFrobeniusLeastSquaresRight {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix m p ℝ} {X : Matrix n p ℝ}
    (hX : IsFrobeniusLeastSquaresRight A B X) :
    ‖X‖ = ‖A.pinv * B‖ ↔ X = A.pinv * B := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ congrArg norm h⟩
  have hsq := frobenius_norm_sq_eq_norm_pinv_mul_sq_add_norm_sub_sq hX
  rw [hnorm] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- `A.pinv * B` is the unique right Frobenius least-squares minimizer of minimal Frobenius norm.
-/
theorem existsUnique_isFrobeniusLeastSquaresRight_minNorm {m n p : Type*}
    [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix m p ℝ) :
    ∃! P : Matrix n p ℝ,
      IsFrobeniusLeastSquaresRight A B P ∧
        ∀ Q : Matrix n p ℝ, IsFrobeniusLeastSquaresRight A B Q → ‖P‖ ≤ ‖Q‖ := by
  refine ⟨A.pinv * B,
    ⟨isFrobeniusLeastSquaresRight_pinv A B,
      fun Q hQ ↦ norm_pinv_mul_le_of_isFrobeniusLeastSquaresRight hQ⟩, ?_⟩
  rintro P ⟨hP, hmin⟩
  exact (norm_eq_norm_pinv_mul_iff_of_isFrobeniusLeastSquaresRight hP).mp
    (le_antisymm (hmin _ (isFrobeniusLeastSquaresRight_pinv A B))
      (norm_pinv_mul_le_of_isFrobeniusLeastSquaresRight hP))

/-- Left Frobenius least-squares minimization reduces to right Frobenius least-squares minimization
via transposition. -/
theorem isFrobeniusLeastSquaresLeft_iff_right_transpose {k m : Type*} [Fintype k] [Fintype m]
    {A : Matrix k m ℝ} {B : Matrix k m ℝ} {K : Matrix k k ℝ} :
    IsFrobeniusLeastSquaresLeft A B K ↔ IsFrobeniusLeastSquaresRight Aᵀ Bᵀ K := by
  simp only [isFrobeniusLeastSquaresLeft_iff, isFrobeniusLeastSquaresRight_iff]
  refine forall_congr' fun L ↦ ?_
  have hK : ‖B - Kᵀ * A‖ = ‖Bᵀ - Aᵀ * K‖ := by
    rw [← Matrix.frobenius_norm_transpose (B - Kᵀ * A), Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hL : ‖B - Lᵀ * A‖ = ‖Bᵀ - Aᵀ * L‖ := by
    rw [← Matrix.frobenius_norm_transpose (B - Lᵀ * A), Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hK, hL]

end FrobeniusLeastSquares

/-! ### 3. EDMD Koopman Matrix Solution -/

section EDMDKoopman

/-- The **EDMD Koopman matrix** `(ΨY * ΨX.pinv)ᵀ` minimizing `‖ΨY - Kᵀ * ΨX‖ ^ 2` with minimal
Frobenius norm. -/
noncomputable def edmdKoopmanMatrix {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) : Matrix k k ℝ :=
  (ΨY * ΨX.pinv)ᵀ

/-- Definitional unfolding of `edmdKoopmanMatrix`. -/
lemma edmdKoopmanMatrix_def {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    edmdKoopmanMatrix ΨX ΨY = (ΨY * ΨX.pinv)ᵀ :=
  rfl

/-- Transpose identity `(edmdKoopmanMatrix ΨX ΨY)ᵀ = ΨY * ΨX.pinv`. -/
@[simp, grind =]
lemma edmdKoopmanMatrix_transpose {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    (edmdKoopmanMatrix ΨX ΨY)ᵀ = ΨY * ΨX.pinv :=
  Matrix.transpose_transpose _

private lemma pinv_transpose_mul_transpose {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    ΨXᵀ.pinv * ΨYᵀ = edmdKoopmanMatrix ΨX ΨY := by
  have hpinv : ΨXᵀ.pinv = ΨX.pinvᵀ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.pinv_conjTranspose ΨX
  rw [hpinv, ← Matrix.transpose_mul, edmdKoopmanMatrix_def]

/-- **Frobenius least-squares optimality of `edmdKoopmanMatrix`**: `edmdKoopmanMatrix ΨX ΨY`
minimizes `‖ΨY - Kᵀ * ΨX‖ ^ 2` over all `K : Matrix k k ℝ`. -/
theorem isFrobeniusLeastSquaresLeft_edmdKoopmanMatrix {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    IsFrobeniusLeastSquaresLeft ΨX ΨY (edmdKoopmanMatrix ΨX ΨY) := by
  rw [isFrobeniusLeastSquaresLeft_iff_right_transpose, ← pinv_transpose_mul_transpose ΨX ΨY]
  exact isFrobeniusLeastSquaresRight_pinv ΨXᵀ ΨYᵀ

/-- Every left Frobenius least-squares minimizer `L` satisfies
`‖edmdKoopmanMatrix ΨX ΨY‖ ≤ ‖L‖`. -/
theorem norm_edmdKoopmanMatrix_le {k m : Type*} [Fintype k] [Fintype m]
    {ΨX ΨY : Matrix k m ℝ} {L : Matrix k k ℝ}
    (hL : IsFrobeniusLeastSquaresLeft ΨX ΨY L) :
    ‖edmdKoopmanMatrix ΨX ΨY‖ ≤ ‖L‖ := by
  rw [← pinv_transpose_mul_transpose ΨX ΨY]
  exact norm_pinv_mul_le_of_isFrobeniusLeastSquaresRight
    (isFrobeniusLeastSquaresLeft_iff_right_transpose.mp hL)

/-- If `K` is a left Frobenius least-squares minimizer for `(ΨX, ΨY)` of minimal Frobenius norm,
then `K = edmdKoopmanMatrix ΨX ΨY`. -/
theorem eq_edmdKoopmanMatrix_of_isFrobeniusLeastSquaresLeft_minNorm {k m : Type*}
    [Fintype k] [Fintype m] {ΨX ΨY : Matrix k m ℝ} {K : Matrix k k ℝ}
    (hK : IsFrobeniusLeastSquaresLeft ΨX ΨY K)
    (hmin : ∀ L : Matrix k k ℝ, IsFrobeniusLeastSquaresLeft ΨX ΨY L → ‖K‖ ≤ ‖L‖) :
    K = edmdKoopmanMatrix ΨX ΨY := by
  rw [← pinv_transpose_mul_transpose ΨX ΨY]
  refine (norm_eq_norm_pinv_mul_iff_of_isFrobeniusLeastSquaresRight
    (isFrobeniusLeastSquaresLeft_iff_right_transpose.mp hK)).mp (le_antisymm ?_ ?_)
  · have hopt := hmin _ (isFrobeniusLeastSquaresLeft_edmdKoopmanMatrix ΨX ΨY)
    rwa [← pinv_transpose_mul_transpose ΨX ΨY] at hopt
  · have hle := norm_edmdKoopmanMatrix_le hK
    rwa [← pinv_transpose_mul_transpose ΨX ΨY] at hle

/-- **Unique minimum-norm characterization of `edmdKoopmanMatrix`**: there is a unique
`K : Matrix k k ℝ` minimizing `‖ΨY - Lᵀ * ΨX‖ ^ 2` with minimal Frobenius norm, namely
`edmdKoopmanMatrix ΨX ΨY`. -/
theorem existsUnique_edmdKoopmanMatrix_minNorm {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    ∃! K : Matrix k k ℝ,
      IsFrobeniusLeastSquaresLeft ΨX ΨY K ∧
        ∀ L : Matrix k k ℝ, IsFrobeniusLeastSquaresLeft ΨX ΨY L → ‖K‖ ≤ ‖L‖ :=
  ⟨edmdKoopmanMatrix ΨX ΨY,
    ⟨isFrobeniusLeastSquaresLeft_edmdKoopmanMatrix ΨX ΨY, fun _ hL ↦ norm_edmdKoopmanMatrix_le hL⟩,
    fun _ ⟨hK, hmin⟩ ↦ eq_edmdKoopmanMatrix_of_isFrobeniusLeastSquaresLeft_minNorm hK hmin⟩

end EDMDKoopman

/-! ### 4. Adjoint Compatibility and EDMD Perron–Frobenius Matrix -/

section AdjointAndPF

/-- **Unconditional Moore–Penrose transpose identity**: for every real matrix `A : Matrix k m ℝ`,
`A.pinv * A * Aᵀ = Aᵀ`. -/
theorem pinv_mul_self_mul_transpose {k m : Type*} [Fintype k] [Fintype m]
    (A : Matrix k m ℝ) :
    A.pinv * A * Aᵀ = Aᵀ := by
  have hH : (A.pinv * A).IsHermitian := Matrix.isHermitian_pinv_mul A
  have hT : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  calc A.pinv * A * Aᵀ
      = (A.pinv * A)ᵀ * Aᵀ := by rw [hT]
    _ = (A * (A.pinv * A))ᵀ := by rw [← Matrix.transpose_mul]
    _ = (A * A.pinv * A)ᵀ := by rw [Matrix.mul_assoc]
    _ = Aᵀ := by rw [Matrix.mul_pinv_mul_self]

/-- **Unconditional Gram-matrix action of the EDMD Koopman operator**:
`(edmdKoopmanMatrix ΨX ΨY)ᵀ * (ΨX * ΨXᵀ) = ΨY * ΨXᵀ`. -/
theorem edmdKoopmanMatrix_transpose_mul_gram {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    (edmdKoopmanMatrix ΨX ΨY)ᵀ * (ΨX * ΨXᵀ) = ΨY * ΨXᵀ := by
  rw [edmdKoopmanMatrix_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc ΨX.pinv ΨX ΨXᵀ,
    pinv_mul_self_mul_transpose]

/-- Bilinear symmetry of `Kᵀ * (ΨX * ΨXᵀ)` and `(ΨX * ΨXᵀ) * P` on all coefficient vectors
`c, b : k → ℝ` implies the matrix equation `Kᵀ * (ΨX * ΨXᵀ) = (ΨX * ΨXᵀ) * P`. -/
theorem transpose_mul_gram_eq_gram_mul_of_bilinear {k m : Type*} [Fintype k] [Fintype m]
    {ΨX : Matrix k m ℝ} {K P : Matrix k k ℝ}
    (h : ∀ c b : k → ℝ,
      c ⬝ᵥ ((Kᵀ * (ΨX * ΨXᵀ)) *ᵥ b) = c ⬝ᵥ (((ΨX * ΨXᵀ) * P) *ᵥ b)) :
    Kᵀ * (ΨX * ΨXᵀ) = (ΨX * ΨXᵀ) * P := by
  classical
  ext i l
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h (Pi.single i 1) (Pi.single l 1)

private lemma sum_snapshot_dotProduct {k m : Type*} [Fintype k] [Fintype m]
    (ΨX : Matrix k m ℝ) (u b : k → ℝ) :
    ∑ j : m, (u ⬝ᵥ fun i ↦ ΨX i j) * ((fun i ↦ ΨX i j) ⬝ᵥ b) =
      u ⬝ᵥ ((ΨX * ΨXᵀ) *ᵥ b) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ j : m, (∑ i : k, u i * ΨX i j) * (∑ l : k, ΨX l j * b l)
      = ∑ j : m, ∑ i : k, ∑ l : k, u i * (ΨX i j * ΨX l j * b l) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          ring
    _ = ∑ i : k, u i * (∑ l : k, (∑ j : m, ΨX i j * ΨX l j) * b l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- Summing the per-snapshot left bilinear pairing over all `j : m` recovers
`c ⬝ᵥ ((Kᵀ * (ΨX * ΨXᵀ)) *ᵥ b)`. -/
theorem sum_snapshot_bilinear_left {k m : Type*} [Fintype k] [Fintype m]
    (ΨX : Matrix k m ℝ) (K : Matrix k k ℝ) (c b : k → ℝ) :
    ∑ j : m, (c ⬝ᵥ (Kᵀ *ᵥ fun i ↦ ΨX i j)) * ((fun i ↦ ΨX i j) ⬝ᵥ b) =
      c ⬝ᵥ ((Kᵀ * (ΨX * ΨXᵀ)) *ᵥ b) := by
  have h1 : ∀ j : m, c ⬝ᵥ (Kᵀ *ᵥ fun i ↦ ΨX i j) = (K *ᵥ c) ⬝ᵥ fun i ↦ ΨX i j := by
    intro j
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h2 : c ⬝ᵥ ((Kᵀ * (ΨX * ΨXᵀ)) *ᵥ b) = (K *ᵥ c) ⬝ᵥ ((ΨX * ΨXᵀ) *ᵥ b) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp_rw [h1]
  rw [h2]
  exact sum_snapshot_dotProduct ΨX (K *ᵥ c) b

/-- Summing the per-snapshot right bilinear pairing over all `j : m` recovers
`c ⬝ᵥ (((ΨX * ΨXᵀ) * P) *ᵥ b)`. -/
theorem sum_snapshot_bilinear_right {k m : Type*} [Fintype k] [Fintype m]
    (ΨX : Matrix k m ℝ) (P : Matrix k k ℝ) (c b : k → ℝ) :
    ∑ j : m, (c ⬝ᵥ fun i ↦ ΨX i j) * ((fun i ↦ ΨX i j) ⬝ᵥ (P *ᵥ b)) =
      c ⬝ᵥ (((ΨX * ΨXᵀ) * P) *ᵥ b) := by
  rw [← Matrix.mulVec_mulVec]
  exact sum_snapshot_dotProduct ΨX c (P *ᵥ b)

/-- If the summed snapshot bilinear identity holds for all `c, b : k → ℝ`, then
`Kᵀ * (ΨX * ΨXᵀ) = (ΨX * ΨXᵀ) * P`. -/
theorem transpose_mul_gram_eq_gram_mul_of_snapshot_bilinear {k m : Type*} [Fintype k] [Fintype m]
    {ΨX : Matrix k m ℝ} {K P : Matrix k k ℝ}
    (h : ∀ c b : k → ℝ,
      ∑ j : m, (c ⬝ᵥ (Kᵀ *ᵥ fun i ↦ ΨX i j)) * ((fun i ↦ ΨX i j) ⬝ᵥ b) =
        ∑ j : m, (c ⬝ᵥ fun i ↦ ΨX i j) * ((fun i ↦ ΨX i j) ⬝ᵥ (P *ᵥ b))) :
    Kᵀ * (ΨX * ΨXᵀ) = (ΨX * ΨXᵀ) * P := by
  refine transpose_mul_gram_eq_gram_mul_of_bilinear fun c b ↦ ?_
  rw [← sum_snapshot_bilinear_left ΨX K c b, ← sum_snapshot_bilinear_right ΨX P c b]
  exact h c b

/-- Pointwise snapshot-by-snapshot bilinear symmetry implies `Kᵀ * (ΨX * ΨXᵀ) = (ΨX * ΨXᵀ) * P`.
-/
theorem transpose_mul_gram_eq_gram_mul_of_forall_snapshot {k m : Type*} [Fintype k] [Fintype m]
    {ΨX : Matrix k m ℝ} {K P : Matrix k k ℝ}
    (h : ∀ (c b : k → ℝ) (j : m),
      (c ⬝ᵥ (Kᵀ *ᵥ fun i ↦ ΨX i j)) * ((fun i ↦ ΨX i j) ⬝ᵥ b) =
        (c ⬝ᵥ fun i ↦ ΨX i j) * ((fun i ↦ ΨX i j) ⬝ᵥ (P *ᵥ b))) :
    Kᵀ * (ΨX * ΨXᵀ) = (ΨX * ΨXᵀ) * P :=
  transpose_mul_gram_eq_gram_mul_of_snapshot_bilinear fun c b ↦
    Finset.sum_congr rfl fun j _ ↦ h c b j

/-- The **EDMD Perron–Frobenius matrix** `(ΨX * ΨXᵀ).pinv * (ΨY * ΨXᵀ)` minimizing
`‖ΨY * ΨXᵀ - (ΨX * ΨXᵀ) * P‖ ^ 2` with minimal Frobenius norm. -/
noncomputable def edmdPFMatrix {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) : Matrix k k ℝ :=
  (ΨX * ΨXᵀ).pinv * (ΨY * ΨXᵀ)

/-- Definitional unfolding of `edmdPFMatrix`. -/
lemma edmdPFMatrix_def {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    edmdPFMatrix ΨX ΨY = (ΨX * ΨXᵀ).pinv * (ΨY * ΨXᵀ) :=
  rfl

/-- **Frobenius least-squares optimality of `edmdPFMatrix`**: `edmdPFMatrix ΨX ΨY` minimizes
`‖ΨY * ΨXᵀ - (ΨX * ΨXᵀ) * P‖ ^ 2` over all `P : Matrix k k ℝ`. -/
theorem isFrobeniusLeastSquaresRight_edmdPFMatrix {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    IsFrobeniusLeastSquaresRight (ΨX * ΨXᵀ) (ΨY * ΨXᵀ) (edmdPFMatrix ΨX ΨY) :=
  isFrobeniusLeastSquaresRight_pinv (ΨX * ΨXᵀ) (ΨY * ΨXᵀ)

/-- **Unique minimum-norm characterization of `edmdPFMatrix`**: `edmdPFMatrix ΨX ΨY` is the
unique Frobenius least-squares minimizer of `‖ΨY * ΨXᵀ - (ΨX * ΨXᵀ) * P‖ ^ 2` of minimal
Frobenius norm. -/
theorem existsUnique_edmdPFMatrix_minNorm {k m : Type*} [Fintype k] [Fintype m]
    (ΨX ΨY : Matrix k m ℝ) :
    ∃! P : Matrix k k ℝ,
      IsFrobeniusLeastSquaresRight (ΨX * ΨXᵀ) (ΨY * ΨXᵀ) P ∧
        ∀ Q : Matrix k k ℝ, IsFrobeniusLeastSquaresRight (ΨX * ΨXᵀ) (ΨY * ΨXᵀ) Q → ‖P‖ ≤ ‖Q‖ :=
  existsUnique_isFrobeniusLeastSquaresRight_minNorm (ΨX * ΨXᵀ) (ΨY * ΨXᵀ)

/-- If `P` is a minimal-norm right Frobenius least-squares minimizer for
`(ΨX * ΨXᵀ, ΨY * ΨXᵀ)`, then `P = edmdPFMatrix ΨX ΨY`. -/
theorem eq_edmdPFMatrix_of_isFrobeniusLeastSquaresRight_minNorm {k m : Type*}
    [Fintype k] [Fintype m] {ΨX ΨY : Matrix k m ℝ} {P : Matrix k k ℝ}
    (hP : IsFrobeniusLeastSquaresRight (ΨX * ΨXᵀ) (ΨY * ΨXᵀ) P)
    (hmin : ∀ Q : Matrix k k ℝ,
      IsFrobeniusLeastSquaresRight (ΨX * ΨXᵀ) (ΨY * ΨXᵀ) Q → ‖P‖ ≤ ‖Q‖) :
    P = edmdPFMatrix ΨX ΨY :=
  (norm_eq_norm_pinv_mul_iff_of_isFrobeniusLeastSquaresRight hP).mp
    (le_antisymm (hmin _ (isFrobeniusLeastSquaresRight_edmdPFMatrix ΨX ΨY))
      (norm_pinv_mul_le_of_isFrobeniusLeastSquaresRight hP))

/-- When the Gram matrix `ΨX * ΨXᵀ` is invertible, `edmdPFMatrix ΨX ΨY` simplifies to
`(ΨX * ΨXᵀ)⁻¹ * (ΨY * ΨXᵀ)`. -/
theorem edmdPFMatrix_eq_inv_mul_of_isUnit {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    {ΨX : Matrix k m ℝ} (ΨY : Matrix k m ℝ) (hG : IsUnit (ΨX * ΨXᵀ)) :
    edmdPFMatrix ΨX ΨY = (ΨX * ΨXᵀ)⁻¹ * (ΨY * ΨXᵀ) := by
  rw [edmdPFMatrix_def, Matrix.IsUnit.pinv_eq_inv hG]

/-- When the Gram matrix `ΨX * ΨXᵀ` is invertible, `edmdPFMatrix ΨX ΨY` satisfies the exact
Gram-adjoint equation `(ΨX * ΨXᵀ) * edmdPFMatrix ΨX ΨY = ΨY * ΨXᵀ` and agrees with
`(edmdKoopmanMatrix ΨX ΨY)ᵀ * (ΨX * ΨXᵀ)`. -/
theorem gram_mul_edmdPFMatrix_eq_of_isUnit {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    {ΨX : Matrix k m ℝ} (ΨY : Matrix k m ℝ) (hG : IsUnit (ΨX * ΨXᵀ)) :
    (ΨX * ΨXᵀ) * edmdPFMatrix ΨX ΨY = ΨY * ΨXᵀ ∧
      ΨY * ΨXᵀ = (edmdKoopmanMatrix ΨX ΨY)ᵀ * (ΨX * ΨXᵀ) := by
  have hdet : IsUnit (ΨX * ΨXᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  refine ⟨?_, (edmdKoopmanMatrix_transpose_mul_gram ΨX ΨY).symm⟩
  rw [edmdPFMatrix_eq_inv_mul_of_isUnit ΨY hG, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- When the Gram matrix `ΨX * ΨXᵀ` is invertible, `(edmdKoopmanMatrix ΨX ΨY)ᵀ` satisfies the
normal-equation identity `(ΨY * ΨXᵀ) * (ΨX * ΨXᵀ)⁻¹`. -/
theorem edmdKoopmanMatrix_transpose_eq_of_isUnit {k m : Type*}
    [Fintype k] [DecidableEq k] [Fintype m]
    {ΨX : Matrix k m ℝ} (ΨY : Matrix k m ℝ) (hG : IsUnit (ΨX * ΨXᵀ)) :
    (edmdKoopmanMatrix ΨX ΨY)ᵀ = (ΨY * ΨXᵀ) * (ΨX * ΨXᵀ)⁻¹ := by
  have hvec : Function.Injective ΨX.vecMul := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective ΨX).mp hG
  have hpinv : ΨX.pinv = ΨXᵀ * (ΨX * ΨXᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hvec
  rw [edmdKoopmanMatrix_transpose, hpinv, Matrix.mul_assoc]

/-- When the Gram matrix `ΨX * ΨXᵀ` is invertible, `edmdKoopmanMatrix ΨX ΨY` equals
`(ΨX * ΨXᵀ)⁻¹ * (ΨX * ΨYᵀ)`. -/
theorem edmdKoopmanMatrix_eq_of_isUnit {k m : Type*} [Fintype k] [DecidableEq k] [Fintype m]
    {ΨX : Matrix k m ℝ} (ΨY : Matrix k m ℝ) (hG : IsUnit (ΨX * ΨXᵀ)) :
    edmdKoopmanMatrix ΨX ΨY = (ΨX * ΨXᵀ)⁻¹ * (ΨX * ΨYᵀ) := by
  have hsymm : (ΨX * ΨXᵀ)ᵀ = ΨX * ΨXᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc edmdKoopmanMatrix ΨX ΨY
      = ((edmdKoopmanMatrix ΨX ΨY)ᵀ)ᵀ := (Matrix.transpose_transpose _).symm
    _ = ((ΨY * ΨXᵀ) * (ΨX * ΨXᵀ)⁻¹)ᵀ := by
          rw [edmdKoopmanMatrix_transpose_eq_of_isUnit ΨY hG]
    _ = ((ΨX * ΨXᵀ)⁻¹)ᵀ * (ΨY * ΨXᵀ)ᵀ := Matrix.transpose_mul _ _
    _ = (ΨX * ΨXᵀ)⁻¹ * (ΨX * ΨYᵀ) := by
          rw [Matrix.transpose_nonsing_inv, hsymm, Matrix.transpose_mul ΨY ΨXᵀ,
            Matrix.transpose_transpose ΨX]

/-- **Continuous $L^2$ adjoint bridge**: for a measure-preserving map `T : X → X` with
measure-preserving inverse `S : X → X` (`T ∘ S = id`), the Hilbert-space adjoint of
`MeasureTheory.koopmanL2CLM T hT` on `Lp ℂ 2 μ` is `MeasureTheory.koopmanL2CLM S hS`. -/
theorem adjoint_koopmanL2CLM_eq {X : Type*} [MeasurableSpace X] {μ : MeasureTheory.Measure X}
    {T S : X → X} (hT : MeasureTheory.MeasurePreserving T μ μ)
    (hS : MeasureTheory.MeasurePreserving S μ μ) (hTS : T ∘ S = id) :
    ContinuousLinearMap.adjoint (MeasureTheory.koopmanL2CLM T hT) =
      MeasureTheory.koopmanL2CLM S hS :=
  MeasureTheory.continuousLinearMap_adjoint_koopmanL2CLM hT hS
    (Filter.Eventually.of_forall (congrFun hTS))

/-- **Continuous $L^2$ adjoint integral identity**: for `φ, ψ : Lp ℂ 2 μ` and invertible
measure-preserving dynamics `T, S : X → X` with `T ∘ S = id`,
`∫ x, star (φ (T x)) * ψ x ∂μ = ∫ x, star (φ x) * ψ (S x) ∂μ`. -/
theorem inner_koopmanL2CLM_integral_eq {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {T S : X → X}
    (hT : MeasureTheory.MeasurePreserving T μ μ)
    (hS : MeasureTheory.MeasurePreserving S μ μ) (hTS : T ∘ S = id)
    (φ ψ : MeasureTheory.Lp ℂ 2 μ) :
    ∫ x, star ((φ : X → ℂ) (T x)) * (ψ : X → ℂ) x ∂μ =
      ∫ x, star ((φ : X → ℂ) x) * (ψ : X → ℂ) (S x) ∂μ := by
  have hL := MeasureTheory.inner_koopmanL2CLM_pow_left T hT 1 φ ψ
  have hR := MeasureTheory.inner_koopmanL2CLM_pow_right S hS 1 φ ψ
  simp only [pow_one, Function.iterate_one] at hL hR
  rw [← hL, ← hR]
  exact MeasureTheory.inner_koopmanL2CLM_left_eq_right hT hS
    (Filter.Eventually.of_forall (congrFun hTS)) φ ψ

end AdjointAndPF

/-! ### 5. Overdetermined `Fin 2` / `Fin 3` EDMD Witness -/

section Witness

private noncomputable def witnessPsi :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
  dictEval ![fun _ ↦ 1, fun x ↦ x 0]

private noncomputable def witnessXs : Fin 3 → EuclideanSpace ℝ (Fin 1)
  | 0 => WithLp.toLp 2 ![-1]
  | 1 => WithLp.toLp 2 ![0]
  | 2 => WithLp.toLp 2 ![1]

private noncomputable def witnessPhi (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x 0 ^ 2]

private noncomputable def witnessYs : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
  fun j ↦ witnessPhi (witnessXs j)

private noncomputable def witnessPsiX : Matrix (Fin 2) (Fin 3) ℝ :=
  dictSnapshotMatrix witnessPsi witnessXs

private noncomputable def witnessPsiY : Matrix (Fin 2) (Fin 3) ℝ :=
  dictSnapshotMatrix witnessPsi witnessYs

private lemma witnessPsiX_eq :
    witnessPsiX = Matrix.of ![![(1 : ℝ), 1, 1], ![-1, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessPsiX, witnessPsi, witnessXs, dictSnapshotMatrix_apply]

private lemma witnessPsiY_eq :
    witnessPsiY = Matrix.of ![![(1 : ℝ), 1, 1], ![1, 0, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessPsiY, witnessPsi, witnessYs, witnessPhi, witnessXs, dictSnapshotMatrix_apply]

private lemma witnessPsiX_pinv_eq :
    witnessPsiX.pinv =
      Matrix.of ![![(1 : ℝ) / 3, -1 / 2], ![1 / 3, 0], ![1 / 3, 1 / 2]] := by
  let G : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of ![![1 / 3, -1 / 2], ![1 / 3, 0], ![1 / 3, 1 / 2]]
  symm
  refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff, witnessPsiX_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [G, Matrix.mul_apply, Fin.sum_univ_three]
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      norm_num [G, Matrix.mul_apply, Fin.sum_univ_two]

private lemma witnessGram_eq :
    witnessPsiX * witnessPsiXᵀ = Matrix.of ![![(3 : ℝ), 0], ![0, 2]] := by
  rw [witnessPsiX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three]

private lemma witnessCross_eq :
    witnessPsiY * witnessPsiXᵀ = Matrix.of ![![(3 : ℝ), 0], ![2, 0]] := by
  rw [witnessPsiY_eq, witnessPsiX_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three]

private lemma witnessGram_isUnit : IsUnit (witnessPsiX * witnessPsiXᵀ) := by
  rw [Matrix.isUnit_iff_isUnit_det, witnessGram_eq, Matrix.det_fin_two_of]
  norm_num

/-- **Overdetermined `Fin 2` / `Fin 3` EDMD witness**: for the dictionary `(1, x)` on `3` snapshots
`x = -1, 0, 1` under the nonlinear map `x ↦ x ^ 2`:
1. The Gram matrix `ΨX * ΨXᵀ = diag(3, 2)` is invertible.
2. `edmdKoopmanMatrix ΨX ΨY` equals `[[1, 2/3], [0, 0]]` with positive least-squares residual
   `2 / 3`, strictly smaller than the residual `4` of the non-minimizer `1`.
3. `edmdPFMatrix ΨX ΨY` equals `[[1, 0], [1, 0]]` with zero Gram-adjoint residual, strictly smaller
   than the residual `13` of the non-minimizer `0`.
4. The Gram-adjoint compatibility `(edmdKoopmanMatrix ΨX ΨY)ᵀ * (ΨX * ΨXᵀ) = (ΨX * ΨXᵀ) * P` holds
   while `edmdKoopmanMatrix ΨX ΨY ≠ (edmdPFMatrix ΨX ΨY)ᵀ`. -/
theorem edmd_fin_two_three_witness :
    let Ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) :=
      dictEval ![fun _ ↦ 1, fun x ↦ x 0]
    let xs : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![-1], WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let ys : Fin 3 → EuclideanSpace ℝ (Fin 1) :=
      fun j ↦ WithLp.toLp 2 ![(xs j) 0 ^ 2]
    let ΨX := dictSnapshotMatrix Ψ xs
    let ΨY := dictSnapshotMatrix Ψ ys
    IsUnit (ΨX * ΨXᵀ) ∧
      edmdKoopmanMatrix ΨX ΨY = Matrix.of ![![(1 : ℝ), 2 / 3], ![0, 0]] ∧
      edmdPFMatrix ΨX ΨY = Matrix.of ![![(1 : ℝ), 0], ![1, 0]] ∧
      ‖ΨY - (edmdKoopmanMatrix ΨX ΨY)ᵀ * ΨX‖ ^ 2 = 2 / 3 ∧
      ‖ΨY - (edmdKoopmanMatrix ΨX ΨY)ᵀ * ΨX‖ ^ 2 <
        ‖ΨY - (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * ΨX‖ ^ 2 ∧
      ¬ IsFrobeniusLeastSquaresLeft ΨX ΨY 1 ∧
      ‖ΨY * ΨXᵀ - (ΨX * ΨXᵀ) * edmdPFMatrix ΨX ΨY‖ ^ 2 = 0 ∧
      ‖ΨY * ΨXᵀ - (ΨX * ΨXᵀ) * edmdPFMatrix ΨX ΨY‖ ^ 2 <
        ‖ΨY * ΨXᵀ - (ΨX * ΨXᵀ) * 0‖ ^ 2 ∧
      ¬ IsFrobeniusLeastSquaresRight (ΨX * ΨXᵀ) (ΨY * ΨXᵀ) 0 ∧
      (edmdKoopmanMatrix ΨX ΨY)ᵀ * (ΨX * ΨXᵀ) =
        (ΨX * ΨXᵀ) * edmdPFMatrix ΨX ΨY ∧
      edmdKoopmanMatrix ΨX ΨY ≠ (edmdPFMatrix ΨX ΨY)ᵀ := by
  intro Ψ xs ys ΨX ΨY
  have hxs : xs = witnessXs := by
    funext j
    fin_cases j <;> rfl
  have hys : ys = witnessYs := by
    funext j
    fin_cases j <;> rfl
  have hΨX : ΨX = witnessPsiX := by
    simp only [ΨX, Ψ, hxs, witnessPsiX, witnessPsi]
  have hΨY : ΨY = witnessPsiY := by
    simp only [ΨY, Ψ, hys, witnessPsiY, witnessPsi]
  rw [hΨX, hΨY]
  have hK : edmdKoopmanMatrix witnessPsiX witnessPsiY =
      Matrix.of ![![(1 : ℝ), 2 / 3], ![0, 0]] := by
    rw [edmdKoopmanMatrix_def, witnessPsiY_eq, witnessPsiX_pinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_three]
  have hP : edmdPFMatrix witnessPsiX witnessPsiY = Matrix.of ![![(1 : ℝ), 0], ![1, 0]] := by
    rw [edmdPFMatrix_eq_inv_mul_of_isUnit witnessPsiY witnessGram_isUnit,
      witnessGram_eq, witnessCross_eq]
    have hinv : (Matrix.of ![![(3 : ℝ), 0], ![0, 2]])⁻¹ =
        Matrix.of ![![1 / 3, 0], ![0, 1 / 2]] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hresK :
      ‖witnessPsiY - (edmdKoopmanMatrix witnessPsiX witnessPsiY)ᵀ * witnessPsiX‖ ^ 2 = 2 / 3 := by
    rw [hK, witnessPsiY_eq, witnessPsiX_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 3,
        ‖(Matrix.of ![![(1 : ℝ), 1, 1], ![1, 0, 1]] -
          (Matrix.of ![![(1 : ℝ), 2 / 3], ![0, 0]])ᵀ *
            Matrix.of ![![(1 : ℝ), 1, 1], ![-1, 0, 1]]) i j‖ ^ (2 : ℝ)) = 2 / 3 := by
      simp only [Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hsum, Real.sq_sqrt (by norm_num)]
  have hres1 : ‖witnessPsiY - (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * witnessPsiX‖ ^ 2 = 4 := by
    rw [witnessPsiY_eq, witnessPsiX_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 3,
        ‖(Matrix.of ![![(1 : ℝ), 1, 1], ![1, 0, 1]] -
          (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            Matrix.of ![![(1 : ℝ), 1, 1], ![-1, 0, 1]]) i j‖ ^ (2 : ℝ)) = 4 := by
      simp only [Matrix.transpose_one, Matrix.one_mul, Fin.sum_univ_two, Fin.sum_univ_three,
        Fin.isValue, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hsum, Real.sq_sqrt (by norm_num)]
  have hresP :
      ‖witnessPsiY * witnessPsiXᵀ -
        (witnessPsiX * witnessPsiXᵀ) * edmdPFMatrix witnessPsiX witnessPsiY‖ ^ 2 = 0 := by
    have hzero := (gram_mul_edmdPFMatrix_eq_of_isUnit witnessPsiY witnessGram_isUnit).1
    rw [hzero, sub_self, norm_zero, zero_pow two_ne_zero]
  have hres0 :
      ‖witnessPsiY * witnessPsiXᵀ - (witnessPsiX * witnessPsiXᵀ) * 0‖ ^ 2 = 13 := by
    rw [Matrix.mul_zero, sub_zero, witnessCross_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2,
        ‖(Matrix.of ![![(3 : ℝ), 0], ![2, 0]]) i j‖ ^ (2 : ℝ)) = 13 := by
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      norm_num
    rw [hsum, Real.sq_sqrt (by norm_num)]
  have hnotLS1 : ¬ IsFrobeniusLeastSquaresLeft witnessPsiX witnessPsiY 1 := by
    intro h
    have hle := h (edmdKoopmanMatrix witnessPsiX witnessPsiY)
    linarith
  have hnotLS0 :
      ¬ IsFrobeniusLeastSquaresRight
          (witnessPsiX * witnessPsiXᵀ) (witnessPsiY * witnessPsiXᵀ) 0 := by
    intro h
    have hle := h (edmdPFMatrix witnessPsiX witnessPsiY)
    linarith
  have hadj :
      (edmdKoopmanMatrix witnessPsiX witnessPsiY)ᵀ * (witnessPsiX * witnessPsiXᵀ) =
        (witnessPsiX * witnessPsiXᵀ) * edmdPFMatrix witnessPsiX witnessPsiY := by
    have h := gram_mul_edmdPFMatrix_eq_of_isUnit witnessPsiY witnessGram_isUnit
    exact h.2.symm.trans h.1.symm
  have hne : edmdKoopmanMatrix witnessPsiX witnessPsiY ≠
      (edmdPFMatrix witnessPsiX witnessPsiY)ᵀ := by
    rw [hK, hP]
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    norm_num at h01
  exact ⟨witnessGram_isUnit, hK, hP, hresK, by linarith, hnotLS1, hresP, by linarith,
    hnotLS0, hadj, hne⟩

end Witness

end Papers.arxiv_2511_07832
