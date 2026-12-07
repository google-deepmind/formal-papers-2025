module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Camaño, Ethan N. Epperly, Joel A.
   Tropp, "Successive randomized compression: A randomized algorithm for the compressed MPO-MPS
   product", arXiv:2504.06475 (v2), https://arxiv.org/abs/2504.06475, DOI:
   https://doi.org/10.22331/q-2026-03-10-2022. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain.Operator
public import PaperLib.Probability.RandomMatrix.ComplexGaussianMatrix
public import PaperLib.Probability.RandomMatrix.GaussianComparison

/-!
# Shared Definitions for Successive Randomized Compression (`arXiv:2504.06475v2`)

This module defines the shared mathematical objects used across the formalization of
Camaño–Epperly–Tropp (*Successive randomized compression: A randomized algorithm for the
compressed MPO-MPS product*, `arXiv:2504.06475v2`):

- **Randomized QB approximation** (`randomizedQB`) defined canonically via `Matrix.colProj`
  and shown to agree with `Q * (Qᴴ * A)` for every orthonormal column basis `Q` of `range (A * Ω)`,
  along with exactness criteria, isometric covariance, monotonicity, and Frobenius projection
  optimality.
- **Matrix Product States (MPS)** built directly on `TensorTrain.TTDecomposition` and
  **Matrix Product Operators (MPO)** built directly on `TensorTrain.TTOperator`, with exact
  MPO–MPS contraction (`mpoApplyMPS`) and right-canonical form (`IsRightCanonical`).
- **Matrix unfoldings** of multi-index tensors separating prefix columns from suffix rows,
  together with the unfolding-rank bound for MPS representations.
- **Gaussian and Khatri–Rao random test matrix laws**, isotropy predicates, and the
  leave-one-out error and Girard–Hutchinson norm estimators of Appendix C.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06475

open scoped Matrix ComplexOrder
open Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Randomized QB Approximation -/

section RandomizedQB

variable {𝕜 : Type*} [RCLike 𝕜]
variable {m n p k : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype k]

/-- The randomized QB approximation `Â = Q (Qᴴ A) = colProj (A * Ω) * A` of a matrix
`A : Matrix m n 𝕜` formed with test matrix `Ω : Matrix n p 𝕜` (Section 2.1). -/
def randomizedQB [DecidableEq m] [DecidableEq p] (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜) :
    Matrix m n 𝕜 :=
  Matrix.colProj (A * Ω) * A

/-- Definitional unfolding of `randomizedQB`. -/
theorem randomizedQB_def [DecidableEq m] [DecidableEq p] (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜) :
    randomizedQB A Ω = Matrix.colProj (A * Ω) * A := by rfl

/-- When `A = 0`, the randomized QB approximation is `0`. -/
@[simp]
theorem randomizedQB_zero_left [DecidableEq m] [DecidableEq p] (Ω : Matrix n p 𝕜) :
    randomizedQB (0 : Matrix m n 𝕜) Ω = 0 := by
  simp [randomizedQB_def]

/-- When `Ω = 0`, the randomized QB approximation is `0`. -/
@[simp]
theorem randomizedQB_zero_right [DecidableEq m] [DecidableEq p] (A : Matrix m n 𝕜) :
    randomizedQB A (0 : Matrix n p 𝕜) = 0 := by
  simp [randomizedQB_def]

/-- If `Q : Matrix m k 𝕜` has orthonormal columns (`Qᴴ * Q = 1`), then `Q * Qᴴ` is the orthogonal
projector `Matrix.colProj Q` onto the column space of `Q`. -/
theorem colProj_eq_mul_conjTranspose_of_orthonormalCols [DecidableEq m] [DecidableEq k]
    {Q : Matrix m k 𝕜} (hQ : Qᴴ * Q = 1) :
    Matrix.colProj Q = Q * Qᴴ := by
  have hQidem : (Q * Qᴴ) * (Q * Qᴴ) = Q * Qᴴ := by
    calc (Q * Qᴴ) * (Q * Qᴴ) = Q * (Qᴴ * Q) * Qᴴ := by simp [Matrix.mul_assoc]
      _ = Q * Qᴴ := by rw [hQ, Matrix.mul_one]
  have hQsym : (Q * Qᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Q
  have hproj : (Q * Qᴴ).toEuclideanLin.IsSymmetricProjection := by
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr hQsym⟩
    change (Q * Qᴴ).toEuclideanLin ∘ₗ (Q * Qᴴ).toEuclideanLin = (Q * Qᴴ).toEuclideanLin
    rw [← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) (Q * Qᴴ) (Q * Qᴴ), hQidem]
  have hrange : LinearMap.range (Q * Qᴴ).toEuclideanLin = LinearMap.range Q.toEuclideanLin := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Q Qᴴ, LinearMap.comp_apply]
      exact ⟨Qᴴ.toEuclideanLin x, rfl⟩
    · rintro y ⟨x, rfl⟩
      refine ⟨Q.toEuclideanLin x, ?_⟩
      rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Q Qᴴ, LinearMap.comp_apply,
        ← LinearMap.comp_apply (f := Qᴴ.toEuclideanLin),
        ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Qᴴ Q, hQ, Matrix.toLpLin_one,
        LinearMap.id_apply]
  rcases LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hproj with ⟨_, heq⟩
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_colProj, heq]
  congr 1
  simp only [hrange]

/- Two matrices with the same column space have the same column projector `Matrix.colProj`. -/
private lemma colProj_eq_of_range_eq [DecidableEq m] [DecidableEq p] [DecidableEq k]
    {X : Matrix m p 𝕜} {Y : Matrix m k 𝕜}
    (h : LinearMap.range X.toEuclideanLin = LinearMap.range Y.toEuclideanLin) :
    Matrix.colProj X = Matrix.colProj Y := by
  simp only [Matrix.colProj_def, h]

/-- If `Q : Matrix m k 𝕜` has orthonormal columns spanning `range (A * Ω).toEuclideanLin`,
then `randomizedQB A Ω = Q * (Qᴴ * A)` (matching steps (iii)–(iv) of Section 2.1). -/
theorem randomizedQB_eq_mul_conjTranspose_mul [DecidableEq m] [DecidableEq p] [DecidableEq k]
    (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜)
    {Q : Matrix m k 𝕜} (hQ : Qᴴ * Q = 1)
    (hrange : LinearMap.range Q.toEuclideanLin = LinearMap.range (A * Ω).toEuclideanLin) :
    randomizedQB A Ω = Q * (Qᴴ * A) := by
  rw [randomizedQB_def, ← colProj_eq_of_range_eq hrange,
    colProj_eq_mul_conjTranspose_of_orthonormalCols hQ, Matrix.mul_assoc]

/-- For a full-column-rank QR factorization `A * Ω = Q * R` with `Qᴴ * Q = 1` and `IsUnit R.det`,
`randomizedQB A Ω = Q * (Qᴴ * A)`. -/
theorem randomizedQB_eq_of_qr [DecidableEq m] [DecidableEq p]
    (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜)
    {Q : Matrix m p 𝕜} {R : Matrix p p 𝕜} (hQ : Qᴴ * Q = 1) (hR : IsUnit R.det)
    (hQR : A * Ω = Q * R) :
    randomizedQB A Ω = Q * (Qᴴ * A) := by
  apply randomizedQB_eq_mul_conjTranspose_mul A Ω hQ
  rw [hQR, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Q R]
  have hRsurj : Function.Surjective R.toEuclideanLin := by
    intro y
    refine ⟨(R⁻¹).toEuclideanLin y, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) R R⁻¹,
      Matrix.mul_nonsing_inv R hR, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hRsurj)]

/-- Exactness criterion: `randomizedQB A Ω = A` iff `range A.toEuclideanLin ≤ range (A * Ω)`. -/
theorem randomizedQB_eq_self_iff_range_le [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜) :
    randomizedQB A Ω = A ↔
      LinearMap.range A.toEuclideanLin ≤ LinearMap.range (A * Ω).toEuclideanLin := by
  constructor
  · intro h y hy
    rcases hy with ⟨x, rfl⟩
    have hmul : (Matrix.colProj (A * Ω)).toEuclideanLin (A.toEuclideanLin x) =
        A.toEuclideanLin x := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2),
        ← randomizedQB_def, h]
    rw [Matrix.toEuclideanLin_colProj] at hmul
    exact (Submodule.starProjection_eq_self_iff).mp hmul
  · intro hle
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun x ↦ ?_
    rw [randomizedQB_def, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply,
      Matrix.toEuclideanLin_colProj]
    exact Submodule.starProjection_eq_self_iff.mpr (hle (LinearMap.mem_range_self _ x))

/-- The column space of `A * Ω` is always contained in the column space of `A`. -/
theorem range_mul_le_range {m' : Type*} [DecidableEq n] [DecidableEq p]
    (A : Matrix m' n 𝕜) (Ω : Matrix n p 𝕜) :
    LinearMap.range (A * Ω).toEuclideanLin ≤ LinearMap.range A.toEuclideanLin := by
  rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) A Ω]
  exact LinearMap.range_comp_le_range _ _

/-- Exactness in terms of rank: `randomizedQB A Ω = A ↔ (A * Ω).rank = A.rank`. -/
theorem randomizedQB_eq_self_iff_rank_eq [DecidableEq m] [DecidableEq p]
    (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜) :
    randomizedQB A Ω = A ↔ (A * Ω).rank = A.rank := by
  classical
  rw [randomizedQB_eq_self_iff_range_le, (A * Ω).rank_eq_finrank_range_toEuclideanLin,
    A.rank_eq_finrank_range_toEuclideanLin]
  have hle := range_mul_le_range A Ω
  constructor
  · intro hge
    rw [le_antisymm hle hge]
  · intro hdim
    exact (Submodule.eq_of_le_of_finrank_eq hle hdim).ge

/-- Exactness when `A * Ω` has a right factor recovering `A`: if `A = A * Ω * X` for some `X`,
then `randomizedQB A Ω = A`. -/
theorem randomizedQB_eq_self_of_exists_factor [DecidableEq m] [DecidableEq p]
    {A : Matrix m n 𝕜} {Ω : Matrix n p 𝕜} (h : ∃ X : Matrix p n 𝕜, A = A * Ω * X) :
    randomizedQB A Ω = A := by
  rcases h with ⟨X, hX⟩
  rw [randomizedQB_def]
  conv_lhs => arg 2; rw [hX]
  rw [← Matrix.mul_assoc, Matrix.colProj_mul_self_matrix, ← hX]

/-- Isometric/unitary covariance of `Matrix.colProj`: for any left isometry `U : Matrix m' m 𝕜`
with `Uᴴ * U = 1`, `colProj (U * X) = U * colProj X * Uᴴ`. -/
theorem colProj_mul_left_isometry {m' : Type*} [Fintype m'] [DecidableEq m] [DecidableEq m']
    [DecidableEq p] {U : Matrix m' m 𝕜} (hU : Uᴴ * U = 1) (X : Matrix m p 𝕜) :
    Matrix.colProj (U * X) = U * Matrix.colProj X * Uᴴ := by
  set P := U * Matrix.colProj X * Uᴴ
  have hPidem : P * P = P := by
    calc P * P = U * Matrix.colProj X * (Uᴴ * U) * Matrix.colProj X * Uᴴ := by
          simp [P, Matrix.mul_assoc]
      _ = U * (Matrix.colProj X * Matrix.colProj X) * Uᴴ := by
          rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = P := by rw [Matrix.colProj_mul_self]
  have hPsym : P.IsHermitian := by
    change Pᴴ = P
    simp [P, Matrix.mul_assoc]
  have hproj : P.toEuclideanLin.IsSymmetricProjection := by
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr hPsym⟩
    change P.toEuclideanLin ∘ₗ P.toEuclideanLin = P.toEuclideanLin
    rw [← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) P P, hPidem]
  have hrange : LinearMap.range P.toEuclideanLin = LinearMap.range (U * X).toEuclideanLin := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      have hmem : (Matrix.colProj X).toEuclideanLin (Uᴴ.toEuclideanLin v) ∈
          LinearMap.range X.toEuclideanLin := by
        rw [Matrix.toEuclideanLin_colProj]
        exact Submodule.starProjection_apply_mem _ _
      rcases hmem with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      simp only [P, Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply, hw]
    · rintro y ⟨w, rfl⟩
      refine ⟨(U * X).toEuclideanLin w, ?_⟩
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)]
      have hPUX : P * (U * X) = U * X := by
        calc P * (U * X) = U * Matrix.colProj X * (Uᴴ * U) * X := by
              simp [P, Matrix.mul_assoc]
          _ = U * (Matrix.colProj X * X) := by
              rw [hU, Matrix.mul_one, Matrix.mul_assoc]
          _ = U * X := by rw [Matrix.colProj_mul_self_matrix]
      rw [hPUX]
  rcases LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hproj with ⟨_, heq⟩
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin_colProj, heq]
  congr 1
  simp only [hrange]

/-- Isometric/unitary covariance of randomized QB (Appendix B): for any `U : Matrix m' m 𝕜` with
`Uᴴ * U = 1`, `randomizedQB (U * A) Ω = U * randomizedQB A Ω`. -/
theorem randomizedQB_mul_left_isometry {m' : Type*} [Fintype m'] [DecidableEq m] [DecidableEq m']
    [DecidableEq p] {U : Matrix m' m 𝕜} (hU : Uᴴ * U = 1) (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜) :
    randomizedQB (U * A) Ω = U * randomizedQB A Ω := by
  rw [randomizedQB_def, randomizedQB_def, Matrix.mul_assoc U A Ω,
    colProj_mul_left_isometry hU (A * Ω)]
  calc U * Matrix.colProj (A * Ω) * Uᴴ * (U * A)
      = U * Matrix.colProj (A * Ω) * (Uᴴ * U) * A := by simp [Matrix.mul_assoc]
    _ = U * (Matrix.colProj (A * Ω) * A) := by rw [hU, Matrix.mul_one, Matrix.mul_assoc]

/-- Isometric invariance of exact randomized QB recovery: if `Uᴴ * U = 1`, then
`randomizedQB (U * A) Ω = U * A ↔ randomizedQB A Ω = A`. -/
theorem randomizedQB_mul_left_isometry_exact_iff {m' : Type*} [Fintype m'] [DecidableEq m]
    [DecidableEq m'] [DecidableEq p] {U : Matrix m' m 𝕜} (hU : Uᴴ * U = 1)
    (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜) :
    randomizedQB (U * A) Ω = U * A ↔ randomizedQB A Ω = A := by
  rw [randomizedQB_mul_left_isometry hU A Ω]
  constructor
  · intro h
    have h' := congrArg (Uᴴ * ·) h
    simpa [← Matrix.mul_assoc, hU] using h'
  · intro h
    rw [h]

/-- Frobenius Pythagorean identity: if `Aᴴ * B = 0`, then
`matrixFrobNorm (A + B) ^ 2 = matrixFrobNorm A ^ 2 + matrixFrobNorm B ^ 2`. -/
theorem matrixFrobNorm_add_sq_of_conjTranspose_mul_eq_zero {A B : Matrix m n 𝕜}
    (h : Aᴴ * B = 0) :
    Matrix.matrixFrobNorm (A + B) ^ 2 =
      Matrix.matrixFrobNorm A ^ 2 + Matrix.matrixFrobNorm B ^ 2 := by
  have hBA : Bᴴ * A = 0 := by
    have := congrArg Matrix.conjTranspose h
    simpa [Matrix.conjTranspose_mul] using this
  rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
    Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
  have hexp : (A + B)ᴴ * (A + B) = Aᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h, hBA]
    simp
  rw [hexp, Matrix.trace_add, map_add]

/-- Left multiplication by an isometry (`Uᴴ * U = 1`) preserves the Frobenius norm. -/
theorem matrixFrobNorm_mul_left_isometry {m' : Type*} [Fintype m'] [DecidableEq m]
    {U : Matrix m' m 𝕜} (hU : Uᴴ * U = 1) (A : Matrix m n 𝕜) :
    Matrix.matrixFrobNorm (U * A) = Matrix.matrixFrobNorm A := by
  have hsq : Matrix.matrixFrobNorm (U * A) ^ 2 = Matrix.matrixFrobNorm A ^ 2 := by
    rw [Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul,
      Matrix.matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul]
    have hmul : (U * A)ᴴ * (U * A) = Aᴴ * A := by
      calc (U * A)ᴴ * (U * A) = Aᴴ * (Uᴴ * U) * A := by simp [Matrix.mul_assoc]
        _ = Aᴴ * A := by rw [hU, Matrix.mul_one]
    rw [hmul]
  nlinarith [Matrix.matrixFrobNorm_nonneg (U * A), Matrix.matrixFrobNorm_nonneg A]

/-- Right multiplication by a co-isometry (`V * Vᴴ = 1`) preserves the Frobenius norm. -/
theorem matrixFrobNorm_mul_right_coisometry {n' : Type*} [Fintype n'] [DecidableEq n]
    (A : Matrix m n 𝕜) {V : Matrix n n' 𝕜} (hV : V * Vᴴ = 1) :
    Matrix.matrixFrobNorm (A * V) = Matrix.matrixFrobNorm A := by
  rw [← Matrix.matrixFrobNorm_conjTranspose (A * V), Matrix.conjTranspose_mul,
    matrixFrobNorm_mul_left_isometry (by simpa using hV), Matrix.matrixFrobNorm_conjTranspose]

/-- Best-approximation property of `colProj`: for every `Y : Matrix m p 𝕜`, `A : Matrix m n 𝕜`,
and `X : Matrix p n 𝕜`,
`matrixFrobNorm (A - colProj Y * A) ^ 2 ≤ matrixFrobNorm (A - Y * X) ^ 2`. -/
theorem matrixFrobNorm_sub_colProj_mul_sq_le [DecidableEq m] [DecidableEq p]
    (Y : Matrix m p 𝕜) (A : Matrix m n 𝕜) (X : Matrix p n 𝕜) :
    Matrix.matrixFrobNorm (A - Matrix.colProj Y * A) ^ 2 ≤
      Matrix.matrixFrobNorm (A - Y * X) ^ 2 := by
  have hsplit : A - Y * X = (A - Matrix.colProj Y * A) + (Matrix.colProj Y * A - Y * X) := by
    abel
  have hortho : (A - Matrix.colProj Y * A)ᴴ * (Matrix.colProj Y * A - Y * X) = 0 := by
    have h1 : A - Matrix.colProj Y * A = (1 - Matrix.colProj Y) * A := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    have h2 : Matrix.colProj Y * A - Y * X = Matrix.colProj Y * (A - Y * X) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.colProj_mul_self_matrix]
    rw [h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_colProj]
    calc Aᴴ * (1 - Matrix.colProj Y) * (Matrix.colProj Y * (A - Y * X))
        = Aᴴ * ((1 - Matrix.colProj Y) * Matrix.colProj Y) * (A - Y * X) := by
            simp [Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.colProj_mul_self, sub_self,
              Matrix.mul_zero, Matrix.zero_mul]
  rw [hsplit, matrixFrobNorm_add_sq_of_conjTranspose_mul_eq_zero hortho]
  linarith [sq_nonneg (Matrix.matrixFrobNorm (Matrix.colProj Y * A - Y * X))]

/-- Projection optimality of randomized QB: for any `X : Matrix p n 𝕜`,
`matrixFrobNorm (A - randomizedQB A Ω) ^ 2 ≤ matrixFrobNorm (A - A * Ω * X) ^ 2`. -/
theorem matrixFrobNorm_sub_randomizedQB_sq_le [DecidableEq m] [DecidableEq p]
    (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜) (X : Matrix p n 𝕜) :
    Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2 ≤
      Matrix.matrixFrobNorm (A - A * Ω * X) ^ 2 :=
  matrixFrobNorm_sub_colProj_mul_sq_le (A * Ω) A X

/-- Monotonicity of projection error under enlarging the column space:
if `range Y₁ ≤ range Y₂`, then
`matrixFrobNorm (A - colProj Y₂ * A) ^ 2 ≤ matrixFrobNorm (A - colProj Y₁ * A) ^ 2`. -/
theorem matrixFrobNorm_sub_colProj_sq_mono [DecidableEq m] [DecidableEq p] [DecidableEq k]
    {Y₁ : Matrix m p 𝕜} {Y₂ : Matrix m k 𝕜}
    (hle : LinearMap.range Y₁.toEuclideanLin ≤ LinearMap.range Y₂.toEuclideanLin)
    (A : Matrix m n 𝕜) :
    Matrix.matrixFrobNorm (A - Matrix.colProj Y₂ * A) ^ 2 ≤
      Matrix.matrixFrobNorm (A - Matrix.colProj Y₁ * A) ^ 2 := by
  have hP2P1 : Matrix.colProj Y₂ * Matrix.colProj Y₁ = Matrix.colProj Y₁ := by
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun x ↦ ?_
    rw [Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2), LinearMap.comp_apply,
      Matrix.toEuclideanLin_colProj, Matrix.toEuclideanLin_colProj]
    exact Submodule.starProjection_eq_self_iff.mpr (hle (Submodule.starProjection_apply_mem _ x))
  have hsplit : A - Matrix.colProj Y₁ * A =
      (A - Matrix.colProj Y₂ * A) + (Matrix.colProj Y₂ * A - Matrix.colProj Y₁ * A) := by abel
  have hortho :
      (A - Matrix.colProj Y₂ * A)ᴴ * (Matrix.colProj Y₂ * A - Matrix.colProj Y₁ * A) = 0 := by
    have h1 : A - Matrix.colProj Y₂ * A = (1 - Matrix.colProj Y₂) * A := by
      rw [Matrix.sub_mul, Matrix.one_mul]
    have h2 : Matrix.colProj Y₂ * A - Matrix.colProj Y₁ * A =
        Matrix.colProj Y₂ * (A - Matrix.colProj Y₁ * A) := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hP2P1]
    rw [h1, h2, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_colProj]
    calc Aᴴ * (1 - Matrix.colProj Y₂) * (Matrix.colProj Y₂ * (A - Matrix.colProj Y₁ * A))
        = Aᴴ * ((1 - Matrix.colProj Y₂) * Matrix.colProj Y₂) * (A - Matrix.colProj Y₁ * A) := by
            simp [Matrix.mul_assoc]
      _ = 0 := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.colProj_mul_self, sub_self,
              Matrix.mul_zero, Matrix.zero_mul]
  rw [hsplit, matrixFrobNorm_add_sq_of_conjTranspose_mul_eq_zero hortho]
  linarith [sq_nonneg (Matrix.matrixFrobNorm (Matrix.colProj Y₂ * A - Matrix.colProj Y₁ * A))]

/-- Monotonicity of randomized QB error: projecting onto `A * Ω` never increases the Frobenius
norm compared to `A`, i.e., `matrixFrobNorm (A - randomizedQB A Ω) ^ 2 ≤ matrixFrobNorm A ^ 2`. -/
theorem matrixFrobNorm_sub_randomizedQB_sq_le_self [DecidableEq m] [DecidableEq p]
    (A : Matrix m n 𝕜) (Ω : Matrix n p 𝕜) :
    Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2 ≤ Matrix.matrixFrobNorm A ^ 2 := by
  simpa using matrixFrobNorm_sub_randomizedQB_sq_le A Ω 0

/-- Borel measurability of `Ω ↦ randomizedQB A Ω`. -/
@[fun_prop]
theorem measurable_randomizedQB [DecidableEq m] [DecidableEq p] (A : Matrix m n 𝕜) :
    Measurable (fun Ω : Matrix n p 𝕜 ↦ randomizedQB A Ω) := by
  have hmul : Continuous (fun Ω : Matrix n p 𝕜 ↦ A * Ω) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous (fun Ω : Matrix n p 𝕜 ↦ ∑ t : n, A i t * Ω t j)
    fun_prop
  have hproj : Measurable (fun Ω : Matrix n p 𝕜 ↦ Matrix.colProj (A * Ω)) :=
    Matrix.measurable_colProj.comp hmul.measurable
  have hmulA : Continuous (fun P : Matrix m m 𝕜 ↦ P * A) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous (fun P : Matrix m m 𝕜 ↦ ∑ t : m, P i t * A t j)
    fun_prop
  exact hmulA.measurable.comp hproj

/-- Borel measurability of `Ω ↦ matrixFrobNorm (A - randomizedQB A Ω) ^ 2`. -/
@[fun_prop]
theorem measurable_matrixFrobNorm_sub_randomizedQB_sq [DecidableEq m] [DecidableEq p]
    (A : Matrix m n 𝕜) :
    Measurable (fun Ω : Matrix n p 𝕜 ↦ Matrix.matrixFrobNorm (A - randomizedQB A Ω) ^ 2) := by
  have hsubC : Continuous (fun B : Matrix m n 𝕜 ↦ A - B) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_const.sub ((continuous_apply j).comp (continuous_apply i))
  have hsub : Measurable (fun Ω : Matrix n p 𝕜 ↦ A - randomizedQB A Ω) :=
    hsubC.measurable.comp (measurable_randomizedQB A)
  exact (Matrix.continuous_matrixFrobNorm.measurable.comp hsub).pow_const 2

end RandomizedQB

/-! ### 2. Matrix Product States (MPS), Matrix Product Operators (MPO), and Unfoldings -/

section TensorNetworks

/-- A Matrix Product State (MPS) on `n` sites with uniform physical dimension `d` and bond-rank
profile `r : Fin (n + 1) → ℕ` over `ℂ`, defined directly on `TensorTrain.TTDecomposition`. -/
abbrev MPS (n d : ℕ) (r : Fin (n + 1) → ℕ) :=
  TensorTrain.TTDecomposition n (fun _ ↦ d) r ℂ

/-- A Matrix Product Operator (MPO) on `n` sites with physical dimension `d` and bond-rank
profile `D : Fin (n + 1) → ℕ` over `ℂ`, defined directly on `TensorTrain.TTOperator`
(Section 1). Each site tensor `H^{(k)}` has indices `(leftBond, outPhys, inPhys, rightBond)`. -/
abbrev MPO (n d : ℕ) (D : Fin (n + 1) → ℕ) :=
  TensorTrain.TTOperator n (fun _ ↦ d) (fun _ ↦ d) D ℂ

/-- Action `H |ψ⟩` of an MPO on an MPS `ψ`, defined via `TensorTrain.TTOperator.toLinearMap`
(equivalently `(H.applyTT ψ).eval`). -/
def mpoApplyMPS {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) : (Fin n → Fin d) → ℂ :=
  H.toLinearMap ψ.eval

/-- Definitional unfolding of `mpoApplyMPS`. -/
theorem mpoApplyMPS_def {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) :
    mpoApplyMPS H ψ = H.toLinearMap ψ.eval := by rfl

/-- Entrywise evaluation of `mpoApplyMPS`. -/
@[simp]
theorem mpoApplyMPS_apply {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) (s : Fin n → Fin d) :
    mpoApplyMPS H ψ s = ∑ t : Fin n → Fin d, H.eval s t * ψ.eval t := by
  rw [mpoApplyMPS_def, H.toLinearMap_apply]

/-- Equivalence between `mpoApplyMPS H ψ` and `(H.applyTT ψ).eval`. -/
theorem mpoApplyMPS_eq_applyTT_eval {n d : ℕ} {D χ : Fin (n + 1) → ℕ}
    [NeZero (D 0)] [NeZero (D (Fin.last n))] [NeZero (χ 0)] [NeZero (χ (Fin.last n))]
    (H : MPO n d D) (ψ : MPS n d χ) :
    mpoApplyMPS H ψ = (H.applyTT ψ).eval := by
  rw [mpoApplyMPS_def, H.eval_applyTT_eq_toLinearMap]

/-- Right-canonical form of an MPS `η` (Section 3, lines 355–367): every site `k ≥ 1` has
right-orthonormal unfolded core `coreRightMat (η.cores k) * (coreRightMat (η.cores k))ᴴ = 1`,
meaning the rows of the `r_k × (d · r_{k+1})` unfolding are orthonormal. -/
def IsRightCanonical {n d : ℕ} {r : Fin (n + 1) → ℕ} (η : MPS n d r) : Prop :=
  ∀ k : Fin n, 0 < k.1 →
    TensorTrain.coreRightMat (η.cores k) * (TensorTrain.coreRightMat (η.cores k))ᴴ = 1

/-- Definitional unfolding of `IsRightCanonical`. -/
theorem isRightCanonical_def {n d : ℕ} {r : Fin (n + 1) → ℕ} (η : MPS n d r) :
    IsRightCanonical η ↔
      ∀ k : Fin n, 0 < k.1 →
        TensorTrain.coreRightMat (η.cores k) * (TensorTrain.coreRightMat (η.cores k))ᴴ = 1 :=
  Iff.rfl

/-- A tensor `T : (Fin n → Fin d) → ℂ` is exactly representable as an MPS of bond dimension at
most `χBar` (Theorem 3, Section 3) if it admits a `TensorTrain.TTDecomposition` with boundary
ranks `r 0 = r n = 1` and all interior bond dimensions `r k ≤ χBar`. -/
def AdmitsMPSWithBondDim {n d : ℕ} (χBar : ℕ) (T : (Fin n → Fin d) → ℂ) : Prop :=
  ∃ r : Fin (n + 1) → ℕ,
    r 0 = 1 ∧ r (Fin.last n) = 1 ∧
      (∀ k : Fin (n + 1), k.1 ≠ 0 → k.1 ≠ n → r k ≤ χBar) ∧
      ∃ η : MPS n d r, ∀ [NeZero (r 0)] [NeZero (r (Fin.last n))], η.eval = T

/-- Definitional unfolding of `AdmitsMPSWithBondDim`. -/
theorem admitsMPSWithBondDim_def {n d : ℕ} (χBar : ℕ) (T : (Fin n → Fin d) → ℂ) :
    AdmitsMPSWithBondDim χBar T ↔
      ∃ r : Fin (n + 1) → ℕ,
        r 0 = 1 ∧ r (Fin.last n) = 1 ∧
          (∀ k : Fin (n + 1), k.1 ≠ 0 → k.1 ≠ n → r k ≤ χBar) ∧
          ∃ η : MPS n d r, ∀ [NeZero (r 0)] [NeZero (r (Fin.last n))], η.eval = T :=
  Iff.rfl

/-- Split a multi-index `idx : Fin n → α` at cut `k ≤ n` into prefix `Fin k → α` and suffix
`Fin (n - k) → α`. -/
def splitIndex {α : Type*} (n k : ℕ) (hk : k ≤ n) :
    (Fin n → α) ≃ (Fin k → α) × (Fin (n - k) → α) where
  toFun idx :=
    (fun i : Fin k ↦ idx ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩,
     fun j : Fin (n - k) ↦ idx ⟨k + j.1, by omega⟩)
  invFun p t :=
    if h : t.1 < k then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - k, by omega⟩
  left_inv idx := by
    funext t
    by_cases h : t.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; simp; omega
  right_inv p := by
    ext i
    · simp [i.2]
    · have hnot : ¬ (k + i.1 < k) := by omega
      simp only [hnot, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by simp))

/-- Entrywise evaluation of `(splitIndex n k hk).symm`. -/
@[simp]
theorem splitIndex_symm_apply {α : Type*} (n k : ℕ) (hk : k ≤ n)
    (p : (Fin k → α) × (Fin (n - k) → α)) (t : Fin n) :
    (splitIndex n k hk).symm p t =
      if h : t.1 < k then p.1 ⟨t.1, h⟩ else p.2 ⟨t.1 - k, by omega⟩ := by rfl

/-- The `(n - k)`-suffix by `k`-prefix matrix unfolding of an `n`-site tensor `T`:
rows index the last `n - k` physical sites and columns index the first `k` physical sites
(matching Sections 3.1–3.3 and Appendix B). -/
def suffixPrefixUnfolding {n d : ℕ} (k : ℕ) (hk : k ≤ n) (T : (Fin n → Fin d) → ℂ) :
    Matrix (Fin (n - k) → Fin d) (Fin k → Fin d) ℂ :=
  Matrix.of fun row col ↦ T ((splitIndex n k hk).symm (col, row))

/-- Definitional unfolding of `suffixPrefixUnfolding`. -/
theorem suffixPrefixUnfolding_def {n d : ℕ} (k : ℕ) (hk : k ≤ n) (T : (Fin n → Fin d) → ℂ) :
    suffixPrefixUnfolding k hk T =
      Matrix.of fun row col ↦ T ((splitIndex n k hk).symm (col, row)) := by rfl

/-- Entrywise evaluation of `suffixPrefixUnfolding`. -/
@[simp]
theorem suffixPrefixUnfolding_apply {n d : ℕ} (k : ℕ) (hk : k ≤ n) (T : (Fin n → Fin d) → ℂ)
    (row : Fin (n - k) → Fin d) (col : Fin k → Fin d) :
    suffixPrefixUnfolding k hk T row col = T ((splitIndex n k hk).symm (col, row)) := by rfl

/-- If `T` is representable as an MPS of bond dimension `χBar`, then every interior
suffix-by-prefix matrix unfolding `suffixPrefixUnfolding k hk T` (`0 < k < n`) has rank at most
`χBar`. -/
theorem rank_suffixPrefixUnfolding_le_of_admitsMPS {n d χBar : ℕ} {T : (Fin n → Fin d) → ℂ}
    (hT : AdmitsMPSWithBondDim χBar T) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (suffixPrefixUnfolding k hkn.le T).rank ≤ χBar := by
  rcases hT with ⟨r, hr0, hrn, hrle, η, hη⟩
  have : NeZero (r 0) := ⟨by omega⟩
  have : NeZero (r (Fin.last n)) := ⟨by omega⟩
  have hηeq : η.eval = T := hη
  let Rmat : Matrix (Fin (n - k) → Fin d) (Fin (r ⟨k, Nat.lt_succ_of_le hkn.le⟩)) ℂ :=
    Matrix.of fun row α ↦
      η.suffixMat k hkn.le ((splitIndex n k hkn.le).symm (fun _ ↦ ⟨0, by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0; exact Fin.elim0 (row ⟨0, by omega⟩)⟩, row))
        α ⟨0, NeZero.pos (r (Fin.last n))⟩
  let Lmat : Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hkn.le⟩)) (Fin k → Fin d) ℂ :=
    Matrix.of fun α col ↦
      η.prefixMat k hkn.le ((splitIndex n k hkn.le).symm (col, fun _ ↦ ⟨0, by
        by_contra h0
        have hd0 : d = 0 := by omega
        subst hd0; exact Fin.elim0 (col ⟨0, hk0⟩)⟩))
        ⟨0, NeZero.pos (r 0)⟩ α
  have hfac : suffixPrefixUnfolding k hkn.le T = Rmat * Lmat := by
    ext row col
    rw [suffixPrefixUnfolding_apply, ← hηeq,
      TensorTrain.TTDecomposition.eval_eq_prefixMat_mul_suffixMat η k hkn.le,
      Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mul_comm]
    congr 1
    · simp only [Rmat, Matrix.of_apply]
      have hsuf := TensorTrain.TTDecomposition.suffixMat_eq_of_eq_ge η k hkn.le
        (i := (splitIndex n k hkn.le).symm (col, row))
        (j := (splitIndex n k hkn.le).symm (fun _ ↦ ⟨0, by
          by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0; exact Fin.elim0 (row ⟨0, by omega⟩)⟩, row))
        (fun q hq ↦ by
          have hnot : ¬ q.1 < k := by omega
          simp [hnot])
      exact congrFun (congrFun hsuf α) ⟨0, NeZero.pos (r (Fin.last n))⟩
    · simp only [Lmat, Matrix.of_apply]
      have hpre := TensorTrain.TTDecomposition.prefixMat_eq_of_eq_lt η k hkn.le
        (i := (splitIndex n k hkn.le).symm (col, row))
        (j := (splitIndex n k hkn.le).symm (col, fun _ ↦ ⟨0, by
          by_contra h0
          have hd0 : d = 0 := by omega
          subst hd0; exact Fin.elim0 (col ⟨0, hk0⟩)⟩))
        (fun q hq ↦ by simp [hq])
      exact congrFun (congrFun hpre ⟨0, NeZero.pos (r 0)⟩) α
  rw [hfac]
  calc (Rmat * Lmat).rank ≤ Rmat.rank := Matrix.rank_mul_le_left Rmat Lmat
    _ ≤ Fintype.card (Fin (r ⟨k, Nat.lt_succ_of_le hkn.le⟩)) := Rmat.rank_le_card_width
    _ = r ⟨k, Nat.lt_succ_of_le hkn.le⟩ := Fintype.card_fin _
    _ ≤ χBar := hrle ⟨k, Nat.lt_succ_of_le hkn.le⟩ (by dsimp; omega) (by dsimp; omega)

end TensorNetworks

/-! ### 3. Random Test Matrix Laws and Isotropy -/

section RandomLaws

/-- Law of an `N × p` complex matrix with i.i.d. real standard normal entries, obtained by
pushing `TauCeti.Probability.stdGaussianMatrix N p` along entrywise `Complex.ofReal`. -/
def realGaussianComplexMatrix (N p : ℕ) : Measure (Matrix (Fin N) (Fin p) ℂ) :=
  (TauCeti.Probability.stdGaussianMatrix N p).map (fun G ↦ G.map Complex.ofReal)

/-- Definitional unfolding of `realGaussianComplexMatrix`. -/
theorem realGaussianComplexMatrix_def (N p : ℕ) :
    realGaussianComplexMatrix N p =
      (TauCeti.Probability.stdGaussianMatrix N p).map (fun G ↦ G.map Complex.ofReal) := by rfl

/-- `realGaussianComplexMatrix N p` is a probability measure. -/
instance isProbabilityMeasure_realGaussianComplexMatrix (N p : ℕ) :
    IsProbabilityMeasure (realGaussianComplexMatrix N p) := by
  rw [realGaussianComplexMatrix_def]
  have hcont : Continuous (fun G : Matrix (Fin N) (Fin p) ℝ ↦ G.map Complex.ofReal) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact ⟨by
    rw [Measure.map_apply_of_aemeasurable hcont.measurable.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Product law of `n` independent real standard Gaussian factor matrices
`Ω^{(j)} ∈ ℝ^{d_j × p}` for Khatri–Rao sketching (Section 2.2). -/
def khatriRaoRealGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) :
    Measure ((j : Fin n) → Matrix (Fin (d j)) (Fin p) ℝ) :=
  Measure.pi fun j ↦ TauCeti.Probability.stdGaussianMatrix (d j) p

/-- Definitional unfolding of `khatriRaoRealGaussianLaw`. -/
theorem khatriRaoRealGaussianLaw_def {n : ℕ} (d : Fin n → ℕ) (p : ℕ) :
    khatriRaoRealGaussianLaw d p =
      Measure.pi fun j ↦ TauCeti.Probability.stdGaussianMatrix (d j) p := by rfl

/-- `khatriRaoRealGaussianLaw d p` is a probability measure. -/
instance isProbabilityMeasure_khatriRaoRealGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) :
    IsProbabilityMeasure (khatriRaoRealGaussianLaw d p) := by
  rw [khatriRaoRealGaussianLaw_def]; infer_instance

/-- Product law of `n` independent complex standard Gaussian factor matrices
`Ω^{(j)} ∈ ℂ^{d_j × p}` for Khatri–Rao sketching (Section 2.2). -/
def khatriRaoComplexGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) :
    Measure ((j : Fin n) → Matrix (Fin (d j)) (Fin p) ℂ) :=
  Measure.pi fun j ↦ ProbabilityTheory.stdComplexGaussianMatrix (d j) p

/-- Definitional unfolding of `khatriRaoComplexGaussianLaw`. -/
theorem khatriRaoComplexGaussianLaw_def {n : ℕ} (d : Fin n → ℕ) (p : ℕ) :
    khatriRaoComplexGaussianLaw d p =
      Measure.pi fun j ↦ ProbabilityTheory.stdComplexGaussianMatrix (d j) p := by rfl

/-- `khatriRaoComplexGaussianLaw d p` is a probability measure. -/
instance isProbabilityMeasure_khatriRaoComplexGaussianLaw {n : ℕ} (d : Fin n → ℕ) (p : ℕ) :
    IsProbabilityMeasure (khatriRaoComplexGaussianLaw d p) := by
  rw [khatriRaoComplexGaussianLaw_def]; infer_instance

/-- Isotropy of a probability distribution `μ` on `Fin N → ℂ` (Theorem 4):
square-integrable coordinates with `𝔼[ω ωᴴ] = I_N`. -/
def IsIsotropicColLaw {N : ℕ} (μ : Measure (Fin N → ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ a : Fin N, MemLp (fun ω : Fin N → ℂ ↦ ω a) 2 μ) ∧
    (∀ a b : Fin N, ∫ ω : Fin N → ℂ, ω a * star (ω b) ∂μ = if a = b then 1 else 0)

/-- Definitional unfolding of `IsIsotropicColLaw`. -/
theorem isIsotropicColLaw_def {N : ℕ} (μ : Measure (Fin N → ℂ)) :
    IsIsotropicColLaw μ ↔
      IsProbabilityMeasure μ ∧
        (∀ a : Fin N, MemLp (fun ω : Fin N → ℂ ↦ ω a) 2 μ) ∧
        (∀ a b : Fin N, ∫ ω : Fin N → ℂ, ω a * star (ω b) ∂μ = if a = b then 1 else 0) :=
  Iff.rfl

end RandomLaws

/-! ### 4. Leave-One-Out Error and Norm Estimators (Appendix C) -/

section Estimators

/-- Squared leave-one-out error estimator `Êrr² = (1 / p) ∑_{i=1}^p ‖g_i‖⁻²` where
`G = R⁻ᴴ = [g_1, ..., g_p]` (Appendix C.1, Theorem 4). -/
def looErrorEstSq {p : ℕ} (R : Matrix (Fin p) (Fin p) ℂ) : ℝ :=
  (1 / (p : ℝ)) * ∑ i : Fin p, (∑ j : Fin p, ‖(Rᴴ)⁻¹ j i‖ ^ 2)⁻¹

/-- Definitional unfolding of `looErrorEstSq`. -/
theorem looErrorEstSq_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℂ) :
    looErrorEstSq R =
      (1 / (p : ℝ)) * ∑ i : Fin p, (∑ j : Fin p, ‖(Rᴴ)⁻¹ j i‖ ^ 2)⁻¹ := by rfl

/-- Nonnegativity of `looErrorEstSq`. -/
theorem looErrorEstSq_nonneg {p : ℕ} (R : Matrix (Fin p) (Fin p) ℂ) :
    0 ≤ looErrorEstSq R := by
  rw [looErrorEstSq_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr ?_)
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-- Leave-one-out root-mean-square error estimate `Êrr = √(looErrorEstSq R)` (Appendix C.1). -/
def looErrorEst {p : ℕ} (R : Matrix (Fin p) (Fin p) ℂ) : ℝ :=
  Real.sqrt (looErrorEstSq R)

/-- Definitional unfolding of `looErrorEst`. -/
theorem looErrorEst_def {p : ℕ} (R : Matrix (Fin p) (Fin p) ℂ) :
    looErrorEst R = Real.sqrt (looErrorEstSq R) := by rfl

/-- Squaring `looErrorEst` recovers `looErrorEstSq`. -/
@[simp]
theorem looErrorEst_sq {p : ℕ} (R : Matrix (Fin p) (Fin p) ℂ) :
    looErrorEst R ^ 2 = looErrorEstSq R :=
  Real.sq_sqrt (looErrorEstSq_nonneg R)

/-- Squared Girard–Hutchinson norm estimate `N̂orm² = (1 / p) ‖Y‖_F²` (Appendix C.1.3,
eq. `eq:norm_est`). -/
def normEstSq {m : Type*} [Fintype m] {p : ℕ} (Y : Matrix m (Fin p) ℂ) : ℝ :=
  (1 / (p : ℝ)) * Matrix.matrixFrobNorm Y ^ 2

/-- Definitional unfolding of `normEstSq`. -/
theorem normEstSq_def {m : Type*} [Fintype m] {p : ℕ} (Y : Matrix m (Fin p) ℂ) :
    normEstSq Y = (1 / (p : ℝ)) * Matrix.matrixFrobNorm Y ^ 2 := by rfl

/-- Nonnegativity of `normEstSq`. -/
theorem normEstSq_nonneg {m : Type*} [Fintype m] {p : ℕ} (Y : Matrix m (Fin p) ℂ) :
    0 ≤ normEstSq Y := by
  rw [normEstSq_def]; positivity

/-- Girard–Hutchinson norm estimate `N̂orm = (1 / √p) ‖Y‖_F` (eq. `eq:norm_est`). -/
def normEst {m : Type*} [Fintype m] {p : ℕ} (Y : Matrix m (Fin p) ℂ) : ℝ :=
  (1 / Real.sqrt (p : ℝ)) * Matrix.matrixFrobNorm Y

/-- Definitional unfolding of `normEst`. -/
theorem normEst_def {m : Type*} [Fintype m] {p : ℕ} (Y : Matrix m (Fin p) ℂ) :
    normEst Y = (1 / Real.sqrt (p : ℝ)) * Matrix.matrixFrobNorm Y := by rfl

/-- Squaring `normEst` recovers `normEstSq`. -/
@[simp]
theorem normEst_sq {m : Type*} [Fintype m] {p : ℕ} (Y : Matrix m (Fin p) ℂ) :
    normEst Y ^ 2 = normEstSq Y := by
  rw [normEst_def, normEstSq_def, mul_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p),
    one_div]

end Estimators

end Papers.arxiv_2504_06475

end

end
