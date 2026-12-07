module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.RepresentationTheory.SU2.ConjugacyClasses

/-!
# Matrix Notation, Rotation Group Metrics, and Rodrigues' Formula

This module formalizes under standard Lean axioms the foundational matrix definitions and
identities, Riemannian geodesic and chordal metrics on special orthogonal groups, and Rodrigues'
rotation formula from P. D. Ledger, W. R. B. Lionheart, and J. Elgy, *"How far are two symmetric
matrices from commuting? With an application to object characterisation and identification in metal
detection"* (`arXiv:2502.13038v1`).

## Main declarations

* **Frobenius inner product, commutator, spectral radius, operator norm, and deviatoric part**:
  - `Papers.arxiv_2502_13038.trace_mul_transpose_eq_frobenius_inner`,
    `Papers.arxiv_2502_13038.frobenius_norm_eq_sqrt_trace_mul_transpose`,
    `Papers.arxiv_2502_13038.frobenius_norm_sq_eq_sum_sq`: Frobenius trace and entrywise
    identities.
  - `Papers.arxiv_2502_13038.matrixCommutator`: matrix commutator `[A, B] = A * B - B * A`,
    vanishing criteria, diagonal/scalar/shared-eigenbasis commutativity, and skew-symmetry for
    symmetric matrices.
  - `Papers.arxiv_2502_13038.symmSpectralRadius`,
    `Papers.arxiv_2502_13038.norm_toEuclideanCLM_eq_symmSpectralRadius`,
    `Papers.arxiv_2502_13038.norm_toEuclideanCLM_eq_sqrt_sup_eigenvalues_transpose_mul_self`:
    spectral radius of symmetric matrices and Euclidean operator norm identities.
  - `Papers.arxiv_2502_13038.deviatoric3`: `3 × 3` deviatoric part `A - (tr(A) / 3) • 1`,
    tracelessness, and symmetry preservation.
  - `Papers.arxiv_2502_13038.trace_mul_cycle3`,
    `Papers.arxiv_2502_13038.frobenius_norm_sq_eq_sum_eigenvalues₀_sq`,
    `Papers.arxiv_2502_13038.frobenius_norm_specialOrthogonal_mul`,
    `Papers.arxiv_2502_13038.frobenius_norm_mul_specialOrthogonal`: cyclic trace, eigenvalue sum
    of squares, and orthogonal Frobenius invariance.
* **Rodrigues' rotation formula, Riemannian geodesic metric `d_R`, and chordal metric `d_F`**:
  - `Papers.arxiv_2502_13038.frobenius_norm_sq_crossProductMatrix`,
    `Papers.arxiv_2502_13038.crossProductMatrix_sq_of_unit`,
    `Papers.arxiv_2502_13038.crossProductMatrix_pow_three_of_unit`,
    `Papers.arxiv_2502_13038.charpoly_crossProductMatrix`: algebraic and spectral properties of
    the skew-symmetric cross-product matrix `TauCeti.crossProductMatrix ℝ k`.
  - `Papers.arxiv_2502_13038.exp_smul_crossProductMatrix`,
    `Papers.arxiv_2502_13038.exists_unit_axis_angle_exp_eq`: Rodrigues' rotation formula,
    membership in `SO(3)`, trace `1 + 2 cos θ`, and surjectivity onto `SO(3)` for `θ ∈ [0, π]`.
  - `Papers.arxiv_2502_13038.riemannianDistSO3`: Riemannian geodesic distance on `SO(3)`,
    logarithm-norm infimum characterization, involution non-uniqueness at `θ = π`, all four metric
    axioms (including the triangle inequality via the double cover `SU(2) → SO(3)` and spherical
    angles on `S³`), and bi-invariance plus `O(3)` conjugation invariance.
  - `Papers.arxiv_2502_13038.chordalDistSOn`: chordal Frobenius distance on `SO(n)`, all metric
    axioms, bi-invariance, non-membership of open chordal segments in `SO(n)`, `SO(3)` identities
    `d_F² = 6 - 2 tr(Q_A Q_Bᵀ) = 4(1 - cos d_R)` and `d_F = 2√2 sin(d_R / 2)`, and cubic
    small-angle error bound `|d_F / √2 - d_R| ≤ d_R³ / 24`.

## Source correspondence

Corresponds to `mptnumanalpaperv8.tex` (`arXiv:2502.13038v1`):
* Section 2 (lines 141–164): Frobenius inner product and norm, commutator
  `[A, B]`, spectral radius `ρ(A)`, operator norm `‖T‖_{op}`, deviatoric part `dev(A)`, cyclic
  trace, sum of squared eigenvalues, and `SO(n)`/`O(n)` Frobenius invariance.
* Section 3, introductory properties and metric axioms (lines 170–185):
  commutator vanishing, diagonal/identity/zero/shared-eigenbasis commutativity, and metric axioms.
* Section 3.1 (lines 187–219): cross-product
  matrix `K`, Rodrigues' rotation formula (eq. 1), Riemannian geodesic distance `d_R`, involution
  non-uniqueness at `θ = π`, chordal distance `d_F`, small-angle comparison, and bi-invariance
  (plus Section 3.4 line 545 complex eigenvalues `{0, ±i}` of unit-axis `K`).

## Formalization Notes

None in the sections formalized by this module (see companion eigensystem module and
`README.md#formalization-notes` for Appendix A).
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2502_13038

/-! ### Section 2: Matrix spaces, Frobenius norm, commutator, operator norm, and deviatoric part -/

private lemma isHermitian_iff_isSymm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.IsHermitian ↔ A.IsSymm := by
  rw [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The Frobenius inner product of `n × n` real matrices equals `(A * Bᵀ).trace`. -/
theorem trace_mul_transpose_eq_frobenius_inner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * Bᵀ).trace = ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

/-- The squared Frobenius norm of an `n × n` real matrix is the sum of its squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

/-- The squared Frobenius norm of an `n × n` real matrix equals `(A * Aᵀ).trace`. -/
private lemma frobenius_norm_sq_eq_trace_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  rw [trace_mul_transpose_eq_frobenius_inner, real_inner_self_eq_norm_sq]

/-- The Frobenius norm of an `n × n` real matrix equals `Real.sqrt (A * Aᵀ).trace`. -/
theorem frobenius_norm_eq_sqrt_trace_mul_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ = Real.sqrt (A * Aᵀ).trace := by
  rw [← frobenius_norm_sq_eq_trace_mul_transpose, Real.sqrt_sq (norm_nonneg A)]

/-- The commutator `[A, B] = A * B - B * A` of two `n × n` real matrices. -/
def matrixCommutator {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A * B - B * A

/-- Unfolding equation for `matrixCommutator`. -/
theorem matrixCommutator_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixCommutator A B = A * B - B * A :=
  (rfl)

/-- Entrywise evaluation of `matrixCommutator`. -/
@[simp, grind =]
theorem matrixCommutator_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    matrixCommutator A B i j = (A * B) i j - (B * A) i j :=
  (rfl)

/-- Two matrices commute if and only if their commutator vanishes. -/
theorem matrixCommutator_eq_zero_iff_commute {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixCommutator A B = 0 ↔ Commute A B := by
  rw [matrixCommutator_def, sub_eq_zero, commute_iff_eq]

/-- Every matrix has zero commutator with itself. -/
@[simp]
theorem matrixCommutator_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixCommutator A A = 0 :=
  sub_self (A * A)

/-- Any two diagonal matrices have zero commutator. -/
theorem matrixCommutator_diag {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsDiag) (hB : B.IsDiag) :
    matrixCommutator A B = 0 := by
  rw [matrixCommutator_eq_zero_iff_commute, ← hA.diagonal_diag, ← hB.diagonal_diag]
  change Matrix.diagonal A.diag * Matrix.diagonal B.diag =
    Matrix.diagonal B.diag * Matrix.diagonal A.diag
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact mul_comm _ _

/-- Any matrix has zero commutator with the identity matrix on the right. -/
@[simp]
theorem matrixCommutator_one_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixCommutator A 1 = 0 := by
  simp [matrixCommutator_def]

/-- Any matrix has zero commutator with the identity matrix on the left. -/
@[simp]
theorem matrixCommutator_one_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixCommutator 1 A = 0 := by
  simp [matrixCommutator_def]

/-- Any matrix has zero commutator with the zero matrix on the right. -/
@[simp]
theorem matrixCommutator_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixCommutator A 0 = 0 := by
  simp [matrixCommutator_def]

/-- Any matrix has zero commutator with the zero matrix on the left. -/
@[simp]
theorem matrixCommutator_zero_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixCommutator 0 A = 0 := by
  simp [matrixCommutator_def]

/-- Swapping the arguments negates `matrixCommutator`. -/
theorem matrixCommutator_swap {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matrixCommutator B A = -matrixCommutator A B := by
  rw [matrixCommutator_def, matrixCommutator_def, neg_sub]

/-- Every matrix commutator has trace zero. -/
@[simp]
theorem trace_matrixCommutator {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (matrixCommutator A B).trace = 0 := by
  rw [matrixCommutator_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- The commutator of two real symmetric (Hermitian) matrices is skew-symmetric. -/
theorem transpose_matrixCommutator_of_isHermitian {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (matrixCommutator A B)ᵀ = -matrixCommutator A B := by
  have hAs : Aᵀ = A := (isHermitian_iff_isSymm A).mp hA
  have hBs : Bᵀ = B := (isHermitian_iff_isSymm B).mp hB
  rw [matrixCommutator_def, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hAs, hBs, neg_sub]

/-- Two matrices diagonalized by the same orthogonal matrix commute. -/
theorem matrixCommutator_eq_zero_of_shared_orthogonal_diag {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (d₁ d₂ : Fin n → ℝ) :
    matrixCommutator (Qᵀ * Matrix.diagonal d₁ * Q) (Qᵀ * Matrix.diagonal d₂ * Q) = 0 := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hmul (a b : Fin n → ℝ) :
      (Qᵀ * Matrix.diagonal a * Q) * (Qᵀ * Matrix.diagonal b * Q) =
        Qᵀ * Matrix.diagonal (fun i ↦ a i * b i) * Q := by
    calc
      (Qᵀ * Matrix.diagonal a * Q) * (Qᵀ * Matrix.diagonal b * Q)
          = Qᵀ * Matrix.diagonal a * (Q * Qᵀ) * Matrix.diagonal b * Q := by
            simp only [Matrix.mul_assoc]
      _ = Qᵀ * (Matrix.diagonal a * Matrix.diagonal b) * Q := by
            rw [hQQ, Matrix.mul_one, Matrix.mul_assoc Qᵀ]
      _ = Qᵀ * Matrix.diagonal (fun i ↦ a i * b i) * Q := by
            rw [Matrix.diagonal_mul_diagonal]
  rw [matrixCommutator_def, hmul, hmul]
  have hcomm : (fun i ↦ d₁ i * d₂ i) = (fun i ↦ d₂ i * d₁ i) := funext fun _ ↦ mul_comm _ _
  rw [hcomm, sub_self]

/-- The spectral radius `ρ(A) = max_i |λ_i(A)|` of a real symmetric `n × n` matrix `A`
(taking the value `0` when `n = 0`). -/
def symmSpectralRadius {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) : ℝ :=
  if h : (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).Nonempty then
    Finset.univ.sup' h fun i ↦ |hA.eigenvalues₀ i|
  else 0

/-- Unfolding equation for `symmSpectralRadius`. -/
theorem symmSpectralRadius_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    symmSpectralRadius hA =
      if h : (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).Nonempty then
        Finset.univ.sup' h fun i ↦ |hA.eigenvalues₀ i|
      else 0 :=
  (rfl)

/-- For `n ≠ 0`, `symmSpectralRadius hA` is the maximum of `|hA.eigenvalues₀ i|`. -/
theorem symmSpectralRadius_eq_sup' {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    symmSpectralRadius hA =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ |hA.eigenvalues₀ i| := by
  have hne : (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).Nonempty := Finset.univ_nonempty
  rw [symmSpectralRadius_def]
  simp [hne]

/-- `symmSpectralRadius hA` is always nonnegative. -/
theorem symmSpectralRadius_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    0 ≤ symmSpectralRadius hA := by
  rw [symmSpectralRadius_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (abs_nonneg (hA.eigenvalues₀ i)).trans
      (Finset.le_sup' (fun j ↦ |hA.eigenvalues₀ j|) hi)
  · exact le_rfl

/-- Every ordered eigenvalue of `A` is bounded in absolute value by `symmSpectralRadius hA`. -/
theorem abs_eigenvalues₀_le_symmSpectralRadius {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin (Fintype.card (Fin n))) :
    |hA.eigenvalues₀ i| ≤ symmSpectralRadius hA := by
  have hne : (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).Nonempty :=
    ⟨i, Finset.mem_univ i⟩
  rw [symmSpectralRadius_def]
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j ↦ |hA.eigenvalues₀ j|) (Finset.mem_univ i)

/-- Every eigenvalue `hA.eigenvalues i` is bounded in absolute value by `symmSpectralRadius hA`. -/
theorem abs_eigenvalues_le_symmSpectralRadius {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    |hA.eigenvalues i| ≤ symmSpectralRadius hA :=
  abs_eigenvalues₀_le_symmSpectralRadius hA _

private lemma norm_toEuclideanCLM_unitary_le_one {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  · rw [Matrix.l2_opNorm_toEuclideanCLM]
    have hmul : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)
    have hsq : ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ * ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hmul]
      exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (U : Matrix (Fin n) (Fin n) ℝ))]

/-- The Euclidean operator norm of a real symmetric `n × n` matrix equals its spectral radius. -/
theorem norm_toEuclideanCLM_eq_symmSpectralRadius {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ = symmSpectralRadius hA := by
  let φ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
  let U := hA.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal hA.eigenvalues
  have hspec : A = (U : Matrix (Fin n) (Fin n) ℝ) * D *
      ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hDA : D = ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *
      A * (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [U, D, Unitary.conjStarAlgAut_star_apply] using
      (hA.conjStarAlgAut_star_eigenvectorUnitary).symm
  have hAD : ‖φ A‖ = ‖φ D‖ := by
    apply le_antisymm
    · rw [hspec, map_mul, map_mul]
      have h1 := norm_mul_le (φ U * φ D) (φ (star U : Matrix.unitaryGroup (Fin n) ℝ))
      have h2 := norm_mul_le (φ U) (φ D)
      have hu1 := norm_toEuclideanCLM_unitary_le_one U
      have hu2 := norm_toEuclideanCLM_unitary_le_one (star U)
      nlinarith [norm_nonneg (φ U * φ D), norm_nonneg (φ D)]
    · rw [hDA, map_mul, map_mul]
      have h1 := norm_mul_le (φ (star U : Matrix.unitaryGroup (Fin n) ℝ) * φ A) (φ U)
      have h2 := norm_mul_le (φ (star U : Matrix.unitaryGroup (Fin n) ℝ)) (φ A)
      have hu1 := norm_toEuclideanCLM_unitary_le_one U
      have hu2 := norm_toEuclideanCLM_unitary_le_one (star U)
      nlinarith [norm_nonneg (φ (star U : Matrix.unitaryGroup (Fin n) ℝ) * φ A), norm_nonneg (φ A)]
  have hD : ‖φ D‖ = ‖hA.eigenvalues‖ := by
    open scoped Matrix.Norms.L2Operator in
    · rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  rw [hAD, hD]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (symmSpectralRadius_nonneg hA)).mpr fun i ↦ ?_
    simpa only [Real.norm_eq_abs] using abs_eigenvalues_le_symmSpectralRadius hA i
  · rw [symmSpectralRadius_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun j _ ↦ ?_
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
      have hj : hA.eigenvalues₀ j = hA.eigenvalues (e j) := by
        simp [Matrix.IsHermitian.eigenvalues, e]
      rw [hj, ← Real.norm_eq_abs]
      exact norm_le_pi_norm hA.eigenvalues (e j)
    · exact norm_nonneg _

/-- For every real square matrix `A`, `Aᵀ * A` is Hermitian (symmetric). -/
theorem isHermitian_transpose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Aᵀ * A).IsHermitian := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.isHermitian_conjTranspose_mul_self A

/-- Every eigenvalue of `Aᵀ * A` is nonnegative. -/
theorem eigenvalues₀_transpose_mul_self_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin n))) :
    0 ≤ (isHermitian_transpose_mul_self A).eigenvalues₀ i := by
  let hAtA := isHermitian_transpose_mul_self A
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hi : hAtA.eigenvalues₀ i = hAtA.eigenvalues (e i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rw [hi, hAtA.eigenvalues_eq]
  simp only [star_trivial, RCLike.re_to_real]
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- For `n ≠ 0`, the Euclidean operator norm of any `n × n` real matrix `A` equals
`Real.sqrt (max_i λ_i(Aᵀ * A))`. -/
theorem norm_toEuclideanCLM_eq_sqrt_sup_eigenvalues_transpose_mul_self {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ =
      Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
        (isHermitian_transpose_mul_self A).eigenvalues₀) := by
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Aᵀ * A)‖ := by
    open scoped Matrix.Norms.L2Operator in
    · rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM, sq,
        ← Matrix.l2_opNorm_conjTranspose_mul_self,
        Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [norm_toEuclideanCLM_eq_symmSpectralRadius (isHermitian_transpose_mul_self A),
    symmSpectralRadius_eq_sup'] at hsq
  have hsup_abs :
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦
        |(isHermitian_transpose_mul_self A).eigenvalues₀ i|) =
        Finset.univ.sup' Finset.univ_nonempty
          (isHermitian_transpose_mul_self A).eigenvalues₀ := by
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    exact abs_of_nonneg (eigenvalues₀_transpose_mul_self_nonneg A i)
  rw [hsup_abs] at hsq
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The deviatoric part `dev(A) = A - (tr(A) / 3) • 1` of a `3 × 3` real matrix `A`. -/
def deviatoric3 (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  A - (A.trace / 3) • 1

/-- Unfolding equation for `deviatoric3`. -/
theorem deviatoric3_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    deviatoric3 A = A - (A.trace / 3) • 1 :=
  (rfl)

/-- Entrywise evaluation of `deviatoric3`. -/
@[simp, grind =]
theorem deviatoric3_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    deviatoric3 A i j = A i j - if i = j then A.trace / 3 else 0 := by
  simp [deviatoric3_def, Matrix.one_apply]

/-- The deviatoric part of any `3 × 3` real matrix has trace zero. -/
@[simp]
theorem trace_deviatoric3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (deviatoric3 A).trace = 0 := by
  rw [deviatoric3_def, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- `deviatoric3` preserves Hermitian symmetry (`A.IsHermitian`). -/
theorem IsHermitian.deviatoric3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    (deviatoric3 A).IsHermitian := by
  rw [isHermitian_iff_isSymm, Matrix.IsSymm, deviatoric3_def, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, ((isHermitian_iff_isSymm A).mp hA).eq]

/-- Cyclic invariance of the trace of a triple matrix product: `tr(A B C) = tr(B C A)`. -/
theorem trace_mul_cycle3 {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    (A * B * C).trace = (B * C * A).trace := by
  rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]

/-- For a real symmetric `n × n` matrix `A`, `‖A‖ ^ 2` equals the sum of its squared eigenvalues. -/
theorem frobenius_norm_sq_eq_sum_eigenvalues₀_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = ∑ i, (hA.eigenvalues₀ i) ^ 2 := by
  have hAs : Aᵀ = A := (isHermitian_iff_isSymm A).mp hA
  rw [frobenius_norm_sq_eq_trace_mul_transpose, hAs]
  let U := hA.eigenvectorUnitary
  have hUU : (U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.2)
  have hspec : A = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
      (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hA.spectral_theorem
  have hsq : A * A = (U : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i ↦ (hA.eigenvalues i) ^ 2) * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
    calc
      A * A = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hA.eigenvalues *
          ((U : Matrix (Fin n) (Fin n) ℝ)ᴴ * (U : Matrix (Fin n) (Fin n) ℝ)) *
          Matrix.diagonal hA.eigenvalues * (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) *
          (Matrix.diagonal hA.eigenvalues * Matrix.diagonal hA.eigenvalues) *
          (U : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
        rw [hUU, Matrix.mul_one, Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) ℝ)]
      _ = _ := by
        rw [Matrix.diagonal_mul_diagonal]
        simp only [sq]
  rw [hsq, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  exact Fintype.sum_equiv e (fun i ↦ (hA.eigenvalues i) ^ 2) (fun j ↦ (hA.eigenvalues₀ j) ^ 2)
    fun _ ↦ rfl

/-- Left multiplication by an orthogonal matrix preserves the Frobenius norm. -/
@[simp]
theorem frobenius_norm_orthogonal_mul {n : ℕ} (U : Matrix.orthogonalGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖U.1 * A‖ = ‖A‖ := by
  have hUU : U.1ᵀ * U.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
  rw [frobenius_norm_eq_sqrt_trace_mul_transpose, frobenius_norm_eq_sqrt_trace_mul_transpose]
  congr 1
  rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm U.1,
    Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]

/-- Right multiplication by an orthogonal matrix preserves the Frobenius norm. -/
@[simp]
theorem frobenius_norm_mul_orthogonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖A * U.1‖ = ‖A‖ := by
  have hUU : U.1 * U.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp U.2
  rw [frobenius_norm_eq_sqrt_trace_mul_transpose, frobenius_norm_eq_sqrt_trace_mul_transpose]
  congr 1
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.1, hUU, Matrix.one_mul]

/-- Left multiplication by a rotation matrix in `SO(n)` preserves the Frobenius norm. -/
@[simp]
theorem frobenius_norm_specialOrthogonal_mul {n : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖U.1 * A‖ = ‖A‖ :=
  frobenius_norm_orthogonal_mul ⟨U.1, U.2.1⟩ A

/-- Right multiplication by a rotation matrix in `SO(n)` preserves the Frobenius norm. -/
@[simp]
theorem frobenius_norm_mul_specialOrthogonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ‖A * U.1‖ = ‖A‖ :=
  frobenius_norm_mul_orthogonal A ⟨U.1, U.2.1⟩

/-! ### Section 3.1: Cross-product matrix, Rodrigues' formula, Riemannian and chordal metrics -/

/-- The squared Frobenius norm of `TauCeti.crossProductMatrix ℝ k` equals `2 * (k ⬝ᵥ k)`. -/
theorem frobenius_norm_sq_crossProductMatrix (k : Fin 3 → ℝ) :
    ‖TauCeti.crossProductMatrix ℝ k‖ ^ 2 = 2 * (k ⬝ᵥ k) := by
  rw [frobenius_norm_sq_eq_sum_sq, TauCeti.crossProductMatrix_apply]
  simp only [Fin.sum_univ_three, dotProduct]
  simp
  ring

/-- For a unit axis `k` (`k ⬝ᵥ k = 1`), `(1 / √2) * ‖TauCeti.crossProductMatrix ℝ k‖ = 1`. -/
theorem inv_sqrt_two_mul_norm_crossProductMatrix {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    (1 / Real.sqrt 2) * ‖TauCeti.crossProductMatrix ℝ k‖ = 1 := by
  have hnorm : ‖TauCeti.crossProductMatrix ℝ k‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_crossProductMatrix, hk, mul_one]
  rw [hnorm, one_div, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]

/-- General square identity `(û) ^ 2 = -(k ⬝ᵥ k) • 1 + vecMulVec k k`. -/
theorem crossProductMatrix_sq (k : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ k) ^ 2 = -(k ⬝ᵥ k) • 1 + Matrix.vecMulVec k k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_three, TauCeti.crossProductMatrix_apply,
      dotProduct, Matrix.vecMulVec_apply] <;>
    ring

/-- For a unit axis `k` (`k ⬝ᵥ k = 1`),
`(TauCeti.crossProductMatrix ℝ k) ^ 2 = -1 + vecMulVec k k`. -/
theorem crossProductMatrix_sq_of_unit {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    (TauCeti.crossProductMatrix ℝ k) ^ 2 = -1 + Matrix.vecMulVec k k := by
  rw [crossProductMatrix_sq, hk, neg_smul, one_smul]

/-- General cubic identity `(û) ^ 3 = -(k ⬝ᵥ k) • û`. -/
theorem crossProductMatrix_pow_three (k : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ k) ^ 3 = -(k ⬝ᵥ k) • TauCeti.crossProductMatrix ℝ k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, pow_zero, Matrix.mul_apply, Fin.sum_univ_three,
      TauCeti.crossProductMatrix_apply, dotProduct] <;>
    ring

/-- For a unit axis `k` (`k ⬝ᵥ k = 1`), `(TauCeti.crossProductMatrix ℝ k) ^ 3 = -û`. -/
theorem crossProductMatrix_pow_three_of_unit {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    (TauCeti.crossProductMatrix ℝ k) ^ 3 = -TauCeti.crossProductMatrix ℝ k := by
  rw [crossProductMatrix_pow_three, hk, neg_smul, one_smul]

/-- Every `3 × 3` skew-symmetric real matrix `Ω` (`Ωᵀ = -Ω`) is the cross-product matrix of
`![Ω 2 1, Ω 0 2, Ω 1 0]`. -/
theorem eq_crossProductMatrix_of_transpose_eq_neg {Ω : Matrix (Fin 3) (Fin 3) ℝ}
    (hΩ : Ωᵀ = -Ω) :
    Ω = TauCeti.crossProductMatrix ℝ ![Ω 2 1, Ω 0 2, Ω 1 0] := by
  have hentry (i j : Fin 3) : Ω j i = -Ω i j := by
    simpa using congrFun (congrFun hΩ i) j
  rw [TauCeti.crossProductMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith [hentry 0 0, hentry 1 1, hentry 2 2,
    hentry 1 0, hentry 0 2, hentry 2 1]

/-- Conjugating `TauCeti.crossProductMatrix ℝ k` by a rotation `P ∈ SO(3)` yields
`TauCeti.crossProductMatrix ℝ (P.1 *ᵥ k)`. -/
theorem conj_crossProductMatrix_of_mem_specialOrthogonalGroup
    (P : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : Fin 3 → ℝ) :
    P.1 * TauCeti.crossProductMatrix ℝ k * P.1ᵀ =
      TauCeti.crossProductMatrix ℝ (P.1 *ᵥ k) := by
  have hPP : P.1 * P.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp P.2.1
  refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
  simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec]
  rw [← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup P.2, Matrix.mulVec_mulVec,
    hPP, Matrix.one_mulVec]

/-- The characteristic polynomial of `TauCeti.crossProductMatrix ℝ k` equals
`X ^ 3 + C (k ⬝ᵥ k) * X`. -/
theorem charpoly_crossProductMatrix (k : Fin 3 → ℝ) :
    (TauCeti.crossProductMatrix ℝ k).charpoly =
      Polynomial.X ^ 3 + Polynomial.C (k ⬝ᵥ k) * Polynomial.X := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, TauCeti.crossProductMatrix_apply, dotProduct,
    Fin.sum_univ_three]
  simp
  ring

/-- For a unit axis `k` (`k ⬝ᵥ k = 1`), the complex roots of the characteristic polynomial of
`TauCeti.crossProductMatrix ℝ k` are precisely `0`, `Complex.I`, and `-Complex.I`. -/
theorem isRoot_charpoly_crossProductMatrix_complex_iff {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1)
    (z : ℂ) :
    ((TauCeti.crossProductMatrix ℝ k).charpoly.map (algebraMap ℝ ℂ)).IsRoot z ↔
      z = 0 ∨ z = Complex.I ∨ z = -Complex.I := by
  rw [charpoly_crossProductMatrix, hk, Polynomial.IsRoot.def]
  simp only [Polynomial.eval_map, Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, map_one, one_mul]
  have hfac : z ^ 3 + z = z * (z - Complex.I) * (z + Complex.I) := by
    calc
      z ^ 3 + z = z ^ 3 - z * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = z * (z - Complex.I) * (z + Complex.I) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

private lemma exp_add_neg_self {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp M * NormedSpace.exp (-M) = 1 := by
  have hcomm : Commute M (-M) := by
    change M * (-M) = (-M) * M
    rw [Matrix.mul_neg, Matrix.neg_mul]
  rw [← Matrix.exp_add_of_commute M (-M) hcomm, add_neg_cancel, NormedSpace.exp_zero]

/-- **Rodrigues' rotation formula**: for a unit vector `k : Fin 3 → ℝ` (`k ⬝ᵥ k = 1`) and angle
`θ : ℝ`, `exp(θ • K) = 1 + sin θ • K + (1 - cos θ) • K ^ 2`. -/
theorem exp_smul_crossProductMatrix {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k) =
      1 + Real.sin θ • TauCeti.crossProductMatrix ℝ k +
        (1 - Real.cos θ) • (TauCeti.crossProductMatrix ℝ k) ^ 2 := by
  open scoped Matrix.Norms.Operator in
  · let K := TauCeti.crossProductMatrix ℝ k
    have hK3 : K ^ 3 = -K := crossProductMatrix_pow_three_of_unit hk
    let f : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ 1 + Real.sin t • K + (1 - Real.cos t) • K ^ 2
    let g : ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
      fun t ↦ NormedSpace.exp (t • (-K)) * f t
    have hf_deriv : ∀ t : ℝ, HasDerivAt f (K * f t) t := fun t ↦ by
      have hd1 : HasDerivAt (fun _ : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 t :=
        hasDerivAt_const t 1
      have hd2 : HasDerivAt (fun u : ℝ ↦ Real.sin u • K) (Real.cos t • K) t :=
        (Real.hasDerivAt_sin t).smul_const K
      have hd3 : HasDerivAt (fun u : ℝ ↦ (1 - Real.cos u) • K ^ 2)
          ((0 - -Real.sin t) • K ^ 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).smul_const (K ^ 2)
      refine ((hd1.add hd2).add hd3).congr_deriv ?_
      have hKf : K * f t = Real.cos t • K + Real.sin t • K ^ 2 := by
        simp only [f, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
        have hKK2 : K * K ^ 2 = -K := by rw [← pow_succ', hK3]
        rw [← sq, hKK2, smul_neg]
        ext i j; simp; ring
      rw [zero_add, zero_sub, neg_neg, hKf]
    have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
      have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • (-K)))
          (NormedSpace.exp (t • (-K)) * (-K)) t :=
        hasDerivAt_exp_smul_const (-K) t
      refine (hexp.mul (hf_deriv t)).congr_deriv ?_
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
    have hconst :=
      is_const_of_deriv_eq_zero (fun t ↦ (hg_deriv t).differentiableAt)
        (fun t ↦ (hg_deriv t).deriv)
    have hgt : NormedSpace.exp (θ • (-K)) * f θ = 1 :=
      (hconst θ 0).trans (by simp [g, f])
    have hexp_mul : NormedSpace.exp (θ • K) * NormedSpace.exp (θ • (-K)) = 1 := by
      rw [smul_neg]
      exact exp_add_neg_self (θ • K)
    calc
      NormedSpace.exp (θ • K) = NormedSpace.exp (θ • K) * (NormedSpace.exp (θ • (-K)) * f θ) := by
        rw [hgt, Matrix.mul_one]
      _ = (NormedSpace.exp (θ • K) * NormedSpace.exp (θ • (-K))) * f θ := by
        rw [Matrix.mul_assoc]
      _ = f θ := by
        rw [hexp_mul, Matrix.one_mul]

/-- The matrix exponential of any `n × n` real skew-symmetric matrix lies in `SO(n)`. -/
theorem exp_mem_specialOrthogonalGroup_of_transpose_eq_neg {n : ℕ}
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ωᵀ = -Ω) :
    NormedSpace.exp Ω ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have horth : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ = -M →
      NormedSpace.exp M ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun M hM ↦ by
    rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hM]
    exact exp_add_neg_self M
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨horth Ω hΩ, ?_⟩
  let H := NormedSpace.exp ((1 / 2 : ℝ) • Ω)
  have hH_orth : H ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    horth _ (by rw [transpose_smul, hΩ, smul_neg])
  have hsq : NormedSpace.exp Ω = H * H := by
    have hsum : Ω = (1 / 2 : ℝ) • Ω + (1 / 2 : ℝ) • Ω := by ext i j; simp; ring
    conv_lhs => rw [hsum]
    exact Matrix.exp_add_of_commute _ _ rfl
  rw [hsq, Matrix.det_mul]
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hH_orth with hd | hd <;> simp [hd]

/-- For a unit vector `k : Fin 3 → ℝ` and angle `θ : ℝ`, `exp(θ • K)` lies in `SO(3)`. -/
theorem exp_smul_crossProductMatrix_mem_specialOrthogonalGroup (k : Fin 3 → ℝ) (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k) ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  exp_mem_specialOrthogonalGroup_of_transpose_eq_neg
    (by rw [transpose_smul, TauCeti.transpose_crossProductMatrix, smul_neg])

/-- Trace of Rodrigues' rotation matrix: for `k ⬝ᵥ k = 1`,
`tr(exp(θ • K)) = 1 + 2 * cos θ`. -/
theorem trace_exp_smul_crossProductMatrix {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) (θ : ℝ) :
    (NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k)).trace = 1 + 2 * Real.cos θ := by
  rw [exp_smul_crossProductMatrix hk θ, crossProductMatrix_sq_of_unit hk,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_one, Fintype.card_fin]
  have htrK : (TauCeti.crossProductMatrix ℝ k).trace = 0 := by
    rw [TauCeti.crossProductMatrix_apply, Matrix.trace_fin_three]; simp
  have htr_outer : (Matrix.vecMulVec k k).trace = 1 := by
    rw [← hk]; simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
  rw [htrK, htr_outer]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

private lemma neg_mem_su2 (g : TauCeti.SU2) :
    -(g : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp g.2
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul_neg]
    exact Matrix.mem_unitaryGroup_iff.mp hu
  · rw [Matrix.det_neg, Fintype.card_fin, even_two.neg_one_pow, one_mul, hdet]

private def su2Neg (g : TauCeti.SU2) : TauCeti.SU2 :=
  ⟨-(g : Matrix (Fin 2) (Fin 2) ℂ), neg_mem_su2 g⟩

private lemma toSO3_su2Neg (g : TauCeti.SU2) :
    TauCeti.SU2.toSO3 (su2Neg g) = TauCeti.SU2.toSO3 g := by
  have hm1 : TauCeti.SU2.toSO3 (su2Neg 1) = 1 :=
    (TauCeti.SU2.toSO3_eq_one_iff (su2Neg 1)).mpr (Or.inr rfl)
  have hmul : su2Neg g = su2Neg 1 * g := Subtype.ext (by simp [su2Neg])
  rw [hmul, map_mul, hm1, one_mul]

private lemma coe_toSO3_torusExp_eq_exp (α : ℝ) :
    (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp α) : Matrix (Fin 3) (Fin 3) ℝ) =
      NormedSpace.exp ((2 * α) • TauCeti.crossProductMatrix ℝ ![0, 0, -1]) := by
  have hk : (![0, 0, (-1 : ℝ)] ⬝ᵥ ![0, 0, (-1 : ℝ)]) = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hz : ((Circle.exp α : ℂ) ^ 2) = Circle.exp (2 * α) := by
    rw [two_mul, Circle.exp_add, Circle.coe_mul, sq]
  have hre : ((Circle.exp (2 * α) : ℂ)).re = Real.cos (2 * α) := by
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
      Complex.exp_ofReal_mul_I_re (2 * α)
  have him : ((Circle.exp (2 * α) : ℂ)).im = Real.sin (2 * α) := by
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
      Complex.exp_ofReal_mul_I_im (2 * α)
  rw [TauCeti.SU2.torusExp_def, TauCeti.SU2.coe_toSO3_torusHom, hz, hre, him,
    exp_smul_crossProductMatrix hk (2 * α), crossProductMatrix_sq_of_unit hk,
    TauCeti.crossProductMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Surjectivity of Rodrigues' parametrization**: every rotation `R ∈ SO(3)` can be written as
`exp(θ • K)` for a unit axis `k : Fin 3 → ℝ` (`k ⬝ᵥ k = 1`) and an angle `θ ∈ [0, π]`. -/
theorem exists_unit_axis_angle_exp_eq (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ k : Fin 3 → ℝ, k ⬝ᵥ k = 1 ∧ ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi,
      R.1 = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k) := by
  obtain ⟨g₀, hg₀⟩ := TauCeti.SU2.toSO3_surjective R
  let g : TauCeti.SU2 :=
    if 0 ≤ (Matrix.trace (g₀ : Matrix (Fin 2) (Fin 2) ℂ)).re then g₀ else su2Neg g₀
  have hg_toSO3 : TauCeti.SU2.toSO3 g = R := by
    dsimp [g]; split_ifs with h
    · exact hg₀
    · exact (toSO3_su2Neg g₀).trans hg₀
  have hg_re : 0 ≤ (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re := by
    dsimp [g]; split_ifs with h
    · exact h
    · simp only [su2Neg, Matrix.trace_neg, Complex.neg_re]; linarith
  obtain ⟨α, hα, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp_mem_Icc g
  have htr : Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) = 2 * (Real.cos α : ℂ) := by
    rw [TauCeti.SU2.trace_eq_of_isConj hconj, TauCeti.SU2.trace_torusExp]
  have hcos_nonneg : 0 ≤ Real.cos α := by
    have hre := congrArg Complex.re htr
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith
  have hα_le : α ≤ Real.pi / 2 := by
    by_contra hgt
    push Not at hgt
    have hneg : Real.cos α < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hα.2])
    linarith
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj.symm
  let P : Matrix.specialOrthogonalGroup (Fin 3) ℝ := TauCeti.SU2.toSO3 u
  have hR_conj : R = P * TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp α) * P⁻¹ := by
    rw [← hg_toSO3, ← hu, map_mul, map_mul, map_inv]
  let k₀ : Fin 3 → ℝ := ![0, 0, -1]
  have hk₀ : k₀ ⬝ᵥ k₀ = 1 := by simp [k₀, dotProduct, Fin.sum_univ_three]
  let k : Fin 3 → ℝ := P.1 *ᵥ k₀
  have hk : k ⬝ᵥ k = 1 := by
    rw [(Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp P.2.1) k₀ k₀, hk₀]
  refine ⟨k, hk, 2 * α, ⟨by linarith [hα.1], by linarith⟩, ?_⟩
  have hP_inv : (P⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1 = P.1ᵀ := rfl
  have hP_det : P.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp P.2).2
  have hP_unit : IsUnit P.1 := by
    rw [Matrix.isUnit_iff_isUnit_det, hP_det]
    exact isUnit_one
  have hP_nonsing_inv : P.1⁻¹ = P.1ᵀ :=
    Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp P.2.1)
  calc
    R.1 = P.1 * (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp α)).1 * P.1ᵀ := by
      rw [hR_conj, Submonoid.coe_mul, Submonoid.coe_mul, hP_inv]
    _ = P.1 * NormedSpace.exp ((2 * α) • TauCeti.crossProductMatrix ℝ k₀) * P.1⁻¹ := by
      rw [coe_toSO3_torusExp_eq_exp, hP_nonsing_inv]
    _ = NormedSpace.exp (P.1 * ((2 * α) • TauCeti.crossProductMatrix ℝ k₀) * P.1⁻¹) :=
      (Matrix.exp_conj P.1 _ hP_unit).symm
    _ = NormedSpace.exp ((2 * α) • (P.1 * TauCeti.crossProductMatrix ℝ k₀ * P.1ᵀ)) := by
      rw [hP_nonsing_inv, Matrix.mul_smul, Matrix.smul_mul]
    _ = NormedSpace.exp ((2 * α) • TauCeti.crossProductMatrix ℝ k) := by
      rw [conj_crossProductMatrix_of_mem_specialOrthogonalGroup]

/-- For every `R ∈ SO(3)`, its trace satisfies `-1 ≤ R.1.trace ≤ 3`. -/
theorem trace_specialOrthogonal_fin_three_mem_Icc
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1.trace ∈ Set.Icc (-1 : ℝ) 3 := by
  obtain ⟨k, hk, θ, -, hR⟩ := exists_unit_axis_angle_exp_eq R
  rw [hR, trace_exp_smul_crossProductMatrix hk]
  exact ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩

/-- The Riemannian geodesic distance `d_R(Q_A, Q_B) = arccos((tr(Q_A Q_Bᵀ) - 1) / 2)` on `SO(3)`. -/
def riemannianDistSO3 (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : ℝ :=
  Real.arccos (((QA.1 * QB.1ᵀ).trace - 1) / 2)

/-- Unfolding equation for `riemannianDistSO3`. -/
theorem riemannianDistSO3_def (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 QA QB = Real.arccos (((QA.1 * QB.1ᵀ).trace - 1) / 2) :=
  (rfl)

/-- Normalized trace bounds `-1 ≤ ((QA.1 * QB.1ᵀ).trace - 1) / 2 ≤ 1` for `QA, QB ∈ SO(3)`. -/
theorem normalized_trace_mul_transpose_mem_Icc
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (((QA.1 * QB.1ᵀ).trace - 1) / 2) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hmem : QA.1 * QB.1ᵀ = (QA * QB⁻¹).1 := rfl
  rw [hmem]
  obtain ⟨hlb, hub⟩ := trace_specialOrthogonal_fin_three_mem_Icc (QA * QB⁻¹)
  exact ⟨by linarith, by linarith⟩

/-- Range of `riemannianDistSO3`: `0 ≤ d_R(Q_A, Q_B) ≤ π`. -/
theorem riemannianDistSO3_mem_Icc (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 QA QB ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Nonnegativity of `riemannianDistSO3`. -/
theorem riemannianDistSO3_nonneg (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    0 ≤ riemannianDistSO3 QA QB :=
  Real.arccos_nonneg _

/-- Upper bound `riemannianDistSO3 QA QB ≤ π`. -/
theorem riemannianDistSO3_le_pi (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 QA QB ≤ Real.pi :=
  Real.arccos_le_pi _

/-- Cosine identity `cos(d_R(Q_A, Q_B)) = (tr(Q_A Q_Bᵀ) - 1) / 2`. -/
@[simp]
theorem cos_riemannianDistSO3 (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Real.cos (riemannianDistSO3 QA QB) = ((QA.1 * QB.1ᵀ).trace - 1) / 2 := by
  obtain ⟨hlb, hub⟩ := normalized_trace_mul_transpose_mem_Icc QA QB
  exact Real.cos_arccos hlb hub

/-- Evaluation of `riemannianDistSO3` on a Rodrigues rotation: if `QA.1 * QB.1ᵀ = exp(θ • K)` with
`k ⬝ᵥ k = 1` and `|θ| ≤ π`, then `riemannianDistSO3 QA QB = |θ|`. -/
theorem riemannianDistSO3_eq_abs_of_exp_smul_crossProductMatrix
    {QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ} {k : Fin 3 → ℝ} {θ : ℝ}
    (hk : k ⬝ᵥ k = 1) (hθ : |θ| ≤ Real.pi)
    (hR : QA.1 * QB.1ᵀ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ k)) :
    riemannianDistSO3 QA QB = |θ| := by
  rw [riemannianDistSO3_def, hR, trace_exp_smul_crossProductMatrix hk θ]
  have hsimp : (1 + 2 * Real.cos θ - 1) / 2 = Real.cos |θ| := by rw [Real.cos_abs]; ring
  rw [hsimp]
  exact Real.arccos_cos (abs_nonneg θ) hθ

/-- **Logarithm-norm characterization of `riemannianDistSO3`**: `d_R(Q_A, Q_B)` equals the infimum
of `(1 / √2) * ‖Ω‖` over all skew-symmetric logarithms `Ω` (`Ωᵀ = -Ω`, `exp Ω = Q_A Q_Bᵀ`). -/
theorem riemannianDistSO3_eq_sInf_skew_log
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 QA QB =
      sInf { r : ℝ | ∃ Ω : Matrix (Fin 3) (Fin 3) ℝ,
        Ωᵀ = -Ω ∧ NormedSpace.exp Ω = QA.1 * QB.1ᵀ ∧ r = (1 / Real.sqrt 2) * ‖Ω‖ } := by
  let S : Set ℝ := { r : ℝ | ∃ Ω : Matrix (Fin 3) (Fin 3) ℝ,
    Ωᵀ = -Ω ∧ NormedSpace.exp Ω = QA.1 * QB.1ᵀ ∧ r = (1 / Real.sqrt 2) * ‖Ω‖ }
  obtain ⟨k₀, hk₀, θ₀, hθ₀, hR₀⟩ := exists_unit_axis_angle_exp_eq (QA * QB⁻¹)
  have hR₀' : QA.1 * QB.1ᵀ = NormedSpace.exp (θ₀ • TauCeti.crossProductMatrix ℝ k₀) := hR₀
  have hd₀ : riemannianDistSO3 QA QB = θ₀ := by
    rw [riemannianDistSO3_eq_abs_of_exp_smul_crossProductMatrix hk₀
      (by rw [abs_of_nonneg hθ₀.1]; exact hθ₀.2) hR₀', abs_of_nonneg hθ₀.1]
  have hmem₀ : θ₀ ∈ S := by
    refine ⟨θ₀ • TauCeti.crossProductMatrix ℝ k₀, ?_, hR₀'.symm, ?_⟩
    · rw [transpose_smul, TauCeti.transpose_crossProductMatrix, smul_neg]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ₀.1, mul_left_comm,
        inv_sqrt_two_mul_norm_crossProductMatrix hk₀, mul_one]
  have hlb : ∀ r ∈ S, θ₀ ≤ r := by
    rintro r ⟨Ω, hΩ_skew, hΩ_exp, rfl⟩
    let v : Fin 3 → ℝ := ![Ω 2 1, Ω 0 2, Ω 1 0]
    have hΩv : Ω = TauCeti.crossProductMatrix ℝ v :=
      eq_crossProductMatrix_of_transpose_eq_neg hΩ_skew
    let φ : ℝ := (1 / Real.sqrt 2) * ‖Ω‖
    have hφ_nonneg : 0 ≤ φ := by positivity
    have hφ_sq : φ ^ 2 = v ⬝ᵥ v := by
      dsimp [φ]
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), hΩv,
        frobenius_norm_sq_crossProductMatrix]
      ring
    have htr_φ : (NormedSpace.exp Ω).trace = 1 + 2 * Real.cos φ := by
      by_cases hφ0 : φ = 0
      · have hnorm0 : ‖Ω‖ = 0 := by
          dsimp [φ] at hφ0
          have hne : (1 / Real.sqrt 2 : ℝ) ≠ 0 :=
            one_div_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
          exact (mul_eq_zero.mp hφ0).resolve_left hne
        rw [norm_eq_zero.mp hnorm0, hφ0, NormedSpace.exp_zero, Real.cos_zero, Matrix.trace_one,
          Fintype.card_fin]
        norm_num
      · have hφ_pos : 0 < φ := lt_of_le_of_ne hφ_nonneg (Ne.symm hφ0)
        let u : Fin 3 → ℝ := φ⁻¹ • v
        have hu : u ⬝ᵥ u = 1 := by
          simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hφ_sq]; field_simp
        have hΩu : Ω = φ • TauCeti.crossProductMatrix ℝ u := by
          rw [hΩv, map_smul, smul_smul, mul_inv_cancel₀ hφ_pos.ne', one_smul]
        rw [hΩu, trace_exp_smul_crossProductMatrix hu φ]
    have hcos_eq : Real.cos φ = Real.cos θ₀ := by
      have htr_eq : (NormedSpace.exp Ω).trace = (QA.1 * QB.1ᵀ).trace := by rw [hΩ_exp]
      rw [htr_φ, hR₀', trace_exp_smul_crossProductMatrix hk₀ θ₀] at htr_eq
      linarith
    rcases le_or_gt φ Real.pi with hφ_pi | hφ_pi
    · exact (Real.injOn_cos hθ₀ ⟨hφ_nonneg, hφ_pi⟩ hcos_eq.symm).le
    · exact hθ₀.2.trans hφ_pi.le
  rw [hd₀]
  exact (IsLeast.csInf_eq ⟨hmem₀, hlb⟩).symm

/-- **Involution non-uniqueness at `θ = π`**: for any unit axis `k` (`k ⬝ᵥ k = 1`), the half-turn
`R = exp(π • K)` is a non-identity involution (`R ^ 2 = 1`, `R ≠ 1`) admitting two distinct
minimal skew-symmetric logarithms `± π • K` of equal Frobenius norm `√2 * π`. -/
theorem exp_pi_crossProductMatrix_involution_and_nonunique_log
    {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) :
    let K := TauCeti.crossProductMatrix ℝ k
    NormedSpace.exp (Real.pi • K) = NormedSpace.exp ((-Real.pi) • K) ∧
      (NormedSpace.exp (Real.pi • K)) ^ 2 = 1 ∧
      NormedSpace.exp (Real.pi • K) ≠ 1 ∧
      Real.pi • K ≠ (-Real.pi) • K ∧
      (Real.pi • K)ᵀ = -(Real.pi • K) ∧
      ((-Real.pi) • K)ᵀ = -((-Real.pi) • K) ∧
      ‖Real.pi • K‖ = Real.sqrt 2 * Real.pi ∧
      ‖(-Real.pi) • K‖ = Real.sqrt 2 * Real.pi := by
  intro K
  have hexp_eq : NormedSpace.exp (Real.pi • K) = NormedSpace.exp ((-Real.pi) • K) := by
    rw [exp_smul_crossProductMatrix hk Real.pi, exp_smul_crossProductMatrix hk (-Real.pi),
      Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero, Real.cos_neg]
  have hsq : (NormedSpace.exp (Real.pi • K)) ^ 2 = 1 := by
    rw [sq]
    nth_rw 2 [hexp_eq]
    rw [neg_smul]
    exact exp_add_neg_self (Real.pi • K)
  have hne1 : NormedSpace.exp (Real.pi • K) ≠ 1 := by
    intro h1
    have htr := congrArg Matrix.trace h1
    rw [trace_exp_smul_crossProductMatrix hk Real.pi, Real.cos_pi, Matrix.trace_one,
      Fintype.card_fin] at htr
    norm_num at htr
  have hnormK : ‖K‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg K), frobenius_norm_sq_crossProductMatrix, hk, mul_one]
  have hne_log : Real.pi • K ≠ (-Real.pi) • K := by
    intro heq
    have h0 : (2 * Real.pi) • K = 0 := by
      ext i j
      have hij := congrFun (congrFun heq i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
      linarith
    have hnorm0 := congrArg norm h0
    rw [norm_smul, hnormK, Real.norm_eq_abs, abs_of_pos (by positivity), norm_zero] at hnorm0
    have hpos : 0 < (2 * Real.pi) * Real.sqrt 2 := by positivity
    linarith
  refine ⟨hexp_eq, hsq, hne1, hne_log, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, TauCeti.transpose_crossProductMatrix, smul_neg]
  · rw [transpose_smul, TauCeti.transpose_crossProductMatrix, smul_neg]
  · rw [norm_smul, hnormK, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_comm]
  · rw [norm_smul, hnormK, Real.norm_eq_abs, abs_neg, abs_of_pos Real.pi_pos, mul_comm]

/-- Self-distance vanishes: `d_R(Q_A, Q_A) = 0`. -/
@[simp]
theorem riemannianDistSO3_self (QA : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 QA QA = 0 := by
  have hQQ : QA.1 * QA.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp QA.2.1
  rw [riemannianDistSO3_def, hQQ, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- Strict positivity of `riemannianDistSO3` for distinct rotations:
`Q_A ≠ Q_B → 0 < d_R(Q_A, Q_B)`. -/
theorem riemannianDistSO3_pos_of_ne {QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hne : QA ≠ QB) :
    0 < riemannianDistSO3 QA QB := by
  refine lt_of_le_of_ne (riemannianDistSO3_nonneg QA QB) fun h0 ↦ hne ?_
  have hcos := congrArg Real.cos h0.symm
  rw [cos_riemannianDistSO3, Real.cos_zero] at hcos
  have htr : (QA.1 * QB.1ᵀ).trace = 3 := by linarith
  let R : Matrix.specialOrthogonalGroup (Fin 3) ℝ := QA * QB⁻¹
  have hR_coe : R.1 = QA.1 * QB.1ᵀ := rfl
  have hRR : R.1 * R.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp R.2.1
  have hnorm_sq : ‖R.1 - 1‖ ^ 2 = 0 := by
    rw [frobenius_norm_sq_eq_trace_mul_transpose, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hRR, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one,
      Fintype.card_fin, Matrix.trace_transpose, hR_coe, htr]
    norm_num
  have hR1 : QA.1 * QB.1ᵀ = 1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))
  apply Subtype.ext
  calc
    QA.1 = QA.1 * (QB.1ᵀ * QB.1) := by
      rw [(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp QB.2.1, Matrix.mul_one]
    _ = (QA.1 * QB.1ᵀ) * QB.1 := by rw [Matrix.mul_assoc]
    _ = QB.1 := by rw [hR1, Matrix.one_mul]

/-- Symmetry of `riemannianDistSO3`: `d_R(Q_A, Q_B) = d_R(Q_B, Q_A)`. -/
theorem riemannianDistSO3_comm (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 QA QB = riemannianDistSO3 QB QA := by
  rw [riemannianDistSO3_def, riemannianDistSO3_def]
  have htr : (QA.1 * QB.1ᵀ).trace = (QB.1 * QA.1ᵀ).trace := by
    rw [← Matrix.trace_transpose (QA.1 * QB.1ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr]

private def su2ToS3 (U : TauCeti.SU2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(U.1 0 0).re, (U.1 0 0).im, (U.1 0 1).re, (U.1 0 1).im]

private lemma norm_su2ToS3 (U : TauCeti.SU2) : ‖su2ToS3 U‖ = 1 := by
  have hunit : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.2))
  have h00 := congrArg Complex.re (congrFun (congrFun hunit 0) 0)
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, Matrix.one_apply_eq,
    Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re,
    Complex.normSq_apply] at h00
  have hsq : ‖su2ToS3 U‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [su2ToS3, Fin.sum_univ_four, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linarith
  nlinarith [norm_nonneg (su2ToS3 U)]

private lemma su2ToS3_su2Neg (U : TauCeti.SU2) : su2ToS3 (su2Neg U) = -su2ToS3 U := by
  ext i
  fin_cases i <;> simp [su2ToS3, su2Neg]

private lemma inner_su2ToS3 (U V : TauCeti.SU2) :
    ⟪su2ToS3 U, su2ToS3 V⟫_ℝ =
      (Matrix.trace ((U * V⁻¹ : TauCeti.SU2) : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 := by
  let W : TauCeti.SU2 := U * V⁻¹
  have hW_coe : (W : Matrix (Fin 2) (Fin 2) ℂ) = U.1 * V.1ᴴ := by
    rw [Submonoid.coe_mul, ← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star,
      Matrix.star_eq_conjTranspose]
  have hW_adj : star (W : Matrix (Fin 2) (Fin 2) ℂ) = W.1.adjugate :=
    Matrix.specialUnitaryGroup.star_eq_adjugate W
  have hW11 : W.1 1 1 = star (W.1 0 0) := by
    have h := congrFun (congrFun hW_adj 0) 0
    simpa [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two] using h.symm
  have htr : (W.1.trace).re = 2 * (W.1 0 0).re := by
    rw [Matrix.trace_fin_two, hW11]
    simp
    ring
  have hW00 : (W.1 0 0).re = ⟪su2ToS3 U, su2ToS3 V⟫_ℝ := by
    rw [hW_coe, Matrix.mul_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_four]
    simp [su2ToS3, Matrix.conjTranspose_apply]
    ring
  linarith

private lemma trace_toSO3_eq_four_sq_sub_one (W : TauCeti.SU2) :
    ((TauCeti.SU2.toSO3 W).1.trace - 1) / 2 =
      2 * ((Matrix.trace (W : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) ^ 2 - 1 := by
  obtain ⟨α, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp W
  obtain ⟨u, hu⟩ := isConj_iff.mp hconj.symm
  have htr_W : Matrix.trace (W : Matrix (Fin 2) (Fin 2) ℂ) = 2 * (Real.cos α : ℂ) := by
    rw [TauCeti.SU2.trace_eq_of_isConj hconj, TauCeti.SU2.trace_torusExp]
  have hre_W : (Matrix.trace (W : Matrix (Fin 2) (Fin 2) ℂ)).re / 2 = Real.cos α := by
    have hre := congrArg Complex.re htr_W
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    linarith
  have htoSO3 : TauCeti.SU2.toSO3 W =
      TauCeti.SU2.toSO3 u * TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp α) *
        (TauCeti.SU2.toSO3 u)⁻¹ := by
    rw [← hu, map_mul, map_mul, map_inv]
  let P := TauCeti.SU2.toSO3 u
  have hPP : P.1ᵀ * P.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp P.2.1
  have htr_SO3 : (TauCeti.SU2.toSO3 W).1.trace = 1 + 2 * Real.cos (2 * α) := by
    have hcoe : (TauCeti.SU2.toSO3 W).1 =
        P.1 * (TauCeti.SU2.toSO3 (TauCeti.SU2.torusExp α)).1 * P.1ᵀ := by
      rw [htoSO3, Submonoid.coe_mul, Submonoid.coe_mul]
      rfl
    have hk₀ : (![0, 0, (-1 : ℝ)] ⬝ᵥ ![0, 0, (-1 : ℝ)]) = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hcoe, Matrix.trace_mul_cycle, hPP, Matrix.one_mul, coe_toSO3_torusExp_eq_exp,
      trace_exp_smul_crossProductMatrix hk₀ (2 * α)]
  rw [htr_SO3, hre_W, Real.cos_two_mul]
  ring

private lemma riemannianDistSO3_toSO3_eq_arccos_inner (U V : TauCeti.SU2) :
    riemannianDistSO3 (TauCeti.SU2.toSO3 U) (TauCeti.SU2.toSO3 V) =
      Real.arccos (2 * ⟪su2ToS3 U, su2ToS3 V⟫_ℝ ^ 2 - 1) := by
  have hcoe : (TauCeti.SU2.toSO3 U).1 * (TauCeti.SU2.toSO3 V).1ᵀ =
      (TauCeti.SU2.toSO3 (U * V⁻¹)).1 := by
    rw [map_mul, map_inv, Submonoid.coe_mul]; rfl
  rw [riemannianDistSO3_def, hcoe, trace_toSO3_eq_four_sq_sub_one, inner_su2ToS3]

private lemma arccos_two_inner_sq_sub_one_le_two_angle
    {x z : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) :
    Real.arccos (2 * ⟪x, z⟫_ℝ ^ 2 - 1) ≤ 2 * InnerProductGeometry.angle x z := by
  let φ := InnerProductGeometry.angle x z
  have hcos : ⟪x, z⟫_ℝ = Real.cos φ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hx hz
  rcases le_or_gt φ (Real.pi / 2) with hφ | hφ
  · have h2 : 2 * ⟪x, z⟫_ℝ ^ 2 - 1 = Real.cos (2 * φ) := by rw [hcos, Real.cos_two_mul]
    rw [h2, Real.arccos_cos (by linarith [InnerProductGeometry.angle_nonneg x z]) (by linarith)]
  · exact (Real.arccos_le_pi _).trans (by linarith)

private lemma arccos_two_inner_sq_sub_one_eq_two_angle_of_inner_nonneg
    {x y : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : 0 ≤ ⟪x, y⟫_ℝ) :
    Real.arccos (2 * ⟪x, y⟫_ℝ ^ 2 - 1) = 2 * InnerProductGeometry.angle x y := by
  let φ := InnerProductGeometry.angle x y
  have hcos : ⟪x, y⟫_ℝ = Real.cos φ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hx hy
  have hφ_le : φ ≤ Real.pi / 2 := by
    by_contra hgt
    push Not at hgt
    have hneg := (InnerProductGeometry.inner_neg_iff_pi_div_two_lt_angle (x := x) (y := y)).mpr hgt
    linarith
  have h2 : 2 * ⟪x, y⟫_ℝ ^ 2 - 1 = Real.cos (2 * φ) := by rw [hcos, Real.cos_two_mul]
  rw [h2]
  exact Real.arccos_cos (by linarith [InnerProductGeometry.angle_nonneg x y]) (by linarith)

/-- **Triangle inequality for `riemannianDistSO3`**:
`d_R(Q_A, Q_C) ≤ d_R(Q_A, Q_B) + d_R(Q_B, Q_C)`. -/
theorem riemannianDistSO3_triangle
    (QA QB QC : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 QA QC ≤ riemannianDistSO3 QA QB + riemannianDistSO3 QB QC := by
  obtain ⟨uA₀, rfl⟩ := TauCeti.SU2.toSO3_surjective QA
  obtain ⟨uB, rfl⟩ := TauCeti.SU2.toSO3_surjective QB
  obtain ⟨uC₀, rfl⟩ := TauCeti.SU2.toSO3_surjective QC
  let uA : TauCeti.SU2 :=
    if 0 ≤ ⟪su2ToS3 uA₀, su2ToS3 uB⟫_ℝ then uA₀ else su2Neg uA₀
  let uC : TauCeti.SU2 :=
    if 0 ≤ ⟪su2ToS3 uB, su2ToS3 uC₀⟫_ℝ then uC₀ else su2Neg uC₀
  have huA_toSO3 : TauCeti.SU2.toSO3 uA = TauCeti.SU2.toSO3 uA₀ := by
    dsimp [uA]; split_ifs with h
    · rfl
    · exact toSO3_su2Neg uA₀
  have huC_toSO3 : TauCeti.SU2.toSO3 uC = TauCeti.SU2.toSO3 uC₀ := by
    dsimp [uC]; split_ifs with h
    · rfl
    · exact toSO3_su2Neg uC₀
  have hAB_nonneg : 0 ≤ ⟪su2ToS3 uA, su2ToS3 uB⟫_ℝ := by
    dsimp [uA]; split_ifs with h
    · exact h
    · rw [su2ToS3_su2Neg, inner_neg_left]; linarith
  have hBC_nonneg : 0 ≤ ⟪su2ToS3 uB, su2ToS3 uC⟫_ℝ := by
    dsimp [uC]; split_ifs with h
    · exact h
    · rw [su2ToS3_su2Neg, inner_neg_right]; linarith
  have hang := InnerProductGeometry.angle_le_angle_add_angle
    (su2ToS3 uA) (su2ToS3 uB) (su2ToS3 uC)
  rw [← huA_toSO3, ← huC_toSO3, riemannianDistSO3_toSO3_eq_arccos_inner,
    riemannianDistSO3_toSO3_eq_arccos_inner, riemannianDistSO3_toSO3_eq_arccos_inner,
    arccos_two_inner_sq_sub_one_eq_two_angle_of_inner_nonneg (norm_su2ToS3 uA) (norm_su2ToS3 uB)
      hAB_nonneg,
    arccos_two_inner_sq_sub_one_eq_two_angle_of_inner_nonneg (norm_su2ToS3 uB) (norm_su2ToS3 uC)
      hBC_nonneg]
  exact (arccos_two_inner_sq_sub_one_le_two_angle (norm_su2ToS3 uA) (norm_su2ToS3 uC)).trans
    (by linarith)

/-- Left-invariance of `riemannianDistSO3` on `SO(3)`. -/
@[simp]
theorem riemannianDistSO3_mul_left (U QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 (U * QA) (U * QB) = riemannianDistSO3 QA QB := by
  have hUU : U.1ᵀ * U.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp U.2.1
  rw [riemannianDistSO3_def, riemannianDistSO3_def]
  congr 2
  have hmul : (U * QA).1 * (U * QB).1ᵀ = U.1 * (QA.1 * QB.1ᵀ) * U.1ᵀ := by
    simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

/-- Right-invariance of `riemannianDistSO3` on `SO(3)`. -/
@[simp]
theorem riemannianDistSO3_mul_right (QA QB U : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 (QA * U) (QB * U) = riemannianDistSO3 QA QB := by
  have hUU : U.1 * U.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp U.2.1
  rw [riemannianDistSO3_def, riemannianDistSO3_def]
  congr 2
  have hmul : (QA * U).1 * (QB * U).1ᵀ = QA.1 * (U.1 * U.1ᵀ) * QB.1ᵀ := by
    simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hmul, hUU, Matrix.mul_one]

/-- Conjugation of `Q ∈ SO(n)` by any orthogonal matrix `G ∈ O(n)` stays in `SO(n)`. -/
def conjByOrthogonal {n : ℕ} (G : Matrix.orthogonalGroup (Fin n) ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  ⟨G.1 * Q.1 * G.1ᵀ, by
    have hGG : G.1 * G.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp G.2
    have hGtG : G.1ᵀ * G.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp G.2
    have hQQ : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2.1
    have hQdet : Q.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp Q.2).2
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨(Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_, ?_⟩
    · calc
        (G.1 * Q.1 * G.1ᵀ) * (G.1 * Q.1 * G.1ᵀ)ᵀ
            = G.1 * Q.1 * (G.1ᵀ * G.1) * Q.1ᵀ * G.1ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = G.1 * (Q.1 * Q.1ᵀ) * G.1ᵀ := by rw [hGtG, Matrix.mul_one, Matrix.mul_assoc G.1]
        _ = 1 := by rw [hQQ, Matrix.mul_one, hGG]
    · rw [Matrix.det_mul, Matrix.det_mul, hQdet, mul_one, Matrix.det_transpose]
      rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup G.2 with hd | hd <;> simp [hd]⟩

/-- Underlying matrix of `conjByOrthogonal`. -/
@[simp]
theorem coe_conjByOrthogonal {n : ℕ} (G : Matrix.orthogonalGroup (Fin n) ℝ)
    (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    (conjByOrthogonal G Q).1 = G.1 * Q.1 * G.1ᵀ :=
  (rfl)

/-- `O(3)` conjugation invariance of `riemannianDistSO3`. -/
@[simp]
theorem riemannianDistSO3_conjByOrthogonal (G : Matrix.orthogonalGroup (Fin 3) ℝ)
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    riemannianDistSO3 (conjByOrthogonal G QA) (conjByOrthogonal G QB) =
      riemannianDistSO3 QA QB := by
  have hGtG : G.1ᵀ * G.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp G.2
  rw [riemannianDistSO3_def, riemannianDistSO3_def]
  congr 2
  have hmul : (conjByOrthogonal G QA).1 * (conjByOrthogonal G QB).1ᵀ =
      G.1 * (QA.1 * QB.1ᵀ) * G.1ᵀ := by
    calc
      (G.1 * QA.1 * G.1ᵀ) * (G.1 * QB.1 * G.1ᵀ)ᵀ
          = G.1 * QA.1 * (G.1ᵀ * G.1) * QB.1ᵀ * G.1ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = G.1 * (QA.1 * QB.1ᵀ) * G.1ᵀ := by rw [hGtG, Matrix.mul_one, Matrix.mul_assoc G.1]
  rw [hmul, Matrix.trace_mul_cycle, hGtG, Matrix.one_mul]

/-- The chordal (Euclidean Frobenius) distance `d_F(Q_A, Q_B) = ‖Q_A - Q_B‖` on `SO(n)`. -/
def chordalDistSOn {n : ℕ} (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) : ℝ :=
  ‖QA.1 - QB.1‖

/-- Unfolding equation for `chordalDistSOn`. -/
theorem chordalDistSOn_def {n : ℕ} (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    chordalDistSOn QA QB = ‖QA.1 - QB.1‖ :=
  (rfl)

/-- Equivalent right-translated expression `d_F(Q_A, Q_B) = ‖Q_A Q_Bᵀ - 1‖`. -/
theorem chordalDistSOn_eq_norm_mul_transpose_sub_one {n : ℕ}
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    chordalDistSOn QA QB = ‖QA.1 * QB.1ᵀ - 1‖ := by
  have hBB : QB.1 * QB.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp QB.2.1
  have hBt : QB.1ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
      rw [Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp QB.2.1)
  calc
    chordalDistSOn QA QB = ‖(QA.1 - QB.1) * QB.1ᵀ‖ := by
      rw [chordalDistSOn_def]
      exact (frobenius_norm_mul_orthogonal (QA.1 - QB.1) ⟨QB.1ᵀ, hBt⟩).symm
    _ = ‖QA.1 * QB.1ᵀ - 1‖ := by rw [Matrix.sub_mul, hBB]

/-- Self-distance vanishes: `d_F(Q_A, Q_A) = 0`. -/
@[simp]
theorem chordalDistSOn_self {n : ℕ} (QA : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    chordalDistSOn QA QA = 0 := by
  rw [chordalDistSOn_def, sub_self, norm_zero]

/-- Strict positivity of `chordalDistSOn` for distinct rotations:
`Q_A ≠ Q_B → 0 < d_F(Q_A, Q_B)`. -/
theorem chordalDistSOn_pos_of_ne {n : ℕ} {QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hne : QA ≠ QB) :
    0 < chordalDistSOn QA QB := by
  rw [chordalDistSOn_def, norm_pos_iff, sub_ne_zero]
  exact fun h ↦ hne (Subtype.ext h)

/-- Symmetry of `chordalDistSOn`: `d_F(Q_A, Q_B) = d_F(Q_B, Q_A)`. -/
theorem chordalDistSOn_comm {n : ℕ} (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    chordalDistSOn QA QB = chordalDistSOn QB QA := by
  rw [chordalDistSOn_def, chordalDistSOn_def, norm_sub_rev]

/-- Triangle inequality for `chordalDistSOn`: `d_F(Q_A, Q_C) ≤ d_F(Q_A, Q_B) + d_F(Q_B, Q_C)`. -/
theorem chordalDistSOn_triangle {n : ℕ} (QA QB QC : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    chordalDistSOn QA QC ≤ chordalDistSOn QA QB + chordalDistSOn QB QC := by
  rw [chordalDistSOn_def, chordalDistSOn_def, chordalDistSOn_def]
  exact norm_sub_le_norm_sub_add_norm_sub QA.1 QB.1 QC.1

/-- Left-invariance of `chordalDistSOn` on `SO(n)`. -/
@[simp]
theorem chordalDistSOn_mul_left {n : ℕ} (U QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    chordalDistSOn (U * QA) (U * QB) = chordalDistSOn QA QB := by
  rw [chordalDistSOn_def, Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mul_sub,
    frobenius_norm_specialOrthogonal_mul, chordalDistSOn_def]

/-- Right-invariance of `chordalDistSOn` on `SO(n)`. -/
@[simp]
theorem chordalDistSOn_mul_right {n : ℕ} (QA QB U : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    chordalDistSOn (QA * U) (QB * U) = chordalDistSOn QA QB := by
  rw [chordalDistSOn_def, Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.sub_mul,
    frobenius_norm_mul_specialOrthogonal, chordalDistSOn_def]

/-- `O(n)` conjugation invariance of `chordalDistSOn`. -/
@[simp]
theorem chordalDistSOn_conjByOrthogonal {n : ℕ} (G : Matrix.orthogonalGroup (Fin n) ℝ)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    chordalDistSOn (conjByOrthogonal G QA) (conjByOrthogonal G QB) = chordalDistSOn QA QB := by
  have hGt : G.1ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
      rw [Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp G.2)
  rw [chordalDistSOn_def, coe_conjByOrthogonal, coe_conjByOrthogonal, ← Matrix.sub_mul,
    ← Matrix.mul_sub, frobenius_norm_mul_orthogonal _ ⟨G.1ᵀ, hGt⟩,
    frobenius_norm_orthogonal_mul G, chordalDistSOn_def]

/-- Apart from the endpoints, no interior point of the straight line segment joining two distinct
rotations `QA ≠ QB` in `ℝ^{n×n}` lies in `SO(n)`. -/
theorem segment_not_mem_specialOrthogonalGroup {n : ℕ}
    {QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ} (hne : QA ≠ QB) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - t) • QA.1 + t • QB.1) ∉ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  intro hmem
  have hnorm_orth : ∀ Q : Matrix (Fin n) (Fin n) ℝ, Q ∈ Matrix.orthogonalGroup (Fin n) ℝ →
      ‖Q‖ ^ 2 = n := fun Q hQ ↦ by
    rw [frobenius_norm_sq_eq_trace_mul_transpose,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ, Matrix.trace_one, Fintype.card_fin]
  have hM := hnorm_orth _ hmem.1
  have hA := hnorm_orth QA.1 QA.2.1
  have hB := hnorm_orth QB.1 QB.2.1
  have hdiff_pos : 0 < ‖QA.1 - QB.1‖ ^ 2 :=
    sq_pos_of_pos (by rw [← chordalDistSOn_def]; exact chordalDistSOn_pos_of_ne hne)
  have hinn : ⟪QA.1, t • QB.1⟫_ℝ = t * ⟪QA.1, QB.1⟫_ℝ := by
    rw [real_inner_comm, Matrix.frobenius_inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm]
  have hident : ‖(1 - t) • QA.1 + t • QB.1‖ ^ 2 + t * (1 - t) * ‖QA.1 - QB.1‖ ^ 2 =
      (1 - t) * ‖QA.1‖ ^ 2 + t * ‖QB.1‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, Matrix.frobenius_inner_smul_left,
      hinn]
    simp only [starRingEnd_apply, star_trivial]
    ring
  rw [hM, hA, hB] at hident
  have hprod_pos : 0 < t * (1 - t) * ‖QA.1 - QB.1‖ ^ 2 :=
    mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) hdiff_pos
  linarith

/-- On `SO(3)`, `d_F(Q_A, Q_B) ^ 2 = 6 - 2 * tr(Q_A Q_Bᵀ)`. -/
theorem chordalDistSOn_sq_eq_six_sub_two_trace
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    chordalDistSOn QA QB ^ 2 = 6 - 2 * (QA.1 * QB.1ᵀ).trace := by
  have hAA : QA.1 * QA.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp QA.2.1
  have hBB : QB.1 * QB.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp QB.2.1
  rw [chordalDistSOn_def, frobenius_norm_sq_eq_trace_mul_transpose, Matrix.transpose_sub,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hAA, hBB, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
  have htr_symm : (QB.1 * QA.1ᵀ).trace = (QA.1 * QB.1ᵀ).trace := by
    rw [← Matrix.trace_transpose (QA.1 * QB.1ᵀ), Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [htr_symm]
  norm_num
  ring

/-- On `SO(3)`, `d_F(Q_A, Q_B) ^ 2 = 4 * (1 - cos(d_R(Q_A, Q_B)))`. -/
theorem chordalDistSOn_sq_eq_four_mul_one_sub_cos_riemannianDistSO3
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    chordalDistSOn QA QB ^ 2 = 4 * (1 - Real.cos (riemannianDistSO3 QA QB)) := by
  rw [chordalDistSOn_sq_eq_six_sub_two_trace, cos_riemannianDistSO3]
  ring

/-- On `SO(3)`, `d_F(Q_A, Q_B) = 2 * √(1 - cos(d_R(Q_A, Q_B)))`. -/
theorem chordalDistSOn_eq_two_mul_sqrt_one_sub_cos
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    chordalDistSOn QA QB = 2 * Real.sqrt (1 - Real.cos (riemannianDistSO3 QA QB)) := by
  have hnonneg : 0 ≤ chordalDistSOn QA QB := by rw [chordalDistSOn_def]; exact norm_nonneg _
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [← Real.sqrt_sq hnonneg, chordalDistSOn_sq_eq_four_mul_one_sub_cos_riemannianDistSO3,
    Real.sqrt_mul (by positivity), hsqrt4]

/-- Half-angle sine formula on `SO(3)`:
`d_F(Q_A, Q_B) = 2 * √2 * sin(d_R(Q_A, Q_B) / 2)`. -/
theorem chordalDistSOn_eq_two_mul_sqrt_two_mul_sin_half
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    chordalDistSOn QA QB =
      2 * Real.sqrt 2 * Real.sin (riemannianDistSO3 QA QB / 2) := by
  let θ := riemannianDistSO3 QA QB
  have hθ0 : 0 ≤ θ := riemannianDistSO3_nonneg QA QB
  have hθpi : θ ≤ Real.pi := riemannianDistSO3_le_pi QA QB
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hpyth := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [chordalDistSOn_eq_two_mul_sqrt_one_sub_cos, h1, Real.sqrt_mul (by positivity),
    Real.sqrt_sq hsin_nonneg, ← mul_assoc]

/-- Cubic small-angle error bound comparing `d_F / √2` and `d_R` on `SO(3)`:
`|d_F(Q_A, Q_B) / √2 - d_R(Q_A, Q_B)| ≤ d_R(Q_A, Q_B) ^ 3 / 24`. -/
theorem abs_chordalDistSOn_div_sqrt_two_sub_riemannianDistSO3_le
    (QA QB : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    |chordalDistSOn QA QB / Real.sqrt 2 - riemannianDistSO3 QA QB| ≤
      riemannianDistSO3 QA QB ^ 3 / 24 := by
  let θ := riemannianDistSO3 QA QB
  have hθ_nonneg : 0 ≤ θ := riemannianDistSO3_nonneg QA QB
  have hdiv : chordalDistSOn QA QB / Real.sqrt 2 - θ =
      -((2 : ℝ) * (θ / 2 - Real.sin (θ / 2))) := by
    rw [chordalDistSOn_eq_two_mul_sqrt_two_mul_sin_half]
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp
    ring
  rw [hdiv, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hsin := Real.abs_sub_sin_le (θ / 2)
  rw [abs_of_nonneg (by positivity : 0 ≤ θ / 2)] at hsin
  linarith

end Papers.arxiv_2502_13038
