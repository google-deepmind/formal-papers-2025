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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2506_06256.OptimalQuadraticEstimator

/-!
# Posterior Error Covariance, Probabilistic MMSE Optimality, and Singularity Repairs

This module completes Section II and Eq. (36) of `arXiv:2506.06256v1` under standard Lean axioms:

1. **Posterior error covariance & `P_{Y Y}` positive semidefiniteness**: preserves the algebraic
   completion-of-the-square theorems (`quadErrorCov*`), identifies `augCovYY` with
   `ProbabilityTheory.vecCov` of `[δy; δy^[2]]` (`augCovYY_posSemidef`), and links `quadErrorCov`
   to `E[(x - g_Q(y))(x - g_Q(y))^T]` (`expectMat_quadError_self_optimal`, Eq. (36)).
2. **Full probabilistic MMSE optimality & QMMSE `⪯` LMMSE**: proves the exact orthogonal error
   decomposition over all `(A, B, C)` with arbitrary bias `A`, yielding Loewner and trace
   optimality over all quadratic and linear estimators (`expectMat_quadError_le_linearEstimator`).
3. **Case-1 singularity of full-Kronecker `P_{Y Y}` for `|m| ≥ 2` and sharp repairs**: proves
   `det (augCovYY ...) = 0` whenever `2 ≤ Fintype.card m`, constructs a non-degenerate `Fin 2`
   witness (`twoDimGridMeasure`, `twoDimGridY`) with `covYY.PosDef`, proves unconditional normal-
   equation consistency and posterior-covariance uniqueness
   (`exists_augGain_mul_augCovYY_eq_augCovXY`, `quadErrorCov_unique_of_normal_eq`), and constructs
   the deduplicated half-vectorization repair on `Fin m ⊕ SymPair m` (`augGain_of_sym_solves_full`),
   strictly invertible on the `Fin 2` witness (`det = 64 / 6561`).

## Source correspondence

* `main.tex:113, 120, 499`: QMMSE vs. LMMSE dominance (`expectMat_quadError_le_linearEstimator`).
* `main.tex:191, 204, 255`: Case-1 singularity of `P_{Y Y}⁻¹` for `|m| ≥ 2` and sharp repairs
  (`det_augCovYY_eq_zero_of_ne`, `exists_augGain_mul_augCovYY_eq_augCovXY`,
  `augGain_of_sym_solves_full`).
* `main.tex:259` (`\label{eq:up2}`, Eq. (36)): `quadErrorCov`, `quadErrorCov_optimal`,
  `expectMat_quadError_self_optimal`.
-/

public section

namespace Papers.arxiv_2506_06256

open Filter Matrix MeasureTheory ProbabilityTheory

variable {Ω k l m n p : Type*}

/-! ### Part A.1: Algebraic Posterior Error Covariance and Completion of the Square -/

/-- The posterior error covariance matrix `P_{xx} - P_{x Y} K^T - K P_{x Y}^T + K P_{Y Y} K^T`
associated with an arbitrary augmented gain `K : Matrix n (m ⊕ (m × m)) ℝ`. -/
def quadErrorCov [Fintype m] (Pxx : Matrix n n ℝ) (Pxy_aug : Matrix n (m ⊕ (m × m)) ℝ)
    (Pyy_aug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ)
    (K : Matrix n (m ⊕ (m × m)) ℝ) : Matrix n n ℝ :=
  Pxx - Pxy_aug * Kᵀ - K * Pxy_augᵀ + K * Pyy_aug * Kᵀ

theorem quadErrorCov_def [Fintype m] (Pxx : Matrix n n ℝ) (Pxy_aug : Matrix n (m ⊕ (m × m)) ℝ)
    (Pyy_aug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ) (K : Matrix n (m ⊕ (m × m)) ℝ) :
    quadErrorCov Pxx Pxy_aug Pyy_aug K =
      Pxx - Pxy_aug * Kᵀ - K * Pxy_augᵀ + K * Pyy_aug * Kᵀ := by
  rfl

/-- Posterior covariance update under the optimal augmented gain: when `K* P_{Y Y} = P_{x Y}` and
`P_{Y Y}` is symmetric, the Joseph-form error covariance simplifies to
`P_{xx}^+ = P_{xx}^- - K* P_{Y Y} (K*)^T`. -/
theorem quadErrorCov_optimal [Fintype m] (Pxx : Matrix n n ℝ)
    (Pxy_aug : Matrix n (m ⊕ (m × m)) ℝ) (Pyy_aug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ)
    (Kstar : Matrix n (m ⊕ (m × m)) ℝ) (hK : Kstar * Pyy_aug = Pxy_aug) (hSymm : Pyy_aug.IsSymm) :
    Pxx - Pxy_aug * Kstarᵀ - Kstar * Pxy_augᵀ + Kstar * Pyy_aug * Kstarᵀ =
      Pxx - Kstar * Pyy_aug * Kstarᵀ := by
  have hPxyT : Pxy_augᵀ = Pyy_aug * Kstarᵀ := by rw [← hK, transpose_mul, hSymm.eq]
  rw [hPxyT, ← hK, ← Matrix.mul_assoc]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring

/-- `quadErrorCov` specialization of `quadErrorCov_optimal`. -/
theorem quadErrorCov_eq_sub_of_optimal [Fintype m] (Pxx : Matrix n n ℝ)
    (Pxy_aug : Matrix n (m ⊕ (m × m)) ℝ) (Pyy_aug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ)
    (Kstar : Matrix n (m ⊕ (m × m)) ℝ) (hK : Kstar * Pyy_aug = Pxy_aug) (hSymm : Pyy_aug.IsSymm) :
    quadErrorCov Pxx Pxy_aug Pyy_aug Kstar = Pxx - Kstar * Pyy_aug * Kstarᵀ :=
  quadErrorCov_optimal Pxx Pxy_aug Pyy_aug Kstar hK hSymm

/-- Completion of the square for the quadratic error covariance: when `K* P_{Y Y} = P_{x Y}` and
`P_{Y Y}` is symmetric, the excess error covariance over `P_{xx} - K* P_{Y Y} (K*)^T` equals
`(K - K*) P_{Y Y} (K - K*)^T`. -/
theorem quadErrorCov_sub_optimal_eq_sq [Fintype m] (Pxx : Matrix n n ℝ)
    (Pxy_aug : Matrix n (m ⊕ (m × m)) ℝ) (Pyy_aug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ)
    (K Kstar : Matrix n (m ⊕ (m × m)) ℝ)
    (hK : Kstar * Pyy_aug = Pxy_aug) (hSymm : Pyy_aug.IsSymm) :
    (Pxx - Pxy_aug * Kᵀ - K * Pxy_augᵀ + K * Pyy_aug * Kᵀ) - (Pxx - Kstar * Pyy_aug * Kstarᵀ) =
      (K - Kstar) * Pyy_aug * (K - Kstar)ᵀ := by
  have hPxyT : Pxy_augᵀ = Pyy_aug * Kstarᵀ := by rw [← hK, transpose_mul, hSymm.eq]
  rw [hPxyT, ← hK, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mul, ← Matrix.mul_assoc]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring

/-- MMSE matrix optimality: when `P_{Y Y}` is positive semidefinite, the excess error covariance
`(K - K*) P_{Y Y} (K - K*)^T` of any candidate gain `K` is positive semidefinite. -/
theorem quadErrorCov_sub_optimal_posSemidef [Fintype m] [Finite n]
    {Pyy_aug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ}
    (hPSD : Pyy_aug.PosSemidef) (K Kstar : Matrix n (m ⊕ (m × m)) ℝ) :
    ((K - Kstar) * Pyy_aug * (K - Kstar)ᵀ).PosSemidef := by
  cases nonempty_fintype n
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hPSD.mul_mul_conjTranspose_same (K - Kstar)

/-- MMSE trace optimality: when `P_{Y Y}` is positive semidefinite, the trace of the excess error
covariance `(K - K*) P_{Y Y} (K - K*)^T` is nonnegative for every candidate gain `K`. -/
theorem trace_quadErrorCov_sub_optimal_nonneg [Fintype m] [Fintype n]
    {Pyy_aug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ}
    (hPSD : Pyy_aug.PosSemidef) (K Kstar : Matrix n (m ⊕ (m × m)) ℝ) :
    0 ≤ ((K - Kstar) * Pyy_aug * (K - Kstar)ᵀ).trace :=
  (quadErrorCov_sub_optimal_posSemidef hPSD K Kstar).trace_nonneg

/-! ### Private `MemLp` and Outer-Product Helpers -/

private theorem holderTriple_four_four_two : ENNReal.HolderTriple (4 : ENNReal) 4 2 := by
  refine ⟨?_⟩
  rw [← two_mul]
  have h4 : (4 : ENNReal) = 2 * 2 := by norm_num
  rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem memLp_two_of_four {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 4 μ) : MemLp f 2 μ :=
  hf.mono_exponent (by norm_num)

private theorem integrable_of_two {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : Integrable f μ :=
  memLp_one_iff_integrable.mp (hf.mono_exponent (by norm_num))

private theorem integrable_mul_of_two {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  hf.integrable_mul hg

private theorem memLp_four_devVec {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → (m → ℝ)} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) (j : m) :
    MemLp (fun ω ↦ devVec μ Y ω j) 4 μ := by
  simp only [devVec_apply]; exact (hY j).sub (memLp_const _)

private theorem memLp_two_devVec {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → (l → ℝ)} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (i : l) :
    MemLp (fun ω ↦ devVec μ X ω i) 2 μ := by
  simp only [devVec_apply]; exact (hX i).sub (memLp_const _)

private theorem memLp_two_devVecSq {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → (m → ℝ)} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) (jk : m × m) :
    MemLp (fun ω ↦ devVecSq μ Y ω jk) 2 μ := by
  simp only [devVecSq_apply]
  have _ : ENNReal.HolderTriple (4 : ENNReal) 4 2 := holderTriple_four_four_two
  exact (memLp_four_devVec hY jk.1).mul (memLp_four_devVec hY jk.2)

private theorem memLp_two_augInnovation {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → (m → ℝ)} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) (idx : m ⊕ (m × m)) :
    MemLp (fun ω ↦ augInnovation (covYY μ Y) (devVec μ Y ω) idx) 2 μ := by
  rcases idx with j | jk
  · simp only [augInnovation_apply_inl]; exact memLp_two_of_four (memLp_four_devVec hY j)
  · simp only [augInnovation_apply_inr, ← devVecSq_def]
    exact (memLp_two_devVecSq hY jk).sub (memLp_const _)

private theorem vecMulVec_sub_left' (u₁ u₂ : n → ℝ) (v : p → ℝ) :
    Matrix.vecMulVec (u₁ - u₂) v = Matrix.vecMulVec u₁ v - Matrix.vecMulVec u₂ v := by
  ext i j; simp [Matrix.vecMulVec_apply, sub_mul]

private theorem vecMulVec_sub_right' (u : n → ℝ) (v₁ v₂ : p → ℝ) :
    Matrix.vecMulVec u (v₁ - v₂) = Matrix.vecMulVec u v₁ - Matrix.vecMulVec u v₂ := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_sub]

private theorem vecMulVec_add_left' (u₁ u₂ : n → ℝ) (v : p → ℝ) :
    Matrix.vecMulVec (u₁ + u₂) v = Matrix.vecMulVec u₁ v + Matrix.vecMulVec u₂ v := by
  ext i j; simp [Matrix.vecMulVec_apply, add_mul]

private theorem vecMulVec_add_right' (u : n → ℝ) (v₁ v₂ : p → ℝ) :
    Matrix.vecMulVec u (v₁ + v₂) = Matrix.vecMulVec u v₁ + Matrix.vecMulVec u v₂ := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_add]

private theorem vecMulVec_mulVec_left' [Fintype k] (M : Matrix n k ℝ) (w : k → ℝ) (v : p → ℝ) :
    Matrix.vecMulVec (M *ᵥ w) v = M * Matrix.vecMulVec w v := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private theorem vecMulVec_mulVec_right' [Fintype k] (u : n → ℝ) (M : Matrix p k ℝ) (w : k → ℝ) :
    Matrix.vecMulVec u (M *ᵥ w) = Matrix.vecMulVec u w * Mᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem integrable_mat_mul_left {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype k]
    (A : Matrix l k ℝ) {M : Ω → Matrix k p ℝ}
    (hM : ∀ r j, Integrable (fun ω ↦ M ω r j) μ) (i : l) (j : p) :
    Integrable (fun ω ↦ (A * M ω) i j) μ := by
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun r _ ↦ (hM r j).const_mul (A i r)

private theorem integrable_mat_mul_right {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype k]
    {M : Ω → Matrix l k ℝ} (B : Matrix k p ℝ)
    (hM : ∀ i r, Integrable (fun ω ↦ M ω i r) μ) (i : l) (j : p) :
    Integrable (fun ω ↦ (M ω * B) i j) μ := by
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun r _ ↦ (hM i r).mul_const (B r j)

private theorem dotProduct_expectMat_vecMulVec_self {_ : MeasurableSpace Ω} {μ : Measure Ω}
    [Fintype l] {Z : Ω → (l → ℝ)} (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ) (v : l → ℝ) :
    v ⬝ᵥ (expectMat μ (fun ω ↦ Matrix.vecMulVec (Z ω) (Z ω)) *ᵥ v) =
      ∫ ω, (v ⬝ᵥ Z ω) ^ 2 ∂μ := by
  have hInt : ∀ i j, Integrable (fun ω ↦ v i * (Z ω i * Z ω j * v j)) μ := fun i j ↦
    (((hZ i).integrable_mul (hZ j)).mul_const (v j)).const_mul (v i)
  have h1 : ∀ i, v i * (expectMat μ (fun ω ↦ Matrix.vecMulVec (Z ω) (Z ω)) *ᵥ v) i =
      ∫ ω, ∑ j, v i * (Z ω i * Z ω j * v j) ∂μ := fun i ↦ by
    simp only [mulVec, dotProduct, expectMat_apply, Matrix.vecMulVec_apply, Finset.mul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hInt i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, integral_mul_const]
  calc
    v ⬝ᵥ (expectMat μ (fun ω ↦ Matrix.vecMulVec (Z ω) (Z ω)) *ᵥ v)
        = ∑ i, ∫ ω, ∑ j, v i * (Z ω i * Z ω j * v j) ∂μ := Finset.sum_congr rfl fun i _ ↦ h1 i
    _ = ∫ ω, ∑ i, ∑ j, v i * (Z ω i * Z ω j * v j) ∂μ :=
        (MeasureTheory.integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hInt i j).symm
    _ = ∫ ω, (v ⬝ᵥ Z ω) ^ 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [sq, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem expectMat_vecMulVec_self_posSemidef {_ : MeasurableSpace Ω} {μ : Measure Ω}
    [Finite l] {Z : Ω → (l → ℝ)} (hZ : ∀ i, MemLp (fun ω ↦ Z ω i) 2 μ) :
    (expectMat μ (fun ω ↦ Matrix.vecMulVec (Z ω) (Z ω))).PosSemidef := by
  cases nonempty_fintype l
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm], fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_expectMat_vecMulVec_self hZ v]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-! ### Part A.2: Probabilistic Covariance Representation and Positive Semidefiniteness -/

/-- The augmented measurement auto-covariance `P_{Y Y}` equals the Bochner expectation of the
outer product of the augmented innovation `[δy; δy^[2] - v(P_{yy})]` with itself. -/
theorem augCovYY_eq_expectMat_augInnovation {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Y : Ω → (m → ℝ)} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) =
      expectMat μ (fun ω ↦
        Matrix.vecMulVec (augInnovation (covYY μ Y) (devVec μ Y ω))
          (augInnovation (covYY μ Y) (devVec μ Y ω))) := by
  have hdevY : ∀ j, MemLp (fun ω ↦ devVec μ Y ω j) 2 μ :=
    fun j ↦ memLp_two_of_four (memLp_four_devVec hY j)
  have hdevY2 := memLp_two_devVecSq hY
  have hEY : ∀ j, ∫ ω, devVec μ Y ω j ∂μ = 0 := fun j ↦ by
    simpa only [expectVec_apply, Pi.zero_apply] using congr_fun
      (expectVec_devVec μ fun k ↦ integrable_of_two (memLp_two_of_four (hY k))) j
  have hEY2 : ∀ jk, ∫ ω, devVecSq μ Y ω jk ∂μ = Matrix.vec (covYY μ Y) jk := fun jk ↦ by
    simpa only [expectVec_apply] using congr_fun (expectVec_devVecSq_eq_vec_covYY μ Y) jk
  ext (i | ij) (j | kl)
  · simp [Matrix.vecMulVec_apply]
  · simp only [augCovYY_apply_inl_inr, covYY2_apply, expectMat_apply, Matrix.vecMulVec_apply,
      augInnovation_apply_inl, augInnovation_apply_inr, ← devVecSq_def, mul_sub]
    rw [integral_sub (integrable_mul_of_two (hdevY i) (hdevY2 kl))
        ((integrable_of_two (hdevY i)).mul_const _), integral_mul_const, hEY i]
    simp [devVecSq_apply]
  · simp only [augCovYY_apply_inr_inl, covY2Y_apply, expectMat_apply, Matrix.vecMulVec_apply,
      augInnovation_apply_inr, augInnovation_apply_inl, ← devVecSq_def, sub_mul]
    rw [integral_sub (integrable_mul_of_two (hdevY2 ij) (hdevY j))
        ((integrable_of_two (hdevY j)).const_mul _), integral_const_mul, hEY j]
    simp [devVecSq_apply]
  · simp only [augCovYY_apply_inr_inr, covY2Y2_apply, expectMat_apply, Matrix.vecMulVec_apply,
      augInnovation_apply_inr]
    have hEq :
        (fun ω ↦ (vecSq (devVec μ Y ω) ij - Matrix.vec (covYY μ Y) ij) *
            (vecSq (devVec μ Y ω) kl - Matrix.vec (covYY μ Y) kl)) = fun ω ↦
          devVecSq μ Y ω ij * devVecSq μ Y ω kl -
            devVecSq μ Y ω ij * Matrix.vec (covYY μ Y) kl -
            Matrix.vec (covYY μ Y) ij * devVecSq μ Y ω kl +
            Matrix.vec (covYY μ Y) ij * Matrix.vec (covYY μ Y) kl := by
      funext ω; simp only [devVecSq_def]; ring
    rw [hEq]
    have hi1 : Integrable (fun ω ↦ devVecSq μ Y ω ij * devVecSq μ Y ω kl) μ :=
      integrable_mul_of_two (hdevY2 ij) (hdevY2 kl)
    have hi2 : Integrable (fun ω ↦ devVecSq μ Y ω ij * Matrix.vec (covYY μ Y) kl) μ :=
      (integrable_of_two (hdevY2 ij)).mul_const _
    have hi3 : Integrable (fun ω ↦ Matrix.vec (covYY μ Y) ij * devVecSq μ Y ω kl) μ :=
      (integrable_of_two (hdevY2 kl)).const_mul _
    have hi12 : Integrable (fun ω ↦ devVecSq μ Y ω ij * devVecSq μ Y ω kl -
        devVecSq μ Y ω ij * Matrix.vec (covYY μ Y) kl) μ := hi1.sub hi2
    have hi123 : Integrable (fun ω ↦ devVecSq μ Y ω ij * devVecSq μ Y ω kl -
        devVecSq μ Y ω ij * Matrix.vec (covYY μ Y) kl -
        Matrix.vec (covYY μ Y) ij * devVecSq μ Y ω kl) μ := hi12.sub hi3
    rw [integral_add hi123 (integrable_const _), integral_sub hi12 hi3, integral_sub hi1 hi2,
      integral_mul_const, integral_const_mul, integral_const, hEY2 ij, hEY2 kl]
    simp only [probReal_univ, one_smul, devVecSq_apply]; ring

/-- The augmented cross-covariance `P_{x Y}` equals the Bochner expectation of the outer product of
`δx` with the augmented innovation `[δy; δy^[2] - v(P_{yy})]`. -/
theorem augCovXY_eq_expectMat_augInnovation {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    augCovXY (covXY μ X Y) (covXY2 μ X Y) =
      expectMat μ (fun ω ↦
        Matrix.vecMulVec (devVec μ X ω) (augInnovation (covYY μ Y) (devVec μ Y ω))) := by
  have hdevX := memLp_two_devVec hX
  have hdevY2 := memLp_two_devVecSq hY
  have hEX : ∀ i, ∫ ω, devVec μ X ω i ∂μ = 0 := fun i ↦ by
    simpa only [expectVec_apply, Pi.zero_apply] using congr_fun
      (expectVec_devVec μ fun k ↦ integrable_of_two (hX k)) i
  ext i (j | jk)
  · simp [Matrix.vecMulVec_apply]
  · simp only [augCovXY_apply_inr, covXY2_apply, expectMat_apply, Matrix.vecMulVec_apply,
      augInnovation_apply_inr, ← devVecSq_def, mul_sub]
    rw [integral_sub (integrable_mul_of_two (hdevX i) (hdevY2 jk))
        ((integrable_of_two (hdevX i)).mul_const _), integral_mul_const, hEX i]
    simp [devVecSq_apply]

/-- `augCovYY` coincides identically with `ProbabilityTheory.vecCov` of the concatenated random
vector `[δy; δy^[2]]`. -/
theorem augCovYY_eq_vecCov {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → (m → ℝ)} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) =
      ProbabilityTheory.vecCov μ (fun ω ↦ Sum.elim (devVec μ Y ω) (devVecSq μ Y ω)) := by
  have hEY : ∀ j, ∫ ω, devVec μ Y ω j ∂μ = 0 := fun j ↦ by
    simpa only [expectVec_apply, Pi.zero_apply] using congr_fun
      (expectVec_devVec μ fun k ↦ integrable_of_two (memLp_two_of_four (hY k))) j
  have hEY2 : ∀ jk, ∫ ω, devVecSq μ Y ω jk ∂μ = Matrix.vec (covYY μ Y) jk := fun jk ↦ by
    simpa only [expectVec_apply] using congr_fun (expectVec_devVecSq_eq_vec_covYY μ Y) jk
  rw [augCovYY_eq_expectMat_augInnovation μ hY]
  ext a b
  simp only [expectMat_apply, Matrix.vecMulVec_apply, ProbabilityTheory.vecCov_apply]
  change ∫ ω, augInnovation (covYY μ Y) (devVec μ Y ω) a *
      augInnovation (covYY μ Y) (devVec μ Y ω) b ∂μ =
    ∫ ω, (Sum.elim (devVec μ Y ω) (devVecSq μ Y ω) a -
        ∫ ω', Sum.elim (devVec μ Y ω') (devVecSq μ Y ω') a ∂μ) *
      (Sum.elim (devVec μ Y ω) (devVecSq μ Y ω) b -
        ∫ ω', Sum.elim (devVec μ Y ω') (devVecSq μ Y ω') b ∂μ) ∂μ
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  cases a <;> cases b <;>
    simp only [Sum.elim_inl, Sum.elim_inr, augInnovation_apply_inl, augInnovation_apply_inr,
      hEY, hEY2, sub_zero, ← devVecSq_def]

/-- The augmented measurement covariance matrix `P_{Y Y}` is positive semidefinite for any finite
measurement dimension `m` and `L⁴`-integrable measurement vector `Y`. -/
theorem augCovYY_posSemidef {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Finite m] {Y : Ω → (m → ℝ)} (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    (augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y)).PosSemidef := by
  rw [augCovYY_eq_vecCov μ hY]
  refine ProbabilityTheory.posSemidef_vecCov fun idx ↦ ?_
  rcases idx with j | jk
  · exact memLp_two_of_four (memLp_four_devVec hY j)
  · exact memLp_two_devVecSq hY jk

/-! ### Part A.3: Link `quadErrorCov` to True Bochner Error Covariance -/

/-- For any unbiased quadratic estimator (`A = -C v(P_{yy})`), the true Bochner error covariance
`E[(x - g_Q(y))(x - g_Q(y))^T]` equals `quadErrorCov P_{xx} P_{x Y} P_{Y Y} [B  C]`. -/
theorem expectMat_quadError_self_eq_quadErrorCov {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    {A : n → ℝ} (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ)
    (hA : A = -(C *ᵥ Matrix.vec (covYY μ Y)))
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y A B C ω) (quadError μ X Y A B C ω)) =
      quadErrorCov (covYY μ X) (augCovXY (covXY μ X Y) (covXY2 μ X Y))
        (augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y)) (augGain B C) := by
  set K := augGain B C
  set Z : Ω → (m ⊕ (m × m) → ℝ) := fun ω ↦ augInnovation (covYY μ Y) (devVec μ Y ω)
  have hdevX := memLp_two_devVec hX
  have hZ := memLp_two_augInnovation hY
  have hXX : ∀ i j, Integrable (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (devVec μ X ω) i j) μ :=
    fun i j ↦ (hdevX i).integrable_mul (hdevX j)
  have hXZ : ∀ i a, Integrable (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (Z ω) i a) μ :=
    fun i a ↦ (hdevX i).integrable_mul (hZ a)
  have hZX : ∀ a j, Integrable (fun ω ↦ Matrix.vecMulVec (Z ω) (devVec μ X ω) a j) μ :=
    fun a j ↦ (hZ a).integrable_mul (hdevX j)
  have hZZ : ∀ a b, Integrable (fun ω ↦ Matrix.vecMulVec (Z ω) (Z ω) a b) μ :=
    fun a b ↦ (hZ a).integrable_mul (hZ b)
  have hT2 := integrable_mat_mul_right Kᵀ hXZ
  have hT3 := integrable_mat_mul_left K hZX
  have hT4 := integrable_mat_mul_right Kᵀ (integrable_mat_mul_left K hZZ)
  have h12 : ∀ i j, Integrable (fun ω ↦ (Matrix.vecMulVec (devVec μ X ω) (devVec μ X ω) -
      Matrix.vecMulVec (devVec μ X ω) (Z ω) * Kᵀ) i j) μ := fun i j ↦ (hXX i j).sub (hT2 i j)
  have h123 : ∀ i j, Integrable (fun ω ↦ (Matrix.vecMulVec (devVec μ X ω) (devVec μ X ω) -
      Matrix.vecMulVec (devVec μ X ω) (Z ω) * Kᵀ -
      K * Matrix.vecMulVec (Z ω) (devVec μ X ω)) i j) μ := fun i j ↦ (h12 i j).sub (hT3 i j)
  have hDecomp : ∀ ω, Matrix.vecMulVec (quadError μ X Y A B C ω) (quadError μ X Y A B C ω) =
      Matrix.vecMulVec (devVec μ X ω) (devVec μ X ω) -
        Matrix.vecMulVec (devVec μ X ω) (Z ω) * Kᵀ -
        K * Matrix.vecMulVec (Z ω) (devVec μ X ω) +
        K * Matrix.vecMulVec (Z ω) (Z ω) * Kᵀ := fun ω ↦ by
    rw [quadError_eq_devVec_sub_augGain_mulVec μ X Y B C hA ω]
    change Matrix.vecMulVec (devVec μ X ω - K *ᵥ Z ω) (devVec μ X ω - K *ᵥ Z ω) = _
    rw [vecMulVec_sub_left', vecMulVec_sub_right', vecMulVec_sub_right',
      vecMulVec_mulVec_left', vecMulVec_mulVec_right', vecMulVec_mulVec_right',
      vecMulVec_mulVec_left']
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
  simp_rw [hDecomp]
  rw [expectMat_add μ h123 hT4, expectMat_sub μ h12 hT3, expectMat_sub μ hXX hT2,
    ← expectMat_mul μ Kᵀ hXZ, ← mul_expectMat μ K hZX,
    ← expectMat_mul μ Kᵀ (integrable_mat_mul_left K hZZ), ← mul_expectMat μ K hZZ]
  have hZXT : expectMat μ (fun ω ↦ Matrix.vecMulVec (Z ω) (devVec μ X ω)) =
      (expectMat μ (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (Z ω)))ᵀ := by
    rw [expectMat_transpose]; ext a j; simp [Matrix.vecMulVec_apply]
  rw [hZXT, ← covYY_def, ← augCovXY_eq_expectMat_augInnovation μ hX hY,
    ← augCovYY_eq_expectMat_augInnovation μ hY, quadErrorCov_def]

/-- Exact probabilistic posterior error covariance of the optimal quadratic estimator
(`main.tex:259`, Eq. (36)): when `A* = -C* v(P_{yy})` and `[B*  C*] P_{Y Y} = P_{x Y}`,
`E[(x - g*_Q(y))(x - g*_Q(y))^T] = P_{xx} - K* P_{Y Y} (K*)^T`. -/
theorem expectMat_quadError_self_optimal {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    {Astar : n → ℝ} (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hA : Astar = -(Cstar *ᵥ Matrix.vec (covYY μ Y)))
    (hK : augGain Bstar Cstar *
        augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) =
      augCovXY (covXY μ X Y) (covXY2 μ X Y))
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω)
          (quadError μ X Y Astar Bstar Cstar ω)) =
      covYY μ X - augGain Bstar Cstar *
        augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) * (augGain Bstar Cstar)ᵀ := by
  rw [expectMat_quadError_self_eq_quadErrorCov μ Bstar Cstar hA hX hY]
  exact quadErrorCov_eq_sub_of_optimal _ _ _ _ hK
    (augCovYY_isSymm (covYY_isSymm μ Y) (covY2Y_eq_transpose_covYY2 μ Y) (covY2Y2_isSymm μ Y))

/-! ### Part A.4: Full Probabilistic MMSE Optimality and QMMSE `⪯` LMMSE -/

/-- Exact orthogonal decomposition of the error covariance for ANY candidate quadratic estimator
`(A, B, C)` (with arbitrary bias `A`): whenever `(A*, B*, C*)` satisfies the three orthogonality
equations, the error covariance of `g_Q` equals the optimal error covariance plus the covariance of
`g*_Q(Y) - g_Q(Y)`. -/
theorem expectMat_quadError_sub_optimal_eq {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (A : n → ℝ) (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ)
    (hOrtho1 : expectVec μ (quadError μ X Y Astar Bstar Cstar) = 0)
    (hOrtho2 : expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω)) = 0)
    (hOrtho3 : expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) = 0)
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec
          (X ω - quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))
          (X ω - quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))) =
      expectMat μ (fun ω ↦
        Matrix.vecMulVec
          (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω))
          (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω))) +
      expectMat μ (fun ω ↦
        Matrix.vecMulVec
          (quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω) -
            quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))
          (quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω) -
            quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))) := by
  set eStar := quadError μ X Y Astar Bstar Cstar
  set Δ : Ω → (n → ℝ) := fun ω ↦
    quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω) -
      quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω)
  have hdevX := memLp_two_devVec hX
  have hdevY : ∀ j, MemLp (fun ω ↦ devVec μ Y ω j) 2 μ :=
    fun j ↦ memLp_two_of_four (memLp_four_devVec hY j)
  have hdevY2 := memLp_two_devVecSq hY
  have hEStar : ∀ i, MemLp (fun ω ↦ eStar ω i) 2 μ := fun i ↦ by
    simp only [eStar, quadError_apply]
    exact (((hdevX i).sub (memLp_const _)).sub (ProbabilityTheory.memLp_mulVec Bstar hdevY i)).sub
      (ProbabilityTheory.memLp_mulVec Cstar hdevY2 i)
  have hΔEq : ∀ ω, Δ ω = quadraticEstimator (Astar - A - expectVec μ X) (expectVec μ X)
      (Bstar - B) (Cstar - C) (expectVec μ Y) (Y ω) := fun ω ↦ by
    ext i; simp only [Δ, Pi.sub_apply, quadraticEstimator_apply, Matrix.sub_mulVec]; ring
  have hΔMem : ∀ i, MemLp (fun ω ↦ Δ ω i) 2 μ := fun i ↦ by
    have hEq : (fun ω ↦ Δ ω i) = fun ω ↦ (Astar i - A i) + ((Bstar - B) *ᵥ devVec μ Y ω) i +
        ((Cstar - C) *ᵥ devVecSq μ Y ω) i := by
      funext ω; rw [hΔEq ω]
      simp only [quadraticEstimator_apply, Pi.sub_apply, ← devVec_def, ← devVecSq_def]; ring
    rw [hEq]
    exact ((memLp_const _).add (ProbabilityTheory.memLp_mulVec (Bstar - B) hdevY i)).add
      (ProbabilityTheory.memLp_mulVec (Cstar - C) hdevY2 i)
  have hCrossZero : expectMat μ (fun ω ↦ Matrix.vecMulVec (eStar ω) (Δ ω)) = 0 := by
    simp_rw [hΔEq]
    rw [expectMat_quadError_quadraticEstimator μ Astar Bstar Cstar
      (Astar - A - expectVec μ X) (Bstar - B) (Cstar - C)
      (fun i ↦ integrable_of_two (hX i)) (fun j ↦ integrable_of_two (memLp_two_of_four (hY j)))
      (fun i j ↦ (hdevX i).integrable_mul (hdevY j))
      (fun j₁ j₂ ↦ (hdevY j₁).integrable_mul (hdevY j₂))
      (fun jk j ↦ (hdevY2 jk).integrable_mul (hdevY j))
      (fun i jk ↦ (hdevX i).integrable_mul (hdevY2 jk))
      (fun j jk ↦ (hdevY j).integrable_mul (hdevY2 jk))
      (fun jk₁ jk₂ ↦ (hdevY2 jk₁).integrable_mul (hdevY2 jk₂)),
      hOrtho1, hOrtho2, hOrtho3]
    ext i j; simp
  have hCrossZeroT : expectMat μ (fun ω ↦ Matrix.vecMulVec (Δ ω) (eStar ω)) = 0 := by
    have hT : expectMat μ (fun ω ↦ Matrix.vecMulVec (Δ ω) (eStar ω)) =
        (expectMat μ (fun ω ↦ Matrix.vecMulVec (eStar ω) (Δ ω)))ᵀ := by
      rw [expectMat_transpose]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [hT, hCrossZero, transpose_zero]
  have hSplit : ∀ ω, X ω - quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω) =
      eStar ω + Δ ω := fun ω ↦ by
    simp only [eStar, ← sub_quadraticEstimator_eq_quadError, Δ]
    ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hExpand : ∀ ω, Matrix.vecMulVec (eStar ω + Δ ω) (eStar ω + Δ ω) =
      Matrix.vecMulVec (eStar ω) (eStar ω) + Matrix.vecMulVec (eStar ω) (Δ ω) +
        Matrix.vecMulVec (Δ ω) (eStar ω) + Matrix.vecMulVec (Δ ω) (Δ ω) := fun ω ↦ by
    rw [vecMulVec_add_left', vecMulVec_add_right', vecMulVec_add_right']
    ext i j; simp only [Matrix.add_apply]; ring
  have hEE : ∀ i j, Integrable (fun ω ↦ Matrix.vecMulVec (eStar ω) (eStar ω) i j) μ :=
    fun i j ↦ (hEStar i).integrable_mul (hEStar j)
  have hED : ∀ i j, Integrable (fun ω ↦ Matrix.vecMulVec (eStar ω) (Δ ω) i j) μ :=
    fun i j ↦ (hEStar i).integrable_mul (hΔMem j)
  have hDE : ∀ i j, Integrable (fun ω ↦ Matrix.vecMulVec (Δ ω) (eStar ω) i j) μ :=
    fun i j ↦ (hΔMem i).integrable_mul (hEStar j)
  have hDD : ∀ i j, Integrable (fun ω ↦ Matrix.vecMulVec (Δ ω) (Δ ω) i j) μ :=
    fun i j ↦ (hΔMem i).integrable_mul (hΔMem j)
  have h12 : ∀ i j, Integrable (fun ω ↦ (Matrix.vecMulVec (eStar ω) (eStar ω) +
      Matrix.vecMulVec (eStar ω) (Δ ω)) i j) μ := fun i j ↦ (hEE i j).add (hED i j)
  have h123 : ∀ i j, Integrable (fun ω ↦ (Matrix.vecMulVec (eStar ω) (eStar ω) +
      Matrix.vecMulVec (eStar ω) (Δ ω) + Matrix.vecMulVec (Δ ω) (eStar ω)) i j) μ :=
    fun i j ↦ (h12 i j).add (hDE i j)
  simp_rw [hSplit, hExpand]
  rw [expectMat_add μ h123 hDD, expectMat_add μ h12 hDE, expectMat_add μ hEE hED,
    hCrossZero, hCrossZeroT, add_zero, add_zero]
  simp_rw [eStar, ← sub_quadraticEstimator_eq_quadError]; rfl

/-- Full probabilistic MMSE optimality in the positive-semidefinite Loewner order over all
quadratic estimators `(A, B, C)` with arbitrary bias `A`. -/
theorem expectMat_quadError_sub_optimal_posSemidef {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] [Finite n] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (A : n → ℝ) (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ)
    (hOrtho1 : expectVec μ (quadError μ X Y Astar Bstar Cstar) = 0)
    (hOrtho2 : expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω)) = 0)
    (hOrtho3 : expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) = 0)
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    (expectMat μ (fun ω ↦
          Matrix.vecMulVec
            (X ω - quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))
            (X ω - quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))) -
        expectMat μ (fun ω ↦
          Matrix.vecMulVec
            (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω))
            (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω)))
      ).PosSemidef := by
  rw [expectMat_quadError_sub_optimal_eq μ Astar Bstar Cstar A B C hOrtho1 hOrtho2 hOrtho3 hX hY,
    add_sub_cancel_left]
  have hdevY : ∀ j, MemLp (fun ω ↦ devVec μ Y ω j) 2 μ :=
    fun j ↦ memLp_two_of_four (memLp_four_devVec hY j)
  refine expectMat_vecMulVec_self_posSemidef fun i ↦ ?_
  have hEq : (fun ω ↦ (quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω) -
        quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω)) i) = fun ω ↦
      (Astar i - A i) + ((Bstar - B) *ᵥ devVec μ Y ω) i +
        ((Cstar - C) *ᵥ devVecSq μ Y ω) i := by
    funext ω
    simp only [Pi.sub_apply, quadraticEstimator_apply, Matrix.sub_mulVec, ← devVec_def,
      ← devVecSq_def]; ring
  rw [hEq]
  exact ((memLp_const _).add (ProbabilityTheory.memLp_mulVec (Bstar - B) hdevY i)).add
    (ProbabilityTheory.memLp_mulVec (Cstar - C) (memLp_two_devVecSq hY) i)

/-- Full probabilistic MMSE trace optimality: the optimal quadratic estimator achieves total mean
square error `≤` every candidate quadratic estimator `(A, B, C)`. -/
theorem trace_expectMat_quadError_le {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] [Fintype n] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (A : n → ℝ) (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ)
    (hOrtho1 : expectVec μ (quadError μ X Y Astar Bstar Cstar) = 0)
    (hOrtho2 : expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω)) = 0)
    (hOrtho3 : expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) = 0)
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    (expectMat μ (fun ω ↦
        Matrix.vecMulVec
          (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω))
          (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω)))
      ).trace ≤
      (expectMat μ (fun ω ↦
        Matrix.vecMulVec
          (X ω - quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))
          (X ω - quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω)))).trace := by
  have hTr := (expectMat_quadError_sub_optimal_posSemidef μ Astar Bstar Cstar A B C
    hOrtho1 hOrtho2 hOrtho3 hX hY).trace_nonneg
  rw [Matrix.trace_sub] at hTr; linarith

/-- QMMSE dominates LMMSE (`main.tex:113, 120, 499`): specializing `C = 0`, the optimal quadratic
estimator achieves error covariance `⪯` and total MSE trace `≤` every linear/affine estimator
`linearEstimator A E[X] B E[Y] (Y ω)`. -/
theorem expectMat_quadError_le_linearEstimator {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] [Fintype n] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (A : n → ℝ) (B : Matrix n m ℝ)
    (hOrtho1 : expectVec μ (quadError μ X Y Astar Bstar Cstar) = 0)
    (hOrtho2 : expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω)) = 0)
    (hOrtho3 : expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) = 0)
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    (expectMat μ (fun ω ↦
          Matrix.vecMulVec
            (X ω - linearEstimator A (expectVec μ X) B (expectVec μ Y) (Y ω))
            (X ω - linearEstimator A (expectVec μ X) B (expectVec μ Y) (Y ω))) -
        expectMat μ (fun ω ↦
          Matrix.vecMulVec
            (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω))
            (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω)))
      ).PosSemidef ∧
    (expectMat μ (fun ω ↦
        Matrix.vecMulVec
          (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω))
          (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω)))
      ).trace ≤
      (expectMat μ (fun ω ↦
        Matrix.vecMulVec
          (X ω - linearEstimator A (expectVec μ X) B (expectVec μ Y) (Y ω))
          (X ω - linearEstimator A (expectVec μ X) B (expectVec μ Y) (Y ω)))).trace := by
  have hLin : ∀ ω, linearEstimator A (expectVec μ X) B (expectVec μ Y) (Y ω) =
      quadraticEstimator A (expectVec μ X) B 0 (expectVec μ Y) (Y ω) :=
    fun ω ↦ (quadraticEstimator_zero_quad A (expectVec μ X) B (expectVec μ Y) (Y ω)).symm
  simp_rw [hLin]
  exact ⟨expectMat_quadError_sub_optimal_posSemidef μ Astar Bstar Cstar A B 0
      hOrtho1 hOrtho2 hOrtho3 hX hY,
    trace_expectMat_quadError_le μ Astar Bstar Cstar A B 0 hOrtho1 hOrtho2 hOrtho3 hX hY⟩

/-! ### Part B.1: Singularity of Full-Kronecker `P_{Y Y}` for `|m| ≥ 2` -/

/-- Duplicate columns in the full-Kronecker augmented covariance matrix: for any `i j : m`, column
`Sum.inr (i, j)` coincides identically with column `Sum.inr (j, i)` in `augCovYY`. -/
theorem augCovYY_col_swap_eq {_ : MeasurableSpace Ω} (μ : Measure Ω) (Y : Ω → (m → ℝ))
    (i j : m) (r : m ⊕ (m × m)) :
    augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) r (Sum.inr (i, j)) =
      augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) r (Sum.inr (j, i)) := by
  rcases r with a | ab
  · simp only [augCovYY_apply_inl_inr, covYY2_apply]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  · simp only [augCovYY_apply_inr_inr, covY2Y2_apply, Matrix.vec]
    have h4 :
        ∫ ω, (devVec μ Y ω ab.1 * devVec μ Y ω ab.2) * (devVec μ Y ω i * devVec μ Y ω j) ∂μ =
          ∫ ω, (devVec μ Y ω ab.1 * devVec μ Y ω ab.2) * (devVec μ Y ω j * devVec μ Y ω i) ∂μ :=
      integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    rw [h4, (covYY_isSymm μ Y).apply j i]

/-- Case-1 source disproof (`main.tex:191, 204, 255`): whenever `m` has two distinct indices
`i ≠ j`, the full-Kronecker augmented covariance matrix `P_{Y Y}` is identically singular
(`det = 0`), regardless of the distribution of `Y`. -/
theorem det_augCovYY_eq_zero_of_ne {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype m] [DecidableEq m] (Y : Ω → (m → ℝ)) (hne : ∃ i j : m, i ≠ j) :
    (augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y)).det = 0 := by
  rcases hne with ⟨i, j, hij⟩
  have hcolne : (Sum.inr (i, j) : m ⊕ (m × m)) ≠ Sum.inr (j, i) :=
    fun h ↦ hij (congr_arg Prod.fst (Sum.inr.inj h))
  exact Matrix.det_zero_of_column_eq hcolne (augCovYY_col_swap_eq μ Y i j)

/-- Whenever `2 ≤ Fintype.card m`, the determinant of the full-Kronecker augmented covariance
matrix `P_{Y Y}` is never a unit, so `P_{Y Y}⁻¹` cannot invert `P_{Y Y}`. -/
theorem not_isUnit_det_augCovYY_of_two_le_card {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype m] [DecidableEq m] (Y : Ω → (m → ℝ)) (hm : 2 ≤ Fintype.card m) :
    ¬ IsUnit (augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y)).det := by
  have _ : Nontrivial m := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [det_augCovYY_eq_zero_of_ne μ Y (exists_pair_ne m)]
  exact not_isUnit_zero

/-! ### Part B.2: Sharp Repair 1 — Normal-Equation Consistency and Uniqueness for All `m` -/

private theorem exists_mul_eq_of_isSymm_ker_le [Fintype l]
    {A : Matrix l l ℝ} (hSymm : A.IsSymm) (B : Matrix n l ℝ)
    (hKer : ∀ v : l → ℝ, A *ᵥ v = 0 → B *ᵥ v = 0) :
    ∃ K : Matrix n l ℝ, K * A = B := by
  have hRow : ∀ i : n, ∃ k : l → ℝ, A *ᵥ k = B i := fun i ↦ by
    let W : Submodule ℝ (EuclideanSpace ℝ l) :=
      Submodule.map (WithLp.linearEquiv 2 ℝ (l → ℝ)).symm.toLinearMap
        (LinearMap.range A.mulVecLin)
    let bE : EuclideanSpace ℝ l := WithLp.toLp 2 (B i)
    let w := W.starProjection bE
    let v := bE - w
    have hw : w ∈ W := W.starProjection_apply_mem bE
    have hv : v ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal bE
    have hAv : A *ᵥ v.ofLp = 0 := by
      have hDot : ∀ x : l → ℝ, x ⬝ᵥ (A *ᵥ v.ofLp) = 0 := fun x ↦ by
        have hInner : inner ℝ (WithLp.toLp 2 (A *ᵥ x)) v = 0 :=
          (Submodule.mem_orthogonal W v).mp hv _ ⟨A *ᵥ x, ⟨x, rfl⟩, rfl⟩
        rw [EuclideanSpace.inner_eq_star_dotProduct] at hInner
        simp only [star_trivial] at hInner
        have hEq : v.ofLp ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ v.ofLp) := by
          calc v.ofLp ⬝ᵥ (A *ᵥ x) = (v.ofLp ᵥ* A) ⬝ᵥ x := Matrix.dotProduct_mulVec v.ofLp A x
            _ = (Aᵀ *ᵥ v.ofLp) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
            _ = x ⬝ᵥ (A *ᵥ v.ofLp) := by rw [hSymm.eq, dotProduct_comm]
        rwa [← hEq]
      have hSq : (A *ᵥ v.ofLp) ⬝ᵥ (A *ᵥ v.ofLp) = 0 := hDot (A *ᵥ v.ofLp)
      ext j
      exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        mul_self_nonneg ((A *ᵥ v.ofLp) r)).mp hSq j (Finset.mem_univ j))
    have hBv : B i ⬝ᵥ v.ofLp = 0 := by
      simpa only [mulVec, Pi.zero_apply] using congr_fun (hKer v.ofLp hAv) i
    have hInnerVV : inner ℝ v v = 0 := by
      have hInnerBV : inner ℝ bE v = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [bE, star_trivial, dotProduct_comm]; exact hBv
      rw [show inner ℝ v v = inner ℝ (bE - w) v from rfl, inner_sub_left, hInnerBV,
        (Submodule.mem_orthogonal W v).mp hv w hw, sub_zero]
    have hbW : bE ∈ W := by rw [sub_eq_zero.mp (inner_self_eq_zero.mp hInnerVV)]; exact hw
    rcases hbW with ⟨y, ⟨k, hk⟩, hy⟩
    have hy' : y = B i := by simpa [bE] using congr_arg WithLp.ofLp hy
    exact ⟨k, by simpa [hy'] using hk⟩
  choose K hK using hRow
  refine ⟨Matrix.of K, ?_⟩
  ext i j
  calc (Matrix.of K * A) i j = ∑ r, K i r * A r j := rfl
    _ = ∑ r, A j r * K i r := Finset.sum_congr rfl fun r _ ↦ by rw [hSymm.apply r j, mul_comm]
    _ = B i j := congr_fun (hK i) j

/-- Sharp Repair 1 (unconditional consistency): for ANY finite measurement dimension `m` and any
probability measure `μ` with `X ∈ L²` and `Y ∈ L⁴`, the coupled normal equations
`[B*  C*] P_{Y Y} = P_{x Y}` ALWAYS admit a solution `(B*, C*)`, even though `P_{Y Y}` is singular
for `|m| ≥ 2`. -/
theorem exists_augGain_mul_augCovYY_eq_augCovXY {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 4 μ) :
    ∃ (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ),
      augGain Bstar Cstar *
          augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) =
        augCovXY (covXY μ X Y) (covXY2 μ X Y) := by
  set Z : Ω → (m ⊕ (m × m) → ℝ) := fun ω ↦ augInnovation (covYY μ Y) (devVec μ Y ω)
  have hdevX := memLp_two_devVec hX
  have hZ := memLp_two_augInnovation hY
  have hKer : ∀ v : m ⊕ (m × m) → ℝ,
      augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) *ᵥ v = 0 →
      augCovXY (covXY μ X Y) (covXY2 μ X Y) *ᵥ v = 0 := fun v hv ↦ by
    rw [augCovYY_eq_expectMat_augInnovation μ hY] at hv
    have hZeroInt : ∫ ω, (v ⬝ᵥ Z ω) ^ 2 ∂μ = 0 := by
      rw [← dotProduct_expectMat_vecMulVec_self hZ v, hv, dotProduct_zero]
    have hVZMem : MemLp (fun ω ↦ v ⬝ᵥ Z ω) 2 μ :=
      MeasureTheory.memLp_finsetSum _ fun a _ ↦ (hZ a).const_mul (v a)
    have hSqInt : Integrable (fun ω ↦ (v ⬝ᵥ Z ω) ^ 2) μ := by
      simpa only [sq] using integrable_mul_of_two hVZMem hVZMem
    have hVZAE : ∀ᵐ ω ∂μ, v ⬝ᵥ Z ω = 0 := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ sq_nonneg (v ⬝ᵥ Z ω)) hSqInt).mp hZeroInt] with ω hω
      exact sq_eq_zero_iff.mp hω
    rw [augCovXY_eq_expectMat_augInnovation μ hX hY]
    ext i
    simp only [mulVec, dotProduct, expectMat_apply, Matrix.vecMulVec_apply, Pi.zero_apply]
    have hTermInt : ∀ a, Integrable (fun ω ↦ devVec μ X ω i * Z ω a * v a) μ := fun a ↦
      ((hdevX i).integrable_mul (hZ a)).mul_const (v a)
    calc
      ∑ a, (∫ ω, devVec μ X ω i * Z ω a ∂μ) * v a
          = ∑ a, ∫ ω, devVec μ X ω i * Z ω a * v a ∂μ :=
            Finset.sum_congr rfl fun a _ ↦ (integral_mul_const _ _).symm
      _ = ∫ ω, ∑ a, devVec μ X ω i * Z ω a * v a ∂μ :=
            (MeasureTheory.integral_finsetSum _ fun a _ ↦ hTermInt a).symm
      _ = ∫ ω, devVec μ X ω i * (v ⬝ᵥ Z ω) ∂μ := integral_congr_ae (Eventually.of_forall fun ω ↦ by
            simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
      _ = ∫ _ω, (0 : ℝ) ∂μ := integral_congr_ae (by filter_upwards [hVZAE] with ω hω; simp [hω])
      _ = 0 := integral_zero _ _
  have hSymm := augCovYY_isSymm (covYY_isSymm μ Y) (covY2Y_eq_transpose_covYY2 μ Y)
    (covY2Y2_isSymm μ Y)
  rcases exists_mul_eq_of_isSymm_ker_le hSymm (augCovXY (covXY μ X Y) (covXY2 μ X Y)) hKer with
    ⟨K, hK⟩
  refine ⟨Matrix.of fun i j ↦ K i (Sum.inl j), Matrix.of fun i jk ↦ K i (Sum.inr jk), ?_⟩
  have hKeq : augGain (Matrix.of fun i j ↦ K i (Sum.inl j))
      (Matrix.of fun i jk ↦ K i (Sum.inr jk)) = K := by
    ext i (j | jk) <;> simp [augGain_apply_inl, augGain_apply_inr]
  rwa [hKeq]

/-- Uniqueness of the optimal posterior error covariance: any two solutions `K₁, K₂` of
`K P_{Y Y} = P_{x Y}` (with symmetric `P_{Y Y}`) yield the exact same posterior error covariance
`P_{xx} - K₁ P_{Y Y} K₁^T = P_{xx} - K₂ P_{Y Y} K₂^T`. -/
theorem quadErrorCov_unique_of_normal_eq [Fintype m] (Pxx : Matrix n n ℝ)
    (Pxy_aug : Matrix n (m ⊕ (m × m)) ℝ) (Pyy_aug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ)
    (K₁ K₂ : Matrix n (m ⊕ (m × m)) ℝ)
    (hK₁ : K₁ * Pyy_aug = Pxy_aug) (hK₂ : K₂ * Pyy_aug = Pxy_aug) (hSymm : Pyy_aug.IsSymm) :
    Pxx - K₁ * Pyy_aug * K₁ᵀ = Pxx - K₂ * Pyy_aug * K₂ᵀ := by
  have hEq : K₁ * Pyy_aug * K₁ᵀ = K₂ * Pyy_aug * K₂ᵀ :=
    calc K₁ * Pyy_aug * K₁ᵀ = (K₂ * Pyy_aug) * K₁ᵀ := by rw [hK₁, hK₂]
      _ = K₂ * (K₁ * Pyy_aug)ᵀ := by rw [Matrix.mul_assoc, transpose_mul, hSymm.eq]
      _ = K₂ * (K₂ * Pyy_aug)ᵀ := by rw [hK₁, hK₂]
      _ = K₂ * Pyy_aug * K₂ᵀ := by rw [transpose_mul, hSymm.eq, ← Matrix.mul_assoc]
  rw [hEq]

/-! ### Part B.3: Sharp Repair 2 — Deduplicated Half-Vectorization on `Fin m ⊕ SymPair m` -/

/-- Upper-triangular index pairs `(a, b) : Fin m × Fin m` with `a ≤ b`, indexing the deduplicated
half-vectorization of the symmetric Kronecker square `δy^[2]`. -/
abbrev SymPair (m : ℕ) := { p : Fin m × Fin m // p.1 ≤ p.2 }

/-- Canonical projection sending `(a, b)` to its sorted upper-triangular representative
`(min a b, max a b) : SymPair m`. -/
def symPairOf {m : ℕ} (a b : Fin m) : SymPair m := ⟨(min a b, max a b), min_le_max⟩

/-- Deduplicated half-vectorized Kronecker square `v^[2]_sym : SymPair m → ℝ`. -/
def vecSqSym {m : ℕ} (v : Fin m → ℝ) (p : SymPair m) : ℝ := v p.1.1 * v p.1.2

theorem vecSqSym_def {m : ℕ} (v : Fin m → ℝ) : vecSqSym v = fun p ↦ v p.1.1 * v p.1.2 := by rfl

@[simp]
theorem vecSqSym_apply {m : ℕ} (v : Fin m → ℝ) (p : SymPair m) :
    vecSqSym v p = v p.1.1 * v p.1.2 := by rfl

/-- Deduplicated augmented innovation vector on `Fin m ⊕ SymPair m`. -/
def augInnovationSym {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ) (δy : Fin m → ℝ) :
    Fin m ⊕ SymPair m → ℝ :=
  Sum.elim δy (fun p ↦ vecSqSym δy p - Matrix.vec Pyy p.1)

theorem augInnovationSym_def {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ) (δy : Fin m → ℝ) :
    augInnovationSym Pyy δy = Sum.elim δy (fun p ↦ vecSqSym δy p - Matrix.vec Pyy p.1) := by
  rfl

@[simp]
theorem augInnovationSym_apply_inl {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ) (δy : Fin m → ℝ)
    (j : Fin m) : augInnovationSym Pyy δy (Sum.inl j) = δy j := by rfl

@[simp]
theorem augInnovationSym_apply_inr {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ) (δy : Fin m → ℝ)
    (p : SymPair m) : augInnovationSym Pyy δy (Sum.inr p) = vecSqSym δy p - Matrix.vec Pyy p.1 := by
  rfl

/-- Deduplicated augmented state-measurement cross-covariance on `Fin m ⊕ SymPair m`. -/
def augCovXYSym {m : ℕ} (Pxy : Matrix n (Fin m) ℝ) (Pxy2 : Matrix n (Fin m × Fin m) ℝ) :
    Matrix n (Fin m ⊕ SymPair m) ℝ :=
  (augCovXY Pxy Pxy2).submatrix id (Sum.map id Subtype.val)

theorem augCovXYSym_def {m : ℕ} (Pxy : Matrix n (Fin m) ℝ) (Pxy2 : Matrix n (Fin m × Fin m) ℝ) :
    augCovXYSym Pxy Pxy2 = (augCovXY Pxy Pxy2).submatrix id (Sum.map id Subtype.val) := by rfl

@[simp]
theorem augCovXYSym_apply_inl {m : ℕ} (Pxy : Matrix n (Fin m) ℝ)
    (Pxy2 : Matrix n (Fin m × Fin m) ℝ) (i : n) (j : Fin m) :
    augCovXYSym Pxy Pxy2 i (Sum.inl j) = Pxy i j := by simp [augCovXYSym]

@[simp]
theorem augCovXYSym_apply_inr {m : ℕ} (Pxy : Matrix n (Fin m) ℝ)
    (Pxy2 : Matrix n (Fin m × Fin m) ℝ) (i : n) (p : SymPair m) :
    augCovXYSym Pxy Pxy2 i (Sum.inr p) = Pxy2 i p.1 := by simp [augCovXYSym]

/-- Deduplicated augmented measurement auto-covariance on `Fin m ⊕ SymPair m`. -/
def augCovYYSym {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ) (Pyy2 : Matrix (Fin m) (Fin m × Fin m) ℝ)
    (Py2y : Matrix (Fin m × Fin m) (Fin m) ℝ) (Py2y2 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) :
    Matrix (Fin m ⊕ SymPair m) (Fin m ⊕ SymPair m) ℝ :=
  (augCovYY Pyy Pyy2 Py2y Py2y2).submatrix (Sum.map id Subtype.val) (Sum.map id Subtype.val)

theorem augCovYYSym_def {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ)
    (Pyy2 : Matrix (Fin m) (Fin m × Fin m) ℝ) (Py2y : Matrix (Fin m × Fin m) (Fin m) ℝ)
    (Py2y2 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) :
    augCovYYSym Pyy Pyy2 Py2y Py2y2 =
      (augCovYY Pyy Pyy2 Py2y Py2y2).submatrix
        (Sum.map id Subtype.val) (Sum.map id Subtype.val) := by rfl

@[simp]
theorem augCovYYSym_apply_inl_inl {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ)
    (Pyy2 : Matrix (Fin m) (Fin m × Fin m) ℝ) (Py2y : Matrix (Fin m × Fin m) (Fin m) ℝ)
    (Py2y2 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) (i j : Fin m) :
    augCovYYSym Pyy Pyy2 Py2y Py2y2 (Sum.inl i) (Sum.inl j) = Pyy i j := by simp [augCovYYSym]

@[simp]
theorem augCovYYSym_apply_inl_inr {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ)
    (Pyy2 : Matrix (Fin m) (Fin m × Fin m) ℝ) (Py2y : Matrix (Fin m × Fin m) (Fin m) ℝ)
    (Py2y2 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) (i : Fin m) (p : SymPair m) :
    augCovYYSym Pyy Pyy2 Py2y Py2y2 (Sum.inl i) (Sum.inr p) = Pyy2 i p.1 := by simp [augCovYYSym]

@[simp]
theorem augCovYYSym_apply_inr_inl {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ)
    (Pyy2 : Matrix (Fin m) (Fin m × Fin m) ℝ) (Py2y : Matrix (Fin m × Fin m) (Fin m) ℝ)
    (Py2y2 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) (p : SymPair m) (j : Fin m) :
    augCovYYSym Pyy Pyy2 Py2y Py2y2 (Sum.inr p) (Sum.inl j) = Py2y p.1 j := by simp [augCovYYSym]

@[simp]
theorem augCovYYSym_apply_inr_inr {m : ℕ} (Pyy : Matrix (Fin m) (Fin m) ℝ)
    (Pyy2 : Matrix (Fin m) (Fin m × Fin m) ℝ) (Py2y : Matrix (Fin m × Fin m) (Fin m) ℝ)
    (Py2y2 : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ) (p q : SymPair m) :
    augCovYYSym Pyy Pyy2 Py2y Py2y2 (Sum.inr p) (Sum.inr q) =
      Py2y2 p.1 q.1 - Matrix.vec Pyy p.1 * Matrix.vec Pyy q.1 := by simp [augCovYYSym]

/-- Linear gain block extracted from a half-vectorized gain `K_sym`. -/
def liftSymGainB {m : ℕ} (K_sym : Matrix n (Fin m ⊕ SymPair m) ℝ) : Matrix n (Fin m) ℝ :=
  Matrix.of fun i j ↦ K_sym i (Sum.inl j)

theorem liftSymGainB_def {m : ℕ} (K_sym : Matrix n (Fin m ⊕ SymPair m) ℝ) :
    liftSymGainB K_sym = Matrix.of fun i j ↦ K_sym i (Sum.inl j) := by rfl

@[simp]
theorem liftSymGainB_apply {m : ℕ} (K_sym : Matrix n (Fin m ⊕ SymPair m) ℝ) (i : n) (j : Fin m) :
    liftSymGainB K_sym i j = K_sym i (Sum.inl j) := by rfl

/-- Symmetrized full-Kronecker quadratic gain block lifted from a half-vectorized gain `K_sym`:
diagonal entries `(a, a)` take `K_sym i (Sum.inr ⟨(a, a), _⟩)`, and off-diagonal entries `(a, b)`
with `a ≠ b` split the weight equally as `(1/2) * K_sym i (Sum.inr ⟨(min a b, max a b), _⟩)`. -/
noncomputable def liftSymGainC {m : ℕ} (K_sym : Matrix n (Fin m ⊕ SymPair m) ℝ) :
    Matrix n (Fin m × Fin m) ℝ :=
  Matrix.of fun i ab ↦
    if ab.1 = ab.2 then K_sym i (Sum.inr (symPairOf ab.1 ab.2))
    else (1 / 2 : ℝ) * K_sym i (Sum.inr (symPairOf ab.1 ab.2))

theorem liftSymGainC_def {m : ℕ} (K_sym : Matrix n (Fin m ⊕ SymPair m) ℝ) :
    liftSymGainC K_sym = Matrix.of fun i ab ↦
      if ab.1 = ab.2 then K_sym i (Sum.inr (symPairOf ab.1 ab.2))
      else (1 / 2 : ℝ) * K_sym i (Sum.inr (symPairOf ab.1 ab.2)) := by rfl

@[simp]
theorem liftSymGainC_apply {m : ℕ} (K_sym : Matrix n (Fin m ⊕ SymPair m) ℝ)
    (i : n) (ab : Fin m × Fin m) :
    liftSymGainC K_sym i ab =
      if ab.1 = ab.2 then K_sym i (Sum.inr (symPairOf ab.1 ab.2))
      else (1 / 2 : ℝ) * K_sym i (Sum.inr (symPairOf ab.1 ab.2)) := by rfl

private theorem sum_liftSymGainC_mul_sym {m : ℕ} (K_sym : Matrix n (Fin m ⊕ SymPair m) ℝ) (i : n)
    (f : Fin m × Fin m → ℝ) (hf : ∀ a b : Fin m, f (a, b) = f (b, a)) :
    ∑ ab : Fin m × Fin m, liftSymGainC K_sym i ab * f ab =
      ∑ p : SymPair m, K_sym i (Sum.inr p) * f p.1 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : Fin m × Fin m ↦ symPairOf ab.1 ab.2)
    (t := (Finset.univ : Finset (SymPair m))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
  by_cases hEq : a = b
  · subst hEq
    have hFib : (Finset.univ.filter fun ab : Fin m × Fin m ↦
        symPairOf ab.1 ab.2 = ⟨(a, a), hab⟩) = {(a, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, symPairOf,
        Subtype.mk.injEq, Prod.mk.injEq]
      exact ⟨fun ⟨hmin, hmax⟩ ↦
        ⟨le_antisymm (hmax ▸ le_max_left x y) (hmin ▸ min_le_left x y),
         le_antisymm (hmax ▸ le_max_right x y) (hmin ▸ min_le_right x y)⟩,
        by rintro ⟨rfl, rfl⟩; simp⟩
    rw [hFib, Finset.sum_singleton]; simp [symPairOf]
  · have hFib : (Finset.univ.filter fun ab : Fin m × Fin m ↦
        symPairOf ab.1 ab.2 = ⟨(a, b), hab⟩) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, symPairOf, Subtype.mk.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨hmin, hmax⟩
        rcases le_total x y with hxy | hyx
        · rw [min_eq_left hxy] at hmin; rw [max_eq_right hxy] at hmax; exact Or.inl ⟨hmin, hmax⟩
        · rw [min_eq_right hyx] at hmin; rw [max_eq_left hyx] at hmax; exact Or.inr ⟨hmax, hmin⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨min_eq_left hab, max_eq_right hab⟩
        · exact ⟨min_eq_right hab, max_eq_left hab⟩
    rw [hFib, Finset.sum_pair (fun h ↦ hEq (congr_arg Prod.fst h))]
    simp only [liftSymGainC_apply, hEq, Ne.symm hEq, ↓reduceIte, symPairOf]
    have h1 : (⟨(min a b, max a b), min_le_max⟩ : SymPair m) = ⟨(a, b), hab⟩ := by
      ext <;> simp [min_eq_left hab, max_eq_right hab]
    have h2 : (⟨(min b a, max b a), min_le_max⟩ : SymPair m) = ⟨(a, b), hab⟩ := by
      ext <;> simp [min_eq_right hab, max_eq_left hab]
    rw [h1, h2, hf b a]; ring

/-- Sharp Repair 2 (lifting deduplicated half-vectorization solutions to the full Kronecker
system): any solution `K_sym` of `K_sym * augCovYYSym = augCovXYSym` lifts canonically via
`liftSymGainB` / `liftSymGainC` to a full-Kronecker gain `K = augGain B* C*` that (1) produces the
exact same estimator update on every innovation `δy`, and (2) solves the full coupled normal
equations `K * augCovYY = augCovXY`. -/
theorem augGain_of_sym_solves_full {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {m : ℕ} {X : Ω → (n → ℝ)} {Y : Ω → (Fin m → ℝ)}
    (K_sym : Matrix n (Fin m ⊕ SymPair m) ℝ)
    (hSym : K_sym *
        augCovYYSym (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) =
      augCovXYSym (covXY μ X Y) (covXY2 μ X Y)) :
    (∀ δy : Fin m → ℝ,
      augGain (liftSymGainB K_sym) (liftSymGainC K_sym) *ᵥ augInnovation (covYY μ Y) δy =
        K_sym *ᵥ augInnovationSym (covYY μ Y) δy) ∧
    augGain (liftSymGainB K_sym) (liftSymGainC K_sym) *
        augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) =
      augCovXY (covXY μ X Y) (covXY2 μ X Y) := by
  have hPyySymm := covYY_isSymm μ Y
  have hAugSymm := augCovYY_isSymm hPyySymm (covY2Y_eq_transpose_covYY2 μ Y) (covY2Y2_isSymm μ Y)
  constructor
  · intro δy; ext i
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, augGain_apply_inl, augGain_apply_inr,
      liftSymGainB_apply, augInnovation_apply_inl, augInnovation_apply_inr,
      augInnovationSym_apply_inl, augInnovationSym_apply_inr]
    congr 1
    have hEqSym : ∀ p : SymPair m,
        K_sym i (Sum.inr p) * (vecSqSym δy p - Matrix.vec (covYY μ Y) p.1) =
          K_sym i (Sum.inr p) * (vecSq δy p.1 - Matrix.vec (covYY μ Y) p.1) :=
      fun p ↦ by rw [vecSqSym_apply, vecSq_apply]
    simp_rw [hEqSym]
    refine sum_liftSymGainC_mul_sym K_sym i
      (fun ab ↦ vecSq δy ab - Matrix.vec (covYY μ Y) ab) fun a b ↦ ?_
    simp only [vecSq_apply, Matrix.vec]; rw [mul_comm (δy a) (δy b), hPyySymm.apply b a]
  · ext i (j | ⟨c, d⟩)
    · have hij := congr_fun (congr_fun hSym i) (Sum.inl j)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, augGain_apply_inl, augGain_apply_inr,
        liftSymGainB_apply, augCovYY_apply_inl_inl, augCovYY_apply_inr_inl, augCovXY_apply_inl]
      rw [sum_liftSymGainC_mul_sym K_sym i (fun ab ↦ covY2Y μ Y ab j)]
      · simpa only [Matrix.mul_apply, Fintype.sum_sum_type, augCovYYSym_apply_inl_inl,
          augCovYYSym_apply_inr_inl, augCovXYSym_apply_inl] using hij
      · intro a b; simp only [covY2Y_apply]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    · let q : SymPair m := symPairOf c d
      have hColEq : ∀ r, augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) r
            (Sum.inr (c, d)) =
          augCovYY (covYY μ Y) (covYY2 μ Y) (covY2Y μ Y) (covY2Y2 μ Y) r (Sum.inr q.1) := fun r ↦ by
        rcases le_total c d with hcd | hdc
        · rw [show q.1 = (c, d) from Prod.ext (min_eq_left hcd) (max_eq_right hcd)]
        · rw [show q.1 = (d, c) from Prod.ext (min_eq_right hdc) (max_eq_left hdc)]
          exact augCovYY_col_swap_eq μ Y c d r
      have hXY2Eq : covXY2 μ X Y i (c, d) = covXY2 μ X Y i q.1 := by
        rcases le_total c d with hcd | hdc
        · rw [show q.1 = (c, d) from Prod.ext (min_eq_left hcd) (max_eq_right hcd)]
        · rw [show q.1 = (d, c) from Prod.ext (min_eq_right hdc) (max_eq_left hdc)]
          simp only [covXY2_apply]
          exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      have hiq := congr_fun (congr_fun hSym i) (Sum.inr q)
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, augGain_apply_inl, augGain_apply_inr,
        liftSymGainB_apply, augCovXY_apply_inr]
      simp_rw [hColEq]
      rw [sum_liftSymGainC_mul_sym K_sym i (fun ab ↦ augCovYY (covYY μ Y) (covYY2 μ Y)
        (covY2Y μ Y) (covY2Y2 μ Y) (Sum.inr ab) (Sum.inr q.1))]
      · rw [hXY2Eq]
        simpa only [Matrix.mul_apply, Fintype.sum_sum_type, augCovYYSym_apply_inl_inr,
          augCovYYSym_apply_inr_inr, augCovYY_apply_inl_inr, augCovYY_apply_inr_inr,
          augCovXYSym_apply_inr] using hiq
      · intro a b
        rw [← hAugSymm.apply (Sum.inr (a, b)) (Sum.inr q.1),
          ← hAugSymm.apply (Sum.inr (b, a)) (Sum.inr q.1)]
        exact augCovYY_col_swap_eq μ Y a b (Sum.inr q.1)

/-! ### Part B.4: Explicit `Fin 2` Non-Vacuity Witness (Singular Full vs. Invertible Reduced) -/

/-- Uniform probability measure on `Fin 3 × Fin 3` (two independent uniform draws from
`{-1, 0, 1}`). -/
noncomputable def twoDimGridMeasure : Measure (Fin 3 × Fin 3) :=
  ((1 / 9 : ENNReal) • Measure.count)

theorem twoDimGridMeasure_def :
    twoDimGridMeasure = ((1 / 9 : ENNReal) • Measure.count) := by rfl

/-- `twoDimGridMeasure` is a genuine probability measure on `Fin 3 × Fin 3`. -/
theorem isProbabilityMeasure_twoDimGridMeasure : IsProbabilityMeasure twoDimGridMeasure := by
  constructor
  rw [twoDimGridMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- The 2D measurement random vector `Y : Fin 3 × Fin 3 → (Fin 2 → ℝ)` taking independent values in
`{-1, 0, 1}` on each coordinate. -/
def twoDimGridY (ω : Fin 3 × Fin 3) : Fin 2 → ℝ :=
  ![(![(-1 : ℝ), 0, 1] ω.1), (![(-1 : ℝ), 0, 1] ω.2)]

theorem twoDimGridY_def (ω : Fin 3 × Fin 3) :
    twoDimGridY ω = ![(![(-1 : ℝ), 0, 1] ω.1), (![(-1 : ℝ), 0, 1] ω.2)] := by rfl

@[simp]
theorem twoDimGridY_apply_zero (ω : Fin 3 × Fin 3) :
    twoDimGridY ω 0 = ![(-1 : ℝ), 0, 1] ω.1 := by rfl

@[simp]
theorem twoDimGridY_apply_one (ω : Fin 3 × Fin 3) :
    twoDimGridY ω 1 = ![(-1 : ℝ), 0, 1] ω.2 := by rfl

private theorem integral_twoDimGridMeasure (f : Fin 3 × Fin 3 → ℝ) :
    ∫ ω, f ω ∂twoDimGridMeasure = (1 / 9 : ℝ) * ∑ ω : Fin 3 × Fin 3, f ω := by
  rw [twoDimGridMeasure_def, integral_smul_measure, integral_count, smul_eq_mul]
  congr 1; simp

/-- Every coordinate of `twoDimGridY` belongs to `L⁴(twoDimGridMeasure)`. -/
theorem memLp_four_twoDimGridY (j : Fin 2) :
    MemLp (fun ω ↦ twoDimGridY ω j) 4 twoDimGridMeasure := by
  have _ : IsProbabilityMeasure twoDimGridMeasure := isProbabilityMeasure_twoDimGridMeasure
  refine MemLp.of_bound (Measurable.aestronglyMeasurable (by measurability)) 1
    (Eventually.of_forall fun ω ↦ ?_)
  fin_cases j <;> fin_cases ω <;> simp

/-- `twoDimGridY` has zero mean under `twoDimGridMeasure`. -/
theorem expectVec_twoDimGridY : expectVec twoDimGridMeasure twoDimGridY = 0 := by
  ext j; rw [expectVec_apply, integral_twoDimGridMeasure]
  fin_cases j <;> simp [Fintype.sum_prod_type, Fin.sum_univ_three]

/-- Explicit measurement covariance of `twoDimGridY`: `P_{yy} = (2/3) I₂`. -/
theorem covYY_twoDimGridY :
    covYY twoDimGridMeasure twoDimGridY = (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [covYY_apply, integral_twoDimGridMeasure]
  simp only [devVec_apply, expectVec_twoDimGridY, Pi.zero_apply, sub_zero]
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three] <;> norm_num

/-- The 2D measurement covariance `P_{yy} = (2/3) I₂` of `twoDimGridY` is strictly positive
definite. -/
theorem covYY_twoDimGridY_posDef : (covYY twoDimGridMeasure twoDimGridY).PosDef := by
  rw [covYY_twoDimGridY]; exact Matrix.PosDef.one.smul (by norm_num)

/-- Non-vacuity witness for the `|m| ≥ 2` singularity disproof: even though `twoDimGridY` has
strictly positive-definite covariance `P_{yy} = (2/3) I₂`, its full-Kronecker augmented covariance
`augCovYY` has determinant `0`. -/
theorem det_augCovYY_twoDimGridY :
    (augCovYY (covYY twoDimGridMeasure twoDimGridY)
      (covYY2 twoDimGridMeasure twoDimGridY)
      (covY2Y twoDimGridMeasure twoDimGridY)
      (covY2Y2 twoDimGridMeasure twoDimGridY)).det = 0 :=
  det_augCovYY_eq_zero_of_ne twoDimGridMeasure twoDimGridY ⟨0, 1, by decide⟩

/-- Diagonal entries of `augCovYYSym` on `twoDimGridY`: `2/3` on the linear block and
`2/9, 4/9, 2/9` on the deduplicated quadratic block `{(0,0), (0,1), (1,1)}`. -/
noncomputable def twoDimGridSymDiag : Fin 2 ⊕ SymPair 2 → ℝ
  | Sum.inl _ => 2 / 3
  | Sum.inr p => if p.1.1 = p.1.2 then 2 / 9 else 4 / 9

theorem twoDimGridSymDiag_def (idx : Fin 2 ⊕ SymPair 2) :
    twoDimGridSymDiag idx = match idx with
      | Sum.inl _ => 2 / 3
      | Sum.inr p => if p.1.1 = p.1.2 then 2 / 9 else 4 / 9 := by
  cases idx <;> rfl

/-- On `twoDimGridY`, the deduplicated half-vectorized covariance `augCovYYSym` is explicitly
diagonal with entries `2/3, 2/3, 2/9, 4/9, 2/9`. -/
theorem augCovYYSym_twoDimGridY_eq_diagonal :
    augCovYYSym (covYY twoDimGridMeasure twoDimGridY)
      (covYY2 twoDimGridMeasure twoDimGridY)
      (covY2Y twoDimGridMeasure twoDimGridY)
      (covY2Y2 twoDimGridMeasure twoDimGridY) =
      Matrix.diagonal twoDimGridSymDiag := by
  ext a b
  rcases a with i | ⟨⟨a₁, a₂⟩, ha⟩ <;> rcases b with j | ⟨⟨b₁, b₂⟩, hb⟩
  · simp only [augCovYYSym_apply_inl_inl, covYY_twoDimGridY, Matrix.diagonal_apply,
      Sum.inl.injEq, twoDimGridSymDiag]
    fin_cases i <;> fin_cases j <;> simp
  · simp only [augCovYYSym_apply_inl_inr, covYY2_apply, integral_twoDimGridMeasure,
      devVec_apply, expectVec_twoDimGridY, Pi.zero_apply, sub_zero, Matrix.diagonal_apply,
      reduceCtorEq, ↓reduceIte]
    fin_cases i <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first | exact absurd hb (by decide) | simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  · simp only [augCovYYSym_apply_inr_inl, covY2Y_apply, integral_twoDimGridMeasure,
      devVec_apply, expectVec_twoDimGridY, Pi.zero_apply, sub_zero, Matrix.diagonal_apply,
      reduceCtorEq, ↓reduceIte]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases j <;>
      first | exact absurd ha (by decide) | simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  · simp only [augCovYYSym_apply_inr_inr, covY2Y2_apply, covYY_twoDimGridY, Matrix.vec,
      integral_twoDimGridMeasure, devVec_apply, expectVec_twoDimGridY, Pi.zero_apply, sub_zero,
      Matrix.diagonal_apply, Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq, twoDimGridSymDiag]
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      first
      | exact absurd ha (by decide)
      | exact absurd hb (by decide)
      | (simp [Fintype.sum_prod_type, Fin.sum_univ_three]; done)
      | (simp [Fintype.sum_prod_type, Fin.sum_univ_three]; norm_num)

/-- The deduplicated half-vectorized covariance `augCovYYSym` on `twoDimGridY` is strictly
positive definite. -/
theorem augCovYYSym_twoDimGridY_posDef :
    (augCovYYSym (covYY twoDimGridMeasure twoDimGridY)
      (covYY2 twoDimGridMeasure twoDimGridY)
      (covY2Y twoDimGridMeasure twoDimGridY)
      (covY2Y2 twoDimGridMeasure twoDimGridY)).PosDef := by
  rw [augCovYYSym_twoDimGridY_eq_diagonal]
  refine Matrix.PosDef.diagonal fun idx ↦ ?_
  rcases idx with _ | p
  · simp [twoDimGridSymDiag]
  · simp only [twoDimGridSymDiag]; split_ifs <;> norm_num

/-- Exact positive rational determinant `64 / 6561` of the deduplicated half-vectorized covariance
`augCovYYSym` on the `Fin 2` witness `twoDimGridY`. -/
theorem det_augCovYYSym_twoDimGridY :
    (augCovYYSym (covYY twoDimGridMeasure twoDimGridY)
      (covYY2 twoDimGridMeasure twoDimGridY)
      (covY2Y twoDimGridMeasure twoDimGridY)
      (covY2Y2 twoDimGridMeasure twoDimGridY)).det = 64 / 6561 := by
  rw [augCovYYSym_twoDimGridY_eq_diagonal, Matrix.det_diagonal, Fintype.prod_sum_type]
  have hL : (∏ i : Fin 2, twoDimGridSymDiag (Sum.inl i)) = 4 / 9 := by
    rw [Fin.prod_univ_two]; simp only [twoDimGridSymDiag]; norm_num
  have hSymUniv : (Finset.univ : Finset (SymPair 2)) =
      {⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(1, 1), by decide⟩} := by
    ext ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp
  have hR : (∏ p : SymPair 2, twoDimGridSymDiag (Sum.inr p)) = 16 / 729 := by
    rw [hSymUniv]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true,
      Finset.prod_singleton, twoDimGridSymDiag, ↓reduceIte]
    norm_num
  rw [hL, hR]; norm_num

/-- Non-vacuity of the half-vectorization repair on `Fin 2`: on `twoDimGridY`, the full-Kronecker
system `augCovYY` is singular (`det = 0`), while the deduplicated system `augCovYYSym` is strictly
invertible (`IsUnit det`). -/
theorem isUnit_det_augCovYYSym_twoDimGridY :
    (augCovYY (covYY twoDimGridMeasure twoDimGridY)
      (covYY2 twoDimGridMeasure twoDimGridY)
      (covY2Y twoDimGridMeasure twoDimGridY)
      (covY2Y2 twoDimGridMeasure twoDimGridY)).det = 0 ∧
    IsUnit (augCovYYSym (covYY twoDimGridMeasure twoDimGridY)
      (covYY2 twoDimGridMeasure twoDimGridY)
      (covY2Y twoDimGridMeasure twoDimGridY)
      (covY2Y2 twoDimGridMeasure twoDimGridY)).det := by
  refine ⟨det_augCovYY_twoDimGridY, ?_⟩
  rw [det_augCovYYSym_twoDimGridY]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

end Papers.arxiv_2506_06256

end
