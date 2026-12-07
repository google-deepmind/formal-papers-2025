module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2504_19231.InverseWishartMoments
public import TauCeti.Probability.Distributions.Wishart.Moments
public import Mathlib.Probability.Independence.Integration
/-!
# Integrity Metric Model, Conditional Expectation (Eq. 14), and Wishart Trace Identities (Section
  3) Formalizes the ridge regression train/test split model, residual decomposition, the
  conditional expectation over `(b, ε_train, ε_test)` yielding Eq. (14), and the eight Wishart
  trace expectation identities over `X_test` in Section 3 (`sn-article.tex` lines 247–298) of
  Alexander Dubbs, *Test Set Sizing for the Ridge Regression* (`arXiv:2504.19231v2`), under
  standard Lean axioms.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2504_19231
open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev SymMat (n : ℕ) := selfAdjoint.submodule ℝ (Mat n)
private abbrev EVec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev PNVec (n p q : ℕ) := EVec n × (EVec p × EVec q)
private def symOne (q : ℕ) : SymMat q := ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.1
    Matrix.isHermitian_one⟩
private lemma coe_symOne (q : ℕ) : ((symOne q : SymMat q) : Mat q) = 1 := rfl
private lemma symm_mul_tr {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) : (M * Mᵀ)ᵀ = M * Mᵀ := by
  simp [Matrix.transpose_mul]
/-! ### 1. Ridge regression train/test split operators and residual decomposition -/
/-- The squared Euclidean norm `‖v‖² = v ⬝ᵥ v = ∑ i, (v i)²` of a vector `v : Fin k → ℝ`. -/
def vecNormSq {k : ℕ} (v : Fin k → ℝ) : ℝ := v ⬝ᵥ v
/-- Definitional unfolding of `vecNormSq`. -/
theorem vecNormSq_def {k : ℕ} (v : Fin k → ℝ) : vecNormSq v = v ⬝ᵥ v := rfl
/-- Expansion of `vecNormSq` as a finite sum of squares. -/
theorem vecNormSq_eq_sum_sq {k : ℕ} (v : Fin k → ℝ) : vecNormSq v = ∑ i : Fin k, v i ^ 2 := by
  simp [vecNormSq, dotProduct, sq]
/-- `vecNormSq` is always nonnegative. -/
theorem vecNormSq_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ vecNormSq v := by
  rw [vecNormSq_eq_sum_sq]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)
@[simp] theorem vecNormSq_neg {k : ℕ} (v : Fin k → ℝ) : vecNormSq (-v) = vecNormSq v := by
  simp [vecNormSq]
/-- Training response vector `y_{1:p} = X_{1:p,:} b + σ ε_{1:p}` (`sn-article.tex` line 249). -/
def trainResponse {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (σ : ℝ) (b : Fin n → ℝ) (ε_train :
    Fin p → ℝ) : Fin p → ℝ := X_train *ᵥ b + σ • ε_train
/-- Definitional unfolding of `trainResponse`. -/
theorem trainResponse_def {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (σ : ℝ) (b : Fin n → ℝ)
    (ε_train : Fin p → ℝ) : trainResponse X_train σ b ε_train = X_train *ᵥ b + σ • ε_train := rfl
/-- Test response vector `y_{p+1:m} = X_{p+1:m,:} b + σ ε_{p+1:m}` (`sn-article.tex` line 249). -/
def testResponse {q n : ℕ} (X_test : Matrix (Fin q) (Fin n) ℝ) (σ : ℝ) (b : Fin n → ℝ) (ε_test :
    Fin q → ℝ) : Fin q → ℝ := X_test *ᵥ b + σ • ε_test
/-- Definitional unfolding of `testResponse`. -/
theorem testResponse_def {q n : ℕ} (X_test : Matrix (Fin q) (Fin n) ℝ) (σ : ℝ) (b : Fin n → ℝ)
    (ε_test : Fin q → ℝ) : testResponse X_test σ b ε_test = X_test *ᵥ b + σ • ε_test := rfl
/-- The regularized inverse Gram matrix `G = (X_{1:p,:}ᵀ X_{1:p,:} + α I)⁻¹` (line 275). -/
def ridgeG {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    (X_trainᵀ * X_train + α • 1)⁻¹
/-- Definitional unfolding of `ridgeG`. -/
theorem ridgeG_def {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) :
    ridgeG X_train α = (X_trainᵀ * X_train + α • 1)⁻¹ := rfl
/-- The scaled ridge operator `H = p^{1/2} (X_{1:p,:}ᵀ X_{1:p,:} + α I)⁻¹ X_{1:p,:}ᵀ` (line 275). -/
def ridgeH {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
    Real.sqrt (p : ℝ) • (ridgeG X_train α * X_trainᵀ)
/-- Definitional unfolding of `ridgeH`. -/
theorem ridgeH_def {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) :
    ridgeH X_train α = Real.sqrt (p : ℝ) • (ridgeG X_train α * X_trainᵀ) := rfl
/-- The ridge estimator `b̂ = (X_{1:p,:}ᵀ X_{1:p,:} + α I)⁻¹ X_{1:p,:}ᵀ y_{1:p}` (line 250). -/
def ridgeEstimator {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) (y_train : Fin p → ℝ) :
    Fin n → ℝ := (ridgeG X_train α * X_trainᵀ) *ᵥ y_train
/-- Definitional unfolding of `ridgeEstimator`. -/
theorem ridgeEstimator_def {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (α : ℝ)
    (y_train : Fin p → ℝ) :
    ridgeEstimator X_train α y_train = (ridgeG X_train α * X_trainᵀ) *ᵥ y_train := rfl
/-- Signal bias matrix `A = X_{p+1:m,:} G X_{1:p,:}ᵀ X_{1:p,:} - X_{p+1:m,:}` (line 262). -/
def ridgeA {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin q) (Fin n) ℝ) (α
    : ℝ) : Matrix (Fin q) (Fin n) ℝ := X_test * ridgeG X_train α * (X_trainᵀ * X_train) - X_test
/-- Definitional unfolding of `ridgeA`. -/
theorem ridgeA_def {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ)
    (X_test : Matrix (Fin q) (Fin n) ℝ) (α : ℝ) :
    ridgeA X_train X_test α = X_test * ridgeG X_train α * (X_trainᵀ * X_train) - X_test := rfl
/-- Training-noise propagation matrix `B = X_{p+1:m,:} G X_{1:p,:}ᵀ` (`sn-article.tex` line 262). -/
def ridgeB {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin q) (Fin n) ℝ) (α
    : ℝ) : Matrix (Fin q) (Fin p) ℝ := X_test * ridgeG X_train α * X_trainᵀ
/-- Definitional unfolding of `ridgeB`. -/
theorem ridgeB_def {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ)
    (X_test : Matrix (Fin q) (Fin n) ℝ) (α : ℝ) :
    ridgeB X_train X_test α = X_test * ridgeG X_train α * X_trainᵀ := rfl
/-- The test prediction residual vector `X_{p+1:m,:} b̂ - y_{p+1:m}` (`sn-article.tex` line 251). -/
def testResidual {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin q) (Fin n)
    ℝ) (α σ : ℝ) (b : Fin n → ℝ) (ε_train : Fin p → ℝ) (ε_test : Fin q → ℝ) : Fin q → ℝ := X_test
    *ᵥ ridgeEstimator X_train α (trainResponse X_train σ b ε_train) - testResponse X_test σ b
    ε_test
/-- Definitional unfolding of `testResidual`. -/
theorem testResidual_def {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ)
    (X_test : Matrix (Fin q) (Fin n) ℝ) (α σ : ℝ) (b : Fin n → ℝ) (ε_train : Fin p → ℝ)
    (ε_test : Fin q → ℝ) :
    testResidual X_train X_test α σ b ε_train ε_test =
      X_test *ᵥ ridgeEstimator X_train α (trainResponse X_train σ b ε_train) -
        testResponse X_test σ b ε_test := rfl
/-- Pointwise squared deviation `((m - p)⁻¹ ‖X_{p+1:m,:} b̂ - y_{p+1:m}‖² - σ²)²` (Eq. 13). -/
def integrityMetricLoss {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin q)
    (Fin n) ℝ) (α σ : ℝ) (b : Fin n → ℝ) (ε_train : Fin p → ℝ) (ε_test : Fin q → ℝ) : ℝ := ((q :
    ℝ)⁻¹ * vecNormSq (testResidual X_train X_test α σ b ε_train ε_test) - σ ^ 2) ^ 2
/-- Definitional unfolding of `integrityMetricLoss`. -/
theorem integrityMetricLoss_def {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ)
    (X_test : Matrix (Fin q) (Fin n) ℝ) (α σ : ℝ) (b : Fin n → ℝ) (ε_train : Fin p → ℝ)
    (ε_test : Fin q → ℝ) :
    integrityMetricLoss X_train X_test α σ b ε_train ε_test =
      ((q : ℝ)⁻¹ * vecNormSq (testResidual X_train X_test α σ b ε_train ε_test) - σ ^ 2) ^ 2 :=
  rfl
/-- For `0 < α`, the regularized Gram matrix `X_trainᵀ * X_train + α • 1` is positive definite. -/
theorem posDef_gram_add_smul_one {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {α : ℝ} (hα : 0 <
    α) : (X_trainᵀ * X_train + α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  have hgram : (X_trainᵀ * X_train).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X_train
  rw [add_comm]; exact (Matrix.PosDef.one.smul hα).add_posSemidef hgram
/-- For `0 < α`, the regularized Gram matrix `X_trainᵀ * X_train + α • 1` is invertible. -/
theorem isUnit_gram_add_smul_one {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {α : ℝ} (hα : 0 <
    α) : IsUnit (X_trainᵀ * X_train + α • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (posDef_gram_add_smul_one X_train hα).isUnit
/-- The ridge resolvent `G = (X_trainᵀ * X_train + α • 1)⁻¹` is symmetric. -/
@[simp] theorem ridgeG_transpose {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) : (ridgeG
  X_train α)ᵀ = ridgeG X_train α := by
  rw [ridgeG, Matrix.transpose_nonsing_inv]; congr 1; simp [Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_smul]
/-- For `0 < α`, `G * (X_trainᵀ * X_train) - 1 = -α • G`. -/
theorem ridgeG_mul_gram_sub_one {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {α : ℝ} (hα : 0 < α)
    : ridgeG X_train α * (X_trainᵀ * X_train) - 1 = -α • ridgeG X_train α := by
  set M : Matrix (Fin n) (Fin n) ℝ := X_trainᵀ * X_train + α • 1; have hdet :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_gram_add_smul_one X_train hα); rw [ridgeG, show
    X_trainᵀ * X_train + α • 1 = M from rfl, show X_trainᵀ * X_train = M - α • 1 from
    eq_sub_of_add_eq rfl, Matrix.mul_sub, Matrix.nonsing_inv_mul M hdet, Matrix.mul_smul,
    Matrix.mul_one, sub_sub_cancel_left, neg_smul]
/-- Resolvent identity `A = -α • (X_test * G)` (`sn-article.tex` lines 262, 275). -/
theorem ridgeA_eq_neg_smul_mul_ridgeG {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test :
    Matrix (Fin q) (Fin n) ℝ) {α : ℝ} (hα : 0 < α) : ridgeA X_train X_test α = -α • (X_test *
    ridgeG X_train α) := by
  rw [← Matrix.mul_smul, ← ridgeG_mul_gram_sub_one X_train hα, Matrix.mul_sub, Matrix.mul_one, ←
    Matrix.mul_assoc, ridgeA]
/-- Scaling identity `B = p^{-1/2} • (X_test * H)` (`sn-article.tex` lines 275, 280). -/
theorem ridgeB_eq_inv_sqrt_smul_mul_ridgeH {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test
    : Matrix (Fin q) (Fin n) ℝ) (α : ℝ) (hp : 0 < p) : ridgeB X_train X_test α = (Real.sqrt (p :
    ℝ))⁻¹ • (X_test * ridgeH X_train α) := by
  have hsqrt : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hp)).ne'; rw [ridgeH,
    Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hsqrt, one_smul, ridgeB, Matrix.mul_assoc]
/-- Outer product identity `H * Hᵀ = p • (G * (X_trainᵀ * X_train) * Gᵀ)`. -/
theorem ridgeH_mul_transpose {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) : ridgeH
    X_train α * (ridgeH X_train α)ᵀ = (p : ℝ) • (ridgeG X_train α * (X_trainᵀ * X_train) * (ridgeG
    X_train α)ᵀ) := by
  rw [ridgeH, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (Nat.cast_nonneg p)]; simp only
    [Matrix.mul_assoc]
/-- Decomposition of the test prediction residual (`sn-article.tex` lines 260–263). -/
theorem testResidual_eq {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin q)
    (Fin n) ℝ) (α σ : ℝ) (b : Fin n → ℝ) (ε_train : Fin p → ℝ) (ε_test : Fin q → ℝ) : testResidual
    X_train X_test α σ b ε_train ε_test = ridgeA X_train X_test α *ᵥ b + σ • (ridgeB X_train X_test
    α *ᵥ ε_train) - σ • ε_test := by
  ext i; simp only [testResidual, ridgeEstimator, trainResponse, testResponse, ridgeA, ridgeB,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.sub_mulVec, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc]; ring
/-- Quadratic expansion of the centered squared residual norm (`sn-article.tex` lines 263–265). -/
theorem vecNormSq_residual_sub_eq {p q n : ℕ} (A : Matrix (Fin q) (Fin n) ℝ) (B : Matrix (Fin q)
    (Fin p) ℝ) (σ : ℝ) (b : Fin n → ℝ) (ε₁ : Fin p → ℝ) (ε₂ : Fin q → ℝ) : vecNormSq (A *ᵥ b + σ •
    (B *ᵥ ε₁) - σ • ε₂) - (q : ℝ) * σ ^ 2 = (vecNormSq (A *ᵥ b) - (q : ℝ) * σ ^ 2) + σ ^ 2 *
    vecNormSq (B *ᵥ ε₁) + σ ^ 2 * vecNormSq ε₂ + 2 * σ * (b ⬝ᵥ ((Aᵀ * B) *ᵥ ε₁)) - 2 * σ * (b ⬝ᵥ
    (Aᵀ *ᵥ ε₂)) - 2 * σ ^ 2 * (ε₁ ⬝ᵥ (Bᵀ *ᵥ ε₂)) := by
  have htr {d : ℕ} (M : Matrix (Fin q) (Fin d) ℝ) (x : Fin d → ℝ) (y : Fin q → ℝ) : (M *ᵥ x) ⬝ᵥ y =
    x ⬝ᵥ (Mᵀ *ᵥ y) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum];
      rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [vecNormSq, dotProduct_sub, sub_dotProduct, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]; rw [dotProduct_comm (B *ᵥ ε₁) (A *ᵥ b),
    dotProduct_comm ε₂ (A *ᵥ b), dotProduct_comm ε₂ (B *ᵥ ε₁), htr A b (B *ᵥ ε₁),
    Matrix.mulVec_mulVec, htr A b ε₂, htr B ε₁ ε₂]; ring
/-- Pointwise rewrite of `integrityMetricLoss` in terms of `ridgeA` and `ridgeB` (line 263). -/
theorem integrityMetricLoss_eq {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix
    (Fin q) (Fin n) ℝ) (α σ : ℝ) (b : Fin n → ℝ) (ε_train : Fin p → ℝ) (ε_test : Fin q → ℝ) :
    integrityMetricLoss X_train X_test α σ b ε_train ε_test = ((q : ℝ)⁻¹ * vecNormSq (ridgeA
    X_train X_test α *ᵥ b + σ • (ridgeB X_train X_test α *ᵥ ε_train) - σ • ε_test) - σ ^ 2) ^
    2 := by rw [integrityMetricLoss, testResidual_eq]
/-! ### 2. Conditional expectation over `(b, ε_train, ε_test)` and Equation (14) -/
/-- Conditional Integrity Metric given `A` and `B` (`sn-article.tex` lines 271–273, Eq. 14). -/
def integrityMetricConditionalAB {p n : ℕ} (q : ℕ) (c σ : ℝ) (A : Matrix (Fin q) (Fin n) ℝ) (B :
    Matrix (Fin q) (Fin p) ℝ) : ℝ := ((q : ℝ) ^ 2)⁻¹ * (c ^ 4 * (Aᵀ * A).trace ^ 2 + 2 * c ^ 4 *
    ((Aᵀ * A) ^ 2).trace + σ ^ 4 * (Bᵀ * B).trace ^ 2 + 2 * σ ^ 4 * ((Bᵀ * B) ^ 2).trace + 2 * σ ^
    4 * (q : ℝ) + 2 * c ^ 2 * σ ^ 2 * (Aᵀ * A).trace * (Bᵀ * B).trace + 4 * c ^ 2 * σ ^ 2 * (Bᵀ * A
    * Aᵀ * B).trace + 4 * c ^ 2 * σ ^ 2 * (Aᵀ * A).trace + 4 * σ ^ 4 * (Bᵀ * B).trace)
/-- Definitional unfolding of `integrityMetricConditionalAB`. -/
theorem integrityMetricConditionalAB_def {p n : ℕ} (q : ℕ) (c σ : ℝ)
    (A : Matrix (Fin q) (Fin n) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) :
    integrityMetricConditionalAB q c σ A B =
      ((q : ℝ) ^ 2)⁻¹ * (c ^ 4 * (Aᵀ * A).trace ^ 2 + 2 * c ^ 4 * ((Aᵀ * A) ^ 2).trace +
        σ ^ 4 * (Bᵀ * B).trace ^ 2 + 2 * σ ^ 4 * ((Bᵀ * B) ^ 2).trace + 2 * σ ^ 4 * (q : ℝ) +
        2 * c ^ 2 * σ ^ 2 * (Aᵀ * A).trace * (Bᵀ * B).trace +
        4 * c ^ 2 * σ ^ 2 * (Bᵀ * A * Aᵀ * B).trace +
        4 * c ^ 2 * σ ^ 2 * (Aᵀ * A).trace + 4 * σ ^ 4 * (Bᵀ * B).trace) := rfl
private def condABNum {p q n : ℕ} (c σ : ℝ) (A : Matrix (Fin q) (Fin n) ℝ) (B : Matrix (Fin q) (Fin
    p) ℝ) : ℝ := c ^ 4 * (Aᵀ * A).trace ^ 2 + 2 * c ^ 4 * ((Aᵀ * A) ^ 2).trace + σ ^ 4 * (Bᵀ *
    B).trace ^ 2 + 2 * σ ^ 4 * ((Bᵀ * B) ^ 2).trace + 2 * σ ^ 4 * (q : ℝ) + 2 * c ^ 2 * σ ^ 2 * (Aᵀ
    * A).trace * (Bᵀ * B).trace + 4 * c ^ 2 * σ ^ 2 * (Bᵀ * A * Aᵀ * B).trace + 4 * c ^ 2 * σ ^ 2 *
    (Aᵀ * A).trace + 4 * σ ^ 4 * (Bᵀ * B).trace
/-- The nine non-vanishing terms in the expansion of `(‖A b + σ B ε₁ - σ ε₂‖² - q σ²)²`. -/
def expandedIntegrityTerms (q : ℕ) (σ : ℝ) (u v w : Fin q → ℝ) : ℝ := (vecNormSq u - (q : ℝ) * σ ^
    2) ^ 2 + σ ^ 4 * (vecNormSq v) ^ 2 + σ ^ 4 * (vecNormSq w) ^ 2 + 2 * σ ^ 2 * (vecNormSq u - (q
    : ℝ) * σ ^ 2) * vecNormSq v + 2 * σ ^ 2 * (vecNormSq u - (q : ℝ) * σ ^ 2) * vecNormSq w + 2 * σ
    ^ 4 * vecNormSq v * vecNormSq w + 4 * σ ^ 2 * (u ⬝ᵥ v) ^ 2 + 4 * σ ^ 2 * (u ⬝ᵥ w) ^ 2 + 4 * σ ^
    4 * (v ⬝ᵥ w) ^ 2
/-- Averaging over the four sign flips `(±u, v, ±w)` cancels all odd cross terms (lines 265–269). -/
theorem sum_four_sign_flips_eq_four_mul_expandedIntegrityTerms (q : ℕ) (σ : ℝ) (u v w : Fin q → ℝ)
    : (vecNormSq (u + σ • v - σ • w) - (q : ℝ) * σ ^ 2) ^ 2 + (vecNormSq (-u + σ • v - σ • w) - (q
    : ℝ) * σ ^ 2) ^ 2 + (vecNormSq (u + σ • v - σ • (-w)) - (q : ℝ) * σ ^ 2) ^ 2 + (vecNormSq (-u +
    σ • v - σ • (-w)) - (q : ℝ) * σ ^ 2) ^ 2 = 4 * expandedIntegrityTerms q σ u v w := by
  have expand (x y z : Fin q → ℝ) : vecNormSq (x + σ • y - σ • z) - (q : ℝ) * σ ^ 2 = (vecNormSq x
    - (q : ℝ) * σ ^ 2) + σ ^ 2 * vecNormSq y + σ ^ 2 * vecNormSq z + 2 * σ * (x ⬝ᵥ y) - 2 * σ * (x
    ⬝ᵥ z) - 2 * σ ^ 2 * (y ⬝ᵥ z) := by
    simp only [vecNormSq, dotProduct_sub, sub_dotProduct, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm y x, dotProduct_comm z x,
      dotProduct_comm z y]; ring
  rw [expand u v w, expand (-u) v w, expand u v (-w), expand (-u) v (-w), expandedIntegrityTerms];
    simp only [vecNormSq_neg, neg_dotProduct, dotProduct_neg, neg_neg]; ring
/-- Joint law for independent `b ~ N(0, c² I_n)`, `ε_train ~ N(0, I_p)`, `ε_test ~ N(0, I_q)`. -/
def paramNoiseMeasure (n p q : ℕ) (c : ℝ) : Measure (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ
    (Fin p) × EuclideanSpace ℝ (Fin q))) := (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n)
    (Fin n) ℝ))).prod ((multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)).prod
    (multivariateGaussian 0 (1 : Matrix (Fin q) (Fin q) ℝ)))
/-- Definitional unfolding of `paramNoiseMeasure`. -/
theorem paramNoiseMeasure_def (n p q : ℕ) (c : ℝ) :
    paramNoiseMeasure n p q c =
      (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).prod
        ((multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)).prod
          (multivariateGaussian 0 (1 : Matrix (Fin q) (Fin q) ℝ))) := rfl
instance isProbabilityMeasure_paramNoiseMeasure (n p q : ℕ) (c : ℝ) :
    IsProbabilityMeasure (paramNoiseMeasure n p q c) := by rw [paramNoiseMeasure]; infer_instance
private lemma int_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν
    : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) {g : β → ℝ} (hg : AEStronglyMeasurable
    g ν) : (∫ x, (g ∘ f) x ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢; exact (integral_map hf.measurable.aemeasurable hg).symm
private lemma int_add2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf :
    Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ ∧
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := ⟨hf.add hg, integral_add hf hg⟩
private lemma integral_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, (f₁ x + f₂ x + f₃ x + f₄ x) ∂μ) = (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) +
    (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) := by
  have s2 := int_add2 h₁ h₂; have s3 := int_add2 s2.1 h₃; have s4 := int_add2 s3.1 h₄; rw [s4.2,
    s3.2, s2.2]
private lemma int_add9 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉
    : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable
    f₄ μ) (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ) (h₇ : Integrable f₇ μ) (h₈ : Integrable f₈
    μ) (h₉ : Integrable f₉ μ) : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x + f₇ x
    + f₈ x + f₉ x) μ ∧ (∫ x, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x + f₇ x + f₈ x + f₉ x) ∂μ) =
    (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) + (∫ x, f₅ x ∂μ) +
    (∫ x, f₆ x ∂μ) + (∫ x, f₇ x ∂μ) + (∫ x, f₈ x ∂μ) + (∫ x, f₉ x ∂μ) := by
  have s2 := int_add2 h₁ h₂; have s3 := int_add2 s2.1 h₃; have s4 := int_add2 s3.1 h₄; have s5 :=
    int_add2 s4.1 h₅; have s6 := int_add2 s5.1 h₆; have s7 := int_add2 s6.1 h₇; have s8 := int_add2
    s7.1 h₈; have s9 := int_add2 s8.1 h₉; exact ⟨s9.1, by rw [s9.2, s8.2, s7.2, s6.2, s5.2, s4.2,
    s3.2, s2.2]⟩
private lemma mp_neg_gauss {d : ℕ} (S : Mat d) : MeasurePreserving (fun x : EVec d ↦ -x)
    (multivariateGaussian 0 S) (multivariateGaussian 0 S) where
  measurable := measurable_neg
  map_eq := by
    let L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have h0 : (fun x : EVec d ↦ (0 : EVec d) + L x) = L := by ext x i; simp
    have hcomm : (fun x : EVec d ↦ -x) ∘ L =
        L ∘ (LinearIsometryEquiv.neg ℝ : EVec d ≃ₗᵢ[ℝ] EVec d) := by ext x i; simp
    rw [multivariateGaussian, h0, Measure.map_map measurable_neg L.measurable, hcomm, ←
      Measure.map_map L.measurable (LinearIsometryEquiv.neg ℝ).continuous.measurable,
      stdGaussian_map (LinearIsometryEquiv.neg ℝ)]
private lemma hasLaw_gram_gauss {q d : ℕ} (M : Matrix (Fin q) (Fin d) ℝ) (s : ℝ) : HasLaw (fun x :
    EVec d ↦ wishartGram (fun _ : Fin 1 ↦ Matrix.toEuclideanLin M x)) (wishartGramMeasure 1 ((s ^
    2) • (M * Mᵀ))) (multivariateGaussian 0 ((s ^ 2) • (1 : Mat d))) := by
  set S₀ : Mat d := (s ^ 2) • (1 : Mat d); have hS₀ : S₀.PosSemidef := Matrix.PosSemidef.one.smul
    (sq_nonneg s); have hG := hasGaussianRows_id_gaussianMatrixMeasure 1 S₀; have hrow0 := hG.1 0;
    have hW := hG.hasLaw_wishartGram; dsimp only [id] at hrow0 hW
  have h1 : HasLaw (fun x : EVec d ↦ wishartGram (fun _ : Fin 1 ↦ x)) (wishartGramMeasure 1 S₀)
    (multivariateGaussian 0 S₀) := by
    have hmeas1 : Measurable (fun x : EVec d ↦ wishartGram (fun _ : Fin 1 ↦ x)) :=
      measurable_wishartGram.comp (measurable_pi_iff.2 fun _ ↦ measurable_id)
    have hcomp : ((fun x : EVec d ↦ wishartGram (fun _ : Fin 1 ↦ x)) ∘ fun M : Matrix (Fin 1) (Fin
      d) ℝ ↦ matrixRow M 0) = fun M ↦ wishartGram (matrixRow M) := by
      ext M : 1; dsimp [Function.comp]; congr 1; ext r : 1; exact congrArg (matrixRow M)
        (Subsingleton.elim 0 r)
    refine ⟨hmeas1.aemeasurable, by
      rw [← hrow0.map_eq, Measure.map_map hmeas1 (measurable_matrixRow 0), hcomp, ← hW.map_eq]⟩
  have hcong : Continuous (Matrix.symmetricCongruenceLinearMap M) :=
    LinearMap.continuous_of_finiteDimensional _; have h2 := (hasLaw_map
    hcong.measurable.aemeasurable).comp h1; rw [map_symmetricCongruenceLinearMap_wishartGramMeasure
    1 M hS₀, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h2
  have hfun : (Matrix.symmetricCongruenceLinearMap M ∘ fun x : EVec d ↦ wishartGram (fun _ : Fin 1
    ↦ x)) = fun x : EVec d ↦ wishartGram (fun _ : Fin 1 ↦ Matrix.toEuclideanLin M x) := by
    ext x i j; rw [Function.comp_apply, ← wishartGram_toEuclideanLin]
  rwa [hfun] at h2
private lemma hasLaw_int_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} {φ : α → β} (hφ : HasLaw φ ν μ) {g : β → ℝ} {f : α → ℝ} (hfg : ∀ x, f x = g (φ
    x)) (hg : Integrable g ν) : Integrable f μ ∧ (∫ x, f x ∂μ) = ∫ y, g y ∂ν := by
  have hint := hφ.integral_comp hg.aestronglyMeasurable; rw [funext hfg]; rw [← hφ.map_eq] at hg;
    exact ⟨(integrable_map_measure hg.aestronglyMeasurable hφ.aemeasurable).1 hg, hint⟩
private lemma psd_sq_smul_mul_tr {q d : ℕ} (M : Matrix (Fin q) (Fin d) ℝ) (s : ℝ) : ((s ^ 2) • (M *
    Mᵀ)).PosSemidef := by
  have hMM : (M * Mᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  exact hMM.smul (sq_nonneg s)
private lemma moments_normSq_gauss {q d : ℕ} (M : Matrix (Fin q) (Fin d) ℝ) (s : ℝ) :
    let μ := multivariateGaussian 0 ((s ^ 2) • (1 : Mat d)); Integrable (fun x : EVec d ↦ vecNormSq
      (M *ᵥ x.ofLp)) μ ∧ Integrable (fun x : EVec d ↦ (vecNormSq (M *ᵥ x.ofLp)) ^ 2) μ ∧
      (∫ x : EVec d, vecNormSq (M *ᵥ x.ofLp) ∂μ) = s ^ 2 * (Mᵀ * M).trace ∧ (∫ x : EVec d,
      (vecNormSq (M *ᵥ x.ofLp)) ^ 2 ∂μ) = s ^ 4 * (Mᵀ * M).trace ^ 2 + 2 * s ^ 4 * ((Mᵀ * M) ^
      2).trace := by
  intro μ; set S : Mat q := (s ^ 2) • (M * Mᵀ); have hS : S.PosSemidef := psd_sq_smul_mul_tr M s;
    have hlaw := hasLaw_gram_gauss M s; let tr1 : SymMat q → ℝ := fun W ↦ (((symOne q : SymMat q) :
      Mat q) * (W : Mat q)).trace
  have htr_eq (x : EVec d) : vecNormSq (M *ᵥ x.ofLp) = tr1 (wishartGram (fun _ : Fin 1 ↦
    Matrix.toEuclideanLin M x)) := by
    simp [tr1, coe_symOne, coe_wishartGram, vecNormSq, Matrix.trace, Matrix.diag,
      Matrix.vecMulVec_apply, Matrix.toLin'_apply, dotProduct]
  have hmem2 : MemLp tr1 2 (wishartGramMeasure 1 S) := by
    simpa [tr1] using memLp_trace_mul_wishartGramMeasure (symOne q) S 1 2
  have hintW1 : Integrable tr1 (wishartGramMeasure 1 S) := hmem2.integrable one_le_two
  have hintW2 : Integrable (fun W : SymMat q ↦ (tr1 W) ^ 2) (wishartGramMeasure 1 S) := by
    have hmul : Integrable (fun W : SymMat q ↦ tr1 W * tr1 W) (wishartGramMeasure 1 S) :=
      hmem2.integrable_mul hmem2; simpa only [sq] using hmul
  have hmeanW : ∫ W : SymMat q, tr1 W ∂wishartGramMeasure 1 S = s ^ 2 * (Mᵀ * M).trace := by
    simpa only [tr1, coe_symOne, Matrix.one_mul, Nat.cast_one, one_mul, S, Matrix.trace_smul,
      smul_eq_mul, Matrix.trace_mul_comm M Mᵀ] using integral_trace_mul_wishartGramMeasure hS
      (symOne q) 1
  have hsqW : ∫ W : SymMat q, (tr1 W) ^ 2 ∂wishartGramMeasure 1 S = s ^ 4 * (Mᵀ * M).trace ^ 2 + 2
    * s ^ 4 * ((Mᵀ * M) ^ 2).trace := by
    have hcov := covariance_eq_sub hmem2 hmem2; rw [covariance_self hintW1.aemeasurable,
      variance_trace_mul_wishartGramMeasure hS (symOne q) 1, hmeanW] at hcov
    have htr2 : (((symOne q : SymMat q) : Mat q) * S * ((symOne q : SymMat q) : Mat q) * S).trace =
      s ^ 4 * ((Mᵀ * M) ^ 2).trace := by
      simp only [coe_symOne, Matrix.one_mul, Matrix.mul_one, S, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Matrix.trace_smul, smul_eq_mul, sq]; rw [← Matrix.mul_assoc (M * Mᵀ) M Mᵀ,
        Matrix.trace_mul_comm (M * Mᵀ * M) Mᵀ]; simp only [Matrix.mul_assoc]; ring
    have hpi : (∫ W : SymMat q, (tr1 * tr1) W ∂wishartGramMeasure 1 S) = ∫ W : SymMat q, (tr1 W) ^
      2 ∂wishartGramMeasure 1 S := integral_congr_ae (Filter.Eventually.of_forall fun W ↦ by simp
      [Pi.mul_apply, sq]); rw [htr2, hpi, Nat.cast_one] at hcov; linarith
  have r1 := hasLaw_int_eq hlaw htr_eq hintW1; have r2 := hasLaw_int_eq hlaw (g := fun W : SymMat q
    ↦ (tr1 W) ^ 2) (fun x ↦ congrArg (· ^ 2) (htr_eq x)) hintW2; exact ⟨r1.1, r2.1, r1.2.trans
    hmeanW, r2.2.trans hsqW⟩
private lemma int_mul_gauss {q d : ℕ} (M : Matrix (Fin q) (Fin d) ℝ) (s : ℝ) (r t : Fin q) :
    let μ := multivariateGaussian 0 ((s ^ 2) • (1 : Mat d)); Integrable (fun x : EVec d ↦ (M *ᵥ
      x.ofLp) r * (M *ᵥ x.ofLp) t) μ ∧ (∫ x : EVec d, (M *ᵥ x.ofLp) r * (M *ᵥ x.ofLp) t ∂μ) = s ^ 2
      * (M * Mᵀ) r t := by
  intro μ; set S : Mat q := (s ^ 2) • (M * Mᵀ); have h := hasLaw_int_eq (hasLaw_gram_gauss M s) (f
    := fun x : EVec d ↦ (M *ᵥ x.ofLp) r * (M *ᵥ x.ofLp) t) (g := fun W : SymMat q ↦ (W : Mat q) r
    t) (fun x ↦ by simp [coe_wishartGram, Matrix.vecMulVec_apply, Matrix.toLin'_apply])
    ((memLp_coe_apply_wishartGramMeasure S 1 r t 1).integrable le_rfl); refine ⟨h.1, h.2.trans ?_⟩;
    rw [integral_coe_apply_wishartGramMeasure (psd_sq_smul_mul_tr M s) 1 r t]; simp
private lemma int_sq_dot_prod {q d₁ d₂ : ℕ} (M₁ : Matrix (Fin q) (Fin d₁) ℝ) (M₂ : Matrix (Fin q)
    (Fin d₂) ℝ) (s₁ s₂ : ℝ) :
    let μ := (multivariateGaussian 0 ((s₁ ^ 2) • (1 : Mat d₁))).prod (multivariateGaussian 0 ((s₂ ^
      2) • (1 : Mat d₂))); Integrable (fun z : EVec d₁ × EVec d₂ ↦ ((M₁ *ᵥ z.1.ofLp) ⬝ᵥ (M₂ *ᵥ
      z.2.ofLp)) ^ 2) μ ∧ (∫ z : EVec d₁ × EVec d₂, ((M₁ *ᵥ z.1.ofLp) ⬝ᵥ (M₂ *ᵥ z.2.ofLp)) ^ 2 ∂μ)
      = s₁ ^ 2 * s₂ ^ 2 * ((M₁ * M₁ᵀ) * (M₂ * M₂ᵀ)).trace := by
  intro μ; set μ₁ := multivariateGaussian 0 ((s₁ ^ 2) • (1 : Mat d₁)); set μ₂ :=
    multivariateGaussian 0 ((s₂ ^ 2) • (1 : Mat d₂))
  have hexp (z : EVec d₁ × EVec d₂) : ((M₁ *ᵥ z.1.ofLp) ⬝ᵥ (M₂ *ᵥ z.2.ofLp)) ^ 2 =
    ∑ r : Fin q, ∑ t : Fin q, ((M₁ *ᵥ z.1.ofLp) r * (M₁ *ᵥ z.1.ofLp) t) * ((M₂ *ᵥ z.2.ofLp) r * (M₂
    *ᵥ z.2.ofLp) t) := by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  simp_rw [hexp]; have hint_rt (r t : Fin q) : Integrable (fun z : EVec d₁ × EVec d₂ ↦ ((M₁ *ᵥ
    z.1.ofLp) r * (M₁ *ᵥ z.1.ofLp) t) * ((M₂ *ᵥ z.2.ofLp) r * (M₂ *ᵥ z.2.ofLp) t)) (μ₁.prod μ₂) :=
    (int_mul_gauss M₁ s₁ r t).1.smul_prod (int_mul_gauss M₂ s₂ r t).1; refine ⟨integrable_finsetSum
    _ fun r _ ↦ integrable_finsetSum _ fun t _ ↦ hint_rt r t, ?_⟩; rw [integral_finsetSum _ fun r _
    ↦ integrable_finsetSum _ fun t _ ↦ hint_rt r t]
  have hstep (r : Fin q) : (∫ z : EVec d₁ × EVec d₂, ∑ t : Fin q, ((M₁ *ᵥ z.1.ofLp) r * (M₁ *ᵥ
    z.1.ofLp) t) * ((M₂ *ᵥ z.2.ofLp) r * (M₂ *ᵥ z.2.ofLp) t) ∂(μ₁.prod μ₂)) =
    ∑ t : Fin q, (s₁ ^ 2 * (M₁ * M₁ᵀ) r t) * (s₂ ^ 2 * (M₂ * M₂ᵀ) r t) := by
    rw [integral_finsetSum _ fun t _ ↦ hint_rt r t]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw
      [integral_prod_mul (fun x : EVec d₁ ↦ (M₁ *ᵥ x.ofLp) r * (M₁ *ᵥ x.ofLp) t) (fun y : EVec d₂ ↦
      (M₂ *ᵥ y.ofLp) r * (M₂ *ᵥ y.ofLp) t), (int_mul_gauss M₁ s₁ r t).2, (int_mul_gauss M₂ s₂ r
      t).2]
  simp_rw [hstep]
  have htr : ((M₁ * M₁ᵀ) * (M₂ * M₂ᵀ)).trace = ∑ r : Fin q, ∑ t : Fin q, (M₁ * M₁ᵀ) r t * (M₂ *
    M₂ᵀ) r t := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]; refine
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_; congr 1; exact
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [htr, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
private lemma int_expandedTerms {p q n : ℕ} (c σ : ℝ) (A : Matrix (Fin q) (Fin n) ℝ) (B : Matrix
    (Fin q) (Fin p) ℝ) : Integrable (fun z : PNVec n p q ↦ expandedIntegrityTerms q σ (A *ᵥ
    z.1.ofLp) (B *ᵥ z.2.1.ofLp) z.2.2.ofLp) (paramNoiseMeasure n p q c) ∧ (∫ z : PNVec n p q,
    expandedIntegrityTerms q σ (A *ᵥ z.1.ofLp) (B *ᵥ z.2.1.ofLp) z.2.2.ofLp ∂paramNoiseMeasure n p
    q c) = condABNum c σ A B := by
  set μ_b := multivariateGaussian 0 ((c ^ 2) • (1 : Mat n)); set μ_1 := multivariateGaussian 0 (1 :
    Mat p); set μ_2 := multivariateGaussian 0 (1 : Mat q); let μ := μ_b.prod (μ_1.prod μ_2); have
    hb := moments_normSq_gauss A c
  have hμ1_eq : μ_1 = multivariateGaussian 0 (((1 : ℝ) ^ 2) • (1 : Mat p)) := by simp [μ_1]
  have hμ2_eq : μ_2 = multivariateGaussian 0 (((1 : ℝ) ^ 2) • (1 : Mat q)) := by simp [μ_2]
  have h1 := moments_normSq_gauss B 1; dsimp only at h1; rw [← hμ1_eq] at h1; have h2 :=
    moments_normSq_gauss (1 : Mat q) 1; dsimp only at h2; rw [← hμ2_eq] at h2; have h2_mulVec (w :
    EVec q) : (1 : Mat q) *ᵥ w.ofLp = w.ofLp := Matrix.one_mulVec w.ofLp; simp_rw [h2_mulVec,
    Matrix.transpose_one, Matrix.one_mul, one_pow, Matrix.trace_one, Fintype.card_fin] at h2; let
    qσ := (q : ℝ) * σ ^ 2; let fA (b : EVec n) := vecNormSq (A *ᵥ b.ofLp); let U : EVec n → ℝ :=
    fun b ↦ fA b - qσ; let V : EVec p → ℝ := fun e1 ↦ vecNormSq (B *ᵥ e1.ofLp); let W : EVec q → ℝ
    := fun e2 ↦ vecNormSq e2.ofLp; have hintU : Integrable U μ_b := hb.1.sub (integrable_const _);
    have hintU_sub : Integrable (fun b : EVec n ↦ fA b ^ 2 - 2 * qσ * fA b) μ_b := hb.2.1.sub
      (hb.1.const_mul _)
  have heqU2 : (fun b ↦ (U b) ^ 2) = fun b ↦ fA b ^ 2 - 2 * qσ * fA b + qσ ^ 2 := by
    ext b; simp only [U]; ring
  have hintU2 : Integrable (fun b ↦ (U b) ^ 2) μ_b := by
    rw [heqU2]; exact hintU_sub.add (integrable_const _)
  have hint_intU : ∫ b, U b ∂μ_b = c ^ 2 * (Aᵀ * A).trace - qσ := by
    dsimp only [U, fA]; rw [integral_sub hb.1 (integrable_const _), hb.2.2.1, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
  have hint_intU2 : ∫ b, (U b) ^ 2 ∂μ_b = c ^ 4 * (Aᵀ * A).trace ^ 2 + 2 * c ^ 4 * ((Aᵀ * A) ^
    2).trace - 2 * qσ * (c ^ 2 * (Aᵀ * A).trace) + qσ ^ 2 := by
    rw [heqU2, integral_add hintU_sub (integrable_const _), integral_sub hb.2.1 (hb.1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, hb.2.2.1, hb.2.2.2]
  have hbil_AB := int_sq_dot_prod A B c 1; dsimp only at hbil_AB; rw [← hμ1_eq] at hbil_AB; have
    hbil_A1 := int_sq_dot_prod A (1 : Mat q) c 1; dsimp only at hbil_A1; rw [← hμ2_eq] at hbil_A1
  simp_rw [h2_mulVec, Matrix.transpose_one, Matrix.mul_one, one_pow] at hbil_A1; have hbil_B1 :=
    int_sq_dot_prod B (1 : Mat q) 1 1; dsimp only at hbil_B1; rw [← hμ1_eq, ← hμ2_eq] at hbil_B1
  simp_rw [h2_mulVec, Matrix.transpose_one, Matrix.mul_one, one_pow] at hbil_B1; have
    hmp12 : MeasurePreserving (Prod.map (id : EVec n → EVec n) (Prod.fst : EVec p × EVec q → EVec
      p)) μ (μ_b.prod μ_1) := (MeasurePreserving.id μ_b).prod MeasureTheory.measurePreserving_fst
  have hmp13 : MeasurePreserving (Prod.map (id : EVec n → EVec n) (Prod.snd : EVec p × EVec q →
      EVec q)) μ (μ_b.prod μ_2) := (MeasurePreserving.id μ_b).prod
      MeasureTheory.measurePreserving_snd; unfold expandedIntegrityTerms; simp_rw [mul_assoc (2 *
      σ ^ 2), mul_assoc (2 * σ ^ 4)]; have hsum9 := int_add9 (hintU2.comp_fst (μ_1.prod μ_2))
      (((h1.2.1.comp_fst μ_2).comp_snd μ_b).const_mul (σ ^ 4)) (((h2.2.1.comp_snd μ_1).comp_snd
      μ_b).const_mul (σ ^ 4)) ((hintU.smul_prod (h1.1.comp_fst μ_2)).const_mul (2 * σ ^ 2))
      ((hintU.smul_prod (h2.1.comp_snd μ_1)).const_mul (2 * σ ^ 2)) (((h1.1.smul_prod
      h2.1).comp_snd μ_b).const_mul (2 * σ ^ 4)) ((hmp12.integrable_comp_of_integrable
      hbil_AB.1).const_mul (4 * σ ^ 2)) ((hmp13.integrable_comp_of_integrable hbil_A1.1).const_mul
      (4 * σ ^ 2)) ((hbil_B1.1.comp_snd μ_b).const_mul (4 * σ ^ 4)); refine ⟨hsum9.1, hsum9.2.trans
      ?_⟩; dsimp only [smul_eq_mul]; rw [integral_const_mul (4 * σ ^ 2), int_comp_mp hmp12
      hbil_AB.1.aestronglyMeasurable, hbil_AB.2, ← Matrix.mul_assoc (A * Aᵀ) B Bᵀ,
      Matrix.trace_mul_comm (A * Aᵀ * B) Bᵀ, integral_const_mul (4 * σ ^ 2), int_comp_mp hmp13
      hbil_A1.1.aestronglyMeasurable, hbil_A1.2, Matrix.trace_mul_comm A Aᵀ, integral_fun_fst (fun
      b ↦ (U b) ^ 2), integral_const_mul (σ ^ 4), integral_fun_snd (fun p : EVec p × EVec q ↦ (V
      p.1) ^ 2), integral_fun_fst (fun e1 ↦ (V e1) ^ 2), integral_const_mul (σ ^ 4),
      integral_fun_snd (fun p : EVec p × EVec q ↦ (W p.2) ^ 2), integral_fun_snd (fun e2 ↦ (W e2) ^
      2), integral_const_mul (2 * σ ^ 2), integral_prod_mul U (fun p : EVec p × EVec q ↦ V p.1),
      integral_fun_fst V, integral_const_mul (2 * σ ^ 2), integral_prod_mul U (fun p : EVec p ×
      EVec q ↦ W p.2), integral_fun_snd W, integral_const_mul (2 * σ ^ 4), integral_fun_snd (fun p
      : EVec p × EVec q ↦ V p.1 * W p.2), integral_prod_mul V W, integral_const_mul (4 * σ ^ 4),
      integral_fun_snd (fun p : EVec p × EVec q ↦ ((B *ᵥ p.1.ofLp) ⬝ᵥ p.2.ofLp) ^ 2),
      probReal_univ, probReal_univ, probReal_univ, probReal_univ, one_smul, one_smul, one_smul,
      one_smul, hbil_B1.2, Matrix.trace_mul_comm B Bᵀ, hint_intU2, hint_intU, h1.2.2.2, h1.2.2.1,
      h2.2.2.2, h2.2.2.1]; unfold condABNum; simp only [qσ, Matrix.mul_assoc]; ring
private lemma expect_sq_vecNormSq_sub_eq {p q n : ℕ} (c σ : ℝ) (A : Matrix (Fin q) (Fin n) ℝ) (B :
    Matrix (Fin q) (Fin p) ℝ) : (∫ z : PNVec n p q, (vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ
    z.2.1.ofLp) - σ • z.2.2.ofLp) - (q : ℝ) * σ ^ 2) ^ 2 ∂paramNoiseMeasure n p q c) = condABNum c
    σ A B := by
  set μ_b := multivariateGaussian 0 ((c ^ 2) • (1 : Mat n)); set μ_1 := multivariateGaussian 0 (1 :
    Mat p); set μ_2 := multivariateGaussian 0 (1 : Mat q); let R : PNVec n p q → ℝ := fun z ↦
    (vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp) - (q : ℝ) * σ ^ 2) ^ 2; let
    τ₁ := Prod.map (fun x : EVec n ↦ -x) (id : EVec p × EVec q → EVec p × EVec q); let τ₂ :=
    Prod.map (id : EVec n → EVec n) (Prod.map (id : EVec p → EVec p) (fun x : EVec q ↦ -x)); let τ₃
    := Prod.map (fun x : EVec n ↦ -x) (Prod.map (id : EVec p → EVec p) (fun x : EVec q ↦ -x)); have
    hmp₁ : MeasurePreserving τ₁ (paramNoiseMeasure n p q c) (paramNoiseMeasure n p q c) :=
    (mp_neg_gauss _).prod (MeasurePreserving.id (μ_1.prod μ_2)); have hmp₂ : MeasurePreserving τ₂
    (paramNoiseMeasure n p q c) (paramNoiseMeasure n p q c) := (MeasurePreserving.id μ_b).prod
    ((MeasurePreserving.id μ_1).prod (mp_neg_gauss _)); have hmp₃ : MeasurePreserving τ₃
    (paramNoiseMeasure n p q c) (paramNoiseMeasure n p q c) := (mp_neg_gauss _).prod
    ((MeasurePreserving.id μ_1).prod (mp_neg_gauss _))
  have hsum (z : PNVec n p q) : R z + (R ∘ τ₁) z + (R ∘ τ₂) z + (R ∘ τ₃) z = 4 *
    expandedIntegrityTerms q σ (A *ᵥ z.1.ofLp) (B *ᵥ z.2.1.ofLp) z.2.2.ofLp := by
    have hnegA : A *ᵥ (-z.1).ofLp = -(A *ᵥ z.1.ofLp) := by ext i; simp [Matrix.mulVec, dotProduct]
    have hnege2 : (-z.2.2).ofLp = -z.2.2.ofLp := rfl; dsimp only [Function.comp, R, τ₁, τ₂, τ₃,
      Prod.map, id]; rw [hnegA, hnege2]; exact
      sum_four_sign_flips_eq_four_mul_expandedIntegrityTerms q σ (A *ᵥ z.1.ofLp) (B *ᵥ z.2.1.ofLp)
      z.2.2.ofLp
  have hM := int_expandedTerms c σ A B
  have hcontR : Continuous R := by unfold R vecNormSq dotProduct; fun_prop
  have hintR : Integrable R (paramNoiseMeasure n p q c) := by
    refine (hM.1.const_mul 4).mono' hcontR.aestronglyMeasurable (Filter.Eventually.of_forall fun z
      ↦ ?_); have h0 : 0 ≤ R z := sq_nonneg _; have h1 : 0 ≤ (R ∘ τ₁) z := sq_nonneg _; have h2 : 0
      ≤ (R ∘ τ₂) z := sq_nonneg _; have h3 : 0 ≤ (R ∘ τ₃) z := sq_nonneg _; rw [Real.norm_of_nonneg
      h0, ← hsum z]; linarith
  have hint_eq : (∫ z : PNVec n p q, 4 * expandedIntegrityTerms q σ (A *ᵥ z.1.ofLp) (B *ᵥ
    z.2.1.ofLp) z.2.2.ofLp ∂paramNoiseMeasure n p q c) = 4 * ∫ z, R z ∂paramNoiseMeasure n p q c :=
    by
    simp_rw [← hsum]; rw [integral_add4 hintR (hmp₁.integrable_comp_of_integrable hintR)
      (hmp₂.integrable_comp_of_integrable hintR) (hmp₃.integrable_comp_of_integrable hintR),
      int_comp_mp hmp₁ hcontR.aestronglyMeasurable, int_comp_mp hmp₂ hcontR.aestronglyMeasurable,
      int_comp_mp hmp₃ hcontR.aestronglyMeasurable]; ring
  rw [integral_const_mul, hM.2] at hint_eq; linarith
/-- **Equation (14) for fixed `A` and `B`** (`sn-article.tex` lines 263–273). -/
theorem expect_ab_loss_eq_integrityMetricConditionalAB {p q n : ℕ} (hq : q ≠ 0) (c σ : ℝ) (A :
    Matrix (Fin q) (Fin n) ℝ) (B : Matrix (Fin q) (Fin p) ℝ) : (∫ z, ((q : ℝ)⁻¹ * vecNormSq (A *ᵥ
    z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp) - σ ^ 2) ^ 2 ∂paramNoiseMeasure n p q c) =
    integrityMetricConditionalAB q c σ A B := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hrw (z : PNVec n p q) :
      ((q : ℝ)⁻¹ * vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp) -
        σ ^ 2) ^ 2 = ((q : ℝ) ^ 2)⁻¹ *
        (vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp) -
          (q : ℝ) * σ ^ 2) ^ 2 := by field_simp [hqR]
  simp_rw [hrw]; rw [integral_const_mul, expect_sq_vecNormSq_sub_eq c σ A B,
    integrityMetricConditionalAB, condABNum]
/-- **Equation (14) for the ridge test residual** (`sn-article.tex` lines 260–273). -/
theorem expect_integrityMetricLoss_eq_integrityMetricConditionalAB {p q n : ℕ} (hq : q ≠ 0)
    (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin q) (Fin n) ℝ) (α c σ : ℝ) :
    (∫ z, integrityMetricLoss X_train X_test α σ z.1.ofLp z.2.1.ofLp z.2.2.ofLp ∂paramNoiseMeasure
    n p q c) = integrityMetricConditionalAB q c σ (ridgeA X_train X_test α) (ridgeB X_train X_test
    α) := by
  simp_rw [integrityMetricLoss_eq]; exact expect_ab_loss_eq_integrityMetricConditionalAB hq c σ
    (ridgeA X_train X_test α) (ridgeB X_train X_test α)
/-! ### 3. The eight Wishart trace identities over `X_test` (`sn-article.tex` lines 279–297) -/
/-- For `hS : S.PosSemidef` and `hM₁ : M₁ᵀ = M₁`, `E[tr(M₁ W)] = q tr(S M₁)`. -/
theorem integral_trace_mul_wishartGramMeasure_symm {n : ℕ} (q : ℕ) {S M₁ : Matrix (Fin n) (Fin n)
    ℝ} (hS : S.PosSemidef) (hM₁ : M₁ᵀ = M₁) : ∫ W : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n)
    ℝ), (M₁ * (W : Matrix (Fin n) (Fin n) ℝ)).trace ∂wishartGramMeasure q S = (q : ℝ) * (S *
    M₁).trace := by
  let Θ₁ : SymMat n := ⟨M₁, Matrix.isHermitian_iff_isSelfAdjoint.1 hM₁⟩; simpa only [Θ₁,
    Matrix.trace_mul_comm M₁ S] using integral_trace_mul_wishartGramMeasure hS Θ₁ q
private lemma int_tr_mul_tr_wishart {n : ℕ} (q : ℕ) {S M₁ M₂ : Mat n} (hS : S.PosSemidef) (hM₁ :
    M₁ᵀ = M₁) (hM₂ : M₂ᵀ = M₂) : Integrable (fun W : SymMat n ↦ (M₁ * (W : Mat n)).trace * (M₂ * (W
    : Mat n)).trace) (wishartGramMeasure q S) ∧ (∫ W : SymMat n, (M₁ * (W : Mat n)).trace * (M₂ *
    (W : Mat n)).trace ∂wishartGramMeasure q S) = (q : ℝ) ^ 2 * (S * M₁).trace * (S * M₂).trace + 2
    * (q : ℝ) * (S * M₁ * S * M₂).trace := by
  let Θ₁ : SymMat n := ⟨M₁, Matrix.isHermitian_iff_isSelfAdjoint.1 hM₁⟩; let Θ₂ : SymMat n := ⟨M₂,
    Matrix.isHermitian_iff_isSelfAdjoint.1 hM₂⟩
  have h1 : MemLp (fun W : SymMat n ↦ ((Θ₁ : Mat n) * (W : Mat n)).trace) 2
      (wishartGramMeasure q S) := by simpa using memLp_trace_mul_wishartGramMeasure Θ₁ S q 2
  have h2 : MemLp (fun W : SymMat n ↦ ((Θ₂ : Mat n) * (W : Mat n)).trace) 2
      (wishartGramMeasure q S) := by simpa using memLp_trace_mul_wishartGramMeasure Θ₂ S q 2
  refine ⟨h1.integrable_mul h2, ?_⟩; have hcov := covariance_eq_sub h1 h2; rw
    [covariance_trace_mul_wishartGramMeasure hS Θ₁ Θ₂ q, integral_trace_mul_wishartGramMeasure hS
    Θ₁ q, integral_trace_mul_wishartGramMeasure hS Θ₂ q] at hcov
  have htr : ((Θ₁ : Mat n) * S * (Θ₂ : Mat n) * S).trace = (S * M₁ * S * M₂).trace := by
    change (M₁ * S * M₂ * S).trace = (S * M₁ * S * M₂).trace; rw [Matrix.trace_mul_comm (M₁ * S *
      M₂) S]; simp [Matrix.mul_assoc]
  rw [htr, show ((Θ₁ : Mat n) * S).trace = (S * M₁).trace from Matrix.trace_mul_comm M₁ S, show
    ((Θ₂ : Mat n) * S).trace = (S * M₂).trace from Matrix.trace_mul_comm M₂ S] at hcov; change _ =
    (∫ W : SymMat n, (M₁ * (W : Mat n)).trace * (M₂ * (W : Mat n)).trace ∂wishartGramMeasure q S) -
    _ at hcov; linarith
/-- For `hS : S.PosSemidef` and symmetric `M₁, M₂`. -/
theorem integral_trace_mul_mul_trace_mul_wishartGramMeasure {n : ℕ} (q : ℕ) {S M₁ M₂ : Matrix (Fin
    n) (Fin n) ℝ} (hS : S.PosSemidef) (hM₁ : M₁ᵀ = M₁) (hM₂ : M₂ᵀ = M₂) : ∫ W :
    selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ), (M₁ * (W : Matrix (Fin n) (Fin n) ℝ)).trace
    * (M₂ * (W : Matrix (Fin n) (Fin n) ℝ)).trace ∂wishartGramMeasure q S = (q : ℝ) ^ 2 * (S *
    M₁).trace * (S * M₂).trace + 2 * (q : ℝ) * (S * M₁ * S * M₂).trace := (int_tr_mul_tr_wishart q
    hS hM₁ hM₂).2
private lemma int_mul_apply_wishart {n : ℕ} (q : ℕ) {S : Mat n} (hS : S.PosSemidef) (j k l i : Fin
    n) : Integrable (fun W : SymMat n ↦ (W : Mat n) j k * (W : Mat n) l i) (wishartGramMeasure q S)
    ∧ (∫ W : SymMat n, (W : Mat n) j k * (W : Mat n) l i ∂wishartGramMeasure q S) = (q : ℝ) ^ 2 * S
    j k * S l i + (q : ℝ) * (S j l * S k i + S j i * S k l) := by
  have h1 : MemLp (fun W : SymMat n ↦ (W : Mat n) j k) 2 (wishartGramMeasure q S) := by
    simpa using memLp_coe_apply_wishartGramMeasure S q j k 2
  have h2 : MemLp (fun W : SymMat n ↦ (W : Mat n) l i) 2 (wishartGramMeasure q S) := by
    simpa using memLp_coe_apply_wishartGramMeasure S q l i 2
  refine ⟨h1.integrable_mul h2, ?_⟩; have hcov := covariance_eq_sub h1 h2; rw
    [covariance_coe_apply_wishartGramMeasure hS q j k l i, integral_coe_apply_wishartGramMeasure hS
    q j k, integral_coe_apply_wishartGramMeasure hS q l i] at hcov; change _ =
    (∫ W : SymMat n, (W : Mat n) j k * (W : Mat n) l i ∂wishartGramMeasure q S) - _ at hcov;
    linarith
private lemma sum_four_trace_identities {n : ℕ} (S M₁ M₂ : Mat n) (hM₂ : M₂ᵀ = M₂) (q : ℝ) :
    (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n, (M₁ i j * M₂ k l) * (q ^ 2 * S j k * S l i
    + q * (S j l * S k i + S j i * S k l))) = q * (S * M₁).trace * (S * M₂).trace + q * (q + 1) *
    (S * M₁ * S * M₂).trace := by
  have hM₂_symm (k l : Fin n) : M₂ l k = M₂ k l := congr_fun (congr_fun hM₂ k) l
  have htr_cyc : (S * M₁ * S * M₂).trace = (M₁ * S * M₂ * S).trace := by
    rw [Matrix.mul_assoc S M₁ S, Matrix.mul_assoc S (M₁ * S) M₂, Matrix.trace_mul_comm S (M₁ * S *
      M₂), Matrix.mul_assoc]
  have htr_four : (S * M₁ * S * M₂).trace = ∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
    ∑ j : Fin n, M₁ i j * M₂ k l * S j k * S l i := by
    rw [htr_cyc]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum2 : (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n, M₁ i j * M₂ k l * S j l * S k
    i) = (S * M₁ * S * M₂).trace := by
    rw [htr_four]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hM₂_symm l k]
  have hsum3 : (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n, M₁ i j * M₂ k l * S j i * S k
    l) = (S * M₁).trace * (S * M₂).trace := by
    have hrw (i l k j : Fin n) : M₁ i j * M₂ k l * S j i * S k l = (S k l * M₂ l k) * (M₁ i j * S j
        i) := by rw [hM₂_symm k l]; ring
    simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]; rw [mul_comm]; congr 1
    · rw [Matrix.trace_mul_comm S M₁]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    · rw [Finset.sum_comm]; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  calc (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n,
        (M₁ i j * M₂ k l) * (q ^ 2 * S j k * S l i + q * (S j l * S k i + S j i * S k l)))
      = q ^ 2 * (∑ i, ∑ l, ∑ k, ∑ j, M₁ i j * M₂ k l * S j k * S l i) +
        q * (∑ i, ∑ l, ∑ k, ∑ j, M₁ i j * M₂ k l * S j l * S k i) +
        q * (∑ i, ∑ l, ∑ k, ∑ j, M₁ i j * M₂ k l * S j i * S k l) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
    _ = q * (S * M₁).trace * (S * M₂).trace + q * (q + 1) * (S * M₁ * S * M₂).trace := by
        rw [← htr_four, hsum2, hsum3]; ring
private lemma int_tr_mul_mul_wishart {n : ℕ} (q : ℕ) {S M₁ M₂ : Mat n} (hS : S.PosSemidef) (hM₂ :
    M₂ᵀ = M₂) : Integrable (fun W : SymMat n ↦ (M₁ * (W : Mat n) * M₂ * (W : Mat n)).trace)
    (wishartGramMeasure q S) ∧ (∫ W : SymMat n, (M₁ * (W : Mat n) * M₂ * (W : Mat n)).trace
    ∂wishartGramMeasure q S) = (q : ℝ) * (S * M₁).trace * (S * M₂).trace + (q : ℝ) * ((q : ℝ) + 1)
    * (S * M₁ * S * M₂).trace := by
  have hexp (W : SymMat n) : (M₁ * (W : Mat n) * M₂ * (W : Mat n)).trace = ∑ i : Fin n,
    ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n,
      (M₁ i j * M₂ k l) * ((W : Mat n) j k * (W : Mat n) l i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]; exact
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]; have hint (i l k j : Fin n) : Integrable (fun W : SymMat n ↦ (M₁ i j * M₂ k l) *
    ((W : Mat n) j k * (W : Mat n) l i)) (wishartGramMeasure q S) := (int_mul_apply_wishart q hS j
    k l i).1.const_mul _; refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hint i l k j, ?_⟩; rw
    [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun k _
    ↦ integrable_finsetSum _ fun j _ ↦ hint i l k j]; simp_rw [integral_finsetSum _ fun l _ ↦
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ l k j,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hint _ _ k j,
    integral_finsetSum _ fun j _ ↦ hint _ _ _ j, integral_const_mul, (int_mul_apply_wishart q hS _
    _ _ _).2]; exact sum_four_trace_identities S M₁ M₂ hM₂ (q : ℝ)
/-- For `hS : S.PosSemidef` and symmetric `M₂`. -/
theorem integral_trace_mul_mul_wishartGramMeasure {n : ℕ} (q : ℕ) {S M₁ M₂ : Matrix (Fin n) (Fin n)
    ℝ} (hS : S.PosSemidef) (hM₂ : M₂ᵀ = M₂) : ∫ W : selfAdjoint.submodule ℝ
    (Matrix (Fin n) (Fin n) ℝ), (M₁ * (W : Matrix (Fin n) (Fin n) ℝ) * M₂ * (W : Matrix (Fin n)
    (Fin n) ℝ)).trace ∂wishartGramMeasure q S = (q : ℝ) * (S * M₁).trace * (S * M₂).trace + (q : ℝ)
    * ((q : ℝ) + 1) * (S * M₁ * S * M₂).trace := (int_tr_mul_mul_wishart q hS hM₂).2
private lemma gaussRows_int_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q n : ℕ} {X : Ω →
    Matrix (Fin q) (Fin n) ℝ} {S : Mat n} (hX : HasGaussianRows P X S) {g : Mat n → ℝ} (hg :
    Integrable (fun W : SymMat n ↦ g (W : Mat n)) (wishartGramMeasure q S)) : Integrable (fun ω ↦ g
    ((X ω)ᵀ * X ω)) P ∧ (∫ ω, g ((X ω)ᵀ * X ω) ∂P) = ∫ W : SymMat n, g (W : Mat n)
    ∂wishartGramMeasure q S := hasLaw_int_eq hX.hasLaw_wishartGram (fun ω ↦ congrArg g
    (coe_wishartGram_matrixRow (X ω)).symm) hg
private lemma gaussRows_int_tr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q n : ℕ} {X : Ω →
    Matrix (Fin q) (Fin n) ℝ} {S M₁ : Mat n} (hX : HasGaussianRows P X S) (hS : S.PosSemidef) (hM₁
    : M₁ᵀ = M₁) : Integrable (fun ω ↦ (M₁ * ((X ω)ᵀ * X ω)).trace) P ∧ (∫ ω, (M₁ * ((X ω)ᵀ * X
    ω)).trace ∂P) = (q : ℝ) * (S * M₁).trace := by
  let Θ₁ : SymMat n := ⟨M₁, Matrix.isHermitian_iff_isSelfAdjoint.1 hM₁⟩; have h :=
    gaussRows_int_comp hX (g := fun W ↦ (M₁ * W).trace) ((memLp_trace_mul_wishartGramMeasure Θ₁ S q
    1).integrable le_rfl); exact ⟨h.1, h.2.trans (integral_trace_mul_wishartGramMeasure_symm q hS
    hM₁)⟩
private lemma gaussRows_int_tr_mul_tr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q n : ℕ} {X
    : Ω → Matrix (Fin q) (Fin n) ℝ} {S M₁ M₂ : Mat n} (hX : HasGaussianRows P X S) (hS :
    S.PosSemidef) (hM₁ : M₁ᵀ = M₁) (hM₂ : M₂ᵀ = M₂) : Integrable (fun ω ↦ (M₁ * ((X ω)ᵀ * X
    ω)).trace * (M₂ * ((X ω)ᵀ * X ω)).trace) P ∧ (∫ ω, (M₁ * ((X ω)ᵀ * X ω)).trace * (M₂ * ((X ω)ᵀ
    * X ω)).trace ∂P) = (q : ℝ) ^ 2 * (S * M₁).trace * (S * M₂).trace + 2 * (q : ℝ) * (S * M₁ * S *
    M₂).trace := by
  have hW := int_tr_mul_tr_wishart q hS hM₁ hM₂; have h := gaussRows_int_comp hX (g := fun W ↦ (M₁
    * W).trace * (M₂ * W).trace) hW.1; exact ⟨h.1, h.2.trans hW.2⟩
private lemma gaussRows_int_tr_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q n : ℕ} {X : Ω
    → Matrix (Fin q) (Fin n) ℝ} {S M₁ M₂ : Mat n} (hX : HasGaussianRows P X S) (hS : S.PosSemidef)
    (hM₂ : M₂ᵀ = M₂) : Integrable (fun ω ↦ (M₁ * ((X ω)ᵀ * X ω) * M₂ * ((X ω)ᵀ *
    X ω)).trace) P ∧ (∫ ω, (M₁ * ((X ω)ᵀ * X ω) * M₂ * ((X ω)ᵀ * X ω)).trace ∂P) = (q : ℝ) * (S *
    M₁).trace * (S * M₂).trace + (q : ℝ) * ((q : ℝ) + 1) * (S * M₁ * S * M₂).trace := by
  have hW := int_tr_mul_mul_wishart (M₁ := M₁) q hS hM₂; have h := gaussRows_int_comp hX (g := fun
    W ↦ (M₁ * W * M₂ * W).trace) hW.1; exact ⟨h.1, h.2.trans hW.2⟩
private lemma smul_pure_tr {q n d : ℕ} (X_test : Matrix (Fin q) (Fin n) ℝ) (K : Matrix (Fin n) (Fin
    d) ℝ) (s : ℝ) :
    let W := X_testᵀ * X_test; let M := s • (X_test * K); (Mᵀ * M).trace = s ^ 2 * ((K * Kᵀ) *
      W).trace ∧ (Mᵀ * M).trace ^ 2 = s ^ 4 * (((K * Kᵀ) * W).trace * ((K * Kᵀ) * W).trace) ∧ ((Mᵀ
      * M) ^ 2).trace = s ^ 4 * ((K * Kᵀ) * W * (K * Kᵀ) * W).trace := by
  intro W M; have hMM : Mᵀ * M = (s ^ 2) • (Kᵀ * W * K) := by
    simp only [M, W, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, sq, Matrix.mul_assoc]
  have htr : (Mᵀ * M).trace = s ^ 2 * ((K * Kᵀ) * W).trace := by
    rw [hMM, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (Kᵀ * W) K, ← Matrix.mul_assoc K
      Kᵀ W]
  have htr2 : ((Mᵀ * M) ^ 2).trace = s ^ 4 * ((K * Kᵀ) * W * (K * Kᵀ) * W).trace := by
    rw [sq, hMM, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hcyc : (Kᵀ * W * K * (Kᵀ * W * K)).trace = ((K * Kᵀ) * W * (K * Kᵀ) * W).trace := by
      simp only [← Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (Kᵀ * W * K * Kᵀ * W) K]; simp only
        [Matrix.mul_assoc]
    rw [hcyc]; ring
  exact ⟨htr, by rw [htr]; ring, htr2⟩
private lemma ridgeA_pure_tr {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin
    q) (Fin n) ℝ) {α : ℝ} (hα : 0 < α) :
    let G := ridgeG X_train α; let W := X_testᵀ * X_test; let A := ridgeA X_train X_test α; (Aᵀ *
      A).trace = α ^ 2 * ((G * Gᵀ) * W).trace ∧ (Aᵀ * A).trace ^ 2 = α ^ 4 * (((G * Gᵀ) * W).trace
      * ((G * Gᵀ) * W).trace) ∧ ((Aᵀ * A) ^ 2).trace = α ^ 4 * ((G * Gᵀ) * W * (G * Gᵀ) * W).trace
      := by
  intro G W A; have h := smul_pure_tr X_test G (-α); dsimp only at h; rw [←
    ridgeA_eq_neg_smul_mul_ridgeG X_train X_test hα, neg_sq, show (-α) ^ 4 = α ^ 4 by ring] at h;
    exact h
private lemma ridgeB_pure_tr {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin
    q) (Fin n) ℝ) (α : ℝ) (hp : 0 < p) :
    let H := ridgeH X_train α; let W := X_testᵀ * X_test; let B := ridgeB X_train X_test α; (Bᵀ *
      B).trace = (p : ℝ)⁻¹ * ((H * Hᵀ) * W).trace ∧ (Bᵀ * B).trace ^ 2 = ((p : ℝ) ^ 2)⁻¹ * (((H *
      Hᵀ) * W).trace * ((H * Hᵀ) * W).trace) ∧ ((Bᵀ * B) ^ 2).trace = ((p : ℝ) ^ 2)⁻¹ * ((H * Hᵀ) *
      W * (H * Hᵀ) * W).trace := by
  intro H W B; have h := smul_pure_tr X_test H (Real.sqrt (p : ℝ))⁻¹; dsimp only at h
  have hsq : ((Real.sqrt (p : ℝ))⁻¹) ^ 2 = (p : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have h4 : ((Real.sqrt (p : ℝ))⁻¹) ^ 4 = ((p : ℝ) ^ 2)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, inv_pow]
  rw [← ridgeB_eq_inv_sqrt_smul_mul_ridgeH X_train X_test α hp, hsq, h4] at h; exact h
private lemma ridgeAB_mixed_tr {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix
    (Fin q) (Fin n) ℝ) {α : ℝ} (hα : 0 < α) (hp : 0 < p) :
    let G := ridgeG X_train α; let H := ridgeH X_train α; let W := X_testᵀ * X_test
    let A := ridgeA X_train X_test α; let B := ridgeB X_train X_test α; (Bᵀ * A * Aᵀ * B).trace =
      (p : ℝ)⁻¹ * α ^ 2 * ((G * Gᵀ) * W * (H * Hᵀ) * W).trace ∧ (Aᵀ * A).trace * (Bᵀ * B).trace =
      (p : ℝ)⁻¹ * α ^ 2 * (((G * Gᵀ) * W).trace * ((H * Hᵀ) * W).trace) := by
  intro G H W A B; have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp; have hA : A = -α • (X_test * G)
    := ridgeA_eq_neg_smul_mul_ridgeG X_train X_test hα; have hB : B = (Real.sqrt (p : ℝ))⁻¹ •
    (X_test * H) := ridgeB_eq_inv_sqrt_smul_mul_ridgeH X_train X_test α hp
  have hAA' : A * Aᵀ = (α ^ 2) • (X_test * (G * Gᵀ) * X_testᵀ) := by
    rw [hA, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, show -α * -α = α ^ 2 by ring]; simp only [Matrix.mul_assoc]
  have hprod : Bᵀ * A * Aᵀ * B = ((p : ℝ)⁻¹ * α ^ 2) • (Hᵀ * W * (G * Gᵀ) * W * H) := by
    rw [Matrix.mul_assoc Bᵀ A Aᵀ, hAA', hB]; simp only [Matrix.transpose_smul,
      Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, W, Matrix.mul_assoc]
    rw [show (Real.sqrt (p : ℝ))⁻¹ * (α ^ 2 * (Real.sqrt (p : ℝ))⁻¹) = (p : ℝ)⁻¹ * α ^ 2 by
      rw [← mul_assoc, mul_right_comm, ← mul_inv, Real.mul_self_sqrt hp_pos.le]]
  refine ⟨?_, by
    rw [(ridgeA_pure_tr X_train X_test hα).1, (ridgeB_pure_tr X_train X_test α hp).1]; ring⟩
  rw [hprod, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (Hᵀ * W * (G * Gᵀ) * W) H, show
    H * (Hᵀ * W * (G * Gᵀ) * W) = (H * Hᵀ * W) * (G * Gᵀ * W) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm (H * Hᵀ * W) (G * Gᵀ * W)]; simp only
        [Matrix.mul_assoc]
/-- **First Wishart trace identity** (`sn-article.tex` lines 279, 290). -/
theorem expect_trace_ridgeA_transpose_mul_ridgeA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p
    q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {X_test : Ω → Matrix (Fin q) (Fin n) ℝ} {S :
    Matrix (Fin n) (Fin n) ℝ} (hX_test : HasGaussianRows P X_test S) (hS : S.PosSemidef) {α : ℝ}
    (hα : 0 < α) : ∫ ω, ((ridgeA X_train (X_test ω) α)ᵀ * ridgeA X_train (X_test ω) α).trace ∂P = α
    ^ 2 * ((q : ℝ) * (S * (ridgeG X_train α * (ridgeG X_train α)ᵀ)).trace) := by
  simp_rw [(ridgeA_pure_tr X_train _ hα).1]; rw [integral_const_mul, (gaussRows_int_tr hX_test hS
    (symm_mul_tr _)).2]
/-- **Second Wishart trace identity** (`sn-article.tex` lines 280, 291). -/
theorem expect_trace_ridgeB_transpose_mul_ridgeB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p
    q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {X_test : Ω → Matrix (Fin q) (Fin n) ℝ} {S :
    Matrix (Fin n) (Fin n) ℝ} (hX_test : HasGaussianRows P X_test S) (hS : S.PosSemidef) (α : ℝ)
    (hp : 0 < p) : ∫ ω, ((ridgeB X_train (X_test ω) α)ᵀ * ridgeB X_train (X_test ω) α).trace ∂P =
    (p : ℝ)⁻¹ * ((q : ℝ) * (S * (ridgeH X_train α * (ridgeH X_train α)ᵀ)).trace) := by
  simp_rw [(ridgeB_pure_tr X_train _ α hp).1]; rw [integral_const_mul, (gaussRows_int_tr hX_test hS
    (symm_mul_tr _)).2]
/-- **Third Wishart trace identity** (`sn-article.tex` lines 281, 292). -/
theorem expect_sq_trace_ridgeA_transpose_mul_ridgeA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {X_test : Ω → Matrix (Fin q) (Fin n) ℝ} {S :
    Matrix (Fin n) (Fin n) ℝ} (hX_test : HasGaussianRows P X_test S) (hS : S.PosSemidef) {α : ℝ}
    (hα : 0 < α) : ∫ ω, ((ridgeA X_train (X_test ω) α)ᵀ * ridgeA X_train (X_test ω) α).trace ^ 2 ∂P
    = α ^ 4 * ((q : ℝ) ^ 2 * (S * (ridgeG X_train α * (ridgeG X_train α)ᵀ)).trace ^ 2 + 2 * (q : ℝ)
    * ((S * (ridgeG X_train α * (ridgeG X_train α)ᵀ)) ^ 2).trace) := by
  simp_rw [(ridgeA_pure_tr X_train _ hα).2.1]; rw [integral_const_mul, (gaussRows_int_tr_mul_tr
    hX_test hS (symm_mul_tr _) (symm_mul_tr _)).2]; simp only [sq, Matrix.mul_assoc]; ring
/-- **Fourth Wishart trace identity** (`sn-article.tex` lines 282, 293). -/
theorem expect_sq_trace_ridgeB_transpose_mul_ridgeB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {X_test : Ω → Matrix (Fin q) (Fin n) ℝ} {S :
    Matrix (Fin n) (Fin n) ℝ} (hX_test : HasGaussianRows P X_test S) (hS : S.PosSemidef) (α : ℝ)
    (hp : 0 < p) : ∫ ω, ((ridgeB X_train (X_test ω) α)ᵀ * ridgeB X_train (X_test ω) α).trace ^ 2 ∂P
    = ((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2 * (S * (ridgeH X_train α * (ridgeH X_train α)ᵀ)).trace ^ 2 + 2
    * (q : ℝ) * ((S * (ridgeH X_train α * (ridgeH X_train α)ᵀ)) ^ 2).trace) := by
  simp_rw [(ridgeB_pure_tr X_train _ α hp).2.1]; rw [integral_const_mul, (gaussRows_int_tr_mul_tr
    hX_test hS (symm_mul_tr _) (symm_mul_tr _)).2]; simp only [sq, Matrix.mul_assoc]; ring
/-- **Fifth Wishart trace identity** (`sn-article.tex` lines 283, 294). -/
theorem expect_trace_sq_ridgeA_transpose_mul_ridgeA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {X_test : Ω → Matrix (Fin q) (Fin n) ℝ} {S :
    Matrix (Fin n) (Fin n) ℝ} (hX_test : HasGaussianRows P X_test S) (hS : S.PosSemidef) {α : ℝ}
    (hα : 0 < α) : ∫ ω, (((ridgeA X_train (X_test ω) α)ᵀ * ridgeA X_train (X_test ω) α) ^ 2).trace
    ∂P = α ^ 4 * ((q : ℝ) * (S * (ridgeG X_train α * (ridgeG X_train α)ᵀ)).trace ^ 2 + (q : ℝ) *
    ((q : ℝ) + 1) * ((S * (ridgeG X_train α * (ridgeG X_train α)ᵀ)) ^ 2).trace) := by
  simp_rw [(ridgeA_pure_tr X_train _ hα).2.2]; rw [integral_const_mul, (gaussRows_int_tr_mul
    hX_test hS (symm_mul_tr _)).2]; simp only [sq, Matrix.mul_assoc]; ring
/-- **Sixth Wishart trace identity** (`sn-article.tex` lines 284, 295). -/
theorem expect_trace_sq_ridgeB_transpose_mul_ridgeB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {X_test : Ω → Matrix (Fin q) (Fin n) ℝ} {S :
    Matrix (Fin n) (Fin n) ℝ} (hX_test : HasGaussianRows P X_test S) (hS : S.PosSemidef) (α : ℝ)
    (hp : 0 < p) : ∫ ω, (((ridgeB X_train (X_test ω) α)ᵀ * ridgeB X_train (X_test ω) α) ^ 2).trace
    ∂P = ((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) * (S * (ridgeH X_train α * (ridgeH X_train α)ᵀ)).trace ^ 2 + (q
    : ℝ) * ((q : ℝ) + 1) * ((S * (ridgeH X_train α * (ridgeH X_train α)ᵀ)) ^ 2).trace) := by
  simp_rw [(ridgeB_pure_tr X_train _ α hp).2.2]; rw [integral_const_mul, (gaussRows_int_tr_mul
    hX_test hS (symm_mul_tr _)).2]; simp only [sq, Matrix.mul_assoc]; ring
/-- **Seventh Wishart trace identity** (`sn-article.tex` lines 285, 296). -/
theorem expect_trace_ridgeB_transpose_mul_ridgeA_mul_transpose_mul_ridgeB {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {p q n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {X_test :
    Ω → Matrix (Fin q) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hX_test : HasGaussianRows P
    X_test S) (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (hp : 0 < p) : ∫ ω, ((ridgeB X_train (X_test
    ω) α)ᵀ * ridgeA X_train (X_test ω) α * (ridgeA X_train (X_test ω) α)ᵀ * ridgeB X_train (X_test
    ω) α).trace ∂P = (p : ℝ)⁻¹ * α ^ 2 * ((q : ℝ) * (S * (ridgeG X_train α * (ridgeG X_train
    α)ᵀ)).trace * (S * (ridgeH X_train α * (ridgeH X_train α)ᵀ)).trace + (q : ℝ) * ((q : ℝ) + 1) *
    (S * (ridgeG X_train α * (ridgeG X_train α)ᵀ) * S * (ridgeH X_train α * (ridgeH X_train
    α)ᵀ)).trace) := by
  simp_rw [(ridgeAB_mixed_tr X_train _ hα hp).1]; rw [integral_const_mul, (gaussRows_int_tr_mul
    hX_test hS (symm_mul_tr _)).2]
/-- **Eighth Wishart trace identity** (`sn-article.tex` lines 286, 297). -/
theorem expect_trace_ridgeA_mul_trace_ridgeB {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p q n
    : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ) {X_test : Ω → Matrix (Fin q) (Fin n) ℝ} {S : Matrix
    (Fin n) (Fin n) ℝ} (hX_test : HasGaussianRows P X_test S) (hS : S.PosSemidef) {α : ℝ} (hα : 0 <
    α) (hp : 0 < p) : ∫ ω, ((ridgeA X_train (X_test ω) α)ᵀ * ridgeA X_train (X_test ω) α).trace *
    ((ridgeB X_train (X_test ω) α)ᵀ * ridgeB X_train (X_test ω) α).trace ∂P = (p : ℝ)⁻¹ * α ^ 2 *
    ((q : ℝ) ^ 2 * (S * (ridgeG X_train α * (ridgeG X_train α)ᵀ)).trace * (S * (ridgeH X_train α *
    (ridgeH X_train α)ᵀ)).trace + 2 * (q : ℝ) * (S * (ridgeG X_train α * (ridgeG X_train α)ᵀ) * S *
    (ridgeH X_train α * (ridgeH X_train α)ᵀ)).trace) := by
  simp_rw [(ridgeAB_mixed_tr X_train _ hα hp).2]; rw [integral_const_mul, (gaussRows_int_tr_mul_tr
    hX_test hS (symm_mul_tr _) (symm_mul_tr _)).2]
/-- Conditional Integrity Metric given `X_train` (`sn-article.tex` lines 290–297). -/
def integrityMetricConditionalTrain {p n : ℕ} (q : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (X_train :
    Matrix (Fin p) (Fin n) ℝ) (α c σ : ℝ) : ℝ :=
  let G := ridgeG X_train α; let H := ridgeH X_train α; let tG := (S * (G * Gᵀ)).trace; let tH :=
    (S * (H * Hᵀ)).trace; let tG2 := ((S * (G * Gᵀ)) ^ 2).trace; let tH2 := ((S * (H * Hᵀ)) ^
    2).trace; let tGH := (S * (G * Gᵀ) * S * (H * Hᵀ)).trace; ((q : ℝ) ^ 2)⁻¹ * (c ^ 4 * (α ^ 4 *
    ((q : ℝ) ^ 2 * tG ^ 2 + 2 * (q : ℝ) * tG2)) + 2 * c ^ 4 * (α ^ 4 * ((q : ℝ) * tG ^ 2 + (q : ℝ)
    * ((q : ℝ) + 1) * tG2)) + σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2 * tH ^ 2 + 2 * (q : ℝ) *
    tH2)) + 2 * σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) * tH ^ 2 + (q : ℝ) * ((q : ℝ) + 1) * tH2)) + 2
    * σ ^ 4 * (q : ℝ) + 2 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 * ((q : ℝ) ^ 2 * tG * tH + 2 * (q :
    ℝ) * tGH)) + 4 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 * ((q : ℝ) * tG * tH + (q : ℝ) * ((q : ℝ) +
    1) * tGH)) + 4 * c ^ 2 * σ ^ 2 * (α ^ 2 * ((q : ℝ) * tG)) + 4 * σ ^ 4 * ((p : ℝ)⁻¹ * ((q : ℝ) *
    tH)))
/-- Definitional unfolding of `integrityMetricConditionalTrain`. -/
theorem integrityMetricConditionalTrain_def {p n : ℕ} (q : ℕ) (S : Matrix (Fin n) (Fin n) ℝ)
    (X_train : Matrix (Fin p) (Fin n) ℝ) (α c σ : ℝ) :
    integrityMetricConditionalTrain q S X_train α c σ =
      let G := ridgeG X_train α; let H := ridgeH X_train α; let tG := (S * (G * Gᵀ)).trace
      let tH := (S * (H * Hᵀ)).trace; let tG2 := ((S * (G * Gᵀ)) ^ 2).trace
      let tH2 := ((S * (H * Hᵀ)) ^ 2).trace; let tGH := (S * (G * Gᵀ) * S * (H * Hᵀ)).trace
      ((q : ℝ) ^ 2)⁻¹ * (c ^ 4 * (α ^ 4 * ((q : ℝ) ^ 2 * tG ^ 2 + 2 * (q : ℝ) * tG2)) + 2 * c ^ 4 *
      (α ^ 4 * ((q : ℝ) * tG ^ 2 + (q : ℝ) * ((q : ℝ) + 1) * tG2)) + σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ *
      ((q : ℝ) ^ 2 * tH ^ 2 + 2 * (q : ℝ) * tH2)) + 2 * σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) * tH ^ 2
      + (q : ℝ) * ((q : ℝ) + 1) * tH2)) + 2 * σ ^ 4 * (q : ℝ) + 2 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^
      2 * ((q : ℝ) ^ 2 * tG * tH + 2 * (q : ℝ) * tGH)) + 4 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 *
      ((q : ℝ) * tG * tH + (q : ℝ) * ((q : ℝ) + 1) * tGH)) + 4 * c ^ 2 * σ ^ 2 * (α ^ 2 * ((q : ℝ) *
      tG)) + 4 * σ ^ 4 * ((p : ℝ)⁻¹ * ((q : ℝ) * tH))) := rfl
private lemma int_congr_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ} {c
    : ℝ} (h : ∀ ω, f ω = c * g ω) (hg : Integrable g P) : Integrable f P := by
  rw [show f = fun ω ↦ c * g ω from funext h]; exact hg.const_mul c
/-- Expectation of Equation (14) over `X_test` under `HasGaussianRows P X_test S`. -/
theorem expect_integrityMetricConditionalAB_eq_integrityMetricConditionalTrain {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p q n : ℕ} (X_train : Matrix (Fin
    p) (Fin n) ℝ) {X_test : Ω → Matrix (Fin q) (Fin n) ℝ} {S : Matrix (Fin n) (Fin n) ℝ} (hX_test :
    HasGaussianRows P X_test S) (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (hp : 0 < p) (c σ : ℝ) :
    (∫ ω, integrityMetricConditionalAB q c σ (ridgeA X_train (X_test ω) α) (ridgeB X_train (X_test
    ω) α) ∂P) = integrityMetricConditionalTrain q S X_train α c σ := by
  have hGG := symm_mul_tr (ridgeG X_train α); have hHH := symm_mul_tr (ridgeH X_train α); have g1
    := fun {M} (hM : Mᵀ = M) ↦ (gaussRows_int_tr hX_test hS hM).1; have g2 := fun {M₁ M₂} (h₁ : M₁ᵀ
    = M₁) (h₂ : M₂ᵀ = M₂) ↦ (gaussRows_int_tr_mul_tr hX_test hS h₁ h₂).1; have g3 := fun {M₁ M₂}
    (h₂ : M₂ᵀ = M₂) ↦ (gaussRows_int_tr_mul (M₁ := M₁) hX_test hS h₂).1; unfold
    integrityMetricConditionalAB; rw [integral_const_mul]; congr 1; simp_rw [mul_assoc (2 * c ^ 2 *
    σ ^ 2)]; rw [(int_add9 ((int_congr_const_mul (fun ω ↦ (ridgeA_pure_tr X_train (X_test ω)
    hα).2.1) (g2 hGG hGG)).const_mul (c ^ 4)) ((int_congr_const_mul (fun ω ↦ (ridgeA_pure_tr
    X_train (X_test ω) hα).2.2) (g3 hGG)).const_mul (2 * c ^ 4)) ((int_congr_const_mul (fun ω ↦
    (ridgeB_pure_tr X_train (X_test ω) α hp).2.1) (g2 hHH hHH)).const_mul (σ ^ 4))
    ((int_congr_const_mul (fun ω ↦ (ridgeB_pure_tr X_train (X_test ω) α hp).2.2) (g3
    hHH)).const_mul (2 * σ ^ 4)) (integrable_const (2 * σ ^ 4 * (q : ℝ))) ((int_congr_const_mul
    (fun ω ↦ (ridgeAB_mixed_tr X_train (X_test ω) hα hp).2) (g2 hGG hHH)).const_mul (2 * c ^ 2 * σ
    ^ 2)) ((int_congr_const_mul (fun ω ↦ (ridgeAB_mixed_tr X_train (X_test ω) hα hp).1) (g3
    hHH)).const_mul (4 * c ^ 2 * σ ^ 2)) ((int_congr_const_mul (fun ω ↦ (ridgeA_pure_tr X_train
    (X_test ω) hα).1) (g1 hGG)).const_mul (4 * c ^ 2 * σ ^ 2)) ((int_congr_const_mul (fun ω ↦
    (ridgeB_pure_tr X_train (X_test ω) α hp).1) (g1 hHH)).const_mul (4 * σ ^ 4))).2,
    integral_const_mul (c ^ 4), integral_const_mul (2 * c ^ 4), integral_const_mul (σ ^ 4),
    integral_const_mul (2 * σ ^ 4), integral_const (2 * σ ^ 4 * (q : ℝ)), integral_const_mul (2 * c
    ^ 2 * σ ^ 2), integral_const_mul (4 * c ^ 2 * σ ^ 2), integral_const_mul (4 * c ^ 2 * σ ^ 2),
    integral_const_mul (4 * σ ^ 4), probReal_univ, smul_eq_mul, one_mul,
    expect_sq_trace_ridgeA_transpose_mul_ridgeA X_train hX_test hS hα,
    expect_trace_sq_ridgeA_transpose_mul_ridgeA X_train hX_test hS hα,
    expect_sq_trace_ridgeB_transpose_mul_ridgeB X_train hX_test hS α hp,
    expect_trace_sq_ridgeB_transpose_mul_ridgeB X_train hX_test hS α hp,
    expect_trace_ridgeA_mul_trace_ridgeB X_train hX_test hS hα hp,
    expect_trace_ridgeB_transpose_mul_ridgeA_mul_transpose_mul_ridgeB X_train hX_test hS hα hp,
    expect_trace_ridgeA_transpose_mul_ridgeA X_train hX_test hS hα,
    expect_trace_ridgeB_transpose_mul_ridgeB X_train hX_test hS α hp]
/-- Full expected Integrity Metric (Eq. 13, `sn-article.tex` line 251). -/
def integrityMetric {n : ℕ} (p q : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (α c σ : ℝ) : ℝ :=
    ∫ X_train, (∫ X_test, (∫ z, integrityMetricLoss X_train X_test α σ z.1.ofLp z.2.1.ofLp
    z.2.2.ofLp ∂paramNoiseMeasure n p q c) ∂gaussianMatrixMeasure q S) ∂gaussianMatrixMeasure p S
/-- Reduction of the full expected Integrity Metric (Eq. 13) to expectation over `X_train`. -/
theorem integrityMetric_eq_expect_integrityMetricConditionalTrain {n : ℕ} (p q : ℕ) {S : Matrix
    (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : q ≠ 0) (c σ : ℝ)
    : integrityMetric p q S α c σ = ∫ X_train, integrityMetricConditionalTrain q S X_train α c σ
    ∂gaussianMatrixMeasure p S := by
  rw [integrityMetric]; refine integral_congr_ae (Filter.Eventually.of_forall fun X_train ↦ ?_);
    simp_rw [expect_integrityMetricLoss_eq_integrityMetricConditionalAB hq X_train _ α c σ]; exact
    expect_integrityMetricConditionalAB_eq_integrityMetricConditionalTrain X_train
    (hasGaussianRows_id_gaussianMatrixMeasure q S) hS hα hp c σ
end Papers.arxiv_2504_19231
end
