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

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2506_06256.Defs

/-!
# The Optimal Quadratic Estimator (QMMSE)

This module formalizes Section II of `arXiv:2506.06256v1`, deriving the optimal quadratic minimum
mean square error (QMMSE) estimator from the orthogonality principle, the three normal equations
for the bias vector `A*` and linear/quadratic gain matrices `B*` and `C*`, the coupled block-matrix
system in the augmented measurement space `m ⊕ (m × m)`, and the closed-form optimal quadratic
estimator. Probabilistic error covariance, MMSE optimality, and the `m ≥ 2` singularity analysis
and sharp repairs live in `Papers.arxiv_2506_06256.EstimatorOptimality`.

## Main declarations

* `Papers.arxiv_2506_06256.linearEstimator`: Affine/linear estimator family
  `g_L(y) = A + E[x] + B (y - E[y])`.
* `Papers.arxiv_2506_06256.quadraticEstimator`: Quadratic estimator family
  `g_Q(y) = A + E[x] + B δy + C δy^[2]`.
* `Papers.arxiv_2506_06256.quadError`: Estimation error residual
  `δx - A* - B* δy - C* δy^[2]`.
* `Papers.arxiv_2506_06256.expectVec_quadError`,
  `Papers.arxiv_2506_06256.expectVec_quadError_eq_zero_iff`,
  `Papers.arxiv_2506_06256.expectVec_quadraticEstimator_of_optimal_bias`: First normal equation
  `A* = -C* v(P_{yy})` and unbiasedness of the quadratic estimator.
* `Papers.arxiv_2506_06256.expectMat_quadError_devVec`,
  `Papers.arxiv_2506_06256.expectMat_quadError_devVec_eq_zero_iff`: Second normal equation
  `P_{xy} - B* P_{yy} - C* P_{y^[2]y} = 0`.
* `Papers.arxiv_2506_06256.expectMat_quadError_devVecSq`,
  `Papers.arxiv_2506_06256.expectMat_quadError_devVecSq_eq_zero_iff`: Third normal equation
  `P_{xy^[2]} - B* P_{yy^[2]} + C* (v(P_{yy}) v(P_{yy})^T - P_{y^[2]y^[2]}) = 0`.
* `Papers.arxiv_2506_06256.orthogonality_principle_iff`: Equivalence between the orthogonality
  condition `E[(x - g*_Q(y)) g_Q(y)^T] = 0` for all candidate estimators `g_Q` and the three normal
  equations.
* `Papers.arxiv_2506_06256.augGain`, `Papers.arxiv_2506_06256.augCovXY`,
  `Papers.arxiv_2506_06256.augCovYY`, `Papers.arxiv_2506_06256.augInnovation`: Augmented gain
  `K = [B*  C*]`, cross-covariance `P_{x Y}`, auto-covariance `P_{Y Y}`, and augmented innovation
  vector `[δy; δy^[2] - v(P_{yy})]`.
* `Papers.arxiv_2506_06256.augGain_mul_augCovYY_eq_augCovXY_iff`,
  `Papers.arxiv_2506_06256.augGain_eq_augCovXY_mul_inv_iff`: Coupled block system and explicit
  optimal gain `K = P_{x Y} P_{Y Y}⁻¹`.
* `Papers.arxiv_2506_06256.optimalQuadraticEstimator`,
  `Papers.arxiv_2506_06256.quadraticEstimator_eq_optimalQuadraticEstimator`: Closed-form optimal
  quadratic estimator `g*_Q(y) = E[x] + P_{x Y} P_{Y Y}⁻¹ [δy; δy^[2] - v(P_{yy})]`.

## Source correspondence

* `main.tex:121-135` (`\label{eq:linest}`, Eqs. (1)-(4)): `linearEstimator`, `quadraticEstimator`,
  `quadError`, `sub_quadraticEstimator_eq_quadError`.
* `main.tex:137-165` (`\label{eq:ortho}`,
  Eqs. (5)-(11)): `expectVec_quadError`, `expectVec_quadError_eq_zero_iff`,
  `expectMat_quadError_devVec`, `expectMat_quadError_devVecSq`, `orthogonality_principle_iff`.
* `main.tex:179-207` (`\label{eq:4}`, Eqs. (19)-(23)): `augGain`, `augCovXY`, `augCovYY`,
  `augInnovation`, `augGain_mul_augCovYY_eq_augCovXY_iff`, `augGain_eq_augCovXY_mul_inv_iff`,
  `optimalQuadraticEstimator`, `quadraticEstimator_eq_optimalQuadraticEstimator`.
-/

public section

namespace Papers.arxiv_2506_06256

open Filter Matrix MeasureTheory

variable {Ω k l m n p : Type*}

/-! ### Linear and Quadratic Estimator Families -/

/-- The affine/linear estimator family `g_L(y) = A + E[x] + B (y - E[y])` parameterized by a bias
vector `A : n → ℝ` and a linear gain matrix `B : Matrix n m ℝ`. -/
def linearEstimator [Fintype m] (A : n → ℝ) (meanX : n → ℝ) (B : Matrix n m ℝ)
    (meanY : m → ℝ) (y : m → ℝ) : n → ℝ :=
  A + meanX + B *ᵥ (y - meanY)

theorem linearEstimator_def [Fintype m] (A : n → ℝ) (meanX : n → ℝ) (B : Matrix n m ℝ)
    (meanY : m → ℝ) (y : m → ℝ) :
    linearEstimator A meanX B meanY y = A + meanX + B *ᵥ (y - meanY) := by
  rfl

@[simp]
theorem linearEstimator_apply [Fintype m] (A : n → ℝ) (meanX : n → ℝ) (B : Matrix n m ℝ)
    (meanY : m → ℝ) (y : m → ℝ) (i : n) :
    linearEstimator A meanX B meanY y i = A i + meanX i + (B *ᵥ (y - meanY)) i := by
  rfl

/-- The quadratic estimator family `g_Q(y) = A + E[x] + B δy + C δy^[2]` parameterized by a bias
vector `A : n → ℝ`, a linear gain matrix `B : Matrix n m ℝ`, and a quadratic gain matrix
`C : Matrix n (m × m) ℝ` acting on the Kronecker square `δy^[2] = (y - E[y]) ⊗ (y - E[y])`. -/
def quadraticEstimator [Fintype m] (A : n → ℝ) (meanX : n → ℝ) (B : Matrix n m ℝ)
    (C : Matrix n (m × m) ℝ) (meanY : m → ℝ) (y : m → ℝ) : n → ℝ :=
  A + meanX + B *ᵥ (y - meanY) + C *ᵥ vecSq (y - meanY)

theorem quadraticEstimator_def [Fintype m] (A : n → ℝ) (meanX : n → ℝ) (B : Matrix n m ℝ)
    (C : Matrix n (m × m) ℝ) (meanY : m → ℝ) (y : m → ℝ) :
    quadraticEstimator A meanX B C meanY y =
      A + meanX + B *ᵥ (y - meanY) + C *ᵥ vecSq (y - meanY) := by
  rfl

@[simp]
theorem quadraticEstimator_apply [Fintype m] (A : n → ℝ) (meanX : n → ℝ) (B : Matrix n m ℝ)
    (C : Matrix n (m × m) ℝ) (meanY : m → ℝ) (y : m → ℝ) (i : n) :
    quadraticEstimator A meanX B C meanY y i =
      A i + meanX i + (B *ᵥ (y - meanY)) i + (C *ᵥ vecSq (y - meanY)) i := by
  rfl

/-- A quadratic estimator with zero quadratic gain `C = 0` reduces to the linear estimator
`g_L(y)`. -/
@[simp]
theorem quadraticEstimator_zero_quad [Fintype m] (A : n → ℝ) (meanX : n → ℝ)
    (B : Matrix n m ℝ) (meanY : m → ℝ) (y : m → ℝ) :
    quadraticEstimator A meanX B 0 meanY y = linearEstimator A meanX B meanY y := by
  ext i
  simp

/-- The estimation error residual `δx - A* - B* δy - C* δy^[2]` of a quadratic estimator with
parameters `(A*, B*, C*)`. -/
noncomputable def quadError {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) (Astar : n → ℝ) (Bstar : Matrix n m ℝ)
    (Cstar : Matrix n (m × m) ℝ) (ω : Ω) : n → ℝ :=
  devVec μ X ω - Astar - Bstar *ᵥ devVec μ Y ω - Cstar *ᵥ devVecSq μ Y ω

theorem quadError_def {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) (Astar : n → ℝ) (Bstar : Matrix n m ℝ)
    (Cstar : Matrix n (m × m) ℝ) (ω : Ω) :
    quadError μ X Y Astar Bstar Cstar ω =
      devVec μ X ω - Astar - Bstar *ᵥ devVec μ Y ω - Cstar *ᵥ devVecSq μ Y ω := by
  rfl

@[simp]
theorem quadError_apply {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) (Astar : n → ℝ) (Bstar : Matrix n m ℝ)
    (Cstar : Matrix n (m × m) ℝ) (ω : Ω) (i : n) :
    quadError μ X Y Astar Bstar Cstar ω i =
      devVec μ X ω i - Astar i - (Bstar *ᵥ devVec μ Y ω) i -
        (Cstar *ᵥ devVecSq μ Y ω) i := by
  rfl

/-- Pointwise decomposition of the estimation error `x - g*_Q(y)` into the centered deviation
residual `δx - A* - B* δy - C* δy^[2]`. -/
theorem sub_quadraticEstimator_eq_quadError {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) (Astar : n → ℝ) (Bstar : Matrix n m ℝ)
    (Cstar : Matrix n (m × m) ℝ) (ω : Ω) :
    X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω) =
      quadError μ X Y Astar Bstar Cstar ω := by
  ext i
  simp only [Pi.sub_apply, quadraticEstimator_apply, quadError_apply, devVec_def, devVecSq_def]
  ring

/-- Explicit deviation-vector form of the estimation error `x - g*_Q(y)`. -/
theorem sub_quadraticEstimator_eq_devVec {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) (Astar : n → ℝ) (Bstar : Matrix n m ℝ)
    (Cstar : Matrix n (m × m) ℝ) (ω : Ω) :
    X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω) =
      devVec μ X ω - Astar - Bstar *ᵥ devVec μ Y ω - Cstar *ᵥ devVecSq μ Y ω :=
  sub_quadraticEstimator_eq_quadError μ X Y Astar Bstar Cstar ω

/-! ### Private Algebraic and Bochner-Integral Helpers -/

private theorem integrable_devVec {_ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → (l → ℝ)} (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ) (i : l) :
    Integrable (fun ω ↦ devVec μ X ω i) μ := by
  simp only [devVec_apply]
  exact (hX i).sub (integrable_const _)

private theorem integrable_mulVec {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype m]
    (M : Matrix l m ℝ) {Z : Ω → (m → ℝ)} (hZ : ∀ j, Integrable (fun ω ↦ Z ω j) μ) (i : l) :
    Integrable (fun ω ↦ (M *ᵥ Z ω) i) μ := by
  simp only [mulVec, dotProduct]
  exact integrable_finsetSum _ fun j _ ↦ (hZ j).const_mul (M i j)

private theorem vecMulVec_mulVec_left [Fintype k] (M : Matrix n k ℝ) (w : k → ℝ) (v : p → ℝ) :
    Matrix.vecMulVec (M *ᵥ w) v = M * Matrix.vecMulVec w v := by
  ext i j
  simp [Matrix.vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private theorem vecMulVec_mulVec_right [Fintype k] (u : n → ℝ) (M : Matrix p k ℝ) (w : k → ℝ) :
    Matrix.vecMulVec u (M *ᵥ w) = Matrix.vecMulVec u w * Mᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private theorem vecMulVec_sub_left (u₁ u₂ : n → ℝ) (v : p → ℝ) :
    Matrix.vecMulVec (u₁ - u₂) v = Matrix.vecMulVec u₁ v - Matrix.vecMulVec u₂ v := by
  ext i j
  simp [Matrix.vecMulVec_apply, sub_mul]

private theorem vecMulVec_add_right (u : n → ℝ) (v₁ v₂ : p → ℝ) :
    Matrix.vecMulVec u (v₁ + v₂) = Matrix.vecMulVec u v₁ + Matrix.vecMulVec u v₂ := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_add]

private theorem vecMulVec_quadError {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype m]
    (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ)) (Astar : n → ℝ) (Bstar : Matrix n m ℝ)
    (Cstar : Matrix n (m × m) ℝ) (ω : Ω) (z : p → ℝ) :
    Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) z =
      Matrix.vecMulVec (devVec μ X ω) z -
        Matrix.vecMulVec Astar z -
        Bstar * Matrix.vecMulVec (devVec μ Y ω) z -
        Cstar * Matrix.vecMulVec (devVecSq μ Y ω) z := by
  rw [quadError_def, vecMulVec_sub_left, vecMulVec_sub_left, vecMulVec_sub_left,
    vecMulVec_mulVec_left, vecMulVec_mulVec_left]


private theorem integrable_matrix_mul_left {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype k]
    (A : Matrix l k ℝ) {M : Ω → Matrix k p ℝ}
    (hM : ∀ r j, Integrable (fun ω ↦ M ω r j) μ) (i : l) (j : p) :
    Integrable (fun ω ↦ (A * M ω) i j) μ := by
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun r _ ↦ (hM r j).const_mul (A i r)

private theorem integrable_matrix_mul_right {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype k]
    {M : Ω → Matrix l k ℝ} (B : Matrix k p ℝ)
    (hM : ∀ i r, Integrable (fun ω ↦ M ω i r) μ) (i : l) (j : p) :
    Integrable (fun ω ↦ (M ω * B) i j) μ := by
  simp only [Matrix.mul_apply]
  exact integrable_finsetSum _ fun r _ ↦ (hM i r).mul_const (B r j)

/-! ### Orthogonality Principle and the Three Normal Equations -/

/-- Expected value of the quadratic estimation residual:
`E[δx - A* - B* δy - C* δy^[2]] = -A* - C* v(P_{yy})`. -/
theorem expectVec_quadError {_ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ)
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ)
    (hY2 : ∀ jk, Integrable (fun ω ↦ devVecSq μ Y ω jk) μ) :
    expectVec μ (quadError μ X Y Astar Bstar Cstar) =
      -Astar - Cstar *ᵥ Matrix.vec (covYY μ Y) := by
  have hdevX : ∀ i, Integrable (fun ω ↦ devVec μ X ω i) μ := integrable_devVec hX
  have hdevY : ∀ j, Integrable (fun ω ↦ devVec μ Y ω j) μ := integrable_devVec hY
  have hB : ∀ i, Integrable (fun ω ↦ (Bstar *ᵥ devVec μ Y ω) i) μ :=
    integrable_mulVec Bstar hdevY
  have hC : ∀ i, Integrable (fun ω ↦ (Cstar *ᵥ devVecSq μ Y ω) i) μ :=
    integrable_mulVec Cstar hY2
  have hEX : expectVec μ (devVec μ X) = 0 := expectVec_devVec μ hX
  have hEY : expectVec μ (devVec μ Y) = 0 := expectVec_devVec μ hY
  have hEB : expectVec μ (fun ω ↦ Bstar *ᵥ devVec μ Y ω) = 0 := by
    rw [← mulVec_expectVec μ Bstar hdevY, hEY, mulVec_zero]
  have hEC : expectVec μ (fun ω ↦ Cstar *ᵥ devVecSq μ Y ω) =
      Cstar *ᵥ Matrix.vec (covYY μ Y) := by
    rw [← mulVec_expectVec μ Cstar hY2, expectVec_devVecSq_eq_vec_covYY]
  ext i
  simp only [expectVec_apply, quadError_apply, Pi.sub_apply, Pi.neg_apply]
  have h1 : Integrable (fun ω ↦ devVec μ X ω i - Astar i) μ :=
    (hdevX i).sub (integrable_const _)
  have h2 : Integrable (fun ω ↦ devVec μ X ω i - Astar i - (Bstar *ᵥ devVec μ Y ω) i) μ :=
    h1.sub (hB i)
  rw [integral_sub h2 (hC i), integral_sub h1 (hB i), integral_sub (hdevX i) (integrable_const _)]
  have hEXi : ∫ ω, devVec μ X ω i ∂μ = 0 := by
    simpa only [expectVec_apply, Pi.zero_apply] using congr_fun hEX i
  have hEBi : ∫ ω, (Bstar *ᵥ devVec μ Y ω) i ∂μ = 0 := by
    simpa only [expectVec_apply, Pi.zero_apply] using congr_fun hEB i
  have hECi : ∫ ω, (Cstar *ᵥ devVecSq μ Y ω) i ∂μ = (Cstar *ᵥ Matrix.vec (covYY μ Y)) i := by
    simpa only [expectVec_apply] using congr_fun hEC i
  rw [hEXi, hEBi, hECi]
  simp

/-- The first normal equation: the quadratic estimation error has zero mean if and only if the
bias vector satisfies `A* = -C* v(P_{yy})`. -/
theorem expectVec_quadError_eq_zero_iff {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ)
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ)
    (hY2 : ∀ jk, Integrable (fun ω ↦ devVecSq μ Y ω jk) μ) :
    expectVec μ (quadError μ X Y Astar Bstar Cstar) = 0 ↔
      Astar = -(Cstar *ᵥ Matrix.vec (covYY μ Y)) := by
  rw [expectVec_quadError μ Astar Bstar Cstar hX hY hY2]
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  · intro h
    subst h
    ext i
    simp

/-- Expected value of the quadratic estimator `g_Q(Y)` under a probability measure `μ`. -/
theorem expectVec_quadraticEstimator {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] (X : Ω → (n → ℝ)) {Y : Ω → (m → ℝ)}
    (A : n → ℝ) (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ)
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ)
    (hY2 : ∀ jk, Integrable (fun ω ↦ devVecSq μ Y ω jk) μ) :
    expectVec μ (fun ω ↦
        quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω)) =
      A + expectVec μ X + C *ᵥ Matrix.vec (covYY μ Y) := by
  have hdevY : ∀ j, Integrable (fun ω ↦ devVec μ Y ω j) μ := integrable_devVec hY
  have hB : ∀ i, Integrable (fun ω ↦ (B *ᵥ devVec μ Y ω) i) μ :=
    integrable_mulVec B hdevY
  have hC : ∀ i, Integrable (fun ω ↦ (C *ᵥ devVecSq μ Y ω) i) μ :=
    integrable_mulVec C hY2
  have hEY : expectVec μ (devVec μ Y) = 0 := expectVec_devVec μ hY
  have hEB : expectVec μ (fun ω ↦ B *ᵥ devVec μ Y ω) = 0 := by
    rw [← mulVec_expectVec μ B hdevY, hEY, mulVec_zero]
  have hEC : expectVec μ (fun ω ↦ C *ᵥ devVecSq μ Y ω) =
      C *ᵥ Matrix.vec (covYY μ Y) := by
    rw [← mulVec_expectVec μ C hY2, expectVec_devVecSq_eq_vec_covYY]
  ext i
  rw [expectVec_apply]
  simp only [quadraticEstimator_apply, ← devVec_def, ← devVecSq_def, Pi.add_apply]
  have h1 : Integrable (fun _ : Ω ↦ A i + expectVec μ X i) μ := integrable_const _
  have h2 : Integrable (fun ω ↦ A i + expectVec μ X i + (B *ᵥ devVec μ Y ω) i) μ :=
    h1.add (hB i)
  rw [integral_add h2 (hC i), integral_add h1 (hB i)]
  have hEBi : ∫ ω, (B *ᵥ devVec μ Y ω) i ∂μ = 0 := by
    simpa only [expectVec_apply, Pi.zero_apply] using congr_fun hEB i
  have hECi : ∫ ω, (C *ᵥ devVecSq μ Y ω) i ∂μ = (C *ᵥ Matrix.vec (covYY μ Y)) i := by
    simpa only [expectVec_apply] using congr_fun hEC i
  rw [hEBi, hECi]
  simp

/-- Unbiasedness of the optimal quadratic estimator: when `A* = -C* v(P_{yy})`, the expected value
of `g*_Q(Y)` equals `E[X]`. -/
theorem expectVec_quadraticEstimator_of_optimal_bias {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] (X : Ω → (n → ℝ)) {Y : Ω → (m → ℝ)}
    {Astar : n → ℝ} (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hA : Astar = -(Cstar *ᵥ Matrix.vec (covYY μ Y)))
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ)
    (hY2 : ∀ jk, Integrable (fun ω ↦ devVecSq μ Y ω jk) μ) :
    expectVec μ (fun ω ↦
        quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω)) =
      expectVec μ X := by
  rw [expectVec_quadraticEstimator μ X Astar Bstar Cstar hY hY2, hA]
  ext i
  simp

/-- Cross-covariance of the quadratic estimation error with the linear measurement residual `δy`:
`E[(δx - A* - B* δy - C* δy^[2]) δy^T] = P_{xy} - B* P_{yy} - C* P_{y^[2]y}`. -/
theorem expectMat_quadError_devVec {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ)
    (hXY : ∀ i j, Integrable (fun ω ↦ devVec μ X ω i * devVec μ Y ω j) μ)
    (hYY : ∀ j₁ j₂, Integrable (fun ω ↦ devVec μ Y ω j₁ * devVec μ Y ω j₂) μ)
    (hY2Y : ∀ jk j, Integrable (fun ω ↦ devVecSq μ Y ω jk * devVec μ Y ω j) μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω)) =
      covXY μ X Y - Bstar * covYY μ Y - Cstar * covY2Y μ Y := by
  have hdevY : ∀ j, Integrable (fun ω ↦ devVec μ Y ω j) μ := integrable_devVec hY
  have hXY' : ∀ i j,
      Integrable (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (devVec μ Y ω) i j) μ := hXY
  have hYY' : ∀ j₁ j₂,
      Integrable (fun ω ↦ Matrix.vecMulVec (devVec μ Y ω) (devVec μ Y ω) j₁ j₂) μ := hYY
  have hY2Y' : ∀ jk j,
      Integrable (fun ω ↦ Matrix.vecMulVec (devVecSq μ Y ω) (devVec μ Y ω) jk j) μ := hY2Y
  have hAY : ∀ i j, Integrable (fun ω ↦ Matrix.vecMulVec Astar (devVec μ Y ω) i j) μ :=
    fun i j ↦ (hdevY j).const_mul (Astar i)
  have hBYY : ∀ i j,
      Integrable (fun ω ↦ (Bstar * Matrix.vecMulVec (devVec μ Y ω) (devVec μ Y ω)) i j) μ :=
    integrable_matrix_mul_left Bstar hYY'
  have hCY2Y : ∀ i j,
      Integrable (fun ω ↦ (Cstar * Matrix.vecMulVec (devVecSq μ Y ω) (devVec μ Y ω)) i j) μ :=
    integrable_matrix_mul_left Cstar hY2Y'
  have h1 : ∀ i j,
      Integrable (fun ω ↦ (Matrix.vecMulVec (devVec μ X ω) (devVec μ Y ω) -
        Matrix.vecMulVec Astar (devVec μ Y ω)) i j) μ :=
    fun i j ↦ (hXY' i j).sub (hAY i j)
  have h2 : ∀ i j,
      Integrable (fun ω ↦ (Matrix.vecMulVec (devVec μ X ω) (devVec μ Y ω) -
        Matrix.vecMulVec Astar (devVec μ Y ω) -
        Bstar * Matrix.vecMulVec (devVec μ Y ω) (devVec μ Y ω)) i j) μ :=
    fun i j ↦ (h1 i j).sub (hBYY i j)
  simp_rw [vecMulVec_quadError]
  rw [expectMat_sub μ h2 hCY2Y, expectMat_sub μ h1 hBYY, expectMat_sub μ hXY' hAY,
    expectMat_vecMulVec_const_left, expectVec_devVec μ hY,
    ← mul_expectMat μ Bstar hYY', ← mul_expectMat μ Cstar hY2Y']
  have hA0 : Matrix.vecMulVec Astar (0 : m → ℝ) = 0 := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  rw [hA0, sub_zero, ← covXY_def, ← covYY_def, ← covY2Y_def]

/-- The second normal equation: the estimation error is orthogonal to `δy` if and only if
`P_{xy} - B* P_{yy} - C* P_{y^[2]y} = 0`. -/
theorem expectMat_quadError_devVec_eq_zero_iff {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ)
    (hXY : ∀ i j, Integrable (fun ω ↦ devVec μ X ω i * devVec μ Y ω j) μ)
    (hYY : ∀ j₁ j₂, Integrable (fun ω ↦ devVec μ Y ω j₁ * devVec μ Y ω j₂) μ)
    (hY2Y : ∀ jk j, Integrable (fun ω ↦ devVecSq μ Y ω jk * devVec μ Y ω j) μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω)) = 0 ↔
      covXY μ X Y - Bstar * covYY μ Y - Cstar * covY2Y μ Y = 0 := by
  rw [expectMat_quadError_devVec μ Astar Bstar Cstar hY hXY hYY hY2Y]

/-- General cross-covariance of the quadratic estimation error with the squared measurement
residual `δy^[2]` for arbitrary bias `A*`:
`E[(δx - A* - B* δy - C* δy^[2]) (δy^[2])^T] =`
`P_{xy^[2]} - A* v(P_{yy})^T - B* P_{yy^[2]} - C* P_{y^[2]y^[2]}`. -/
theorem expectMat_quadError_devVecSq_general {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hY2 : ∀ jk, Integrable (fun ω ↦ devVecSq μ Y ω jk) μ)
    (hXY2 : ∀ i jk, Integrable (fun ω ↦ devVec μ X ω i * devVecSq μ Y ω jk) μ)
    (hYY2 : ∀ j jk, Integrable (fun ω ↦ devVec μ Y ω j * devVecSq μ Y ω jk) μ)
    (hY2Y2 : ∀ jk₁ jk₂, Integrable (fun ω ↦ devVecSq μ Y ω jk₁ * devVecSq μ Y ω jk₂) μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) =
      covXY2 μ X Y -
        Matrix.vecMulVec Astar (Matrix.vec (covYY μ Y)) -
        Bstar * covYY2 μ Y -
        Cstar * covY2Y2 μ Y := by
  have hXY2' : ∀ i jk,
      Integrable (fun ω ↦ Matrix.vecMulVec (devVec μ X ω) (devVecSq μ Y ω) i jk) μ := hXY2
  have hYY2' : ∀ j jk,
      Integrable (fun ω ↦ Matrix.vecMulVec (devVec μ Y ω) (devVecSq μ Y ω) j jk) μ := hYY2
  have hY2Y2' : ∀ jk₁ jk₂,
      Integrable (fun ω ↦ Matrix.vecMulVec (devVecSq μ Y ω) (devVecSq μ Y ω) jk₁ jk₂) μ := hY2Y2
  have hAY2 : ∀ i jk, Integrable (fun ω ↦ Matrix.vecMulVec Astar (devVecSq μ Y ω) i jk) μ :=
    fun i jk ↦ (hY2 jk).const_mul (Astar i)
  have hBYY2 : ∀ i jk,
      Integrable (fun ω ↦ (Bstar * Matrix.vecMulVec (devVec μ Y ω) (devVecSq μ Y ω)) i jk) μ :=
    integrable_matrix_mul_left Bstar hYY2'
  have hCY2Y2 : ∀ i jk,
      Integrable (fun ω ↦ (Cstar * Matrix.vecMulVec (devVecSq μ Y ω) (devVecSq μ Y ω)) i jk) μ :=
    integrable_matrix_mul_left Cstar hY2Y2'
  have h1 : ∀ i jk,
      Integrable (fun ω ↦ (Matrix.vecMulVec (devVec μ X ω) (devVecSq μ Y ω) -
        Matrix.vecMulVec Astar (devVecSq μ Y ω)) i jk) μ :=
    fun i jk ↦ (hXY2' i jk).sub (hAY2 i jk)
  have h2 : ∀ i jk,
      Integrable (fun ω ↦ (Matrix.vecMulVec (devVec μ X ω) (devVecSq μ Y ω) -
        Matrix.vecMulVec Astar (devVecSq μ Y ω) -
        Bstar * Matrix.vecMulVec (devVec μ Y ω) (devVecSq μ Y ω)) i jk) μ :=
    fun i jk ↦ (h1 i jk).sub (hBYY2 i jk)
  simp_rw [vecMulVec_quadError]
  rw [expectMat_sub μ h2 hCY2Y2, expectMat_sub μ h1 hBYY2, expectMat_sub μ hXY2' hAY2,
    expectMat_vecMulVec_const_left, expectVec_devVecSq_eq_vec_covYY,
    ← mul_expectMat μ Bstar hYY2', ← mul_expectMat μ Cstar hY2Y2',
    ← covXY2_def, ← covYY2_def, ← covY2Y2_def]

/-- Cross-covariance of the quadratic estimation error with `δy^[2]` after substituting the optimal
bias `A* = -C* v(P_{yy})`:
`E[(δx - A* - B* δy - C* δy^[2]) (δy^[2])^T] =`
`P_{xy^[2]} - B* P_{yy^[2]} + C* (v(P_{yy}) v(P_{yy})^T - P_{y^[2]y^[2]})`. -/
theorem expectMat_quadError_devVecSq {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    {Astar : n → ℝ} (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hA : Astar = -(Cstar *ᵥ Matrix.vec (covYY μ Y)))
    (hY2 : ∀ jk, Integrable (fun ω ↦ devVecSq μ Y ω jk) μ)
    (hXY2 : ∀ i jk, Integrable (fun ω ↦ devVec μ X ω i * devVecSq μ Y ω jk) μ)
    (hYY2 : ∀ j jk, Integrable (fun ω ↦ devVec μ Y ω j * devVecSq μ Y ω jk) μ)
    (hY2Y2 : ∀ jk₁ jk₂, Integrable (fun ω ↦ devVecSq μ Y ω jk₁ * devVecSq μ Y ω jk₂) μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) =
      covXY2 μ X Y - Bstar * covYY2 μ Y +
        Cstar * (Matrix.vecMulVec (Matrix.vec (covYY μ Y)) (Matrix.vec (covYY μ Y)) -
          covY2Y2 μ Y) := by
  rw [expectMat_quadError_devVecSq_general μ Astar Bstar Cstar hY2 hXY2 hYY2 hY2Y2, hA]
  have hneg : Matrix.vecMulVec (-(Cstar *ᵥ Matrix.vec (covYY μ Y))) (Matrix.vec (covYY μ Y)) =
      -(Cstar * Matrix.vecMulVec (Matrix.vec (covYY μ Y)) (Matrix.vec (covYY μ Y))) := by
    rw [← vecMulVec_mulVec_left]
    ext i jk
    simp [Matrix.vecMulVec_apply]
  rw [hneg, Matrix.mul_sub]
  ext i jk
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
  ring

/-- The third normal equation: when `A* = -C* v(P_{yy})`, the estimation error is orthogonal to
`δy^[2]` if and only if
`P_{xy^[2]} - B* P_{yy^[2]} + C* (v(P_{yy}) v(P_{yy})^T - P_{y^[2]y^[2]}) = 0`. -/
theorem expectMat_quadError_devVecSq_eq_zero_iff {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    {Astar : n → ℝ} (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hA : Astar = -(Cstar *ᵥ Matrix.vec (covYY μ Y)))
    (hY2 : ∀ jk, Integrable (fun ω ↦ devVecSq μ Y ω jk) μ)
    (hXY2 : ∀ i jk, Integrable (fun ω ↦ devVec μ X ω i * devVecSq μ Y ω jk) μ)
    (hYY2 : ∀ j jk, Integrable (fun ω ↦ devVec μ Y ω j * devVecSq μ Y ω jk) μ)
    (hY2Y2 : ∀ jk₁ jk₂, Integrable (fun ω ↦ devVecSq μ Y ω jk₁ * devVecSq μ Y ω jk₂) μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) = 0 ↔
      covXY2 μ X Y - Bstar * covYY2 μ Y +
        Cstar * (Matrix.vecMulVec (Matrix.vec (covYY μ Y)) (Matrix.vec (covYY μ Y)) -
          covY2Y2 μ Y) = 0 := by
  rw [expectMat_quadError_devVecSq μ Bstar Cstar hA hY2 hXY2 hYY2 hY2Y2]

/-- Bilinear expansion of the orthogonality inner product `E[(x - g*_Q(y)) g_Q(y)^T]` for any test
quadratic estimator `g_Q` with parameters `(A, B, C)`. -/
theorem expectMat_quadError_quadraticEstimator {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (A : n → ℝ) (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ)
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ)
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ)
    (hXY : ∀ i j, Integrable (fun ω ↦ devVec μ X ω i * devVec μ Y ω j) μ)
    (hYY : ∀ j₁ j₂, Integrable (fun ω ↦ devVec μ Y ω j₁ * devVec μ Y ω j₂) μ)
    (hY2Y : ∀ jk j, Integrable (fun ω ↦ devVecSq μ Y ω jk * devVec μ Y ω j) μ)
    (hXY2 : ∀ i jk, Integrable (fun ω ↦ devVec μ X ω i * devVecSq μ Y ω jk) μ)
    (hYY2 : ∀ j jk, Integrable (fun ω ↦ devVec μ Y ω j * devVecSq μ Y ω jk) μ)
    (hY2Y2 : ∀ jk₁ jk₂, Integrable (fun ω ↦ devVecSq μ Y ω jk₁ * devVecSq μ Y ω jk₂) μ) :
    expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω)
          (quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))) =
      Matrix.vecMulVec (expectVec μ (quadError μ X Y Astar Bstar Cstar)) (A + expectVec μ X) +
        expectMat μ (fun ω ↦
          Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω)) * Bᵀ +
        expectMat μ (fun ω ↦
          Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) * Cᵀ := by
  have hdevX : ∀ i, Integrable (fun ω ↦ devVec μ X ω i) μ := integrable_devVec hX
  have hdevY : ∀ j, Integrable (fun ω ↦ devVec μ Y ω j) μ := integrable_devVec hY
  have hY2 : ∀ jk, Integrable (fun ω ↦ devVecSq μ Y ω jk) μ := fun ⟨j₁, j₂⟩ ↦ by
    simpa only [devVecSq_apply] using hYY j₁ j₂
  have hErr : ∀ i, Integrable (fun ω ↦ quadError μ X Y Astar Bstar Cstar ω i) μ := by
    intro i
    exact (((hdevX i).sub (integrable_const _)).sub
      (integrable_mulVec Bstar hdevY i)).sub (integrable_mulVec Cstar hY2 i)
  have hErrY : ∀ i j,
      Integrable (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω) i j) μ := by
    intro i j
    simp_rw [vecMulVec_quadError, Matrix.sub_apply]
    exact (((hXY i j).sub ((hdevY j).const_mul (Astar i))).sub
      (integrable_matrix_mul_left Bstar hYY i j)).sub
      (integrable_matrix_mul_left Cstar hY2Y i j)
  have hErrY2 : ∀ i jk,
      Integrable (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω) i jk) μ := by
    intro i jk
    simp_rw [vecMulVec_quadError, Matrix.sub_apply]
    exact (((hXY2 i jk).sub ((hY2 jk).const_mul (Astar i))).sub
      (integrable_matrix_mul_left Bstar hYY2 i jk)).sub
      (integrable_matrix_mul_left Cstar hY2Y2 i jk)
  have hTerm1 : ∀ i i',
      Integrable (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (A + expectVec μ X) i i') μ :=
    fun i i' ↦ (hErr i).mul_const _
  have hTerm2 : ∀ i i',
      Integrable (fun ω ↦
        (Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω) * Bᵀ) i i') μ :=
    integrable_matrix_mul_right Bᵀ hErrY
  have hTerm12 : ∀ i i',
      Integrable (fun ω ↦
        (Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (A + expectVec μ X) +
          Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω) * Bᵀ) i i') μ :=
    fun i i' ↦ (hTerm1 i i').add (hTerm2 i i')
  have hTerm3 : ∀ i i',
      Integrable (fun ω ↦
        (Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω) * Cᵀ) i i') μ :=
    integrable_matrix_mul_right Cᵀ hErrY2
  have hDecomp : ∀ ω,
      Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω)
        (quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω)) =
      Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (A + expectVec μ X) +
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω) * Bᵀ +
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω) * Cᵀ := by
    intro ω
    rw [quadraticEstimator_def, ← devVec_def, ← devVecSq_def, vecMulVec_add_right,
      vecMulVec_add_right, vecMulVec_mulVec_right, vecMulVec_mulVec_right]
  simp_rw [hDecomp]
  rw [expectMat_add μ hTerm12 hTerm3,
    expectMat_add μ hTerm1 hTerm2,
    expectMat_vecMulVec_const_right,
    expectMat_mul μ Bᵀ hErrY,
    expectMat_mul μ Cᵀ hErrY2]

/-- The orthogonality principle (`E[(x - g*_Q(y)) g_Q(y)^T] = 0` for all quadratic estimators `g_Q`)
holds if and only if `(A*, B*, C*)` satisfies the three normal equations:
`E[e] = 0`, `E[e δy^T] = 0`, and `E[e (δy^[2])^T] = 0`. -/
theorem orthogonality_principle_iff {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype m] {X : Ω → (n → ℝ)} {Y : Ω → (m → ℝ)}
    (Astar : n → ℝ) (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) μ)
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ)
    (hXY : ∀ i j, Integrable (fun ω ↦ devVec μ X ω i * devVec μ Y ω j) μ)
    (hYY : ∀ j₁ j₂, Integrable (fun ω ↦ devVec μ Y ω j₁ * devVec μ Y ω j₂) μ)
    (hY2Y : ∀ jk j, Integrable (fun ω ↦ devVecSq μ Y ω jk * devVec μ Y ω j) μ)
    (hXY2 : ∀ i jk, Integrable (fun ω ↦ devVec μ X ω i * devVecSq μ Y ω jk) μ)
    (hYY2 : ∀ j jk, Integrable (fun ω ↦ devVec μ Y ω j * devVecSq μ Y ω jk) μ)
    (hY2Y2 : ∀ jk₁ jk₂, Integrable (fun ω ↦ devVecSq μ Y ω jk₁ * devVecSq μ Y ω jk₂) μ) :
    (∀ (A : n → ℝ) (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ),
      expectMat μ (fun ω ↦
        Matrix.vecMulVec
          (X ω - quadraticEstimator Astar (expectVec μ X) Bstar Cstar (expectVec μ Y) (Y ω))
          (quadraticEstimator A (expectVec μ X) B C (expectVec μ Y) (Y ω))) = 0) ↔
    expectVec μ (quadError μ X Y Astar Bstar Cstar) = 0 ∧
      expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVec μ Y ω)) = 0 ∧
      expectMat μ (fun ω ↦
        Matrix.vecMulVec (quadError μ X Y Astar Bstar Cstar ω) (devVecSq μ Y ω)) = 0 := by
  simp_rw [sub_quadraticEstimator_eq_quadError,
    expectMat_quadError_quadraticEstimator μ Astar Bstar Cstar _ _ _
      hX hY hXY hYY hY2Y hXY2 hYY2 hY2Y2]
  constructor
  · intro hOrtho
    refine ⟨?_, ?_, ?_⟩
    · ext i
      classical
      have h1 := hOrtho (Pi.single i 1 - expectVec μ X) 0 0
      have hi := congr_fun (congr_fun h1 i) i
      simpa only [Matrix.add_apply, Matrix.zero_apply, Matrix.vecMulVec_apply,
        Matrix.transpose_zero, Matrix.mul_zero, add_zero, Pi.add_apply, sub_add_cancel,
        Pi.single_eq_same, mul_one, Pi.zero_apply] using hi
    · ext i j
      classical
      have h2 := hOrtho (-expectVec μ X) (Matrix.single i j 1) 0
      have hij := congr_fun (congr_fun h2 i) i
      simpa only [Matrix.add_apply, Matrix.zero_apply, Matrix.vecMulVec_apply,
        Matrix.transpose_zero, Matrix.mul_zero, add_zero, zero_add, Pi.add_apply,
        neg_add_cancel, Pi.zero_apply, mul_zero, Matrix.mul_apply, transpose_apply,
        Matrix.single, of_apply, true_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hij
    · ext i jk
      classical
      have h3 := hOrtho (-expectVec μ X) 0 (Matrix.single i jk 1)
      have hijk := congr_fun (congr_fun h3 i) i
      simpa only [Matrix.add_apply, Matrix.zero_apply, Matrix.vecMulVec_apply,
        Matrix.transpose_zero, Matrix.mul_zero, add_zero, zero_add, Pi.add_apply,
        neg_add_cancel, Pi.zero_apply, mul_zero, Matrix.mul_apply, transpose_apply,
        Matrix.single, of_apply, true_and, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hijk
  · rintro ⟨h1, h2, h3⟩ A B C
    rw [h1, h2, h3]
    ext i i'
    simp

/-! ### Augmented Block Matrices, Coupled System, and Optimal Quadratic Estimator -/

/-- The horizontal block matrix `[B  C] : Matrix n (m ⊕ (m × m)) ℝ` combining a linear gain
`B : Matrix n m ℝ` and a quadratic gain `C : Matrix n (m × m) ℝ`. -/
def augGain (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ) :
    Matrix n (m ⊕ (m × m)) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (B i) (C i) j

theorem augGain_def (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ) :
    augGain B C = Matrix.of fun i j ↦ Sum.elim (B i) (C i) j := by
  rfl

@[simp]
theorem augGain_apply_inl (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ) (i : n) (j : m) :
    augGain B C i (Sum.inl j) = B i j := by
  rfl

@[simp]
theorem augGain_apply_inr (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ) (i : n) (jk : m × m) :
    augGain B C i (Sum.inr jk) = C i jk := by
  rfl

/-- Two augmented gain matrices `[B₁  C₁]` and `[B₂  C₂]` are equal if and only if both their
linear and quadratic blocks coincide. -/
theorem augGain_ext_iff {B₁ B₂ : Matrix n m ℝ} {C₁ C₂ : Matrix n (m × m) ℝ} :
    augGain B₁ C₁ = augGain B₂ C₂ ↔ B₁ = B₂ ∧ C₁ = C₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i j
      exact congr_fun (congr_fun h i) (Sum.inl j)
    · ext i jk
      exact congr_fun (congr_fun h i) (Sum.inr jk)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The augmented state-measurement cross-covariance matrix
`P_{x Y} = [P_{xy}  P_{xy^[2]}] : Matrix n (m ⊕ (m × m)) ℝ`. -/
def augCovXY (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ) :
    Matrix n (m ⊕ (m × m)) ℝ :=
  augGain Pxy Pxy2

theorem augCovXY_def (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ) :
    augCovXY Pxy Pxy2 = augGain Pxy Pxy2 := by
  rfl

@[simp]
theorem augCovXY_apply_inl (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ)
    (i : n) (j : m) :
    augCovXY Pxy Pxy2 i (Sum.inl j) = Pxy i j := by
  rfl

@[simp]
theorem augCovXY_apply_inr (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ)
    (i : n) (jk : m × m) :
    augCovXY Pxy Pxy2 i (Sum.inr jk) = Pxy2 i jk := by
  rfl

/-- The augmented measurement auto-covariance block matrix
`P_{Y Y} = [[P_{yy}, P_{yy^[2]}], [P_{y^[2]y}, P_{y^[2]y^[2]} - v(P_{yy}) v(P_{yy})^T]]`. -/
def augCovYY (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ) :
    Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ :=
  Matrix.fromBlocks Pyy Pyy2 Py2y
    (Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy))

theorem augCovYY_def (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ) :
    augCovYY Pyy Pyy2 Py2y Py2y2 =
      Matrix.fromBlocks Pyy Pyy2 Py2y
        (Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy)) := by
  rfl

@[simp]
theorem augCovYY_apply_inl_inl (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ) (i j : m) :
    augCovYY Pyy Pyy2 Py2y Py2y2 (Sum.inl i) (Sum.inl j) = Pyy i j := by
  rfl

@[simp]
theorem augCovYY_apply_inl_inr (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ) (i : m) (jk : m × m) :
    augCovYY Pyy Pyy2 Py2y Py2y2 (Sum.inl i) (Sum.inr jk) = Pyy2 i jk := by
  rfl

@[simp]
theorem augCovYY_apply_inr_inl (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ) (ij : m × m) (k : m) :
    augCovYY Pyy Pyy2 Py2y Py2y2 (Sum.inr ij) (Sum.inl k) = Py2y ij k := by
  rfl

@[simp]
theorem augCovYY_apply_inr_inr (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ) (ij kl : m × m) :
    augCovYY Pyy Pyy2 Py2y Py2y2 (Sum.inr ij) (Sum.inr kl) =
      Py2y2 ij kl - Matrix.vec Pyy ij * Matrix.vec Pyy kl := by
  rfl

/-- Symmetry of the augmented measurement covariance matrix `P_{Y Y}` whenever `P_{yy}` and
`P_{y^[2]y^[2]}` are symmetric and `P_{y^[2]y} = P_{yy^[2]}^T`. -/
theorem augCovYY_isSymm {Pyy : Matrix m m ℝ} {Pyy2 : Matrix m (m × m) ℝ}
    {Py2y : Matrix (m × m) m ℝ} {Py2y2 : Matrix (m × m) (m × m) ℝ}
    (hPyy : Pyy.IsSymm) (hPy2y : Py2y = Pyy2ᵀ) (hPy2y2 : Py2y2.IsSymm) :
    (augCovYY Pyy Pyy2 Py2y Py2y2).IsSymm := by
  ext (i | ij) (j | kl)
  · simp only [transpose_apply, augCovYY_apply_inl_inl]
    exact (hPyy.apply j i).symm
  · simp [hPy2y]
  · simp [hPy2y]
  · simp only [transpose_apply, augCovYY_apply_inr_inr]
    rw [hPy2y2.apply kl ij, mul_comm]

/-- The augmented innovation vector `[δy; δy^[2] - v(P_{yy})] : m ⊕ (m × m) → ℝ`. -/
def augInnovation (Pyy : Matrix m m ℝ) (δy : m → ℝ) : m ⊕ (m × m) → ℝ :=
  Sum.elim δy (vecSq δy - Matrix.vec Pyy)

theorem augInnovation_def (Pyy : Matrix m m ℝ) (δy : m → ℝ) :
    augInnovation Pyy δy = Sum.elim δy (vecSq δy - Matrix.vec Pyy) := by
  rfl

@[simp]
theorem augInnovation_apply_inl (Pyy : Matrix m m ℝ) (δy : m → ℝ) (j : m) :
    augInnovation Pyy δy (Sum.inl j) = δy j := by
  rfl

@[simp]
theorem augInnovation_apply_inr (Pyy : Matrix m m ℝ) (δy : m → ℝ) (jk : m × m) :
    augInnovation Pyy δy (Sum.inr jk) = vecSq δy jk - Matrix.vec Pyy jk := by
  rfl

/-- Block matrix product `[B  C] P_{Y Y}` decomposed into its linear and quadratic column blocks. -/
theorem augGain_mul_augCovYY [Fintype m] (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ)
    (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ) :
    augGain B C * augCovYY Pyy Pyy2 Py2y Py2y2 =
      augGain (B * Pyy + C * Py2y)
        (B * Pyy2 + C * (Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy))) := by
  ext i (j | jk)
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Matrix.vecMulVec_apply]

/-- Action of an augmented gain matrix `[B  C]` on the augmented innovation vector
`[δy; δy^[2] - v(P_{yy})]`. -/
theorem augGain_mulVec_augInnovation [Fintype m] (B : Matrix n m ℝ) (C : Matrix n (m × m) ℝ)
    (Pyy : Matrix m m ℝ) (δy : m → ℝ) :
    augGain B C *ᵥ augInnovation Pyy δy =
      B *ᵥ δy + C *ᵥ (vecSq δy - Matrix.vec Pyy) := by
  ext i
  simp [mulVec, dotProduct]

/-- Expanded bias-linear-quadratic form of `[B  C] [δy; δy^[2] - v(P_{yy})]`:
`[B  C] [δy; δy^[2] - v(P_{yy})] = -C v(P_{yy}) + B δy + C δy^[2]`. -/
theorem augGain_mulVec_augInnovation_eq_add [Fintype m] (B : Matrix n m ℝ)
    (C : Matrix n (m × m) ℝ) (Pyy : Matrix m m ℝ) (δy : m → ℝ) :
    augGain B C *ᵥ augInnovation Pyy δy =
      -(C *ᵥ Matrix.vec Pyy) + B *ᵥ δy + C *ᵥ vecSq δy := by
  rw [augGain_mulVec_augInnovation, mulVec_sub]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- Equivalence between the coupled block matrix equation `[B*  C*] P_{Y Y} = P_{x Y}` and the pair
of normal equations for `B*` and `C*` after substituting `A* = -C* v(P_{yy})`. -/
theorem augGain_mul_augCovYY_eq_augCovXY_iff [Fintype m]
    (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ)
    (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ) :
    augGain Bstar Cstar * augCovYY Pyy Pyy2 Py2y Py2y2 = augCovXY Pxy Pxy2 ↔
      Pxy - Bstar * Pyy - Cstar * Py2y = 0 ∧
        Pxy2 - Bstar * Pyy2 +
          Cstar * (Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy) - Py2y2) = 0 := by
  rw [augGain_mul_augCovYY, augCovXY_def, augGain_ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h1]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply]
      ring
    · rw [← h2, Matrix.mul_sub, Matrix.mul_sub]
      ext i jk
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply]
      ring
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · ext i j
      have hij := congr_fun (congr_fun h1 i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hij ⊢
      linarith
    · ext i jk
      have hijk :
          (Pxy2 - Bstar * Pyy2 +
            (Cstar * Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy) -
              Cstar * Py2y2)) i jk = 0 := by
        rw [← Matrix.mul_sub]
        exact congr_fun (congr_fun h2 i) jk
      rw [Matrix.mul_sub]
      simp only [Matrix.sub_apply, Matrix.add_apply] at hijk ⊢
      linarith

/-- Explicit solution of the coupled block gain system: when `P_{Y Y}` is nonsingular
(`IsUnit P_{Y Y}.det`), `[B*  C*] P_{Y Y} = P_{x Y}` holds if and only if
`[B*  C*] = P_{x Y} P_{Y Y}⁻¹`. -/
theorem augGain_eq_augCovXY_mul_inv_iff [Fintype m] [DecidableEq m]
    (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ)
    (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ)
    (hDet : IsUnit (augCovYY Pyy Pyy2 Py2y Py2y2).det) :
    augGain Bstar Cstar * augCovYY Pyy Pyy2 Py2y Py2y2 = augCovXY Pxy Pxy2 ↔
      augGain Bstar Cstar =
        augCovXY Pxy Pxy2 * (augCovYY Pyy Pyy2 Py2y Py2y2)⁻¹ := by
  constructor
  · intro h
    rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDet, Matrix.mul_one]
  · intro h
    rw [h, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDet, Matrix.mul_one]

/-- The closed-form optimal quadratic estimator
`g*_Q(y) = E[x] + P_{x Y} P_{Y Y}⁻¹ [δy; δy^[2] - v(P_{yy})]`. -/
noncomputable def optimalQuadraticEstimator [Fintype m] [DecidableEq m]
    (meanX : n → ℝ) (meanY : m → ℝ)
    (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ)
    (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ)
    (y : m → ℝ) : n → ℝ :=
  meanX +
    (augCovXY Pxy Pxy2 * (augCovYY Pyy Pyy2 Py2y Py2y2)⁻¹) *ᵥ
      augInnovation Pyy (y - meanY)

theorem optimalQuadraticEstimator_def [Fintype m] [DecidableEq m]
    (meanX : n → ℝ) (meanY : m → ℝ)
    (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ)
    (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ)
    (y : m → ℝ) :
    optimalQuadraticEstimator meanX meanY Pxy Pxy2 Pyy Pyy2 Py2y Py2y2 y =
      meanX +
        (augCovXY Pxy Pxy2 * (augCovYY Pyy Pyy2 Py2y Py2y2)⁻¹) *ᵥ
          augInnovation Pyy (y - meanY) := by
  rfl

/-- Substituting `A* = -C* v(P_{yy})` into `g_Q(y)` expresses the quadratic estimator in terms of
the augmented gain `[B*  C*]` and the augmented innovation `[δy; δy^[2] - v(P_{yy})]`. -/
theorem quadraticEstimator_eq_add_augGain_mulVec [Fintype m]
    (meanX : n → ℝ) (meanY : m → ℝ) {Astar : n → ℝ}
    (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (Pyy : Matrix m m ℝ) (hA : Astar = -(Cstar *ᵥ Matrix.vec Pyy)) (y : m → ℝ) :
    quadraticEstimator Astar meanX Bstar Cstar meanY y =
      meanX + augGain Bstar Cstar *ᵥ augInnovation Pyy (y - meanY) := by
  rw [augGain_mulVec_augInnovation_eq_add, quadraticEstimator_def, hA]
  ext i
  simp only [Pi.add_apply]
  ring

/-- When `A* = -C* v(P_{yy})` and `[B*  C*] = P_{x Y} P_{Y Y}⁻¹`, the quadratic estimator
`g_Q(y)` with parameters `(A*, B*, C*)` coincides with the closed-form optimal quadratic estimator
`g*_Q(y)`. -/
theorem quadraticEstimator_eq_optimalQuadraticEstimator [Fintype m] [DecidableEq m]
    (meanX : n → ℝ) (meanY : m → ℝ) {Astar : n → ℝ}
    (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (Pxy : Matrix n m ℝ) (Pxy2 : Matrix n (m × m) ℝ)
    (Pyy : Matrix m m ℝ) (Pyy2 : Matrix m (m × m) ℝ)
    (Py2y : Matrix (m × m) m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ)
    (hA : Astar = -(Cstar *ᵥ Matrix.vec Pyy))
    (hBC : augGain Bstar Cstar =
      augCovXY Pxy Pxy2 * (augCovYY Pyy Pyy2 Py2y Py2y2)⁻¹)
    (y : m → ℝ) :
    quadraticEstimator Astar meanX Bstar Cstar meanY y =
      optimalQuadraticEstimator meanX meanY Pxy Pxy2 Pyy Pyy2 Py2y Py2y2 y := by
  rw [quadraticEstimator_eq_add_augGain_mulVec meanX meanY Bstar Cstar Pyy hA y,
    optimalQuadraticEstimator_def, hBC]

/-! ### Posterior Error Covariance Update and MMSE Optimality -/

/-- When `A* = -C* v(P_{yy})`, the quadratic estimation error residual equals
`δx - [B*  C*] [δy; δy^[2] - v(P_{yy})]`. -/
theorem quadError_eq_devVec_sub_augGain_mulVec {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype m] (X : Ω → (n → ℝ)) (Y : Ω → (m → ℝ))
    {Astar : n → ℝ} (Bstar : Matrix n m ℝ) (Cstar : Matrix n (m × m) ℝ)
    (hA : Astar = -(Cstar *ᵥ Matrix.vec (covYY μ Y))) (ω : Ω) :
    quadError μ X Y Astar Bstar Cstar ω =
      devVec μ X ω -
        augGain Bstar Cstar *ᵥ augInnovation (covYY μ Y) (devVec μ Y ω) := by
  rw [augGain_mulVec_augInnovation_eq_add, quadError_def, devVecSq_def, hA]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

end Papers.arxiv_2506_06256

end
