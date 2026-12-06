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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2506_06256.Defs
public import Papers.arxiv_2506_06256.OptimalQuadraticEstimator

/-!
# The Quadratic Extended Kalman Filter (QEKF)

This module formalizes Section IV of `arXiv:2506.06256v1`: the Fréchet-derivative Jacobian matrix
of nonlinear dynamics and measurement maps, the Extended Kalman Filter (EKF) prediction equations,
the Quadratic Extended Kalman Filter (QEKF) measurement update, the linearized second-, third-, and
fourth-order measurement moment formulas (including the 8-term fourth-order Kronecker expansion
under additive noise), and their probabilistic derivations directly from statistical independence
(`ProbabilityTheory.IndepFun`), zero mean, and finite moments.

## Main declarations

* `Papers.arxiv_2506_06256.jacobianMat`,
  `Papers.arxiv_2506_06256.jacobianMat_mulVec_of_hasFDerivAt`,
  `Papers.arxiv_2506_06256.jacobianMat_mulVec`: Jacobian matrix `∂f/∂x` defined via `fderiv ℝ`,
  its action on vectors via `HasFDerivAt`, and exact evaluation on linear maps `x ↦ A *ᵥ x`.
* `Papers.arxiv_2506_06256.nonlinearStateStep`, `Papers.arxiv_2506_06256.ekfPredictMean`,
  `Papers.arxiv_2506_06256.ekfPredictCov`,
  `Papers.arxiv_2506_06256.ekfPredictCov_eq_kalmanTimeUpdateCov`: Nonlinear discrete-time state
  dynamics and EKF prediction equations linked to `ProbabilityTheory.kalmanTimeUpdateCov`.
* `Papers.arxiv_2506_06256.nonlinearMeasurement`, `Papers.arxiv_2506_06256.ekfPredictMeasMean`,
  `Papers.arxiv_2506_06256.qekfResidual`, `Papers.arxiv_2506_06256.qekfResidualSq`,
  `Papers.arxiv_2506_06256.qekfKalmanGain`, `Papers.arxiv_2506_06256.qekfUpdateMean`,
  `Papers.arxiv_2506_06256.qekfUpdateCov`: Nonlinear measurement model, residuals, augmented
  Kalman gain, and QEKF state mean and covariance updates.
* `Papers.arxiv_2506_06256.qekfCovXY`, `Papers.arxiv_2506_06256.qekfCovXY2`,
  `Papers.arxiv_2506_06256.qekfCleanCovYY`, `Papers.arxiv_2506_06256.qekfCovYY`,
  `Papers.arxiv_2506_06256.qekfCovYY2`, `Papers.arxiv_2506_06256.qekfCovY2Y2`: Linearized
  cross-covariances and measurement moment matrices, consistently typed with Section III's
  `skewnessTensor : Matrix (n × n) n ℝ` and `kurtosisTensor : Matrix (n × n) (n × n) ℝ`.
* `Papers.arxiv_2506_06256.expectMat_linearized_covXY`,
  `Papers.arxiv_2506_06256.expectMat_linearized_covXY2`,
  `Papers.arxiv_2506_06256.expectMat_linearized_covYY`,
  `Papers.arxiv_2506_06256.expectMat_linearized_covYY2`,
  `Papers.arxiv_2506_06256.expectMat_vecMulVec_vecSq_add`,
  `Papers.arxiv_2506_06256.expectMat_linearized_covY2Y2`: Probabilistic derivations of the
  linearized moment formulas from `ProbabilityTheory.IndepFun`, zero-mean noise/deviations, and
  separate finite-moment integrability.

## Source correspondence

* `main.tex:228-238` (Eqs. (26)-(29)): nonlinear state dynamics `x_k = f(x_{k-1}) + μ_{k-1}`,
  EKF mean/covariance prediction, and Jacobian `F_{k-1} = ∂f/∂x` (`jacobianMat`,
  `nonlinearStateStep`, `ekfPredictMean`, `ekfPredictCov`).
* `main.tex:240-261` (Eqs. (30)-(36)): measurement model
  `y = h(x) + η`, predicted measurement mean, residual `δy` and its Kronecker square `δy^[2]`,
  augmented gain `K = P_{xY} P_{YY}^{-1}`, and QEKF state and covariance updates
  (`nonlinearMeasurement`, `ekfPredictMeasMean`, `qekfResidual`, `qekfResidualSq`,
  `qekfKalmanGain`, `qekfUpdateMean`, `qekfUpdateCov`).
* `main.tex:263-292` (Eqs. (37)-(44)): linearized second-,
  third-, and 8-term fourth-order measurement moments (`qekfCovXY`, `qekfCovXY2`, `qekfCleanCovYY`,
  `qekfCovYY`, `qekfCovYY2`, `qekfCovY2Y2`, `expectMat_linearized_covXY`,
  `expectMat_linearized_covXY2`, `expectMat_linearized_covYY`, `expectMat_linearized_covYY2`,
  `expectMat_vecMulVec_vecSq_add`, `expectMat_linearized_covY2Y2`). Note that Eqs. (39) and (43)
  omit the transpose on `S_{xxx}` and `S_{ηηη}` relative to Section III Eq. (24), where
  `S_{xxx} = P_{x^[2]x} = P_{xx^[2]}^T` has shape `(n × n) × n`.
-/

public section

namespace Papers.arxiv_2506_06256

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker

variable {Ω l m n p : Type*}

/-! ### Fréchet-Derivative Jacobian Matrix -/

/-- The Jacobian matrix `(∂f/∂x)|_x : Matrix m n ℝ` of a map `f : (n → ℝ) → (m → ℝ)` at `x`,
whose `(i, j)` entry is the `i`-th coordinate of the Fréchet derivative `fderiv ℝ f x` applied to
the `j`-th standard basis vector `Pi.single j 1`. -/
noncomputable def jacobianMat [DecidableEq n]
    (f : (n → ℝ) → (m → ℝ)) (x : n → ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i

theorem jacobianMat_def [DecidableEq n]
    (f : (n → ℝ) → (m → ℝ)) (x : n → ℝ) :
    jacobianMat f x = Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i := by
  rfl

@[simp]
theorem jacobianMat_apply [DecidableEq n]
    (f : (n → ℝ) → (m → ℝ)) (x : n → ℝ) (i : m) (j : n) :
    jacobianMat f x i j = fderiv ℝ f x (Pi.single j 1) i := by
  rfl

/-- If `f` has Fréchet derivative `L` at `x`, then multiplying `jacobianMat f x` by any vector `v`
recovers `L v`. -/
theorem jacobianMat_mulVec_of_hasFDerivAt [Fintype n] [DecidableEq n]
    {f : (n → ℝ) → (m → ℝ)} {L : (n → ℝ) →L[ℝ] (m → ℝ)} {x : n → ℝ}
    (hL : HasFDerivAt f L x) (v : n → ℝ) :
    jacobianMat f x *ᵥ v = L v := by
  have hv : v = ∑ j : n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have hLv : L v = ∑ j : n, v j • L (Pi.single j (1 : ℝ)) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  ext i
  rw [hLv]
  simp only [mulVec, dotProduct, jacobianMat_apply, hL.fderiv, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The Jacobian matrix of the linear map `x ↦ A *ᵥ x` at any point `x` equals `A`. -/
theorem jacobianMat_mulVec [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    jacobianMat (fun v ↦ A *ᵥ v) x = A := by
  let L : (n → ℝ) →L[ℝ] (m → ℝ) :=
    ContinuousLinearMap.mk (Matrix.mulVecLin A) (by
      change Continuous fun v : n → ℝ ↦ fun i : m ↦ ∑ j : n, A i j * v j
      fun_prop)
  have hL : HasFDerivAt (fun v ↦ A *ᵥ v) L x := L.hasFDerivAt
  ext i j
  rw [jacobianMat_apply, hL.fderiv]
  change (A *ᵥ Pi.single j (1 : ℝ)) i = A i j
  simp [mulVec, dotProduct, Pi.single_apply]

/-! ### Nonlinear State Dynamics, Measurement Model, and QEKF Prediction & Update -/

/-- Discrete-time nonlinear state transition step `x_k = f(x_{k-1}) + μ_{k-1}` with dynamics map
`f` and additive process noise `μNoise`. -/
def nonlinearStateStep (f : (n → ℝ) → (n → ℝ)) (xPrev μNoise : n → ℝ) : n → ℝ :=
  f xPrev + μNoise

theorem nonlinearStateStep_def (f : (n → ℝ) → (n → ℝ)) (xPrev μNoise : n → ℝ) :
    nonlinearStateStep f xPrev μNoise = f xPrev + μNoise := by
  rfl

@[simp]
theorem nonlinearStateStep_apply (f : (n → ℝ) → (n → ℝ)) (xPrev μNoise : n → ℝ) (i : n) :
    nonlinearStateStep f xPrev μNoise i = f xPrev i + μNoise i := by
  rfl

/-- Extended Kalman Filter predicted state mean `x̂_k^- = f(x̂_{k-1}^+)`. -/
def ekfPredictMean (f : (n → ℝ) → (n → ℝ)) (xHatPlus : n → ℝ) : n → ℝ :=
  f xHatPlus

theorem ekfPredictMean_def (f : (n → ℝ) → (n → ℝ)) (xHatPlus : n → ℝ) :
    ekfPredictMean f xHatPlus = f xHatPlus := by
  rfl

@[simp]
theorem ekfPredictMean_apply (f : (n → ℝ) → (n → ℝ)) (xHatPlus : n → ℝ) (i : n) :
    ekfPredictMean f xHatPlus i = f xHatPlus i := by
  rfl

/-- Extended Kalman Filter predicted state covariance `P_{xx,k}^- = F_{k-1} P_{xx,k-1}^+ F_{k-1}^T
+ P_{μμ}` using the state-transition Jacobian `F` and process-noise covariance `Pμ`. -/
def ekfPredictCov [Fintype n] (F PxxPlus Pμ : Matrix n n ℝ) : Matrix n n ℝ :=
  F * PxxPlus * Fᵀ + Pμ

theorem ekfPredictCov_def [Fintype n] (F PxxPlus Pμ : Matrix n n ℝ) :
    ekfPredictCov F PxxPlus Pμ = F * PxxPlus * Fᵀ + Pμ := by
  rfl

/-- `ekfPredictCov` coincides with the canonical shared Kalman time-update covariance
`ProbabilityTheory.kalmanTimeUpdateCov` with identity process-noise input matrix `G = 1`. -/
theorem ekfPredictCov_eq_kalmanTimeUpdateCov [Fintype n] [DecidableEq n]
    (F PxxPlus Pμ : Matrix n n ℝ) :
    ekfPredictCov F PxxPlus Pμ = ProbabilityTheory.kalmanTimeUpdateCov F 1 Pμ PxxPlus := by
  rw [ekfPredictCov_def, ProbabilityTheory.kalmanTimeUpdateCov_def]
  simp

/-- If the prior state covariance `PxxPlus` and process-noise covariance `Pμ` are symmetric, then
the EKF predicted covariance `ekfPredictCov F PxxPlus Pμ` is symmetric. -/
theorem ekfPredictCov_isSymm [Fintype n] (F : Matrix n n ℝ)
    {PxxPlus Pμ : Matrix n n ℝ} (hPxx : PxxPlus.IsSymm) (hPμ : Pμ.IsSymm) :
    (ekfPredictCov F PxxPlus Pμ).IsSymm := by
  rw [ekfPredictCov_def]
  unfold IsSymm
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hPxx.eq, hPμ.eq,
    Matrix.mul_assoc]

/-- Nonlinear measurement equation `y = h(x) + η` with observation map `h` and additive measurement
noise `η`. -/
def nonlinearMeasurement (h : (n → ℝ) → (m → ℝ)) (x : n → ℝ) (η : m → ℝ) : m → ℝ :=
  h x + η

theorem nonlinearMeasurement_def (h : (n → ℝ) → (m → ℝ)) (x : n → ℝ) (η : m → ℝ) :
    nonlinearMeasurement h x η = h x + η := by
  rfl

@[simp]
theorem nonlinearMeasurement_apply (h : (n → ℝ) → (m → ℝ)) (x : n → ℝ) (η : m → ℝ) (i : m) :
    nonlinearMeasurement h x η i = h x i + η i := by
  rfl

/-- Extended Kalman Filter predicted measurement mean `ŷ_k = h(x̂_k^-)`. -/
def ekfPredictMeasMean (h : (n → ℝ) → (m → ℝ)) (xHatMinus : n → ℝ) : m → ℝ :=
  h xHatMinus

theorem ekfPredictMeasMean_def (h : (n → ℝ) → (m → ℝ)) (xHatMinus : n → ℝ) :
    ekfPredictMeasMean h xHatMinus = h xHatMinus := by
  rfl

@[simp]
theorem ekfPredictMeasMean_apply (h : (n → ℝ) → (m → ℝ)) (xHatMinus : n → ℝ) (i : m) :
    ekfPredictMeasMean h xHatMinus i = h xHatMinus i := by
  rfl

/-- Measurement residual (innovation) vector `δy = y - ŷ_k`. -/
def qekfResidual (y yHat : m → ℝ) : m → ℝ :=
  y - yHat

theorem qekfResidual_def (y yHat : m → ℝ) :
    qekfResidual y yHat = y - yHat := by
  rfl

@[simp]
theorem qekfResidual_apply (y yHat : m → ℝ) (i : m) :
    qekfResidual y yHat i = y i - yHat i := by
  rfl

/-- Kronecker-squared measurement residual `δy^[2] = δy ⊗ δy`. -/
def qekfResidualSq (y yHat : m → ℝ) : m × m → ℝ :=
  vecSq (qekfResidual y yHat)

theorem qekfResidualSq_def (y yHat : m → ℝ) :
    qekfResidualSq y yHat = vecSq (qekfResidual y yHat) := by
  rfl

@[simp]
theorem qekfResidualSq_apply (y yHat : m → ℝ) (ij : m × m) :
    qekfResidualSq y yHat ij = (y ij.1 - yHat ij.1) * (y ij.2 - yHat ij.2) := by
  simp [qekfResidualSq, qekfResidual]

/-- Augmented QEKF Kalman gain matrix `K = P_{xY} P_{YY}^{-1}`. -/
noncomputable def qekfKalmanGain [Fintype m] [DecidableEq m]
    (PxY : Matrix n (m ⊕ (m × m)) ℝ)
    (PyyAug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ) :
    Matrix n (m ⊕ (m × m)) ℝ :=
  PxY * PyyAug⁻¹

theorem qekfKalmanGain_def [Fintype m] [DecidableEq m]
    (PxY : Matrix n (m ⊕ (m × m)) ℝ)
    (PyyAug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ) :
    qekfKalmanGain PxY PyyAug = PxY * PyyAug⁻¹ := by
  rfl

/-- QEKF state mean update `x̂_k^+ = x̂_k^- + K [δy ; δy^[2] - v(P_{yy})]`. -/
def qekfUpdateMean [Fintype m] (xHatMinus : n → ℝ)
    (K : Matrix n (m ⊕ (m × m)) ℝ) (Pyy : Matrix m m ℝ) (δy : m → ℝ) : n → ℝ :=
  xHatMinus + K *ᵥ augInnovation Pyy δy

theorem qekfUpdateMean_def [Fintype m] (xHatMinus : n → ℝ)
    (K : Matrix n (m ⊕ (m × m)) ℝ) (Pyy : Matrix m m ℝ) (δy : m → ℝ) :
    qekfUpdateMean xHatMinus K Pyy δy =
      xHatMinus + K *ᵥ augInnovation Pyy δy := by
  rfl

/-- When the linear and quadratic innovation components vanish (`δy = 0` and `Pyy = 0`), the QEKF
state mean update leaves the prior mean `xHatMinus` unchanged. -/
@[simp]
theorem qekfUpdateMean_zero_zero [Fintype m] (xHatMinus : n → ℝ)
    (K : Matrix n (m ⊕ (m × m)) ℝ) :
    qekfUpdateMean xHatMinus K 0 0 = xHatMinus := by
  rw [qekfUpdateMean_def]
  have h0 : augInnovation (0 : Matrix m m ℝ) (0 : m → ℝ) = 0 := by
    ext (i | ij) <;> simp
  rw [h0, mulVec_zero, add_zero]

/-- QEKF state covariance update `P_{xx,k}^+ = P_{xx,k}^- - K P_{YY} K^T`. -/
def qekfUpdateCov [Fintype m] (PxxMinus : Matrix n n ℝ)
    (K : Matrix n (m ⊕ (m × m)) ℝ)
    (PyyAug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ) : Matrix n n ℝ :=
  PxxMinus - K * PyyAug * Kᵀ

theorem qekfUpdateCov_def [Fintype m] (PxxMinus : Matrix n n ℝ)
    (K : Matrix n (m ⊕ (m × m)) ℝ)
    (PyyAug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ) :
    qekfUpdateCov PxxMinus K PyyAug = PxxMinus - K * PyyAug * Kᵀ := by
  rfl

/-- If the prior state covariance `PxxMinus` and augmented measurement covariance `PyyAug` are
symmetric, then the updated state covariance `qekfUpdateCov PxxMinus K PyyAug` is symmetric. -/
theorem qekfUpdateCov_isSymm [Fintype m]
    {PxxMinus : Matrix n n ℝ} (K : Matrix n (m ⊕ (m × m)) ℝ)
    {PyyAug : Matrix (m ⊕ (m × m)) (m ⊕ (m × m)) ℝ}
    (hPxx : PxxMinus.IsSymm) (hPyy : PyyAug.IsSymm) :
    (qekfUpdateCov PxxMinus K PyyAug).IsSymm := by
  rw [qekfUpdateCov_def]
  unfold IsSymm
  rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, hPxx.eq, hPyy.eq,
    Matrix.mul_assoc]

/-! ### Linearized Moment Formulas and 8-Term Fourth-Moment Kronecker Expansion -/

/-- Linearized state-measurement cross-covariance matrix `P_{xy} = P_{xx,k}^- H^T`. -/
def qekfCovXY [Fintype n] (PxxMinus : Matrix n n ℝ) (H : Matrix m n ℝ) : Matrix n m ℝ :=
  PxxMinus * Hᵀ

theorem qekfCovXY_def [Fintype n] (PxxMinus : Matrix n n ℝ) (H : Matrix m n ℝ) :
    qekfCovXY PxxMinus H = PxxMinus * Hᵀ := by
  rfl

/-- Linearized state-to-squared-measurement cross-covariance matrix
`P_{xy^[2]} = S_{xxx}^T (H^[2])^T`, typed consistently with Section III's skewness tensor
`S_{xxx} = P_{x^[2]x} = P_{xx^[2]}^T : Matrix (n × n) n ℝ`. Note that Eq. (39) of the source omits
the transpose on `S_{xxx}` relative to Section III Eq. (24). -/
def qekfCovXY2 [Fintype n] (Sxxx : Matrix (n × n) n ℝ) (H : Matrix m n ℝ) :
    Matrix n (m × m) ℝ :=
  Sxxxᵀ * (matSq H)ᵀ

theorem qekfCovXY2_def [Fintype n] (Sxxx : Matrix (n × n) n ℝ) (H : Matrix m n ℝ) :
    qekfCovXY2 Sxxx H = Sxxxᵀ * (matSq H)ᵀ := by
  rfl

/-- Noise-free linearized measurement covariance matrix `P̄_{yy} = H P_{xx,k}^- H^T`. -/
def qekfCleanCovYY [Fintype n] (PxxMinus : Matrix n n ℝ) (H : Matrix m n ℝ) : Matrix m m ℝ :=
  H * PxxMinus * Hᵀ

theorem qekfCleanCovYY_def [Fintype n] (PxxMinus : Matrix n n ℝ) (H : Matrix m n ℝ) :
    qekfCleanCovYY PxxMinus H = H * PxxMinus * Hᵀ := by
  rfl

/-- If `PxxMinus` is symmetric, then the noise-free measurement covariance `qekfCleanCovYY PxxMinus
H` is symmetric. -/
theorem qekfCleanCovYY_isSymm [Fintype n] {PxxMinus : Matrix n n ℝ} (H : Matrix m n ℝ)
    (hPxx : PxxMinus.IsSymm) :
    (qekfCleanCovYY PxxMinus H).IsSymm := by
  rw [qekfCleanCovYY_def]
  unfold IsSymm
  rw [transpose_mul, transpose_mul, transpose_transpose, hPxx.eq, Matrix.mul_assoc]

/-- Linearized measurement covariance matrix `P_{yy} = P̄_{yy} + P_{ηη} = H P_{xx,k}^- H^T +
P_{ηη}`. -/
def qekfCovYY [Fintype n] (PxxMinus : Matrix n n ℝ) (H : Matrix m n ℝ) (Pη : Matrix m m ℝ) :
    Matrix m m ℝ :=
  qekfCleanCovYY PxxMinus H + Pη

theorem qekfCovYY_def [Fintype n] (PxxMinus : Matrix n n ℝ) (H : Matrix m n ℝ)
    (Pη : Matrix m m ℝ) :
    qekfCovYY PxxMinus H Pη = qekfCleanCovYY PxxMinus H + Pη := by
  rfl

/-- `qekfCovYY` coincides with the canonical shared Kalman innovation covariance
`ProbabilityTheory.kalmanInnovCov`. -/
theorem qekfCovYY_eq_kalmanInnovCov [Fintype n] (PxxMinus : Matrix n n ℝ)
    (H : Matrix m n ℝ) (Pη : Matrix m m ℝ) :
    qekfCovYY PxxMinus H Pη = ProbabilityTheory.kalmanInnovCov H Pη PxxMinus := by
  rw [qekfCovYY_def, qekfCleanCovYY_def, ProbabilityTheory.kalmanInnovCov_def]

/-- If `PxxMinus` and `Pη` are symmetric, then `qekfCovYY PxxMinus H Pη` is symmetric. -/
theorem qekfCovYY_isSymm [Fintype n] {PxxMinus : Matrix n n ℝ} (H : Matrix m n ℝ)
    {Pη : Matrix m m ℝ} (hPxx : PxxMinus.IsSymm) (hPη : Pη.IsSymm) :
    (qekfCovYY PxxMinus H Pη).IsSymm :=
  (qekfCleanCovYY_isSymm H hPxx).add hPη

/-- Linearized third-order measurement moment matrix
`P_{yy^[2]} = H S_{xxx}^T (H^[2])^T + S_{ηηη}^T`, typed consistently with Section III's skewness
tensor `S_{xxx} = P_{x^[2]x} = P_{xx^[2]}^T : Matrix (n × n) n ℝ`. Note that Eq. (43) of the source
omits the transpose on `S_{xxx}` and `S_{ηηη}` relative to Section III Eq. (24). -/
def qekfCovYY2 [Fintype n] (Sxxx : Matrix (n × n) n ℝ) (H : Matrix m n ℝ)
    (Sη : Matrix (m × m) m ℝ) : Matrix m (m × m) ℝ :=
  H * Sxxxᵀ * (matSq H)ᵀ + Sηᵀ

theorem qekfCovYY2_def [Fintype n] (Sxxx : Matrix (n × n) n ℝ) (H : Matrix m n ℝ)
    (Sη : Matrix (m × m) m ℝ) :
    qekfCovYY2 Sxxx H Sη = H * Sxxxᵀ * (matSq H)ᵀ + Sηᵀ := by
  rfl

/-- QEKF 8-term fourth-order measurement moment matrix `P_{y^[2]y^[2]}` evaluated from the prior
state covariance `PxxMinus`, state kurtosis `Kxxxx`, measurement Jacobian `H`, noise covariance
`Pη`, and noise kurtosis `Kη`. -/
def qekfCovY2Y2 [Fintype n] [Fintype m] [DecidableEq m]
    (PxxMinus : Matrix n n ℝ) (Kxxxx : Matrix (n × n) (n × n) ℝ)
    (H : Matrix m n ℝ) (Pη : Matrix m m ℝ) (Kη : Matrix (m × m) (m × m) ℝ) :
    Matrix (m × m) (m × m) ℝ :=
  let PyyBar := qekfCleanCovYY PxxMinus H
  matSq H * Kxxxx * (matSq H)ᵀ + Kη +
    (PyyBar ⊗ₖ Pη) +
    matReshape (vecKroneckerId (Matrix.vec PyyBar)) * (Pηᵀ ⊗ₖ (1 : Matrix m m ℝ)) +
    (Pη ⊗ₖ PyyBar) +
    matReshape (vecKroneckerId (Matrix.vec Pη)) * (PyyBarᵀ ⊗ₖ (1 : Matrix m m ℝ)) +
    Matrix.vecMulVec (matSq H *ᵥ Matrix.vec PxxMinus) (Matrix.vec Pη) +
    Matrix.vecMulVec (Matrix.vec Pη) (matSq H *ᵥ Matrix.vec PxxMinus)

theorem qekfCovY2Y2_def [Fintype n] [Fintype m] [DecidableEq m]
    (PxxMinus : Matrix n n ℝ) (Kxxxx : Matrix (n × n) (n × n) ℝ)
    (H : Matrix m n ℝ) (Pη : Matrix m m ℝ) (Kη : Matrix (m × m) (m × m) ℝ) :
    qekfCovY2Y2 PxxMinus Kxxxx H Pη Kη =
      let PyyBar := qekfCleanCovYY PxxMinus H
      matSq H * Kxxxx * (matSq H)ᵀ + Kη +
        (PyyBar ⊗ₖ Pη) +
        matReshape (vecKroneckerId (Matrix.vec PyyBar)) * (Pηᵀ ⊗ₖ (1 : Matrix m m ℝ)) +
        (Pη ⊗ₖ PyyBar) +
        matReshape (vecKroneckerId (Matrix.vec Pη)) * (PyyBarᵀ ⊗ₖ (1 : Matrix m m ℝ)) +
        Matrix.vecMulVec (matSq H *ᵥ Matrix.vec PxxMinus) (Matrix.vec Pη) +
        Matrix.vecMulVec (Matrix.vec Pη) (matSq H *ᵥ Matrix.vec PxxMinus) := by
  rfl

/-- Using the identity `H^[2] v(P_{xx}) = v(H P_{xx} H^T) = v(P̄_{yy})`, the QEKF fourth-order
measurement moment `qekfCovY2Y2` is an instance of the general additive-noise fourth-order moment
`additiveNoiseCovY2Y2` with `P̄_{yy} = H P_{xx} H^T` and `P̄_{y^[2]y^[2]} = H^[2] K_{xxxx}
(H^[2])^T`. -/
theorem qekfCovY2Y2_eq_additiveNoiseCovY2Y2 [Fintype n] [Fintype m] [DecidableEq m]
    (PxxMinus : Matrix n n ℝ) (Kxxxx : Matrix (n × n) (n × n) ℝ)
    (H : Matrix m n ℝ) (Pη : Matrix m m ℝ) (Kη : Matrix (m × m) (m × m) ℝ) :
    qekfCovY2Y2 PxxMinus Kxxxx H Pη Kη =
      additiveNoiseCovY2Y2 (qekfCleanCovYY PxxMinus H)
        (matSq H * Kxxxx * (matSq H)ᵀ) Pη Kη := by
  rw [qekfCovY2Y2_def, additiveNoiseCovY2Y2_def, qekfCleanCovYY_def, matSq_mulVec_vec]

/-- Entrywise evaluation of `qekfCovY2Y2` when `PxxMinus` and `Pη` are symmetric. -/
theorem qekfCovY2Y2_apply_of_isSymm [Fintype n] [Fintype m] [DecidableEq m]
    {PxxMinus : Matrix n n ℝ} (Kxxxx : Matrix (n × n) (n × n) ℝ)
    (H : Matrix m n ℝ) {Pη : Matrix m m ℝ} (Kη : Matrix (m × m) (m × m) ℝ)
    (hPxx : PxxMinus.IsSymm) (hPη : Pη.IsSymm) (ij kl : m × m) :
    qekfCovY2Y2 PxxMinus Kxxxx H Pη Kη ij kl =
      (matSq H * Kxxxx * (matSq H)ᵀ) ij kl + Kη ij kl +
        (qekfCleanCovYY PxxMinus H) ij.1 kl.1 * Pη ij.2 kl.2 +
        (qekfCleanCovYY PxxMinus H) ij.1 kl.2 * Pη ij.2 kl.1 +
        Pη ij.1 kl.1 * (qekfCleanCovYY PxxMinus H) ij.2 kl.2 +
        Pη ij.1 kl.2 * (qekfCleanCovYY PxxMinus H) ij.2 kl.1 +
        (qekfCleanCovYY PxxMinus H) ij.1 ij.2 * Pη kl.1 kl.2 +
        Pη ij.1 ij.2 * (qekfCleanCovYY PxxMinus H) kl.1 kl.2 := by
  rw [qekfCovY2Y2_eq_additiveNoiseCovY2Y2]
  exact additiveNoiseCovY2Y2_apply_of_isSymm _ _ (qekfCleanCovYY_isSymm H hPxx) hPη ij kl

/-! ### Deterministic Kronecker Decomposition and Outer-Product Identities -/

/-- For any two vectors `u, η : m → ℝ`, the cross-Kronecker outer product `(u ⊗ η)(η ⊗ u)^T`
equals the reshaped matrix product `m(v(u u^T) ⊗ I_m) ((η η^T)^T ⊗ I_m)`. -/
theorem vecMulVec_vecKronecker_swap [Fintype m] [DecidableEq m] (u η : m → ℝ) :
    Matrix.vecMulVec (vecKronecker u η) (vecKronecker η u) =
      matReshape (vecKroneckerId (Matrix.vec (Matrix.vecMulVec u u))) *
        ((Matrix.vecMulVec η η)ᵀ ⊗ₖ (1 : Matrix m m ℝ)) := by
  ext ij kl
  rw [matReshape_vecKroneckerId_mul_kronecker_one]
  simp only [Matrix.vecMulVec_apply, vecKronecker_apply]
  ring

/-- Odd-degree `(3, 1)` cross-terms in the outer-product expansion of `(u + η)^[2] ((u + η)^[2])^T`,
collecting all products that are cubic in `u` and linear in `η`. -/
def vecSqAddOdd31 (u η : m → ℝ) : Matrix (m × m) (m × m) ℝ :=
  Matrix.vecMulVec (vecSq u) (vecKronecker u η + vecKronecker η u) +
    Matrix.vecMulVec (vecKronecker u η + vecKronecker η u) (vecSq u)

theorem vecSqAddOdd31_def (u η : m → ℝ) :
    vecSqAddOdd31 u η =
      Matrix.vecMulVec (vecSq u) (vecKronecker u η + vecKronecker η u) +
        Matrix.vecMulVec (vecKronecker u η + vecKronecker η u) (vecSq u) := by
  rfl

@[simp]
theorem vecSqAddOdd31_apply (u η : m → ℝ) (ij kl : m × m) :
    vecSqAddOdd31 u η ij kl =
      ((u ij.1 * u ij.2 * u kl.1) * η kl.2 +
        (u ij.1 * u ij.2 * u kl.2) * η kl.1) +
        ((u ij.1 * u kl.1 * u kl.2) * η ij.2 +
        (u ij.2 * u kl.1 * u kl.2) * η ij.1) := by
  rw [vecSqAddOdd31_def]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, vecSq_apply, Pi.add_apply,
    vecKronecker_apply]
  ring

/-- Odd-degree `(1, 3)` cross-terms in the outer-product expansion of `(u + η)^[2] ((u + η)^[2])^T`,
collecting all products that are linear in `u` and cubic in `η`. -/
def vecSqAddOdd13 (u η : m → ℝ) : Matrix (m × m) (m × m) ℝ :=
  Matrix.vecMulVec (vecSq η) (vecKronecker u η + vecKronecker η u) +
    Matrix.vecMulVec (vecKronecker u η + vecKronecker η u) (vecSq η)

theorem vecSqAddOdd13_def (u η : m → ℝ) :
    vecSqAddOdd13 u η =
      Matrix.vecMulVec (vecSq η) (vecKronecker u η + vecKronecker η u) +
        Matrix.vecMulVec (vecKronecker u η + vecKronecker η u) (vecSq η) := by
  rfl

@[simp]
theorem vecSqAddOdd13_apply (u η : m → ℝ) (ij kl : m × m) :
    vecSqAddOdd13 u η ij kl =
      (u kl.1 * (η ij.1 * η ij.2 * η kl.2) +
        u kl.2 * (η ij.1 * η ij.2 * η kl.1)) +
        (u ij.1 * (η ij.2 * η kl.1 * η kl.2) +
        u ij.2 * (η ij.1 * η kl.1 * η kl.2)) := by
  rw [vecSqAddOdd13_def]
  simp only [Matrix.add_apply, Matrix.vecMulVec_apply, vecSq_apply, Pi.add_apply,
    vecKronecker_apply]
  ring

/-- Deterministic 16-term decomposition of `(u + η)^[2] ((u + η)^[2])^T`: the outer product of
`(u + η)^[2]` with itself decomposes into the 8 even-degree terms represented by
`additiveNoiseCovY2Y2` plus the 4 degree-`(3, 1)` terms (`vecSqAddOdd31`) and the 4 degree-`(1, 3)`
terms (`vecSqAddOdd13`). -/
theorem vecMulVec_vecSq_add [Fintype m] [DecidableEq m] (u η : m → ℝ) :
    Matrix.vecMulVec (vecSq (u + η)) (vecSq (u + η)) =
      additiveNoiseCovY2Y2 (Matrix.vecMulVec u u) (Matrix.vecMulVec (vecSq u) (vecSq u))
        (Matrix.vecMulVec η η) (Matrix.vecMulVec (vecSq η) (vecSq η)) +
        vecSqAddOdd31 u η + vecSqAddOdd13 u η := by
  have hu : (Matrix.vecMulVec u u).IsSymm := by
    ext i j
    simp [transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hη : (Matrix.vecMulVec η η).IsSymm := by
    ext i j
    simp [transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  ext ij kl
  simp only [Matrix.add_apply,
    additiveNoiseCovY2Y2_apply_of_isSymm _ _ hu hη,
    vecSqAddOdd31_apply, vecSqAddOdd13_apply, Matrix.vecMulVec_apply, vecSq_apply, Pi.add_apply]
  ring

/-- Outer product of two matrix-vector products: `(A u)(B v)^T = A (u v^T) B^T`. -/
theorem vecMulVec_mulVec_mulVec [Fintype m] [Fintype p]
    (A : Matrix l m ℝ) (B : Matrix n p ℝ) (u : m → ℝ) (v : p → ℝ) :
    Matrix.vecMulVec (A *ᵥ u) (B *ᵥ v) = A * Matrix.vecMulVec u v * Bᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Outer product of a vector `u` with a matrix-vector product `B v`: `u (B v)^T = (u v^T) B^T`. -/
theorem vecMulVec_mulVec_right [Fintype p]
    (B : Matrix n p ℝ) (u : l → ℝ) (v : p → ℝ) :
    Matrix.vecMulVec u (B *ᵥ v) = Matrix.vecMulVec u v * Bᵀ := by
  ext i j
  simp only [Matrix.vecMulVec_apply, mulVec, dotProduct, Matrix.mul_apply, transpose_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-! ### Probabilistic Derivation of Linearized Moments from Statistical Independence -/

private theorem integrable_univ_sum {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {ι : Type*} [Fintype ι] {f : ι → Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i : ι, f i ω) μ :=
  integrable_finsetSum Finset.univ fun i _ ↦ hf i

private theorem integral_add₄ {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {f₁ f₂ f₃ f₄ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ ω, (f₁ ω + f₂ ω) + (f₃ ω + f₄ ω) ∂μ) =
      ((∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ)) + ((∫ ω, f₃ ω ∂μ) + (∫ ω, f₄ ω ∂μ)) := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ := h₁.add h₂
  have h34 : Integrable (fun ω ↦ f₃ ω + f₄ ω) μ := h₃.add h₄
  rw [integral_add h12 h34, integral_add h₁ h₂, integral_add h₃ h₄]

private theorem measurable_mulVec [Fintype n] (H : Matrix m n ℝ) :
    Measurable (fun v : n → ℝ ↦ H *ᵥ v) := by
  refine Measurable.of_eval fun i ↦ ?_
  change Measurable (fun v : n → ℝ ↦ ∑ k : n, H i k * v k)
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_pi_apply k)

private theorem measurable_coord (a : l) : Measurable (fun v : l → ℝ ↦ v a) :=
  measurable_pi_apply a

private theorem measurable_coord₂ (a b : l) : Measurable (fun v : l → ℝ ↦ v a * v b) :=
  (measurable_pi_apply a).mul (measurable_pi_apply b)

private theorem measurable_coord₃ (a b c : l) :
    Measurable (fun v : l → ℝ ↦ v a * v b * v c) :=
  ((measurable_pi_apply a).mul (measurable_pi_apply b)).mul (measurable_pi_apply c)

private theorem integrable_mulVec_1 {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n]
    (H : Matrix m n ℝ) {δx : Ω → (n → ℝ)}
    (hInt1 : ∀ i, Integrable (fun ω ↦ δx ω i) μ) (a : m) :
    Integrable (fun ω ↦ (H *ᵥ δx ω) a) μ := by
  simp only [mulVec, dotProduct]
  exact integrable_univ_sum fun k ↦ (hInt1 k).const_mul (H a k)

private theorem integrable_mulVec_2 {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n]
    (H : Matrix m n ℝ) {δx : Ω → (n → ℝ)}
    (hInt2 : ∀ i j, Integrable (fun ω ↦ δx ω i * δx ω j) μ) (a b : m) :
    Integrable (fun ω ↦ (H *ᵥ δx ω) a * (H *ᵥ δx ω) b) μ := by
  have hEq : (fun ω ↦ (H *ᵥ δx ω) a * (H *ᵥ δx ω) b) =
      fun ω ↦ ∑ k₁ : n, ∑ k₂ : n, (H a k₁ * H b k₂) * (δx ω k₁ * δx ω k₂) := by
    ext ω
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    ring
  rw [hEq]
  exact integrable_univ_sum fun k₁ ↦ integrable_univ_sum fun k₂ ↦
    (hInt2 k₁ k₂).const_mul _

private theorem integral_add₃ {_ : MeasurableSpace Ω} (μ : Measure Ω)
    {f₁ f₂ f₃ : Ω → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ ω, (f₁ ω + f₂ ω) + f₃ ω ∂μ) =
      ((∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ)) + (∫ ω, f₃ ω ∂μ) := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ := h₁.add h₂
  rw [integral_add h12 h₃, integral_add h₁ h₂]

private theorem integrable_mulVec_3 {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n]
    (H : Matrix m n ℝ) {δx : Ω → (n → ℝ)}
    (hInt3 : ∀ i j k, Integrable (fun ω ↦ δx ω i * (δx ω j * δx ω k)) μ) (a b c : m) :
    Integrable (fun ω ↦ (H *ᵥ δx ω) a * (H *ᵥ δx ω) b * (H *ᵥ δx ω) c) μ := by
  have hEq : (fun ω ↦ (H *ᵥ δx ω) a * (H *ᵥ δx ω) b * (H *ᵥ δx ω) c) =
      fun ω ↦ ∑ k₁ : n, ∑ k₂ : n, ∑ k₃ : n,
        (H a k₁ * H b k₂ * H c k₃) * (δx ω k₁ * (δx ω k₂ * δx ω k₃)) := by
    ext ω
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
    ring
  rw [hEq]
  exact integrable_univ_sum fun k₁ ↦ integrable_univ_sum fun k₂ ↦
    integrable_univ_sum fun k₃ ↦ (hInt3 k₁ k₂ k₃).const_mul _

private theorem integrable_mulVec_4 {_ : MeasurableSpace Ω} {μ : Measure Ω} [Fintype n]
    (H : Matrix m n ℝ) {δx : Ω → (n → ℝ)}
    (hInt4 : ∀ i j k r, Integrable (fun ω ↦ (δx ω i * δx ω j) * (δx ω k * δx ω r)) μ)
    (a b c d : m) :
    Integrable (fun ω ↦ ((H *ᵥ δx ω) a * (H *ᵥ δx ω) b) *
      ((H *ᵥ δx ω) c * (H *ᵥ δx ω) d)) μ := by
  have hEq : (fun ω ↦ ((H *ᵥ δx ω) a * (H *ᵥ δx ω) b) *
        ((H *ᵥ δx ω) c * (H *ᵥ δx ω) d)) =
      fun ω ↦ ∑ k₁ : n, ∑ k₂ : n, ∑ k₃ : n, ∑ k₄ : n,
        (H a k₁ * H b k₂ * H c k₃ * H d k₄) *
          ((δx ω k₁ * δx ω k₂) * (δx ω k₃ * δx ω k₄)) := by
    ext ω
    simp only [mulVec, dotProduct]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₃ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₄ _ ↦ ?_
    ring
  rw [hEq]
  exact integrable_univ_sum fun k₁ ↦ integrable_univ_sum fun k₂ ↦
    integrable_univ_sum fun k₃ ↦ integrable_univ_sum fun k₄ ↦
      (hInt4 k₁ k₂ k₃ k₄).const_mul _

private theorem indep_integrable_mul_comp {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → (l → ℝ)} {Y : Ω → (m → ℝ)} (hIndep : IndepFun X Y μ)
    {φ : (l → ℝ) → ℝ} {ψ : (m → ℝ) → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hIntX : Integrable (fun ω ↦ φ (X ω)) μ) (hIntY : Integrable (fun ω ↦ ψ (Y ω)) μ) :
    Integrable (fun ω ↦ φ (X ω) * ψ (Y ω)) μ :=
  (hIndep.comp hφ hψ).integrable_mul hIntX hIntY

private theorem indep_integral_mul_comp {_ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → (l → ℝ)} {Y : Ω → (m → ℝ)} (hIndep : IndepFun X Y μ)
    {φ : (l → ℝ) → ℝ} {ψ : (m → ℝ) → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hIntX : Integrable (fun ω ↦ φ (X ω)) μ) (hIntY : Integrable (fun ω ↦ ψ (Y ω)) μ) :
    ∫ ω, φ (X ω) * ψ (Y ω) ∂μ = (∫ ω, φ (X ω) ∂μ) * (∫ ω, ψ (Y ω) ∂μ) :=
  (hIndep.comp hφ hψ).integral_fun_mul_eq_mul_integral
    hIntX.aestronglyMeasurable hIntY.aestronglyMeasurable

/-- The transpose of `skewnessTensor μ X 0` coincides with the raw third-moment matrix
`E[X (X^[2])^T]`. -/
theorem transpose_skewnessTensor_zero {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) :
    (skewnessTensor μ X 0)ᵀ =
      expectMat μ (fun ω ↦ Matrix.vecMulVec (X ω) (vecSq (X ω))) := by
  ext i jk
  simp only [transpose_apply, skewnessTensor_apply, expectMat_apply, Matrix.vecMulVec_apply,
    vecSq_apply, Pi.zero_apply, sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  ring

/-- `kurtosisTensor μ X 0` coincides with the raw fourth-moment matrix `E[X^[2] (X^[2])^T]`. -/
theorem kurtosisTensor_zero {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (X : Ω → (n → ℝ)) :
    kurtosisTensor μ X 0 =
      expectMat μ (fun ω ↦ Matrix.vecMulVec (vecSq (X ω)) (vecSq (X ω))) := by
  ext ij kl
  simp only [kurtosisTensor_apply, expectMat_apply, Matrix.vecMulVec_apply, vecSq_apply,
    Pi.zero_apply, sub_zero]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  ring

/-- For a noise-free linearized measurement deviation `u(ω) = H δx(ω)`, the third-order moment
`E[u (u^[2])^T]` equals `H S_{xxx}^T (H^[2])^T`. -/
theorem expectMat_linearized_cleanCovYY2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype n] (δx : Ω → (n → ℝ)) (H : Matrix m n ℝ)
    (hInt3 : ∀ i j k, Integrable (fun ω ↦ δx ω i * (δx ω j * δx ω k)) μ) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec (H *ᵥ δx ω) (vecSq (H *ᵥ δx ω))) =
      H * (skewnessTensor μ δx 0)ᵀ * (matSq H)ᵀ := by
  rw [transpose_skewnessTensor_zero]
  have hInt3M : ∀ i (jk : n × n),
      Integrable (fun ω ↦ Matrix.vecMulVec (δx ω) (vecSq (δx ω)) i jk) μ :=
    fun i jk ↦ by simpa [Matrix.vecMulVec_apply] using hInt3 i jk.1 jk.2
  have hIntH3 : ∀ i (jk : n × n),
      Integrable (fun ω ↦ (H * Matrix.vecMulVec (δx ω) (vecSq (δx ω))) i jk) μ := by
    intro i jk
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, vecSq_apply]
    exact integrable_univ_sum fun k ↦ (hInt3 k jk.1 jk.2).const_mul (H i k)
  have h1 := mul_expectMat μ H (M := fun ω ↦ Matrix.vecMulVec (δx ω) (vecSq (δx ω))) hInt3M
  have h2 :=
    expectMat_mul μ (M := fun ω ↦ H * Matrix.vecMulVec (δx ω) (vecSq (δx ω))) (matSq H)ᵀ hIntH3
  rw [h1, h2]
  congr 1
  ext ω i jk
  rw [← matSq_mulVec_vecSq H (δx ω)]
  exact congr_fun (congr_fun (vecMulVec_mulVec_mulVec H (matSq H) (δx ω) (vecSq (δx ω))) i) jk

/-- For a noise-free linearized measurement deviation `u(ω) = H δx(ω)`, the fourth-order moment
`E[u^[2] (u^[2])^T]` equals `H^[2] K_{xxxx} (H^[2])^T`. -/
theorem expectMat_linearized_cleanCovY2Y2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype n] (δx : Ω → (n → ℝ)) (H : Matrix m n ℝ)
    (hInt4 : ∀ i j k r,
      Integrable (fun ω ↦ (δx ω i * δx ω j) * (δx ω k * δx ω r)) μ) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec (vecSq (H *ᵥ δx ω)) (vecSq (H *ᵥ δx ω))) =
      matSq H * kurtosisTensor μ δx 0 * (matSq H)ᵀ := by
  rw [kurtosisTensor_zero]
  have hInt4M : ∀ (ij kl : n × n),
      Integrable (fun ω ↦ Matrix.vecMulVec (vecSq (δx ω)) (vecSq (δx ω)) ij kl) μ :=
    fun ij kl ↦ by simpa [Matrix.vecMulVec_apply] using hInt4 ij.1 ij.2 kl.1 kl.2
  have hIntH4 : ∀ (ij : m × m) (ab : n × n),
      Integrable (fun ω ↦ (matSq H * Matrix.vecMulVec (vecSq (δx ω)) (vecSq (δx ω))) ij ab) μ := by
    intro ij ab
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, vecSq_apply]
    exact integrable_univ_sum fun cd ↦ (hInt4 cd.1 cd.2 ab.1 ab.2).const_mul (matSq H ij cd)
  have h1 :=
    mul_expectMat μ (matSq H)
      (M := fun ω ↦ Matrix.vecMulVec (vecSq (δx ω)) (vecSq (δx ω))) hInt4M
  have h2 :=
    expectMat_mul μ (M := fun ω ↦ matSq H * Matrix.vecMulVec (vecSq (δx ω)) (vecSq (δx ω)))
      (matSq H)ᵀ hIntH4
  rw [h1, h2]
  congr 1
  ext ω ij kl
  rw [← matSq_mulVec_vecSq H (δx ω)]
  exact congr_fun (congr_fun
    (vecMulVec_mulVec_mulVec (matSq H) (matSq H) (vecSq (δx ω)) (vecSq (δx ω))) ij) kl

/-- Under a linearized measurement `δy = H δx + η` with independent zero-mean measurement noise `η`,
the state-measurement cross-covariance `E[δx δy^T]` equals `qekfCovXY PxxMinus H = P_{xx}^- H^T`.
-/
theorem expectMat_linearized_covXY {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype n]
    (δx : Ω → (n → ℝ)) (η : Ω → (m → ℝ)) (H : Matrix m n ℝ)
    (hIndep : IndepFun δx η μ)
    (hMeanη : expectVec μ η = 0)
    (hInt1x : ∀ i, Integrable (fun ω ↦ δx ω i) μ)
    (hInt2x : ∀ i j, Integrable (fun ω ↦ δx ω i * δx ω j) μ)
    (hInt1η : ∀ j, Integrable (fun ω ↦ η ω j) μ) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (H *ᵥ δx ω + η ω)) =
      qekfCovXY (expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω))) H := by
  have hIntXη : ∀ i j, Integrable (fun ω ↦ δx ω i * η ω j) μ := fun i j ↦
    indep_integrable_mul_comp hIndep (measurable_coord i) (measurable_coord j)
      (hInt1x i) (hInt1η j)
  have hZeroXη : expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (η ω)) = 0 := by
    ext i j
    simp only [expectMat_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    rw [indep_integral_mul_comp hIndep (measurable_coord i) (measurable_coord j)
      (hInt1x i) (hInt1η j)]
    have hηj : ∫ ω, η ω j ∂μ = 0 := by
      simpa [expectVec_apply] using congr_fun hMeanη j
    rw [hηj, mul_zero]
  have hSplit : ∀ ω, Matrix.vecMulVec (δx ω) (H *ᵥ δx ω + η ω) =
      Matrix.vecMulVec (δx ω) (δx ω) * Hᵀ + Matrix.vecMulVec (δx ω) (η ω) := by
    intro ω
    have h1 := vecMulVec_mulVec_right H (δx ω) (δx ω)
    ext i j
    simp only [Matrix.add_apply, ← h1, Matrix.vecMulVec_apply, Pi.add_apply, mul_add]
  have hAdd : expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (H *ᵥ δx ω + η ω)) =
      expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω) * Hᵀ) +
        expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (η ω)) := by
    ext i j
    simp only [hSplit, expectMat_apply, Matrix.add_apply]
    refine integral_add ?_ (hIntXη i j)
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, transpose_apply]
    exact integrable_univ_sum fun k ↦ (hInt2x i k).mul_const (H j k)
  have hMul := expectMat_mul μ (M := fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω)) Hᵀ hInt2x
  rw [hAdd, hZeroXη, add_zero, ← hMul, qekfCovXY_def]

/-- Under a linearized measurement `δy = H δx + η` with independent zero-mean state deviation `δx`
and measurement noise `η`, the state-to-squared-measurement cross-covariance `E[δx (δy^[2])^T]`
equals `qekfCovXY2 (skewnessTensor μ δx 0) H = S_{xxx}^T (H^[2])^T`. -/
theorem expectMat_linearized_covXY2 {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype n]
    (δx : Ω → (n → ℝ)) (η : Ω → (m → ℝ)) (H : Matrix m n ℝ)
    (hIndep : IndepFun δx η μ)
    (hMeanX : expectVec μ δx = 0)
    (hMeanη : expectVec μ η = 0)
    (hInt1x : ∀ i, Integrable (fun ω ↦ δx ω i) μ)
    (hInt2x : ∀ i j, Integrable (fun ω ↦ δx ω i * δx ω j) μ)
    (hInt3x : ∀ i j k, Integrable (fun ω ↦ δx ω i * (δx ω j * δx ω k)) μ)
    (hInt1η : ∀ j, Integrable (fun ω ↦ η ω j) μ)
    (hInt2η : ∀ j k, Integrable (fun ω ↦ η ω j * η ω k) μ) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (vecSq (H *ᵥ δx ω + η ω))) =
      qekfCovXY2 (skewnessTensor μ δx 0) H := by
  have hClean :
      expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (vecSq (H *ᵥ δx ω))) =
        qekfCovXY2 (skewnessTensor μ δx 0) H := by
    rw [qekfCovXY2_def, transpose_skewnessTensor_zero]
    have hIntM : ∀ i (jk : n × n),
        Integrable (fun ω ↦ Matrix.vecMulVec (δx ω) (vecSq (δx ω)) i jk) μ :=
      fun i jk ↦ by simpa [Matrix.vecMulVec_apply] using hInt3x i jk.1 jk.2
    rw [expectMat_mul μ (M := fun ω ↦ Matrix.vecMulVec (δx ω) (vecSq (δx ω))) (matSq H)ᵀ hIntM]
    congr 1
    ext ω i jk
    rw [← matSq_mulVec_vecSq H (δx ω)]
    exact congr_fun (congr_fun (vecMulVec_mulVec_right (matSq H) (δx ω) (vecSq (δx ω))) i) jk
  rw [← hClean]
  have hMeasXU : ∀ i a, Measurable (fun v : n → ℝ ↦ v i * (H *ᵥ v) a) := fun i a ↦
    (measurable_coord i).mul ((measurable_coord a).comp (measurable_mulVec H))
  have hIntXU : ∀ i a, Integrable (fun ω ↦ δx ω i * (H *ᵥ δx ω) a) μ := by
    intro i a
    have hEq : (fun ω ↦ δx ω i * (H *ᵥ δx ω) a) =
        fun ω ↦ ∑ k : n, H a k * (δx ω i * δx ω k) := by
      ext ω
      simp only [mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hEq]
    exact integrable_univ_sum fun k ↦ (hInt2x i k).const_mul (H a k)
  have hIntXUU : ∀ i a b, Integrable (fun ω ↦ δx ω i * ((H *ᵥ δx ω) a * (H *ᵥ δx ω) b)) μ := by
    intro i a b
    have hEq : (fun ω ↦ δx ω i * ((H *ᵥ δx ω) a * (H *ᵥ δx ω) b)) =
        fun ω ↦ ∑ k₁ : n, ∑ k₂ : n, (H a k₁ * H b k₂) * (δx ω i * (δx ω k₁ * δx ω k₂)) := by
      ext ω
      simp only [mulVec, dotProduct]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      ring
    rw [hEq]
    exact integrable_univ_sum fun k₁ ↦ integrable_univ_sum fun k₂ ↦
      (hInt3x i k₁ k₂).const_mul _
  ext i jk
  simp only [expectMat_apply, Matrix.vecMulVec_apply, vecSq_apply, Pi.add_apply]
  have hExpand : ∀ ω,
      δx ω i * (((H *ᵥ δx ω) jk.1 + η ω jk.1) * ((H *ᵥ δx ω) jk.2 + η ω jk.2)) =
        (δx ω i * ((H *ᵥ δx ω) jk.1 * (H *ᵥ δx ω) jk.2) +
          (δx ω i * (H *ᵥ δx ω) jk.1) * η ω jk.2) +
          ((δx ω i * (H *ᵥ δx ω) jk.2) * η ω jk.1 +
            δx ω i * (η ω jk.1 * η ω jk.2)) := by
    intro ω
    ring
  simp_rw [hExpand]
  have h1 := hIntXUU i jk.1 jk.2
  have h2 := indep_integrable_mul_comp hIndep (hMeasXU i jk.1) (measurable_coord jk.2)
    (hIntXU i jk.1) (hInt1η jk.2)
  have h3 := indep_integrable_mul_comp hIndep (hMeasXU i jk.2) (measurable_coord jk.1)
    (hIntXU i jk.2) (hInt1η jk.1)
  have h4 := indep_integrable_mul_comp hIndep (measurable_coord i) (measurable_coord₂ jk.1 jk.2)
    (hInt1x i) (hInt2η jk.1 jk.2)
  rw [integral_add₄ μ h1 h2 h3 h4,
    indep_integral_mul_comp hIndep (hMeasXU i jk.1) (measurable_coord jk.2)
      (hIntXU i jk.1) (hInt1η jk.2),
    indep_integral_mul_comp hIndep (hMeasXU i jk.2) (measurable_coord jk.1)
      (hIntXU i jk.2) (hInt1η jk.1),
    indep_integral_mul_comp hIndep (measurable_coord i) (measurable_coord₂ jk.1 jk.2)
      (hInt1x i) (hInt2η jk.1 jk.2)]
  have hXi : ∫ ω, δx ω i ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanX i
  have hη1 : ∫ ω, η ω jk.1 ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanη jk.1
  have hη2 : ∫ ω, η ω jk.2 ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanη jk.2
  rw [hXi, hη1, hη2]
  ring

/-- Under a linearized measurement `δy = H δx + η` with independent zero-mean measurement noise `η`,
the measurement covariance `E[δy δy^T]` equals `qekfCovYY PxxMinus H Pη = H P_{xx}^- H^T + P_{ηη}`.
-/
theorem expectMat_linearized_covYY {_ : MeasurableSpace Ω} (μ : Measure Ω) [Fintype n]
    (δx : Ω → (n → ℝ)) (η : Ω → (m → ℝ)) (H : Matrix m n ℝ)
    (hIndep : IndepFun δx η μ)
    (hMeanη : expectVec μ η = 0)
    (hInt1x : ∀ i, Integrable (fun ω ↦ δx ω i) μ)
    (hInt2x : ∀ i j, Integrable (fun ω ↦ δx ω i * δx ω j) μ)
    (hInt1η : ∀ j, Integrable (fun ω ↦ η ω j) μ)
    (hInt2η : ∀ i j, Integrable (fun ω ↦ η ω i * η ω j) μ) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec (H *ᵥ δx ω + η ω) (H *ᵥ δx ω + η ω)) =
      qekfCovYY (expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω))) H
        (expectMat μ (fun ω ↦ Matrix.vecMulVec (η ω) (η ω))) := by
  have hIndepU : IndepFun (fun ω ↦ H *ᵥ δx ω) η μ :=
    hIndep.comp (measurable_mulVec H) measurable_id
  have hInt1u : ∀ a, Integrable (fun ω ↦ (H *ᵥ δx ω) a) μ := integrable_mulVec_1 H hInt1x
  have hInt2u : ∀ a b, Integrable (fun ω ↦ (H *ᵥ δx ω) a * (H *ᵥ δx ω) b) μ :=
    integrable_mulVec_2 H hInt2x
  have hIntHX : ∀ i j, Integrable (fun ω ↦ (H * Matrix.vecMulVec (δx ω) (δx ω)) i j) μ := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    exact integrable_univ_sum fun k ↦ (hInt2x k j).const_mul (H i k)
  have hClean : expectMat μ (fun ω ↦ Matrix.vecMulVec (H *ᵥ δx ω) (H *ᵥ δx ω)) =
      qekfCleanCovYY (expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω))) H := by
    rw [qekfCleanCovYY_def]
    have h1 := mul_expectMat μ H (M := fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω)) hInt2x
    have h2 := expectMat_mul μ (M := fun ω ↦ H * Matrix.vecMulVec (δx ω) (δx ω)) Hᵀ hIntHX
    rw [h1, h2]
    congr 1
    ext ω i j
    exact congr_fun (congr_fun (vecMulVec_mulVec_mulVec H H (δx ω) (δx ω)) i) j
  rw [qekfCovYY_def, ← hClean]
  ext i j
  simp only [expectMat_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply]
  have hExpand : ∀ ω, ((H *ᵥ δx ω) i + η ω i) * ((H *ᵥ δx ω) j + η ω j) =
      ((H *ᵥ δx ω) i * (H *ᵥ δx ω) j + η ω i * η ω j) +
        ((H *ᵥ δx ω) i * η ω j + (H *ᵥ δx ω) j * η ω i) := by
    intro ω
    ring
  simp_rw [hExpand]
  have hUη1 := indep_integrable_mul_comp hIndepU (measurable_coord i) (measurable_coord j)
    (hInt1u i) (hInt1η j)
  have hUη2 := indep_integrable_mul_comp hIndepU (measurable_coord j) (measurable_coord i)
    (hInt1u j) (hInt1η i)
  rw [integral_add₄ μ (hInt2u i j) (hInt2η i j) hUη1 hUη2,
    indep_integral_mul_comp hIndepU (measurable_coord i) (measurable_coord j)
      (hInt1u i) (hInt1η j),
    indep_integral_mul_comp hIndepU (measurable_coord j) (measurable_coord i)
      (hInt1u j) (hInt1η i)]
  have hηi : ∫ ω, η ω i ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanη i
  have hηj : ∫ ω, η ω j ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanη j
  rw [hηi, hηj]
  ring

/-- Under a linearized measurement `δy = H δx + η` with independent zero-mean state deviation `δx`
and measurement noise `η`, the third-order measurement moment `E[δy (δy^[2])^T]` equals
`qekfCovYY2 (skewnessTensor μ δx 0) H (skewnessTensor μ η 0) = H S_{xxx}^T (H^[2])^T + S_{ηηη}^T`.
-/
theorem expectMat_linearized_covYY2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype n] (δx : Ω → (n → ℝ)) (η : Ω → (m → ℝ)) (H : Matrix m n ℝ)
    (hIndep : IndepFun δx η μ)
    (hMeanX : expectVec μ δx = 0)
    (hMeanη : expectVec μ η = 0)
    (hInt1x : ∀ i, Integrable (fun ω ↦ δx ω i) μ)
    (hInt2x : ∀ i j, Integrable (fun ω ↦ δx ω i * δx ω j) μ)
    (hInt3x : ∀ i j k, Integrable (fun ω ↦ δx ω i * (δx ω j * δx ω k)) μ)
    (hInt1η : ∀ j, Integrable (fun ω ↦ η ω j) μ)
    (hInt2η : ∀ j k, Integrable (fun ω ↦ η ω j * η ω k) μ)
    (hInt3η : ∀ i j k, Integrable (fun ω ↦ η ω i * (η ω j * η ω k)) μ) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec (H *ᵥ δx ω + η ω) (vecSq (H *ᵥ δx ω + η ω))) =
      qekfCovYY2 (skewnessTensor μ δx 0) H (skewnessTensor μ η 0) := by
  have hIndepU : IndepFun (fun ω ↦ H *ᵥ δx ω) η μ :=
    hIndep.comp (measurable_mulVec H) measurable_id
  have hMeanU : expectVec μ (fun ω ↦ H *ᵥ δx ω) = 0 := by
    rw [← mulVec_expectVec μ H hInt1x, hMeanX, mulVec_zero]
  have hInt1u := integrable_mulVec_1 H hInt1x
  have hInt2u := integrable_mulVec_2 H hInt2x
  have hInt3u : ∀ a b c,
      Integrable (fun ω ↦ (H *ᵥ δx ω) a * ((H *ᵥ δx ω) b * (H *ᵥ δx ω) c)) μ := by
    intro a b c
    simpa [mul_assoc] using integrable_mulVec_3 H hInt3x a b c
  rw [qekfCovYY2_def, ← expectMat_linearized_cleanCovYY2 μ δx H hInt3x,
    transpose_skewnessTensor_zero]
  ext i jk
  simp only [expectMat_apply, Matrix.add_apply, Matrix.vecMulVec_apply, vecSq_apply, Pi.add_apply]
  let u (ω : Ω) : m → ℝ := H *ᵥ δx ω
  let pureTerm (ω : Ω) : ℝ :=
    u ω i * (u ω jk.1 * u ω jk.2) + η ω i * (η ω jk.1 * η ω jk.2)
  let cross21 (ω : Ω) : ℝ :=
    ((u ω i * u ω jk.1) * η ω jk.2 + (u ω i * u ω jk.2) * η ω jk.1) +
      (u ω jk.1 * u ω jk.2) * η ω i
  let cross12 (ω : Ω) : ℝ :=
    (u ω i * (η ω jk.1 * η ω jk.2) + u ω jk.1 * (η ω i * η ω jk.2)) +
      u ω jk.2 * (η ω i * η ω jk.1)
  have hExpand : ∀ ω,
      (u ω i + η ω i) * ((u ω jk.1 + η ω jk.1) * (u ω jk.2 + η ω jk.2)) =
        pureTerm ω + (cross21 ω + cross12 ω) := by
    intro ω
    dsimp only [pureTerm, cross21, cross12]
    ring
  change ∫ ω, (u ω i + η ω i) * ((u ω jk.1 + η ω jk.1) * (u ω jk.2 + η ω jk.2)) ∂μ =
    (∫ ω, u ω i * (u ω jk.1 * u ω jk.2) ∂μ) + ∫ ω, η ω i * (η ω jk.1 * η ω jk.2) ∂μ
  simp_rw [hExpand]
  have hInt21_1 := indep_integrable_mul_comp hIndepU (measurable_coord₂ i jk.1)
    (measurable_coord jk.2) (hInt2u i jk.1) (hInt1η jk.2)
  have hInt21_2 := indep_integrable_mul_comp hIndepU (measurable_coord₂ i jk.2)
    (measurable_coord jk.1) (hInt2u i jk.2) (hInt1η jk.1)
  have hInt21_3 := indep_integrable_mul_comp hIndepU (measurable_coord₂ jk.1 jk.2)
    (measurable_coord i) (hInt2u jk.1 jk.2) (hInt1η i)
  have hInt12_1 := indep_integrable_mul_comp hIndepU (measurable_coord i)
    (measurable_coord₂ jk.1 jk.2) (hInt1u i) (hInt2η jk.1 jk.2)
  have hInt12_2 := indep_integrable_mul_comp hIndepU (measurable_coord jk.1)
    (measurable_coord₂ i jk.2) (hInt1u jk.1) (hInt2η i jk.2)
  have hInt12_3 := indep_integrable_mul_comp hIndepU (measurable_coord jk.2)
    (measurable_coord₂ i jk.1) (hInt1u jk.2) (hInt2η i jk.1)
  have hIntPure : Integrable pureTerm μ := (hInt3u i jk.1 jk.2).add (hInt3η i jk.1 jk.2)
  have hInt21 : Integrable cross21 μ := (hInt21_1.add hInt21_2).add hInt21_3
  have hInt12 : Integrable cross12 μ := (hInt12_1.add hInt12_2).add hInt12_3
  have hIntCross : Integrable (fun ω ↦ cross21 ω + cross12 ω) μ := hInt21.add hInt12
  rw [integral_add hIntPure hIntCross, integral_add hInt21 hInt12]
  have hZero21 : ∫ ω, cross21 ω ∂μ = 0 := by
    dsimp only [cross21, u]
    rw [integral_add₃ μ hInt21_1 hInt21_2 hInt21_3,
      indep_integral_mul_comp hIndepU (measurable_coord₂ i jk.1) (measurable_coord jk.2)
        (hInt2u i jk.1) (hInt1η jk.2),
      indep_integral_mul_comp hIndepU (measurable_coord₂ i jk.2) (measurable_coord jk.1)
        (hInt2u i jk.2) (hInt1η jk.1),
      indep_integral_mul_comp hIndepU (measurable_coord₂ jk.1 jk.2) (measurable_coord i)
        (hInt2u jk.1 jk.2) (hInt1η i)]
    have hηi : ∫ ω, η ω i ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanη i
    have hη1 : ∫ ω, η ω jk.1 ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanη jk.1
    have hη2 : ∫ ω, η ω jk.2 ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanη jk.2
    rw [hηi, hη1, hη2]
    ring
  have hZero12 : ∫ ω, cross12 ω ∂μ = 0 := by
    dsimp only [cross12, u]
    rw [integral_add₃ μ hInt12_1 hInt12_2 hInt12_3,
      indep_integral_mul_comp hIndepU (measurable_coord i) (measurable_coord₂ jk.1 jk.2)
        (hInt1u i) (hInt2η jk.1 jk.2),
      indep_integral_mul_comp hIndepU (measurable_coord jk.1) (measurable_coord₂ i jk.2)
        (hInt1u jk.1) (hInt2η i jk.2),
      indep_integral_mul_comp hIndepU (measurable_coord jk.2) (measurable_coord₂ i jk.1)
        (hInt1u jk.2) (hInt2η i jk.1)]
    have hui : ∫ ω, u ω i ∂μ = 0 := by simpa [u, expectVec_apply] using congr_fun hMeanU i
    have hu1 : ∫ ω, u ω jk.1 ∂μ = 0 := by simpa [u, expectVec_apply] using congr_fun hMeanU jk.1
    have hu2 : ∫ ω, u ω jk.2 ∂μ = 0 := by simpa [u, expectVec_apply] using congr_fun hMeanU jk.2
    rw [hui, hu1, hu2]
    ring
  rw [hZero21, hZero12, add_zero, add_zero]
  exact integral_add (hInt3u i jk.1 jk.2) (hInt3η i jk.1 jk.2)

/-- Under statistical independence (`IndepFun u η μ`), zero means (`E[u] = 0`, `E[η] = 0`), and
separate 1st–4th moment integrability of `u` and `η`, the expected fourth-order outer product
`E[(u + η)^[2] ((u + η)^[2])^T]` equals `additiveNoiseCovY2Y2 PyyBar Py2y2Bar Pη Kη`. -/
theorem expectMat_vecMulVec_vecSq_add {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype m] [DecidableEq m]
    (u η : Ω → (m → ℝ))
    (hIndep : IndepFun u η μ)
    (hMeanU : expectVec μ u = 0)
    (hMeanη : expectVec μ η = 0)
    (hInt1u : ∀ a, Integrable (fun ω ↦ u ω a) μ)
    (hInt2u : ∀ a b, Integrable (fun ω ↦ u ω a * u ω b) μ)
    (hInt3u : ∀ a b c, Integrable (fun ω ↦ u ω a * u ω b * u ω c) μ)
    (hInt4u : ∀ a b c d, Integrable (fun ω ↦ (u ω a * u ω b) * (u ω c * u ω d)) μ)
    (hInt1η : ∀ a, Integrable (fun ω ↦ η ω a) μ)
    (hInt2η : ∀ a b, Integrable (fun ω ↦ η ω a * η ω b) μ)
    (hInt3η : ∀ a b c, Integrable (fun ω ↦ η ω a * η ω b * η ω c) μ)
    (hInt4η : ∀ a b c d, Integrable (fun ω ↦ (η ω a * η ω b) * (η ω c * η ω d)) μ) :
    expectMat μ (fun ω ↦ Matrix.vecMulVec (vecSq (u ω + η ω)) (vecSq (u ω + η ω))) =
      additiveNoiseCovY2Y2
        (expectMat μ (fun ω ↦ Matrix.vecMulVec (u ω) (u ω)))
        (kurtosisTensor μ u 0)
        (expectMat μ (fun ω ↦ Matrix.vecMulVec (η ω) (η ω)))
        (kurtosisTensor μ η 0) := by
  have hPyy : (expectMat μ (fun ω ↦ Matrix.vecMulVec (u ω) (u ω))).IsSymm := by
    ext i j
    simp [transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hPη : (expectMat μ (fun ω ↦ Matrix.vecMulVec (η ω) (η ω))).IsSymm := by
    ext i j
    simp [transpose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hInt22 : ∀ a b c d, Integrable (fun ω ↦ (u ω a * u ω b) * (η ω c * η ω d)) μ :=
    fun a b c d ↦ indep_integrable_mul_comp hIndep (measurable_coord₂ a b)
      (measurable_coord₂ c d) (hInt2u a b) (hInt2η c d)
  have hInt31 : ∀ a b c d, Integrable (fun ω ↦ (u ω a * u ω b * u ω c) * η ω d) μ :=
    fun a b c d ↦ indep_integrable_mul_comp hIndep (measurable_coord₃ a b c)
      (measurable_coord d) (hInt3u a b c) (hInt1η d)
  have hInt13 : ∀ a b c d, Integrable (fun ω ↦ u ω a * (η ω b * η ω c * η ω d)) μ :=
    fun a b c d ↦ indep_integrable_mul_comp hIndep (measurable_coord a)
      (measurable_coord₃ b c d) (hInt1u a) (hInt3η b c d)
  have h22 : ∀ a b c d,
      ∫ ω, (u ω a * u ω b) * (η ω c * η ω d) ∂μ =
        expectMat μ (fun ω ↦ Matrix.vecMulVec (u ω) (u ω)) a b *
          expectMat μ (fun ω ↦ Matrix.vecMulVec (η ω) (η ω)) c d := by
    intro a b c d
    simpa [expectMat_apply, Matrix.vecMulVec_apply] using
      indep_integral_mul_comp hIndep (measurable_coord₂ a b) (measurable_coord₂ c d)
        (hInt2u a b) (hInt2η c d)
  have h31 : ∀ a b c d, ∫ ω, (u ω a * u ω b * u ω c) * η ω d ∂μ = 0 := by
    intro a b c d
    rw [indep_integral_mul_comp hIndep (measurable_coord₃ a b c) (measurable_coord d)
      (hInt3u a b c) (hInt1η d)]
    have hηd : ∫ ω, η ω d ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanη d
    rw [hηd, mul_zero]
  have h13 : ∀ a b c d, ∫ ω, u ω a * (η ω b * η ω c * η ω d) ∂μ = 0 := by
    intro a b c d
    rw [indep_integral_mul_comp hIndep (measurable_coord a) (measurable_coord₃ b c d)
      (hInt1u a) (hInt3η b c d)]
    have hua : ∫ ω, u ω a ∂μ = 0 := by simpa [expectVec_apply] using congr_fun hMeanU a
    rw [hua, zero_mul]
  rw [kurtosisTensor_zero, kurtosisTensor_zero]
  ext ij kl
  rw [expectMat_apply, additiveNoiseCovY2Y2_apply_of_isSymm _ _ hPyy hPη]
  let evenA (ω : Ω) : ℝ :=
    ((u ω ij.1 * u ω ij.2) * (u ω kl.1 * u ω kl.2) +
      (η ω ij.1 * η ω ij.2) * (η ω kl.1 * η ω kl.2)) +
      ((u ω ij.1 * u ω kl.1) * (η ω ij.2 * η ω kl.2) +
      (u ω ij.1 * u ω kl.2) * (η ω ij.2 * η ω kl.1))
  let evenB (ω : Ω) : ℝ :=
    ((u ω ij.2 * u ω kl.2) * (η ω ij.1 * η ω kl.1) +
      (u ω ij.2 * u ω kl.1) * (η ω ij.1 * η ω kl.2)) +
      ((u ω ij.1 * u ω ij.2) * (η ω kl.1 * η ω kl.2) +
      (u ω kl.1 * u ω kl.2) * (η ω ij.1 * η ω ij.2))
  have hExpand : ∀ ω,
      Matrix.vecMulVec (vecSq (u ω + η ω)) (vecSq (u ω + η ω)) ij kl =
        (evenA ω + evenB ω) +
          (vecSqAddOdd31 (u ω) (η ω) ij kl + vecSqAddOdd13 (u ω) (η ω) ij kl) := by
    intro ω
    simp only [evenA, evenB, vecSqAddOdd31_apply, vecSqAddOdd13_apply, Matrix.vecMulVec_apply,
      vecSq_apply, Pi.add_apply]
    ring
  have hIntEvenA : Integrable evenA μ :=
    ((hInt4u ij.1 ij.2 kl.1 kl.2).add (hInt4η ij.1 ij.2 kl.1 kl.2)).add
      ((hInt22 ij.1 kl.1 ij.2 kl.2).add (hInt22 ij.1 kl.2 ij.2 kl.1))
  have hIntEvenB : Integrable evenB μ :=
    ((hInt22 ij.2 kl.2 ij.1 kl.1).add (hInt22 ij.2 kl.1 ij.1 kl.2)).add
      ((hInt22 ij.1 ij.2 kl.1 kl.2).add (hInt22 kl.1 kl.2 ij.1 ij.2))
  have hIntOdd31 : Integrable (fun ω ↦ vecSqAddOdd31 (u ω) (η ω) ij kl) μ := by
    simp only [vecSqAddOdd31_apply]
    exact ((hInt31 ij.1 ij.2 kl.1 kl.2).add (hInt31 ij.1 ij.2 kl.2 kl.1)).add
      ((hInt31 ij.1 kl.1 kl.2 ij.2).add (hInt31 ij.2 kl.1 kl.2 ij.1))
  have hIntOdd13 : Integrable (fun ω ↦ vecSqAddOdd13 (u ω) (η ω) ij kl) μ := by
    simp only [vecSqAddOdd13_apply]
    exact ((hInt13 kl.1 ij.1 ij.2 kl.2).add (hInt13 kl.2 ij.1 ij.2 kl.1)).add
      ((hInt13 ij.1 ij.2 kl.1 kl.2).add (hInt13 ij.2 ij.1 kl.1 kl.2))
  simp_rw [hExpand]
  rw [integral_add₄ μ hIntEvenA hIntEvenB hIntOdd31 hIntOdd13]
  dsimp only [evenA, evenB]
  simp only [vecSqAddOdd31_apply, vecSqAddOdd13_apply]
  rw [integral_add₄ μ (hInt4u ij.1 ij.2 kl.1 kl.2) (hInt4η ij.1 ij.2 kl.1 kl.2)
      (hInt22 ij.1 kl.1 ij.2 kl.2) (hInt22 ij.1 kl.2 ij.2 kl.1),
    integral_add₄ μ (hInt22 ij.2 kl.2 ij.1 kl.1) (hInt22 ij.2 kl.1 ij.1 kl.2)
      (hInt22 ij.1 ij.2 kl.1 kl.2) (hInt22 kl.1 kl.2 ij.1 ij.2),
    integral_add₄ μ (hInt31 ij.1 ij.2 kl.1 kl.2) (hInt31 ij.1 ij.2 kl.2 kl.1)
      (hInt31 ij.1 kl.1 kl.2 ij.2) (hInt31 ij.2 kl.1 kl.2 ij.1),
    integral_add₄ μ (hInt13 kl.1 ij.1 ij.2 kl.2) (hInt13 kl.2 ij.1 ij.2 kl.1)
      (hInt13 ij.1 ij.2 kl.1 kl.2) (hInt13 ij.2 ij.1 kl.1 kl.2),
    h22, h22, h22, h22, h22, h22, h31, h31, h31, h31, h13, h13, h13, h13]
  simp only [expectMat_apply, Matrix.vecMulVec_apply, vecSq_apply]
  ring

/-- Under a linearized measurement `δy = H δx + η` with independent zero-mean state deviation `δx`
and measurement noise `η`, the fourth-order measurement moment `E[δy^[2] (δy^[2])^T]` equals the
8-term QEKF formula `qekfCovY2Y2 PxxMinus (kurtosisTensor μ δx 0) H Pη (kurtosisTensor μ η 0)`. -/
theorem expectMat_linearized_covY2Y2 {_ : MeasurableSpace Ω} (μ : Measure Ω)
    [Fintype n] [Fintype m] [DecidableEq m]
    (δx : Ω → (n → ℝ)) (η : Ω → (m → ℝ)) (H : Matrix m n ℝ)
    (hIndep : IndepFun δx η μ)
    (hMeanX : expectVec μ δx = 0)
    (hMeanη : expectVec μ η = 0)
    (hInt1x : ∀ i, Integrable (fun ω ↦ δx ω i) μ)
    (hInt2x : ∀ i j, Integrable (fun ω ↦ δx ω i * δx ω j) μ)
    (hInt3x : ∀ i j k, Integrable (fun ω ↦ δx ω i * (δx ω j * δx ω k)) μ)
    (hInt4x : ∀ i j k r,
      Integrable (fun ω ↦ (δx ω i * δx ω j) * (δx ω k * δx ω r)) μ)
    (hInt1η : ∀ a, Integrable (fun ω ↦ η ω a) μ)
    (hInt2η : ∀ a b, Integrable (fun ω ↦ η ω a * η ω b) μ)
    (hInt3η : ∀ a b c, Integrable (fun ω ↦ η ω a * η ω b * η ω c) μ)
    (hInt4η : ∀ a b c d, Integrable (fun ω ↦ (η ω a * η ω b) * (η ω c * η ω d)) μ) :
    expectMat μ
        (fun ω ↦ Matrix.vecMulVec (vecSq (H *ᵥ δx ω + η ω)) (vecSq (H *ᵥ δx ω + η ω))) =
      qekfCovY2Y2
        (expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω)))
        (kurtosisTensor μ δx 0) H
        (expectMat μ (fun ω ↦ Matrix.vecMulVec (η ω) (η ω)))
        (kurtosisTensor μ η 0) := by
  have hIndepU : IndepFun (fun ω ↦ H *ᵥ δx ω) η μ :=
    hIndep.comp (measurable_mulVec H) measurable_id
  have hMeanU : expectVec μ (fun ω ↦ H *ᵥ δx ω) = 0 := by
    rw [← mulVec_expectVec μ H hInt1x, hMeanX, mulVec_zero]
  have hIntHX : ∀ i j, Integrable (fun ω ↦ (H * Matrix.vecMulVec (δx ω) (δx ω)) i j) μ := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    exact integrable_univ_sum fun k ↦ (hInt2x k j).const_mul (H i k)
  have hCleanYY :
      expectMat μ (fun ω ↦ Matrix.vecMulVec (H *ᵥ δx ω) (H *ᵥ δx ω)) =
        qekfCleanCovYY (expectMat μ (fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω))) H := by
    rw [qekfCleanCovYY_def]
    have h1 := mul_expectMat μ H (M := fun ω ↦ Matrix.vecMulVec (δx ω) (δx ω)) hInt2x
    have h2 := expectMat_mul μ (M := fun ω ↦ H * Matrix.vecMulVec (δx ω) (δx ω)) Hᵀ hIntHX
    rw [h1, h2]
    congr 1
    ext ω i j
    exact congr_fun (congr_fun (vecMulVec_mulVec_mulVec H H (δx ω) (δx ω)) i) j
  have hCleanY2Y2 :
      kurtosisTensor μ (fun ω ↦ H *ᵥ δx ω) 0 =
        matSq H * kurtosisTensor μ δx 0 * (matSq H)ᵀ := by
    rw [kurtosisTensor_zero]
    exact expectMat_linearized_cleanCovY2Y2 μ δx H hInt4x
  rw [qekfCovY2Y2_eq_additiveNoiseCovY2Y2, ← hCleanYY, ← hCleanY2Y2]
  exact expectMat_vecMulVec_vecSq_add μ (fun ω ↦ H *ᵥ δx ω) η hIndepU hMeanU hMeanη
    (integrable_mulVec_1 H hInt1x) (integrable_mulVec_2 H hInt2x)
    (integrable_mulVec_3 H hInt3x) (integrable_mulVec_4 H hInt4x)
    hInt1η hInt2η hInt3η hInt4η

end Papers.arxiv_2506_06256

end
