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

public import PaperLib.Probability.MarkovProcess.UnscentedFilter
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Papers.arxiv_2506_06256.Defs
public import Papers.arxiv_2506_06256.OptimalQuadraticEstimator

/-!
# The Quadratic Unscented Kalman Filter (QUKF), General Quadratic Updates, and Applications

This module formalizes Section V (The Quadratic Unscented Kalman Filter), Section VI
(Generalization to Quadratic Updates), and Section VII (Numerical Applications: Scalar Problem and
Clohessy–Wiltshire Relative Motion with Non-Gaussian Measurement Noise) of `arXiv:2506.06256v1`.
Unscented Transformation sigma-point indexing, spread-matrix square roots (`Matrix.IsLeftSqrt`),
sigma-point generation, mean weights, and affine moment-matching results are built directly on the
canonical carriers in `PaperLib.Probability.MarkovProcess.UnscentedFilter`.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_06256.SigmaIdx`: Canonical index type
  `ProbabilityTheory.SigmaPointIdx (Fin n)` for the `2n + 1` sigma points of an `n`-dimensional
  state vector.
* `Papers.arxiv_2506_06256.utLambda`, `Papers.arxiv_2506_06256.utSigmaPoints`,
  `Papers.arxiv_2506_06256.utMeanWeight`, `Papers.arxiv_2506_06256.utCovWeight`:
  Unscented Transformation scaling parameter, sigma-point generator
  (`ProbabilityTheory.ukfSigmaPoint`), mean weights (`ProbabilityTheory.ukfWeight`), and
  QUKF covariance weights.
* `Papers.arxiv_2506_06256.sum_utMeanWeight_eq_one`,
  `Papers.arxiv_2506_06256.sum_utCovWeight_eq`,
  `Papers.arxiv_2506_06256.utSigmaPoints_weighted_mean`,
  `Papers.arxiv_2506_06256.utSigmaPoints_weighted_cov`,
  `Papers.arxiv_2506_06256.utSigmaPoints_weighted_skewness_eq_zero`: Exact recovery of the
  weight sums, state mean, state covariance `P_{xx}` (under `Matrix.IsLeftSqrt`), and zero prior
  state skewness from the symmetric sigma-point ensemble.
* `Papers.arxiv_2506_06256.qukfPropagateSigma`, `Papers.arxiv_2506_06256.qukfPredictMean`,
  `Papers.arxiv_2506_06256.qukfPredictCov`, `Papers.arxiv_2506_06256.qukfTransformMeasSigma`,
  `Papers.arxiv_2506_06256.qukfPredictMeasMean`, `Papers.arxiv_2506_06256.qukfStateDev`,
  `Papers.arxiv_2506_06256.qukfMeasDev`, `Papers.arxiv_2506_06256.qukfMeasDevSq`,
  `Papers.arxiv_2506_06256.qukfCovXY`, `Papers.arxiv_2506_06256.qukfCovXY2`,
  `Papers.arxiv_2506_06256.qukfCleanCovYY`, `Papers.arxiv_2506_06256.qukfCleanCovYY2`,
  `Papers.arxiv_2506_06256.qukfCleanCovY2Y2`, `Papers.arxiv_2506_06256.qukfCovYY`,
  `Papers.arxiv_2506_06256.qukfCovYY2`, `Papers.arxiv_2506_06256.qukfCovY2Y2`,
  `Papers.arxiv_2506_06256.qukfPredictMean_linear`,
  `Papers.arxiv_2506_06256.qukfPredictCov_linear`: QUKF prediction and measurement update moment
  equations (reusing `additiveNoiseCovY2Y2` and exact linear-dynamics propagation).
* `Papers.arxiv_2506_06256.arctan_add_arctan_lt_two_arctan_one`,
  `Papers.arxiv_2506_06256.scalarQUKFCovXY2_lt_zero`,
  `Papers.arxiv_2506_06256.scalarQUKFCovXY2_ne_zero`,
  `Papers.arxiv_2506_06256.qukfPredictMeasMean_scalarArctan`,
  `Papers.arxiv_2506_06256.qukfCovXY2_scalarArctan`,
  `Papers.arxiv_2506_06256.qukfCovXY2_scalarArctan_ne_zero`,
  `Papers.arxiv_2506_06256.qukfCovXY2_scalarArctan_lt_zero`,
  `Papers.arxiv_2506_06256.hasFDerivAt_scalarArctan`: Strict concavity inequality for
  `arctan(1 ± c)`, direct wiring of the scalar arctangent benchmark to `utSigmaPoints`,
  `qukfPredictMeasMean`, and `qukfCovXY2`, and the exact measurement Fréchet derivative.
* `Papers.arxiv_2506_06256.cwMeanMotion`, `Papers.arxiv_2506_06256.cwAcceleration`,
  `Papers.arxiv_2506_06256.cwStateMatrix`, `Papers.arxiv_2506_06256.cwStateMatrix_mulVec`,
  `Papers.arxiv_2506_06256.cwInitialPos`, `Papers.arxiv_2506_06256.cwInitialVel`,
  `Papers.arxiv_2506_06256.cwInitialCov`, `Papers.arxiv_2506_06256.cwInitialCov_posDef`,
  `Papers.arxiv_2506_06256.cwAngleMeas`, `Papers.arxiv_2506_06256.table1NoiseVal`,
  `Papers.arxiv_2506_06256.table1NoiseProb`, `Papers.arxiv_2506_06256.table1NoiseMeasure`,
  `Papers.arxiv_2506_06256.isProbabilityMeasure_table1NoiseMeasure`,
  `Papers.arxiv_2506_06256.expectVec_table1NoiseMeasure`,
  `Papers.arxiv_2506_06256.covYY_table1NoiseMeasure`,
  `Papers.arxiv_2506_06256.skewnessTensor_table1NoiseMeasure`,
  `Papers.arxiv_2506_06256.kurtosisTensor_table1NoiseMeasure`,
  `Papers.arxiv_2506_06256.det_augCovYY_table1NoiseMeasure`,
  `Papers.arxiv_2506_06256.isUnit_det_augCovYY_table1NoiseMeasure`: Clohessy–Wiltshire relative
  orbital dynamics, positive-definite initial covariance, Table I non-Gaussian noise probability
  measure with exact Bochner moments, and non-singularity of `augCovYY`.

## Source correspondence

* `main.tex:306-317` (Section V, Eqs. (47)-(52)): Unscented Transformation parameter `λ`, square
  root condition `C C^T = (n + λ) P_{xx}` (`Matrix.IsLeftSqrt`), sigma points `χ`, and
  mean/covariance weights `w_i^{(m)}`, `w_i^{(c)}` (`utLambda`, `utSigmaPoints`, `utMeanWeight`,
  `utCovWeight`, `utSigmaPoints_weighted_mean`, `utSigmaPoints_weighted_cov`).
* `main.tex:320-358` (Section V, Eqs. (53)-(68), `\label{eq:cv1}`-`\label{eq:cv2}`): QUKF
  prediction and measurement update covariance equations (`qukfPropagateSigma` through
  `qukfCovY2Y2`) and exact linear-dynamics equivalence (`main.tex:460`, `qukfPredictMean_linear`,
  `qukfPredictCov_linear`).
* `main.tex:363-398` (Sections VI and VII.A, Eqs. (69)-(70)): Scalar arctangent measurement
  problem, non-vanishing QUKF quadratic cross-covariance `P_{xy^2}` on `y = arctan(x) + η`,
  direct QUKF sigma-point wiring, Jacobian derivative, and scalar RMSE (`scalarMeas`,
  `arctan_add_arctan_lt_two_arctan_one`, `scalarQUKFPredMeasMean`, `scalarQUKFCovXY2`,
  `scalarQUKFCovXY2_lt_zero`, `scalarQUKFCovXY2_ne_zero`, `qukfPredictMeasMean_scalarArctan`,
  `qukfCovXY2_scalarArctan`, `qukfCovXY2_scalarArctan_ne_zero`,
  `qukfCovXY2_scalarArctan_lt_zero`, `hasFDerivAt_scalarArctan`, `scalarRMSE`).
* `main.tex:408-501` (Section VII.B, Eqs. (71)-(83) and Table I): Clohessy–Wiltshire relative
  equations of motion and state matrix, initial state and positive-definite block-diagonal
  covariance, relative azimuth/elevation measurements, Table I non-Gaussian noise probability
  measure, exact Bochner central moments, invertibility of scalar `augCovYY`, and Monte Carlo
  consistency standard deviations (`cwMeanMotion`, `cwAcceleration`, `cwStateMatrix`,
  `cwInitialPos`, `cwInitialVel`, `cwInitialCov`, `cwInitialCov_posDef`, `cwAngleMeas`,
  `table1NoiseVal`, `table1NoiseProb`, `table1NoiseMeasure`, `det_augCovYY_table1NoiseMeasure`,
  `mcStateError`, `estPosStd`, `estPosStd_eq_sqrt_trace`, `estVelStd`, `estVelStd_eq_sqrt_trace`,
  `effErrorStd`).

## Formalization Notes

* `main.tex:352` (Section V, Eq. (67)): writes `P_{yy^[2]} = P̄_{yy^[2]} + S_{ηηη}` without a
  transpose on `S_{ηηη}`, whereas Section III Eq. (24) (`main.tex:212, 221`) defines
  `S_{ηηη} : Matrix (m × m) m ℝ` satisfying `S_{ηηη} = P_{η^[2]η} = P_{ηη^[2]}^T`. Thus
  `qukfCovYY2` uses the dimensionally consistent transpose `Pyy2Bar + Sηηηᵀ`.
-/

public section

namespace Papers.arxiv_2506_06256

open Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker

/-! ### Section V: Unscented Transformation and Sigma-Point Algebra -/

/-- Index type for the `2n + 1` sigma points in dimension `n`, instantiated via the canonical
`ProbabilityTheory.SigmaPointIdx (Fin n)` with central point `.center`, `n` positive-offset points
`.pos j`, and `n` negative-offset points `.neg j`. -/
abbrev SigmaIdx (n : ℕ) : Type :=
  ProbabilityTheory.SigmaPointIdx (Fin n)

/-- The Unscented Transformation scaling parameter `λ = α^2 (n + κ) - n`. -/
def utLambda (α κ : ℝ) (n : ℕ) : ℝ :=
  α ^ 2 * ((n : ℝ) + κ) - (n : ℝ)

theorem utLambda_def (α κ : ℝ) (n : ℕ) :
    utLambda α κ n = α ^ 2 * ((n : ℝ) + κ) - (n : ℝ) := by
  rfl

/-- Adding the state dimension `n` to `utLambda α κ n` recovers `α^2 (n + κ)`. -/
theorem add_utLambda (α κ : ℝ) (n : ℕ) :
    (n : ℝ) + utLambda α κ n = α ^ 2 * ((n : ℝ) + κ) := by
  unfold utLambda
  ring

/-- The `2n + 1` sigma points generated from state mean `xHat : Fin n → ℝ` and square-root factor
`C : Matrix (Fin n) (Fin n) ℝ` via `ProbabilityTheory.ukfSigmaPoint`. -/
abbrev utSigmaPoints {n : ℕ} (xHat : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    SigmaIdx n → (Fin n → ℝ) :=
  ProbabilityTheory.ukfSigmaPoint xHat C

/-- Evaluation of `utSigmaPoints` at the central sigma point `.center`. -/
theorem utSigmaPoints_center {n : ℕ} (xHat : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    utSigmaPoints xHat C .center = xHat :=
  ProbabilityTheory.ukfSigmaPoint_center xHat C

/-- Evaluation of `utSigmaPoints` at a positive-offset sigma point `.pos j`. -/
theorem utSigmaPoints_pos {n : ℕ} (xHat : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) :
    utSigmaPoints xHat C (.pos j) = xHat + fun i ↦ C i j :=
  ProbabilityTheory.ukfSigmaPoint_pos xHat C j

/-- Evaluation of `utSigmaPoints` at a negative-offset sigma point `.neg j`. -/
theorem utSigmaPoints_neg {n : ℕ} (xHat : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) :
    utSigmaPoints xHat C (.neg j) = xHat - fun i ↦ C i j :=
  ProbabilityTheory.ukfSigmaPoint_neg xHat C j

/-- Mean weights `w_i^{(m)}` of the Unscented Transformation across the `2n + 1` sigma points,
defined via `ProbabilityTheory.ukfWeight` with scaling parameter `utLambda α κ n`. -/
noncomputable abbrev utMeanWeight (α κ : ℝ) (n : ℕ) : SigmaIdx n → ℝ :=
  ProbabilityTheory.ukfWeight (Fin n) (utLambda α κ n)

/-- Value of the mean weight `utMeanWeight` at the central sigma point `.center`. -/
theorem utMeanWeight_center (α κ : ℝ) (n : ℕ) :
    utMeanWeight α κ n .center = utLambda α κ n / ((n : ℝ) + utLambda α κ n) := by
  simp

/-- Value of the mean weight `utMeanWeight` at a positive-offset sigma point `.pos j`. -/
theorem utMeanWeight_pos (α κ : ℝ) (n : ℕ) (j : Fin n) :
    utMeanWeight α κ n (.pos j) = 1 / (2 * ((n : ℝ) + utLambda α κ n)) := by
  simp

/-- Value of the mean weight `utMeanWeight` at a negative-offset sigma point `.neg j`. -/
theorem utMeanWeight_neg (α κ : ℝ) (n : ℕ) (j : Fin n) :
    utMeanWeight α κ n (.neg j) = 1 / (2 * ((n : ℝ) + utLambda α κ n)) := by
  simp

/-- Covariance weights `w_i^{(c)}` of the Unscented Transformation across the `2n + 1` sigma
points, incorporating the higher-order distribution parameter `β` on the central weight while
matching `ProbabilityTheory.ukfWeight` on all off-center branches. -/
noncomputable def utCovWeight (α κ β : ℝ) (n : ℕ) : SigmaIdx n → ℝ
  | .center => ProbabilityTheory.ukfWeight (Fin n) (utLambda α κ n) .center + (1 - α ^ 2 + β)
  | .pos j => ProbabilityTheory.ukfWeight (Fin n) (utLambda α κ n) (.pos j)
  | .neg j => ProbabilityTheory.ukfWeight (Fin n) (utLambda α κ n) (.neg j)

@[simp]
theorem utCovWeight_center (α κ β : ℝ) (n : ℕ) :
    utCovWeight α κ β n .center =
      utLambda α κ n / ((n : ℝ) + utLambda α κ n) + (1 - α ^ 2 + β) := by
  simp [utCovWeight]

@[simp]
theorem utCovWeight_pos (α κ β : ℝ) (n : ℕ) (j : Fin n) :
    utCovWeight α κ β n (.pos j) = 1 / (2 * ((n : ℝ) + utLambda α κ n)) := by
  simp [utCovWeight]

@[simp]
theorem utCovWeight_neg (α κ β : ℝ) (n : ℕ) (j : Fin n) :
    utCovWeight α κ β n (.neg j) = 1 / (2 * ((n : ℝ) + utLambda α κ n)) := by
  simp [utCovWeight]

/-- The `2n + 1` mean weights `w_i^{(m)}` sum to `1` whenever `n + λ ≠ 0`. -/
theorem sum_utMeanWeight_eq_one {α κ : ℝ} {n : ℕ}
    (hlam : (n : ℝ) + utLambda α κ n ≠ 0) :
    ∑ idx : SigmaIdx n, utMeanWeight α κ n idx = 1 :=
  ProbabilityTheory.sum_ukfWeight_eq_one (ι := Fin n) (by simpa using hlam)

/-- The `2n + 1` covariance weights `w_i^{(c)}` sum to `1 + (1 - α^2 + β)` whenever
`n + λ ≠ 0`. -/
theorem sum_utCovWeight_eq {α κ β : ℝ} {n : ℕ}
    (hlam : (n : ℝ) + utLambda α κ n ≠ 0) :
    ∑ idx : SigmaIdx n, utCovWeight α κ β n idx = 1 + (1 - α ^ 2 + β) := by
  have hmean := sum_utMeanWeight_eq_one hlam
  rw [ProbabilityTheory.sum_sigmaPointIdx] at hmean ⊢
  simp only [utCovWeight_center, utCovWeight_pos, utCovWeight_neg,
    utMeanWeight_center, utMeanWeight_pos, utMeanWeight_neg] at hmean ⊢
  linarith

/-- The mean-weighted sum of the `2n + 1` sigma points exactly recovers the state mean `xHat`. -/
theorem utSigmaPoints_weighted_mean {α κ : ℝ} {n : ℕ}
    (hlam : (n : ℝ) + utLambda α κ n ≠ 0) (xHat : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ProbabilityTheory.weightedVecMean (utMeanWeight α κ n) (utSigmaPoints xHat C) = xHat :=
  ProbabilityTheory.weightedVecMean_ukfSigmaPoint (ι := Fin n) (by simpa using hlam) xHat C

/-- When the square-root matrix `C` satisfies `C.IsLeftSqrt ((n + λ) • P_{xx})`, the
covariance-weighted outer-product sum of the sigma-point deviations around `xHat` exactly
recovers `P_{xx}`. -/
theorem utSigmaPoints_weighted_cov {α κ β : ℝ} {n : ℕ}
    (hlam : (n : ℝ) + utLambda α κ n ≠ 0) (xHat : Fin n → ℝ)
    (C Pxx : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsLeftSqrt (((n : ℝ) + utLambda α κ n) • Pxx)) :
    ∑ idx : SigmaIdx n,
      utCovWeight α κ β n idx •
        Matrix.vecMulVec (utSigmaPoints xHat C idx - xHat)
          (utSigmaPoints xHat C idx - xHat) = Pxx := by
  have hlam' : (Fintype.card (Fin n) : ℝ) + utLambda α κ n ≠ 0 := by simpa using hlam
  have hC' : C.IsLeftSqrt (((Fintype.card (Fin n) : ℝ) + utLambda α κ n) • Pxx) := by
    simpa using hC
  have hcov :=
    ProbabilityTheory.weightedSampleCov_ukfSigmaPoint_of_isLeftSqrt hlam' xHat hC'
  rw [ProbabilityTheory.weightedSampleCov_def,
    ProbabilityTheory.weightedVecMean_ukfSigmaPoint hlam'] at hcov
  rw [← hcov, ProbabilityTheory.sum_sigmaPointIdx, ProbabilityTheory.sum_sigmaPointIdx]
  simp [utCovWeight]

/-- By symmetry of the positive and negative sigma-point perturbations `±C_{·,j}` around `xHat`,
the third-order skewness sum of the prior sigma points vanishes identically. -/
theorem utSigmaPoints_weighted_skewness_eq_zero {α κ β : ℝ} {n : ℕ}
    (xHat : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∑ idx : SigmaIdx n,
      utCovWeight α κ β n idx •
        Matrix.vecMulVec (utSigmaPoints xHat C idx - xHat)
          (vecSq (utSigmaPoints xHat C idx - xHat)) = 0 := by
  ext i ⟨k, l⟩
  rw [Matrix.sum_apply, ProbabilityTheory.sum_sigmaPointIdx]
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, vecSq_apply, smul_eq_mul,
    ukfSigmaPoint_center, ukfSigmaPoint_pos, ukfSigmaPoint_neg, sub_self, Pi.zero_apply,
    mul_zero, zero_add, utCovWeight_pos, utCovWeight_neg, add_sub_cancel_left,
    sub_sub_cancel_left, Pi.neg_apply, Matrix.zero_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  ring

/-! ### Section V: QUKF Prediction and Quadratic Update Equations -/

/-- Propagation of each sigma point through the state transition map `f`. -/
def qukfPropagateSigma {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (χ : SigmaIdx n → (Fin n → ℝ)) : SigmaIdx n → (Fin n → ℝ) :=
  fun idx ↦ f (χ idx)

@[simp]
theorem qukfPropagateSigma_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (χ : SigmaIdx n → (Fin n → ℝ)) (idx : SigmaIdx n) :
    qukfPropagateSigma f χ idx = f (χ idx) := by
  rfl

/-- Predicted state mean `x̂_k^- = ∑_{i=0}^{2n} w_i^{(m)} χ_k^{(i)}` via
`ProbabilityTheory.weightedVecMean`. -/
noncomputable def qukfPredictMean {n : ℕ} (α κ : ℝ)
    (χ : SigmaIdx n → (Fin n → ℝ)) : Fin n → ℝ :=
  ProbabilityTheory.weightedVecMean (utMeanWeight α κ n) χ

theorem qukfPredictMean_def {n : ℕ} (α κ : ℝ)
    (χ : SigmaIdx n → (Fin n → ℝ)) :
    qukfPredictMean α κ χ = ProbabilityTheory.weightedVecMean (utMeanWeight α κ n) χ := by
  rfl

/-- Predicted state covariance
`P_{xx,k}^- = ∑_{i=0}^{2n} w_i^{(c)} (χ_k^{(i)} - x̂_k^-)(χ_k^{(i)} - x̂_k^-)^T + P_{μμ}`. -/
noncomputable def qukfPredictCov {n : ℕ} (α κ β : ℝ)
    (χ : SigmaIdx n → (Fin n → ℝ)) (xHatMinus : Fin n → ℝ)
    (Pμμ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ idx : SigmaIdx n,
    utCovWeight α κ β n idx • Matrix.vecMulVec (χ idx - xHatMinus) (χ idx - xHatMinus)) + Pμμ

theorem qukfPredictCov_def {n : ℕ} (α κ β : ℝ)
    (χ : SigmaIdx n → (Fin n → ℝ)) (xHatMinus : Fin n → ℝ)
    (Pμμ : Matrix (Fin n) (Fin n) ℝ) :
    qukfPredictCov α κ β χ xHatMinus Pμμ =
      (∑ idx : SigmaIdx n,
        utCovWeight α κ β n idx •
          Matrix.vecMulVec (χ idx - xHatMinus) (χ idx - xHatMinus)) + Pμμ := by
  rfl

/-- Transformation of each predicted sigma point into the measurement space via `h`. -/
def qukfTransformMeasSigma {n m : ℕ} (h : (Fin n → ℝ) → (Fin m → ℝ))
    (χ : SigmaIdx n → (Fin n → ℝ)) : SigmaIdx n → (Fin m → ℝ) :=
  fun idx ↦ h (χ idx)

@[simp]
theorem qukfTransformMeasSigma_apply {n m : ℕ} (h : (Fin n → ℝ) → (Fin m → ℝ))
    (χ : SigmaIdx n → (Fin n → ℝ)) (idx : SigmaIdx n) :
    qukfTransformMeasSigma h χ idx = h (χ idx) := by
  rfl

/-- Predicted measurement mean `ŷ_k = ∑_{i=0}^{2n} w_i^{(m)} Y_k^{(i)}` via
`ProbabilityTheory.weightedVecMean`. -/
noncomputable def qukfPredictMeasMean {n m : ℕ} (α κ : ℝ)
    (Y : SigmaIdx n → (Fin m → ℝ)) : Fin m → ℝ :=
  ProbabilityTheory.weightedVecMean (utMeanWeight α κ n) Y

theorem qukfPredictMeasMean_def {n m : ℕ} (α κ : ℝ)
    (Y : SigmaIdx n → (Fin m → ℝ)) :
    qukfPredictMeasMean α κ Y = ProbabilityTheory.weightedVecMean (utMeanWeight α κ n) Y := by
  rfl

/-- State sigma-point deviation vectors `δχ_k^{(i)} = χ_k^{(i)} - x̂_k^-`. -/
def qukfStateDev {n : ℕ} (χ : SigmaIdx n → (Fin n → ℝ))
    (xHatMinus : Fin n → ℝ) : SigmaIdx n → (Fin n → ℝ) :=
  fun idx ↦ χ idx - xHatMinus

@[simp]
theorem qukfStateDev_apply {n : ℕ} (χ : SigmaIdx n → (Fin n → ℝ))
    (xHatMinus : Fin n → ℝ) (idx : SigmaIdx n) :
    qukfStateDev χ xHatMinus idx = χ idx - xHatMinus := by
  rfl

/-- Measurement sigma-point deviation vectors `δY_k^{(i)} = Y_k^{(i)} - ŷ_k`. -/
def qukfMeasDev {n m : ℕ} (Y : SigmaIdx n → (Fin m → ℝ))
    (yHat : Fin m → ℝ) : SigmaIdx n → (Fin m → ℝ) :=
  fun idx ↦ Y idx - yHat

@[simp]
theorem qukfMeasDev_apply {n m : ℕ} (Y : SigmaIdx n → (Fin m → ℝ))
    (yHat : Fin m → ℝ) (idx : SigmaIdx n) :
    qukfMeasDev Y yHat idx = Y idx - yHat := by
  rfl

/-- Augmented Kronecker-square measurement sigma-point deviations
`δY_k^{[2](i)} = δY_k^{(i)} ⊗ δY_k^{(i)}`. -/
def qukfMeasDevSq {n m : ℕ}
    (δY : SigmaIdx n → (Fin m → ℝ)) : SigmaIdx n → (Fin m × Fin m → ℝ) :=
  fun idx ↦ vecSq (δY idx)

@[simp]
theorem qukfMeasDevSq_apply {n m : ℕ}
    (δY : SigmaIdx n → (Fin m → ℝ)) (idx : SigmaIdx n) :
    qukfMeasDevSq δY idx = vecSq (δY idx) := by
  rfl

/-- QUKF state-measurement linear cross-covariance
`P_{xy} = ∑_{i=0}^{2n} w_i^{(c)} δχ_k^{(i)} (δY_k^{(i)})^T`. -/
noncomputable def qukfCovXY {n m : ℕ} (α κ β : ℝ)
    (δχ : SigmaIdx n → (Fin n → ℝ)) (δY : SigmaIdx n → (Fin m → ℝ)) :
    Matrix (Fin n) (Fin m) ℝ :=
  ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δχ idx) (δY idx)

theorem qukfCovXY_def {n m : ℕ} (α κ β : ℝ)
    (δχ : SigmaIdx n → (Fin n → ℝ)) (δY : SigmaIdx n → (Fin m → ℝ)) :
    qukfCovXY α κ β δχ δY =
      ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δχ idx) (δY idx) := by
  rfl

/-- QUKF state-to-squared-measurement cross-covariance
`P_{xy^[2]} = ∑_{i=0}^{2n} w_i^{(c)} δχ_k^{(i)} (δY_k^{[2](i)})^T`. -/
noncomputable def qukfCovXY2 {n m : ℕ} (α κ β : ℝ)
    (δχ : SigmaIdx n → (Fin n → ℝ)) (δY2 : SigmaIdx n → (Fin m × Fin m → ℝ)) :
    Matrix (Fin n) (Fin m × Fin m) ℝ :=
  ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δχ idx) (δY2 idx)

theorem qukfCovXY2_def {n m : ℕ} (α κ β : ℝ)
    (δχ : SigmaIdx n → (Fin n → ℝ)) (δY2 : SigmaIdx n → (Fin m × Fin m → ℝ)) :
    qukfCovXY2 α κ β δχ δY2 =
      ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δχ idx) (δY2 idx) := by
  rfl

/-- Noise-free transformed measurement covariance
`P̄_{yy} = ∑_{i=0}^{2n} w_i^{(c)} δY_k^{(i)} (δY_k^{(i)})^T`. -/
noncomputable def qukfCleanCovYY {n m : ℕ} (α κ β : ℝ)
    (δY : SigmaIdx n → (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δY idx) (δY idx)

theorem qukfCleanCovYY_def {n m : ℕ} (α κ β : ℝ)
    (δY : SigmaIdx n → (Fin m → ℝ)) :
    qukfCleanCovYY α κ β δY =
      ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δY idx) (δY idx) := by
  rfl

/-- Noise-free transformed third-order measurement covariance
`P̄_{yy^[2]} = ∑_{i=0}^{2n} w_i^{(c)} δY_k^{(i)} (δY_k^{[2](i)})^T`. -/
noncomputable def qukfCleanCovYY2 {n m : ℕ} (α κ β : ℝ)
    (δY : SigmaIdx n → (Fin m → ℝ)) (δY2 : SigmaIdx n → (Fin m × Fin m → ℝ)) :
    Matrix (Fin m) (Fin m × Fin m) ℝ :=
  ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δY idx) (δY2 idx)

theorem qukfCleanCovYY2_def {n m : ℕ} (α κ β : ℝ)
    (δY : SigmaIdx n → (Fin m → ℝ)) (δY2 : SigmaIdx n → (Fin m × Fin m → ℝ)) :
    qukfCleanCovYY2 α κ β δY δY2 =
      ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δY idx) (δY2 idx) := by
  rfl

/-- Noise-free transformed fourth-order measurement covariance
`P̄_{y^[2]y^[2]} = ∑_{i=0}^{2n} w_i^{(c)} δY_k^{[2](i)} (δY_k^{[2](i)})^T`. -/
noncomputable def qukfCleanCovY2Y2 {n m : ℕ} (α κ β : ℝ)
    (δY2 : SigmaIdx n → (Fin m × Fin m → ℝ)) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δY2 idx) (δY2 idx)

theorem qukfCleanCovY2Y2_def {n m : ℕ} (α κ β : ℝ)
    (δY2 : SigmaIdx n → (Fin m × Fin m → ℝ)) :
    qukfCleanCovY2Y2 α κ β δY2 =
      ∑ idx : SigmaIdx n, utCovWeight α κ β n idx • Matrix.vecMulVec (δY2 idx) (δY2 idx) := by
  rfl

/-- The noise-free transformed measurement covariance `P̄_{yy}` is symmetric. -/
theorem qukfCleanCovYY_isSymm {n m : ℕ} (α κ β : ℝ)
    (δY : SigmaIdx n → (Fin m → ℝ)) :
    (qukfCleanCovYY α κ β δY).IsSymm := by
  ext i j
  simp [qukfCleanCovYY, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

/-- The noise-free transformed fourth-order measurement covariance `P̄_{y^[2]y^[2]}` is
symmetric. -/
theorem qukfCleanCovY2Y2_isSymm {n m : ℕ} (α κ β : ℝ)
    (δY2 : SigmaIdx n → (Fin m × Fin m → ℝ)) :
    (qukfCleanCovY2Y2 α κ β δY2).IsSymm := by
  ext ij kl
  simp [qukfCleanCovY2Y2, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]

/-- QUKF measurement covariance `P_{yy} = P̄_{yy} + P_{ηη}` incorporating additive measurement noise
covariance `P_{ηη}`. -/
def qukfCovYY {m : ℕ} (PyyBar Pηη : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  PyyBar + Pηη

theorem qukfCovYY_def {m : ℕ} (PyyBar Pηη : Matrix (Fin m) (Fin m) ℝ) :
    qukfCovYY PyyBar Pηη = PyyBar + Pηη := by
  rfl

/-- QUKF third-order measurement covariance `P_{yy^[2]} = P̄_{yy^[2]} + S_{ηηη}^T` incorporating
additive measurement noise skewness `S_{ηηη} : Matrix (Fin m × Fin m) (Fin m) ℝ`. -/
def qukfCovYY2 {m : ℕ} (Pyy2Bar : Matrix (Fin m) (Fin m × Fin m) ℝ)
    (Sηηη : Matrix (Fin m × Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m × Fin m) ℝ :=
  Pyy2Bar + Sηηηᵀ

theorem qukfCovYY2_def {m : ℕ} (Pyy2Bar : Matrix (Fin m) (Fin m × Fin m) ℝ)
    (Sηηη : Matrix (Fin m × Fin m) (Fin m) ℝ) :
    qukfCovYY2 Pyy2Bar Sηηη = Pyy2Bar + Sηηηᵀ := by
  rfl

/-- QUKF fourth-order measurement covariance `P_{y^[2]y^[2]}` combining the noise-free fourth-order
covariance `P̄_{y^[2]y^[2]}`, the noise kurtosis `K_{ηηηη}`, and the six Kronecker/matricized/vec
cross-covariance terms between `P̄_{yy}` and `P_{ηη}` via `additiveNoiseCovY2Y2`. -/
def qukfCovY2Y2 {m : ℕ}
    (Py2y2Bar Kηηηη : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)
    (PyyBar Pηη : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ :=
  additiveNoiseCovY2Y2 PyyBar Py2y2Bar Pηη Kηηηη

theorem qukfCovY2Y2_def {m : ℕ}
    (Py2y2Bar Kηηηη : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)
    (PyyBar Pηη : Matrix (Fin m) (Fin m) ℝ) :
    qukfCovY2Y2 Py2y2Bar Kηηηη PyyBar Pηη =
      additiveNoiseCovY2Y2 PyyBar Py2y2Bar Pηη Kηηηη := by
  rfl

/-- Explicit coordinatewise evaluation of `qukfCovY2Y2` at index pair `((i, j), (k, l))`, expanding
both matricized reshape products via `additiveNoiseCovY2Y2_apply`. -/
theorem qukfCovY2Y2_apply {m : ℕ}
    (Py2y2Bar Kηηηη : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ)
    (PyyBar Pηη : Matrix (Fin m) (Fin m) ℝ) (ij kl : Fin m × Fin m) :
    qukfCovY2Y2 Py2y2Bar Kηηηη PyyBar Pηη ij kl =
      Py2y2Bar ij kl + Kηηηη ij kl +
        PyyBar ij.1 kl.1 * Pηη ij.2 kl.2 +
        PyyBar ij.1 kl.2 * Pηη kl.1 ij.2 +
        Pηη ij.1 kl.1 * PyyBar ij.2 kl.2 +
        Pηη ij.1 kl.2 * PyyBar kl.1 ij.2 +
        PyyBar ij.2 ij.1 * Pηη kl.2 kl.1 +
        Pηη ij.2 ij.1 * PyyBar kl.2 kl.1 :=
  additiveNoiseCovY2Y2_apply PyyBar Py2y2Bar Pηη Kηηηη ij kl

/-- For linear state dynamics `f(x) = F x`, the QUKF predicted state mean exactly equals the linear
propagated mean `F x̂` whenever `n + λ ≠ 0`. -/
theorem qukfPredictMean_linear {α κ : ℝ} {n : ℕ}
    (hlam : (n : ℝ) + utLambda α κ n ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℝ) (xHat : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    qukfPredictMean α κ (qukfPropagateSigma (fun x ↦ F *ᵥ x) (utSigmaPoints xHat C)) =
      F *ᵥ xHat := by
  rw [qukfPredictMean_def]
  have hprop :
      qukfPropagateSigma (fun x ↦ F *ᵥ x) (utSigmaPoints xHat C) =
        ProbabilityTheory.ukfForecastPts (fun x ↦ F *ᵥ x + 0) xHat C := by
    ext idx i
    simp [qukfPropagateSigma, ProbabilityTheory.ukfForecastPts_apply]
  rw [hprop]
  simpa using ProbabilityTheory.weightedVecMean_ukfForecastPts_affine (ι := Fin n)
    (by simpa using hlam) F 0 xHat C

/-- For linear state dynamics `f(x) = F x`, when the square-root factor satisfies
`C.IsLeftSqrt ((n + λ) • P_{xx})` and `n + λ ≠ 0`, the QUKF predicted state covariance exactly
equals `F P_{xx} F^T + P_{μμ}`. -/
theorem qukfPredictCov_linear {α κ β : ℝ} {n : ℕ}
    (hlam : (n : ℝ) + utLambda α κ n ≠ 0)
    (F : Matrix (Fin n) (Fin n) ℝ) (xHat : Fin n → ℝ)
    (C Pxx Pμμ : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsLeftSqrt (((n : ℝ) + utLambda α κ n) • Pxx)) :
    qukfPredictCov α κ β
        (qukfPropagateSigma (fun x ↦ F *ᵥ x) (utSigmaPoints xHat C))
        (F *ᵥ xHat) Pμμ =
      F * Pxx * Fᵀ + Pμμ := by
  have hlam' : (Fintype.card (Fin n) : ℝ) + utLambda α κ n ≠ 0 := by simpa using hlam
  have hC' : C.IsLeftSqrt (((Fintype.card (Fin n) : ℝ) + utLambda α κ n) • Pxx) := by
    simpa using hC
  have hpred :=
    ProbabilityTheory.ukfPredCov_affine hlam' F 0 xHat hC' Pμμ
  rw [ProbabilityTheory.ukfPredCov_def, ProbabilityTheory.weightedSampleCov_def,
    ProbabilityTheory.weightedVecMean_ukfForecastPts_affine hlam' F 0 xHat C] at hpred
  rw [qukfPredictCov_def, ← hpred]
  congr 1
  rw [ProbabilityTheory.sum_sigmaPointIdx, ProbabilityTheory.sum_sigmaPointIdx]
  simp [qukfPropagateSigma, ProbabilityTheory.ukfForecastPts_apply, utCovWeight]

/-! ### Section VI & Section VII.A: General Quadratic Update & Scalar Problem -/

/-- Nonlinear scalar measurement model `y = arctan(x) + η`. -/
noncomputable def scalarMeas (x η : ℝ) : ℝ :=
  Real.arctan x + η

theorem scalarMeas_def (x η : ℝ) :
    scalarMeas x η = Real.arctan x + η := by
  rfl

/-- Strict concavity of `arctan` around `x = 1`: for any positive spread `c > 0`, the sum of the
transformed symmetric sigma points `arctan(1 + c) + arctan(1 - c)` is strictly less than
`2 * arctan 1`. -/
theorem arctan_add_arctan_lt_two_arctan_one {c : ℝ} (hc : 0 < c) :
    Real.arctan (1 + c) + Real.arctan (1 - c) < 2 * Real.arctan 1 := by
  have h1c_pos : 0 < 1 + c := by linarith
  have h_inv_lt : 1 - c < (1 + c)⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ h1c_pos]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    nlinarith
  have harctan_lt : Real.arctan (1 - c) < Real.arctan (1 + c)⁻¹ :=
    Real.arctan_lt_arctan_iff.mpr h_inv_lt
  have harctan_inv : Real.arctan (1 + c)⁻¹ = Real.pi / 2 - Real.arctan (1 + c) :=
    Real.arctan_inv_of_pos h1c_pos
  have harctan_one : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  linarith

/-- Predicted measurement mean `ŷ = w_0^{(m)} arctan(1) + w^{(m)} (arctan(1 + c) + arctan(1 - c))`
for the scalar problem centered at `x̂ = 1` with sigma points `1, 1 + c, 1 - c`. -/
noncomputable def scalarQUKFPredMeasMean (w0m wm c : ℝ) : ℝ :=
  w0m * Real.arctan 1 + wm * (Real.arctan (1 + c) + Real.arctan (1 - c))

theorem scalarQUKFPredMeasMean_def (w0m wm c : ℝ) :
    scalarQUKFPredMeasMean w0m wm c =
      w0m * Real.arctan 1 + wm * (Real.arctan (1 + c) + Real.arctan (1 - c)) := by
  rfl

/-- Scalar QUKF state-to-squared-measurement cross-covariance
`P_{xy^2} = w^{(c)} c (arctan(1 + c) - ŷ)^2 + w^{(c)} (-c) (arctan(1 - c) - ŷ)^2`
on the scalar problem centered at `x̂ = 1` (since `δχ^{(0)} = 1 - 1 = 0`). -/
noncomputable def scalarQUKFCovXY2 (w0m wm wc c : ℝ) : ℝ :=
  wc * c * (Real.arctan (1 + c) - scalarQUKFPredMeasMean w0m wm c) ^ 2 +
    wc * (-c) * (Real.arctan (1 - c) - scalarQUKFPredMeasMean w0m wm c) ^ 2

theorem scalarQUKFCovXY2_def (w0m wm wc c : ℝ) :
    scalarQUKFCovXY2 w0m wm wc c =
      wc * c * (Real.arctan (1 + c) - scalarQUKFPredMeasMean w0m wm c) ^ 2 +
        wc * (-c) * (Real.arctan (1 - c) - scalarQUKFPredMeasMean w0m wm c) ^ 2 := by
  rfl

/-- Exact factored form of `scalarQUKFCovXY2` when the mean weights satisfy
`w_0^{(m)} + 2 w^{(m)} = 1`:
`P_{xy^2} = w^{(c)} c w_0^{(m)} (arctan(1 + c) - arctan(1 - c))`
multiplied by `(arctan(1 + c) + arctan(1 - c) - 2 arctan 1)`. -/
theorem scalarQUKFCovXY2_eq_factored {w0m wm wc c : ℝ} (hw : w0m + 2 * wm = 1) :
    scalarQUKFCovXY2 w0m wm wc c =
      wc * c * w0m * (Real.arctan (1 + c) - Real.arctan (1 - c)) *
        (Real.arctan (1 + c) + Real.arctan (1 - c) - 2 * Real.arctan 1) := by
  unfold scalarQUKFCovXY2 scalarQUKFPredMeasMean
  have hwm : 1 - 2 * wm = w0m := by linarith
  calc
    wc * c *
        (Real.arctan (1 + c) -
          (w0m * Real.arctan 1 + wm * (Real.arctan (1 + c) + Real.arctan (1 - c)))) ^ 2 +
      wc * -c *
        (Real.arctan (1 - c) -
          (w0m * Real.arctan 1 + wm * (Real.arctan (1 + c) + Real.arctan (1 - c)))) ^ 2
      = wc * c * (Real.arctan (1 + c) - Real.arctan (1 - c)) *
          ((1 - 2 * wm) * (Real.arctan (1 + c) + Real.arctan (1 - c)) -
            2 * w0m * Real.arctan 1) := by
        ring
    _ = wc * c * (Real.arctan (1 + c) - Real.arctan (1 - c)) *
          (w0m * (Real.arctan (1 + c) + Real.arctan (1 - c)) -
            2 * w0m * Real.arctan 1) := by
        rw [hwm]
    _ = wc * c * w0m * (Real.arctan (1 + c) - Real.arctan (1 - c)) *
          (Real.arctan (1 + c) + Real.arctan (1 - c) - 2 * Real.arctan 1) := by
        ring

/-- For `c > 0`, `w^{(c)} > 0`, and `w_0^{(m)} > 0` with `w_0^{(m)} + 2 w^{(m)} = 1`, the scalar
QUKF cross-covariance `P_{xy^2}` is strictly negative (`P_{xy^2} < 0`). -/
theorem scalarQUKFCovXY2_lt_zero {w0m wm wc c : ℝ}
    (hc : 0 < c) (hwc : 0 < wc) (hw0m : 0 < w0m) (hw : w0m + 2 * wm = 1) :
    scalarQUKFCovXY2 w0m wm wc c < 0 := by
  rw [scalarQUKFCovXY2_eq_factored hw]
  have hdiff_pos : 0 < Real.arctan (1 + c) - Real.arctan (1 - c) := by
    rw [sub_pos, Real.arctan_lt_arctan_iff]
    linarith
  have hconc_neg : Real.arctan (1 + c) + Real.arctan (1 - c) - 2 * Real.arctan 1 < 0 := by
    linarith [arctan_add_arctan_lt_two_arctan_one hc]
  have hpos : 0 < wc * c * w0m * (Real.arctan (1 + c) - Real.arctan (1 - c)) :=
    mul_pos (mul_pos (mul_pos hwc hc) hw0m) hdiff_pos
  exact mul_neg_of_pos_of_neg hpos hconc_neg

/-- Whenever `c > 0`, `w^{(c)} ≠ 0`, and `w_0^{(m)} ≠ 0` with `w_0^{(m)} + 2 w^{(m)} = 1`, the
scalar QUKF cross-covariance `P_{xy^2}` is strictly non-zero (`P_{xy^2} ≠ 0`), proving that the
QUKF produces a genuinely curved parabolic estimate rather than collapsing to a straight line. -/
theorem scalarQUKFCovXY2_ne_zero {w0m wm wc c : ℝ}
    (hc : 0 < c) (hwc : wc ≠ 0) (hw0m : w0m ≠ 0) (hw : w0m + 2 * wm = 1) :
    scalarQUKFCovXY2 w0m wm wc c ≠ 0 := by
  rw [scalarQUKFCovXY2_eq_factored hw]
  have hdiff_ne : Real.arctan (1 + c) - Real.arctan (1 - c) ≠ 0 := by
    refine ne_of_gt ?_
    rw [sub_pos, Real.arctan_lt_arctan_iff]
    linarith
  have hconc_ne : Real.arctan (1 + c) + Real.arctan (1 - c) - 2 * Real.arctan 1 ≠ 0 := by
    refine ne_of_lt ?_
    linarith [arctan_add_arctan_lt_two_arctan_one hc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hwc (ne_of_gt hc)) hw0m) hdiff_ne)
    hconc_ne

private theorem scalarArctan_sigma_center (c : ℝ) :
    utSigmaPoints ![(1 : ℝ)] ![![c]] .center 0 = 1 :=
  congr_fun (utSigmaPoints_center ![(1 : ℝ)] ![![c]]) 0

private theorem scalarArctan_sigma_pos (c : ℝ) :
    utSigmaPoints ![(1 : ℝ)] ![![c]] (.pos 0) 0 = 1 + c :=
  congr_fun (utSigmaPoints_pos ![(1 : ℝ)] ![![c]] 0) 0

private theorem scalarArctan_sigma_neg (c : ℝ) :
    utSigmaPoints ![(1 : ℝ)] ![![c]] (.neg 0) 0 = 1 - c :=
  congr_fun (utSigmaPoints_neg ![(1 : ℝ)] ![![c]] 0) 0

/-- Direct wiring of `qukfPredictMeasMean` on the scalar arctangent measurement model
`h(x) = [arctan(x_0)]` with sigma points around `x̂ = [1]` and spread `C = [[c]]` to the explicit
scalar expression `scalarQUKFPredMeasMean`. -/
theorem qukfPredictMeasMean_scalarArctan (α κ c : ℝ) :
    qukfPredictMeasMean α κ
        (qukfTransformMeasSigma (fun x : Fin 1 → ℝ ↦ ![Real.arctan (x 0)])
          (utSigmaPoints ![(1 : ℝ)] ![![c]])) 0 =
      scalarQUKFPredMeasMean
        (utMeanWeight α κ 1 .center)
        (utMeanWeight α κ 1 (.pos 0)) c := by
  rw [qukfPredictMeasMean_def, ProbabilityTheory.weightedVecMean_apply,
    ProbabilityTheory.sum_sigmaPointIdx, scalarQUKFPredMeasMean_def]
  simp only [Fin.sum_univ_one, qukfTransformMeasSigma_apply, utMeanWeight_center,
    utMeanWeight_pos, utMeanWeight_neg, Matrix.cons_val_zero, scalarArctan_sigma_center,
    scalarArctan_sigma_pos, scalarArctan_sigma_neg]
  ring

private theorem scalarArctan_weights_sum {α κ : ℝ} (hlam : 1 + utLambda α κ 1 ≠ 0) :
    utMeanWeight α κ 1 .center + 2 * utMeanWeight α κ 1 (.pos 0) = 1 := by
  have hlam' : ((1 : ℕ) : ℝ) + utLambda α κ 1 ≠ 0 := by simpa using hlam
  have hsum := sum_utMeanWeight_eq_one hlam'
  rw [ProbabilityTheory.sum_sigmaPointIdx] at hsum
  simp only [Fin.sum_univ_one, utMeanWeight_center, utMeanWeight_pos,
    utMeanWeight_neg] at hsum ⊢
  linarith

/-- Direct wiring of the general QUKF state-to-squared-measurement cross-covariance `qukfCovXY2`
on the scalar arctangent problem (`x̂ = [1]`, `C = [[c]]`, `h(x) = [arctan(x_0)]`) to
`scalarQUKFCovXY2`. -/
theorem qukfCovXY2_scalarArctan (α κ β c : ℝ) :
    qukfCovXY2 α κ β
        (qukfStateDev (utSigmaPoints ![(1 : ℝ)] ![![c]]) ![(1 : ℝ)])
        (qukfMeasDevSq
          (qukfMeasDev
            (qukfTransformMeasSigma (fun x : Fin 1 → ℝ ↦ ![Real.arctan (x 0)])
              (utSigmaPoints ![(1 : ℝ)] ![![c]]))
            (qukfPredictMeasMean α κ
              (qukfTransformMeasSigma (fun x : Fin 1 → ℝ ↦ ![Real.arctan (x 0)])
                (utSigmaPoints ![(1 : ℝ)] ![![c]])))))
        0 (0, 0) =
      scalarQUKFCovXY2
        (utMeanWeight α κ 1 .center)
        (utMeanWeight α κ 1 (.pos 0))
        (utCovWeight α κ β 1 (.pos 0)) c := by
  have hmean := qukfPredictMeasMean_scalarArctan α κ c
  rw [qukfCovXY2_def, Matrix.sum_apply, ProbabilityTheory.sum_sigmaPointIdx,
    scalarQUKFCovXY2_def]
  simp only [Fin.sum_univ_one, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    qukfStateDev_apply, qukfMeasDevSq_apply, qukfMeasDev_apply, qukfTransformMeasSigma_apply,
    vecSq_apply, utCovWeight_pos, utCovWeight_neg, Pi.sub_apply, Matrix.cons_val_zero,
    scalarArctan_sigma_center, scalarArctan_sigma_pos, scalarArctan_sigma_neg, hmean]
  ring

/-- On the scalar arctangent benchmark with `c > 0`, `1 + λ ≠ 0`, and `λ ≠ 0`, the general QUKF
cross-covariance `qukfCovXY2` is strictly non-zero at `(0, (0, 0))`. -/
theorem qukfCovXY2_scalarArctan_ne_zero {α κ β c : ℝ}
    (hc : 0 < c) (hlam : 1 + utLambda α κ 1 ≠ 0) (hlam0 : utLambda α κ 1 ≠ 0) :
    qukfCovXY2 α κ β
        (qukfStateDev (utSigmaPoints ![(1 : ℝ)] ![![c]]) ![(1 : ℝ)])
        (qukfMeasDevSq
          (qukfMeasDev
            (qukfTransformMeasSigma (fun x : Fin 1 → ℝ ↦ ![Real.arctan (x 0)])
              (utSigmaPoints ![(1 : ℝ)] ![![c]]))
            (qukfPredictMeasMean α κ
              (qukfTransformMeasSigma (fun x : Fin 1 → ℝ ↦ ![Real.arctan (x 0)])
                (utSigmaPoints ![(1 : ℝ)] ![![c]])))))
        0 (0, 0) ≠ 0 := by
  rw [qukfCovXY2_scalarArctan]
  have hwc : utCovWeight α κ β 1 (.pos 0) ≠ 0 := by
    simp only [utCovWeight_pos, Nat.cast_one]
    exact one_div_ne_zero (mul_ne_zero two_ne_zero hlam)
  have hw0m : utMeanWeight α κ 1 .center ≠ 0 := by
    simp only [utMeanWeight_center, Nat.cast_one]
    exact div_ne_zero hlam0 hlam
  exact scalarQUKFCovXY2_ne_zero hc hwc hw0m (scalarArctan_weights_sum hlam)

/-- On the scalar arctangent benchmark with `c > 0`, `1 + λ > 0`, and `λ > 0` (for example `α = 1`,
`κ = 2`), the general QUKF cross-covariance `qukfCovXY2` is strictly negative at `(0, (0, 0))`. -/
theorem qukfCovXY2_scalarArctan_lt_zero {α κ β c : ℝ}
    (hc : 0 < c) (hlam : 0 < 1 + utLambda α κ 1) (hlam0 : 0 < utLambda α κ 1) :
    qukfCovXY2 α κ β
        (qukfStateDev (utSigmaPoints ![(1 : ℝ)] ![![c]]) ![(1 : ℝ)])
        (qukfMeasDevSq
          (qukfMeasDev
            (qukfTransformMeasSigma (fun x : Fin 1 → ℝ ↦ ![Real.arctan (x 0)])
              (utSigmaPoints ![(1 : ℝ)] ![![c]]))
            (qukfPredictMeasMean α κ
              (qukfTransformMeasSigma (fun x : Fin 1 → ℝ ↦ ![Real.arctan (x 0)])
                (utSigmaPoints ![(1 : ℝ)] ![![c]])))))
        0 (0, 0) < 0 := by
  rw [qukfCovXY2_scalarArctan]
  have hwc : 0 < utCovWeight α κ β 1 (.pos 0) := by
    simp only [utCovWeight_pos, Nat.cast_one]
    positivity
  have hw0m : 0 < utMeanWeight α κ 1 .center := by
    simp only [utMeanWeight_center, Nat.cast_one]
    exact div_pos hlam0 hlam
  exact scalarQUKFCovXY2_lt_zero hc hwc hw0m (scalarArctan_weights_sum (ne_of_gt hlam))

/-- The Fréchet derivative of the scalar arctangent measurement map
`h(x) = [arctan(x_0)]` at `x : Fin 1 → ℝ` is scalar multiplication by `(1 + (x 0)^2)⁻¹` on
`Fin 1 → ℝ`. -/
theorem hasFDerivAt_scalarArctan (x : Fin 1 → ℝ) :
    HasFDerivAt (fun z : Fin 1 → ℝ ↦ ![Real.arctan (z 0)])
      ((1 + (x 0) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) x := by
  have heq :
      (1 + (x 0) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) =
        ContinuousLinearMap.pi
          (fun _ : Fin 1 ↦ (1 + (x 0) ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)) := by
    ext v i
    fin_cases i
    simp
  rw [heq, hasFDerivAt_pi]
  intro i
  fin_cases i
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
  have hcomp := (Real.hasDerivAt_arctan (x 0)).hasFDerivAt.comp x hproj
  have hclm :
      (ContinuousLinearMap.toSpanSingleton ℝ (1 / (1 + (x 0) ^ 2))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) =
        (1 + (x 0) ^ 2)⁻¹ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) := by
    ext v
    simp [mul_comm]
  rw [hclm] at hcomp
  simpa [Function.comp_def, Matrix.cons_val_zero] using hcomp

/-- The `1 × 1` Jacobian matrix of `h(x) = [arctan(x_0)]` at `x : Fin 1 → ℝ` has entry
`(1 + (x 0)^2)⁻¹`. -/
theorem toMatrix'_fderiv_scalarArctan (x : Fin 1 → ℝ) :
    LinearMap.toMatrix'
        (fderiv ℝ (fun z : Fin 1 → ℝ ↦ ![Real.arctan (z 0)]) x).toLinearMap =
      ![![(1 + (x 0) ^ 2)⁻¹]] := by
  rw [(hasFDerivAt_scalarArctan x).fderiv]
  ext i j
  fin_cases i
  fin_cases j
  simp [LinearMap.toMatrix'_apply]

/-- Root Mean Square Error `RMSE = √(∑_{i=1}^N (x̂_i - x_T)^2)` of an ensemble of `N` scalar
estimates `xHat` against the true state `xTrue`. -/
noncomputable def scalarRMSE {N : ℕ} (xHat : Fin N → ℝ) (xTrue : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin N, (xHat i - xTrue) ^ 2)

theorem scalarRMSE_def {N : ℕ} (xHat : Fin N → ℝ) (xTrue : ℝ) :
    scalarRMSE xHat xTrue = Real.sqrt (∑ i : Fin N, (xHat i - xTrue) ^ 2) := by
  rfl

/-- The scalar RMSE is always non-negative. -/
theorem scalarRMSE_nonneg {N : ℕ} (xHat : Fin N → ℝ) (xTrue : ℝ) :
    0 ≤ scalarRMSE xHat xTrue :=
  Real.sqrt_nonneg _

/-! ### Section VII.B: Clohessy–Wiltshire Relative Motion & Non-Gaussian Noise (Table I) -/

/-- Mean motion `n = √(μ / a^3)` of the chief spacecraft's circular reference orbit with
gravitational parameter `μ` and semi-major axis `a`. -/
noncomputable def cwMeanMotion (μ a : ℝ) : ℝ :=
  Real.sqrt (μ / a ^ 3)

theorem cwMeanMotion_def (μ a : ℝ) :
    cwMeanMotion μ a = Real.sqrt (μ / a ^ 3) := by
  rfl

/-- Clohessy–Wiltshire linearized relative acceleration vector
`[ẍ, ÿ, z̈]^T = [2 n ẏ + 3 n^2 x, -2 n ẋ, -n^2 z]^T` in the LVLH frame. -/
def cwAcceleration (n x z vx vy : ℝ) : Fin 3 → ℝ :=
  ![2 * n * vy + 3 * n ^ 2 * x, -2 * n * vx, -n ^ 2 * z]

@[simp]
theorem cwAcceleration_zero (n x z vx vy : ℝ) :
    cwAcceleration n x z vx vy 0 = 2 * n * vy + 3 * n ^ 2 * x := by
  rfl

@[simp]
theorem cwAcceleration_one (n x z vx vy : ℝ) :
    cwAcceleration n x z vx vy 1 = -2 * n * vx := by
  rfl

@[simp]
theorem cwAcceleration_two (n x z vx vy : ℝ) :
    cwAcceleration n x z vx vy 2 = -n ^ 2 * z := by
  rfl

/-- The `6 × 6` Clohessy–Wiltshire continuous-time linear state matrix `A(n)` governing
`[ṙ; v̇] = A(n) [r; v]` in the LVLH frame. -/
def cwStateMatrix (n : ℝ) : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix.of ![![3 * n ^ 2, 0, 0], ![0, 0, 0], ![0, 0, -n ^ 2]])
    (Matrix.of ![![0, 2 * n, 0], ![-2 * n, 0, 0], ![0, 0, 0]])

theorem cwStateMatrix_def (n : ℝ) :
    cwStateMatrix n =
      Matrix.fromBlocks 0 (1 : Matrix (Fin 3) (Fin 3) ℝ)
        (Matrix.of ![![3 * n ^ 2, 0, 0], ![0, 0, 0], ![0, 0, -n ^ 2]])
        (Matrix.of ![![0, 2 * n, 0], ![-2 * n, 0, 0], ![0, 0, 0]]) := by
  rfl

/-- Action of the `6 × 6` Clohessy–Wiltshire state matrix on a stacked position-velocity state
`Sum.elim r v`: it returns `Sum.elim v (cwAcceleration n (r 0) (r 2) (v 0) (v 1))`. -/
theorem cwStateMatrix_mulVec (n : ℝ) (r v : Fin 3 → ℝ) :
    cwStateMatrix n *ᵥ Sum.elim r v =
      Sum.elim v (cwAcceleration n (r 0) (r 2) (v 0) (v 1)) := by
  rw [cwStateMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | i) <;> fin_cases i <;>
    simp [cwAcceleration, dotProduct, Fin.sum_univ_three, add_comm]

/-- Initial relative position mean `r_0 = [2, 10, -3.5]^T` (km) for the Clohessy–Wiltshire
benchmark. -/
noncomputable def cwInitialPos : Fin 3 → ℝ :=
  ![2, 10, -3.5]

/-- Initial relative velocity mean `v_0 = [0.01, -0.005, 0.0005]^T` (km/s) for the
Clohessy–Wiltshire benchmark. -/
noncomputable def cwInitialVel : Fin 3 → ℝ :=
  ![0.01, -0.005, 0.0005]

/-- Initial block-diagonal state covariance `P_0 = blkdiag(10^{-4} I_3, 10^{-9} I_3)` for the
Clohessy–Wiltshire benchmark. -/
noncomputable def cwInitialCov : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks ((1e-4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
    ((1e-9 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

theorem cwInitialCov_def :
    cwInitialCov =
      Matrix.fromBlocks ((1e-4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0
        ((1e-9 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  rfl

/-- The initial Clohessy–Wiltshire covariance matrix `cwInitialCov` is symmetric. -/
theorem cwInitialCov_isSymm : cwInitialCov.IsSymm := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [cwInitialCov, Matrix.fromBlocks, Matrix.one_apply, eq_comm]

/-- The initial Clohessy–Wiltshire covariance matrix `cwInitialCov` is positive definite. -/
theorem cwInitialCov_posDef : cwInitialCov.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨cwInitialCov_isSymm, fun x hx ↦ ?_⟩
  have hquad :
      star x ⬝ᵥ cwInitialCov *ᵥ x =
        (1e-4 : ℝ) * ∑ i : Fin 3, (x (Sum.inl i)) ^ 2 +
          (1e-9 : ℝ) * ∑ i : Fin 3, (x (Sum.inr i)) ^ 2 := by
    rw [cwInitialCov_def, Matrix.fromBlocks_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      dotProduct, star_trivial, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring
  rw [hquad]
  have hne : ∃ idx : Fin 3 ⊕ Fin 3, x idx ≠ 0 := Function.ne_iff.mp hx
  have hnonneg₁ : 0 ≤ ∑ i : Fin 3, (x (Sum.inl i)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hnonneg₂ : 0 ≤ ∑ i : Fin 3, (x (Sum.inr i)) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  rcases hne with ⟨i | i, hi⟩
  · have hpos₁ : 0 < ∑ j : Fin 3, (x (Sum.inl j)) ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have h1 : 0 < (1e-4 : ℝ) * ∑ j : Fin 3, (x (Sum.inl j)) ^ 2 := by positivity
    have h2 : 0 ≤ (1e-9 : ℝ) * ∑ j : Fin 3, (x (Sum.inr j)) ^ 2 := by positivity
    linarith
  · have hpos₂ : 0 < ∑ j : Fin 3, (x (Sum.inr j)) ^ 2 :=
      Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have h1 : 0 ≤ (1e-4 : ℝ) * ∑ j : Fin 3, (x (Sum.inl j)) ^ 2 := by positivity
    have h2 : 0 < (1e-9 : ℝ) * ∑ j : Fin 3, (x (Sum.inr j)) ^ 2 := by positivity
    linarith

/-- Nonlinear relative angle measurement model
`y = [arctan(y / x) + η_1, arcsin(z / √(x^2 + y^2 + z^2)) + η_2]^T`. -/
noncomputable def cwAngleMeas (x y z η₁ η₂ : ℝ) : Fin 2 → ℝ :=
  ![Real.arctan (y / x) + η₁, Real.arcsin (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) + η₂]

@[simp]
theorem cwAngleMeas_zero (x y z η₁ η₂ : ℝ) :
    cwAngleMeas x y z η₁ η₂ 0 = Real.arctan (y / x) + η₁ := by
  rfl

@[simp]
theorem cwAngleMeas_one (x y z η₁ η₂ : ℝ) :
    cwAngleMeas x y z η₁ η₂ 1 =
      Real.arcsin (z / Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2)) + η₂ := by
  rfl

/-- Support values `η_k ∈ {10^{-3}, -3 × 10^{-3}, -9 × 10^{-3}}` (rad) of the discrete
non-Gaussian measurement noise distribution. -/
noncomputable def table1NoiseVal : Fin 3 → ℝ :=
  ![(1 : ℝ) / 1000, (-3 : ℝ) / 1000, (-9 : ℝ) / 1000]

/-- Probability masses `P(η_k) ∈ {15/18, 2/18, 1/18}` of the discrete non-Gaussian measurement
noise distribution. -/
noncomputable def table1NoiseProb : Fin 3 → ℝ :=
  ![(15 : ℝ) / 18, (2 : ℝ) / 18, (1 : ℝ) / 18]

/-- Every probability mass of the discrete non-Gaussian noise distribution is non-negative. -/
theorem table1NoiseProb_nonneg (i : Fin 3) : 0 ≤ table1NoiseProb i := by
  fin_cases i <;> simp [table1NoiseProb] <;> norm_num

/-- The probability masses of the discrete non-Gaussian noise distribution sum to `1`. -/
theorem sum_table1NoiseProb_eq_one : ∑ i : Fin 3, table1NoiseProb i = 1 := by
  simp only [Fin.sum_univ_three, table1NoiseProb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The discrete non-Gaussian measurement noise distribution has exact zero mean (`E[η] = 0`). -/
theorem table1Noise_mean_eq_zero :
    ∑ i : Fin 3, table1NoiseProb i * table1NoiseVal i = 0 := by
  simp only [Fin.sum_univ_three, table1NoiseProb, table1NoiseVal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The discrete non-Gaussian measurement noise distribution has variance
`E[η^2] = 19 / 3000000`. -/
theorem table1Noise_variance_eq :
    ∑ i : Fin 3, table1NoiseProb i * (table1NoiseVal i) ^ 2 = 19 / 3000000 := by
  simp only [Fin.sum_univ_three, table1NoiseProb, table1NoiseVal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The variance of the discrete non-Gaussian measurement noise distribution is strictly
positive. -/
theorem table1Noise_variance_pos :
    0 < ∑ i : Fin 3, table1NoiseProb i * (table1NoiseVal i) ^ 2 := by
  rw [table1Noise_variance_eq]
  norm_num

/-- The discrete non-Gaussian measurement noise distribution has third central moment (skewness)
`E[η^3] = -16 / 375000000`. -/
theorem table1Noise_skewness_eq :
    ∑ i : Fin 3, table1NoiseProb i * (table1NoiseVal i) ^ 3 = -16 / 375000000 := by
  simp only [Fin.sum_univ_three, table1NoiseProb, table1NoiseVal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The discrete non-Gaussian measurement noise distribution has strictly non-zero (negative)
skewness. -/
theorem table1Noise_skewness_ne_zero :
    ∑ i : Fin 3, table1NoiseProb i * (table1NoiseVal i) ^ 3 ≠ 0 := by
  rw [table1Noise_skewness_eq]
  norm_num

/-- The discrete non-Gaussian measurement noise distribution has fourth central moment (kurtosis)
`E[η^4] = 1123 / 3000000000000`. -/
theorem table1Noise_kurtosis_eq :
    ∑ i : Fin 3, table1NoiseProb i * (table1NoiseVal i) ^ 4 = 1123 / 3000000000000 := by
  simp only [Fin.sum_univ_three, table1NoiseProb, table1NoiseVal, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num

/-- The fourth central moment (kurtosis) of the discrete non-Gaussian measurement noise
distribution is strictly positive. -/
theorem table1Noise_kurtosis_pos :
    0 < ∑ i : Fin 3, table1NoiseProb i * (table1NoiseVal i) ^ 4 := by
  rw [table1Noise_kurtosis_eq]
  norm_num

/-- Genuine discrete probability measure on `Fin 1 → ℝ` supported on the three atoms
`![10^{-3}], ![-3 × 10^{-3}], ![-9 × 10^{-3}]` with weights `15/18, 2/18, 1/18`. -/
noncomputable def table1NoiseMeasure : Measure (Fin 1 → ℝ) :=
  ∑ i : Fin 3, ENNReal.ofReal (table1NoiseProb i) • Measure.dirac ![table1NoiseVal i]

theorem table1NoiseMeasure_def :
    table1NoiseMeasure =
      ∑ i : Fin 3, ENNReal.ofReal (table1NoiseProb i) • Measure.dirac ![table1NoiseVal i] := by
  rfl

/-- `table1NoiseMeasure` is a probability measure on `Fin 1 → ℝ`. -/
theorem isProbabilityMeasure_table1NoiseMeasure :
    IsProbabilityMeasure table1NoiseMeasure := by
  constructor
  rw [table1NoiseMeasure_def, Fin.sum_univ_three]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (table1NoiseProb_nonneg 0) (table1NoiseProb_nonneg 1),
    ← ENNReal.ofReal_add (add_nonneg (table1NoiseProb_nonneg 0) (table1NoiseProb_nonneg 1))
      (table1NoiseProb_nonneg 2)]
  have hsum := sum_table1NoiseProb_eq_one
  rw [Fin.sum_univ_three] at hsum
  rw [hsum, ENNReal.ofReal_one]

private theorem integral_table1NoiseMeasure (f : (Fin 1 → ℝ) → ℝ) :
    ∫ x, f x ∂table1NoiseMeasure = ∑ i : Fin 3, table1NoiseProb i * f ![table1NoiseVal i] := by
  rw [table1NoiseMeasure_def, Fin.sum_univ_three]
  have hint :
      ∀ i : Fin 3,
        Integrable f (ENNReal.ofReal (table1NoiseProb i) • Measure.dirac ![table1NoiseVal i]) :=
    fun i ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure ((hint 0).add_measure (hint 1)) (hint 2),
    integral_add_measure (hint 0) (hint 1)]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (table1NoiseProb_nonneg _), smul_eq_mul, Fin.sum_univ_three]

/-- The Bochner expectation `expectVec table1NoiseMeasure id` vanishes identically. -/
theorem expectVec_table1NoiseMeasure :
    expectVec table1NoiseMeasure id = 0 := by
  ext j
  fin_cases j
  rw [expectVec_apply, integral_table1NoiseMeasure]
  simpa [Matrix.cons_val_zero] using table1Noise_mean_eq_zero

/-- The Bochner covariance matrix `covYY table1NoiseMeasure id` equals `![![19 / 3000000]]`. -/
theorem covYY_table1NoiseMeasure :
    covYY table1NoiseMeasure id = ![![(19 : ℝ) / 3000000]] := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [covYY_apply, devVec_apply, expectVec_table1NoiseMeasure, Pi.zero_apply, sub_zero,
    id_eq, integral_table1NoiseMeasure]
  simpa [sq, Matrix.cons_val_fin_one] using table1Noise_variance_eq

/-- The Bochner skewness tensor `skewnessTensor table1NoiseMeasure id 0` equals the `1 × 1`
constant matrix with entry `-16 / 375000000`. -/
theorem skewnessTensor_table1NoiseMeasure :
    skewnessTensor table1NoiseMeasure id 0 = Matrix.of fun _ _ ↦ (-16 : ℝ) / 375000000 := by
  ext ⟨i, j⟩ k
  fin_cases i
  fin_cases j
  fin_cases k
  simp only [skewnessTensor_apply, id_eq, Pi.zero_apply, sub_zero, integral_table1NoiseMeasure,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  have hpow :
      (∑ a : Fin 3, table1NoiseProb a *
          (table1NoiseVal a * (table1NoiseVal a * table1NoiseVal a))) =
        ∑ a : Fin 3, table1NoiseProb a * (table1NoiseVal a) ^ 3 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hpow]
  exact table1Noise_skewness_eq

/-- The Bochner kurtosis tensor `kurtosisTensor table1NoiseMeasure id 0` equals the `1 × 1`
constant matrix with entry `1123 / 3000000000000`. -/
theorem kurtosisTensor_table1NoiseMeasure :
    kurtosisTensor table1NoiseMeasure id 0 = Matrix.of fun _ _ ↦ (1123 : ℝ) / 3000000000000 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i
  fin_cases j
  fin_cases k
  fin_cases l
  simp only [kurtosisTensor_apply, id_eq, Pi.zero_apply, sub_zero, integral_table1NoiseMeasure,
    Matrix.cons_val_fin_one, Matrix.of_apply]
  have hpow :
      (∑ a : Fin 3, table1NoiseProb a *
          (table1NoiseVal a * table1NoiseVal a * (table1NoiseVal a * table1NoiseVal a))) =
        ∑ a : Fin 3, table1NoiseProb a * (table1NoiseVal a) ^ 4 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hpow]
  exact table1Noise_kurtosis_eq

/-- Exact determinant of the `2 × 2` scalar augmented measurement covariance `augCovYY` for the
non-Gaussian discrete noise measure `table1NoiseMeasure`:
`det P_{YY} = 8000 / 27000000000000000000`. -/
theorem det_augCovYY_table1NoiseMeasure :
    (augCovYY
      (covYY table1NoiseMeasure id)
      (covYY2 table1NoiseMeasure id)
      (covY2Y table1NoiseMeasure id)
      (covY2Y2 table1NoiseMeasure id)).det =
      8000 / 27000000000000000000 := by
  have hcovY2Y :
      covY2Y table1NoiseMeasure id = Matrix.of fun _ _ ↦ (-16 : ℝ) / 375000000 := by
    rw [← (skewnessTensor_zero_eq_covY2Y_of_expectVec_eq_zero table1NoiseMeasure id
      expectVec_table1NoiseMeasure).1, skewnessTensor_table1NoiseMeasure]
  have hcovYY2 :
      covYY2 table1NoiseMeasure id = Matrix.of fun _ _ ↦ (-16 : ℝ) / 375000000 := by
    have h1 := (skewnessTensor_zero_eq_covY2Y_of_expectVec_eq_zero table1NoiseMeasure id
      expectVec_table1NoiseMeasure).2
    have h2 : (skewnessTensor table1NoiseMeasure id 0)ᵀ = covYY2 table1NoiseMeasure id := by
      rw [h1, Matrix.transpose_transpose]
    rw [← h2, skewnessTensor_table1NoiseMeasure]
    rfl
  have hcovY2Y2 :
      covY2Y2 table1NoiseMeasure id = Matrix.of fun _ _ ↦ (1123 : ℝ) / 3000000000000 := by
    rw [← kurtosisTensor_zero_eq_covY2Y2_of_expectVec_eq_zero table1NoiseMeasure id
      expectVec_table1NoiseMeasure, kurtosisTensor_table1NoiseMeasure]
  let e : Fin 1 ⊕ (Fin 1 × Fin 1) ≃ Fin 2 :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      invFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr (0, 0)
      left_inv := by
        rintro (i | ⟨i, j⟩)
        · fin_cases i; rfl
        · fin_cases i; fin_cases j; rfl
      right_inv := by
        intro i
        fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
  have h00 : e.symm 0 = Sum.inl 0 := rfl
  have h11 : e.symm 1 = Sum.inr (0, 0) := rfl
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, h00, h11, augCovYY_apply_inl_inl,
    augCovYY_apply_inl_inr, augCovYY_apply_inr_inl, augCovYY_apply_inr_inr, Matrix.vec]
  rw [covYY_table1NoiseMeasure, hcovYY2, hcovY2Y, hcovY2Y2]
  simp only [Matrix.cons_val_zero, Matrix.of_apply]
  norm_num

/-- Non-vacuity witness for scalar quadratic estimator invertibility: the augmented measurement
covariance `augCovYY` of `table1NoiseMeasure` has unit determinant (is invertible). -/
theorem isUnit_det_augCovYY_table1NoiseMeasure :
    IsUnit
      (augCovYY
        (covYY table1NoiseMeasure id)
        (covYY2 table1NoiseMeasure id)
        (covY2Y table1NoiseMeasure id)
        (covY2Y2 table1NoiseMeasure id)).det := by
  rw [det_augCovYY_table1NoiseMeasure]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Monte Carlo state estimation error vector `ε_i = x̂_i - x_{true}`. -/
def mcStateError {d : ℕ} (xHat xTrue : Fin d → ℝ) : Fin d → ℝ :=
  xHat - xTrue

@[simp]
theorem mcStateError_apply {d : ℕ} (xHat xTrue : Fin d → ℝ) (j : Fin d) :
    mcStateError xHat xTrue j = xHat j - xTrue j := by
  rfl

/-- Filter-estimated position error standard deviation `σ_{pos,EST} = √(P_{xx} + P_{yy} + P_{zz})`
from the `3 × 3` position covariance block. -/
noncomputable def estPosStd (Ppos : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (Ppos 0 0 + Ppos 1 1 + Ppos 2 2)

theorem estPosStd_def (Ppos : Matrix (Fin 3) (Fin 3) ℝ) :
    estPosStd Ppos = Real.sqrt (Ppos 0 0 + Ppos 1 1 + Ppos 2 2) := by
  rfl

/-- The filter-estimated position error standard deviation equals `√(tr P_{pos})`. -/
theorem estPosStd_eq_sqrt_trace (Ppos : Matrix (Fin 3) (Fin 3) ℝ) :
    estPosStd Ppos = Real.sqrt Ppos.trace := by
  simp [estPosStd_def, Matrix.trace, Fin.sum_univ_three]

/-- Filter-estimated velocity error standard deviation
`σ_{vel,EST} = √(P_{v_x v_x} + P_{v_y v_y} + P_{v_z v_z})` from the `3 × 3` velocity covariance
block. -/
noncomputable def estVelStd (Pvel : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (Pvel 0 0 + Pvel 1 1 + Pvel 2 2)

theorem estVelStd_def (Pvel : Matrix (Fin 3) (Fin 3) ℝ) :
    estVelStd Pvel = Real.sqrt (Pvel 0 0 + Pvel 1 1 + Pvel 2 2) := by
  rfl

/-- The filter-estimated velocity error standard deviation equals `√(tr P_{vel})`. -/
theorem estVelStd_eq_sqrt_trace (Pvel : Matrix (Fin 3) (Fin 3) ℝ) :
    estVelStd Pvel = Real.sqrt Pvel.trace := by
  simp [estVelStd_def, Matrix.trace, Fin.sum_univ_three]

/-- Effective Monte Carlo error standard deviation
`σ_{EFF} = √(∑_{j=1}^3 ∑_{i=1}^{N_{MC}} (ε_{j,i} - ε̂_j)^2)` across a `3`-component position or
velocity block over `Nmc` Monte Carlo runs. -/
noncomputable def effErrorStd {Nmc : ℕ}
    (ε : Fin Nmc → Fin 3 → ℝ) (εHat : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ∑ i : Fin Nmc, (ε i j - εHat j) ^ 2)

theorem effErrorStd_def {Nmc : ℕ}
    (ε : Fin Nmc → Fin 3 → ℝ) (εHat : Fin 3 → ℝ) :
    effErrorStd ε εHat = Real.sqrt (∑ j : Fin 3, ∑ i : Fin Nmc, (ε i j - εHat j) ^ 2) := by
  rfl

/-- The effective Monte Carlo error standard deviation is non-negative. -/
theorem effErrorStd_nonneg {Nmc : ℕ}
    (ε : Fin Nmc → Fin 3 → ℝ) (εHat : Fin 3 → ℝ) :
    0 ≤ effErrorStd ε εHat :=
  Real.sqrt_nonneg _

end Papers.arxiv_2506_06256

end
