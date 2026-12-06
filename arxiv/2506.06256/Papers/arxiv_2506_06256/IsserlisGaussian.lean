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

public import Papers.arxiv_2506_06256.QEKF
public import TauCeti.Probability.Distributions.Gaussian.MixedMoments
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Isserlis' Gaussian Moment Closure and QEKF-to-EKF Reduction

This module formalizes the Gaussian moment closure results of Section IV (`main.tex:293-297`,
Eqs. (45)-(46)) and the QEKF-to-EKF reduction under Gaussian zero-skewness assumptions
(`main.tex:391`) of `arXiv:2506.06256v1`:

1. **Isserlis skewness and kurtosis formulas**: `isserlisSkewness : Matrix (n × n) n ℝ` (typed
   consistently with Section III's `skewnessTensor`) and `isserlisKurtosis`, together with genuine
   probabilistic proofs for random vectors following `ProbabilityTheory.multivariateGaussian m S`
   via `TauCeti.Probability.Distributions.Gaussian.{MixedMoments,Multivariate}`.
2. **Algebraic Isserlis closure**: matrix-operator representation of `isserlisKurtosis`,
   equivariance under linear transformations `H^[2] K (H^[2])^T = isserlisKurtosis (H P H^T)`, and
   closure of the 8-term additive-noise formula `additiveNoiseCovY2Y2` / `qekfCovY2Y2`.
3. **Full QEKF-to-EKF reduction**: reduction of the augmented normal equations, actual
   matrix-inverse gain `qekfKalmanGain`, state update `qekfUpdateMean`, covariance update
   `qekfUpdateCov`, and `optimalQuadraticEstimator` to the canonical EKF
   (`ProbabilityTheory.kalmanFilterGain`) under zero skewness, together with the scalar (`Fin 1`)
   Gaussian specialization proving strict invertibility of the augmented measurement covariance
   (`det = 2 * P_{yy}^3 > 0`).

## Main declarations

* `Papers.arxiv_2506_06256.isserlisSkewness`, `Papers.arxiv_2506_06256.isserlisKurtosis`:
  Gaussian third- and fourth-order central moment tensors (Eqs. (45)-(46)).
* `Papers.arxiv_2506_06256.expectVec_eq_of_hasLaw_multivariateGaussian`,
  `Papers.arxiv_2506_06256.skewnessTensor_eq_isserlisSkewness_of_hasLaw_multivariateGaussian`,
  `Papers.arxiv_2506_06256.kurtosisTensor_eq_isserlisKurtosis_of_hasLaw_multivariateGaussian`:
  Genuine probabilistic proofs that a multivariate Gaussian random vector has mean `m`, vanishing
  skewness tensor `S_{xxx} = 0`, and fourth central moment equal to `isserlisKurtosis S`.
* `Papers.arxiv_2506_06256.isserlisKurtosis_eq_matrix_sum`,
  `Papers.arxiv_2506_06256.matSq_mul_isserlisKurtosis_mul_transpose`,
  `Papers.arxiv_2506_06256.additiveNoiseCovY2Y2_isserlis_eq_isserlisKurtosis`,
  `Papers.arxiv_2506_06256.qekfCovY2Y2_isserlis_eq_isserlisKurtosis`: Algebraic Isserlis closure
  under linear transformations and independent additive Gaussian noise.
* `Papers.arxiv_2506_06256.qekf_reduces_to_ekf_of_zero_skewness`,
  `Papers.arxiv_2506_06256.qekfKalmanGain_eq_augGain_ekf_of_isUnit_blocks`,
  `Papers.arxiv_2506_06256.scalar_qekf_gaussian_reduces_to_ekf`: Full QEKF-to-EKF reduction
  under zero skewness and scalar Gaussian invertibility.

## Source correspondence

* `main.tex:293-297` (Eqs. (45)-(46)): Isserlis' Gaussian skewness and kurtosis tensor formulas
  and probabilistic verification for multivariate Gaussian random vectors (`isserlisSkewness`,
  `isserlisKurtosis`, `skewnessTensor_eq_isserlisSkewness_of_hasLaw_multivariateGaussian`,
  `kurtosisTensor_eq_isserlisKurtosis_of_hasLaw_multivariateGaussian`,
  `qekfCovY2Y2_isserlis_eq_isserlisKurtosis`).
* `main.tex:391`: QEKF reduction to EKF when Gaussian skewness vanishes (`P_{xy^[2]} = 0`,
  `P_{yy^[2]} = 0`), both in general dimension (`qekf_reduces_to_ekf_of_zero_skewness`,
  `qekfKalmanGain_eq_augGain_ekf_of_isUnit_blocks`) and in the scalar benchmark
  (`scalar_qekf_gaussian_reduces_to_ekf`).
-/

public section

namespace Papers.arxiv_2506_06256

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker MatrixOrder

variable {Ω m n : Type*}

/-! ### Isserlis' Gaussian Skewness and Kurtosis Formulas -/

/-- Under a Gaussian distribution, the matricized third central moment (skewness tensor) vanishes
identically: `S_{xxx} = 0 : Matrix (n × n) n ℝ`, typed consistently with Section III's
`skewnessTensor`. -/
def isserlisSkewness : Matrix (n × n) n ℝ :=
  0

theorem isserlisSkewness_def :
    (isserlisSkewness : Matrix (n × n) n ℝ) = 0 := by
  rfl

@[simp]
theorem isserlisSkewness_apply (ij : n × n) (k : n) :
    isserlisSkewness ij k = 0 := by
  rfl

/-- Under Isserlis' Gaussian skewness (`S_{xxx} = 0`), the QEKF state-to-squared-measurement
cross-covariance vanishes: `qekfCovXY2 isserlisSkewness H = 0`. -/
@[simp]
theorem qekfCovXY2_isserlisSkewness [Fintype n] (H : Matrix m n ℝ) :
    qekfCovXY2 (isserlisSkewness : Matrix (n × n) n ℝ) H = 0 := by
  simp [qekfCovXY2_def, isserlisSkewness_def]

/-- Under Isserlis' Gaussian state skewness (`S_{xxx} = 0`), the third-order measurement moment
reduces to the transposed noise skewness: `qekfCovYY2 isserlisSkewness H Sη = Sηᵀ`. -/
@[simp]
theorem qekfCovYY2_isserlisSkewness [Fintype n] (H : Matrix m n ℝ) (Sη : Matrix (m × m) m ℝ) :
    qekfCovYY2 (isserlisSkewness : Matrix (n × n) n ℝ) H Sη = Sηᵀ := by
  simp [qekfCovYY2_def, isserlisSkewness_def]

/-- Isserlis' fourth-order central moment (kurtosis tensor) formula for a Gaussian distribution
with covariance matrix `P`:
`K_{(i,j),(k,m)} = P_{ij} P_{km} + P_{ik} P_{jm} + P_{im} P_{jk}`. -/
def isserlisKurtosis (P : Matrix n n ℝ) : Matrix (n × n) (n × n) ℝ :=
  Matrix.of fun ij km ↦
    P ij.1 ij.2 * P km.1 km.2 + P ij.1 km.1 * P ij.2 km.2 + P ij.1 km.2 * P ij.2 km.1

theorem isserlisKurtosis_def (P : Matrix n n ℝ) :
    isserlisKurtosis P =
      Matrix.of fun ij km ↦
        P ij.1 ij.2 * P km.1 km.2 + P ij.1 km.1 * P ij.2 km.2 + P ij.1 km.2 * P ij.2 km.1 := by
  rfl

@[simp]
theorem isserlisKurtosis_apply (P : Matrix n n ℝ) (ij km : n × n) :
    isserlisKurtosis P ij km =
      P ij.1 ij.2 * P km.1 km.2 + P ij.1 km.1 * P ij.2 km.2 + P ij.1 km.2 * P ij.2 km.1 := by
  rfl

/-- If `P` is symmetric, then `isserlisKurtosis P` is symmetric. -/
theorem isserlisKurtosis_isSymm {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (isserlisKurtosis P).IsSymm := by
  ext ij km
  simp only [transpose_apply, isserlisKurtosis_apply]
  rw [hP.apply ij.1 km.1, hP.apply ij.2 km.2, hP.apply ij.1 km.2, hP.apply ij.2 km.1]
  ring

/-! ### Probabilistic Verification for Genuine Multivariate Gaussian Random Vectors -/

/-- The coordinatewise mean `expectVec` of a random vector `X : Ω → EuclideanSpace ℝ n` with law
`multivariateGaussian μVec S` equals `μVec`. -/
theorem expectVec_eq_of_hasLaw_multivariateGaussian [Fintype n] [DecidableEq n]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {μVec : EuclideanSpace ℝ n} {S : Matrix n n ℝ}
    (hX : HasLaw X (multivariateGaussian μVec S) μ) :
    expectVec μ (fun ω i ↦ X ω i) = fun i ↦ μVec i := by
  ext i
  rw [expectVec_apply]
  have hComp : (∫ ω, X ω i ∂μ) = ∫ x, x i ∂multivariateGaussian μVec S :=
    hX.integral_comp (f := fun x : EuclideanSpace ℝ n ↦ x i) (by fun_prop)
  rw [hComp, TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Negation symmetry of the standard Gaussian measure on `EuclideanSpace ℝ n`. -/
private theorem stdGaussian_map_neg [Fintype n] :
    (stdGaussian (EuclideanSpace ℝ n)).map (fun x : EuclideanSpace ℝ n ↦ -x) =
      stdGaussian (EuclideanSpace ℝ n) := by
  simpa using ProbabilityTheory.stdGaussian_map
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ n))

/-- The centered third-order moment of a multivariate Gaussian random vector vanishes identically:
`skewnessTensor μ (fun ω i ↦ X ω i) (fun i ↦ μVec i) = isserlisSkewness` (`= 0`). -/
theorem skewnessTensor_eq_isserlisSkewness_of_hasLaw_multivariateGaussian
    [Fintype n] [DecidableEq n]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {μVec : EuclideanSpace ℝ n} {S : Matrix n n ℝ}
    (hX : HasLaw X (multivariateGaussian μVec S) μ) :
    skewnessTensor μ (fun ω i ↦ X ω i) (fun i ↦ μVec i) = isserlisSkewness := by
  ext ij k
  rw [skewnessTensor_apply, isserlisSkewness_apply]
  have hComp :
      (∫ ω, (X ω ij.1 - μVec ij.1) * ((X ω ij.2 - μVec ij.2) * (X ω k - μVec k)) ∂μ) =
        ∫ y, (y ij.1 - μVec ij.1) * ((y ij.2 - μVec ij.2) * (y k - μVec k))
          ∂multivariateGaussian μVec S :=
    hX.integral_comp
      (f := fun y : EuclideanSpace ℝ n ↦
        (y ij.1 - μVec ij.1) * ((y ij.2 - μVec ij.2) * (y k - μVec k)))
      (by fun_prop)
  rw [hComp]
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hMap :
      (∫ y, (y ij.1 - μVec ij.1) * ((y ij.2 - μVec ij.2) * (y k - μVec k))
          ∂multivariateGaussian μVec S) =
        ∫ x, L x ij.1 * (L x ij.2 * L x k) ∂stdGaussian (EuclideanSpace ℝ n) := by
    rw [multivariateGaussian, integral_map (by fun_prop) (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [L]
  rw [hMap]
  have hNeg :
      (∫ x, L x ij.1 * (L x ij.2 * L x k) ∂stdGaussian (EuclideanSpace ℝ n)) =
        -(∫ x, L x ij.1 * (L x ij.2 * L x k) ∂stdGaussian (EuclideanSpace ℝ n)) := by
    conv_lhs => rw [← stdGaussian_map_neg (n := n)]
    rw [integral_map (by fun_prop) (by fun_prop), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [map_neg, PiLp.neg_apply]
    ring
  linarith

/-- Isserlis' fourth-moment theorem for genuine multivariate Gaussian random vectors: if `X` has law
`multivariateGaussian μVec S` with positive-semidefinite covariance `S`, then its centered kurtosis
tensor `kurtosisTensor μ (fun ω i ↦ X ω i) (fun i ↦ μVec i)` equals `isserlisKurtosis S`. -/
theorem kurtosisTensor_eq_isserlisKurtosis_of_hasLaw_multivariateGaussian
    [Fintype n] [DecidableEq n]
    {_ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    {μVec : EuclideanSpace ℝ n} {S : Matrix n n ℝ}
    (hX : HasLaw X (multivariateGaussian μVec S) μ) (hS : S.PosSemidef) :
    kurtosisTensor μ (fun ω i ↦ X ω i) (fun i ↦ μVec i) = isserlisKurtosis S := by
  ext ij km
  rw [kurtosisTensor_apply, isserlisKurtosis_apply]
  have hReorder :
      (∫ ω, ((X ω km.1 - μVec km.1) * (X ω ij.1 - μVec ij.1)) *
          ((X ω ij.2 - μVec ij.2) * (X ω km.2 - μVec km.2)) ∂μ) =
        ∫ ω, (X ω ij.1 - μVec ij.1) * (X ω ij.2 - μVec ij.2) *
          (X ω km.1 - μVec km.1) * (X ω km.2 - μVec km.2) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    ring
  rw [hReorder]
  exact hX.integral_mul_mul_mul_sub_multivariateGaussian hS ij.1 ij.2 km.1 km.2

/-! ### Algebraic Isserlis Closure under Linear Maps and Additive Noise -/

/-- Matrix-operator representation of Isserlis' Gaussian kurtosis: for any symmetric covariance
matrix `P`, `isserlisKurtosis P` equals the sum of the rank-one outer product `v(P) v(P)^T`, the
Kronecker square `P ⊗ₖ P`, and the permuted Kronecker product `m(v(P) ⊗ I) (P^T ⊗ I)`. -/
theorem isserlisKurtosis_eq_matrix_sum [Fintype n] [DecidableEq n]
    {P : Matrix n n ℝ} (hP : P.IsSymm) :
    isserlisKurtosis P =
      Matrix.vecMulVec (Matrix.vec P) (Matrix.vec P) + (P ⊗ₖ P) +
        matReshape (vecKroneckerId (Matrix.vec P)) * (Pᵀ ⊗ₖ (1 : Matrix n n ℝ)) := by
  ext ij km
  simp only [isserlisKurtosis_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.vec,
    kroneckerMap_apply, matReshape_vecKroneckerId_mul_kronecker_one_of_isSymm P hP]
  rw [hP.apply ij.2 ij.1, hP.apply km.2 km.1]

/-- Entrywise expansion of `(H P H^T)_{x,y}` as a double sum over `i, j : n`. -/
private theorem mul_mul_transpose_apply [Fintype n]
    (H : Matrix m n ℝ) (P : Matrix n n ℝ) (x y : m) :
    (H * P * Hᵀ) x y = ∑ i : n, ∑ j : n, H x i * H y j * P i j := by
  simp only [Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Entrywise expansion of a product `(H P H^T)_{a,b} (H P H^T)_{c,d}` as a 4-fold sum over `n`. -/
private theorem mul_mul_transpose_mul_apply [Fintype n]
    (H : Matrix m n ℝ) (P : Matrix n n ℝ) (a b c d : m) :
    (H * P * Hᵀ) a b * (H * P * Hᵀ) c d =
      ∑ p1 : n, ∑ p2 : n, ∑ q1 : n, ∑ q2 : n,
        H a p1 * H b p2 * H c q1 * H d q2 * (P p1 p2 * P q1 q2) := by
  rw [mul_mul_transpose_apply H P a b, mul_mul_transpose_apply H P c d, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p1 _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p2 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q1 _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q2 _ ↦ ?_
  ring

/-- Linear-transformation equivariance of Isserlis' kurtosis formula: propagating
`isserlisKurtosis Pxx` through the Kronecker-squared Jacobian `H^[2] = H ⊗ₖ H` yields Isserlis'
kurtosis of the transformed covariance `H Pxx H^T`. -/
theorem matSq_mul_isserlisKurtosis_mul_transpose [Fintype n]
    (H : Matrix m n ℝ) (Pxx : Matrix n n ℝ) :
    matSq H * isserlisKurtosis Pxx * (matSq H)ᵀ =
      isserlisKurtosis (H * Pxx * Hᵀ) := by
  ext ij km
  rw [isserlisKurtosis_apply,
    mul_mul_transpose_mul_apply H Pxx ij.1 ij.2 km.1 km.2,
    mul_mul_transpose_mul_apply H Pxx ij.1 km.1 ij.2 km.2,
    mul_mul_transpose_mul_apply H Pxx ij.1 km.2 ij.2 km.1]
  simp only [Matrix.mul_apply, transpose_apply, matSq_apply, isserlisKurtosis_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun p1 _ ↦
        Finset.sum_congr rfl fun p2 _ ↦
          Finset.sum_congr rfl fun q1 _ ↦
            Finset.sum_congr rfl fun q2 _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun p1 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q1 _ ↦
        Finset.sum_congr rfl fun p2 _ ↦
          Finset.sum_congr rfl fun q2 _ ↦ ?_
      ring
  · refine Finset.sum_congr rfl fun p1 _ ↦ ?_
    have hInner :
        (∑ p2 : n, ∑ q1 : n, ∑ q2 : n,
            H ij.1 p1 * H ij.2 p2 * (Pxx p1 q2 * Pxx p2 q1) * (H km.1 q1 * H km.2 q2)) =
          ∑ p2 : n, ∑ q2 : n, ∑ q1 : n,
            H ij.1 p1 * H ij.2 p2 * (Pxx p1 q2 * Pxx p2 q1) * (H km.1 q1 * H km.2 q2) := by
      refine Finset.sum_congr rfl fun p2 _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hInner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q2 _ ↦
      Finset.sum_congr rfl fun p2 _ ↦
        Finset.sum_congr rfl fun q1 _ ↦ ?_
    ring

/-- Additive-noise closure of Isserlis' Gaussian kurtosis: for symmetric covariance matrices
`PyyBar` and `Pη`, combining their Isserlis fourth moments via the 8-term expansion
`additiveNoiseCovY2Y2` produces the Isserlis kurtosis of `PyyBar + Pη`. -/
theorem additiveNoiseCovY2Y2_isserlis_eq_isserlisKurtosis [Fintype m] [DecidableEq m]
    {PyyBar Pη : Matrix m m ℝ} (hPyy : PyyBar.IsSymm) (hPη : Pη.IsSymm) :
    additiveNoiseCovY2Y2 PyyBar (isserlisKurtosis PyyBar) Pη (isserlisKurtosis Pη) =
      isserlisKurtosis (PyyBar + Pη) := by
  ext ij kl
  rw [additiveNoiseCovY2Y2_apply_of_isSymm _ _ hPyy hPη]
  simp only [isserlisKurtosis_apply, Matrix.add_apply]
  ring

/-- Gaussian additive-noise closure for the QEKF fourth-order measurement moment: when the prior
state covariance `Pxx` and measurement noise covariance `Pη` are symmetric and their fourth moments
follow Isserlis' Gaussian formula (`isserlisKurtosis`), the 8-term QEKF fourth-order measurement
moment `qekfCovY2Y2` equals Isserlis' kurtosis of the total measurement covariance
`qekfCovYY Pxx H Pη = H Pxx H^T + Pη`. -/
theorem qekfCovY2Y2_isserlis_eq_isserlisKurtosis [Fintype n] [Fintype m] [DecidableEq m]
    {Pxx : Matrix n n ℝ} (H : Matrix m n ℝ) {Pη : Matrix m m ℝ}
    (hPxx : Pxx.IsSymm) (hPη : Pη.IsSymm) :
    qekfCovY2Y2 Pxx (isserlisKurtosis Pxx) H Pη (isserlisKurtosis Pη) =
      isserlisKurtosis (qekfCovYY Pxx H Pη) := by
  rw [qekfCovY2Y2_eq_additiveNoiseCovY2Y2, matSq_mul_isserlisKurtosis_mul_transpose,
    ← qekfCleanCovYY_def,
    additiveNoiseCovY2Y2_isserlis_eq_isserlisKurtosis (qekfCleanCovYY_isSymm H hPxx) hPη,
    ← qekfCovYY_def]

/-! ### Full QEKF-to-EKF Reduction under Zero Skewness -/

private theorem augGain_zero_mul_transpose [Fintype m]
    (A B : Matrix n m ℝ) :
    augGain A (0 : Matrix n (m × m) ℝ) * (augGain B (0 : Matrix n (m × m) ℝ))ᵀ = A * Bᵀ := by
  ext i j
  simp [Matrix.mul_apply]

/-- Full QEKF-to-EKF reduction under zero state and noise skewness (`S_{xxx} = 0`, `S_{ηηη} = 0`)
for arbitrary finite state and measurement index types `n` and `m`: both third-order cross-moments
vanish, the augmented gain `K = [K_ekf, 0]` built from `ProbabilityTheory.kalmanFilterGain` solves
the coupled augmented normal equations `K P_{YY} = P_{xY}`, and both the QEKF mean update and
covariance update collapse identically to the linear EKF updates. -/
theorem qekf_reduces_to_ekf_of_zero_skewness [Fintype n] [Fintype m] [DecidableEq m]
    (xHatMinus : n → ℝ) (δy : m → ℝ)
    (PxxMinus : Matrix n n ℝ) (H : Matrix m n ℝ) (Pη : Matrix m m ℝ)
    (Py2y2 : Matrix (m × m) (m × m) ℝ)
    (hPyy : qekfCovYY PxxMinus H Pη * (qekfCovYY PxxMinus H Pη)⁻¹ = 1) :
    let Pyy : Matrix m m ℝ := qekfCovYY PxxMinus H Pη
    let K_ekf : Matrix n m ℝ := ProbabilityTheory.kalmanFilterGain H Pη PxxMinus
    let K : Matrix n (m ⊕ (m × m)) ℝ := augGain K_ekf 0
    qekfCovXY2 (0 : Matrix (n × n) n ℝ) H = 0 ∧
      qekfCovYY2 (0 : Matrix (n × n) n ℝ) H (0 : Matrix (m × m) m ℝ) = 0 ∧
      K * augCovYY Pyy 0 0 Py2y2 = augCovXY (qekfCovXY PxxMinus H) 0 ∧
      qekfUpdateMean xHatMinus K Pyy δy = xHatMinus + K_ekf *ᵥ δy ∧
      qekfUpdateCov PxxMinus K (augCovYY Pyy 0 0 Py2y2) =
        PxxMinus - K_ekf * Pyy * K_ekfᵀ := by
  dsimp only
  set Pyy : Matrix m m ℝ := qekfCovYY PxxMinus H Pη
  set K_ekf : Matrix n m ℝ := ProbabilityTheory.kalmanFilterGain H Pη PxxMinus
  have hK_ekf : K_ekf = qekfCovXY PxxMinus H * Pyy⁻¹ := by
    rw [show K_ekf = ProbabilityTheory.kalmanFilterGain H Pη PxxMinus from rfl,
      ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
      ← qekfCovYY_eq_kalmanInnovCov, ← qekfCovXY_def]
  have hPyy_left : Pyy⁻¹ * Pyy = 1 := mul_eq_one_comm.mp hPyy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [qekfCovXY2_def]
  · simp [qekfCovYY2_def]
  · rw [augGain_mul_augCovYY, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      add_zero, hK_ekf, Matrix.mul_assoc, hPyy_left, Matrix.mul_one, augCovXY_def]
  · rw [qekfUpdateMean_def, augGain_mulVec_augInnovation]
    simp
  · rw [qekfUpdateCov_def, augGain_mul_augCovYY, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, add_zero, augGain_zero_mul_transpose]

/-- Block-diagonal inverse of the zero-skewness augmented measurement covariance `augCovYY Pyy 0 0
Py2y2` whenever both diagonal blocks `Pyy` and `D = Py2y2 - v(Pyy) v(Pyy)^T` are invertible. -/
theorem inv_augCovYY_zero_skew [Fintype m] [DecidableEq m]
    (Pyy : Matrix m m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ)
    (hPyy : IsUnit Pyy)
    (hD : IsUnit (Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy))) :
    (augCovYY Pyy 0 0 Py2y2)⁻¹ =
      Matrix.fromBlocks Pyy⁻¹ 0 0
        (Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy))⁻¹ := by
  set D : Matrix (m × m) (m × m) ℝ :=
    Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy)
  have hPyyDet : IsUnit Pyy.det := (Matrix.isUnit_iff_isUnit_det Pyy).mp hPyy
  have hDDet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hAugDet : IsUnit (augCovYY Pyy 0 0 Py2y2).det := by
    rw [augCovYY_def, Matrix.det_fromBlocks_zero₁₂]
    exact hPyyDet.mul hDDet
  have hMul : augCovYY Pyy 0 0 Py2y2 * Matrix.fromBlocks Pyy⁻¹ 0 0 D⁻¹ = 1 := by
    rw [augCovYY_def]
    change Matrix.fromBlocks Pyy 0 0 D * Matrix.fromBlocks Pyy⁻¹ 0 0 D⁻¹ = 1
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_nonsing_inv Pyy hPyyDet, Matrix.mul_nonsing_inv D hDDet,
      Matrix.fromBlocks_one]
  calc
    (augCovYY Pyy 0 0 Py2y2)⁻¹
      = (augCovYY Pyy 0 0 Py2y2)⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = (augCovYY Pyy 0 0 Py2y2)⁻¹ *
          (augCovYY Pyy 0 0 Py2y2 * Matrix.fromBlocks Pyy⁻¹ 0 0 D⁻¹) := by rw [hMul]
    _ = ((augCovYY Pyy 0 0 Py2y2)⁻¹ * augCovYY Pyy 0 0 Py2y2) *
          Matrix.fromBlocks Pyy⁻¹ 0 0 D⁻¹ := by rw [Matrix.mul_assoc]
    _ = Matrix.fromBlocks Pyy⁻¹ 0 0 D⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hAugDet, Matrix.one_mul]

/-- When both diagonal blocks `Pyy` and `D = Py2y2 - v(Pyy) v(Pyy)^T` of the zero-skewness
augmented measurement covariance are invertible, the actual matrix-inverse QEKF gain
`qekfKalmanGain (augCovXY Pxy 0) (augCovYY Pyy 0 0 Py2y2)` collapses literally to
`augGain (Pxy * Pyy⁻¹) 0`, and `qekfUpdateMean`, `qekfUpdateCov`, and `optimalQuadraticEstimator`
all reduce identically to the linear EKF update. -/
theorem qekfKalmanGain_eq_augGain_ekf_of_isUnit_blocks [Fintype m] [DecidableEq m]
    (Pxy : Matrix n m ℝ) (Pyy : Matrix m m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ)
    (hPyy : IsUnit Pyy)
    (hD : IsUnit (Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy))) :
    qekfKalmanGain (augCovXY Pxy 0) (augCovYY Pyy 0 0 Py2y2) =
      augGain (Pxy * Pyy⁻¹) 0 := by
  rw [qekfKalmanGain_def, inv_augCovYY_zero_skew Pyy Py2y2 hPyy hD]
  ext i (j | jk)
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]

/-- Companion update and estimator reduction under invertible zero-skewness blocks:
`qekfUpdateMean`, `qekfUpdateCov`, and `optimalQuadraticEstimator` built from the actual
matrix-inverse gain `qekfKalmanGain` reduce literally to the linear EKF formulas. -/
theorem qekf_update_and_estimator_eq_ekf_of_isUnit_blocks [Fintype m] [DecidableEq m]
    (xHatMinus : n → ℝ) (yHat y : m → ℝ)
    (PxxMinus : Matrix n n ℝ) (Pxy : Matrix n m ℝ)
    (Pyy : Matrix m m ℝ) (Py2y2 : Matrix (m × m) (m × m) ℝ)
    (hPyy : IsUnit Pyy)
    (hD : IsUnit (Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy))) :
    let K := qekfKalmanGain (augCovXY Pxy 0) (augCovYY Pyy 0 0 Py2y2)
    qekfUpdateMean xHatMinus K Pyy (y - yHat) = xHatMinus + (Pxy * Pyy⁻¹) *ᵥ (y - yHat) ∧
      qekfUpdateCov PxxMinus K (augCovYY Pyy 0 0 Py2y2) =
        PxxMinus - (Pxy * Pyy⁻¹) * Pyy * (Pxy * Pyy⁻¹)ᵀ ∧
      optimalQuadraticEstimator xHatMinus yHat Pxy 0 Pyy 0 0 Py2y2 y =
        xHatMinus + (Pxy * Pyy⁻¹) *ᵥ (y - yHat) := by
  dsimp only
  have hK := qekfKalmanGain_eq_augGain_ekf_of_isUnit_blocks Pxy Pyy Py2y2 hPyy hD
  refine ⟨?_, ?_, ?_⟩
  · rw [hK, qekfUpdateMean_def, augGain_mulVec_augInnovation]
    simp
  · rw [hK, qekfUpdateCov_def, augGain_mul_augCovYY, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.mul_zero, add_zero, add_zero, augGain_zero_mul_transpose]
  · rw [optimalQuadraticEstimator_def, ← qekfKalmanGain_def, hK, augGain_mulVec_augInnovation]
    simp

/-- Scalar (`m = Fin 1`) Gaussian QEKF-to-EKF reduction (`main.tex:391`): whenever the scalar
measurement covariance satisfies `0 < Pyy 0 0` and its fourth moment follows Isserlis' Gaussian
formula `Py2y2 = isserlisKurtosis Pyy`, the quadratic Schur block equals `2 * (Pyy 0 0)^2 > 0`, the
full augmented covariance `augCovYY Pyy 0 0 (isserlisKurtosis Pyy)` is strictly invertible with
determinant `2 * (Pyy 0 0)^3 > 0`, and the actual matrix-inverse QEKF gain, mean update,
covariance update, and `optimalQuadraticEstimator` collapse identically to the linear EKF. -/
theorem scalar_qekf_gaussian_reduces_to_ekf [Fintype n]
    (xHatMinus : n → ℝ) (yHat y : Fin 1 → ℝ)
    (PxxMinus : Matrix n n ℝ) (H : Matrix (Fin 1) n ℝ) (Pη : Matrix (Fin 1) (Fin 1) ℝ)
    (hPos : 0 < qekfCovYY PxxMinus H Pη 0 0) :
    let Pyy := qekfCovYY PxxMinus H Pη
    let Py2y2 := isserlisKurtosis Pyy
    let Pxy := qekfCovXY PxxMinus H
    let K_ekf := ProbabilityTheory.kalmanFilterGain H Pη PxxMinus
    let K := qekfKalmanGain (augCovXY Pxy 0) (augCovYY Pyy 0 0 Py2y2)
    (augCovYY Pyy 0 0 Py2y2).det = 2 * (Pyy 0 0) ^ 3 ∧
      IsUnit (augCovYY Pyy 0 0 Py2y2) ∧
      K = augGain K_ekf 0 ∧
      qekfUpdateMean xHatMinus K Pyy (y - yHat) = xHatMinus + K_ekf *ᵥ (y - yHat) ∧
      qekfUpdateCov PxxMinus K (augCovYY Pyy 0 0 Py2y2) =
        PxxMinus - K_ekf * Pyy * K_ekfᵀ ∧
      optimalQuadraticEstimator xHatMinus yHat Pxy 0 Pyy 0 0 Py2y2 y =
        xHatMinus + K_ekf *ᵥ (y - yHat) := by
  dsimp only
  set Pyy : Matrix (Fin 1) (Fin 1) ℝ := qekfCovYY PxxMinus H Pη
  set Py2y2 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := isserlisKurtosis Pyy
  set Pxy : Matrix n (Fin 1) ℝ := qekfCovXY PxxMinus H
  set K_ekf : Matrix n (Fin 1) ℝ := ProbabilityTheory.kalmanFilterGain H Pη PxxMinus
  set D : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ :=
    Py2y2 - Matrix.vecMulVec (Matrix.vec Pyy) (Matrix.vec Pyy)
  have hPyyDet : Pyy.det = Pyy 0 0 := Matrix.det_unique Pyy
  have hDEntry : D (0, 0) (0, 0) = 2 * (Pyy 0 0) ^ 2 := by
    simp only [D, Py2y2, Matrix.sub_apply, isserlisKurtosis_apply, Matrix.vecMulVec_apply,
      Matrix.vec]
    ring
  have hDDet : D.det = 2 * (Pyy 0 0) ^ 2 := by
    let _ : Unique (Fin 1 × Fin 1) :=
      { default := (0, 0)
        uniq := fun ⟨a, b⟩ ↦ by
          fin_cases a
          fin_cases b
          rfl }
    rw [Matrix.det_unique D]
    exact hDEntry
  have hAugDet : (augCovYY Pyy 0 0 Py2y2).det = 2 * (Pyy 0 0) ^ 3 := by
    rw [augCovYY_def, Matrix.det_fromBlocks_zero₁₂, hPyyDet, hDDet]
    ring
  have hPyyUnit : IsUnit Pyy := by
    rw [Matrix.isUnit_iff_isUnit_det, hPyyDet, isUnit_iff_ne_zero]
    exact ne_of_gt hPos
  have hDUnit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, hDDet, isUnit_iff_ne_zero]
    positivity
  have hAugUnit : IsUnit (augCovYY Pyy 0 0 Py2y2) := by
    rw [Matrix.isUnit_iff_isUnit_det, hAugDet, isUnit_iff_ne_zero]
    positivity
  have hK_ekf : K_ekf = Pxy * Pyy⁻¹ := by
    rw [show K_ekf = ProbabilityTheory.kalmanFilterGain H Pη PxxMinus from rfl,
      ProbabilityTheory.kalmanFilterGain_eq_mul_inv_kalmanInnovCov,
      ← qekfCovYY_eq_kalmanInnovCov, ← qekfCovXY_def]
  have hGain := qekfKalmanGain_eq_augGain_ekf_of_isUnit_blocks Pxy Pyy Py2y2 hPyyUnit hDUnit
  have hRed := qekf_update_and_estimator_eq_ekf_of_isUnit_blocks
    xHatMinus yHat y PxxMinus Pxy Pyy Py2y2 hPyyUnit hDUnit
  refine ⟨hAugDet, hAugUnit, ?_, ?_, ?_, ?_⟩
  · rw [hGain, hK_ekf]
  · rw [hRed.1, hK_ekf]
  · rw [hRed.2.1, hK_ekf]
  · rw [hRed.2.2, hK_ekf]

end Papers.arxiv_2506_06256

end
