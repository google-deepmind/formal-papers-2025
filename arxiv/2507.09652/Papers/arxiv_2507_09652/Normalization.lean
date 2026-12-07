module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, Niklas Boers,
   "Machine-Precision Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data",
   arXiv:2507.09652 (v1), https://arxiv.org/abs/2507.09652. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.SampleCovariance.Basic
public import PaperLib.Statistics.Whitening.Basic
public import Papers.arxiv_2507_09652.Propagator
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Data Normalization and Exact-Arithmetic OLS Invariance

Formalization of the unbiased sample covariance matrix, componentwise sample variances, full
(ZCA/sphering) and diagonal (standard-deviation) data normalizations, correlation preservation
under diagonal normalization, and exact-arithmetic affine and normalization invariance of the
ordinary least squares (OLS) polynomial propagator estimator, multi-step forecasts, and Valid
Prediction Time ($\mathsf{VPT}_\varepsilon$) for `arXiv:2507.09652v2` (*"Machine-Precision
Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data"* by Christof Schötz and Niklas
Boers), proved under standard Lean axioms.

## Main declarations

- **Unbiased sample covariance**: `unbiasedSampleCov`, `unbiasedSampleCov_apply_same`,
  `varDiag_unbiasedSampleCov_apply_same`, `isSymm_unbiasedSampleCov`,
  `posSemidef_unbiasedSampleCov`, `posDef_unbiasedSampleCov_iff`, `unbiasedSampleCov_affine`.
- **Affine, full, and diagonal normalizations**: `affineNormalize`, `affineUnnormalize`,
  `fullNormalize`, `empiricalMean_fullNormalize`, `isWhiteningMatrix_posDefInvSqrt`,
  `unbiasedSampleCov_fullNormalize`, `fullUnnormalize_fullNormalize`,
  `isUnit_varDiagInvSqrt_of_diag_pos`, `varDiagSqrt_mul_varDiagInvSqrt_of_diag_pos`,
  `varDiagInvSqrt_mul_varDiagSqrt_of_diag_pos`, `diagNormalize`, `empiricalMean_diagNormalize`,
  `unbiasedSampleCov_diagNormalize`, `unbiasedSampleCov_diagNormalize_apply_same`,
  `unbiasedSampleCov_diagNormalize_apply_same_of_diag_pos`,
  `covToCorr_unbiasedSampleCov_diagNormalize`,
  `covToCorr_unbiasedSampleCov_diagNormalize_of_diag_pos`, `diagUnnormalize_diagNormalize`,
  `diagUnnormalize_diagNormalize_of_diag_pos`.
- **Exact-arithmetic OLS polynomial propagator invariance**: `affineNormalizePoly`,
  `affineFeatureMatrix`, `isUnit_affineFeatureMatrix`, `polyFeature_affineNormalize`,
  `designMatrix_affineNormalize`, `isUnit_designMatrix_gram_affineNormalize_iff`,
  `estimatedPropagator_olsCoefficients_affineNormalize`,
  `affineUnnormalize_estimatedPropagator_olsCoefficients_affineNormalize`,
  `affineUnnormalize_propagatorForecast_olsCoefficients_affineNormalize`,
  `fullUnnormalize_estimatedPropagator_olsCoefficients_fullNormalize`,
  `fullUnnormalize_propagatorForecast_olsCoefficients_fullNormalize`,
  `seqValidPredictionTime_fullNormalize_eq`,
  `diagUnnormalize_estimatedPropagator_olsCoefficients_diagNormalize`,
  `diagUnnormalize_estimatedPropagator_olsCoefficients_diagNormalize_of_diag_pos`,
  `diagUnnormalize_propagatorForecast_olsCoefficients_diagNormalize`,
  `diagUnnormalize_propagatorForecast_olsCoefficients_diagNormalize_of_diag_pos`,
  `seqValidPredictionTime_diagNormalize_eq`,
  `seqValidPredictionTime_diagNormalize_eq_of_diag_pos`,
  `exists_nondegenerate_normalization_invariance_witness`.

## Source correspondence

- `arXiv:2507.09652v2` (`sec_setup.tex`): unbiased sample covariance
  $\hat\Sigma$, sample variances $\hat\sigma_k^2$, full normalization
  $\tilde y_i = \hat\Sigma^{-1/2}(y_i - \hat\mu)$, diagonal normalization
  $\tilde y_i = \hat S^{-1/2}(y_i - \hat\mu)$, and inverse rescaling to original coordinates.
- `arXiv:2507.09652v2` (`sec_setup.tex`, `\label{ssec:numerics}` and `sec_app_normalize.tex`):
  exact-arithmetic invariance of the estimated polynomial propagator,
  multi-step forecasts, and $\mathsf{VPT}_\varepsilon$ under invertible affine transformations and
  full or diagonal data normalization.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09652

open scoped Matrix

/-! ### Unbiased Sample Covariance and Affine Transformation Laws -/

private theorem empiricalMean_coord {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    empiricalMean y k = (n : ℝ)⁻¹ * ∑ i : Fin n, y i k := by
  rw [empiricalMean_def]
  simp [PiLp.smul_apply]

private theorem empiricalMean_affine {d n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin d) (Fin d) ℝ) (c b : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalMean (fun i ↦ WithLp.toLp 2 (A *ᵥ (y i - c).ofLp) + b) =
      WithLp.toLp 2 (A *ᵥ (empiricalMean y - c).ofLp) + b := by
  rw [empiricalMean_add_const hn]
  congr 1
  apply (WithLp.ofLp_injective 2)
  ext j
  change empiricalMean (fun i ↦ WithLp.toLp 2 (A *ᵥ (y i - c).ofLp)) j =
    (A *ᵥ (empiricalMean y - c).ofLp) j
  rw [empiricalMean_coord]
  have hsub : empiricalMean (fun i ↦ y i - c) = empiricalMean y - c := by
    simpa [sub_eq_add_neg] using empiricalMean_add_const hn y (-c)
  have hcoord : ∀ l : Fin d,
      (empiricalMean y - c).ofLp l = (n : ℝ)⁻¹ * ∑ i : Fin n, (y i l - c l) := fun l ↦ by
    have hl := congr_fun (congr_arg WithLp.ofLp hsub) l
    simpa [empiricalMean_coord] using hl.symm
  simp only [Matrix.mulVec, dotProduct, hcoord, PiLp.sub_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.mul_sum]
  ring

/-- Unbiased sample covariance matrix
$\hat\Sigma = \frac{1}{n - 1} \sum_{i=1}^n (y_i - \hat\mu)(y_i - \hat\mu)^\top \in
\mathbb{R}^{d \times d}$ of a finite sample `y : Fin n → EuclideanSpace ℝ (Fin d)`. -/
public noncomputable abbrev unbiasedSampleCov {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ProbabilityTheory.besselSampleCov y

/-- Definitional formula for `unbiasedSampleCov`. -/
theorem unbiasedSampleCov_def {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    unbiasedSampleCov y =
      ((n : ℝ) - 1)⁻¹ • ∑ i : Fin n,
        Matrix.of fun j k ↦ (y i j - empiricalMean y j) * (y i k - empiricalMean y k) := by
  ext j k
  rw [unbiasedSampleCov, ProbabilityTheory.besselSampleCov_apply]
  simp [Fintype.card_fin, PiLp.sub_apply, Matrix.sum_apply]

/-- Entrywise evaluation of `unbiasedSampleCov`. -/
@[grind =]
theorem unbiasedSampleCov_apply {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    unbiasedSampleCov y j k =
      ((n : ℝ) - 1)⁻¹ *
        ∑ i : Fin n, (y i j - empiricalMean y j) * (y i k - empiricalMean y k) := by
  rw [unbiasedSampleCov, ProbabilityTheory.besselSampleCov_apply]
  simp [Fintype.card_fin, PiLp.sub_apply]

/-- Diagonal entry formula $\hat\Sigma_{kk} = \frac{1}{n-1}\sum_{i=1}^n (y_{i,k} - \hat\mu_k)^2$
matching the componentwise unbiased sample variance $\hat\sigma_k^2$. -/
theorem unbiasedSampleCov_apply_same {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    unbiasedSampleCov y k k =
      ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (y i k - empiricalMean y k) ^ 2 := by
  rw [unbiasedSampleCov_apply]
  simp [sq]

/-- Diagonal entries of `Matrix.varDiag (unbiasedSampleCov y)` equal the componentwise unbiased
sample variances $\hat\sigma_k^2$. -/
theorem varDiag_unbiasedSampleCov_apply_same {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    Matrix.varDiag (unbiasedSampleCov y) k k =
      ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (y i k - empiricalMean y k) ^ 2 := by
  rw [Matrix.varDiag_apply_same, unbiasedSampleCov_apply_same]

/-- Symmetry of the unbiased sample covariance matrix `unbiasedSampleCov y`. -/
theorem isSymm_unbiasedSampleCov {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (unbiasedSampleCov y).IsSymm :=
  ProbabilityTheory.isSymm_besselSampleCov y

/-- Quadratic-form identity `v ⬝ᵥ (unbiasedSampleCov y *ᵥ v)` as a scaled sum of squares. -/
theorem dotProduct_unbiasedSampleCov_mulVec {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    v ⬝ᵥ (unbiasedSampleCov y *ᵥ v) =
      ((n : ℝ) - 1)⁻¹ * ∑ i : Fin n, (∑ k : Fin d, v k * (y i k - empiricalMean y k)) ^ 2 := by
  have hterm : ∀ i : Fin n,
      v ⬝ᵥ ((Matrix.of fun j k ↦
        (y i j - empiricalMean y j) * (y i k - empiricalMean y k)) *ᵥ v) =
      (∑ k : Fin d, v k * (y i k - empiricalMean y k)) ^ 2 := fun i ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [unbiasedSampleCov_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hsum : (∑ i : Fin n, Matrix.of fun j k ↦
      (y i j - empiricalMean y j) * (y i k - empiricalMean y k)) *ᵥ v =
      ∑ i : Fin n, (Matrix.of fun j k ↦
        (y i j - empiricalMean y j) * (y i k - empiricalMean y k)) *ᵥ v := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  rw [hsum, dotProduct_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Positive semidefiniteness of `unbiasedSampleCov y` for samples of size `1 < n`. -/
theorem posSemidef_unbiasedSampleCov {d n : ℕ} (_hn : 1 < n)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (unbiasedSampleCov y).PosSemidef :=
  ProbabilityTheory.posSemidef_besselSampleCov y

/-- Positive-definiteness criterion for `unbiasedSampleCov y` when `1 < n`: the sample covariance
is positive definite if and only if no nonzero vector `v` is orthogonal to all centered samples. -/
theorem posDef_unbiasedSampleCov_iff {d n : ℕ} (hn : 1 < n)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    (unbiasedSampleCov y).PosDef ↔
      ∀ v : Fin d → ℝ,
        (∀ i : Fin n, ∑ k : Fin d, v k * (y i k - empiricalMean y k) = 0) → v = 0 := by
  have hpos : 0 < ((n : ℝ) - 1)⁻¹ := by
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact inv_pos.mpr (by linarith)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun hpd v hv ↦ ?_, fun hspan ↦ ⟨isSymm_unbiasedSampleCov y, fun v hvne ↦ ?_⟩⟩
  · by_contra hvne
    have hgt := hpd.2 hvne
    rw [star_trivial, dotProduct_unbiasedSampleCov_mulVec] at hgt
    simp only [hv, sq, mul_zero, Finset.sum_const_zero] at hgt
    exact lt_irrefl (0 : ℝ) hgt
  · rw [star_trivial, dotProduct_unbiasedSampleCov_mulVec]
    refine mul_pos hpos ?_
    by_contra hnotpos
    have hsum0 : ∑ i : Fin n, (∑ k : Fin d, v k * (y i k - empiricalMean y k)) ^ 2 = 0 :=
      le_antisymm (not_lt.mp hnotpos) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hall : ∀ i : Fin n, ∑ k : Fin d, v k * (y i k - empiricalMean y k) = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
        (Finset.mem_univ i))
    exact hvne (hspan v hall)

/-- Affine transformation law of `unbiasedSampleCov` (`1 < n`): under an affine map
$\tilde y_i = A(y_i - c) + b$, the unbiased sample covariance transforms as
`A * unbiasedSampleCov y * Aᵀ`. -/
theorem unbiasedSampleCov_affine {d n : ℕ} (hn : 1 < n)
    (A : Matrix (Fin d) (Fin d) ℝ) (c b : EuclideanSpace ℝ (Fin d))
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    unbiasedSampleCov (fun i ↦ WithLp.toLp 2 (A *ᵥ (y i - c).ofLp) + b) =
      A * unbiasedSampleCov y * Aᵀ := by
  have hn0 : 0 < n := Nat.zero_lt_of_lt hn
  set yTilde : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ WithLp.toLp 2 (A *ᵥ (y i - c).ofLp) + b
  have hmean : empiricalMean yTilde = WithLp.toLp 2 (A *ᵥ (empiricalMean y - c).ofLp) + b :=
    empiricalMean_affine hn0 A c b y
  have hvec : ∀ i : Fin n,
      yTilde i - empiricalMean yTilde =
        WithLp.toLp 2 (A *ᵥ (y i - empiricalMean y).ofLp) := fun i ↦ by
    rw [hmean, add_sub_add_right_eq_sub]
    apply (WithLp.ofLp_injective 2)
    rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, WithLp.ofLp_toLp, ← Matrix.mulVec_sub]
    congr 1
    ext l
    simp
  have houter : ∀ u : Fin d → ℝ,
      Matrix.of (fun j k ↦ (A *ᵥ u) j * (A *ᵥ u) k) =
        A * (Matrix.of fun l r ↦ u l * u r) * Aᵀ := fun u ↦ by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [unbiasedSampleCov_def, unbiasedSampleCov_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord : ∀ j : Fin d, yTilde i j - empiricalMean yTilde j =
      (A *ᵥ (y i - empiricalMean y).ofLp) j := fun j ↦ by
    have hj := congr_fun (congr_arg WithLp.ofLp (hvec i)) j
    simpa using hj
  simp_rw [hcoord]
  exact houter (y i - empiricalMean y).ofLp

/-! ### Full (ZCA) Normalization and Diagonal Normalization -/

/-- General affine state normalization $\tilde s = A(s - \mu)$ on `EuclideanSpace ℝ (Fin d)`. -/
def affineNormalize {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ s : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (A *ᵥ (s - μ).ofLp)

/-- Definitional formula for `affineNormalize`. -/
theorem affineNormalize_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    affineNormalize A μ = fun s ↦ WithLp.toLp 2 (A *ᵥ (s - μ).ofLp) := by rfl

/-- Evaluation lemma for `affineNormalize`. -/
@[simp, grind =]
theorem affineNormalize_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ s : EuclideanSpace ℝ (Fin d)) :
    affineNormalize A μ s = WithLp.toLp 2 (A *ᵥ (s - μ).ofLp) := by rfl

/-- Inverse affine rescaling $s = \mu + A^{-1}\tilde s$ back to original coordinates. -/
def affineUnnormalize {d : ℕ} (Ainv : Matrix (Fin d) (Fin d) ℝ)
    (μ sTilde : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  μ + WithLp.toLp 2 (Ainv *ᵥ sTilde.ofLp)

/-- Definitional formula for `affineUnnormalize`. -/
theorem affineUnnormalize_def {d : ℕ} (Ainv : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    affineUnnormalize Ainv μ = fun sTilde ↦ μ + WithLp.toLp 2 (Ainv *ᵥ sTilde.ofLp) := by rfl

/-- Evaluation lemma for `affineUnnormalize`. -/
@[simp, grind =]
theorem affineUnnormalize_apply {d : ℕ} (Ainv : Matrix (Fin d) (Fin d) ℝ)
    (μ sTilde : EuclideanSpace ℝ (Fin d)) :
    affineUnnormalize Ainv μ sTilde = μ + WithLp.toLp 2 (Ainv *ᵥ sTilde.ofLp) := by rfl

/-- Left-inverse identity `affineUnnormalize B μ (affineNormalize A μ s) = s` when `B * A = 1`. -/
theorem affineUnnormalize_affineNormalize {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hBA : B * A = 1)
    (μ s : EuclideanSpace ℝ (Fin d)) :
    affineUnnormalize B μ (affineNormalize A μ s) = s := by
  rw [affineUnnormalize_apply, affineNormalize_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    hBA, Matrix.one_mulVec, WithLp.toLp_ofLp, add_sub_cancel]

/-- Right-inverse identity `affineNormalize A μ (affineUnnormalize B μ sTilde) = sTilde` when
`A * B = 1`. -/
theorem affineNormalize_affineUnnormalize {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A * B = 1)
    (μ sTilde : EuclideanSpace ℝ (Fin d)) :
    affineNormalize A μ (affineUnnormalize B μ sTilde) = sTilde := by
  rw [affineNormalize_apply, affineUnnormalize_apply, add_sub_cancel_left, WithLp.ofLp_toLp,
    Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec, WithLp.toLp_ofLp]

/-- Empirical mean of an `affineNormalize`-transformed nonempty sample vanishes when centered at
`empiricalMean y`. -/
theorem empiricalMean_affineNormalize_empiricalMean {d n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalMean (fun i ↦ affineNormalize A (empiricalMean y) (y i)) = 0 := by
  have h := empiricalMean_affine hn A (empiricalMean y) 0 y
  simpa [affineNormalize_apply] using h

/-- Sample covariance of `fun i ↦ affineNormalize A (empiricalMean y) (y i)` equals
`A * unbiasedSampleCov y * Aᵀ` for `1 < n`. -/
theorem unbiasedSampleCov_affineNormalize {d n : ℕ} (hn : 1 < n)
    (A : Matrix (Fin d) (Fin d) ℝ) (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    unbiasedSampleCov (fun i ↦ affineNormalize A (empiricalMean y) (y i)) =
      A * unbiasedSampleCov y * Aᵀ := by
  simpa [affineNormalize_apply] using unbiasedSampleCov_affine hn A (empiricalMean y) 0 y

/-- Full (ZCA/sphering) data normalization $\tilde y_i = \hat\Sigma^{-1/2}(y_i - \hat\mu)$ using
`Matrix.posDefInvSqrt` and `empiricalMean`. -/
noncomputable def fullNormalize {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  affineNormalize (Matrix.posDefInvSqrt (unbiasedSampleCov y)) (empiricalMean y) (y i)

/-- Definitional formula for `fullNormalize`. -/
theorem fullNormalize_def {d n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    fullNormalize y =
      fun i ↦ affineNormalize (Matrix.posDefInvSqrt (unbiasedSampleCov y))
        (empiricalMean y) (y i) := by
  rfl

/-- Evaluation lemma for `fullNormalize`. -/
@[simp, grind =]
theorem fullNormalize_apply {d n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    fullNormalize y i =
      affineNormalize (Matrix.posDefInvSqrt (unbiasedSampleCov y)) (empiricalMean y) (y i) := by
  rfl

/-- For any nonempty sample (`0 < n`), `fullNormalize y` has empirical mean `0`. -/
theorem empiricalMean_fullNormalize {d n : ℕ} (hn : 0 < n)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalMean (fullNormalize y) = 0 := by
  rw [fullNormalize_def]
  exact empiricalMean_affineNormalize_empiricalMean hn _ y

/-- The symmetric inverse matrix square root `Matrix.posDefInvSqrt S` of any positive-definite
matrix `S` is a whitening matrix (`Matrix.IsWhiteningMatrix S (Matrix.posDefInvSqrt S)`). -/
theorem isWhiteningMatrix_posDefInvSqrt {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosDef) :
    Matrix.IsWhiteningMatrix S (Matrix.posDefInvSqrt S) := by
  rw [hS.isWhiteningMatrix_iff_transpose_mul_self_eq_inv, hS.isSymm_posDefInvSqrt.eq]
  exact hS.posDefInvSqrt_mul_self

/-- When `1 < n` and `unbiasedSampleCov y` is positive definite, `fullNormalize y` transforms the
sample to have identity unbiased sample covariance (`unbiasedSampleCov (fullNormalize y) = 1`). -/
theorem unbiasedSampleCov_fullNormalize {d n : ℕ} (hn : 1 < n)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hS : (unbiasedSampleCov y).PosDef) :
    unbiasedSampleCov (fullNormalize y) = 1 := by
  rw [fullNormalize_def, unbiasedSampleCov_affineNormalize hn]
  exact Matrix.isWhiteningMatrix_iff.mp (isWhiteningMatrix_posDefInvSqrt hS)

/-- Inverse rescaling via `Matrix.covSqrt (unbiasedSampleCov y)` recovers the original sample `y i`
from `fullNormalize y i` whenever `unbiasedSampleCov y` is positive definite. -/
theorem fullUnnormalize_fullNormalize {d n : ℕ}
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hS : (unbiasedSampleCov y).PosDef) (i : Fin n) :
    affineUnnormalize (Matrix.covSqrt (unbiasedSampleCov y))
      (empiricalMean y) (fullNormalize y i) = y i := by
  rw [fullNormalize_apply]
  exact affineUnnormalize_affineNormalize hS.covSqrt_mul_posDefInvSqrt _ _

/-- Right-inverse product `Matrix.varDiagSqrt S * Matrix.varDiagInvSqrt S = 1` whenever every
diagonal entry of `S` is strictly positive. -/
theorem varDiagSqrt_mul_varDiagInvSqrt_of_diag_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ k : Fin d, 0 < S k k) :
    Matrix.varDiagSqrt S * Matrix.varDiagInvSqrt S = 1 := by
  rw [Matrix.varDiagSqrt_def, Matrix.varDiagInvSqrt_def, Matrix.diagonal_mul_diagonal]
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hdiag j))]
  · simp [hjk]

/-- Left-inverse product `Matrix.varDiagInvSqrt S * Matrix.varDiagSqrt S = 1` whenever every
diagonal entry of `S` is strictly positive. -/
theorem varDiagInvSqrt_mul_varDiagSqrt_of_diag_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ k : Fin d, 0 < S k k) :
    Matrix.varDiagInvSqrt S * Matrix.varDiagSqrt S = 1 := by
  rw [Matrix.varDiagInvSqrt_def, Matrix.varDiagSqrt_def, Matrix.diagonal_mul_diagonal]
  ext j k
  by_cases hjk : j = k
  · subst hjk
    simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hdiag j))]
  · simp [hjk]

/-- Invertibility of `Matrix.varDiagInvSqrt S` under strictly positive diagonal entries
`hdiag : ∀ k : Fin d, 0 < S k k`. -/
theorem isUnit_varDiagInvSqrt_of_diag_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ k : Fin d, 0 < S k k) :
    IsUnit (Matrix.varDiagInvSqrt S) :=
  isUnit_iff_exists.mpr ⟨Matrix.varDiagSqrt S,
    varDiagInvSqrt_mul_varDiagSqrt_of_diag_pos hdiag,
    varDiagSqrt_mul_varDiagInvSqrt_of_diag_pos hdiag⟩

private theorem covToCorr_apply_same_of_diag_pos {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hdiag : ∀ k : Fin d, 0 < S k k) (k : Fin d) :
    Matrix.covToCorr S k k = 1 := by
  rw [Matrix.covToCorr_apply]
  have hsq : Real.sqrt (S k k) * Real.sqrt (S k k) = S k k := Real.mul_self_sqrt (hdiag k).le
  have hne : Real.sqrt (S k k) ≠ 0 := Real.sqrt_ne_zero'.mpr (hdiag k)
  calc
    (Real.sqrt (S k k))⁻¹ * S k k * (Real.sqrt (S k k))⁻¹ =
        (Real.sqrt (S k k))⁻¹ * (Real.sqrt (S k k) * Real.sqrt (S k k)) *
          (Real.sqrt (S k k))⁻¹ := by rw [hsq]
    _ = ((Real.sqrt (S k k))⁻¹ * Real.sqrt (S k k)) *
          (Real.sqrt (S k k) * (Real.sqrt (S k k))⁻¹) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, mul_one]

/-- Diagonal standard-deviation data normalization $\tilde y_i = \hat S^{-1/2}(y_i - \hat\mu)$
using `Matrix.varDiagInvSqrt` and `empiricalMean`. -/
noncomputable def diagNormalize {d n : ℕ}
    (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) (empiricalMean y) (y i)

/-- Definitional formula for `diagNormalize`. -/
theorem diagNormalize_def {d n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    diagNormalize y =
      fun i ↦ affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y))
        (empiricalMean y) (y i) := by
  rfl

/-- Evaluation lemma for `diagNormalize`. -/
@[simp, grind =]
theorem diagNormalize_apply {d n : ℕ} (y : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    diagNormalize y i =
      affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) (empiricalMean y) (y i) := by
  rfl

/-- For any nonempty sample (`0 < n`), `diagNormalize y` has empirical mean `0`. -/
theorem empiricalMean_diagNormalize {d n : ℕ} (hn : 0 < n)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    empiricalMean (diagNormalize y) = 0 := by
  rw [diagNormalize_def]
  exact empiricalMean_affineNormalize_empiricalMean hn _ y

/-- For `1 < n`, the unbiased sample covariance of `diagNormalize y` equals the sample correlation
matrix `Matrix.covToCorr (unbiasedSampleCov y)`. -/
theorem unbiasedSampleCov_diagNormalize {d n : ℕ} (hn : 1 < n)
    (y : Fin n → EuclideanSpace ℝ (Fin d)) :
    unbiasedSampleCov (diagNormalize y) = Matrix.covToCorr (unbiasedSampleCov y) := by
  rw [diagNormalize_def, unbiasedSampleCov_affineNormalize hn,
    (Matrix.isSymm_varDiagInvSqrt (unbiasedSampleCov y)).eq, ← Matrix.covToCorr_def]

/-- Under positive-definite `unbiasedSampleCov y` and `1 < n`, every coordinate of
`diagNormalize y` has unit unbiased sample variance. -/
theorem unbiasedSampleCov_diagNormalize_apply_same {d n : ℕ} (hn : 1 < n)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hS : (unbiasedSampleCov y).PosDef) (k : Fin d) :
    unbiasedSampleCov (diagNormalize y) k k = 1 := by
  rw [unbiasedSampleCov_diagNormalize hn, hS.covToCorr_apply_same k]

/-- Under strictly positive coordinate sample variances `hdiag` and `1 < n`, every coordinate of
`diagNormalize y` has unit unbiased sample variance. -/
theorem unbiasedSampleCov_diagNormalize_apply_same_of_diag_pos {d n : ℕ} (hn : 1 < n)
    {y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k) (k : Fin d) :
    unbiasedSampleCov (diagNormalize y) k k = 1 := by
  rw [unbiasedSampleCov_diagNormalize hn, covToCorr_apply_same_of_diag_pos hdiag k]

/-- Diagonal normalization preserves all pairwise correlations between variables: for `1 < n` and
positive-definite `unbiasedSampleCov y`, the correlation matrix of `diagNormalize y` coincides with
that of `y`. -/
theorem covToCorr_unbiasedSampleCov_diagNormalize {d n : ℕ} (hn : 1 < n)
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hS : (unbiasedSampleCov y).PosDef) :
    Matrix.covToCorr (unbiasedSampleCov (diagNormalize y)) =
      Matrix.covToCorr (unbiasedSampleCov y) := by
  rw [unbiasedSampleCov_diagNormalize hn]
  have hdiag : Matrix.varDiagInvSqrt (Matrix.covToCorr (unbiasedSampleCov y)) = 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.varDiagInvSqrt_apply_same, hS.covToCorr_apply_same j, Matrix.one_apply_eq]
      simp
    · simp [hjk]
  rw [Matrix.covToCorr_def, hdiag, Matrix.one_mul, Matrix.mul_one]

/-- Diagonal normalization preserves all pairwise correlations between variables under strictly
positive coordinate sample variances `hdiag` (`1 < n`). -/
theorem covToCorr_unbiasedSampleCov_diagNormalize_of_diag_pos {d n : ℕ} (hn : 1 < n)
    {y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k) :
    Matrix.covToCorr (unbiasedSampleCov (diagNormalize y)) =
      Matrix.covToCorr (unbiasedSampleCov y) := by
  rw [unbiasedSampleCov_diagNormalize hn]
  have h1 : Matrix.varDiagInvSqrt (Matrix.covToCorr (unbiasedSampleCov y)) = 1 := by
    ext j k
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.varDiagInvSqrt_apply_same, covToCorr_apply_same_of_diag_pos hdiag j,
        Matrix.one_apply_eq]
      simp
    · simp [hjk]
  rw [Matrix.covToCorr_def, h1, Matrix.one_mul, Matrix.mul_one]

/-- Inverse rescaling via `Matrix.varDiagSqrt (unbiasedSampleCov y)` recovers `y i` from
`diagNormalize y i` whenever `unbiasedSampleCov y` is positive definite. -/
theorem diagUnnormalize_diagNormalize {d n : ℕ}
    {y : Fin n → EuclideanSpace ℝ (Fin d)} (hS : (unbiasedSampleCov y).PosDef) (i : Fin n) :
    affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y))
      (empiricalMean y) (diagNormalize y i) = y i := by
  rw [diagNormalize_apply]
  exact affineUnnormalize_affineNormalize hS.varDiagSqrt_mul_varDiagInvSqrt _ _

/-- Inverse rescaling via `Matrix.varDiagSqrt (unbiasedSampleCov y)` recovers `y i` from
`diagNormalize y i` whenever every coordinate sample variance is strictly positive (`hdiag`). -/
theorem diagUnnormalize_diagNormalize_of_diag_pos {d n : ℕ}
    {y : Fin n → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k) (i : Fin n) :
    affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y))
      (empiricalMean y) (diagNormalize y i) = y i := by
  rw [diagNormalize_apply]
  exact affineUnnormalize_affineNormalize
    (varDiagSqrt_mul_varDiagInvSqrt_of_diag_pos hdiag) _ _

/-! ### Exact-Arithmetic Affine & Normalization Invariance of the OLS Polynomial Propagator -/

private theorem totalDegree_finset_sum_le {ι : Type*} {d k : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial (Fin d) ℝ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ k) :
    (∑ i ∈ s, f i).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Degree-$\le 1$ polynomial tuple representing `s ↦ affineNormalize A μ s` in coordinates. -/
noncomputable def affineNormalizePoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (j : Fin d) : MvPolynomial (Fin d) ℝ :=
  ∑ l : Fin d, MvPolynomial.C (A j l) * (MvPolynomial.X l - MvPolynomial.C (μ l))

/-- Definitional formula for `affineNormalizePoly`. -/
theorem affineNormalizePoly_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) :
    affineNormalizePoly A μ =
      fun j ↦ ∑ l : Fin d, MvPolynomial.C (A j l) * (MvPolynomial.X l - MvPolynomial.C (μ l)) := by
  rfl

/-- Evaluation lemma for `affineNormalizePoly`. -/
@[simp, grind =]
theorem affineNormalizePoly_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    affineNormalizePoly A μ j =
      ∑ l : Fin d, MvPolynomial.C (A j l) * (MvPolynomial.X l - MvPolynomial.C (μ l)) := by
  rfl

private noncomputable def affineUnnormalizePoly {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (l : Fin d) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (μ l) + ∑ j : Fin d, MvPolynomial.C (B l j) * MvPolynomial.X j

private theorem totalDegree_affineNormalizePoly_le_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (affineNormalizePoly A μ j).totalDegree ≤ 1 := by
  rw [affineNormalizePoly_apply]
  refine totalDegree_finset_sum_le _ _ fun l _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hX : (MvPolynomial.X l - MvPolynomial.C (μ l) : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
    have hneg : (-MvPolynomial.C (μ l) : MvPolynomial (Fin d) ℝ) = MvPolynomial.C (-μ l) :=
      (map_neg MvPolynomial.C (μ l)).symm
    rw [sub_eq_add_neg, hneg]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X (R := ℝ) l).le
        (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1))
  simpa [MvPolynomial.totalDegree_C] using hX

private theorem totalDegree_affineUnnormalizePoly_le_one {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (μ : EuclideanSpace ℝ (Fin d)) (l : Fin d) :
    (affineUnnormalizePoly B μ l).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp [MvPolynomial.totalDegree_C]) ?_)
  refine totalDegree_finset_sum_le _ _ fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

private theorem eval_aeval_eq {d : ℕ} (f : Fin d → MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) (q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval x (MvPolynomial.aeval f q) =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval x (f j)) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X q j ih => simp [map_mul, ih]

private theorem eval_affineNormalizePoly {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (μ s : EuclideanSpace ℝ (Fin d)) :
    (fun j : Fin d ↦ MvPolynomial.eval s.ofLp (affineNormalizePoly A μ j)) =
      (affineNormalize A μ s).ofLp := by
  ext j
  simp [affineNormalizePoly_apply, affineNormalize_apply, Matrix.mulVec, dotProduct]

private theorem aeval_affineNormalizePoly_comp_unnormalize {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hBA : B * A = 1) (μ : EuclideanSpace ℝ (Fin d)) :
    (MvPolynomial.aeval (affineNormalizePoly A μ)).comp
        (MvPolynomial.aeval (affineUnnormalizePoly B μ)) =
      AlgHom.id ℝ (MvPolynomial (Fin d) ℝ) := by
  apply MvPolynomial.algHom_ext
  intro l
  simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, affineUnnormalizePoly,
    affineNormalizePoly_apply, map_add, map_sum, map_mul, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq]
  have hsum :
      ∑ j : Fin d, MvPolynomial.C (B l j) *
          ∑ k : Fin d, MvPolynomial.C (A j k) * (MvPolynomial.X k - MvPolynomial.C (μ k)) =
        ∑ k : Fin d, MvPolynomial.C ((B * A) l k) *
          (MvPolynomial.X k - MvPolynomial.C (μ k)) := by
    calc
      ∑ j : Fin d, MvPolynomial.C (B l j) *
          ∑ k : Fin d, MvPolynomial.C (A j k) * (MvPolynomial.X k - MvPolynomial.C (μ k)) =
        ∑ j : Fin d, ∑ k : Fin d, MvPolynomial.C (B l j * A j k) *
          (MvPolynomial.X k - MvPolynomial.C (μ k)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul]
      _ = ∑ k : Fin d, ∑ j : Fin d, MvPolynomial.C (B l j * A j k) *
          (MvPolynomial.X k - MvPolynomial.C (μ k)) := Finset.sum_comm
      _ = ∑ k : Fin d, MvPolynomial.C ((B * A) l k) *
          (MvPolynomial.X k - MvPolynomial.C (μ k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [hsum, hBA, Finset.sum_eq_single l]
  · simp
  · intro k _ hkl; simp [Matrix.one_apply_ne' hkl]
  · intro hl; exact False.elim (hl (Finset.mem_univ l))

private theorem aeval_affineUnnormalizePoly_comp_normalize {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hAB : A * B = 1) (μ : EuclideanSpace ℝ (Fin d)) :
    (MvPolynomial.aeval (affineUnnormalizePoly B μ)).comp
        (MvPolynomial.aeval (affineNormalizePoly A μ)) =
      AlgHom.id ℝ (MvPolynomial (Fin d) ℝ) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, affineNormalizePoly_apply,
    affineUnnormalizePoly, map_sum, map_mul, map_sub, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, add_sub_cancel_left]
  have hsum :
      ∑ l : Fin d, MvPolynomial.C (A j l) *
          ∑ k : Fin d, MvPolynomial.C (B l k) * MvPolynomial.X k =
        ∑ k : Fin d, MvPolynomial.C ((A * B) j k) * MvPolynomial.X k := by
    calc
      ∑ l : Fin d, MvPolynomial.C (A j l) *
          ∑ k : Fin d, MvPolynomial.C (B l k) * MvPolynomial.X k =
        ∑ l : Fin d, ∑ k : Fin d, MvPolynomial.C (A j l * B l k) * MvPolynomial.X k := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← map_mul]
      _ = ∑ k : Fin d, ∑ l : Fin d, MvPolynomial.C (A j l * B l k) * MvPolynomial.X k :=
        Finset.sum_comm
      _ = ∑ k : Fin d, MvPolynomial.C ((A * B) j k) * MvPolynomial.X k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [hsum, hAB, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Matrix.one_apply_ne' hkj]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private noncomputable def affineNormalizeLin {d : ℕ} (p : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.restrictTotalDegree (Fin d) ℝ p →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
  (MvPolynomial.aeval (affineNormalizePoly A μ)).toLinearMap.restrict fun _ hq ↦
    MvPolynomial.aeval_mem_restrictTotalDegree (totalDegree_affineNormalizePoly_le_one A μ) hq

private noncomputable def affineUnnormalizeLin {d : ℕ} (p : ℕ)
    (B : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.restrictTotalDegree (Fin d) ℝ p →ₗ[ℝ]
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
  (MvPolynomial.aeval (affineUnnormalizePoly B μ)).toLinearMap.restrict fun _ hq ↦
    MvPolynomial.aeval_mem_restrictTotalDegree (totalDegree_affineUnnormalizePoly_le_one B μ) hq

/-- Polynomial basis-change matrix $M \in \mathbb{R}^{D \times D}$ on `MonomialIdx d p` satisfying
`polyFeature p (affineNormalize A μ s) = Mᵀ *ᵥ polyFeature p s`. -/
noncomputable def affineFeatureMatrix {d : ℕ} (p : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    Matrix (MonomialIdx d p) (MonomialIdx d p) ℝ :=
  Matrix.of fun γ α ↦
    (MvPolynomial.aeval (affineNormalizePoly A μ) (MvPolynomial.monomial α.1 (1 : ℝ))).coeff γ.1

/-- Definitional formula for `affineFeatureMatrix`. -/
theorem affineFeatureMatrix_def {d : ℕ} (p : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    affineFeatureMatrix p A μ =
      Matrix.of fun γ α ↦
        (MvPolynomial.aeval (affineNormalizePoly A μ)
          (MvPolynomial.monomial α.1 (1 : ℝ))).coeff γ.1 := by
  rfl

private theorem affineFeatureMatrix_eq_toMatrix {d : ℕ} (p : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d)) :
    affineFeatureMatrix p A μ =
      LinearMap.toMatrix (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p)
        (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p)
        (affineNormalizeLin p A μ) := by
  ext γ α
  rw [affineFeatureMatrix_def, Matrix.of_apply, LinearMap.toMatrix_apply,
    MvPolynomial.basisRestrictTotalDegree_repr_apply]
  have hcoe : ((affineNormalizeLin p A μ)
      (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p α) : MvPolynomial (Fin d) ℝ) =
      MvPolynomial.aeval (affineNormalizePoly A μ) (MvPolynomial.monomial α.1 (1 : ℝ)) := by
    change MvPolynomial.aeval (affineNormalizePoly A μ)
      ((MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p α : MvPolynomial (Fin d) ℝ)) = _
    rw [MvPolynomial.coe_basisRestrictTotalDegree]
  rw [hcoe]

/-- Whenever `A` is invertible (`IsUnit A`), the induced monomial feature basis-change matrix
`affineFeatureMatrix p A μ` is invertible (`IsUnit`). -/
theorem isUnit_affineFeatureMatrix {d : ℕ} (p : ℕ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (μ : EuclideanSpace ℝ (Fin d)) :
    IsUnit (affineFeatureMatrix p A μ) := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  let b := MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p
  let N := LinearMap.toMatrix b b (affineUnnormalizeLin p A⁻¹ μ)
  have hcomp1 : (affineNormalizeLin p A μ).comp (affineUnnormalizeLin p A⁻¹ μ) = LinearMap.id := by
    apply LinearMap.ext; intro q; apply Subtype.ext
    exact AlgHom.congr_fun (aeval_affineNormalizePoly_comp_unnormalize hBA μ) q.1
  have hcomp2 : (affineUnnormalizeLin p A⁻¹ μ).comp (affineNormalizeLin p A μ) = LinearMap.id := by
    apply LinearMap.ext; intro q; apply Subtype.ext
    exact AlgHom.congr_fun (aeval_affineUnnormalizePoly_comp_normalize hAB μ) q.1
  rw [affineFeatureMatrix_eq_toMatrix]
  refine isUnit_iff_exists.mpr ⟨N, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, hcomp1, LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp, hcomp2, LinearMap.toMatrix_id]

private theorem eval_eq_sum_coeff_mul_polyFeature {d p : ℕ}
    (s : EuclideanSpace ℝ (Fin d)) {q : MvPolynomial (Fin d) ℝ}
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ p) :
    MvPolynomial.eval s.ofLp q =
      ∑ γ : MonomialIdx d p, q.coeff γ.1 * polyFeature p s γ := by
  have hrepr := (MvPolynomial.basisRestrictTotalDegree (Fin d) ℝ p).sum_repr ⟨q, hq⟩
  have hqeq : q = ∑ γ : MonomialIdx d p, (q.coeff γ.1) • MvPolynomial.monomial γ.1 (1 : ℝ) := by
    have hcoe := congr_arg Subtype.val hrepr
    simpa [Submodule.coe_sum, Submodule.coe_smul] using hcoe.symm
  conv_lhs => rw [hqeq]
  rw [map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [polyFeature_eq_eval_monomial, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- Exact monomial feature transformation identity: for every state `s`,
`polyFeature p (affineNormalize A μ s) = (affineFeatureMatrix p A μ)ᵀ *ᵥ polyFeature p s`. -/
theorem polyFeature_affineNormalize {d : ℕ} (p : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (μ s : EuclideanSpace ℝ (Fin d)) :
    polyFeature p (affineNormalize A μ s) =
      (affineFeatureMatrix p A μ)ᵀ *ᵥ polyFeature p s := by
  ext α
  rw [polyFeature_eq_eval_monomial, ← eval_affineNormalizePoly A μ s, ← eval_aeval_eq]
  have hqmem : MvPolynomial.aeval (affineNormalizePoly A μ) (MvPolynomial.monomial α.1 (1 : ℝ)) ∈
      MvPolynomial.restrictTotalDegree (Fin d) ℝ p :=
    MvPolynomial.aeval_mem_restrictTotalDegree (totalDegree_affineNormalizePoly_le_one A μ)
      (MvPolynomial.monomial_mem_restrictTotalDegree α.2 (1 : ℝ))
  rw [eval_eq_sum_coeff_mul_polyFeature s hqmem, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Matrix.transpose_apply, affineFeatureMatrix_def, Matrix.of_apply]

/-- Right-multiplication law for the polynomial design matrix under `affineNormalize A μ`:
`designMatrix p (fun i ↦ affineNormalize A μ (y i))` equals
`designMatrix p y * affineFeatureMatrix p A μ`. -/
theorem designMatrix_affineNormalize {d m : ℕ} (p : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    designMatrix p (fun i ↦ affineNormalize A μ (y i)) =
      designMatrix p y * affineFeatureMatrix p A μ := by
  ext i α
  rw [designMatrix_apply, congr_fun (polyFeature_affineNormalize p A μ (y i.castSucc)) α]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, designMatrix_apply, mul_comm]

/-- Invertibility of the polynomial design Gram matrix `(designMatrix p y)ᵀ * designMatrix p y` is
invariant under any invertible affine transformation `affineNormalize A μ` (`IsUnit A`). -/
theorem isUnit_designMatrix_gram_affineNormalize_iff {d m : ℕ} (p : ℕ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (μ : EuclideanSpace ℝ (Fin d))
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    IsUnit ((designMatrix p (fun i ↦ affineNormalize A μ (y i)))ᵀ *
        designMatrix p (fun i ↦ affineNormalize A μ (y i))) ↔
      IsUnit ((designMatrix p y)ᵀ * designMatrix p y) := by
  rw [designMatrix_affineNormalize]
  set X := designMatrix p y
  set M := affineFeatureMatrix p A μ
  have hM : IsUnit M := isUnit_affineFeatureMatrix p hA μ
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMtdet : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hMdet
  have hMt : IsUnit Mᵀ := (Matrix.isUnit_iff_isUnit_det Mᵀ).mpr hMtdet
  have hgram : (X * M)ᵀ * (X * M) = Mᵀ * (Xᵀ * X) * M := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hgram]
  refine ⟨fun hprod ↦ ?_, fun hX ↦ (hMt.mul hX).mul hM⟩
  have hMinv : IsUnit M⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det M⁻¹).mpr (Matrix.det_nonsing_inv M ▸ hMdet.ringInverse)
  have hMtinv : IsUnit (Mᵀ)⁻¹ :=
    (Matrix.isUnit_iff_isUnit_det (Mᵀ)⁻¹).mpr (Matrix.det_nonsing_inv Mᵀ ▸ hMtdet.ringInverse)
  have heq : Xᵀ * X = (Mᵀ)⁻¹ * (Mᵀ * (Xᵀ * X) * M) * M⁻¹ := by
    calc
      Xᵀ * X = ((Mᵀ)⁻¹ * Mᵀ) * (Xᵀ * X) * (M * M⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hMtdet, Matrix.mul_nonsing_inv _ hMdet,
          Matrix.one_mul, Matrix.mul_one]
      _ = (Mᵀ)⁻¹ * (Mᵀ * (Xᵀ * X) * M) * M⁻¹ := by simp [Matrix.mul_assoc]
  rw [heq]
  exact (hMtinv.mul hprod).mul hMinv

private def interceptMatrix {d p : ℕ} (μ : EuclideanSpace ℝ (Fin d)) :
    Matrix (MonomialIdx d p) (Fin d) ℝ :=
  Matrix.of fun α l ↦ if α = ⟨0, Nat.zero_le p⟩ then μ l else 0

private theorem designMatrix_mul_interceptMatrix {d m : ℕ} (p : ℕ)
    (μ : EuclideanSpace ℝ (Fin d)) (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    designMatrix p y * interceptMatrix (p := p) μ = Matrix.of fun _ l ↦ μ l := by
  ext i l
  rw [Matrix.mul_apply, Matrix.of_apply]
  let idx0 : MonomialIdx d p := ⟨0, Nat.zero_le p⟩
  rw [Finset.sum_eq_single idx0]
  · simp [interceptMatrix, idx0, designMatrix_apply, polyFeature_apply]
  · intro α _ hα; simp [interceptMatrix, idx0, hα]
  · intro h0; exact False.elim (h0 (Finset.mem_univ idx0))

private theorem interceptMatrix_transpose_mulVec_polyFeature {d p : ℕ}
    (μ s : EuclideanSpace ℝ (Fin d)) :
    (interceptMatrix (p := p) μ)ᵀ *ᵥ polyFeature p s = μ.ofLp := by
  ext l
  let idx0 : MonomialIdx d p := ⟨0, Nat.zero_le p⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Finset.sum_eq_single idx0]
  · simp [interceptMatrix, idx0, polyFeature_apply]
  · intro α _ hα; simp [interceptMatrix, idx0, hα]
  · intro h0; exact False.elim (h0 (Finset.mem_univ idx0))

private theorem targetMatrix_affineNormalize {d m : ℕ} (p : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (μ : EuclideanSpace ℝ (Fin d))
    (y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    targetMatrix (fun i ↦ affineNormalize A μ (y i)) =
      (targetMatrix y - designMatrix p y * interceptMatrix (p := p) μ) * Aᵀ := by
  rw [designMatrix_mul_interceptMatrix]
  ext i k
  simp [targetMatrix_apply, affineNormalize_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    mul_comm]

private theorem olsCoefficients_affineNormalize {d m : ℕ} (p : ℕ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (μ : EuclideanSpace ℝ (Fin d))
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y)) :
    olsCoefficients p (fun i ↦ affineNormalize A μ (y i)) =
      (affineFeatureMatrix p A μ)⁻¹ *
        (olsCoefficients p y - interceptMatrix (p := p) μ) * Aᵀ := by
  rw [olsCoefficients_def, designMatrix_affineNormalize, targetMatrix_affineNormalize p A μ y]
  set X := designMatrix p y
  set Y := targetMatrix y
  set M := affineFeatureMatrix p A μ
  set E := interceptMatrix (p := p) μ
  have hM : IsUnit M := isUnit_affineFeatureMatrix p hA μ
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMtdet : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hMdet
  have hXdet : IsUnit (Xᵀ * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hgram : (X * M)ᵀ * (X * M) = Mᵀ * (Xᵀ * X) * M := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hgram_inv : (Mᵀ * (Xᵀ * X) * M)⁻¹ = M⁻¹ * (Xᵀ * X)⁻¹ * (Mᵀ)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc
      (M⁻¹ * (Xᵀ * X)⁻¹ * (Mᵀ)⁻¹) * (Mᵀ * (Xᵀ * X) * M) =
          M⁻¹ * (Xᵀ * X)⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) * (Xᵀ * X) * M := by simp [Matrix.mul_assoc]
      _ = M⁻¹ * ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * M := by
        rw [Matrix.nonsing_inv_mul _ hMtdet, Matrix.mul_one]
        simp [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ hXdet, Matrix.mul_one, Matrix.nonsing_inv_mul _ hMdet]
  rw [hgram, hgram_inv]
  calc
    (M⁻¹ * (Xᵀ * X)⁻¹ * (Mᵀ)⁻¹) * (X * M)ᵀ * ((Y - X * E) * Aᵀ) =
        M⁻¹ * (Xᵀ * X)⁻¹ * ((Mᵀ)⁻¹ * Mᵀ) * Xᵀ * (Y - X * E) * Aᵀ := by
      rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    _ = M⁻¹ * ((Xᵀ * X)⁻¹ * Xᵀ * (Y - X * E)) * Aᵀ := by
      rw [Matrix.nonsing_inv_mul _ hMtdet, Matrix.mul_one]
      simp [Matrix.mul_assoc]
    _ = M⁻¹ * (olsCoefficients p y - E) * Aᵀ := by
      congr 2
      rw [Matrix.mul_sub, olsCoefficients_def]
      congr 1
      calc
        (Xᵀ * X)⁻¹ * Xᵀ * (X * E) = ((Xᵀ * X)⁻¹ * (Xᵀ * X)) * E := by simp [Matrix.mul_assoc]
        _ = E := by rw [Matrix.nonsing_inv_mul _ hXdet, Matrix.one_mul]

/-- Exact equivariance (semiconjugacy) of the OLS estimated polynomial propagator under invertible
affine state normalization `affineNormalize A μ`: evaluating the normalized propagator at
`affineNormalize A μ s` equals `affineNormalize A μ` applied to the unnormalized propagator. -/
theorem estimatedPropagator_olsCoefficients_affineNormalize {d m : ℕ} (p : ℕ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (μ : EuclideanSpace ℝ (Fin d))
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (s : EuclideanSpace ℝ (Fin d)) :
    estimatedPropagator (olsCoefficients p (fun i ↦ affineNormalize A μ (y i)))
        (affineNormalize A μ s) =
      affineNormalize A μ (estimatedPropagator (olsCoefficients p y) s) := by
  rw [olsCoefficients_affineNormalize p hA μ hX, estimatedPropagator_apply,
    polyFeature_affineNormalize]
  set M := affineFeatureMatrix p A μ
  set β := olsCoefficients p y
  set E := interceptMatrix (p := p) μ
  have hM : IsUnit M := isUnit_affineFeatureMatrix p hA μ
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMinvT : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hMdet, Matrix.transpose_one]
  have hmul :
      (M⁻¹ * (β - E) * Aᵀ)ᵀ *ᵥ (Mᵀ *ᵥ polyFeature p s) =
        A *ᵥ ((estimatedPropagator β s - μ).ofLp) := by
    calc
      (M⁻¹ * (β - E) * Aᵀ)ᵀ *ᵥ (Mᵀ *ᵥ polyFeature p s) =
          (A * (β - E)ᵀ * ((M⁻¹)ᵀ * Mᵀ)) *ᵥ polyFeature p s := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = A *ᵥ ((βᵀ *ᵥ polyFeature p s) - (Eᵀ *ᵥ polyFeature p s)) := by
        rw [hMinvT, Matrix.mul_one, ← Matrix.mulVec_mulVec, Matrix.transpose_sub, Matrix.sub_mulVec]
      _ = A *ᵥ ((estimatedPropagator β s - μ).ofLp) := by
        rw [interceptMatrix_transpose_mulVec_polyFeature, estimatedPropagator_apply,
          WithLp.ofLp_sub, WithLp.ofLp_toLp]
  rw [hmul, ← affineNormalize_apply]

/-- Exact propagator invariance: rescaling the OLS polynomial propagator fitted on
`affineNormalize A μ`-normalized data back to original coordinates via `affineUnnormalize A⁻¹ μ`
recovers `estimatedPropagator (olsCoefficients p y) s` identically for every `s ∈ ℝ^d`. -/
theorem affineUnnormalize_estimatedPropagator_olsCoefficients_affineNormalize {d m : ℕ} (p : ℕ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (μ : EuclideanSpace ℝ (Fin d))
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (s : EuclideanSpace ℝ (Fin d)) :
    affineUnnormalize A⁻¹ μ
        (estimatedPropagator (olsCoefficients p (fun i ↦ affineNormalize A μ (y i)))
          (affineNormalize A μ s)) =
      estimatedPropagator (olsCoefficients p y) s := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [estimatedPropagator_olsCoefficients_affineNormalize p hA μ hX s]
  exact affineUnnormalize_affineNormalize (Matrix.nonsing_inv_mul A hdet) μ _

/-- Multi-step forecast equivariance in normalized coordinates: iterating the normalized OLS
propagator from `affineNormalize A μ z₀` produces `affineNormalize A μ` applied to the unnormalized
autoregressive forecast at every step `j : ℕ`. -/
theorem propagatorForecast_olsCoefficients_affineNormalize {d m : ℕ} (p : ℕ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (μ : EuclideanSpace ℝ (Fin d))
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (z₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    propagatorForecast
        (estimatedPropagator (olsCoefficients p (fun i ↦ affineNormalize A μ (y i))))
        (affineNormalize A μ z₀) j =
      affineNormalize A μ
        (propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [propagatorForecast_succ, ih,
      estimatedPropagator_olsCoefficients_affineNormalize p hA μ hX, propagatorForecast_succ]

/-- Exact multi-step forecast invariance: rescaling the multi-step normalized OLS forecast back to
original coordinates via `affineUnnormalize A⁻¹ μ` reproduces the unnormalized multi-step OLS
forecast identically at every step `j : ℕ`. -/
theorem affineUnnormalize_propagatorForecast_olsCoefficients_affineNormalize {d m : ℕ} (p : ℕ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsUnit A) (μ : EuclideanSpace ℝ (Fin d))
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (z₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    affineUnnormalize A⁻¹ μ
        (propagatorForecast
          (estimatedPropagator (olsCoefficients p (fun i ↦ affineNormalize A μ (y i))))
          (affineNormalize A μ z₀) j) =
      propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀ j := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  rw [propagatorForecast_olsCoefficients_affineNormalize p hA μ hX z₀ j]
  exact affineUnnormalize_affineNormalize (Matrix.nonsing_inv_mul A hdet) μ _

/-- Exact OLS propagator invariance under `fullNormalize`: when `unbiasedSampleCov y` is positive
definite and the design Gram matrix is invertible, rescaling the full-normalized OLS propagator via
`Matrix.covSqrt (unbiasedSampleCov y)` recovers `estimatedPropagator (olsCoefficients p y) s`. -/
theorem fullUnnormalize_estimatedPropagator_olsCoefficients_fullNormalize {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hS : (unbiasedSampleCov y).PosDef)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (s : EuclideanSpace ℝ (Fin d)) :
    affineUnnormalize (Matrix.covSqrt (unbiasedSampleCov y)) (empiricalMean y)
        (estimatedPropagator (olsCoefficients p (fullNormalize y))
          (affineNormalize (Matrix.posDefInvSqrt (unbiasedSampleCov y)) (empiricalMean y) s)) =
      estimatedPropagator (olsCoefficients p y) s := by
  have hA : IsUnit (Matrix.posDefInvSqrt (unbiasedSampleCov y)) := hS.posDef_posDefInvSqrt.isUnit
  have hinv : (Matrix.posDefInvSqrt (unbiasedSampleCov y))⁻¹ =
      Matrix.covSqrt (unbiasedSampleCov y) :=
    Matrix.inv_eq_right_inv hS.posDefInvSqrt_mul_covSqrt
  rw [fullNormalize_def, ← hinv]
  exact affineUnnormalize_estimatedPropagator_olsCoefficients_affineNormalize p hA _ hX s

/-- Exact multi-step forecast invariance under `fullNormalize`. -/
theorem fullUnnormalize_propagatorForecast_olsCoefficients_fullNormalize {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hS : (unbiasedSampleCov y).PosDef)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (z₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    affineUnnormalize (Matrix.covSqrt (unbiasedSampleCov y)) (empiricalMean y)
        (propagatorForecast (estimatedPropagator (olsCoefficients p (fullNormalize y)))
          (affineNormalize (Matrix.posDefInvSqrt (unbiasedSampleCov y)) (empiricalMean y) z₀) j) =
      propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀ j := by
  have hA : IsUnit (Matrix.posDefInvSqrt (unbiasedSampleCov y)) := hS.posDef_posDefInvSqrt.isUnit
  have hinv : (Matrix.posDefInvSqrt (unbiasedSampleCov y))⁻¹ =
      Matrix.covSqrt (unbiasedSampleCov y) :=
    Matrix.inv_eq_right_inv hS.posDefInvSqrt_mul_covSqrt
  rw [fullNormalize_def, ← hinv]
  exact affineUnnormalize_propagatorForecast_olsCoefficients_affineNormalize p hA _ hX z₀ j

/-- Exact `seqValidPredictionTime` invariance under `fullNormalize`. -/
theorem seqValidPredictionTime_fullNormalize_eq {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hS : (unbiasedSampleCov y).PosDef)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (dt σ ε : ℝ) (H : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    seqValidPredictionTime dt σ ε H z
        (fun j ↦ affineUnnormalize (Matrix.covSqrt (unbiasedSampleCov y)) (empiricalMean y)
          (propagatorForecast (estimatedPropagator (olsCoefficients p (fullNormalize y)))
            (affineNormalize (Matrix.posDefInvSqrt (unbiasedSampleCov y))
              (empiricalMean y) z₀) j)) =
      seqValidPredictionTime dt σ ε H z
        (propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀) := by
  congr 1; funext j
  exact fullUnnormalize_propagatorForecast_olsCoefficients_fullNormalize p hS hX z₀ j

/-- Exact OLS propagator invariance under `diagNormalize`: when `unbiasedSampleCov y` is positive
definite and the design Gram matrix is invertible, rescaling the diagonally normalized OLS
propagator via `Matrix.varDiagSqrt (unbiasedSampleCov y)` recovers
`estimatedPropagator (olsCoefficients p y) s`. -/
theorem diagUnnormalize_estimatedPropagator_olsCoefficients_diagNormalize {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hS : (unbiasedSampleCov y).PosDef)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (s : EuclideanSpace ℝ (Fin d)) :
    affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y)) (empiricalMean y)
        (estimatedPropagator (olsCoefficients p (diagNormalize y))
          (affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) (empiricalMean y) s)) =
      estimatedPropagator (olsCoefficients p y) s := by
  have hA : IsUnit (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) :=
    hS.posDef_varDiagInvSqrt.isUnit
  have hinv : (Matrix.varDiagInvSqrt (unbiasedSampleCov y))⁻¹ =
      Matrix.varDiagSqrt (unbiasedSampleCov y) :=
    Matrix.inv_eq_right_inv hS.varDiagInvSqrt_mul_varDiagSqrt
  rw [diagNormalize_def, ← hinv]
  exact affineUnnormalize_estimatedPropagator_olsCoefficients_affineNormalize p hA _ hX s

/-- Exact OLS propagator invariance under `diagNormalize` assuming only strictly positive coordinate
sample variances `hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k` and invertible design Gram
matrix. -/
theorem diagUnnormalize_estimatedPropagator_olsCoefficients_diagNormalize_of_diag_pos
    {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (s : EuclideanSpace ℝ (Fin d)) :
    affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y)) (empiricalMean y)
        (estimatedPropagator (olsCoefficients p (diagNormalize y))
          (affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) (empiricalMean y) s)) =
      estimatedPropagator (olsCoefficients p y) s := by
  have hA : IsUnit (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) :=
    isUnit_varDiagInvSqrt_of_diag_pos hdiag
  have hinv : (Matrix.varDiagInvSqrt (unbiasedSampleCov y))⁻¹ =
      Matrix.varDiagSqrt (unbiasedSampleCov y) :=
    Matrix.inv_eq_right_inv (varDiagInvSqrt_mul_varDiagSqrt_of_diag_pos hdiag)
  rw [diagNormalize_def, ← hinv]
  exact affineUnnormalize_estimatedPropagator_olsCoefficients_affineNormalize p hA _ hX s

/-- Exact multi-step forecast invariance under `diagNormalize`. -/
theorem diagUnnormalize_propagatorForecast_olsCoefficients_diagNormalize {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hS : (unbiasedSampleCov y).PosDef)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (z₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y)) (empiricalMean y)
        (propagatorForecast (estimatedPropagator (olsCoefficients p (diagNormalize y)))
          (affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) (empiricalMean y) z₀) j) =
      propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀ j := by
  have hA : IsUnit (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) :=
    hS.posDef_varDiagInvSqrt.isUnit
  have hinv : (Matrix.varDiagInvSqrt (unbiasedSampleCov y))⁻¹ =
      Matrix.varDiagSqrt (unbiasedSampleCov y) :=
    Matrix.inv_eq_right_inv hS.varDiagInvSqrt_mul_varDiagSqrt
  rw [diagNormalize_def, ← hinv]
  exact affineUnnormalize_propagatorForecast_olsCoefficients_affineNormalize p hA _ hX z₀ j

/-- Exact multi-step forecast invariance under `diagNormalize` assuming only strictly positive
coordinate sample variances `hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k`. -/
theorem diagUnnormalize_propagatorForecast_olsCoefficients_diagNormalize_of_diag_pos
    {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (z₀ : EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y)) (empiricalMean y)
        (propagatorForecast (estimatedPropagator (olsCoefficients p (diagNormalize y)))
          (affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) (empiricalMean y) z₀) j) =
      propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀ j := by
  have hA : IsUnit (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) :=
    isUnit_varDiagInvSqrt_of_diag_pos hdiag
  have hinv : (Matrix.varDiagInvSqrt (unbiasedSampleCov y))⁻¹ =
      Matrix.varDiagSqrt (unbiasedSampleCov y) :=
    Matrix.inv_eq_right_inv (varDiagInvSqrt_mul_varDiagSqrt_of_diag_pos hdiag)
  rw [diagNormalize_def, ← hinv]
  exact affineUnnormalize_propagatorForecast_olsCoefficients_affineNormalize p hA _ hX z₀ j

/-- Exact `seqValidPredictionTime` invariance under `diagNormalize`. -/
theorem seqValidPredictionTime_diagNormalize_eq {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hS : (unbiasedSampleCov y).PosDef)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (dt σ ε : ℝ) (H : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    seqValidPredictionTime dt σ ε H z
        (fun j ↦ affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y)) (empiricalMean y)
          (propagatorForecast (estimatedPropagator (olsCoefficients p (diagNormalize y)))
            (affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y))
              (empiricalMean y) z₀) j)) =
      seqValidPredictionTime dt σ ε H z
        (propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀) := by
  congr 1; funext j
  exact diagUnnormalize_propagatorForecast_olsCoefficients_diagNormalize p hS hX z₀ j

/-- Exact `seqValidPredictionTime` invariance under `diagNormalize` assuming only strictly positive
coordinate sample variances `hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k`. -/
theorem seqValidPredictionTime_diagNormalize_eq_of_diag_pos {d m : ℕ} (p : ℕ)
    {y : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hdiag : ∀ k : Fin d, 0 < unbiasedSampleCov y k k)
    (hX : IsUnit ((designMatrix p y)ᵀ * designMatrix p y))
    (dt σ ε : ℝ) (H : ℕ) (z : ℕ → EuclideanSpace ℝ (Fin d))
    (z₀ : EuclideanSpace ℝ (Fin d)) :
    seqValidPredictionTime dt σ ε H z
        (fun j ↦ affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y)) (empiricalMean y)
          (propagatorForecast (estimatedPropagator (olsCoefficients p (diagNormalize y)))
            (affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y))
              (empiricalMean y) z₀) j)) =
      seqValidPredictionTime dt σ ε H z
        (propagatorForecast (estimatedPropagator (olsCoefficients p y)) z₀) := by
  congr 1; funext j
  exact diagUnnormalize_propagatorForecast_olsCoefficients_diagNormalize_of_diag_pos p hdiag hX z₀ j

/-- Genuine non-degenerate joint satisfiability check in dimension `d = 3` (`n = 5`, `p = 1`):
there exists a 5-point trajectory `y : Fin 5 → EuclideanSpace ℝ (Fin 3)` generated by a coupled
non-constant polynomial propagator on $\mathbb{R}^3$ for which `(unbiasedSampleCov y).PosDef` and
`IsUnit ((designMatrix 1 y)ᵀ * designMatrix 1 y)` hold simultaneously, `fullNormalize y` has zero
mean and identity sample covariance, `diagNormalize y` has zero mean and correlation covariance, and
both rescaled OLS propagators coincide identically with the unnormalized OLS propagator. -/
theorem exists_nondegenerate_normalization_invariance_witness :
    ∃ y : Fin 5 → EuclideanSpace ℝ (Fin 3),
      (unbiasedSampleCov y).PosDef ∧
      IsUnit ((designMatrix 1 y)ᵀ * designMatrix 1 y) ∧
      empiricalMean (fullNormalize y) = 0 ∧
      unbiasedSampleCov (fullNormalize y) = 1 ∧
      empiricalMean (diagNormalize y) = 0 ∧
      unbiasedSampleCov (diagNormalize y) = Matrix.covToCorr (unbiasedSampleCov y) ∧
      (∀ s : EuclideanSpace ℝ (Fin 3),
        affineUnnormalize (Matrix.covSqrt (unbiasedSampleCov y)) (empiricalMean y)
          (estimatedPropagator (olsCoefficients 1 (fullNormalize y))
            (affineNormalize (Matrix.posDefInvSqrt (unbiasedSampleCov y)) (empiricalMean y) s)) =
          estimatedPropagator (olsCoefficients 1 y) s) ∧
      (∀ s : EuclideanSpace ℝ (Fin 3),
        affineUnnormalize (Matrix.varDiagSqrt (unbiasedSampleCov y)) (empiricalMean y)
          (estimatedPropagator (olsCoefficients 1 (diagNormalize y))
            (affineNormalize (Matrix.varDiagInvSqrt (unbiasedSampleCov y)) (empiricalMean y) s)) =
          estimatedPropagator (olsCoefficients 1 y) s) := by
  let y : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
    ![WithLp.toLp 2 ![0, 0, 0],
      WithLp.toLp 2 ![1, 0, 0],
      WithLp.toLp 2 ![1, 0, 2],
      WithLp.toLp 2 ![1, 2, 2],
      WithLp.toLp 2 ![3, 2, 2]]
  have hy0 : y 0 = WithLp.toLp 2 ![0, 0, 0] := rfl
  have hy1 : y 1 = WithLp.toLp 2 ![1, 0, 0] := rfl
  have hy2 : y 2 = WithLp.toLp 2 ![1, 0, 2] := rfl
  have hy3 : y 3 = WithLp.toLp 2 ![1, 2, 2] := rfl
  have hS : (unbiasedSampleCov y).PosDef := by
    rw [posDef_unbiasedSampleCov_iff (by decide)]
    intro v hv
    have hd : ∀ i : Fin 5, ∑ k : Fin 3, v k * (y i k - y 0 k) = 0 := fun i ↦ by
      have hi := hv i
      have h0 := hv 0
      have hsub :
          (∑ k : Fin 3, v k * (y i k - empiricalMean y k)) -
            (∑ k : Fin 3, v k * (y 0 k - empiricalMean y k)) =
          ∑ k : Fin 3, v k * (y i k - y 0 k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      linarith
    have hd1 : v 0 = 0 := by
      have h := hd 1; rw [Fin.sum_univ_three, hy0, hy1] at h; simpa using h
    have hd2 : v 0 + 2 * v 2 = 0 := by
      have h := hd 2; rw [Fin.sum_univ_three, hy0, hy2] at h; simpa [mul_comm] using h
    have hd3 : v 0 + 2 * v 1 + 2 * v 2 = 0 := by
      have h := hd 3; rw [Fin.sum_univ_three, hy0, hy3] at h; simpa [mul_comm, add_assoc] using h
    ext k; fin_cases k <;> simp <;> linarith
  have hX : IsUnit ((designMatrix 1 y)ᵀ * designMatrix 1 y) := by
    rw [isUnit_designMatrix_gram_iff]
    intro v hv
    let idx0 : MonomialIdx 3 1 := ⟨0, by simp⟩
    let idxX0 : MonomialIdx 3 1 := ⟨Finsupp.single 0 1, by simp⟩
    let idxX1 : MonomialIdx 3 1 := ⟨Finsupp.single 1 1, by simp⟩
    let idxX2 : MonomialIdx 3 1 := ⟨Finsupp.single 2 1, by simp⟩
    have hbij : Function.Bijective ![idx0, idxX0, idxX1, idxX2] := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨Function.Injective.of_comp
        (f := fun α : MonomialIdx 3 1 ↦ (α.1 0, α.1 1, α.1 2)) ?_, ?_⟩
      · have hcomp :
            (fun α : MonomialIdx 3 1 ↦ (α.1 0, α.1 1, α.1 2)) ∘
              ![idx0, idxX0, idxX1, idxX2] =
            ![(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)] := by
          funext j; fin_cases j <;> simp [idx0, idxX0, idxX1, idxX2]
        rw [hcomp]; decide
      · rw [Fintype.card_fin, card_monomialIdx]; decide
    have hsum_row : ∀ i : Fin 4,
        v idx0 + (y i.castSucc 0) * v idxX0 + (y i.castSucc 1) * v idxX1 +
          (y i.castSucc 2) * v idxX2 = 0 := fun i ↦ by
      have hri : (designMatrix 1 y *ᵥ v) i = 0 := congr_fun hv i
      rw [Matrix.mulVec, dotProduct, ← (Equiv.ofBijective _ hbij).sum_comp] at hri
      simp only [Equiv.ofBijective_apply, Fin.sum_univ_four, designMatrix_apply] at hri
      simp [Fin.prod_univ_three, polyFeature_apply, idx0, idxX0, idxX1, idxX2] at hri
      linarith
    have hr0 : v idx0 = 0 := by simpa [hy0] using hsum_row 0
    have hr1 : v idx0 + v idxX0 = 0 := by simpa [hy1] using hsum_row 1
    have hr2 : v idx0 + v idxX0 + 2 * v idxX2 = 0 := by simpa [hy2] using hsum_row 2
    have hr3 : v idx0 + v idxX0 + 2 * v idxX1 + 2 * v idxX2 = 0 := by simpa [hy3] using hsum_row 3
    ext α; rw [Pi.zero_apply]
    have hdeg : α.1 0 + α.1 1 + α.1 2 ≤ 1 := by
      have h := α.2; rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h
    have hcases :
        (α.1 0 = 0 ∧ α.1 1 = 0 ∧ α.1 2 = 0) ∨
          (α.1 0 = 1 ∧ α.1 1 = 0 ∧ α.1 2 = 0) ∨
          (α.1 0 = 0 ∧ α.1 1 = 1 ∧ α.1 2 = 0) ∨
          (α.1 0 = 0 ∧ α.1 1 = 0 ∧ α.1 2 = 1) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have hα : α = idx0 := by apply Subtype.ext; ext i; fin_cases i <;> simp [idx0, h0, h1, h2]
      rw [hα]; linarith
    · have hα : α = idxX0 := by apply Subtype.ext; ext i; fin_cases i <;> simp [idxX0, h0, h1, h2]
      rw [hα]; linarith
    · have hα : α = idxX1 := by apply Subtype.ext; ext i; fin_cases i <;> simp [idxX1, h0, h1, h2]
      rw [hα]; linarith
    · have hα : α = idxX2 := by apply Subtype.ext; ext i; fin_cases i <;> simp [idxX2, h0, h1, h2]
      rw [hα]; linarith
  exact ⟨y, hS, hX,
    empiricalMean_fullNormalize (by decide) y,
    unbiasedSampleCov_fullNormalize (by decide) hS,
    empiricalMean_diagNormalize (by decide) y,
    unbiasedSampleCov_diagNormalize (by decide) y,
    fullUnnormalize_estimatedPropagator_olsCoefficients_fullNormalize 1 hS hX,
    diagUnnormalize_estimatedPropagator_olsCoefficients_diagNormalize 1 hS hX⟩

end Papers.arxiv_2507_09652

end
