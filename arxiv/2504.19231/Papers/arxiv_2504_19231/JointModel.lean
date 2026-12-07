module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_19231.IntegrityMetric
public import Mathlib.MeasureTheory.Measure.OpenPos

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Single-Space Joint Model, Equivalence with Iterated Integrity Metric, and Lower Bounds

Formalizes the literal single-matrix / single-probability-space ridge regression split model
(`sn-article.tex` lines 248–251) of Alexander Dubbs, *Test Set Sizing for the Ridge Regression*
(`arXiv:2504.19231v2`), proves measure-preserving train/test splitting and Tonelli/Fubini
equivalence with `integrityMetric`, and establishes deterministic and probabilistic lower bounds
on `integrityMetric`, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_19231

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev SymMat (n : ℕ) := selfAdjoint.submodule ℝ (Mat n)
private abbrev EVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Literal single-matrix / single-space joint model -/

/-- Extracts the first `p` training rows `X_{1:p,:}` from an `m × n` design matrix `X`. -/
def trainRows {m p n : ℕ} (hp : p ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin p) (Fin n) ℝ := Matrix.of fun r j ↦ X ⟨r.1, lt_of_lt_of_le r.2 hp⟩ j

/-- Definitional unfolding of `trainRows`. -/
theorem trainRows_def {m p n : ℕ} (hp : p ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    trainRows hp X = Matrix.of fun r j ↦ X ⟨r.1, lt_of_lt_of_le r.2 hp⟩ j := by rfl

/-- Entrywise evaluation of `trainRows`. -/
@[simp] theorem trainRows_apply {m p n : ℕ} (hp : p ≤ m) (X : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin p) (j : Fin n) : trainRows hp X r j = X ⟨r.1, lt_of_lt_of_le r.2 hp⟩ j := by rfl

/-- Extracts the remaining `m - p` test rows `X_{p+1:m,:}` from an `m × n` design matrix `X`. -/
def testRows {m p n : ℕ} (hp : p ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m - p)) (Fin n) ℝ := Matrix.of fun r j ↦ X ⟨p + r.1, by omega⟩ j

/-- Definitional unfolding of `testRows`. -/
theorem testRows_def {m p n : ℕ} (hp : p ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) :
    testRows hp X = Matrix.of fun r j ↦ X ⟨p + r.1, by omega⟩ j := by rfl

/-- Entrywise evaluation of `testRows`. -/
@[simp] theorem testRows_apply {m p n : ℕ} (hp : p ≤ m) (X : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin (m - p)) (j : Fin n) : testRows hp X r j = X ⟨p + r.1, by omega⟩ j := by rfl

/-- Extracts the first `p` training coordinates `v_{1:p}` from a vector `v : Fin m → ℝ`. -/
def trainVec {m p : ℕ} (hp : p ≤ m) (v : Fin m → ℝ) : Fin p → ℝ :=
  fun r ↦ v ⟨r.1, lt_of_lt_of_le r.2 hp⟩

/-- Definitional unfolding of `trainVec`. -/
theorem trainVec_def {m p : ℕ} (hp : p ≤ m) (v : Fin m → ℝ) :
    trainVec hp v = fun r ↦ v ⟨r.1, lt_of_lt_of_le r.2 hp⟩ := by rfl

/-- Coordinatewise evaluation of `trainVec`. -/
@[simp] theorem trainVec_apply {m p : ℕ} (hp : p ≤ m) (v : Fin m → ℝ) (r : Fin p) :
    trainVec hp v r = v ⟨r.1, lt_of_lt_of_le r.2 hp⟩ := by rfl

/-- Extracts the remaining `m - p` test coordinates `v_{p+1:m}` from `v : Fin m → ℝ`. -/
def testVec {m p : ℕ} (hp : p ≤ m) (v : Fin m → ℝ) : Fin (m - p) → ℝ :=
  fun r ↦ v ⟨p + r.1, by omega⟩

/-- Definitional unfolding of `testVec`. -/
theorem testVec_def {m p : ℕ} (hp : p ≤ m) (v : Fin m → ℝ) :
    testVec hp v = fun r ↦ v ⟨p + r.1, by omega⟩ := by rfl

/-- Coordinatewise evaluation of `testVec`. -/
@[simp] theorem testVec_apply {m p : ℕ} (hp : p ≤ m) (v : Fin m → ℝ) (r : Fin (m - p)) :
    testVec hp v r = v ⟨p + r.1, by omega⟩ := by rfl

/-- Full response vector `y = X b + σ ε` on all `m` observations. -/
def fullResponse {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (b : Fin n → ℝ)
    (ε : Fin m → ℝ) : Fin m → ℝ := X *ᵥ b + σ • ε

/-- Definitional unfolding of `fullResponse`. -/
theorem fullResponse_def {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ) (b : Fin n → ℝ)
    (ε : Fin m → ℝ) : fullResponse X σ b ε = X *ᵥ b + σ • ε := by rfl

/-- Pointwise squared Integrity Metric loss built directly from a single `m × n` design matrix `X`
and single noise vector `ε`. -/
def fullIntegrityMetricLoss {m p n : ℕ} (hp : p ≤ m) (X : Matrix (Fin m) (Fin n) ℝ) (α σ : ℝ)
    (b : Fin n → ℝ) (ε : Fin m → ℝ) : ℝ :=
  (((m - p : ℕ) : ℝ)⁻¹ *
    vecNormSq (testRows hp X *ᵥ ridgeEstimator (trainRows hp X) α
      (trainVec hp (fullResponse X σ b ε)) - testVec hp (fullResponse X σ b ε)) - σ ^ 2) ^ 2

/-- Definitional unfolding of `fullIntegrityMetricLoss`. -/
theorem fullIntegrityMetricLoss_def {m p n : ℕ} (hp : p ≤ m) (X : Matrix (Fin m) (Fin n) ℝ)
    (α σ : ℝ) (b : Fin n → ℝ) (ε : Fin m → ℝ) :
    fullIntegrityMetricLoss hp X α σ b ε =
      (((m - p : ℕ) : ℝ)⁻¹ *
        vecNormSq (testRows hp X *ᵥ ridgeEstimator (trainRows hp X) α
          (trainVec hp (fullResponse X σ b ε)) - testVec hp (fullResponse X σ b ε)) -
        σ ^ 2) ^ 2 := by rfl

/-- Pointwise agreement between the single-matrix loss `fullIntegrityMetricLoss` and the split
loss `integrityMetricLoss`. -/
theorem fullIntegrityMetricLoss_eq_integrityMetricLoss {m p n : ℕ} (hp : p ≤ m)
    (X : Matrix (Fin m) (Fin n) ℝ) (α σ : ℝ) (b : Fin n → ℝ) (ε : Fin m → ℝ) :
    fullIntegrityMetricLoss hp X α σ b ε =
      integrityMetricLoss (trainRows hp X) (testRows hp X) α σ b (trainVec hp ε)
        (testVec hp ε) := by
  have htr : trainVec hp (fullResponse X σ b ε) =
      trainResponse (trainRows hp X) σ b (trainVec hp ε) := by
    ext r; simp [fullResponse_def, trainResponse_def, Matrix.mulVec, dotProduct]
  have hte : testVec hp (fullResponse X σ b ε) =
      testResponse (testRows hp X) σ b (testVec hp ε) := by
    ext r; simp [fullResponse_def, testResponse_def, Matrix.mulVec, dotProduct]
  rw [fullIntegrityMetricLoss_def, htr, hte, integrityMetricLoss_def, testResidual_def]

/-- Joint probability law for independent `X ~ gaussianMatrixMeasure m S`, `b ~ N(0, c² I_n)`,
and `ε ~ N(0, I_m)`. -/
def jointModelMeasure (m n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    Measure (Matrix (Fin m) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :=
  (gaussianMatrixMeasure m S).prod
    ((multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).prod
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)))

/-- Definitional unfolding of `jointModelMeasure`. -/
theorem jointModelMeasure_def (m n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    jointModelMeasure m n S c =
      (gaussianMatrixMeasure m S).prod
        ((multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))).prod
          (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ))) := by rfl

instance isProbabilityMeasure_jointModelMeasure (m n : ℕ) (S : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) : IsProbabilityMeasure (jointModelMeasure m n S c) := by
  rw [jointModelMeasure_def]; infer_instance

/-- Expected Integrity Metric defined as a single joint expectation over `(X, b, ε)` under
`jointModelMeasure m n S c`. -/
def jointIntegrityMetric (m p : ℕ) (hp : p ≤ m) {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (α c σ : ℝ) : ℝ :=
  ∫ ω, fullIntegrityMetricLoss hp ω.1 α σ ω.2.1.ofLp ω.2.2.ofLp ∂jointModelMeasure m n S c

/-- Definitional unfolding of `jointIntegrityMetric`. -/
theorem jointIntegrityMetric_def (m p : ℕ) (hp : p ≤ m) {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (α c σ : ℝ) :
    jointIntegrityMetric m p hp S α c σ =
      ∫ ω, fullIntegrityMetricLoss hp ω.1 α σ ω.2.1.ofLp ω.2.2.ofLp
        ∂jointModelMeasure m n S c := by rfl

/-! ### 2. Measure-preserving train/test splitting and uniform bounds -/

private lemma mp_splitPi {E : Type*} [MeasurableSpace E] {m p : ℕ} (hp : p ≤ m)
    (ν : Measure E) [SigmaFinite ν] :
    MeasurePreserving
      (fun f : Fin m → E ↦
        ((fun r : Fin p ↦ f ⟨r.1, lt_of_lt_of_le r.2 hp⟩),
          (fun r : Fin (m - p) ↦ f ⟨p + r.1, by omega⟩)))
      (Measure.pi fun _ : Fin m ↦ ν)
      ((Measure.pi fun _ : Fin p ↦ ν).prod (Measure.pi fun _ : Fin (m - p) ↦ ν)) := by
  let e : Fin p ⊕ Fin (m - p) ≃ Fin m := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hp))
  have h1 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin p ⊕ Fin (m - p) ↦ E) e.symm)
      (Measure.pi fun _ : Fin m ↦ ν) (Measure.pi fun _ : Fin p ⊕ Fin (m - p) ↦ ν) := by
    simpa using measurePreserving_piCongrLeft (μ := fun _ : Fin p ⊕ Fin (m - p) ↦ ν) e.symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin (m - p) ↦ E))
      (Measure.pi fun _ : Fin p ⊕ Fin (m - p) ↦ ν)
      ((Measure.pi fun _ : Fin p ↦ ν).prod (Measure.pi fun _ : Fin (m - p) ↦ ν)) := by
    simpa using measurePreserving_sumPiEquivProdPi (μ := fun _ : Fin p ⊕ Fin (m - p) ↦ ν)
  convert h2.comp h1 using 1
  ext f r
  · simp [e, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rfl
  · simp [e, MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rfl

/-- Splitting an `m × n` Gaussian row matrix into its first `p` training rows and remaining
`m - p` test rows preserves the Gaussian matrix law. -/
theorem measurePreserving_trainRows_testRows {m p n : ℕ} (hp : p ≤ m)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    MeasurePreserving
      (fun X : Matrix (Fin m) (Fin n) ℝ ↦ (trainRows hp X, testRows hp X))
      (gaussianMatrixMeasure m S)
      ((gaussianMatrixMeasure p S).prod (gaussianMatrixMeasure (m - p) S)) := by
  have hmeas : Measurable
      (fun X : Matrix (Fin m) (Fin n) ℝ ↦ (trainRows hp X, testRows hp X)) :=
    (measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun j ↦
      (measurable_pi_apply j).comp (measurable_pi_apply _)).prodMk
      (measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun j ↦
        (measurable_pi_apply j).comp (measurable_pi_apply _))
  refine ⟨hmeas, ?_⟩
  rw [gaussianMatrixMeasure_def m S, gaussianMatrixMeasure_def p S,
    gaussianMatrixMeasure_def (m - p) S, Measure.map_map hmeas measurable_rowsToMatrix]
  have hfun : (fun X : Matrix (Fin m) (Fin n) ℝ ↦ (trainRows hp X, testRows hp X)) ∘ rowsToMatrix =
      Prod.map rowsToMatrix rowsToMatrix ∘ fun f : Fin m → EVec n ↦
        ((fun r : Fin p ↦ f ⟨r.1, lt_of_lt_of_le r.2 hp⟩),
          (fun r : Fin (m - p) ↦ f ⟨p + r.1, by omega⟩)) := by ext f r j <;> rfl
  rw [hfun, ← Measure.map_map (measurable_rowsToMatrix.prodMap measurable_rowsToMatrix)
    (mp_splitPi hp (multivariateGaussian 0 S)).measurable,
    (mp_splitPi hp (multivariateGaussian 0 S)).map_eq,
    Measure.map_prod_map _ _ measurable_rowsToMatrix measurable_rowsToMatrix]

/-- Splitting an `m`-dimensional standard Gaussian noise vector into its first `p` training
coordinates and remaining `m - p` test coordinates preserves the standard Gaussian law. -/
theorem measurePreserving_trainVec_testVec {m p : ℕ} (hp : p ≤ m) :
    MeasurePreserving
      (fun ε : EuclideanSpace ℝ (Fin m) ↦
        (WithLp.toLp 2 (trainVec hp ε.ofLp), WithLp.toLp 2 (testVec hp ε.ofLp)))
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ))
      ((multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)).prod
        (multivariateGaussian 0 (1 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ))) := by
  have hmeas : Measurable (fun ε : EVec m ↦
      (WithLp.toLp 2 (trainVec hp ε.ofLp), WithLp.toLp 2 (testVec hp ε.ofLp))) :=
    ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _)).measurable.prodMk
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦ PiLp.continuous_apply 2 _ _)).measurable
  refine ⟨hmeas, ?_⟩
  rw [multivariateGaussian_zero_one, multivariateGaussian_zero_one, multivariateGaussian_zero_one,
    ← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map hmeas (PiLp.continuous_toLp 2 _).measurable]
  have hfun : (fun ε : EVec m ↦
        (WithLp.toLp 2 (trainVec hp ε.ofLp), WithLp.toLp 2 (testVec hp ε.ofLp))) ∘
      WithLp.toLp 2 = Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘ fun f : Fin m → ℝ ↦
        ((fun r : Fin p ↦ f ⟨r.1, lt_of_lt_of_le r.2 hp⟩),
          (fun r : Fin (m - p) ↦ f ⟨p + r.1, by omega⟩)) := by ext f r <;> rfl
  have htoLp_p : Measurable (WithLp.toLp 2 : (Fin p → ℝ) → EVec p) :=
    (PiLp.continuous_toLp 2 _).measurable
  have htoLp_q : Measurable (WithLp.toLp 2 : (Fin (m - p) → ℝ) → EVec (m - p)) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [hfun, ← Measure.map_map (htoLp_p.prodMap htoLp_q)
    (mp_splitPi hp (gaussianReal 0 1)).measurable,
    (mp_splitPi hp (gaussianReal 0 1)).map_eq, Measure.map_prod_map _ _ htoLp_p htoLp_q]

private lemma psd_mul_transpose {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : (M * Mᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M

private lemma psd_transpose_mul {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) : (Mᵀ * M).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma trace_prod_psd_bounds {n : ℕ} {S B₁ B₂ : Mat n}
    (hS : S.PosSemidef) (hB₁ : B₁.PosSemidef) (hB₂ : B₂.PosSemidef) :
    0 ≤ (S * B₁ * S * B₂).trace ∧
      (S * B₁ * S * B₂).trace ≤ (S * B₁).trace * (S * B₂).trace := by
  set R : Mat n := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_H : Rᴴ = R := hR_psd.isHermitian
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS)
  have hC₁ : (R * B₁ * R).PosSemidef := by
    have h := hB₁.conjTranspose_mul_mul_same R; rwa [hR_H] at h
  have hC₂ : (R * B₂ * R).PosSemidef := by
    have h := hB₂.conjTranspose_mul_mul_same R; rwa [hR_H] at h
  have htr_eq : (S * B₁ * S * B₂).trace = ((R * B₁ * R) * (R * B₂ * R)).trace := by
    rw [← hRR, show R * R * B₁ * (R * R) * B₂ = R * (R * B₁ * R * (R * B₂)) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm R]; simp only [Matrix.mul_assoc]
  have htr1 : (R * B₁ * R).trace = (S * B₁).trace := by rw [← hRR, Matrix.trace_mul_cycle R B₁ R]
  have htr2 : (R * B₂ * R).trace = (S * B₂).trace := by rw [← hRR, Matrix.trace_mul_cycle R B₂ R]
  rw [htr_eq]
  exact ⟨trace_mul_nonneg_of_posSemidef hC₁ hC₂, by
    simpa [htr1, htr2] using trace_mul_le_of_posSemidef hC₁ hC₂⟩

private lemma ridgeG_mul_gram_eq_gram_mul_ridgeG {p n : ℕ}
    (X_train : Matrix (Fin p) (Fin n) ℝ) {α : ℝ} (hα : 0 < α) :
    ridgeG X_train α * (X_trainᵀ * X_train) = (X_trainᵀ * X_train) * ridgeG X_train α := by
  have h1 := ridgeG_mul_gram_sub_one X_train hα
  have h2 : (X_trainᵀ * X_train) * ridgeG X_train α - 1 = -α • ridgeG X_train α := by
    have ht := congrArg Matrix.transpose h1
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one, Matrix.transpose_smul, ridgeG_transpose] at ht
    simpa [Matrix.mul_assoc] using ht
  rw [← sub_eq_zero]
  calc ridgeG X_train α * (X_trainᵀ * X_train) - (X_trainᵀ * X_train) * ridgeG X_train α
      = (ridgeG X_train α * (X_trainᵀ * X_train) - 1) -
          ((X_trainᵀ * X_train) * ridgeG X_train α - 1) := by abel
    _ = 0 := by rw [h1, h2, sub_self]

private lemma gram_add_smul_sq {n : ℕ} (W : Mat n) (α : ℝ) :
    (W + α • (1 : Mat n)) * (W + α • (1 : Mat n)) =
      W * W + (2 * α) • W + (α ^ 2) • (1 : Mat n) := by
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma ridge_loewner_trace_le {p n : ℕ} (X_train : Matrix (Fin p) (Fin n) ℝ)
    {S C : Mat n} (hS : S.PosSemidef) {α c0 : ℝ} (hα : 0 < α)
    (hinner : (c0 • ((X_trainᵀ * X_train + α • (1 : Mat n)) *
      (X_trainᵀ * X_train + α • (1 : Mat n))) - C).PosSemidef) :
    (S * (ridgeG X_train α * C * (ridgeG X_train α)ᵀ)).trace ≤ c0 * S.trace := by
  set M : Mat n := X_trainᵀ * X_train + α • 1; set G : Mat n := ridgeG X_train α
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_gram_add_smul_one X_train hα)
  have hGM : G * M = 1 := Matrix.nonsing_inv_mul M hdet
  have hMG : M * G = 1 := Matrix.mul_nonsing_inv M hdet
  have hGH : Gᴴ = G := by rw [conjTranspose_eq_transpose_of_trivial, ridgeG_transpose]
  have hconj : (c0 • (1 : Mat n) - G * C * Gᵀ).PosSemidef := by
    have heq : Gᴴ * (c0 • (M * M) - C) * G = c0 • (1 : Mat n) - G * C * Gᵀ := by
      rw [hGH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc G (M * M) G, Matrix.mul_assoc M M G, hMG, Matrix.mul_one, hGM,
        ridgeG_transpose]
    rw [← heq]; exact hinner.conjTranspose_mul_mul_same G
  have htr := trace_mul_nonneg_of_posSemidef hS hconj
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at htr
  linarith

/-- For `S.PosSemidef`, `0 ≤ tr(S G Gᵀ)`. -/
theorem trace_cov_mul_ridgeG_mul_transpose_nonneg {p n : ℕ}
    (X_train : Matrix (Fin p) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (α : ℝ) :
    0 ≤ (S * (ridgeG X_train α * (ridgeG X_train α)ᵀ)).trace :=
  trace_mul_nonneg_of_posSemidef hS (psd_mul_transpose _)

/-- Uniform deterministic bound `tr(S G Gᵀ) ≤ α⁻² tr(S)` for all `X_train`, `S.PosSemidef`, and
`0 < α`. -/
theorem trace_cov_mul_ridgeG_mul_transpose_le {p n : ℕ}
    (X_train : Matrix (Fin p) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (S * (ridgeG X_train α * (ridgeG X_train α)ᵀ)).trace ≤ α⁻¹ ^ 2 * S.trace := by
  set W : Mat n := X_trainᵀ * X_train
  have hW : W.PosSemidef := psd_transpose_mul X_train
  have hWW : (W * W).PosSemidef := by
    simpa [show Wᵀ = W by simp [W, Matrix.transpose_mul]] using psd_transpose_mul W
  have hinner : ((α⁻¹ ^ 2) • ((W + α • (1 : Mat n)) * (W + α • (1 : Mat n))) - 1).PosSemidef := by
    rw [gram_add_smul_sq W α, smul_add, smul_add, smul_smul, smul_smul,
      show α⁻¹ ^ 2 * (2 * α) = 2 * α⁻¹ by field_simp [hα.ne'],
      show α⁻¹ ^ 2 * α ^ 2 = 1 by field_simp [hα.ne'], one_smul, add_sub_cancel_right]
    exact (hWW.smul (sq_nonneg _)).add (hW.smul (by positivity))
  simpa only [Matrix.mul_one] using ridge_loewner_trace_le X_train hS hα hinner

/-- For `S.PosSemidef`, `0 ≤ tr(S H Hᵀ)`. -/
theorem trace_cov_mul_ridgeH_mul_transpose_nonneg {p n : ℕ}
    (X_train : Matrix (Fin p) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (α : ℝ) :
    0 ≤ (S * (ridgeH X_train α * (ridgeH X_train α)ᵀ)).trace :=
  trace_mul_nonneg_of_posSemidef hS (psd_mul_transpose _)

/-- Uniform deterministic bound `tr(S H Hᵀ) ≤ p α⁻¹ tr(S)` for all `X_train`, `S.PosSemidef`,
and `0 < α`. -/
theorem trace_cov_mul_ridgeH_mul_transpose_le {p n : ℕ}
    (X_train : Matrix (Fin p) (Fin n) ℝ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (S * (ridgeH X_train α * (ridgeH X_train α)ᵀ)).trace ≤ (p : ℝ) * α⁻¹ * S.trace := by
  set W : Mat n := X_trainᵀ * X_train
  have hW : W.PosSemidef := psd_transpose_mul X_train
  have hWW : (W * W).PosSemidef := by
    simpa [show Wᵀ = W by simp [W, Matrix.transpose_mul]] using psd_transpose_mul W
  have hinner : (α⁻¹ • ((W + α • (1 : Mat n)) * (W + α • (1 : Mat n))) - W).PosSemidef := by
    have hdiff : α⁻¹ • ((W + α • (1 : Mat n)) * (W + α • (1 : Mat n))) - W =
        α⁻¹ • (W * W) + W + α • (1 : Mat n) := by
      rw [gram_add_smul_sq W α, smul_add, smul_add, smul_smul, smul_smul,
        show α⁻¹ * (2 * α) = 2 by field_simp [hα.ne'],
        show α⁻¹ * α ^ 2 = α by field_simp [hα.ne'],
        show (2 : ℝ) • W = W + W from two_smul ℝ W]; abel
    rw [hdiff]
    exact ((hWW.smul (inv_nonneg.2 hα.le)).add hW).add (Matrix.PosSemidef.one.smul hα.le)
  rw [ridgeH_mul_transpose, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc (p : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [W, Matrix.mul_assoc] using ridge_loewner_trace_le X_train hS hα hinner)
    (Nat.cast_nonneg p)

private lemma condTrain_traces_nonneg {p n : ℕ} {S : Mat n} (hS : S.PosSemidef)
    (X : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) :
    0 ≤ (S * (ridgeG X α * (ridgeG X α)ᵀ)).trace ∧
      0 ≤ (S * (ridgeH X α * (ridgeH X α)ᵀ)).trace ∧
      0 ≤ ((S * (ridgeG X α * (ridgeG X α)ᵀ)) ^ 2).trace ∧
      0 ≤ ((S * (ridgeH X α * (ridgeH X α)ᵀ)) ^ 2).trace ∧
      0 ≤ (S * (ridgeG X α * (ridgeG X α)ᵀ) * S * (ridgeH X α * (ridgeH X α)ᵀ)).trace := by
  refine ⟨trace_cov_mul_ridgeG_mul_transpose_nonneg X hS α,
    trace_cov_mul_ridgeH_mul_transpose_nonneg X hS α, ?_, ?_,
    (trace_prod_psd_bounds hS (psd_mul_transpose _) (psd_mul_transpose _)).1⟩
  · rw [sq, ← Matrix.mul_assoc]
    exact (trace_prod_psd_bounds hS (psd_mul_transpose _) (psd_mul_transpose _)).1
  · rw [sq, ← Matrix.mul_assoc]
    exact (trace_prod_psd_bounds hS (psd_mul_transpose _) (psd_mul_transpose _)).1

/-- Nonnegativity of `integrityMetricConditionalTrain` for every `X_train` and `S.PosSemidef`. -/
theorem integrityMetricConditionalTrain_nonneg {p n : ℕ} (q : ℕ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (X_train : Matrix (Fin p) (Fin n) ℝ) (α c σ : ℝ) :
    0 ≤ integrityMetricConditionalTrain q S X_train α c σ := by
  rw [integrityMetricConditionalTrain_def]; dsimp only
  obtain ⟨htG, htH, htG2, htH2, htGH⟩ := condTrain_traces_nonneg hS X_train α
  positivity

private lemma continuous_ridgeG {p n : ℕ} {α : ℝ} (hα : 0 < α) :
    Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦ ridgeG X α) := by
  have hM : Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦ Xᵀ * X + α • (1 : Mat n)) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).add continuous_const
  have hdet : ∀ X : Matrix (Fin p) (Fin n) ℝ, (Xᵀ * X + α • (1 : Mat n)).det ≠ 0 := fun X ↦
    isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram_add_smul_one X hα))
  have hrw : (fun X : Matrix (Fin p) (Fin n) ℝ ↦ ridgeG X α) =
      fun X ↦ ((Xᵀ * X + α • (1 : Mat n)).det)⁻¹ • (Xᵀ * X + α • (1 : Mat n)).adjugate := by
    ext X; rw [ridgeG_def, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hrw]; exact (hM.matrix_det.inv₀ hdet).smul hM.matrix_adjugate

private lemma continuous_ridgeH {p n : ℕ} {α : ℝ} (hα : 0 < α) :
    Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦ ridgeH X α) := by
  simp only [ridgeH_def]
  exact (continuous_const (y := Real.sqrt (p : ℝ))).smul
    ((continuous_ridgeG (p := p) (n := n) hα).matrix_mul continuous_id.matrix_transpose)

/-- Integrability of `integrityMetricConditionalTrain` with respect to `gaussianMatrixMeasure p S`
for all `p, q, S.PosSemidef, 0 < α`. -/
theorem integrable_integrityMetricConditionalTrain {p n : ℕ} (q : ℕ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (c σ : ℝ) :
    Integrable (fun X_train ↦ integrityMetricConditionalTrain q S X_train α c σ)
      (gaussianMatrixMeasure p S) := by
  have hcontG : Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦
      S * (ridgeG X α * (ridgeG X α)ᵀ)) :=
    continuous_const.matrix_mul
      ((continuous_ridgeG hα).matrix_mul (continuous_ridgeG hα).matrix_transpose)
  have hcontH : Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦
      S * (ridgeH X α * (ridgeH X α)ᵀ)) :=
    continuous_const.matrix_mul
      ((continuous_ridgeH hα).matrix_mul (continuous_ridgeH hα).matrix_transpose)
  have hcont : Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦
      integrityMetricConditionalTrain q S X α c σ) := by
    simp only [integrityMetricConditionalTrain_def]
    have htG := hcontG.matrix_trace; have htH := hcontH.matrix_trace
    have htG2 := (hcontG.pow 2).matrix_trace; have htH2 := (hcontH.pow 2).matrix_trace
    have htGH : Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦
        (S * (ridgeG X α * (ridgeG X α)ᵀ) * S * (ridgeH X α * (ridgeH X α)ᵀ)).trace) := by
      simpa only [Matrix.mul_assoc] using (hcontG.matrix_mul hcontH).matrix_trace
    fun_prop
  set mG : ℝ := α⁻¹ ^ 2 * S.trace; set mH : ℝ := (p : ℝ) * α⁻¹ * S.trace
  set B : ℝ := ((q : ℝ) ^ 2)⁻¹ * (
      c ^ 4 * (α ^ 4 * ((q : ℝ) ^ 2 * mG ^ 2 + 2 * (q : ℝ) * mG ^ 2)) +
      2 * c ^ 4 * (α ^ 4 * ((q : ℝ) * mG ^ 2 + (q : ℝ) * ((q : ℝ) + 1) * mG ^ 2)) +
      σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2 * mH ^ 2 + 2 * (q : ℝ) * mH ^ 2)) +
      2 * σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) * mH ^ 2 + (q : ℝ) * ((q : ℝ) + 1) * mH ^ 2)) +
      2 * σ ^ 4 * (q : ℝ) +
      2 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 *
        ((q : ℝ) ^ 2 * mG * mH + 2 * (q : ℝ) * (mG * mH))) +
      4 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 *
        ((q : ℝ) * mG * mH + (q : ℝ) * ((q : ℝ) + 1) * (mG * mH))) +
      4 * c ^ 2 * σ ^ 2 * (α ^ 2 * ((q : ℝ) * mG)) + 4 * σ ^ 4 * ((p : ℝ)⁻¹ * ((q : ℝ) * mH)))
  refine Integrable.of_bound hcont.aestronglyMeasurable B (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_of_nonneg (integrityMetricConditionalTrain_nonneg q hS X α c σ),
    integrityMetricConditionalTrain_def]
  dsimp only [B]
  have hG0 := trace_cov_mul_ridgeG_mul_transpose_nonneg X hS α
  have hG1 : (S * (ridgeG X α * (ridgeG X α)ᵀ)).trace ≤ mG :=
    trace_cov_mul_ridgeG_mul_transpose_le X hS hα
  have hH0 := trace_cov_mul_ridgeH_mul_transpose_nonneg X hS α
  have hH1 : (S * (ridgeH X α * (ridgeH X α)ᵀ)).trace ≤ mH :=
    trace_cov_mul_ridgeH_mul_transpose_le X hS hα
  have hmG : 0 ≤ mG := hG0.trans hG1
  have hG2_le : ((S * (ridgeG X α * (ridgeG X α)ᵀ)) ^ 2).trace ≤ mG ^ 2 := by
    rw [sq, ← Matrix.mul_assoc, sq]
    exact ((trace_prod_psd_bounds hS (psd_mul_transpose _) (psd_mul_transpose _)).2).trans
      (mul_le_mul hG1 hG1 hG0 hmG)
  have hH2_le : ((S * (ridgeH X α * (ridgeH X α)ᵀ)) ^ 2).trace ≤ mH ^ 2 := by
    rw [sq, ← Matrix.mul_assoc, sq]
    exact ((trace_prod_psd_bounds hS (psd_mul_transpose _) (psd_mul_transpose _)).2).trans
      (mul_le_mul hH1 hH1 hH0 (hH0.trans hH1))
  have hGH_le : (S * (ridgeG X α * (ridgeG X α)ᵀ) * S *
      (ridgeH X α * (ridgeH X α)ᵀ)).trace ≤ mG * mH :=
    ((trace_prod_psd_bounds hS (psd_mul_transpose _) (psd_mul_transpose _)).2).trans
      (mul_le_mul hG1 hH1 hH0 hmG)
  gcongr

/-! ### 3. Tonelli/Fubini agreement between joint and iterated Integrity Metric -/

private lemma integrable_norm_pow_four_multivariateGaussian {d : ℕ} (S : Mat d) :
    Integrable (fun x : EVec d ↦ ‖x‖ ^ 4) (multivariateGaussian 0 S) := by
  have hmem : MemLp (id : EVec d → EVec d) 4 (multivariateGaussian 0 S) :=
    IsGaussian.memLp_id (multivariateGaussian 0 S) 4 (by norm_num)
  simpa using hmem.integrable_norm_pow (by norm_num)

private lemma integrable_integrityMetricLoss_paramNoise {p q n : ℕ}
    (X_train : Matrix (Fin p) (Fin n) ℝ) (X_test : Matrix (Fin q) (Fin n) ℝ) (α c σ : ℝ) :
    Integrable (fun z : EVec n × (EVec p × EVec q) ↦
      integrityMetricLoss X_train X_test α σ z.1.ofLp z.2.1.ofLp z.2.2.ofLp)
      (paramNoiseMeasure n p q c) := by
  set A := ridgeA X_train X_test α; set B := ridgeB X_train X_test α
  have hcont : Continuous (fun z : EVec n × (EVec p × EVec q) ↦
      integrityMetricLoss X_train X_test α σ z.1.ofLp z.2.1.ofLp z.2.2.ofLp) := by
    simp only [integrityMetricLoss_eq, vecNormSq_def, dotProduct]; fun_prop
  let LA : EVec n →L[ℝ] EVec q := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let LB : EVec p →L[ℝ] EVec q := (Matrix.toEuclideanLin B).toContinuousLinearMap
  set M0 : ℝ := max 1 (max ‖LA‖ (max (|σ| * ‖LB‖) |σ|))
  have hM0_nn : 0 ≤ M0 := le_trans zero_le_one (le_max_left _ _)
  set K : ℝ := 2 * (((q : ℝ)⁻¹) ^ 2 * 27 * M0 ^ 4 + σ ^ 4)
  let dom : EVec n × (EVec p × EVec q) → ℝ :=
    fun z ↦ K * (1 + ‖z.1‖ ^ 4 + ‖z.2.1‖ ^ 4 + ‖z.2.2‖ ^ 4)
  have hdom : Integrable dom (paramNoiseMeasure n p q c) := by
    rw [paramNoiseMeasure_def]
    exact ((((integrable_const 1).add
      ((integrable_norm_pow_four_multivariateGaussian _).comp_fst _)).add
      (((integrable_norm_pow_four_multivariateGaussian _).comp_fst _).comp_snd _)).add
      (((integrable_norm_pow_four_multivariateGaussian _).comp_snd _).comp_snd _)).const_mul K
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [integrityMetricLoss_eq, Real.norm_of_nonneg (sq_nonneg _)]
  have hvec_eq : vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp) =
      ‖LA z.1 + σ • LB z.2.1 - σ • z.2.2‖ ^ 2 := by
    rw [vecNormSq_eq_sum_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [LA, LB, Matrix.toEuclideanLin, Matrix.toLin'_apply, Real.norm_eq_abs, sq_abs]
  have hnorm_le : ‖LA z.1 + σ • LB z.2.1 - σ • z.2.2‖ ≤ M0 * (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) := by
    have hLA : ‖LA z.1‖ ≤ M0 * ‖z.1‖ := (LA.le_opNorm z.1).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (norm_nonneg _))
    have hLB : ‖σ • LB z.2.1‖ ≤ M0 * ‖z.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |σ| * ‖LB z.2.1‖ ≤ |σ| * (‖LB‖ * ‖z.2.1‖) :=
            mul_le_mul_of_nonneg_left (LB.le_opNorm _) (abs_nonneg _)
        _ = (|σ| * ‖LB‖) * ‖z.2.1‖ := (mul_assoc _ _ _).symm
        _ ≤ M0 * ‖z.2.1‖ := mul_le_mul_of_nonneg_right
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
            (norm_nonneg _)
    have hσz : ‖σ • z.2.2‖ ≤ M0 * ‖z.2.2‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        (norm_nonneg _)
    have htri : ‖LA z.1 + σ • LB z.2.1 - σ • z.2.2‖ ≤ ‖LA z.1‖ + ‖σ • LB z.2.1‖ + ‖σ • z.2.2‖ := by
      calc ‖LA z.1 + σ • LB z.2.1 - σ • z.2.2‖
          ≤ ‖LA z.1 + σ • LB z.2.1‖ + ‖σ • z.2.2‖ := norm_sub_le _ _
        _ ≤ ‖LA z.1‖ + ‖σ • LB z.2.1‖ + ‖σ • z.2.2‖ := by gcongr; exact norm_add_le _ _
    linarith
  have hpow4 : (vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp)) ^ 2 ≤
      27 * M0 ^ 4 * (‖z.1‖ ^ 4 + ‖z.2.1‖ ^ 4 + ‖z.2.2‖ ^ 4) := by
    rw [hvec_eq, ← pow_mul]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 4
    have h2 : (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ 2 ≤ 3 * (‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) := by
      nlinarith [sq_nonneg (‖z.1‖ - ‖z.2.1‖), sq_nonneg (‖z.1‖ - ‖z.2.2‖),
        sq_nonneg (‖z.2.1‖ - ‖z.2.2‖)]
    have h3 : (‖z.1‖ ^ 2 + ‖z.2.1‖ ^ 2 + ‖z.2.2‖ ^ 2) ^ 2 ≤
        3 * (‖z.1‖ ^ 4 + ‖z.2.1‖ ^ 4 + ‖z.2.2‖ ^ 4) := by
      nlinarith [sq_nonneg (‖z.1‖ ^ 2 - ‖z.2.1‖ ^ 2), sq_nonneg (‖z.1‖ ^ 2 - ‖z.2.2‖ ^ 2),
        sq_nonneg (‖z.2.1‖ ^ 2 - ‖z.2.2‖ ^ 2)]
    have h4 : (‖z.1‖ + ‖z.2.1‖ + ‖z.2.2‖) ^ 4 ≤ 27 * (‖z.1‖ ^ 4 + ‖z.2.1‖ ^ 4 + ‖z.2.2‖ ^ 4) := by
      have := pow_le_pow_left₀ (by positivity) h2 2; nlinarith
    rw [mul_pow] at h1
    change ‖LA z.1 + σ • LB z.2.1 - σ • z.2.2‖ ^ 4 ≤ _
    nlinarith [pow_nonneg hM0_nn 4]
  have hmain : ((q : ℝ)⁻¹ * vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp) -
      σ ^ 2) ^ 2 ≤ 2 * (((q : ℝ)⁻¹) ^ 2 *
        (vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp)) ^ 2 + σ ^ 4) := by
    nlinarith [sq_nonneg ((q : ℝ)⁻¹ * vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) -
      σ • z.2.2.ofLp) + σ ^ 2)]
  have h1 : ((q : ℝ)⁻¹) ^ 2 *
      (vecNormSq (A *ᵥ z.1.ofLp + σ • (B *ᵥ z.2.1.ofLp) - σ • z.2.2.ofLp)) ^ 2 ≤
      ((q : ℝ)⁻¹) ^ 2 * 27 * M0 ^ 4 * (1 + ‖z.1‖ ^ 4 + ‖z.2.1‖ ^ 4 + ‖z.2.2‖ ^ 4) := by
    have := mul_le_mul_of_nonneg_left hpow4 (sq_nonneg ((q : ℝ)⁻¹))
    have hM4 : 0 ≤ ((q : ℝ)⁻¹) ^ 2 * 27 * M0 ^ 4 := by positivity
    nlinarith
  have h2 : σ ^ 4 ≤ σ ^ 4 * (1 + ‖z.1‖ ^ 4 + ‖z.2.1‖ ^ 4 + ‖z.2.2‖ ^ 4) := by
    nlinarith [sq_nonneg (σ ^ 2), pow_nonneg (norm_nonneg z.1) 4,
      pow_nonneg (norm_nonneg z.2.1) 4, pow_nonneg (norm_nonneg z.2.2) 4]
  dsimp only [dom, K]; linarith

private lemma trace_smul_mul_le {q n d : ℕ} (X : Matrix (Fin q) (Fin n) ℝ)
    (K : Matrix (Fin n) (Fin d) ℝ) (s : ℝ) :
    ((s • (X * K))ᵀ * (s • (X * K))).trace ≤ (s ^ 2 * (K * Kᵀ).trace) * (Xᵀ * X).trace := by
  have heq : ((s • (X * K))ᵀ * (s • (X * K))).trace = s ^ 2 * ((K * Kᵀ) * (Xᵀ * X)).trace := by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      ← sq, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [Matrix.mul_assoc Kᵀ Xᵀ, Matrix.trace_mul_comm Kᵀ, ← Matrix.mul_assoc Xᵀ X,
      Matrix.mul_assoc (Xᵀ * X) K Kᵀ, Matrix.trace_mul_comm (Xᵀ * X) (K * Kᵀ)]
  rw [heq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (trace_mul_le_of_posSemidef (psd_mul_transpose K) (psd_transpose_mul X)) (sq_nonneg s)

private lemma integrable_integrityMetricConditionalAB_test {p q n : ℕ}
    (X_train : Matrix (Fin p) (Fin n) ℝ) {S : Mat n} {α : ℝ} (hα : 0 < α) (hp : 0 < p)
    (c σ : ℝ) :
    Integrable (fun X_test : Matrix (Fin q) (Fin n) ℝ ↦
      integrityMetricConditionalAB q c σ (ridgeA X_train X_test α) (ridgeB X_train X_test α))
      (gaussianMatrixMeasure q S) := by
  have hcont : Continuous (fun X_test : Matrix (Fin q) (Fin n) ℝ ↦
      integrityMetricConditionalAB q c σ (ridgeA X_train X_test α) (ridgeB X_train X_test α)) := by
    have hcA : Continuous (fun X_test : Matrix (Fin q) (Fin n) ℝ ↦ ridgeA X_train X_test α) := by
      simp only [ridgeA_def]; fun_prop
    have hcB : Continuous (fun X_test : Matrix (Fin q) (Fin n) ℝ ↦ ridgeB X_train X_test α) := by
      simp only [ridgeB_def]; fun_prop
    simp only [integrityMetricConditionalAB_def]; fun_prop
  let sym1 : SymMat n := ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.1 Matrix.isHermitian_one⟩
  have hmem2 : MemLp (fun W : SymMat n ↦ ((sym1 : Mat n) * (W : Mat n)).trace) 2
      (wishartGramMeasure q S) := by
    simpa using memLp_trace_mul_wishartGramMeasure sym1 S q 2
  have hintW1 : Integrable (fun W : SymMat n ↦ (W : Mat n).trace) (wishartGramMeasure q S) := by
    simpa [sym1] using hmem2.integrable one_le_two
  have hintW2 : Integrable (fun W : SymMat n ↦ (W : Mat n).trace ^ 2) (wishartGramMeasure q S) := by
    have hm : Integrable (fun W : SymMat n ↦ ((sym1 : Mat n) * (W : Mat n)).trace *
        ((sym1 : Mat n) * (W : Mat n)).trace) (wishartGramMeasure q S) := hmem2.integrable_mul hmem2
    simpa only [sym1, Matrix.one_mul, sq] using hm
  have hlaw := (hasGaussianRows_id_gaussianMatrixMeasure q S).hasLaw_wishartGram
  have hint1 : Integrable (fun X_test : Matrix (Fin q) (Fin n) ℝ ↦ (X_testᵀ * X_test).trace)
      (gaussianMatrixMeasure q S) := by
    rw [← hlaw.map_eq] at hintW1
    exact ((integrable_map_measure hintW1.aestronglyMeasurable hlaw.aemeasurable).1 hintW1).congr
      (Filter.Eventually.of_forall fun X ↦ by
        dsimp only [Function.comp, id_eq]; rw [coe_wishartGram_matrixRow])
  have hint2 : Integrable (fun X_test : Matrix (Fin q) (Fin n) ℝ ↦ (X_testᵀ * X_test).trace ^ 2)
      (gaussianMatrixMeasure q S) := by
    rw [← hlaw.map_eq] at hintW2
    exact ((integrable_map_measure hintW2.aestronglyMeasurable hlaw.aemeasurable).1 hintW2).congr
      (Filter.Eventually.of_forall fun X ↦ by
        dsimp only [Function.comp, id_eq]; rw [coe_wishartGram_matrixRow])
  set G := ridgeG X_train α; set H := ridgeH X_train α
  set g0 : ℝ := α ^ 2 * (G * Gᵀ).trace; set h0 : ℝ := (p : ℝ)⁻¹ * (H * Hᵀ).trace
  have hg0_nn : 0 ≤ g0 := mul_nonneg (sq_nonneg α) (by
    simpa using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one (psd_mul_transpose G))
  have hh0_nn : 0 ≤ h0 := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) (by
    simpa using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one (psd_mul_transpose H))
  set C0 : ℝ := 3 * c ^ 4 * g0 ^ 2 + 3 * σ ^ 4 * h0 ^ 2 + 2 * σ ^ 4 * (q : ℝ) +
    6 * c ^ 2 * σ ^ 2 * g0 * h0 + 4 * c ^ 2 * σ ^ 2 * g0 + 4 * σ ^ 4 * h0
  let dom : Matrix (Fin q) (Fin n) ℝ → ℝ := fun X_test ↦
    ((q : ℝ) ^ 2)⁻¹ * (C0 * (1 + (X_testᵀ * X_test).trace + (X_testᵀ * X_test).trace ^ 2))
  have hdom : Integrable dom (gaussianMatrixMeasure q S) :=
    ((((integrable_const 1).add hint1).add hint2).const_mul C0).const_mul (((q : ℝ) ^ 2)⁻¹)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun X_test ↦ ?_)
  set A := ridgeA X_train X_test α; set B := ridgeB X_train X_test α; set W := X_testᵀ * X_test
  have hWtr_nn : 0 ≤ W.trace := by
    simpa using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one (psd_transpose_mul X_test)
  have htrA_nn : 0 ≤ (Aᵀ * A).trace := by
    simpa using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one (psd_transpose_mul A)
  have htrB_nn : 0 ≤ (Bᵀ * B).trace := by
    simpa using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one (psd_transpose_mul B)
  have htrA2_nn : 0 ≤ ((Aᵀ * A) ^ 2).trace := by
    rw [sq]; exact trace_mul_nonneg_of_posSemidef (psd_transpose_mul A) (psd_transpose_mul A)
  have htrB2_nn : 0 ≤ ((Bᵀ * B) ^ 2).trace := by
    rw [sq]; exact trace_mul_nonneg_of_posSemidef (psd_transpose_mul B) (psd_transpose_mul B)
  have htrAB_nn : 0 ≤ (Bᵀ * A * Aᵀ * B).trace := by
    rw [show Bᵀ * A * Aᵀ * B = (Aᵀ * B)ᵀ * (Aᵀ * B) by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]]
    simpa using trace_mul_nonneg_of_posSemidef Matrix.PosSemidef.one (psd_transpose_mul (Aᵀ * B))
  rw [Real.norm_of_nonneg (by rw [integrityMetricConditionalAB_def]; positivity),
    integrityMetricConditionalAB_def]
  have htrA_le : (Aᵀ * A).trace ≤ g0 * W.trace := by
    rw [show A = -α • (X_test * G) from ridgeA_eq_neg_smul_mul_ridgeG X_train X_test hα]
    simpa only [neg_sq] using trace_smul_mul_le X_test G (-α)
  have htrB_le : (Bᵀ * B).trace ≤ h0 * W.trace := by
    rw [show B = (Real.sqrt (p : ℝ))⁻¹ • (X_test * H) from
      ridgeB_eq_inv_sqrt_smul_mul_ridgeH X_train X_test α hp]
    simpa only [inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)] using
      trace_smul_mul_le X_test H (Real.sqrt (p : ℝ))⁻¹
  have htrA2_le : ((Aᵀ * A) ^ 2).trace ≤ (Aᵀ * A).trace ^ 2 := by
    rw [sq, sq]; exact trace_mul_le_of_posSemidef (psd_transpose_mul A) (psd_transpose_mul A)
  have htrB2_le : ((Bᵀ * B) ^ 2).trace ≤ (Bᵀ * B).trace ^ 2 := by
    rw [sq, sq]; exact trace_mul_le_of_posSemidef (psd_transpose_mul B) (psd_transpose_mul B)
  have htrAB_le : (Bᵀ * A * Aᵀ * B).trace ≤ (Aᵀ * A).trace * (Bᵀ * B).trace := by
    rw [Matrix.trace_mul_comm (Bᵀ * A * Aᵀ) B,
      show B * (Bᵀ * A * Aᵀ) = (B * Bᵀ) * (A * Aᵀ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm (B * Bᵀ) (A * Aᵀ)]
    have h1 := trace_mul_le_of_posSemidef (psd_mul_transpose A) (psd_mul_transpose B)
    rwa [Matrix.trace_mul_comm A Aᵀ, Matrix.trace_mul_comm B Bᵀ] at h1
  have htrAsq : (Aᵀ * A).trace ^ 2 ≤ g0 ^ 2 * W.trace ^ 2 := by
    have := pow_le_pow_left₀ htrA_nn htrA_le 2; rwa [mul_pow] at this
  have htrBsq : (Bᵀ * B).trace ^ 2 ≤ h0 ^ 2 * W.trace ^ 2 := by
    have := pow_le_pow_left₀ htrB_nn htrB_le 2; rwa [mul_pow] at this
  have htrAB_prod : (Aᵀ * A).trace * (Bᵀ * B).trace ≤ g0 * h0 * W.trace ^ 2 :=
    (mul_le_mul htrA_le htrB_le htrB_nn (mul_nonneg hg0_nn hWtr_nn)).trans_eq (by ring)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb1 := mul_le_mul_of_nonneg_left htrAsq (show 0 ≤ c ^ 4 by positivity)
  have hb2 := mul_le_mul_of_nonneg_left (htrA2_le.trans htrAsq) (show 0 ≤ 2 * c ^ 4 by positivity)
  have hb3 := mul_le_mul_of_nonneg_left htrBsq (show 0 ≤ σ ^ 4 by positivity)
  have hb4 := mul_le_mul_of_nonneg_left (htrB2_le.trans htrBsq) (show 0 ≤ 2 * σ ^ 4 by positivity)
  have hb5 := mul_le_mul_of_nonneg_left htrAB_prod (show 0 ≤ 2 * c ^ 2 * σ ^ 2 by positivity)
  have hb6 := mul_le_mul_of_nonneg_left (htrAB_le.trans htrAB_prod)
    (show 0 ≤ 4 * c ^ 2 * σ ^ 2 by positivity)
  have hb7 := mul_le_mul_of_nonneg_left htrA_le (show 0 ≤ 4 * c ^ 2 * σ ^ 2 by positivity)
  have hb8 := mul_le_mul_of_nonneg_left htrB_le (show 0 ≤ 4 * σ ^ 4 by positivity)
  have hC1 : 0 ≤ 3 * c ^ 4 * g0 ^ 2 := by positivity
  have hC2 : 0 ≤ 3 * σ ^ 4 * h0 ^ 2 := by positivity
  have hC3 : 0 ≤ 2 * σ ^ 4 * (q : ℝ) := by positivity
  have hC4 : 0 ≤ 6 * c ^ 2 * σ ^ 2 * g0 * h0 := by positivity
  have hC5 : 0 ≤ 4 * c ^ 2 * σ ^ 2 * g0 := by positivity
  have hC6 : 0 ≤ 4 * σ ^ 4 * h0 := by positivity
  dsimp only [C0]; nlinarith [sq_nonneg W.trace]

private lemma mp_joint_to_iterated {m p n : ℕ} (hp : p ≤ m) (S : Mat n) (c : ℝ) :
    MeasurePreserving
      (fun ω : Matrix (Fin m) (Fin n) ℝ × (EVec n × EVec m) ↦
        (trainRows hp ω.1, (testRows hp ω.1,
          (ω.2.1, (WithLp.toLp 2 (trainVec hp ω.2.2.ofLp),
            WithLp.toLp 2 (testVec hp ω.2.2.ofLp))))))
      (jointModelMeasure m n S c)
      ((gaussianMatrixMeasure p S).prod
        ((gaussianMatrixMeasure (m - p) S).prod (paramNoiseMeasure n p (m - p) c))) := by
  rw [jointModelMeasure_def, paramNoiseMeasure_def]
  exact (measurePreserving_prodAssoc _ _ _).comp
    ((measurePreserving_trainRows_testRows hp S).prod
      ((MeasurePreserving.id _).prod (measurePreserving_trainVec_testVec hp)))

private lemma integrable_and_integral_iterated {m p n : ℕ} (hp : 0 < p) (hpm : p < m)
    {S : Mat n} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (c σ : ℝ) :
    let q := m - p
    let ν := (gaussianMatrixMeasure p S).prod
      ((gaussianMatrixMeasure q S).prod (paramNoiseMeasure n p q c))
    let L : Matrix (Fin p) (Fin n) ℝ × (Matrix (Fin q) (Fin n) ℝ ×
        (EVec n × (EVec p × EVec q))) → ℝ :=
      fun y ↦ integrityMetricLoss y.1 y.2.1 α σ y.2.2.1.ofLp y.2.2.2.1.ofLp y.2.2.2.2.ofLp
    Integrable L ν ∧ (∫ y, L y ∂ν) = integrityMetric p q S α c σ := by
  intro q ν L
  have hq : q ≠ 0 := by omega
  have : SecondCountableTopology (Matrix (Fin p) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin p → Fin n → ℝ))
  have : SecondCountableTopology (Matrix (Fin q) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin q → Fin n → ℝ))
  have hcontL : Continuous L := by
    have hc : Continuous (fun y : Matrix (Fin p) (Fin n) ℝ × (Matrix (Fin q) (Fin n) ℝ ×
        (EVec n × (EVec p × EVec q))) ↦
        testResidual y.1 y.2.1 α σ y.2.2.1.ofLp y.2.2.2.1.ofLp y.2.2.2.2.ofLp) := by
      have hG : Continuous (fun y : Matrix (Fin p) (Fin n) ℝ × (Matrix (Fin q) (Fin n) ℝ ×
          (EVec n × (EVec p × EVec q))) ↦ ridgeG y.1 α) :=
        (continuous_ridgeG hα).comp continuous_fst
      simp only [testResidual_def, ridgeEstimator_def, trainResponse_def, testResponse_def]
      fun_prop
    simp only [L, integrityMetricLoss_def, vecNormSq_def, dotProduct]; fun_prop
  have hL_nn : ∀ y, 0 ≤ L y := fun _ ↦ sq_nonneg _
  have hlint : ∫⁻ y, ENNReal.ofReal (L y) ∂ν =
      ENNReal.ofReal (integrityMetric p q S α c σ) := by
    have hmeasL : Measurable (fun y ↦ ENNReal.ofReal (L y)) :=
      (ENNReal.continuous_ofReal.comp hcontL).measurable
    rw [lintegral_prod _ hmeasL.aemeasurable]
    have hstep1 (X₁ : Matrix (Fin p) (Fin n) ℝ) :
        (∫⁻ y₂, ENNReal.ofReal (L (X₁, y₂))
          ∂((gaussianMatrixMeasure q S).prod (paramNoiseMeasure n p q c))) =
        ENNReal.ofReal (integrityMetricConditionalTrain q S X₁ α c σ) := by
      have hmeas₂ : Measurable (fun y₂ : Matrix (Fin q) (Fin n) ℝ ×
          (EVec n × (EVec p × EVec q)) ↦ ENNReal.ofReal (L (X₁, y₂))) :=
        (ENNReal.continuous_ofReal.comp
          (hcontL.comp (continuous_const.prodMk continuous_id))).measurable
      rw [lintegral_prod _ hmeas₂.aemeasurable]
      have hinner (X₂ : Matrix (Fin q) (Fin n) ℝ) :
          (∫⁻ z, ENNReal.ofReal (L (X₁, (X₂, z))) ∂paramNoiseMeasure n p q c) =
          ENNReal.ofReal (integrityMetricConditionalAB q c σ
            (ridgeA X₁ X₂ α) (ridgeB X₁ X₂ α)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_integrityMetricLoss_paramNoise X₁ X₂ α c σ)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
          expect_integrityMetricLoss_eq_integrityMetricConditionalAB hq X₁ X₂ α c σ]
      simp_rw [hinner]
      have hAB_nn (X₂ : Matrix (Fin q) (Fin n) ℝ) :
          0 ≤ integrityMetricConditionalAB q c σ (ridgeA X₁ X₂ α) (ridgeB X₁ X₂ α) := by
        rw [← expect_integrityMetricLoss_eq_integrityMetricConditionalAB hq X₁ X₂ α c σ]
        exact integral_nonneg fun _ ↦ sq_nonneg _
      have htr_eq := expect_integrityMetricConditionalAB_eq_integrityMetricConditionalTrain
        X₁ (hasGaussianRows_id_gaussianMatrixMeasure q S) hS hα hp c σ
      dsimp only [id_eq] at htr_eq
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_integrityMetricConditionalAB_test X₁ hα hp c σ)
        (Filter.Eventually.of_forall hAB_nn), htr_eq]
    simp_rw [hstep1]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_integrityMetricConditionalTrain q hS hα c σ)
      (Filter.Eventually.of_forall fun X₁ ↦ integrityMetricConditionalTrain_nonneg q hS X₁ α c σ),
      integrityMetric_eq_expect_integrityMetricConditionalTrain p q hS hα hp hq c σ]
  have hIM_nn : 0 ≤ integrityMetric p q S α c σ := by
    rw [integrityMetric_eq_expect_integrityMetricConditionalTrain p q hS hα hp hq c σ]
    exact integral_nonneg fun X₁ ↦ integrityMetricConditionalTrain_nonneg q hS X₁ α c σ
  have hintL : Integrable L ν := by
    refine ⟨hcontL.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      show (fun y ↦ ‖L y‖ₑ) = fun y ↦ ENNReal.ofReal (L y) from
        funext fun y ↦ Real.eNorm_eq_ofReal (hL_nn y), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hintL, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hintL (Filter.Eventually.of_forall hL_nn)
  rw [hlint] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hL_nn) hIM_nn).1 hof

/-- Integrability of the single-matrix Integrity Metric loss under `jointModelMeasure m n S c`. -/
theorem integrable_fullIntegrityMetricLoss {m p n : ℕ} (hp : 0 < p) (hpm : p < m)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (c σ : ℝ) :
    Integrable
      (fun ω ↦ fullIntegrityMetricLoss (le_of_lt hpm) ω.1 α σ ω.2.1.ofLp ω.2.2.ofLp)
      (jointModelMeasure m n S c) := by
  have hcomp := (mp_joint_to_iterated (le_of_lt hpm) S c).integrable_comp_of_integrable
    (integrable_and_integral_iterated hp hpm hS hα c σ).1
  convert hcomp using 1
  ext ω
  exact fullIntegrityMetricLoss_eq_integrityMetricLoss (le_of_lt hpm) ω.1 α σ ω.2.1.ofLp ω.2.2.ofLp

/-- Equivalence between the single-space joint Integrity Metric `jointIntegrityMetric` and the
iterated `integrityMetric`. -/
theorem jointIntegrityMetric_eq_integrityMetric {m p n : ℕ} (hp : 0 < p) (hpm : p < m)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (c σ : ℝ) :
    jointIntegrityMetric m p (le_of_lt hpm) S α c σ = integrityMetric p (m - p) S α c σ := by
  have hmp := mp_joint_to_iterated (le_of_lt hpm) S c
  have hbase := integrable_and_integral_iterated hp hpm hS hα c σ
  rw [jointIntegrityMetric_def]
  have hfun (ω : Matrix (Fin m) (Fin n) ℝ × (EVec n × EVec m)) :
      fullIntegrityMetricLoss (le_of_lt hpm) ω.1 α σ ω.2.1.ofLp ω.2.2.ofLp =
        integrityMetricLoss (trainRows (le_of_lt hpm) ω.1) (testRows (le_of_lt hpm) ω.1) α σ
          ω.2.1.ofLp (WithLp.toLp 2 (trainVec (le_of_lt hpm) ω.2.2.ofLp)).ofLp
          (WithLp.toLp 2 (testVec (le_of_lt hpm) ω.2.2.ofLp)).ofLp :=
    fullIntegrityMetricLoss_eq_integrityMetricLoss (le_of_lt hpm) ω.1 α σ ω.2.1.ofLp ω.2.2.ofLp
  simp_rw [hfun]
  have hmap := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hbase.1.aestronglyMeasurable)
  rw [hmp.map_eq] at hmap
  exact hmap.symm.trans hbase.2

/-- On any probability space `(Ω, P)` where `(X, (b, ε))` has law `jointModelMeasure m n S c`, the
expected single-matrix Integrity Metric loss equals `integrityMetric p (m - p) S α c σ`. -/
theorem expect_fullIntegrityMetricLoss_eq_integrityMetric {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m p n : ℕ} (hp : 0 < p) (hpm : p < m) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (c σ : ℝ)
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} {b : Ω → EuclideanSpace ℝ (Fin n)}
    {ε : Ω → EuclideanSpace ℝ (Fin m)}
    (hLaw : HasLaw (fun ω ↦ (X ω, (b ω, ε ω))) (jointModelMeasure m n S c) P) :
    ∫ ω, fullIntegrityMetricLoss (le_of_lt hpm) (X ω) α σ (b ω).ofLp (ε ω).ofLp ∂P =
      integrityMetric p (m - p) S α c σ :=
  (hLaw.integral_comp
    (integrable_fullIntegrityMetricLoss hp hpm hS hα c σ).aestronglyMeasurable).trans
    (jointIntegrityMetric_eq_integrityMetric hp hpm hS hα c σ)

/-- Constructing `HasLaw (fun ω ↦ (X ω, (b ω, ε ω))) (jointModelMeasure m n S c) P` from
`HasGaussianRows P X S`, marginal Gaussian laws for `b` and `ε`, and mutual independence. -/
theorem hasLaw_jointModelMeasure_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    {X : Ω → Matrix (Fin m) (Fin n) ℝ} {b : Ω → EuclideanSpace ℝ (Fin n)}
    {ε : Ω → EuclideanSpace ℝ (Fin m)}
    (hX : HasGaussianRows P X S)
    (hb : HasLaw b (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))) P)
    (hε : HasLaw ε (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)) P)
    (hX_ind : IndepFun X (fun ω ↦ (b ω, ε ω)) P)
    (hbε_ind : IndepFun b ε P) :
    HasLaw (fun ω ↦ (X ω, (b ω, ε ω))) (jointModelMeasure m n S c) P := by
  have : IsProbabilityMeasure P := ⟨by
    have := Measure.map_apply_of_aemeasurable hb.aemeasurable MeasurableSet.univ
    rw [hb.map_eq, Set.preimage_univ, measure_univ] at this; exact this.symm⟩
  have hX_law : HasLaw X (gaussianMatrixMeasure m S) P := by
    have hmap := (hasLaw_map measurable_rowsToMatrix.aemeasurable).comp
      ((iIndepFun_iff_hasLaw_pi_pi hX.1).1 hX.2)
    have hcomp : rowsToMatrix ∘ (fun ω r ↦ matrixRow (X ω) r) = X := by ext ω r j; rfl
    rw [hcomp, ← gaussianMatrixMeasure_def] at hmap; exact hmap
  rw [jointModelMeasure_def]
  exact (indepFun_iff_hasLaw_prodMk_prod hX_law
    ((indepFun_iff_hasLaw_prodMk_prod hb hε).1 hbε_ind)).1 hX_ind

/-! ### 4. Lower bounds on `integrityMetric` -/

/-- Universal test-size lower bound `2 σ⁴ / q ≤ integrityMetric p q S α c σ`. -/
theorem two_mul_pow_four_div_le_integrityMetric {n p q : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q) (c σ : ℝ) :
    2 * σ ^ 4 / (q : ℝ) ≤ integrityMetric p q S α c σ := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [integrityMetric_eq_expect_integrityMetricConditionalTrain p q hS hα hp hq.ne' c σ,
    ← show (∫ _ : Matrix (Fin p) (Fin n) ℝ, 2 * σ ^ 4 / (q : ℝ) ∂gaussianMatrixMeasure p S) =
      2 * σ ^ 4 / (q : ℝ) by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]]
  refine integral_mono (integrable_const _) (integrable_integrityMetricConditionalTrain q hS hα c σ)
    fun X ↦ ?_
  rw [integrityMetricConditionalTrain_def]; dsimp only
  obtain ⟨htG, htH, htG2, htH2, htGH⟩ := condTrain_traces_nonneg hS X α
  rw [show 2 * σ ^ 4 / (q : ℝ) = ((q : ℝ) ^ 2)⁻¹ * (2 * σ ^ 4 * (q : ℝ)) by field_simp [hqR.ne']]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set tG := (S * (ridgeG X α * (ridgeG X α)ᵀ)).trace
  set tH := (S * (ridgeH X α * (ridgeH X α)ᵀ)).trace
  set tG2 := ((S * (ridgeG X α * (ridgeG X α)ᵀ)) ^ 2).trace
  set tH2 := ((S * (ridgeH X α * (ridgeH X α)ᵀ)) ^ 2).trace
  set tGH := (S * (ridgeG X α * (ridgeG X α)ᵀ) * S * (ridgeH X α * (ridgeH X α)ᵀ)).trace
  have : 0 ≤ c ^ 4 * (α ^ 4 * ((q : ℝ) ^ 2 * tG ^ 2 + 2 * (q : ℝ) * tG2)) +
      2 * c ^ 4 * (α ^ 4 * ((q : ℝ) * tG ^ 2 + (q : ℝ) * ((q : ℝ) + 1) * tG2)) +
      σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2 * tH ^ 2 + 2 * (q : ℝ) * tH2)) +
      2 * σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) * tH ^ 2 + (q : ℝ) * ((q : ℝ) + 1) * tH2)) +
      2 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 * ((q : ℝ) ^ 2 * tG * tH + 2 * (q : ℝ) * tGH)) +
      4 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 *
        ((q : ℝ) * tG * tH + (q : ℝ) * ((q : ℝ) + 1) * tGH)) +
      4 * c ^ 2 * σ ^ 2 * (α ^ 2 * ((q : ℝ) * tG)) + 4 * σ ^ 4 * ((p : ℝ)⁻¹ * ((q : ℝ) * tH)) := by
    positivity
  linarith

private lemma inv_p_mul_trace_ridgeH_eq {n p : ℕ} (X : Matrix (Fin p) (Fin n) ℝ)
    (S : Mat n) {α : ℝ} (hα : 0 < α) (hp : 0 < p) :
    (p : ℝ)⁻¹ * (S * (ridgeH X α * (ridgeH X α)ᵀ)).trace =
      (S * (Xᵀ * X) * (Xᵀ * X + α • (1 : Mat n))⁻¹ ^ 2).trace := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rw [ridgeH_mul_transpose, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hpR, one_mul, ridgeG_transpose, ridgeG_mul_gram_eq_gram_mul_ridgeG X hα,
    Matrix.mul_assoc (Xᵀ * X), ← sq, ← Matrix.mul_assoc, ridgeG_def]

private lemma integrable_sq_trace_gram_ridgeResolventSq {n p : ℕ} (hp : 0 < p)
    {S : Mat n} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α) :
    Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦
      ((S * (Xᵀ * X) * (Xᵀ * X + α • (1 : Mat n))⁻¹ ^ 2).trace) ^ 2)
      (gaussianMatrixMeasure p S) := by
  have hcont : Continuous (fun X : Matrix (Fin p) (Fin n) ℝ ↦
      ((S * (Xᵀ * X) * (Xᵀ * X + α • (1 : Mat n))⁻¹ ^ 2).trace) ^ 2) := by
    have hG := continuous_ridgeG (p := p) (n := n) hα; simp_rw [← ridgeG_def]; fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable ((α⁻¹ * S.trace) ^ 2)
    (Filter.Eventually.of_forall fun X ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← inv_p_mul_trace_ridgeH_eq X S hα hp]
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  refine pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg p))
      (trace_cov_mul_ridgeH_mul_transpose_nonneg X hS α)) ?_ 2
  calc (p : ℝ)⁻¹ * (S * (ridgeH X α * (ridgeH X α)ᵀ)).trace
      ≤ (p : ℝ)⁻¹ * ((p : ℝ) * α⁻¹ * S.trace) :=
        mul_le_mul_of_nonneg_left (trace_cov_mul_ridgeH_mul_transpose_le X hS hα)
          (inv_nonneg.2 (Nat.cast_nonneg p))
    _ = α⁻¹ * S.trace := by field_simp [hpR]

/-- Training-noise variance lower bound on `integrityMetric p q S α c σ`, independent of `q`. -/
theorem sigma_pow_four_mul_expect_sq_trace_le_integrityMetric {n p q : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : 0 < α)
    (hp : 0 < p) (hq : 0 < q) (c σ : ℝ) :
    σ ^ 4 * (∫ X, ((S * (Xᵀ * X) *
      (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2
        ∂gaussianMatrixMeasure p S) ≤
      integrityMetric p q S α c σ := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [integrityMetric_eq_expect_integrityMetricConditionalTrain p q hS hα hp hq.ne' c σ,
    ← integral_const_mul]
  refine integral_mono
    ((integrable_sq_trace_gram_ridgeResolventSq hp hS hα).const_mul (σ ^ 4))
    (integrable_integrityMetricConditionalTrain q hS hα c σ) fun X ↦ ?_
  rw [integrityMetricConditionalTrain_def]; dsimp only
  obtain ⟨htG, htH, htG2, htH2, htGH⟩ := condTrain_traces_nonneg hS X α
  rw [← inv_p_mul_trace_ridgeH_eq X S hα hp]
  set tG := (S * (ridgeG X α * (ridgeG X α)ᵀ)).trace
  set tH := (S * (ridgeH X α * (ridgeH X α)ᵀ)).trace
  set tG2 := ((S * (ridgeG X α * (ridgeG X α)ᵀ)) ^ 2).trace
  set tH2 := ((S * (ridgeH X α * (ridgeH X α)ᵀ)) ^ 2).trace
  set tGH := (S * (ridgeG X α * (ridgeG X α)ᵀ) * S * (ridgeH X α * (ridgeH X α)ᵀ)).trace
  rw [show σ ^ 4 * ((p : ℝ)⁻¹ * tH) ^ 2 =
      ((q : ℝ) ^ 2)⁻¹ * (σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2 * tH ^ 2))) by
    field_simp [hqR.ne']]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have : 0 ≤ c ^ 4 * (α ^ 4 * ((q : ℝ) ^ 2 * tG ^ 2 + 2 * (q : ℝ) * tG2)) +
      2 * c ^ 4 * (α ^ 4 * ((q : ℝ) * tG ^ 2 + (q : ℝ) * ((q : ℝ) + 1) * tG2)) +
      σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * (2 * (q : ℝ) * tH2)) +
      2 * σ ^ 4 * (((p : ℝ) ^ 2)⁻¹ * ((q : ℝ) * tH ^ 2 + (q : ℝ) * ((q : ℝ) + 1) * tH2)) +
      2 * σ ^ 4 * (q : ℝ) +
      2 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 * ((q : ℝ) ^ 2 * tG * tH + 2 * (q : ℝ) * tGH)) +
      4 * c ^ 2 * σ ^ 2 * ((p : ℝ)⁻¹ * α ^ 2 *
        ((q : ℝ) * tG * tH + (q : ℝ) * ((q : ℝ) + 1) * tGH)) +
      4 * c ^ 2 * σ ^ 2 * (α ^ 2 * ((q : ℝ) * tG)) + 4 * σ ^ 4 * ((p : ℝ)⁻¹ * ((q : ℝ) * tH)) := by
    positivity
  linarith

private lemma isOpenPosMeasure_pi_fin {k : ℕ} {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] [μ.IsOpenPosMeasure] :
    (Measure.pi fun _ : Fin k ↦ μ).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ ↦ ?_⟩
  rcases (isOpen_pi_iff.1 hU) x hx with ⟨I, s, hs, hsub⟩
  let t : Fin k → Set E := fun i ↦ if i ∈ I then s i else Set.univ
  have ht_open : ∀ i, IsOpen (t i) := fun i ↦ by
    dsimp only [t]; split_ifs with hi
    · exact (hs i hi).1
    · exact isOpen_univ
  have ht_mem : ∀ i, x i ∈ t i := fun i ↦ by
    dsimp only [t]; split_ifs with hi
    · exact (hs i hi).2
    · trivial
  have hbox_sub : Set.univ.pi t ⊆ U := fun y hy ↦ hsub fun i hi ↦ by
    have := hy i (Set.mem_univ i)
    rwa [show t i = s i from ite_eq_left_iff.mpr fun h ↦ (h hi).elim] at this
  have hne : (Measure.pi fun _ : Fin k ↦ μ) (Set.univ.pi t) ≠ 0 := by
    rw [Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (ht_open i).measure_ne_zero μ ⟨x i, ht_mem i⟩
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hne) (measure_mono hbox_sub))

/-- For a positive-definite covariance matrix `S`, `gaussianMatrixMeasure p S` gives positive
measure to every nonempty open set. -/
theorem isOpenPosMeasure_gaussianMatrixMeasure (p : ℕ) {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (gaussianMatrixMeasure p S).IsOpenPosMeasure := by
  have hG1 : (gaussianReal 0 1).IsOpenPosMeasure := ⟨fun U hU hne ↦ by
    rw [gaussianReal_apply 0 one_ne_zero U]; intro hzero
    have hae := (lintegral_eq_zero_iff (measurable_gaussianPDF 0 1)).1 hzero
    have hfalse : ∀ᵐ _x ∂(volume.restrict U), False :=
      hae.mono fun x hx ↦ (gaussianPDF_pos 0 one_ne_zero x).ne' hx
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hU.measure_ne_zero volume hne hfalse⟩
  have hpi1 := isOpenPosMeasure_pi_fin (k := n) (gaussianReal 0 1)
  have hstd : (stdGaussian (EVec n)).IsOpenPosMeasure := by
    rw [← map_pi_eq_stdGaussian]
    exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective 2)
  have hsqrt_unit : IsUnit (CFC.sqrt S) := by
    have hRR := CFC.sqrt_mul_sqrt_self S (Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef)
    have hdet : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by rw [← Matrix.det_mul, hRR]
    have hne : (CFC.sqrt S).det ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hdet
      exact (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det S).1 hS.isUnit)) hdet.symm
    exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne)
  have hmv : (multivariateGaussian 0 S).IsOpenPosMeasure := by
    rw [multivariateGaussian]
    let L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
    have hsurj : Function.Surjective (fun x : EVec n ↦ (0 : EVec n) + L x) := fun y ↦ by
      refine ⟨toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ y, ?_⟩
      have hmul : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hsqrt_unit)
      have hcomp : L (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹ y) =
          (L * toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)⁻¹) y := rfl
      dsimp only; rw [zero_add, hcomp, ← map_mul, hmul, map_one]; rfl
    exact (continuous_const.add L.continuous).isOpenPosMeasure_map hsurj
  have hpi2 := isOpenPosMeasure_pi_fin (k := p) (multivariateGaussian 0 S)
  rw [gaussianMatrixMeasure_def]
  exact continuous_rowsToMatrix.isOpenPosMeasure_map fun M ↦ ⟨matrixRow M, by ext r j; rfl⟩

/-- Strict positivity of the training-noise variance expectation for `0 < n`, `0 < p`, `S.PosDef`,
and `0 < α`. -/
theorem pos_expect_sq_trace_gram_ridgeResolventSq {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) :
    0 < ∫ X, ((S * (Xᵀ * X) *
      (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace) ^ 2
        ∂gaussianMatrixMeasure p S := by
  let f : Matrix (Fin p) (Fin n) ℝ → ℝ := fun X ↦
    ((S * (Xᵀ * X) * (Xᵀ * X + α • (1 : Mat n))⁻¹ ^ 2).trace) ^ 2
  have hcont : Continuous f := by
    have hG := continuous_ridgeG (p := p) (n := n) hα
    dsimp only [f]; simp_rw [← ridgeG_def]; fun_prop
  have hint := integrable_sq_trace_gram_ridgeResolventSq hp hS.posSemidef hα
  let r0 : Fin p := ⟨0, hp⟩; let i0 : Fin n := ⟨0, hn⟩
  let X0 : Matrix (Fin p) (Fin n) ℝ := Matrix.single r0 i0 1
  have hgram0 : X0ᵀ * X0 = Matrix.diagonal (fun i : Fin n ↦ if i = i0 then (1 : ℝ) else 0) := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single r0]
    · simp only [X0, Matrix.transpose_apply, Matrix.single, Matrix.diagonal, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; by_cases hi : i = i0 <;> simp [hi, eq_comm]
      · simp only [ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
        by_cases hi : i = i0
        · subst hi; simp [hij]
        · simp [eq_comm, hi]
    · intro r _ hr
      simp [X0, Matrix.transpose_apply, Matrix.single, Ne.symm hr]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hreg0 : X0ᵀ * X0 + α • (1 : Mat n) =
      Matrix.diagonal (fun i : Fin n ↦ if i = i0 then 1 + α else α) := by
    rw [hgram0]; ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : i = i0 <;> simp [hi]
    · simp [hij]
  have hinv0 : (X0ᵀ * X0 + α • (1 : Mat n))⁻¹ =
      Matrix.diagonal (fun i : Fin n ↦ if i = i0 then (1 + α)⁻¹ else α⁻¹) := by
    rw [hreg0]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i0
      · simp [hi, mul_inv_cancel₀ (by linarith : (1 : ℝ) + α ≠ 0)]
      · simp [hi, mul_inv_cancel₀ hα.ne']
    · simp [hij]
  have hprod0 : (X0ᵀ * X0) * (X0ᵀ * X0 + α • (1 : Mat n))⁻¹ ^ 2 =
      Matrix.diagonal (fun i : Fin n ↦ if i = i0 then (1 + α)⁻¹ ^ 2 else 0) := by
    rw [hinv0, hgram0, sq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; by_cases hi : i = i0 <;> simp [hi, sq]
  have hf0_pos : 0 < f X0 := by
    have htr0 : (S * (X0ᵀ * X0) * (X0ᵀ * X0 + α • (1 : Mat n))⁻¹ ^ 2).trace =
        S i0 i0 * (1 + α)⁻¹ ^ 2 := by
      rw [Matrix.mul_assoc, hprod0]; simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    have hSii : 0 < S i0 i0 := hS.diag_pos
    exact sq_pos_of_pos (by rw [htr0]; positivity)
  let U : Set (Matrix (Fin p) (Fin n) ℝ) := {X | f X0 / 2 < f X}
  have hU_open : IsOpen U := isOpen_lt continuous_const hcont
  have hU_ne : U.Nonempty := ⟨X0, show f X0 / 2 < f X0 by linarith⟩
  have : (gaussianMatrixMeasure p S).IsOpenPosMeasure :=
    isOpenPosMeasure_gaussianMatrixMeasure p hS
  have hμU_pos : 0 < (gaussianMatrixMeasure p S).real U :=
    ENNReal.toReal_pos (hU_open.measure_ne_zero _ hU_ne) (measure_ne_top _ _)
  have h1 : 0 < (f X0 / 2) * (gaussianMatrixMeasure p S).real U := by positivity
  have h2 : (f X0 / 2) * (gaussianMatrixMeasure p S).real U ≤
      ∫ X in U, f X ∂gaussianMatrixMeasure p S := by
    rw [← show ∫ _X in U, f X0 / 2 ∂gaussianMatrixMeasure p S =
        (f X0 / 2) * (gaussianMatrixMeasure p S).real U by
      rw [setIntegral_const, smul_eq_mul, mul_comm]]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
      hint.integrableOn hU_open.measurableSet fun _ hX ↦ le_of_lt hX
  exact lt_of_lt_of_le h1 (h2.trans
    (setIntegral_le_integral hint (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)))

/-- Uniform positive lower bound on `integrityMetric p q S α c σ` over all `1 ≤ p ≤ P₀` and
all `0 < q`. -/
theorem exists_pos_lower_bound_integrityMetric_le {n : ℕ} (hn : 0 < n) (P₀ : ℕ)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α c σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ p q : ℕ, 1 ≤ p → p ≤ P₀ → 0 < q →
      δ₀ ≤ integrityMetric p q S α c σ := by
  by_cases hP : P₀ = 0
  · exact ⟨1, zero_lt_one, fun _ _ hp1 hp0 _ ↦ by omega⟩
  · have hne : (Finset.Icc 1 P₀).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.pos_of_ne_zero hP⟩⟩
    let g : ℕ → ℝ := fun p ↦
      σ ^ 4 * ∫ X, ((S * (Xᵀ * X) * (Xᵀ * X + α • (1 : Mat n))⁻¹ ^ 2).trace) ^ 2
        ∂gaussianMatrixMeasure p S
    refine ⟨(Finset.Icc 1 P₀).inf' hne g, ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      exact fun p hp ↦ mul_pos (pow_pos hσ 4)
        (pos_expect_sq_trace_gram_ridgeResolventSq hn (Finset.mem_Icc.1 hp).1 hS hα)
    · exact fun p q hp1 hp0 hq ↦
        (Finset.inf'_le g (Finset.mem_Icc.2 ⟨hp1, hp0⟩)).trans
          (sigma_pow_four_mul_expect_sq_trace_le_integrityMetric hS.posSemidef hα hp1 hq c σ)

end Papers.arxiv_2504_19231

end
