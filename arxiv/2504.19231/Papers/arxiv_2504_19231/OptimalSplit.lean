module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import Papers.arxiv_2504_19231.RidgeTraceAsymptotics
public import Papers.arxiv_2504_19231.IntegrityMetric
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# Optimal Ridge Regression Train/Test Split and Asymptotics (Theorem 6 and Section 4)
Formalizes the leading rational approximation of the Integrity Metric from Lemma 5, its derivative
polynomial, the two-term asymptotic optimal training set size `p*(m)`, the training-to-testing
ratio limit (Theorem 6, `sn-article.tex` lines 128–134, 247–256, 299–310), and the eight concrete
computational parameter regimes of Figures 1 and 2 (`sn-article.tex` lines 312–377) in Alexander
Dubbs, *Test Set Sizing for the Ridge Regression* (`arXiv:2504.19231v2`), under standard Lean
axioms.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2504_19231
open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped Asymptotics ENNReal NNReal MatrixOrder Topology
/-! ### 1. Leading rational approximation of the Integrity Metric and Lemma 5 plug-in -/
/-- Leading rational approximation `f(m, p)` of the Integrity Metric obtained by plugging the
leading values of Lemma 5 Equations (5)–(12) into Equation (14) (`sn-article.tex` lines 299–300). -/
def integrityMetricLeading (n : ℕ) (σ m p : ℝ) : ℝ :=
  σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2) / p ^ 2 + 2 * (n : ℝ) * ((n : ℝ) + 2) / ((m - p) * p ^ 2) +
    4 * (n : ℝ) / ((m - p) * p) + 2 / (m - p))
/-- Definitional unfolding of `integrityMetricLeading`. -/
theorem integrityMetricLeading_def (n : ℕ) (σ m p : ℝ) :
    integrityMetricLeading n σ m p =
      σ ^ 4 * ((n : ℝ) * ((n : ℝ) + 2) / p ^ 2 +
        2 * (n : ℝ) * ((n : ℝ) + 2) / ((m - p) * p ^ 2) +
        4 * (n : ℝ) / ((m - p) * p) + 2 / (m - p)) := rfl
/-- Leading rational approximation of the Integrity Metric parameterized by training size `p`
and test size `q = m - p` (`sn-article.tex` lines 299–300). -/
def integrityMetricLeadingPQ (n : ℕ) (σ : ℝ) (p q : ℕ) : ℝ :=
  integrityMetricLeading n σ ((p : ℝ) + (q : ℝ)) (p : ℝ)
/-- Definitional unfolding of `integrityMetricLeadingPQ`. -/
theorem integrityMetricLeadingPQ_def (n : ℕ) (σ : ℝ) (p q : ℕ) :
    integrityMetricLeadingPQ n σ p q =
      integrityMetricLeading n σ ((p : ℝ) + (q : ℝ)) (p : ℝ) := rfl
private def imComb (p q : ℝ) (α c σ : ℝ) (v5 v6 v7 v8 v9 v10 v11 v12 : ℝ) : ℝ :=
  (q ^ 2)⁻¹ * (c ^ 4 * (α ^ 4 * (q ^ 2 * v7 + 2 * q * v6)) +
    2 * c ^ 4 * (α ^ 4 * (q * v7 + q * (q + 1) * v6)) +
    σ ^ 4 * ((p ^ 2)⁻¹ * (q ^ 2 * v10 + 2 * q * v9)) +
    2 * σ ^ 4 * ((p ^ 2)⁻¹ * (q * v10 + q * (q + 1) * v9)) + 2 * σ ^ 4 * q +
    2 * c ^ 2 * σ ^ 2 * (p⁻¹ * α ^ 2 * (q ^ 2 * v12 + 2 * q * v11)) +
    4 * c ^ 2 * σ ^ 2 * (p⁻¹ * α ^ 2 * (q * v12 + q * (q + 1) * v11)) +
    4 * c ^ 2 * σ ^ 2 * (α ^ 2 * (q * v5)) + 4 * σ ^ 4 * (p⁻¹ * (q * v8)))
private lemma ridgeG_mul_transpose_eq_sq {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) (α : ℝ) :
    ridgeG X α * (ridgeG X α)ᵀ = (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 := by
  rw [ridgeG_transpose, ← sq, ridgeG_def]
private lemma ridgeG_comm_gram {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) {α : ℝ} (hα : 0 < α) :
    ridgeG X α * (Xᵀ * X) = (Xᵀ * X) * ridgeG X α := by
  have h1 := eq_add_of_sub_eq (ridgeG_mul_gram_sub_one X hα)
  have h2 := congrArg Matrix.transpose h1
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ridgeG_transpose,
    Matrix.transpose_add, Matrix.transpose_smul, ridgeG_transpose, Matrix.transpose_one] at h2
  exact h1.trans h2.symm
private lemma ridgeH_mul_transpose_eq {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℝ) {α : ℝ}
    (hα : 0 < α) : ridgeH X α * (ridgeH X α)ᵀ =
      (p : ℝ) • ((Xᵀ * X) * (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2) := by
  rw [ridgeH_mul_transpose, ridgeG_comm_gram X hα, ridgeG_transpose,
    Matrix.mul_assoc (Xᵀ * X), ← sq, ridgeG_def]
private lemma imComb_leading (n : ℕ) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (α c σ : ℝ) :
    imComb p q α c σ 0 0 0 (n : ℝ) (n : ℝ) ((n : ℝ) ^ 2) 0 0 =
      integrityMetricLeading n σ (p + q) p := by
  unfold imComb integrityMetricLeading; rw [show p + q - p = q by ring]; field_simp [hp, hq]; ring
private lemma imComb_sub_leading (n : ℕ) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (α c σ : ℝ)
    (v5 v6 v7 v8 v9 v10 v11 v12 : ℝ) :
    imComb p q α c σ v5 v6 v7 v8 v9 v10 v11 v12 -
      imComb p q α c σ 0 0 0 (n : ℝ) (n : ℝ) ((n : ℝ) ^ 2) 0 0 =
      ((p ^ 0)⁻¹ * (q ^ 0)⁻¹ * (c ^ 4 * α ^ 4 + 2 * c ^ 4 * α ^ 4 * q⁻¹) * v7 +
        (p ^ 0)⁻¹ * (q ^ 0)⁻¹ * (2 * c ^ 4 * α ^ 4 + 4 * c ^ 4 * α ^ 4 * q⁻¹) * v6) +
      ((p ^ 2)⁻¹ * (q ^ 0)⁻¹ * (σ ^ 4 + 2 * σ ^ 4 * q⁻¹) * (v10 - (n : ℝ) ^ 2) +
        (p ^ 2)⁻¹ * (q ^ 0)⁻¹ * (2 * σ ^ 4 + 4 * σ ^ 4 * q⁻¹) * (v9 - (n : ℝ))) +
      ((p ^ 1)⁻¹ * (q ^ 0)⁻¹ *
          (2 * c ^ 2 * σ ^ 2 * α ^ 2 + 4 * c ^ 2 * σ ^ 2 * α ^ 2 * q⁻¹) * v12 +
        (p ^ 1)⁻¹ * (q ^ 0)⁻¹ *
          (4 * c ^ 2 * σ ^ 2 * α ^ 2 + 8 * c ^ 2 * σ ^ 2 * α ^ 2 * q⁻¹) * v11) +
      ((p ^ 0)⁻¹ * (q ^ 1)⁻¹ * (4 * c ^ 2 * σ ^ 2 * α ^ 2 + 0 * q⁻¹) * v5 +
        (p ^ 1)⁻¹ * (q ^ 1)⁻¹ * (4 * σ ^ 4 + 0 * q⁻¹) * (v8 - (n : ℝ))) := by
  unfold imComb; simp only [pow_zero, pow_one, inv_one, one_mul, zero_mul, add_zero]
  field_simp [hp, hq]; ring
private lemma integrityMetricConditionalTrain_eq_imComb {p q n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin p) (Fin n) ℝ) {α : ℝ} (hα : 0 < α) (c σ : ℝ) :
    let W := Xᵀ * X; let G2 := (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2
    integrityMetricConditionalTrain q S X α c σ =
      imComb (p : ℝ) (q : ℝ) α c σ (S * G2).trace ((S * G2) ^ 2).trace ((S * G2).trace ^ 2)
        ((p : ℝ) * (S * W * G2).trace) ((p : ℝ) ^ 2 * ((S * W * G2) ^ 2).trace)
        ((p : ℝ) ^ 2 * ((S * W * G2).trace ^ 2)) ((p : ℝ) * (S * G2 * S * W * G2).trace)
        ((p : ℝ) * ((S * G2).trace * (S * W * G2).trace)) := by
  intro W G2; rw [integrityMetricConditionalTrain_def]; unfold imComb; dsimp only
  rw [ridgeG_mul_transpose_eq_sq, ridgeH_mul_transpose_eq X hα]
  have hW : Xᵀ * X = W := rfl; have hG2 : (W + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 = G2 := rfl
  rw [hW, hG2]
  have h1 : (S * (p : ℝ) • (W * G2)).trace = (p : ℝ) * (S * W * G2).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc S W G2]
  have h2 : ((S * (p : ℝ) • (W * G2)) ^ 2).trace = (p : ℝ) ^ 2 * ((S * W * G2) ^ 2).trace := by
    rw [Matrix.mul_smul, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      smul_eq_mul, ← sq, ← sq, ← Matrix.mul_assoc S W G2]
  have h3 : (S * G2 * S * (p : ℝ) • (W * G2)).trace = (p : ℝ) * (S * G2 * S * W * G2).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc (S * G2 * S) W G2]
  rw [h1, h2, h3]; ring
private lemma continuous_gram_ridgeResolventSq {p n : ℕ} {α : ℝ} (hα : 0 < α) :
    Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦
      (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2 := by
  let M (X : Matrix (Fin p) (Fin n) ℝ) := Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hM : Continuous M :=
    ((continuous_id.matrix_transpose).matrix_mul continuous_id).add continuous_const
  have hdet (X : Matrix (Fin p) (Fin n) ℝ) : (M X).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram_add_smul_one X hα)).ne_zero
  have hinv : Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦ (M X)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hM.matrix_det.inv₀ hdet).smul hM.matrix_adjugate
  exact hinv.pow 2
private lemma ae_posDef_gram_gaussianMatrixMeasure {p n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hp : n ≤ p) :
    ∀ᵐ X : Matrix (Fin p) (Fin n) ℝ ∂gaussianMatrixMeasure p S, (Xᵀ * X).PosDef := by
  have hlaw := (hasGaussianRows_id_gaussianMatrixMeasure p S).hasLaw_nonsingularWishartMeasure hS hp
  have hae := ae_posDef_nonsingularWishartMeasure (p : ℝ) S
  rw [← hlaw.map_eq, ae_map_iff hlaw.aemeasurable (measurableSet_posDefMatrix n)] at hae
  filter_upwards [hae] with X hX; simpa only [coe_wishartGram_matrixRow, id_eq] using hX
private lemma integrable_of_posDef_bound {p n : ℕ} (k : ℕ) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) (hp : n + 2 * k ≤ p) {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hF_cont : Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦ F (Xᵀ * X)) {C : ℝ}
    (hF_le : ∀ W : Matrix (Fin n) (Fin n) ℝ, W.PosDef → 0 ≤ F W ∧ F W ≤ C * (W⁻¹.trace) ^ k) :
    Integrable (fun X : Matrix (Fin p) (Fin n) ℝ ↦ F (Xᵀ * X)) (gaussianMatrixMeasure p S) := by
  refine (((integrable_and_expect_trace_inv_gram_pow_le
    (hasGaussianRows_id_gaussianMatrixMeasure p S) hS hp).1).const_mul C).mono'
    hF_cont.aestronglyMeasurable ?_
  filter_upwards [ae_posDef_gram_gaussianMatrixMeasure hS (by omega)] with X hW
  have ⟨hnn, hle⟩ := hF_le (Xᵀ * X) hW; rw [Real.norm_of_nonneg hnn]; exact hle
private lemma int_add2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P) :
    Integrable (fun x ↦ f x + g x) P ∧ (∫ x, (f x + g x) ∂P) = (∫ x, f x ∂P) + ∫ x, g x ∂P :=
  ⟨hf.add hg, integral_add hf hg⟩
private lemma integral_integrityMetricConditionalTrain_eq_imComb {p q n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (hp : n + 8 ≤ p)
    (c σ : ℝ) :
    let P := gaussianMatrixMeasure p S
    let G2 (X : Matrix (Fin p) (Fin n) ℝ) := (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2
    (∫ X, integrityMetricConditionalTrain q S X α c σ ∂P) =
      imComb (p : ℝ) (q : ℝ) α c σ (∫ X, (S * G2 X).trace ∂P) (∫ X, ((S * G2 X) ^ 2).trace ∂P)
        (∫ X, ((S * G2 X).trace) ^ 2 ∂P) ((p : ℝ) * ∫ X, (S * (Xᵀ * X) * G2 X).trace ∂P)
        ((p : ℝ) ^ 2 * ∫ X, ((S * (Xᵀ * X) * G2 X) ^ 2).trace ∂P)
        ((p : ℝ) ^ 2 * ∫ X, ((S * (Xᵀ * X) * G2 X).trace) ^ 2 ∂P)
        ((p : ℝ) * ∫ X, (S * G2 X * S * (Xᵀ * X) * G2 X).trace ∂P)
        ((p : ℝ) * ∫ X, (S * G2 X).trace * (S * (Xᵀ * X) * G2 X).trace ∂P) := by
  intro P G2
  have hS_cont : Continuous fun _ : Matrix (Fin p) (Fin n) ℝ ↦ S := continuous_const
  have hW_cont : Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦ Xᵀ * X :=
    (continuous_id.matrix_transpose).matrix_mul continuous_id
  have hG2 : Continuous G2 := continuous_gram_ridgeResolventSq hα
  have hSG2 : Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦ S * G2 X := hS_cont.matrix_mul hG2
  have hSWG2 : Continuous fun X : Matrix (Fin p) (Fin n) ℝ ↦ S * (Xᵀ * X) * G2 X :=
    (hS_cont.matrix_mul hW_cont).matrix_mul hG2
  have i5 := integrable_of_posDef_bound 2 hS (by omega) hSG2.matrix_trace
    (fun _ hW ↦ trace_cov_mul_ridgeResolventSq_bounds hS hW hα)
  have i6 := integrable_of_posDef_bound 4 hS (by omega) (hSG2.pow 2).matrix_trace
    (fun _ hW ↦ trace_sq_cov_mul_ridgeResolventSq_bounds hS hW hα)
  have i7 := integrable_of_posDef_bound 4 hS (by omega) (hSG2.matrix_trace.pow 2)
    (fun _ hW ↦ sq_trace_cov_mul_ridgeResolventSq_bounds hS hW hα)
  have i8 := integrable_of_posDef_bound 1 hS (show n + 2 * 1 ≤ p by omega) hSWG2.matrix_trace
    fun _ hW ↦ by simpa only [pow_one] using trace_cov_mul_gram_mul_ridgeResolventSq_bounds hS hW hα
  have i9 : Integrable (fun X ↦ ((S * (Xᵀ * X) * G2 X) ^ 2).trace) P := by
    refine ((integrable_and_expect_trace_sq_cov_mul_inv_gram
      (hasGaussianRows_id_gaussianMatrixMeasure p S) hS (by omega)).1).mono'
      (hSWG2.pow 2).matrix_trace.aestronglyMeasurable ?_
    filter_upwards [ae_posDef_gram_gaussianMatrixMeasure hS (by omega)] with X hW
    have ⟨hnn, hsub, _⟩ := trace_sq_cov_mul_inv_sub_ridge_bounds hS hW hα
    rw [Real.norm_of_nonneg hnn]; exact sub_nonneg.1 hsub
  have i10 := integrable_of_posDef_bound 2 hS (show n + 2 * 2 ≤ p by omega)
    (hSWG2.matrix_trace.pow 2) (C := S.trace ^ 2) fun W hW ↦ by
      have ⟨hnn, hle⟩ := trace_cov_mul_gram_mul_ridgeResolventSq_bounds hS hW hα
      exact ⟨sq_nonneg _, (pow_le_pow_left₀ hnn hle 2).trans_eq (mul_pow S.trace W⁻¹.trace 2)⟩
  have i11 := integrable_of_posDef_bound 3 hS (by omega)
    (((hSG2.matrix_mul hS_cont).matrix_mul hW_cont).matrix_mul hG2).matrix_trace
    (fun _ hW ↦ trace_cov_mul_ridge_mul_cov_mul_gram_ridge_bounds hS hW hα)
  have i12 := integrable_of_posDef_bound 3 hS (by omega) (hSG2.matrix_trace.mul hSWG2.matrix_trace)
    (fun _ hW ↦ trace_cov_mul_ridge_mul_trace_cov_mul_gram_ridge_bounds hS hW hα)
  simp_rw [integrityMetricConditionalTrain_eq_imComb S _ hα c σ]
  unfold imComb; rw [integral_const_mul]; congr 1
  have u1 := int_add2 (i7.const_mul ((q : ℝ) ^ 2)) (i6.const_mul (2 * (q : ℝ)))
  have u2 := int_add2 (i7.const_mul (q : ℝ)) (i6.const_mul ((q : ℝ) * ((q : ℝ) + 1)))
  have u3 := int_add2 ((i10.const_mul ((p : ℝ) ^ 2)).const_mul ((q : ℝ) ^ 2))
    ((i9.const_mul ((p : ℝ) ^ 2)).const_mul (2 * (q : ℝ)))
  have u4 := int_add2 ((i10.const_mul ((p : ℝ) ^ 2)).const_mul (q : ℝ))
    ((i9.const_mul ((p : ℝ) ^ 2)).const_mul ((q : ℝ) * ((q : ℝ) + 1)))
  have u6 := int_add2 ((i12.const_mul (p : ℝ)).const_mul ((q : ℝ) ^ 2))
    ((i11.const_mul (p : ℝ)).const_mul (2 * (q : ℝ)))
  have u7 := int_add2 ((i12.const_mul (p : ℝ)).const_mul (q : ℝ))
    ((i11.const_mul (p : ℝ)).const_mul ((q : ℝ) * ((q : ℝ) + 1)))
  have t1 := (u1.1.const_mul (α ^ 4)).const_mul (c ^ 4)
  have t2 := (u2.1.const_mul (α ^ 4)).const_mul (2 * c ^ 4)
  have t3 := (u3.1.const_mul (((p : ℝ) ^ 2)⁻¹)).const_mul (σ ^ 4)
  have t4 := (u4.1.const_mul (((p : ℝ) ^ 2)⁻¹)).const_mul (2 * σ ^ 4)
  have t5 : Integrable (fun _ : Matrix (Fin p) (Fin n) ℝ ↦ 2 * σ ^ 4 * (q : ℝ)) P :=
    integrable_const _
  have t6 := (u6.1.const_mul ((p : ℝ)⁻¹ * α ^ 2)).const_mul (2 * c ^ 2 * σ ^ 2)
  have t7 := (u7.1.const_mul ((p : ℝ)⁻¹ * α ^ 2)).const_mul (4 * c ^ 2 * σ ^ 2)
  have t8 := ((i5.const_mul (q : ℝ)).const_mul (α ^ 2)).const_mul (4 * c ^ 2 * σ ^ 2)
  have t9 := (((i8.const_mul (p : ℝ)).const_mul (q : ℝ)).const_mul (p : ℝ)⁻¹).const_mul (4 * σ ^ 4)
  have s2 := int_add2 t1 t2; have s3 := int_add2 s2.1 t3; have s4 := int_add2 s3.1 t4
  have s5 := int_add2 s4.1 t5; have s6 := int_add2 s5.1 t6; have s7 := int_add2 s6.1 t7
  have s8 := int_add2 s7.1 t8; have s9 := int_add2 s8.1 t9
  rw [s9.2, s8.2, s7.2, s6.2, s5.2, s4.2, s3.2, s2.2]
  simp only [integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
    u1.2, u2.2, u3.2, u4.2, u6.2, u7.2]; rfl
private lemma isBigO_inv_pow_three_of_isBigO {q : ℕ → ℕ} (hq : ∀ᶠ p in atTop, p ≤ q p)
    {r : ℕ → ℝ} {a b d : ℕ} (habd : 3 ≤ a + b + d) (A B : ℝ)
    (hr : r =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ d)⁻¹)) :
    (fun p : ℕ ↦ ((p : ℝ) ^ a)⁻¹ * ((q p : ℝ) ^ b)⁻¹ * (A + B * (q p : ℝ)⁻¹) * r p)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹) := by
  obtain ⟨C, hC⟩ := hr.bound; rw [Asymptotics.isBigO_iff]; refine ⟨(|A| + |B|) * |C|, ?_⟩
  filter_upwards [hq, hC, eventually_ge_atTop 1] with p hpq hpC hp1
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  have hqR : (p : ℝ) ≤ q p := by exact_mod_cast hpq
  have hp0 : (0 : ℝ) < p := by linarith
  have hq1 : (1 : ℝ) ≤ q p := hpR.trans hqR
  have hpa : 0 ≤ ((p : ℝ) ^ a)⁻¹ := by positivity
  have hqb : 0 ≤ ((q p : ℝ) ^ b)⁻¹ := by positivity
  have hpd : 0 ≤ ((p : ℝ) ^ d)⁻¹ := by positivity
  have hp3 : 0 ≤ ((p : ℝ) ^ 3)⁻¹ := by positivity
  have hqb_le : ((q p : ℝ) ^ b)⁻¹ ≤ ((p : ℝ) ^ b)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hqR b)
  have hAB : ‖A + B * (q p : ℝ)⁻¹‖ ≤ |A| + |B| := by
    have hq_inv : 0 ≤ (q p : ℝ)⁻¹ := inv_nonneg.2 (by linarith)
    have h1 := norm_add_le A (B * (q p : ℝ)⁻¹)
    rw [norm_mul, Real.norm_of_nonneg hq_inv] at h1; simp only [Real.norm_eq_abs] at h1 ⊢
    linarith [mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hq1) (abs_nonneg B)]
  have hr_le : ‖r p‖ ≤ |C| * ((p : ℝ) ^ d)⁻¹ := by
    rw [Real.norm_of_nonneg hpd] at hpC
    exact hpC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hpd)
  have hpow_le : ((p : ℝ) ^ (a + b + d))⁻¹ ≤ ((p : ℝ) ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hpR habd)
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg hpa, Real.norm_of_nonneg hqb,
    Real.norm_of_nonneg hp3]
  calc ((p : ℝ) ^ a)⁻¹ * ((q p : ℝ) ^ b)⁻¹ * ‖A + B * (q p : ℝ)⁻¹‖ * ‖r p‖
      ≤ ((p : ℝ) ^ a)⁻¹ * ((p : ℝ) ^ b)⁻¹ * (|A| + |B|) * (|C| * ((p : ℝ) ^ d)⁻¹) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hqb_le hpa) hAB
          (norm_nonneg _) (by positivity)) hr_le (norm_nonneg _) (by positivity)
    _ = (|A| + |B|) * |C| * ((p : ℝ) ^ (a + b + d))⁻¹ := by
        rw [pow_add, pow_add, mul_inv, mul_inv]; ring
    _ ≤ (|A| + |B|) * |C| * ((p : ℝ) ^ 3)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
/-- **Asymptotic agreement of the Integrity Metric with its leading rational approximation**
(`sn-article.tex` lines 299–300): For positive-definite covariance `S`, ridge parameter `0 < α`,
and test-set sizes `q p` satisfying `p ≤ q p` for large `p`, plugging Lemma 5 Equations (5)–(12)
into Equation (14) yields
`integrityMetric p (q p) S α c σ - integrityMetricLeadingPQ n σ p (q p) = O(p⁻³)` as `p → ∞`. -/
theorem isBigO_integrityMetric_sub_integrityMetricLeadingPQ {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {α : ℝ} (hα : 0 < α) (c σ : ℝ) {q : ℕ → ℕ} (hq : ∀ᶠ p in atTop, p ≤ q p) :
    (fun p : ℕ ↦ integrityMetric p (q p) S α c σ - integrityMetricLeadingPQ n σ p (q p))
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹) := by
  have hX (p : ℕ) := hasGaussianRows_id_gaussianMatrixMeasure p S
  have h5 := isBigO_inv_pow_three_of_isBigO hq (a := 0) (b := 1) (d := 2) (by omega)
    (4 * c ^ 2 * σ ^ 2 * α ^ 2) 0 (lemma5_eq5_isBigO hS hα hX)
  have h6 := isBigO_inv_pow_three_of_isBigO hq (a := 0) (b := 0) (d := 4) (by omega)
    (2 * c ^ 4 * α ^ 4) (4 * c ^ 4 * α ^ 4) (lemma5_eq6_isBigO hS hα hX)
  have h7 := isBigO_inv_pow_three_of_isBigO hq (a := 0) (b := 0) (d := 4) (by omega)
    (c ^ 4 * α ^ 4) (2 * c ^ 4 * α ^ 4) (lemma5_eq7_isBigO hS hα hX)
  have h8 := isBigO_inv_pow_three_of_isBigO hq (a := 1) (b := 1) (d := 1) (by omega) (4 * σ ^ 4) 0
    (by simpa only [pow_one, id_eq] using lemma5_eq8_isBigO hS hα hX)
  have h9 := isBigO_inv_pow_three_of_isBigO hq (a := 2) (b := 0) (d := 1) (by omega)
    (2 * σ ^ 4) (4 * σ ^ 4) (by simpa only [pow_one, id_eq] using lemma5_eq9_isBigO hS hα hX)
  have h10 := isBigO_inv_pow_three_of_isBigO hq (a := 2) (b := 0) (d := 1) (by omega)
    (σ ^ 4) (2 * σ ^ 4) (by simpa only [pow_one, id_eq] using lemma5_eq10_isBigO hS hα hX)
  have h11 := isBigO_inv_pow_three_of_isBigO hq (a := 1) (b := 0) (d := 2) (by omega)
    (4 * c ^ 2 * σ ^ 2 * α ^ 2) (8 * c ^ 2 * σ ^ 2 * α ^ 2) (lemma5_eq11_isBigO hS hα hX)
  have h12 := isBigO_inv_pow_three_of_isBigO hq (a := 1) (b := 0) (d := 2) (by omega)
    (2 * c ^ 2 * σ ^ 2 * α ^ 2) (4 * c ^ 2 * σ ^ 2 * α ^ 2) (lemma5_eq12_isBigO hS hα hX)
  refine (((h7.add h6).add (h10.add h9)).add ((h12.add h11).add (h5.add h8))).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hq, eventually_ge_atTop (n + 9)] with p hpq hp
  have hp_pos : 0 < p := by omega
  have hq_ne : q p ≠ 0 := by omega
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp_pos.ne'
  have hqR : (q p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq_ne
  rw [integrityMetric_eq_expect_integrityMetricConditionalTrain p (q p) hS.posSemidef hα hp_pos
    hq_ne c σ, integral_integrityMetricConditionalTrain_eq_imComb hS hα (by omega) c σ,
    integrityMetricLeadingPQ, ← imComb_leading n hpR hqR α c σ,
    imComb_sub_leading n hpR hqR α c σ]
  simp only [id_eq]; ring
/-! ### 2. Derivative polynomial `-(m - p)^2 p^5 ∂f/∂p` (`sn-article.tex` lines 300–306) -/
/-- The seven-term leading stationary polynomial of `-(m - p)^2 p^5 ∂f/∂p` displayed in
`sn-article.tex` lines 302–305. -/
def stationaryPolyLeading (n : ℕ) (σ m p : ℝ) : ℝ :=
  4 * m ^ 2 * (n : ℝ) * p ^ 2 * σ ^ 4 + 2 * m ^ 2 * (n : ℝ) ^ 2 * p ^ 2 * σ ^ 4 -
    4 * m * (n : ℝ) * p ^ 3 * σ ^ 4 - 4 * m * (n : ℝ) ^ 2 * p ^ 3 * σ ^ 4 -
    4 * (n : ℝ) * p ^ 4 * σ ^ 4 + 2 * (n : ℝ) ^ 2 * p ^ 4 * σ ^ 4 - 2 * p ^ 5 * σ ^ 4
/-- Definitional unfolding of `stationaryPolyLeading`. -/
theorem stationaryPolyLeading_def (n : ℕ) (σ m p : ℝ) :
    stationaryPolyLeading n σ m p =
      4 * m ^ 2 * (n : ℝ) * p ^ 2 * σ ^ 4 + 2 * m ^ 2 * (n : ℝ) ^ 2 * p ^ 2 * σ ^ 4 -
        4 * m * (n : ℝ) * p ^ 3 * σ ^ 4 - 4 * m * (n : ℝ) ^ 2 * p ^ 3 * σ ^ 4 -
        4 * (n : ℝ) * p ^ 4 * σ ^ 4 + 2 * (n : ℝ) ^ 2 * p ^ 4 * σ ^ 4 - 2 * p ^ 5 * σ ^ 4 := rfl
/-- The lower-order polynomial term (`L.O.T.`) in `-(m - p)^2 p^5 ∂f/∂p` arising from the
`2 n (n + 2) / ((m - p) p^2)` term of `integrityMetricLeading` (`sn-article.tex` line 305). -/
def stationaryPolyLOT (n : ℕ) (σ m p : ℝ) : ℝ :=
  2 * (n : ℝ) * ((n : ℝ) + 2) * (2 * m - 3 * p) * p ^ 2 * σ ^ 4
/-- Definitional unfolding of `stationaryPolyLOT`. -/
theorem stationaryPolyLOT_def (n : ℕ) (σ m p : ℝ) :
    stationaryPolyLOT n σ m p =
      2 * (n : ℝ) * ((n : ℝ) + 2) * (2 * m - 3 * p) * p ^ 2 * σ ^ 4 := rfl
/-- Exact `HasDerivAt` formula for `p ↦ integrityMetricLeading n σ m p` when `p ≠ 0` and
`m - p ≠ 0` (`sn-article.tex` lines 301–306). -/
theorem hasDerivAt_integrityMetricLeading (n : ℕ) (σ m p : ℝ) (hp : p ≠ 0) (hmp : m - p ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ integrityMetricLeading n σ m x)
      (-(stationaryPolyLeading n σ m p + stationaryPolyLOT n σ m p) / ((m - p) ^ 2 * p ^ 5)) p := by
  have hd_id : HasDerivAt (fun x : ℝ ↦ x) 1 p := hasDerivAt_id' p
  have hd_mp : HasDerivAt (fun x : ℝ ↦ m - x) (0 - 1) p := (hasDerivAt_const p m).sub hd_id
  have hd_p2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) ((2 : ℕ) * p ^ (2 - 1) * 1) p := hd_id.pow 2
  have hd_mp2 : HasDerivAt (fun x : ℝ ↦ (m - x) * x ^ 2)
      ((0 - 1) * p ^ 2 + (m - p) * ((2 : ℕ) * p ^ (2 - 1) * 1)) p := hd_mp.mul hd_p2
  have hd_mp1 : HasDerivAt (fun x : ℝ ↦ (m - x) * x)
      ((0 - 1) * p + (m - p) * 1) p := hd_mp.mul hd_id
  have hp2 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  have h1 := (hasDerivAt_const p ((n : ℝ) * ((n : ℝ) + 2))).div hd_p2 hp2
  have h2 := (hasDerivAt_const p (2 * (n : ℝ) * ((n : ℝ) + 2))).div hd_mp2 (mul_ne_zero hmp hp2)
  have h3 := (hasDerivAt_const p (4 * (n : ℝ))).div hd_mp1 (mul_ne_zero hmp hp)
  have h4 := (hasDerivAt_const p (2 : ℝ)).div hd_mp hmp
  refine ((((h1.add h2).add h3).add h4).const_mul (σ ^ 4)).congr_deriv ?_
  unfold stationaryPolyLeading stationaryPolyLOT; push_cast; field_simp [hp, hmp]; ring
/-- **Equation for `-(m - p)^2 p^5 ∂f/∂p`** (`sn-article.tex` lines 302–305):
`-(m - p)^2 p^5 (∂f/∂p)(m, p) = stationaryPolyLeading n σ m p + stationaryPolyLOT n σ m p`. -/
theorem neg_sq_mul_pow_five_mul_deriv_integrityMetricLeading (n : ℕ) (σ m p : ℝ)
    (hp : p ≠ 0) (hmp : m - p ≠ 0) :
    -(m - p) ^ 2 * p ^ 5 * deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p =
      stationaryPolyLeading n σ m p + stationaryPolyLOT n σ m p := by
  rw [(hasDerivAt_integrityMetricLeading n σ m p hp hmp).deriv]
  have hden : (m - p) ^ 2 * p ^ 5 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hmp) (pow_ne_zero 5 hp)
  field_simp [hden]
/-! ### 3. Theorem 6: Two-term asymptotic optimal split `p*(m)` and train/test ratio limit -/
/-- Leading coefficient `c₁(n) = n^{1/3} (2 + n)^{1/3}` of the optimal training set size
(`sn-article.tex` lines 133, 254, 308). -/
def optimalSplitCoeff1 (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) * (2 + (n : ℝ)) ^ (1 / 3 : ℝ)
/-- Definitional unfolding of `optimalSplitCoeff1`. -/
theorem optimalSplitCoeff1_def (n : ℕ) :
    optimalSplitCoeff1 n = (n : ℝ) ^ (1 / 3 : ℝ) * (2 + (n : ℝ)) ^ (1 / 3 : ℝ) := rfl
/-- Second-order coefficient `c₂(n) = 2 n^{2/3} (1 + n) / (3 (2 + n)^{1/3})` of the optimal
training set size (`sn-article.tex` lines 133, 254, 308). -/
def optimalSplitCoeff2 (n : ℕ) : ℝ :=
  2 * (n : ℝ) ^ (2 / 3 : ℝ) * (1 + (n : ℝ)) / (3 * (2 + (n : ℝ)) ^ (1 / 3 : ℝ))
/-- Definitional unfolding of `optimalSplitCoeff2`. -/
theorem optimalSplitCoeff2_def (n : ℕ) :
    optimalSplitCoeff2 n =
      2 * (n : ℝ) ^ (2 / 3 : ℝ) * (1 + (n : ℝ)) / (3 * (2 + (n : ℝ)) ^ (1 / 3 : ℝ)) := rfl
/-- Two-term asymptotic optimal training set size
`p*(m) = n^{1/3}(2 + n)^{1/3} m^{2/3} - (2 n^{2/3}(1 + n) / (3 (2 + n)^{1/3})) m^{1/3}`
(`sn-article.tex` lines 133, 254). -/
def optimalTrainingSize (n : ℕ) (m : ℝ) : ℝ :=
  optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ) - optimalSplitCoeff2 n * m ^ (1 / 3 : ℝ)
/-- Definitional unfolding of `optimalTrainingSize`. -/
theorem optimalTrainingSize_def (n : ℕ) (m : ℝ) :
    optimalTrainingSize n m =
      optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ) - optimalSplitCoeff2 n * m ^ (1 / 3 : ℝ) := rfl
private lemma rpow_one_third_cubed {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]; norm_num
/-- Algebraic cube identity `c₁(n)^3 = n (2 + n)` for `optimalSplitCoeff1`. -/
theorem optimalSplitCoeff1_cubed (n : ℕ) :
    (optimalSplitCoeff1 n) ^ 3 = (n : ℝ) * (2 + (n : ℝ)) := by
  unfold optimalSplitCoeff1
  rw [mul_pow, rpow_one_third_cubed (Nat.cast_nonneg n), rpow_one_third_cubed (by positivity)]
/-- Product identity `3 c₁(n) c₂(n) = 2 n (1 + n)` matching the second-order stationary
condition. -/
theorem three_mul_coeff1_mul_coeff2 (n : ℕ) :
    3 * optimalSplitCoeff1 n * optimalSplitCoeff2 n = 2 * (n : ℝ) * (1 + (n : ℝ)) := by
  unfold optimalSplitCoeff1 optimalSplitCoeff2
  have hrpow : (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) = (n : ℝ) := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) n) with hn0 | hn_pos
    · rw [← hn0, Real.zero_rpow (by norm_num), zero_mul]
    · rw [← Real.rpow_add hn_pos]; norm_num
  calc 3 * ((n : ℝ) ^ (1 / 3 : ℝ) * (2 + (n : ℝ)) ^ (1 / 3 : ℝ)) *
        (2 * (n : ℝ) ^ (2 / 3 : ℝ) * (1 + (n : ℝ)) / (3 * (2 + (n : ℝ)) ^ (1 / 3 : ℝ)))
      = 2 * ((n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ)) * (1 + (n : ℝ)) *
          ((3 * (2 + (n : ℝ)) ^ (1 / 3 : ℝ)) / (3 * (2 + (n : ℝ)) ^ (1 / 3 : ℝ))) := by ring
    _ = 2 * (n : ℝ) * (1 + (n : ℝ)) := by rw [hrpow, div_self (by positivity), mul_one]
/-- Second-order coefficient identity `3 c₁(n)^2 c₂(n) = 2 n (1 + n) c₁(n)`. -/
theorem three_mul_sq_coeff1_mul_coeff2 (n : ℕ) :
    3 * (optimalSplitCoeff1 n) ^ 2 * optimalSplitCoeff2 n =
      2 * (n : ℝ) * (1 + (n : ℝ)) * optimalSplitCoeff1 n := by
  calc 3 * (optimalSplitCoeff1 n) ^ 2 * optimalSplitCoeff2 n
      = (3 * optimalSplitCoeff1 n * optimalSplitCoeff2 n) * optimalSplitCoeff1 n := by ring
    _ = 2 * (n : ℝ) * (1 + (n : ℝ)) * optimalSplitCoeff1 n := by rw [three_mul_coeff1_mul_coeff2]
private lemma tendsto_rpow_neg_atTop_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun m : ℝ ↦ m ^ (-s)) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hs)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with m hm; exact (Real.rpow_neg hm s).symm
/-- **First limit in the proof of Theorem 6** (`sn-article.tex` line 308):
`lim_{m → ∞} p*(m) / m^{2/3} = n^{1/3} (2 + n)^{1/3}`. -/
theorem tendsto_optimalTrainingSize_div_rpow_two_thirds (n : ℕ) :
    Tendsto (fun m : ℝ ↦ optimalTrainingSize n m / m ^ (2 / 3 : ℝ))
      atTop (𝓝 (optimalSplitCoeff1 n)) := by
  have hlim : Tendsto
      (fun m : ℝ ↦ optimalSplitCoeff1 n - optimalSplitCoeff2 n * m ^ (-(1 / 3 : ℝ)))
      atTop (𝓝 (optimalSplitCoeff1 n - optimalSplitCoeff2 n * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop_zero (by norm_num)))
  rw [mul_zero, sub_zero] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm; unfold optimalTrainingSize
  rw [sub_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hm _).ne', mul_div_assoc,
    ← Real.rpow_sub hm]; norm_num
/-- **Second limit in the proof of Theorem 6** (`sn-article.tex` line 308):
`lim_{m → ∞} (p*(m) - n^{1/3}(2 + n)^{1/3} m^{2/3}) / m^{1/3} = -c₂(n)`. -/
theorem tendsto_sub_coeff1_div_rpow_one_third (n : ℕ) :
    Tendsto (fun m : ℝ ↦
      (optimalTrainingSize n m - optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ)) / m ^ (1 / 3 : ℝ))
      atTop (𝓝 (-optimalSplitCoeff2 n)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm; unfold optimalTrainingSize
  rw [sub_sub_cancel_left, neg_div, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hm _).ne']
/-- Exact algebraic cancellation of the `u^{10}`, `u^9`, and `u^8` leading powers when
`m = u^3` and `p = c₁ u^2 - c₂ u` are substituted into `stationaryPolyLeading`
(`sn-article.tex` lines 302–308). -/
theorem stationaryPolyLeading_cube_sub_eq (n : ℕ) (σ u : ℝ) :
    let c₁ := optimalSplitCoeff1 n; let c₂ := optimalSplitCoeff2 n
    stationaryPolyLeading n σ (u ^ 3) (c₁ * u ^ 2 - c₂ * u) =
      ((2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * (c₁ * u ^ 2 - c₂ * u) ^ 4 +
        2 * c₂ ^ 3 * u ^ 5 * (c₁ * u - c₂) ^ 2) * σ ^ 4 := by
  intro c₁ c₂
  have h1 : (n : ℝ) * (2 + (n : ℝ)) = c₁ ^ 3 := (optimalSplitCoeff1_cubed n).symm
  have h2 : 2 * (n : ℝ) * (1 + (n : ℝ)) = 3 * c₁ * c₂ := (three_mul_coeff1_mul_coeff2 n).symm
  unfold stationaryPolyLeading
  linear_combination (2 * (u ^ 3) ^ 2 * (c₁ * u ^ 2 - c₂ * u) ^ 2 * σ ^ 4) * h1 -
    (2 * u ^ 3 * (c₁ * u ^ 2 - c₂ * u) ^ 3 * σ ^ 4) * h2
private lemma optimalTrainingSize_eq_cube (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    let u := m ^ (1 / 3 : ℝ)
    optimalTrainingSize n m = optimalSplitCoeff1 n * u ^ 2 - optimalSplitCoeff2 n * u := by
  intro u; unfold optimalTrainingSize
  have hu2 : u ^ 2 = m ^ (2 / 3 : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast (m ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hm]; norm_num
  rw [hu2]
private lemma abs_sub_cube_bounds (c₁ c₂ : ℝ) {u : ℝ} (hu1 : 1 ≤ u) :
    |c₁ * u - c₂| ≤ (|c₁| + |c₂|) * u ∧ |c₁ * u ^ 2 - c₂ * u| ≤ (|c₁| + |c₂|) * u ^ 2 := by
  have hu0 : 0 ≤ u := by linarith
  have hlin : |c₁ * u - c₂| ≤ (|c₁| + |c₂|) * u := by
    have h1 := abs_sub (c₁ * u) c₂
    have h2 : |c₁ * u| = |c₁| * u := by rw [abs_mul, abs_of_nonneg hu0]
    have h3 : |c₂| ≤ |c₂| * u := by simpa using mul_le_mul_of_nonneg_left hu1 (abs_nonneg c₂)
    linarith
  refine ⟨hlin, ?_⟩
  calc |c₁ * u ^ 2 - c₂ * u| = |u * (c₁ * u - c₂)| := by ring_nf
    _ = u * |c₁ * u - c₂| := by rw [abs_mul, abs_of_nonneg hu0]
    _ ≤ u * ((|c₁| + |c₂|) * u) := mul_le_mul_of_nonneg_left hlin hu0
    _ = (|c₁| + |c₂|) * u ^ 2 := by ring
/-- **Two-order asymptotic cancellation in `stationaryPolyLeading`** (`sn-article.tex`
lines 302–308): Substituting `p = optimalTrainingSize n m` into `stationaryPolyLeading n σ m p`
cancels both the `O(m^{10/3})` and `O(m^3)` terms, leaving `O(m^{8/3})`. -/
theorem isBigO_stationaryPolyLeading_optimalTrainingSize (n : ℕ) (σ : ℝ) :
    (fun m : ℝ ↦ stationaryPolyLeading n σ m (optimalTrainingSize n m))
      =O[atTop] (fun m : ℝ ↦ m ^ (8 / 3 : ℝ)) := by
  let c₁ := optimalSplitCoeff1 n; let c₂ := optimalSplitCoeff2 n
  rw [Asymptotics.isBigO_iff]
  refine ⟨(|2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)| * (|c₁| + |c₂|) ^ 4 +
      2 * |c₂| ^ 3 * (|c₁| + |c₂|) ^ 2) * σ ^ 4, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
  have hm0 : 0 ≤ m := by linarith
  set u := m ^ (1 / 3 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow hm (by norm_num)
  have hm_eq : m = u ^ 3 := (rpow_one_third_cubed hm0).symm
  have hu8 : u ^ 8 = m ^ (8 / 3 : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast (m ^ (1 / 3 : ℝ)) 8, ← Real.rpow_mul hm0]; norm_num
  have ⟨hlin, hquad⟩ := abs_sub_cube_bounds c₁ c₂ hu1
  have hpow4 : |c₁ * u ^ 2 - c₂ * u| ^ 4 ≤ (|c₁| + |c₂|) ^ 4 * u ^ 8 :=
    (pow_le_pow_left₀ (abs_nonneg _) hquad 4).trans_eq (by ring)
  have hpow2 : u ^ 5 * |c₁ * u - c₂| ^ 2 ≤ (|c₁| + |c₂|) ^ 2 * u ^ 8 := by
    calc u ^ 5 * |c₁ * u - c₂| ^ 2 ≤ u ^ 5 * ((|c₁| + |c₂|) * u) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hlin 2) (by positivity)
      _ = (|c₁| + |c₂|) ^ 2 * u ^ 7 := by ring
      _ ≤ (|c₁| + |c₂|) ^ 2 * u ^ 8 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega)) (by positivity)
  have hpoly_eq : stationaryPolyLeading n σ m (optimalTrainingSize n m) =
      stationaryPolyLeading n σ (u ^ 3) (c₁ * u ^ 2 - c₂ * u) := by
    rw [optimalTrainingSize_eq_cube n hm0]
    exact congrFun (congrArg (stationaryPolyLeading n σ) hm_eq) _
  rw [hpoly_eq, stationaryPolyLeading_cube_sub_eq n σ u, ← hu8,
    Real.norm_of_nonneg (by positivity : 0 ≤ u ^ 8), Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ σ ^ 4)]
  have h1 := abs_add_le ((2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * (c₁ * u ^ 2 - c₂ * u) ^ 4)
    (2 * c₂ ^ 3 * u ^ 5 * (c₁ * u - c₂) ^ 2)
  rw [abs_mul, abs_pow, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_pow, abs_of_nonneg (by positivity : 0 ≤ u ^ 5), abs_pow] at h1
  have h2 := mul_le_mul_of_nonneg_left hpow4 (abs_nonneg (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)))
  have h3 := mul_le_mul_of_nonneg_left hpow2 (by positivity : 0 ≤ 2 * |c₂| ^ 3)
  have hsum : |(2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * (c₁ * u ^ 2 - c₂ * u) ^ 4 +
        2 * c₂ ^ 3 * u ^ 5 * (c₁ * u - c₂) ^ 2| ≤
      (|2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)| * (|c₁| + |c₂|) ^ 4 +
        2 * |c₂| ^ 3 * (|c₁| + |c₂|) ^ 2) * u ^ 8 := by linarith
  exact (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq (by ring)
/-- The lower-order polynomial term `stationaryPolyLOT n σ m (optimalTrainingSize n m)` is
`O(m^{7/3})` (and hence `O(m^{8/3})`), confirming the claim in `sn-article.tex` line 308 that
all `L.O.T.` terms are of strictly lower order than the `O(m^{10/3})` and `O(m^3)` terms. -/
theorem isBigO_stationaryPolyLOT_optimalTrainingSize (n : ℕ) (σ : ℝ) :
    (fun m : ℝ ↦ stationaryPolyLOT n σ m (optimalTrainingSize n m))
      =O[atTop] (fun m : ℝ ↦ m ^ (7 / 3 : ℝ)) := by
  let c₁ := optimalSplitCoeff1 n; let c₂ := optimalSplitCoeff2 n
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * (n : ℝ) * ((n : ℝ) + 2) * (2 + 3 * (|c₁| + |c₂|)) *
      (|c₁| + |c₂|) ^ 2 * σ ^ 4, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
  have hm0 : 0 ≤ m := by linarith
  set u := m ^ (1 / 3 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow hm (by norm_num)
  have hm_eq : m = u ^ 3 := (rpow_one_third_cubed hm0).symm
  have hu7 : u ^ 7 = m ^ (7 / 3 : ℝ) := by
    dsimp only [u]; rw [← Real.rpow_natCast (m ^ (1 / 3 : ℝ)) 7, ← Real.rpow_mul hm0]; norm_num
  have ⟨_, hp_le⟩ := abs_sub_cube_bounds c₁ c₂ hu1
  have h2m3p : |2 * u ^ 3 - 3 * (c₁ * u ^ 2 - c₂ * u)| ≤ (2 + 3 * (|c₁| + |c₂|)) * u ^ 3 := by
    have h1 := abs_sub (2 * u ^ 3) (3 * (c₁ * u ^ 2 - c₂ * u))
    have h2 : |2 * u ^ 3| = 2 * u ^ 3 := abs_of_nonneg (by positivity)
    have h3 : |3 * (c₁ * u ^ 2 - c₂ * u)| = 3 * |c₁ * u ^ 2 - c₂ * u| := by
      rw [abs_mul, abs_of_nonneg (by norm_num)]
    have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 (by omega : 2 ≤ 3))
      (by positivity : 0 ≤ |c₁| + |c₂|)
    linarith
  have hlot_eq : stationaryPolyLOT n σ m (optimalTrainingSize n m) =
      stationaryPolyLOT n σ (u ^ 3) (c₁ * u ^ 2 - c₂ * u) := by
    rw [optimalTrainingSize_eq_cube n hm0]
    exact congrFun (congrArg (stationaryPolyLOT n σ) hm_eq) _
  rw [hlot_eq, ← hu7, Real.norm_of_nonneg (by positivity : 0 ≤ u ^ 7)]; unfold stationaryPolyLOT
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ) * ((n : ℝ) + 2)), abs_pow,
    abs_of_nonneg (by positivity : 0 ≤ σ ^ 4)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left h2m3p (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) hp_le 2) (by positivity) (by positivity))
    (by positivity)).trans_eq (by ring)
/-- The full stationary polynomial `stationaryPolyLeading + stationaryPolyLOT` evaluated at
`p = optimalTrainingSize n m` is `O(m^{8/3})`. -/
theorem isBigO_full_stationaryPoly_optimalTrainingSize (n : ℕ) (σ : ℝ) :
    (fun m : ℝ ↦ stationaryPolyLeading n σ m (optimalTrainingSize n m) +
      stationaryPolyLOT n σ m (optimalTrainingSize n m))
      =O[atTop] (fun m : ℝ ↦ m ^ (8 / 3 : ℝ)) := by
  have h78 : (fun m : ℝ ↦ m ^ (7 / 3 : ℝ)) =O[atTop] (fun m : ℝ ↦ m ^ (8 / 3 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]; refine ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
  exact (isBigO_stationaryPolyLeading_optimalTrainingSize n σ).add
    ((isBigO_stationaryPolyLOT_optimalTrainingSize n σ).trans h78)
private lemma stationaryPolyLeading_scale_eq (n : ℕ) (σ u q : ℝ) :
    stationaryPolyLeading n σ (u ^ 3) (q * u ^ 2) =
      (2 * ((n : ℝ) * (2 + (n : ℝ)) - q ^ 3) * q ^ 2 * u ^ 10 -
        4 * (n : ℝ) * (1 + (n : ℝ)) * q ^ 3 * u ^ 9 +
        (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * q ^ 4 * u ^ 8) * σ ^ 4 := by
  unfold stationaryPolyLeading; ring
/-- **Uniqueness of the two-term asymptotic expansion of roots of `stationaryPolyLeading`**
(`sn-article.tex` line 308): If `0 < σ` and `p : ℝ → ℝ` satisfies
`stationaryPolyLeading n σ m (p m) = 0` eventually as `m → ∞` with limits
`p m / m^{2/3} → c₁` (`0 < c₁`) and `(p m - c₁ m^{2/3}) / m^{1/3} → c₂'`, then
`c₁ = optimalSplitCoeff1 n` and `c₂' = -optimalSplitCoeff2 n`. -/
theorem unique_two_term_asymptotic_roots_stationaryPolyLeading {n : ℕ} {σ : ℝ}
    (hσ : 0 < σ) {p : ℝ → ℝ} {c₁ c₂' : ℝ} (hc₁_pos : 0 < c₁)
    (hlim1 : Tendsto (fun m : ℝ ↦ p m / m ^ (2 / 3 : ℝ)) atTop (𝓝 c₁))
    (hlim2 : Tendsto (fun m : ℝ ↦ (p m - c₁ * m ^ (2 / 3 : ℝ)) / m ^ (1 / 3 : ℝ)) atTop (𝓝 c₂'))
    (hroot : ∀ᶠ m in atTop, stationaryPolyLeading n σ m (p m) = 0) :
    c₁ = optimalSplitCoeff1 n ∧ c₂' = -optimalSplitCoeff2 n := by
  let u (m : ℝ) := m ^ (1 / 3 : ℝ); let q (m : ℝ) := p m / m ^ (2 / 3 : ℝ)
  let b (m : ℝ) := (p m - c₁ * m ^ (2 / 3 : ℝ)) / m ^ (1 / 3 : ℝ)
  let F₁ (m : ℝ) := 2 * (q m) ^ 2 * ((n : ℝ) * (2 + (n : ℝ)) - (q m) ^ 3) -
    4 * (n : ℝ) * (1 + (n : ℝ)) * (q m) ^ 3 * (u m)⁻¹ +
    (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * (q m) ^ 4 * ((u m)⁻¹) ^ 2
  let F₂ (m : ℝ) := -2 * (q m) ^ 2 * ((q m) ^ 2 + q m * c₁ + c₁ ^ 2) * b m -
    4 * (n : ℝ) * (1 + (n : ℝ)) * (q m) ^ 3 +
    (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * (q m) ^ 4 * (u m)⁻¹
  have hu_inv : Tendsto (fun m : ℝ ↦ (u m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num))
  have hstep1 : Tendsto F₁ atTop (𝓝 (2 * c₁ ^ 2 * ((n : ℝ) * (2 + (n : ℝ)) - c₁ ^ 3) -
      4 * (n : ℝ) * (1 + (n : ℝ)) * c₁ ^ 3 * 0 +
      (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * c₁ ^ 4 * 0 ^ 2)) :=
    (((tendsto_const_nhds.mul (hlim1.pow 2)).mul (tendsto_const_nhds.sub (hlim1.pow 3))).sub
      ((tendsto_const_nhds.mul (hlim1.pow 3)).mul hu_inv)).add
      ((tendsto_const_nhds.mul (hlim1.pow 4)).mul (hu_inv.pow 2))
  have hstep1_zero : Tendsto F₁ atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hroot, eventually_gt_atTop (0 : ℝ)] with m hm0 hm
    have hu_ne : u m ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    have hm_eq : m = (u m) ^ 3 := (rpow_one_third_cubed hm.le).symm
    have hp_eq : p m = q m * (u m) ^ 2 := by
      dsimp only [q, u]; rw [← Real.rpow_natCast (m ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hm.le,
        show (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 by norm_num,
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm _).ne']
    have hrew : stationaryPolyLeading n σ m (p m) / ((u m) ^ 10 * σ ^ 4) = F₁ m := by
      dsimp only [F₁]; rw [congrArg₂ (stationaryPolyLeading n σ) hm_eq hp_eq,
        stationaryPolyLeading_scale_eq]; field_simp [hu_ne, hσ.ne']
    rw [← hrew, hm0, zero_div]
  have hc₁_cubed : c₁ ^ 3 = (n : ℝ) * (2 + (n : ℝ)) := by
    have heq := tendsto_nhds_unique hstep1 hstep1_zero
    have hfac : (2 * c₁ ^ 2) * ((n : ℝ) * (2 + (n : ℝ)) - c₁ ^ 3) = 0 := by linarith
    linarith [(mul_eq_zero.1 hfac).resolve_left (by positivity : 2 * c₁ ^ 2 ≠ 0)]
  have hc₁_eq : c₁ = optimalSplitCoeff1 n := by
    have hcubed : c₁ ^ 3 = (optimalSplitCoeff1 n) ^ 3 :=
      hc₁_cubed.trans (optimalSplitCoeff1_cubed n).symm
    have h1 : (c₁ ^ 3) ^ (1 / 3 : ℝ) = c₁ := by
      rw [← Real.rpow_natCast c₁ 3, ← Real.rpow_mul hc₁_pos.le]; norm_num
    have h2 : ((optimalSplitCoeff1 n) ^ 3) ^ (1 / 3 : ℝ) = optimalSplitCoeff1 n := by
      have hnn : 0 ≤ optimalSplitCoeff1 n := by unfold optimalSplitCoeff1; positivity
      rw [← Real.rpow_natCast (optimalSplitCoeff1 n) 3, ← Real.rpow_mul hnn]; norm_num
    rw [← h1, hcubed, h2]
  refine ⟨hc₁_eq, ?_⟩
  have hstep2 : Tendsto F₂ atTop (𝓝 (-2 * c₁ ^ 2 * (c₁ ^ 2 + c₁ * c₁ + c₁ ^ 2) * c₂' -
      4 * (n : ℝ) * (1 + (n : ℝ)) * c₁ ^ 3 +
      (2 * (n : ℝ) ^ 2 - 4 * (n : ℝ)) * c₁ ^ 4 * 0)) :=
    ((((tendsto_const_nhds.mul (hlim1.pow 2)).mul
      (((hlim1.pow 2).add (hlim1.mul tendsto_const_nhds)).add tendsto_const_nhds)).mul hlim2).sub
      (tendsto_const_nhds.mul (hlim1.pow 3))).add
      ((tendsto_const_nhds.mul (hlim1.pow 4)).mul hu_inv)
  have hstep2_zero : Tendsto F₂ atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hroot, eventually_gt_atTop (0 : ℝ)] with m hm0 hm
    have hu_ne : u m ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
    have hm_eq : m = (u m) ^ 3 := (rpow_one_third_cubed hm.le).symm
    have hu2 : (u m) ^ 2 = m ^ (2 / 3 : ℝ) := by
      dsimp only [u]; rw [← Real.rpow_natCast (m ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hm.le]; norm_num
    have hp_eq : p m = q m * (u m) ^ 2 := by
      dsimp only [q]; rw [hu2, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm _).ne']
    have hb_eq : b m = (q m - c₁) * u m := by
      dsimp only [b]; rw [← hu2, hp_eq]; field_simp [hu_ne]; ring
    have hrew : stationaryPolyLeading n σ m (p m) / ((u m) ^ 9 * σ ^ 4) = F₂ m := by
      dsimp only [F₂]; rw [hb_eq, congrArg₂ (stationaryPolyLeading n σ) hm_eq hp_eq,
        stationaryPolyLeading_scale_eq, ← hc₁_cubed]; field_simp [hu_ne, hσ.ne']; ring
    rw [← hrew, hm0, zero_div]
  have heq2 := tendsto_nhds_unique hstep2 hstep2_zero
  have hc₂_id := three_mul_coeff1_mul_coeff2 n; rw [← hc₁_eq] at hc₂_id
  have hfac2 : (-6 * c₁ ^ 4) * (c₂' + optimalSplitCoeff2 n) = 0 := by
    linear_combination heq2 - 2 * c₁ ^ 3 * hc₂_id
  have hne4 : -6 * c₁ ^ 4 ≠ 0 := by linarith [show 0 < 6 * c₁ ^ 4 by positivity]
  linarith [(mul_eq_zero.1 hfac2).resolve_left hne4]
/-- **Existence of an exact critical point of `integrityMetricLeading` in `(0, m)`**:
For `0 < n`, `0 < σ`, and `0 < m`, there exists `p_crit ∈ (0, m)` at which both the full
stationary polynomial `stationaryPolyLeading n σ m p_crit + stationaryPolyLOT n σ m p_crit`
and the derivative `deriv (fun x ↦ integrityMetricLeading n σ m x) p_crit` vanish. -/
theorem exists_criticalPoint_integrityMetricLeading {n : ℕ} (hn : 0 < n) {σ m : ℝ}
    (hσ : 0 < σ) (hm : 0 < m) :
    ∃ p_crit ∈ Ioo 0 m,
      stationaryPolyLeading n σ m p_crit + stationaryPolyLOT n σ m p_crit = 0 ∧
        deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p_crit = 0 := by
  let Q (p : ℝ) : ℝ :=
    σ ^ 4 * (4 * m ^ 2 * (n : ℝ) + 2 * m ^ 2 * (n : ℝ) ^ 2 +
      2 * (n : ℝ) * ((n : ℝ) + 2) * (2 * m - 3 * p) -
      (4 * m * (n : ℝ) + 4 * m * (n : ℝ) ^ 2) * p +
      (-4 * (n : ℝ) + 2 * (n : ℝ) ^ 2) * p ^ 2 - 2 * p ^ 3)
  have hQ_fac (p : ℝ) :
      stationaryPolyLeading n σ m p + stationaryPolyLOT n σ m p = p ^ 2 * Q p := by
    unfold stationaryPolyLeading stationaryPolyLOT Q; ring
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hQ0 : 0 < Q 0 := by dsimp only [Q]; ring_nf; positivity
  have hQm : Q m < 0 := by
    have hQm_eq : Q m = -(σ ^ 4 * (4 * (n : ℝ) * m ^ 2 + 2 * m ^ 3 +
        2 * (n : ℝ) * ((n : ℝ) + 2) * m)) := by dsimp only [Q]; ring
    rw [hQm_eq, neg_lt_zero]; positivity
  have hQ_cont : ContinuousOn Q (Icc 0 m) := by dsimp only [Q]; fun_prop
  obtain ⟨p_crit, hp_mem, hp_eq⟩ := intermediate_value_Ioo' hm.le hQ_cont ⟨hQm, hQ0⟩
  have hpoly : stationaryPolyLeading n σ m p_crit + stationaryPolyLOT n σ m p_crit = 0 := by
    rw [hQ_fac, hp_eq, mul_zero]
  refine ⟨p_crit, hp_mem, hpoly, ?_⟩
  rw [(hasDerivAt_integrityMetricLeading n σ m p_crit hp_mem.1.ne'
    (sub_ne_zero.2 hp_mem.2.ne')).deriv, hpoly, neg_zero, zero_div]
/-- The ratio `optimalTrainingSize n m / m` tends to `0` as `m → ∞`. -/
theorem tendsto_optimalTrainingSize_div_self_zero (n : ℕ) :
    Tendsto (fun m : ℝ ↦ optimalTrainingSize n m / m) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun m : ℝ ↦ optimalSplitCoeff1 n * m ^ (-(1 / 3 : ℝ)) -
        optimalSplitCoeff2 n * m ^ (-(2 / 3 : ℝ)))
      atTop (𝓝 (optimalSplitCoeff1 n * 0 - optimalSplitCoeff2 n * 0)) :=
    (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop_zero (by norm_num))).sub
      (tendsto_const_nhds.mul (tendsto_rpow_neg_atTop_zero (by norm_num)))
  rw [mul_zero, mul_zero, sub_self] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hdiv (a : ℝ) : m ^ a / m = m ^ (a - 1) := by
    simpa only [Real.rpow_one] using (Real.rpow_sub hm a 1).symm
  unfold optimalTrainingSize; rw [sub_div, mul_div_assoc, mul_div_assoc, hdiv, hdiv]; norm_num
/-- **Theorem 6, training-to-testing ratio limit** (`sn-article.tex` lines 134, 255):
The ratio of optimal training data size `p*(m)` to testing data size `m - p*(m)` tends to `0`
as `m → ∞`. -/
theorem theorem6_tendsto_train_test_ratio_zero (n : ℕ) :
    Tendsto (fun m : ℝ ↦ optimalTrainingSize n m / (m - optimalTrainingSize n m))
      atTop (𝓝 0) := by
  have h0 := tendsto_optimalTrainingSize_div_self_zero n
  have hlim : Tendsto
      (fun m : ℝ ↦ (optimalTrainingSize n m / m) / (1 - optimalTrainingSize n m / m))
      atTop (𝓝 (0 / (1 - 0))) :=
    h0.div (tendsto_const_nhds.sub h0) (by norm_num)
  rw [sub_zero, zero_div] at hlim; refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [one_sub_div hm.ne', div_div_div_cancel_right₀ hm.ne']
/-- **Theorem 6, discrete training-to-testing ratio limit** (`sn-article.tex` lines 134, 255):
For integer total sample sizes `m : ℕ`, `p*(m) / (m - p*(m)) → 0` as `m → ∞`. -/
theorem theorem6_tendsto_nat_train_test_ratio_zero (n : ℕ) :
    Tendsto (fun m : ℕ ↦ optimalTrainingSize n (m : ℝ) / ((m : ℝ) - optimalTrainingSize n (m : ℝ)))
      atTop (𝓝 0) :=
  (theorem6_tendsto_train_test_ratio_zero n).comp tendsto_natCast_atTop_atTop
/-- **Theorem 6 (Main Result: Optimal Ridge Regression Train/Test Split)** (`sn-article.tex`
lines 128–134, 247–256, 299–310):
For a `m × n` Gaussian design matrix with independent rows of positive-definite covariance `S`,
`b ~ N(0, c² I_n)`, `ε ~ N(0, I_m)`, ridge regularization parameter `0 < α`, and noise scale
`0 < σ`: (1) the expected Integrity Metric reduces to the conditional expectation over `X_train`;
(2) for any test-size schedule `q p` with `p ≤ q p` eventually, the Integrity Metric agrees with
`integrityMetricLeadingPQ` up to `O(p⁻³)`; (3) `-(m - p)^2 p^5 (∂f/∂p)(m, p)` equals
`stationaryPolyLeading + stationaryPolyLOT`; (4) `p*(m) = optimalTrainingSize n m` cancels the
`O(m^{10/3})` and `O(m^3)` terms of `stationaryPolyLeading` down to `O(m^{8/3})`, satisfies the
two coefficient limits of line 308, and uniquely determines those two coefficients for any
asymptotic root of `stationaryPolyLeading`; and (5) `p*(m) / (m - p*(m)) → 0` as `m → ∞`. -/
theorem theorem6_leading_rational_train_test_split {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {α c σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (∀ p q : ℕ, 0 < p → q ≠ 0 →
      integrityMetric p q S α c σ =
        ∫ X_train, integrityMetricConditionalTrain q S X_train α c σ
          ∂gaussianMatrixMeasure p S) ∧
    (∀ q : ℕ → ℕ, (∀ᶠ p in atTop, p ≤ q p) →
      (fun p : ℕ ↦ integrityMetric p (q p) S α c σ - integrityMetricLeadingPQ n σ p (q p))
        =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹)) ∧
    (∀ m p : ℝ, p ≠ 0 → m - p ≠ 0 →
      -(m - p) ^ 2 * p ^ 5 * deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p =
        stationaryPolyLeading n σ m p + stationaryPolyLOT n σ m p) ∧
    ((fun m : ℝ ↦ stationaryPolyLeading n σ m (optimalTrainingSize n m))
        =O[atTop] (fun m : ℝ ↦ m ^ (8 / 3 : ℝ)) ∧
      Tendsto (fun m : ℝ ↦ optimalTrainingSize n m / m ^ (2 / 3 : ℝ))
        atTop (𝓝 (optimalSplitCoeff1 n)) ∧
      Tendsto (fun m : ℝ ↦
        (optimalTrainingSize n m - optimalSplitCoeff1 n * m ^ (2 / 3 : ℝ)) / m ^ (1 / 3 : ℝ))
        atTop (𝓝 (-optimalSplitCoeff2 n)) ∧
      ∀ (p : ℝ → ℝ) (c₁ c₂' : ℝ), 0 < c₁ →
        Tendsto (fun m : ℝ ↦ p m / m ^ (2 / 3 : ℝ)) atTop (𝓝 c₁) →
        Tendsto (fun m : ℝ ↦ (p m - c₁ * m ^ (2 / 3 : ℝ)) / m ^ (1 / 3 : ℝ)) atTop (𝓝 c₂') →
        (∀ᶠ m in atTop, stationaryPolyLeading n σ m (p m) = 0) →
        c₁ = optimalSplitCoeff1 n ∧ c₂' = -optimalSplitCoeff2 n) ∧
    Tendsto (fun m : ℝ ↦ optimalTrainingSize n m / (m - optimalTrainingSize n m))
      atTop (𝓝 0) :=
  ⟨fun p q hp hq ↦
      integrityMetric_eq_expect_integrityMetricConditionalTrain p q hS.posSemidef hα hp hq c σ,
    fun _ hq ↦ isBigO_integrityMetric_sub_integrityMetricLeadingPQ hS hα c σ hq,
    fun m p hp hmp ↦ neg_sq_mul_pow_five_mul_deriv_integrityMetricLeading n σ m p hp hmp,
    ⟨isBigO_stationaryPolyLeading_optimalTrainingSize n σ,
      tendsto_optimalTrainingSize_div_rpow_two_thirds n,
      tendsto_sub_coeff1_div_rpow_one_third n,
      fun _ _ _ hc₁ h1 h2 hr ↦
        unique_two_term_asymptotic_roots_stationaryPolyLeading hσ hc₁ h1 h2 hr⟩,
    theorem6_tendsto_train_test_ratio_zero n⟩
/-! ### 4. Section 4 concrete computational parameter regimes and joint non-vacuity witnesses -/
/-- **Joint non-vacuity of Proposition 1, Lemma 5, and Theorem 6 (leading rational)**
(`sn-article.tex` lines 312–377): For any feature dimension `0 < n`, prior scale `c`, and positive
parameters `0 < σ`, `0 < α` (in particular the eight panel regimes `n ∈ {5, 10}`, `c = 0.1`,
`σ ∈ {0.1, 0.2}`, `α ∈ {2, 4}` of Figures 1 and 2) and the concrete positive-definite covariance
matrix `S = (1 : Matrix (Fin n) (Fin n) ℝ)`, all hypotheses of Proposition 1, Lemma 5, and
Theorem 6 are jointly inhabited and their conclusions hold simultaneously. -/
theorem section4_leading_rational_nonvacuity {n : ℕ} (c : ℝ) {σ α : ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hα : 0 < α) :
    let S : Matrix (Fin n) (Fin n) ℝ := 1
    S.PosDef ∧
      (∀ p : ℕ, n + 1 < p →
        (∫ X, (S * (Xᵀ * X)⁻¹).trace ∂gaussianMatrixMeasure p S) =
          (n : ℝ) / ((p : ℝ) - n - 1)) ∧
      (∃ p_crit ∈ Ioo (0 : ℝ) 100,
        deriv (fun x : ℝ ↦ integrityMetricLeading n σ 100 x) p_crit = 0) ∧
      Tendsto (fun m : ℝ ↦ optimalTrainingSize n m / (m - optimalTrainingSize n m))
        atTop (𝓝 0) ∧
      ((fun p : ℕ ↦ integrityMetric p p S α c σ -
          integrityMetricLeadingPQ n σ p p)
        =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹)) := by
  intro S; have hS : S.PosDef := Matrix.PosDef.one
  refine ⟨hS, fun p hp ↦ ?_, ?_, theorem6_tendsto_train_test_ratio_zero n,
    isBigO_integrityMetric_sub_integrityMetricLeadingPQ hS hα c σ
      (Eventually.of_forall fun _ ↦ le_rfl)⟩
  · simpa only [id_eq] using prop1_eq2_expect_trace_cov_mul_inv_gram
      (hasGaussianRows_id_gaussianMatrixMeasure p S) hS hp
  · obtain ⟨p_crit, hp_mem, _, hderiv⟩ :=
      exists_criticalPoint_integrityMetricLeading hn hσ (by norm_num : (0 : ℝ) < 100)
    exact ⟨p_crit, hp_mem, hderiv⟩
end Papers.arxiv_2504_19231
end
