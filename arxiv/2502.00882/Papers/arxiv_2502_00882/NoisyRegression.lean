module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "Worth
   Their Weight: Randomized and Regularized Block Kaczmarz Algorithms without Preprocessing",
   arXiv:2502.00882 (v3), https://arxiv.org/abs/2502.00882v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00882.ReBlocK

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Integration

/-!
# Statistical Noisy Linear Regression and Unified Block Convergence (`app:noisy`, `eq:noisy_prob`)

Formalizes the noisy statistical regression model, zero-bias fixed-point characterization,
i.i.d. row/noise block sampling measures, and unified convergence theorem from Appendix D
(`\label{app:noisy}`, lines 1032–1065 of `reblock_article.tex`) of
Goldshlager, Hu, and Lin (`arXiv:2502.00882v3`):

1. **Statistical noisy linear regression (`eq:noisy_prob`)**: `noisyRegressionRisk`,
   `noisyRegressionRisk_eq_add_noise_var`, `isGlobalMin_noisyRegressionRisk`,
   `eq_of_noisyRegressionRisk_le`.
2. **Zero-bias and fixed-point characterization (`app:noisy`)**:
   `indep_transpose_mul_mass_mulVec_noise_integral_eq_zero`, `noisy_zero_bias_and_fixedPoint`,
   `noisy_fixedPoint_eq_star`, `weightedLSSol_noisy_finite_eq_self`.
3. **Block sampling measures & expected projection properties**: `rowBlockMeasure`,
   `noiseBlockMeasure`, `expectedBlockProj`, `noisyStepVariance`, `expectedBlockProj_props`,
   `posDef_expectedBlockProj_of_cov_posDef`.
4. **Unified noisy convergence (`app:noisy`)**: `noisy_iterate_norm_sq_expect_le`,
   `noisy_tailAverage_norm_sq_expect_le`, `noisy_unified_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped BigOperators MatrixOrder NNReal ENNReal InnerProductSpace RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00882

/-! ### 1. Statistical noisy linear regression objective (`eq:noisy_prob`) -/

section NoisyRegressionProblem

/-- Statistical linear regression risk `𝔼[(aᵀ x - (aᵀ x^* - z))²]`. -/
def noisyRegressionRisk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (a : Ω → EuclideanSpace ℝ (Fin n)) (z : Ω → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ω, (⟪a ω, x⟫_ℝ - (⟪a ω, xStar⟫_ℝ - z ω)) ^ 2 ∂μ

/-- Definitional expansion of `noisyRegressionRisk`. -/
theorem noisyRegressionRisk_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (a : Ω → EuclideanSpace ℝ (Fin n)) (z : Ω → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    noisyRegressionRisk μ a z xStar x =
      ∫ ω, (⟪a ω, x⟫_ℝ - (⟪a ω, xStar⟫_ℝ - z ω)) ^ 2 ∂μ := by rfl

/-- Orthogonal risk decomposition for noisy linear regression:
when `a` and `z` are independent with `𝔼[z] = 0` and finite second moments,
`𝔼[(aᵀ x - (aᵀ x^* - z))²] = 𝔼[(aᵀ (x - x^*))²] + 𝔼[z²]`. -/
theorem noisyRegressionRisk_eq_add_noise_var {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → EuclideanSpace ℝ (Fin n)} {z : Ω → ℝ}
    (ha_meas : Measurable a) (hz_meas : Measurable z) (hind : IndepFun a z μ)
    (ha_sq : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hz_sq : Integrable (fun ω ↦ (z ω) ^ 2) μ)
    (hz_zero : ∫ ω, z ω ∂μ = 0)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    noisyRegressionRisk μ a z xStar x =
      (∫ ω, ⟪a ω, x - xStar⟫_ℝ ^ 2 ∂μ) + ∫ ω, (z ω) ^ 2 ∂μ := by
  let u : Ω → ℝ := fun ω ↦ ⟪a ω, x - xStar⟫_ℝ
  have hu_meas : Measurable u :=
    (Continuous.inner continuous_id continuous_const).measurable.comp ha_meas
  have hu_sq : Integrable (fun ω ↦ (u ω) ^ 2) μ := by
    refine Integrable.mono (ha_sq.const_mul (‖x - xStar‖ ^ 2))
      (hu_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hcs : |u ω| ≤ ‖a ω‖ * ‖x - xStar‖ := abs_real_inner_le_norm (a ω) (x - xStar)
    have hsq : (u ω) ^ 2 ≤ ‖x - xStar‖ ^ 2 * ‖a ω‖ ^ 2 := by
      have h1 : (u ω) ^ 2 ≤ (‖a ω‖ * ‖x - xStar‖) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
      linarith [show (‖a ω‖ * ‖x - xStar‖) ^ 2 = ‖x - xStar‖ ^ 2 * ‖a ω‖ ^ 2 by ring]
    change ‖(u ω) ^ 2‖ ≤ ‖‖x - xStar‖ ^ 2 * ‖a ω‖ ^ 2‖
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hsq
  have hu_int : Integrable u μ :=
    integrable_of_norm_sq hu_meas.aestronglyMeasurable
      (by simpa [Real.norm_eq_abs, sq_abs] using hu_sq)
  have hz_int : Integrable z μ :=
    integrable_of_norm_sq hz_meas.aestronglyMeasurable
      (by simpa [Real.norm_eq_abs, sq_abs] using hz_sq)
  have hind_uz : IndepFun u z μ :=
    hind.comp ((Continuous.inner continuous_id continuous_const).measurable) measurable_id
  have huz_int : Integrable (fun ω ↦ u ω * z ω) μ := hind_uz.integrable_mul hu_int hz_int
  have huz_zero : ∫ ω, u ω * z ω ∂μ = 0 := by
    rw [hind_uz.integral_fun_mul_eq_mul_integral
      hu_int.aestronglyMeasurable hz_int.aestronglyMeasurable, hz_zero, mul_zero]
  have hexp : (fun ω ↦ (⟪a ω, x⟫_ℝ - (⟪a ω, xStar⟫_ℝ - z ω)) ^ 2) =
      fun ω ↦ ((u ω) ^ 2 + 2 * (u ω * z ω)) + (z ω) ^ 2 := by
    funext ω; dsimp only [u]; rw [inner_sub_right]; ring
  rw [noisyRegressionRisk_def, hexp,
    integral_add (f := fun ω ↦ u ω ^ 2 + 2 * (u ω * z ω)) (g := fun ω ↦ z ω ^ 2)
      (hu_sq.add (huz_int.const_mul 2)) hz_sq,
    integral_add (f := fun ω ↦ u ω ^ 2) (g := fun ω ↦ 2 * (u ω * z ω))
      hu_sq (huz_int.const_mul 2),
    integral_const_mul, huz_zero]
  ring

/-- Global optimality of `x^*` in the noisy linear regression problem:
`noisyRegressionRisk μ a z xStar xStar ≤ noisyRegressionRisk μ a z xStar x` for all `x`. -/
theorem isGlobalMin_noisyRegressionRisk {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → EuclideanSpace ℝ (Fin n)} {z : Ω → ℝ}
    (ha_meas : Measurable a) (hz_meas : Measurable z) (hind : IndepFun a z μ)
    (ha_sq : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hz_sq : Integrable (fun ω ↦ (z ω) ^ 2) μ)
    (hz_zero : ∫ ω, z ω ∂μ = 0)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    noisyRegressionRisk μ a z xStar xStar ≤ noisyRegressionRisk μ a z xStar x := by
  rw [noisyRegressionRisk_eq_add_noise_var ha_meas hz_meas hind ha_sq hz_sq hz_zero xStar xStar,
    noisyRegressionRisk_eq_add_noise_var ha_meas hz_meas hind ha_sq hz_sq hz_zero xStar x]
  simp only [sub_self, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, zero_add, le_add_iff_nonneg_left]
  exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Uniqueness of `x^*` in `\eqref{eq:noisy_prob}` when `𝔼[(aᵀ v)²] > 0` for every `v ≠ 0`. -/
theorem eq_of_noisyRegressionRisk_le {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω → EuclideanSpace ℝ (Fin n)} {z : Ω → ℝ}
    (ha_meas : Measurable a) (hz_meas : Measurable z) (hind : IndepFun a z μ)
    (ha_sq : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ)
    (hz_sq : Integrable (fun ω ↦ (z ω) ^ 2) μ)
    (hz_zero : ∫ ω, z ω ∂μ = 0)
    (ha_pd : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ∫ ω, ⟪a ω, v⟫_ℝ ^ 2 ∂μ)
    {xStar x : EuclideanSpace ℝ (Fin n)}
    (hle : noisyRegressionRisk μ a z xStar x ≤ noisyRegressionRisk μ a z xStar xStar) :
    x = xStar := by
  rw [noisyRegressionRisk_eq_add_noise_var ha_meas hz_meas hind ha_sq hz_sq hz_zero xStar x,
    noisyRegressionRisk_eq_add_noise_var ha_meas hz_meas hind ha_sq hz_sq hz_zero xStar xStar]
    at hle
  simp only [sub_self, inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, zero_add, add_le_iff_nonpos_left] at hle
  by_contra hne
  exact not_lt_of_ge hle (ha_pd (x - xStar) (sub_ne_zero.mpr hne))

end NoisyRegressionProblem

/-! ### 2. Zero-bias characterization (`app:noisy`) and i.i.d. block sampling model -/

section ZeroBiasAndBlockModel

private lemma measurable_coord_euclideanSpace (k : ℕ) (j : Fin k) :
    Measurable (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin k) ↦ x j) = ⇑(coordCLM k j) from
    funext fun x ↦ (coordCLM_apply k j x).symm]
  exact (coordCLM k j).continuous.measurable

private lemma coord_integral_eq_zero_of_zero {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    {μ : Measure Ω} {z : Ω → EuclideanSpace ℝ (Fin k)} (hz_int : Integrable z μ)
    (hz_zero : ∫ ω, z ω ∂μ = 0) (j : Fin k) : ∫ ω, z ω j ∂μ = 0 := by
  have hc := (coordCLM k j).integral_comp_comm hz_int
  rw [hz_zero, map_zero] at hc
  simpa only [coordCLM_apply] using hc

private lemma measurable_matrix_transpose_mul_self {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M) :
    Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ Xᵀ * M X) :=
  measurable_matrix_mul (measurable_matrix_transpose measurable_id) hM_meas

/-- Zero-bias factorization (`\label{app:noisy}`, Eq. `(D.3)`): when `A` and `z` are independent
and `𝔼[z] = 0`, `𝔼[Aᵀ M(A) z] = 𝔼[Aᵀ M(A)] 𝔼[z] = 0` for every measurable mass matrix `M`. -/
theorem indep_transpose_mul_mass_mulVec_noise_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {k n : ℕ} {μ : Measure Ω}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    {A : Ω → Matrix (Fin k) (Fin n) ℝ} {z : Ω → EuclideanSpace ℝ (Fin k)}
    (hind : IndepFun A z μ)
    (hK_int : ∀ i j, Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω)) i j) μ)
    (hz_int : Integrable z μ) (hz_zero : ∫ ω, z ω ∂μ = 0) :
    Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω)).toEuclideanLin (z ω)) μ ∧
      ∫ ω, ((A ω)ᵀ * M (A ω)).toEuclideanLin (z ω) ∂μ = 0 := by
  have hzj_int (j : Fin k) : Integrable (fun ω ↦ z ω j) μ := by
    simpa only [coordCLM_apply] using (coordCLM k j).integrable_comp hz_int
  have hind_ij (i : Fin n) (j : Fin k) :
      IndepFun (fun ω ↦ ((A ω)ᵀ * M (A ω)) i j) (fun ω ↦ z ω j) μ :=
    hind.comp ((Matrix.measurable_apply (i := i) (j := j)).comp
      (measurable_matrix_transpose_mul_self hM_meas)) (measurable_coord_euclideanSpace k j)
  have hprod_int (i : Fin n) (j : Fin k) :
      Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω)) i j * z ω j) μ :=
    (hind_ij i j).integrable_mul (hK_int i j) (hzj_int j)
  have hprod_zero (i : Fin n) (j : Fin k) :
      ∫ ω, ((A ω)ᵀ * M (A ω)) i j * z ω j ∂μ = 0 := by
    rw [(hind_ij i j).integral_fun_mul_eq_mul_integral
      (hK_int i j).aestronglyMeasurable (hzj_int j).aestronglyMeasurable,
      coord_integral_eq_zero_of_zero hz_int hz_zero j, mul_zero]
  have heq_coord (i : Fin n) : (fun ω ↦ (((A ω)ᵀ * M (A ω)).toEuclideanLin (z ω)) i) =
      fun ω ↦ ∑ j : Fin k, ((A ω)ᵀ * M (A ω)) i j * z ω j := by
    funext ω; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hint := integrable_euclideanSpace_of_coords fun i ↦ by
    rw [heq_coord i]; exact integrable_finsetSum Finset.univ fun j _ ↦ hprod_int i j
  refine ⟨hint, ?_⟩
  ext i
  have hc := (coordCLM n i).integral_comp_comm hint
  simp only [coordCLM_apply] at hc
  rw [← hc, heq_coord i, integral_finsetSum Finset.univ fun j _ ↦ hprod_int i j]
  exact Finset.sum_eq_zero fun j _ ↦ hprod_zero i j

/-- Unified zero-bias and normal-equation identity (`\label{app:noisy}`, Eqs. `(D.2)`–`(D.3)`):
when `b(ω) = A(ω) x^* - z(ω)` with `z` independent of `A` and `𝔼[z] = 0`,
`𝔼[Aᵀ M(A) (b - A x^*)] = 0` and `𝔼[Aᵀ M(A) b] = P̄ x^*`. -/
theorem noisy_zero_bias_and_fixedPoint {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    {A : Ω → Matrix (Fin k) (Fin n) ℝ} {z : Ω → EuclideanSpace ℝ (Fin k)}
    (hind : IndepFun A z μ)
    (hK_int : ∀ i j, Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω)) i j) μ)
    (hP_int : ∀ i j, Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω) * A ω) i j) μ)
    {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hP_eq : ∀ i j, ∫ ω, ((A ω)ᵀ * M (A ω) * A ω) i j ∂μ = Pbar i j)
    (hz_int : Integrable z μ) (hz_zero : ∫ ω, z ω ∂μ = 0)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    let b : Ω → EuclideanSpace ℝ (Fin k) := fun ω ↦ (A ω).toEuclideanLin xStar - z ω
    Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω)).toEuclideanLin (b ω - (A ω).toEuclideanLin xStar)) μ ∧
      ∫ ω, ((A ω)ᵀ * M (A ω)).toEuclideanLin (b ω - (A ω).toEuclideanLin xStar) ∂μ = 0 ∧
      Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω)).toEuclideanLin (b ω)) μ ∧
      ∫ ω, ((A ω)ᵀ * M (A ω)).toEuclideanLin (b ω) ∂μ = Pbar.toEuclideanLin xStar := by
  intro b
  obtain ⟨hKz_int, hKz_zero⟩ :=
    indep_transpose_mul_mass_mulVec_noise_integral_eq_zero hM_meas hind hK_int hz_int hz_zero
  have hres_eq :
      (fun ω ↦ ((A ω)ᵀ * M (A ω)).toEuclideanLin (b ω - (A ω).toEuclideanLin xStar)) =
        fun ω ↦ -(((A ω)ᵀ * M (A ω)).toEuclideanLin (z ω)) := by
    funext ω; simp [b, sub_sub_cancel_left, map_neg]
  have hPx_coord (i : Fin n) :
      Integrable (fun ω ↦ (((A ω)ᵀ * M (A ω) * A ω).toEuclideanLin xStar) i) μ ∧
        ∫ ω, (((A ω)ᵀ * M (A ω) * A ω).toEuclideanLin xStar) i ∂μ =
          (Pbar.toEuclideanLin xStar) i := by
    have heq : (fun ω ↦ (((A ω)ᵀ * M (A ω) * A ω).toEuclideanLin xStar) i) =
        fun ω ↦ ∑ j : Fin n, ((A ω)ᵀ * M (A ω) * A ω) i j * xStar j := by
      funext ω
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_assoc]
    have hint_i : Integrable (fun ω ↦ (((A ω)ᵀ * M (A ω) * A ω).toEuclideanLin xStar) i) μ := by
      rw [heq]; exact integrable_finsetSum Finset.univ fun j _ ↦ (hP_int i j).mul_const (xStar j)
    refine ⟨hint_i, ?_⟩
    rw [heq, integral_finsetSum Finset.univ fun j _ ↦ (hP_int i j).mul_const (xStar j)]
    simp_rw [integral_mul_const, hP_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hPx_int := integrable_euclideanSpace_of_coords fun i ↦ (hPx_coord i).1
  have hPx_eq : ∫ ω, ((A ω)ᵀ * M (A ω) * A ω).toEuclideanLin xStar ∂μ =
      Pbar.toEuclideanLin xStar := by
    ext i
    have hc := (coordCLM n i).integral_comp_comm hPx_int
    simp only [coordCLM_apply] at hc; rw [← hc, (hPx_coord i).2]
  have hb_eq : (fun ω ↦ ((A ω)ᵀ * M (A ω)).toEuclideanLin (b ω)) =
      fun ω ↦ ((A ω)ᵀ * M (A ω) * A ω).toEuclideanLin xStar -
        ((A ω)ᵀ * M (A ω)).toEuclideanLin (z ω) := by
    funext ω; simp [b, map_sub, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  refine ⟨by rw [hres_eq]; exact hKz_int.neg, by rw [hres_eq, integral_neg, hKz_zero, neg_zero],
    by rw [hb_eq]; exact hPx_int.sub hKz_int,
    by rw [hb_eq, integral_sub hPx_int hKz_int, hPx_eq, hKz_zero, sub_zero]⟩

/-- Fixed-point uniqueness `x^{(ρ)} = x^*` (`\label{app:noisy}`, Eqs. `(D.2)`–`(D.3)`):
any `x_ρ` with `x_ρ - x^* ∈ range(P̄)` solving `P̄ x_ρ = 𝔼[Aᵀ M(A) (A x^* - z)]` equals `x^*`. -/
theorem noisy_fixedPoint_eq_star {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ} {μ : Measure Ω}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    {A : Ω → Matrix (Fin k) (Fin n) ℝ} {z : Ω → EuclideanSpace ℝ (Fin k)}
    (hind : IndepFun A z μ)
    (hK_int : ∀ i j, Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω)) i j) μ)
    (hP_int : ∀ i j, Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω) * A ω) i j) μ)
    {Pbar : Matrix (Fin n) (Fin n) ℝ} (hPbar_symm : Pbar.IsHermitian)
    (hP_eq : ∀ i j, ∫ ω, ((A ω)ᵀ * M (A ω) * A ω) i j ∂μ = Pbar i j)
    (hz_int : Integrable z μ) (hz_zero : ∫ ω, z ω ∂μ = 0)
    {xStar x_ρ : EuclideanSpace ℝ (Fin n)}
    (hx_rng : x_ρ - xStar ∈ LinearMap.range Pbar.toEuclideanLin)
    (hnormal : Pbar.toEuclideanLin x_ρ =
      ∫ ω, ((A ω)ᵀ * M (A ω)).toEuclideanLin ((A ω).toEuclideanLin xStar - z ω) ∂μ) :
    x_ρ = xStar := by
  have hfp := (noisy_zero_bias_and_fixedPoint hM_meas hind hK_int hP_int hP_eq
    hz_int hz_zero xStar).2.2.2
  have hP0 : Pbar.toEuclideanLin (x_ρ - xStar) = 0 := by
    rw [map_sub, hnormal, hfp, sub_self]
  obtain ⟨u, hu⟩ := hx_rng
  have hnorm0 : ‖x_ρ - xStar‖ ^ 2 = 0 := by
    calc ‖x_ρ - xStar‖ ^ 2 = ⟪x_ρ - xStar, x_ρ - xStar⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪Pbar.toEuclideanLin u, x_ρ - xStar⟫_ℝ := by rw [hu]
      _ = ⟪u, Pbar.toEuclideanLin (x_ρ - xStar)⟫_ℝ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            hPbar_symm.eq]
      _ = 0 := by rw [hP0, inner_zero_right]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))

/-- For any finitely supported block law `ρ` with `range(P̄) = range(Aᵀ)`, the weighted
least-squares solution on the noiseless expectation `b̄ = A x^*` equals `x^*` whenever
`x^* ∈ range(Aᵀ)`. -/
theorem weightedLSSol_noisy_finite_eq_self {m n k : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ}
    (A : Matrix (Fin m) (Fin n) ℝ) {ρ : PMF (Matrix (Fin m) (Fin k) ℝ)}
    (hfin : ρ.support.Finite)
    (hM_psd : ∀ S ∈ ρ.support, (M (Sᵀ * A)).PosSemidef)
    (hrange : LinearMap.range (expectedProjMatrix M A ρ).toEuclideanLin =
      LinearMap.range Aᵀ.toEuclideanLin)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ LinearMap.range Aᵀ.toEuclideanLin) :
    weightedLSSol A (A.toEuclideanLin xStar) (expectedWeightMatrix M A ρ) = xStar := by
  let Wbar := expectedWeightMatrix M A ρ; let Pbar := expectedProjMatrix M A ρ
  let xRho := weightedLSSol A (A.toEuclideanLin xStar) Wbar
  have hP_zero : Pbar.toEuclideanLin (xStar - xRho) = 0 := by
    have hP_eq : Pbar = Aᵀ * Wbar * A :=
      expectedProjMatrix_eq_transpose_mul_expectedWeightMatrix_mul M A hfin
    have h1 : (Aᵀ * Wbar).toEuclideanLin (A.toEuclideanLin (xStar - xRho)) = 0 := by
      simpa [weightedResidual_def, map_sub] using
        transpose_mul_expectedWeightMatrix_mulVec_weightedResidual A (A.toEuclideanLin xStar)
          (posSemidef_expectedWeightMatrix hfin hM_psd)
    rw [hP_eq, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    exact h1
  obtain ⟨u, hu⟩ : xStar - xRho ∈ LinearMap.range Pbar.toEuclideanLin := by
    rw [hrange]; exact Submodule.sub_mem _ hxStar (weightedLSSol_mem_range_transpose A _ Wbar)
  have hnorm_zero : ‖xStar - xRho‖ ^ 2 = 0 := by
    calc ‖xStar - xRho‖ ^ 2
        = ⟪xStar - xRho, xStar - xRho⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪Pbar.toEuclideanLin u, xStar - xRho⟫_ℝ := by rw [hu]
      _ = ⟪u, Pbar.toEuclideanLin (xStar - xRho)⟫_ℝ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            (posSemidef_expectedProjMatrix hfin hM_psd).isHermitian.eq]
      _ = 0 := by rw [hP_zero, inner_zero_right]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))).symm

private lemma measurable_rowMatrixOf (k n : ℕ) :
    Measurable (fun rows : Fin k → EuclideanSpace ℝ (Fin n) ↦
      Matrix.of fun i j ↦ rows i j) :=
  measurable_matrix_iff.mpr fun i j ↦
    (measurable_coord_euclideanSpace n j).comp (measurable_pi_apply i)

/-- Distribution of a `k × n` block matrix `A_t` whose `k` rows are drawn i.i.d. from `νa`
(`\label{app:noisy}`, line 1042). -/
def rowBlockMeasure (k : ℕ) {n : ℕ} (νa : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (Matrix (Fin k) (Fin n) ℝ) :=
  (Measure.pi fun _ : Fin k ↦ νa).map (fun rows ↦ Matrix.of fun i j ↦ rows i j)

/-- Definitional expansion of `rowBlockMeasure`. -/
theorem rowBlockMeasure_def (k : ℕ) {n : ℕ} (νa : Measure (EuclideanSpace ℝ (Fin n))) :
    rowBlockMeasure k νa =
      (Measure.pi fun _ : Fin k ↦ νa).map (fun rows ↦ Matrix.of fun i j ↦ rows i j) := by rfl

/-- `rowBlockMeasure k νa` is a probability measure whenever `νa` is. -/
theorem isProbabilityMeasure_rowBlockMeasure (k : ℕ) {n : ℕ}
    (νa : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure νa] :
    IsProbabilityMeasure (rowBlockMeasure k νa) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rowMatrixOf k n).aemeasurable).mpr inferInstance

/-- Pushing forward `rowBlockMeasure k νa` along row `0` recovers `νa` when `1 ≤ k`. -/
theorem map_row0_rowBlockMeasure {k n : ℕ} (hk : 1 ≤ k)
    (νa : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure νa] :
    (rowBlockMeasure k νa).map (fun X : Matrix (Fin k) (Fin n) ℝ ↦ WithLp.toLp 2 (X ⟨0, hk⟩)) =
      νa := by
  have hrow0 : Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ WithLp.toLp 2 (X ⟨0, hk⟩)) :=
    (measurable_euclideanSpace_iff.mpr fun j ↦ Matrix.measurable_apply)
  have hcomp :
      (fun X : Matrix (Fin k) (Fin n) ℝ ↦ WithLp.toLp 2 (X ⟨0, hk⟩)) ∘
        (fun rows : Fin k → EuclideanSpace ℝ (Fin n) ↦ Matrix.of fun i j ↦ rows i j) =
        Function.eval ⟨0, hk⟩ := by
    funext rows; ext j; rfl
  rw [rowBlockMeasure_def, Measure.map_map hrow0 (measurable_rowMatrixOf k n), hcomp]
  exact (measurePreserving_eval (fun _ : Fin k ↦ νa) ⟨0, hk⟩).map_eq

/-- Distribution of a length-`k` noise vector `z_t` with i.i.d. entries drawn from `νz`
(`\label{app:noisy}`, line 1042). -/
def noiseBlockMeasure (k : ℕ) (νz : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  (Measure.pi fun _ : Fin k ↦ νz).map (WithLp.toLp 2)

/-- Definitional expansion of `noiseBlockMeasure`. -/
theorem noiseBlockMeasure_def (k : ℕ) (νz : Measure ℝ) :
    noiseBlockMeasure k νz = (Measure.pi fun _ : Fin k ↦ νz).map (WithLp.toLp 2) := by rfl

private lemma measurable_toLp2 (k : ℕ) :
    Measurable (WithLp.toLp 2 : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k)) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toContinuousLinearEquiv.continuous.measurable

/-- `noiseBlockMeasure k νz` is a probability measure whenever `νz` is. -/
theorem isProbabilityMeasure_noiseBlockMeasure (k : ℕ) (νz : Measure ℝ)
    [IsProbabilityMeasure νz] : IsProbabilityMeasure (noiseBlockMeasure k νz) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_toLp2 k).aemeasurable).mpr inferInstance

/-- Square-norm integrability and second moment `∫ ‖z‖² = k ∫ r²` for `noiseBlockMeasure k νz`. -/
theorem noiseBlockMeasure_sq_moments (k : ℕ) {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) (noiseBlockMeasure k νz) ∧
      ∫ z : EuclideanSpace ℝ (Fin k), ‖z‖ ^ 2 ∂(noiseBlockMeasure k νz) =
        (k : ℝ) * ∫ r : ℝ, r ^ 2 ∂νz := by
  have hpi_sq (j : Fin k) :
      Integrable (fun u : Fin k → ℝ ↦ (u j) ^ 2) (Measure.pi fun _ : Fin k ↦ νz) ∧
        ∫ u : Fin k → ℝ, (u j) ^ 2 ∂(Measure.pi fun _ : Fin k ↦ νz) = ∫ r : ℝ, r ^ 2 ∂νz := by
    have hmp := measurePreserving_eval (fun _ : Fin k ↦ νz) j
    have heval : Measurable (fun u : Fin k → ℝ ↦ u j) := measurable_pi_apply j
    have hz' : Integrable (fun r : ℝ ↦ r ^ 2)
        ((Measure.pi fun _ : Fin k ↦ νz).map (Function.eval j)) := by
      rw [hmp.map_eq]; exact hz_sq
    refine ⟨hz'.comp_measurable heval, ?_⟩
    calc ∫ u : Fin k → ℝ, (u j) ^ 2 ∂(Measure.pi fun _ : Fin k ↦ νz)
        = ∫ r : ℝ, r ^ 2 ∂((Measure.pi fun _ : Fin k ↦ νz).map (fun u : Fin k → ℝ ↦ u j)) :=
          (integral_map heval.aemeasurable
            (continuous_pow 2).measurable.aestronglyMeasurable).symm
      _ = ∫ r : ℝ, r ^ 2 ∂νz := by
          rw [show (fun u : Fin k → ℝ ↦ u j) = Function.eval j from rfl, hmp.map_eq]
  have hnorm_comp : (fun u : Fin k → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 2) =
      fun u ↦ ∑ j : Fin k, (u j) ^ 2 := by
    funext u; rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_int : Integrable (fun u : Fin k → ℝ ↦ ∑ j : Fin k, (u j) ^ 2)
      (Measure.pi fun _ : Fin k ↦ νz) :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hpi_sq j).1
  have hint_norm :
      Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ ‖z‖ ^ 2) (noiseBlockMeasure k νz) := by
    rw [noiseBlockMeasure_def, integrable_map_measure
      (continuous_norm.measurable.pow_const 2).aestronglyMeasurable
      (measurable_toLp2 k).aemeasurable]
    change Integrable (fun u : Fin k → ℝ ↦ ‖WithLp.toLp 2 u‖ ^ 2) _
    rwa [hnorm_comp]
  refine ⟨hint_norm, ?_⟩
  rw [noiseBlockMeasure_def, integral_map (measurable_toLp2 k).aemeasurable
    (continuous_norm.measurable.pow_const 2).aestronglyMeasurable]
  change ∫ u : Fin k → ℝ, ‖WithLp.toLp 2 u‖ ^ 2 ∂(Measure.pi fun _ : Fin k ↦ νz) = _
  rw [hnorm_comp, integral_finsetSum Finset.univ fun j _ ↦ (hpi_sq j).1]
  simp_rw [fun j ↦ (hpi_sq j).2]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Zero mean `∫ z = 0` for `noiseBlockMeasure k νz` when `∫ r = 0`. -/
theorem integral_noiseBlockMeasure_eq_zero (k : ℕ) {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0) :
    ∫ z : EuclideanSpace ℝ (Fin k), z ∂(noiseBlockMeasure k νz) = 0 := by
  have := isProbabilityMeasure_noiseBlockMeasure k νz
  have hint_sq := (noiseBlockMeasure_sq_moments k hz_sq).1
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin k) ↦ z) (noiseBlockMeasure k νz) :=
    integrable_of_norm_sq aestronglyMeasurable_id (by simpa using hint_sq)
  ext j
  have hc := (coordCLM k j).integral_comp_comm hint_z
  simp only [coordCLM_apply] at hc
  rw [← hc, noiseBlockMeasure_def, integral_map (measurable_toLp2 k).aemeasurable
    (measurable_coord_euclideanSpace k j).aestronglyMeasurable]
  change ∫ u : Fin k → ℝ, id (u j) ∂(Measure.pi fun _ : Fin k ↦ νz) = 0
  have heval : Measurable (fun u : Fin k → ℝ ↦ u j) := measurable_pi_apply j
  have hmap := (measurePreserving_eval (fun _ : Fin k ↦ νz) j).map_eq
  calc ∫ u : Fin k → ℝ, id (u j) ∂(Measure.pi fun _ : Fin k ↦ νz)
      = ∫ r : ℝ, id r ∂((Measure.pi fun _ : Fin k ↦ νz).map (fun u : Fin k → ℝ ↦ u j)) :=
        (integral_map heval.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ r : ℝ, r ∂νz := by
        rw [show (fun u : Fin k → ℝ ↦ u j) = Function.eval j from rfl, hmap]; rfl
    _ = 0 := hz_zero

/-- Expected projection matrix `P̄ = 𝔼_{X ∼ νA}[Xᵀ M(X) X]`. -/
def expectedBlockProj {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (νA : Measure (Matrix (Fin k) (Fin n) ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ X, (Xᵀ * M X * X) i j ∂νA

/-- Definitional expansion of `expectedBlockProj`. -/
theorem expectedBlockProj_def {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (νA : Measure (Matrix (Fin k) (Fin n) ℝ)) :
    expectedBlockProj M νA = Matrix.of fun i j ↦ ∫ X, (Xᵀ * M X * X) i j ∂νA := by rfl

/-- Single-step noisy variance `V = 𝔼‖(Aᵀ M(A)) z‖²` under `νA × νZ`. -/
def noisyStepVariance {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (νA : Measure (Matrix (Fin k) (Fin n) ℝ))
    (νZ : Measure (EuclideanSpace ℝ (Fin k))) : ℝ :=
  ∫ p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k),
    ‖(p.1ᵀ * M p.1).toEuclideanLin p.2‖ ^ 2 ∂(νA.prod νZ)

/-- Definitional expansion of `noisyStepVariance`. -/
theorem noisyStepVariance_def {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ)
    (νA : Measure (Matrix (Fin k) (Fin n) ℝ))
    (νZ : Measure (EuclideanSpace ℝ (Fin k))) :
    noisyStepVariance M νA νZ =
      ∫ p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k),
        ‖(p.1ᵀ * M p.1).toEuclideanLin p.2‖ ^ 2 ∂(νA.prod νZ) := by rfl

end ZeroBiasAndBlockModel

/-! ### 3. Projection properties and unified noisy convergence (`app:noisy`) -/

section UnifiedNoisyConvergence

private def toEuclideanLinCLM (k n : ℕ) :
    Matrix (Fin k) (Fin n) ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.toEuclideanLin.toContinuousLinearMap
      map_add' := fun X Y ↦ by
        ext v : 1; exact congrArg (· v) (map_add Matrix.toEuclideanLin X Y)
      map_smul' := fun c X ↦ by
        ext v : 1; exact congrArg (· v) (map_smul Matrix.toEuclideanLin c X) }

private lemma measurable_matrix_mulVec_const {k n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) :
    Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ X.toEuclideanLin xStar) :=
  ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin k)) xStar).continuous.measurable).comp
    (toEuclideanLinCLM k n).continuous.measurable

private lemma measurable_stepProj {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M) :
    Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ Xᵀ * M X * X) :=
  measurable_matrix_mul (measurable_matrix_transpose_mul_self hM_meas) measurable_id

private lemma measurable_one_sub_stepProj {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M) :
    Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ 1 - Xᵀ * M X * X) :=
  measurable_matrix_sub measurable_const (measurable_stepProj hM_meas)

private lemma psd_le_one_entry_bound {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_psd : B.PosSemidef) (hB_le : B ≤ 1) (i j : Fin n) : |B i j| ≤ 2 := by
  have hdiag (r : Fin n) : B r r ≤ 1 := by
    have hd := (Matrix.le_iff.mp hB_le).diag_nonneg (i := r)
    simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hd; linarith
  have hsymm : B j i = B i j :=
    (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j i) hB_psd.isHermitian.eq).symm
  have hplus := hB_psd.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have hminus := hB_psd.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.sub_apply,
    Pi.single_apply, add_mul, sub_mul, mul_add, mul_sub, ite_mul, zero_mul, one_mul,
    mul_ite, mul_zero, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsymm] at hplus hminus
  rw [abs_le]; constructor <;> linarith [hdiag i, hdiag j]

private lemma bilinear_toEuclideanLin_eq_sum {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, B.toEuclideanLin v⟫_ℝ = ∑ i : Fin n, ∑ j : Fin n, B i j * (v i * v j) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma quad_form_integral {α : Type*} [MeasurableSpace α] {n : ℕ} {ν : Measure α}
    (B : α → Matrix (Fin n) (Fin n) ℝ) (Bbar : Matrix (Fin n) (Fin n) ℝ)
    (hB_int : ∀ i j, Integrable (fun x ↦ B x i j) ν)
    (hB_eq : ∀ i j, ∫ x, B x i j ∂ν = Bbar i j) (v : Fin n → ℝ) :
    star v ⬝ᵥ (Bbar *ᵥ v) = ∫ x, star v ⬝ᵥ (B x *ᵥ v) ∂ν := by
  have hcomm (x : α) :
      ∑ i : Fin n, ∑ j : Fin n, v i * (B x i j * v j) =
        ∑ i : Fin n, ∑ j : Fin n, B x i j * (v i * v j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [star_trivial, dotProduct, Matrix.mulVec_apply, Matrix.row_apply,
    Finset.mul_sum, hcomm]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hB_int i j).mul_const (v i * v j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hB_int i j).mul_const (v i * v j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, hB_eq i j]; ring

private lemma expectedBlockProj_inner_eq {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    {νA : Measure (Matrix (Fin k) (Fin n) ℝ)} [IsProbabilityMeasure νA]
    (v : EuclideanSpace ℝ (Fin n)) :
    (∀ i j, Integrable (fun X ↦ (Xᵀ * M X * X) i j) νA) ∧
      Integrable (fun X ↦ ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ) νA ∧
      ⟪v, (expectedBlockProj M νA).toEuclideanLin v⟫_ℝ =
        ∫ X, ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ ∂νA := by
  have hP_int (i j : Fin n) : Integrable (fun X ↦ (Xᵀ * M X * X) i j) νA :=
    Integrable.of_bound
      ((Matrix.measurable_apply.comp (measurable_stepProj hM_meas)).aestronglyMeasurable) 2
      (Eventually.of_forall fun X ↦ by
        simpa [Real.norm_eq_abs] using psd_le_one_entry_bound (hP_psd X) (hP_le X) i j)
  have hterm (i j : Fin n) : Integrable (fun X ↦ (Xᵀ * M X * X) i j * (v i * v j)) νA :=
    (hP_int i j).mul_const (v i * v j)
  have heq : (fun X ↦ ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ) =
      fun X ↦ ∑ i : Fin n, ∑ j : Fin n, (Xᵀ * M X * X) i j * (v i * v j) :=
    funext fun X ↦ bilinear_toEuclideanLin_eq_sum _ v
  have hint_q : Integrable (fun X ↦ ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ) νA := by
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm i j
  refine ⟨hP_int, hint_q, ?_⟩
  rw [bilinear_toEuclideanLin_eq_sum, heq,
    integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, expectedBlockProj_def, Matrix.of_apply]

private lemma range_transpose_le_range_of_ker_le {k n : ℕ}
    {Pbar : Matrix (Fin n) (Fin n) ℝ} (hPbar : Pbar.IsHermitian)
    {X : Matrix (Fin k) (Fin n) ℝ}
    (hker : LinearMap.ker Pbar.toEuclideanLin ≤ LinearMap.ker X.toEuclideanLin) :
    LinearMap.range Xᵀ.toEuclideanLin ≤ LinearMap.range Pbar.toEuclideanLin := by
  have h1 := Submodule.orthogonal_le hker
  rw [LinearMap.orthogonal_ker, LinearMap.orthogonal_ker,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial, hPbar.eq] at h1
  exact h1

private lemma ae_mulVec_eq_zero_of_inner_expectedBlockProj_eq_zero {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    (hKer : ∀ X (v : EuclideanSpace ℝ (Fin n)),
      ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ = 0 → X.toEuclideanLin v = 0)
    {νA : Measure (Matrix (Fin k) (Fin n) ℝ)} [IsProbabilityMeasure νA]
    (v : EuclideanSpace ℝ (Fin n)) (hv : ⟪v, (expectedBlockProj M νA).toEuclideanLin v⟫_ℝ = 0) :
    ∀ᵐ X ∂νA, X.toEuclideanLin v = 0 := by
  obtain ⟨_, hint_q, heq_q⟩ := expectedBlockProj_inner_eq (νA := νA) hM_meas hP_psd hP_le v
  have hzero : ∫ X, ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ ∂νA = 0 := heq_q.symm.trans hv
  have hnn : 0 ≤ᵐ[νA] fun X ↦ ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ :=
    Eventually.of_forall fun X ↦ by
      have hd := (hP_psd X).dotProduct_mulVec_nonneg v.ofLp
      simpa [Matrix.mul_assoc, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct_comm, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hd
  have hae_q : ∀ᵐ X ∂νA, ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint_q).mp hzero
  filter_upwards [hae_q] with X hX using hKer X v hX

private lemma ae_row_inner_eq_zero_of_ae_mulVec_eq_zero {k n : ℕ} (hk : 1 ≤ k)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (v : EuclideanSpace ℝ (Fin n))
    (haeX : ∀ᵐ X ∂(rowBlockMeasure k νa), X.toEuclideanLin v = 0) :
    ∀ᵐ a ∂νa, ⟪a, v⟫_ℝ = 0 := by
  let row0 : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) :=
    fun X ↦ WithLp.toLp 2 (X ⟨0, hk⟩)
  have hrow0 : Measurable row0 := measurable_euclideanSpace_iff.mpr fun _ ↦
    Matrix.measurable_apply
  have hmp : MeasurePreserving row0 (rowBlockMeasure k νa) νa :=
    ⟨hrow0, map_row0_rowBlockMeasure hk νa⟩
  have hS : MeasurableSet {a : EuclideanSpace ℝ (Fin n) | ⟪a, v⟫_ℝ = 0} :=
    (Continuous.inner continuous_id continuous_const).measurable (measurableSet_singleton 0)
  have hae_mem :
      ∀ᵐ X ∂(rowBlockMeasure k νa), row0 X ∈ {a : EuclideanSpace ℝ (Fin n) | ⟪a, v⟫_ℝ = 0} := by
    filter_upwards [haeX] with X hX
    have hc : (X.toEuclideanLin v) ⟨0, hk⟩ = 0 := by rw [hX]; rfl
    simpa [row0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec] using hc
  have hcompl :
      {a : EuclideanSpace ℝ (Fin n) | ¬ ⟪a, v⟫_ℝ = 0} =
        {a : EuclideanSpace ℝ (Fin n) | ⟪a, v⟫_ℝ = 0}ᶜ := rfl
  rw [ae_iff, hcompl, ← hmp.map_eq, Measure.map_apply hrow0 hS.compl]
  exact ae_iff.mp hae_mem

/-- Structural spectral and range properties of `P̄ = expectedBlockProj M (rowBlockMeasure k νa)`:
`P̄.PosSemidef`, `P̄ ≤ 1`, `P̄ ≠ 0`, `0 < P̄.minPosSingularValue`, and
`∀ᵐ X, range(Xᵀ) ≤ range(P̄)`. -/
theorem expectedBlockProj_props {k n : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    (hKer : ∀ X (v : EuclideanSpace ℝ (Fin n)),
      ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ = 0 → X.toEuclideanLin v = 0)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0)) :
    let νA := rowBlockMeasure k νa
    let Pbar := expectedBlockProj M νA
    (∀ i j, Integrable (fun X ↦ (Xᵀ * M X * X) i j) νA) ∧
      Pbar.PosSemidef ∧ Pbar ≤ 1 ∧ Pbar ≠ 0 ∧ 0 < Pbar.minPosSingularValue ∧
      (∀ᵐ X ∂νA, LinearMap.range Xᵀ.toEuclideanLin ≤ LinearMap.range Pbar.toEuclideanLin) := by
  intro νA Pbar
  have := isProbabilityMeasure_rowBlockMeasure k νa
  have hP_int (i j : Fin n) : Integrable (fun X ↦ (Xᵀ * M X * X) i j) νA :=
    (expectedBlockProj_inner_eq hM_meas hP_psd hP_le 0).1 i j
  have hPbar_psd : Pbar.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Pbar, expectedBlockProj_def,
        Matrix.of_apply]
      exact integral_congr_ae (Eventually.of_forall fun X ↦
        congrArg (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B i j) (hP_psd X).isHermitian.eq)
    · rw [quad_form_integral (fun X ↦ Xᵀ * M X * X) Pbar hP_int (fun _ _ ↦ rfl) v]
      exact integral_nonneg fun X ↦ (hP_psd X).dotProduct_mulVec_nonneg v
  have hPbar_le : Pbar ≤ 1 := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.sub hPbar_psd.isHermitian, fun v ↦ ?_⟩
    rw [quad_form_integral (fun X ↦ 1 - Xᵀ * M X * X) (1 - Pbar)
      (fun i j ↦ (integrable_const _).sub (hP_int i j))
      (fun i j ↦ by
        simp only [Matrix.sub_apply]
        rw [integral_sub (integrable_const _) (hP_int i j), integral_const, probReal_univ,
          one_smul]; rfl) v]
    exact integral_nonneg fun X ↦ (Matrix.le_iff.mp (hP_le X)).dotProduct_mulVec_nonneg v
  have hPne : Pbar ≠ 0 := by
    intro h0
    have hae_row (j : Fin n) : ∀ᵐ a ∂νa, a j = 0 := by
      let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
      have haeX := ae_mulVec_eq_zero_of_inner_expectedBlockProj_eq_zero (νA := νA)
        hM_meas hP_psd hP_le hKer ej (by rw [show expectedBlockProj M νA = 0 from h0]; simp)
      filter_upwards [ae_row_inner_eq_zero_of_ae_mulVec_eq_zero hk ej haeX] with a ha
      simpa [ej, EuclideanSpace.inner_single_right] using ha
    apply ha_nz
    filter_upwards [ae_all_iff.mpr hae_row] with a ha; ext j; exact ha j
  have hα_pos : 0 < Pbar.minPosSingularValue := Matrix.minPosSingularValue_pos_iff.mpr hPne
  have hae_rng :
      ∀ᵐ X ∂νA, LinearMap.range Xᵀ.toEuclideanLin ≤ LinearMap.range Pbar.toEuclideanLin := by
    let K := LinearMap.ker Pbar.toEuclideanLin
    let bK := Module.finBasis ℝ K
    have hae_b (i : Fin (Module.finrank ℝ K)) :
        ∀ᵐ X ∂νA, X.toEuclideanLin (bK i).1 = 0 :=
      ae_mulVec_eq_zero_of_inner_expectedBlockProj_eq_zero hM_meas hP_psd hP_le hKer (bK i).1
        (by have hbK : Pbar.toEuclideanLin (bK i).1 = 0 := (bK i).2; rw [hbK, inner_zero_right])
    filter_upwards [ae_all_iff.mpr hae_b] with X hX
    refine range_transpose_le_range_of_ker_le hPbar_psd.isHermitian fun v hv ↦ ?_
    let w : K := ⟨v, hv⟩
    have hsum : (∑ i, bK.repr w i • (bK i).1) = v := by
      have h := congrArg Subtype.val (bK.sum_repr w)
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    change X.toEuclideanLin v = 0
    rw [← hsum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, hX i, smul_zero]
  exact ⟨hP_int, hPbar_psd, hPbar_le, hPne, hα_pos, hae_rng⟩

/-- Positive definiteness of `expectedBlockProj M (rowBlockMeasure k νa)` whenever the single-row
covariance quadratic form `𝔼[(aᵀ v)²]` is strictly positive for all `v ≠ 0`. -/
theorem posDef_expectedBlockProj_of_cov_posDef {k n : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    (hKer : ∀ X (v : EuclideanSpace ℝ (Fin n)),
      ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ = 0 → X.toEuclideanLin v = 0)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_pd : ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ∫ a, ⟪a, v⟫_ℝ ^ 2 ∂νa) :
    (expectedBlockProj M (rowBlockMeasure k νa)).PosDef := by
  have := isProbabilityMeasure_rowBlockMeasure k νa
  have hP_int (i j : Fin n) :
      Integrable (fun X ↦ (Xᵀ * M X * X) i j) (rowBlockMeasure k νa) :=
    (expectedBlockProj_inner_eq hM_meas hP_psd hP_le 0).1 i j
  have hPbar_psd : (expectedBlockProj M (rowBlockMeasure k νa)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, expectedBlockProj_def,
        Matrix.of_apply]
      exact integral_congr_ae (Eventually.of_forall fun X ↦
        congrArg (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B i j) (hP_psd X).isHermitian.eq)
    · rw [quad_form_integral (fun X ↦ Xᵀ * M X * X) (expectedBlockProj M (rowBlockMeasure k νa))
        hP_int (fun _ _ ↦ rfl) v]
      exact integral_nonneg fun X ↦ (hP_psd X).dotProduct_mulVec_nonneg v
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hPbar_psd.isHermitian fun v hv ↦ ?_
  refine lt_of_le_of_ne (hPbar_psd.dotProduct_mulVec_nonneg v) fun heq ↦ ?_
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  have hw0 : ⟪w, (expectedBlockProj M (rowBlockMeasure k νa)).toEuclideanLin w⟫_ℝ = 0 := by
    rw [← heq.symm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  have haeX := ae_mulVec_eq_zero_of_inner_expectedBlockProj_eq_zero hM_meas hP_psd hP_le hKer w hw0
  have hae_a := ae_row_inner_eq_zero_of_ae_mulVec_eq_zero hk w haeX
  have hint0 : ∫ a : EuclideanSpace ℝ (Fin n), ⟪a, w⟫_ℝ ^ 2 ∂νa = 0 := by
    have hae_sq : (fun a : EuclideanSpace ℝ (Fin n) ↦ ⟪a, w⟫_ℝ ^ 2) =ᵐ[νa] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hae_a] with a ha; simp [ha]
    rw [integral_congr_ae hae_sq, integral_zero]
  have hw_ne : w ≠ 0 := fun h ↦ hv (congrArg WithLp.ofLp h)
  exact (ha_pd w hw_ne).ne' hint0

private lemma law_prod_projections {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {νA : Measure α} {νZ : Measure β}
    [IsProbabilityMeasure νA] [IsProbabilityMeasure νZ]
    {A : Ω → α} {z : Ω → β}
    (hAZ_law : HasLaw (fun ω ↦ (A ω, z ω)) (νA.prod νZ) μ) :
    HasLaw A νA μ ∧ HasLaw z νZ μ ∧ IndepFun A z μ := by
  have : IsFiniteMeasure μ := hAZ_law.isFiniteMeasure
  have hA : HasLaw A νA μ := MeasureTheory.measurePreserving_fst.fun_comp_hasLaw hAZ_law
  have hz : HasLaw z νZ μ := MeasureTheory.measurePreserving_snd.fun_comp_hasLaw hAZ_law
  exact ⟨hA, hz, (indepFun_iff_hasLaw_prodMk_prod hA hz).mpr hAZ_law⟩

private lemma noisy_quad_step_expect_le {Ω : Type*} {m_past : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    {A : Ω → Matrix (Fin k) (Fin n) ℝ} (hA_meas : Measurable A)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef)
    (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hP_int : ∀ i j, Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω) * A ω) i j) μ)
    (hP_eq : ∀ i j, ∫ ω, ((A ω)ᵀ * M (A ω) * A ω) i j ∂μ = Pbar i j)
    (hPbar_psd : Pbar.PosSemidef) (hPbar_le : Pbar ≤ 1)
    (hm_le : m_past ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap A inferInstance) m_past μ)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy_sm : StronglyMeasurable[m_past] y)
    (hy_sq : Integrable (fun ω ↦ ‖y ω‖ ^ 2) μ)
    (hy_rng : ∀ᵐ ω ∂μ, y ω ∈ LinearMap.range Pbar.toEuclideanLin) :
    let P : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun X ↦ Xᵀ * M X * X
    Integrable (fun ω ↦ ‖(1 - P (A ω)).toEuclideanLin (y ω)‖ ^ 2) μ ∧
      ∫ ω, ‖(1 - P (A ω)).toEuclideanLin (y ω)‖ ^ 2 ∂μ ≤
        (1 - Pbar.minPosSingularValue) * ∫ ω, ‖y ω‖ ^ 2 ∂μ := by
  intro P
  let Q : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun X ↦ (1 - P X)ᵀ * (1 - P X)
  have h1P_meas : Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ 1 - P X) :=
    measurable_one_sub_stepProj hM_meas
  have hQ_meas : Measurable Q :=
    measurable_matrix_mul (measurable_matrix_transpose h1P_meas) h1P_meas
  have hQ_le_1P (X : Matrix (Fin k) (Fin n) ℝ) : Q X ≤ 1 - P X := by
    have hsymm : (1 - P X)ᵀ = 1 - P X := by
      rw [Matrix.transpose_sub, Matrix.transpose_one,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, (hP_psd X).isHermitian.eq]
    dsimp only [Q]
    rw [show (1 - P X)ᵀ * (1 - P X) = (1 - P X) ^ 2 by rw [sq, hsymm]]
    exact sq_one_sub_le_one_sub_of_posSemidef_le_one (hP_psd X) (hP_le X)
  have hQ_psd (X : Matrix (Fin k) (Fin n) ℝ) : (Q X).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, star_trivial, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (((1 - P X) *ᵥ v) i)
  have hQ_int (i j : Fin n) : Integrable (fun ω ↦ Q (A ω) i j) μ := by
    have hQ_m : Measurable (fun ω ↦ Q (A ω) i j) :=
      ((Matrix.measurable_apply (i := i) (j := j)).comp hQ_meas).comp hA_meas
    refine Integrable.of_bound hQ_m.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ ?_)
    have h0P : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ P (A ω) :=
      Matrix.le_iff.mpr (by simpa using hP_psd (A ω))
    simpa [Real.norm_eq_abs] using psd_le_one_entry_bound (hQ_psd (A ω))
      ((hQ_le_1P (A ω)).trans (sub_le_iff_le_add.mpr (le_add_of_nonneg_right h0P))) i j
  have hy_ae : AEStronglyMeasurable y μ := (hy_sm.mono hm_le).aestronglyMeasurable
  have hyy_int (i j : Fin n) : Integrable (fun ω ↦ y ω i * y ω j) μ :=
    integrable_coord_mul_of_sq hy_ae hy_ae hy_sq hy_sq i j
  have hind_ij (i j : Fin n) :
      IndepFun (fun ω ↦ Q (A ω) i j) (fun ω ↦ y ω i * y ω j) μ := by
    have hQi : Measurable[MeasurableSpace.comap A inferInstance] (fun ω ↦ Q (A ω) i j) :=
      ((Matrix.measurable_apply (i := i) (j := j)).comp hQ_meas).comp
        (@Measurable.of_comap_le _ _ (MeasurableSpace.comap A inferInstance) _ A le_rfl)
    have hyi := (@measurable_euclideanSpace_iff Ω m_past n _).mp hy_sm.measurable i
    have hyj := (@measurable_euclideanSpace_iff Ω m_past n _).mp hy_sm.measurable j
    exact (IndepFun_iff_Indep _ _ _).mpr fun s t hs ht ↦
      hind s t (hQi.comap_le s hs) ((hyi.mul hyj).comap_le t ht)
  have hterm_int (i j : Fin n) : Integrable (fun ω ↦ Q (A ω) i j * (y ω i * y ω j)) μ :=
    (hind_ij i j).integrable_mul (hQ_int i j) (hyy_int i j)
  have hnorm_eq : (fun ω ↦ ‖(1 - P (A ω)).toEuclideanLin (y ω)‖ ^ 2) =
      fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, Q (A ω) i j * (y ω i * y ω j) := by
    funext ω
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_toEuclideanLin_apply]
    exact bilinear_toEuclideanLin_eq_sum (Q (A ω)) (y ω)
  let Qbar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ∫ ω, Q (A ω) i j ∂μ
  have hQbar_psd : Qbar.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Qbar, Matrix.of_apply]
      exact integral_congr_ae (Eventually.of_forall fun ω ↦
        congrArg (fun B : Matrix (Fin n) (Fin n) ℝ ↦ B i j) (hQ_psd (A ω)).isHermitian.eq)
    · rw [quad_form_integral (fun ω ↦ Q (A ω)) Qbar hQ_int (fun _ _ ↦ (Matrix.of_apply _ _ _).symm)
        v]
      exact integral_nonneg fun ω ↦ (hQ_psd (A ω)).dotProduct_mulVec_nonneg v
  have hQbar_le : Qbar ≤ 1 - Pbar := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(Matrix.isHermitian_one.sub hPbar_psd.isHermitian).sub hQbar_psd.isHermitian,
      fun v ↦ ?_⟩
    rw [quad_form_integral (fun ω ↦ 1 - P (A ω) - Q (A ω)) (1 - Pbar - Qbar)
      (fun i j ↦ ((integrable_const _).sub (hP_int i j)).sub (hQ_int i j))
      (fun i j ↦ by
        have h1P_int : Integrable (fun ω ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j - P (A ω) i j) μ :=
          (integrable_const _).sub (hP_int i j)
        simp only [Matrix.sub_apply]
        rw [integral_sub h1P_int (hQ_int i j),
          integral_sub (integrable_const _) (hP_int i j), integral_const]
        simp [hP_eq, Qbar, Matrix.of_apply]) v]
    exact integral_nonneg fun ω ↦ (Matrix.le_iff.mp (hQ_le_1P (A ω))).dotProduct_mulVec_nonneg v
  have hint_Qbar : Integrable (fun ω ↦ ⟪y ω, Qbar.toEuclideanLin (y ω)⟫_ℝ) μ := by
    simp_rw [bilinear_toEuclideanLin_eq_sum Qbar]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hyy_int i j).const_mul (Qbar i j)
  have hint_eq : ∫ ω, ‖(1 - P (A ω)).toEuclideanLin (y ω)‖ ^ 2 ∂μ =
      ∫ ω, ⟪y ω, Qbar.toEuclideanLin (y ω)⟫_ℝ ∂μ := by
    simp_rw [hnorm_eq, bilinear_toEuclideanLin_eq_sum Qbar]
    rw [integral_finsetSum Finset.univ (fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j),
      integral_finsetSum Finset.univ (fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hyy_int i j).const_mul (Qbar i j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j,
      integral_finsetSum Finset.univ fun j _ ↦ (hyy_int i j).const_mul (Qbar i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hind_ij i j).integral_fun_mul_eq_mul_integral
      (hQ_int i j).aestronglyMeasurable (hyy_int i j).aestronglyMeasurable, integral_const_mul]
    simp only [Qbar, Matrix.of_apply]
  refine ⟨by
    rw [hnorm_eq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j, ?_⟩
  rw [hint_eq]
  refine (integral_mono_ae hint_Qbar (hy_sq.const_mul (1 - Pbar.minPosSingularValue)) ?_).trans_eq
    (integral_const_mul _ _)
  filter_upwards [hy_rng] with ω hω
  have h1 := weightedNorm_sq_le_of_le hQbar_psd (Matrix.le_iff.mp hPbar_le) hQbar_le (y ω)
  rw [Matrix.weightedNorm_sq_of_posSemidef hQbar_psd,
    Matrix.weightedNorm_sq_of_posSemidef (Matrix.le_iff.mp hPbar_le)] at h1
  exact h1.trans (by simpa [pow_one] using
    inner_one_sub_pow_le_of_mem_range hPbar_psd hPbar_le hω 1)

private lemma noisy_cross_step_expect_eq_zero {Ω : Type*} {m_past : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    {A : Ω → Matrix (Fin k) (Fin n) ℝ} {z : Ω → EuclideanSpace ℝ (Fin k)}
    (hA_meas : Measurable A) (hz_meas : Measurable z)
    (hind_Az : IndepFun A z μ)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef)
    (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    (hK_int : ∀ i j, Integrable (fun ω ↦ ((A ω)ᵀ * M (A ω)) i j) μ)
    (hz_sq : Integrable (fun ω ↦ ‖z ω‖ ^ 2) μ)
    (hz_zero : ∫ ω, z ω ∂μ = 0)
    (hm_le : m_past ≤ mΩ)
    (hind_past : Indep (MeasurableSpace.comap (fun ω ↦ (A ω, z ω)) inferInstance) m_past μ)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy_sm : StronglyMeasurable[m_past] y)
    (hy_sq : Integrable (fun ω ↦ ‖y ω‖ ^ 2) μ) :
    let P : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun X ↦ Xᵀ * M X * X
    Integrable (fun ω ↦
      ⟪(1 - P (A ω)).toEuclideanLin (y ω), ((A ω)ᵀ * M (A ω)).toEuclideanLin (z ω)⟫_ℝ) μ ∧
      ∫ ω, ⟪(1 - P (A ω)).toEuclideanLin (y ω),
        ((A ω)ᵀ * M (A ω)).toEuclideanLin (z ω)⟫_ℝ ∂μ = 0 := by
  intro P
  let L : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin n) (Fin k) ℝ := fun X ↦ (1 - P X)ᵀ * (Xᵀ * M X)
  have h1P_meas : Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ 1 - P X) :=
    measurable_one_sub_stepProj hM_meas
  have hL_meas : Measurable L :=
    measurable_matrix_mul (measurable_matrix_transpose h1P_meas)
      (measurable_matrix_transpose_mul_self hM_meas)
  have hL_int (i : Fin n) (j : Fin k) : Integrable (fun ω ↦ L (A ω) i j) μ := by
    have heq : (fun ω ↦ L (A ω) i j) =
        fun ω ↦ ∑ l : Fin n, (1 - P (A ω)) l i * ((A ω)ᵀ * M (A ω)) l j := by
      funext ω; simp only [L, Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    refine integrable_finsetSum Finset.univ fun l _ ↦ ?_
    have h1m : Measurable (fun ω ↦ (1 - P (A ω)) l i) :=
      ((Matrix.measurable_apply (i := l) (j := i)).comp h1P_meas).comp hA_meas
    have h2m : Measurable (fun ω ↦ ((A ω)ᵀ * M (A ω)) l j) :=
      ((Matrix.measurable_apply (i := l) (j := j)).comp
        (measurable_matrix_transpose_mul_self hM_meas)).comp hA_meas
    refine (hK_int l j).norm.const_mul 2 |>.mono' (h1m.mul h2m).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have h0P : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ P (A ω) :=
      Matrix.le_iff.mpr (by simpa using hP_psd (A ω))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (psd_le_one_entry_bound (Matrix.le_iff.mp (hP_le (A ω)))
        (sub_le_iff_le_add.mpr (le_add_of_nonneg_right h0P)) l i) (abs_nonneg _)
  have hz_int : Integrable z μ := integrable_of_norm_sq hz_meas.aestronglyMeasurable hz_sq
  have hzj_int (j : Fin k) : Integrable (fun ω ↦ z ω j) μ := by
    simpa only [Function.comp_def, coordCLM_apply] using (coordCLM k j).integrable_comp hz_int
  have hind_Lz (i : Fin n) (j : Fin k) :
      IndepFun (fun ω ↦ L (A ω) i j) (fun ω ↦ z ω j) μ :=
    hind_Az.comp ((Matrix.measurable_apply (i := i) (j := j)).comp hL_meas)
      (measurable_coord_euclideanSpace k j)
  have hLz_int (i : Fin n) (j : Fin k) : Integrable (fun ω ↦ L (A ω) i j * z ω j) μ :=
    (hind_Lz i j).integrable_mul (hL_int i j) (hzj_int j)
  have hLz_zero (i : Fin n) (j : Fin k) : ∫ ω, L (A ω) i j * z ω j ∂μ = 0 := by
    rw [(hind_Lz i j).integral_fun_mul_eq_mul_integral
      (hL_int i j).aestronglyMeasurable (hzj_int j).aestronglyMeasurable,
      coord_integral_eq_zero_of_zero hz_int hz_zero j, mul_zero]
  have hy_ae : AEStronglyMeasurable y μ := (hy_sm.mono hm_le).aestronglyMeasurable
  have hy_int : Integrable y μ := integrable_of_norm_sq hy_ae hy_sq
  have hyi_int (i : Fin n) : Integrable (fun ω ↦ y ω i) μ := by
    simpa only [Function.comp_def, coordCLM_apply] using (coordCLM n i).integrable_comp hy_int
  have hind_Lzy (i : Fin n) (j : Fin k) :
      IndepFun (fun ω ↦ L (A ω) i j * z ω j) (fun ω ↦ y ω i) μ := by
    have hphi : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        L p.1 i j * p.2 j) :=
      (((Matrix.measurable_apply (i := i) (j := j)).comp hL_meas).comp measurable_fst).mul
        ((measurable_coord_euclideanSpace k j).comp measurable_snd)
    have h1 : Measurable[MeasurableSpace.comap (fun ω ↦ (A ω, z ω)) inferInstance]
        (fun ω ↦ L (A ω) i j * z ω j) := fun s hs ↦
      ⟨(fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        L p.1 i j * p.2 j) ⁻¹' s, hphi hs, rfl⟩
    have hyi := (@measurable_euclideanSpace_iff Ω m_past n _).mp hy_sm.measurable i
    exact (IndepFun_iff_Indep _ _ _).mpr fun s t hs ht ↦
      hind_past s t (h1.comap_le s hs) (hyi.comap_le t ht)
  have hterm_int (i : Fin n) (j : Fin k) :
      Integrable (fun ω ↦ (L (A ω) i j * z ω j) * y ω i) μ :=
    (hind_Lzy i j).integrable_mul (hLz_int i j) (hyi_int i)
  have hinner_eq :
      (fun ω ↦ ⟪(1 - P (A ω)).toEuclideanLin (y ω), ((A ω)ᵀ * M (A ω)).toEuclideanLin (z ω)⟫_ℝ) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin k, (L (A ω) i j * z ω j) * y ω i := by
    funext ω
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_toEuclideanLin_apply]
    simp only [L, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
  have hint_row (i : Fin n) :
      Integrable (fun ω ↦ ∑ j : Fin k, (L (A ω) i j * z ω j) * y ω i) μ :=
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j
  refine ⟨by rw [hinner_eq]; exact integrable_finsetSum Finset.univ fun i _ ↦ hint_row i, ?_⟩
  rw [hinner_eq, integral_finsetSum Finset.univ fun i _ ↦ hint_row i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [(hind_Lzy i j).integral_fun_mul_eq_mul_integral
    (hLz_int i j).aestronglyMeasurable (hyi_int i).aestronglyMeasurable,
    hLz_zero i j, zero_mul]

private lemma noisyPair_measurable_and_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω}
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (xStar : EuclideanSpace ℝ (Fin n)) :
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    (∀ s, Measurable (Z_seq s)) ∧ iIndepFun Z_seq μ := by
  refine ⟨fun s ↦
    (hA_meas s).prodMk (((measurable_matrix_mulVec_const xStar).comp (hA_meas s)).sub (hz_meas s)),
    hind.comp (fun _ p ↦ (p.1, p.1.toEuclideanLin xStar - p.2)) fun _ ↦
      measurable_fst.prodMk
        (((measurable_matrix_mulVec_const xStar).comp measurable_fst).sub measurable_snd)⟩

private lemma noisy_iterate_norm_sq_expect_le_aux {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (hind_Az : ∀ t, IndepFun (A_seq t) (z_seq t) μ)
    {Pbar : Matrix (Fin n) (Fin n) ℝ}
    (hK_int : ∀ t i j, Integrable (fun ω ↦ ((A_seq t ω)ᵀ * M (A_seq t ω)) i j) μ)
    (hP_int : ∀ t i j, Integrable (fun ω ↦ ((A_seq t ω)ᵀ * M (A_seq t ω) * A_seq t ω) i j) μ)
    (hP_eq : ∀ t i j, ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω) * A_seq t ω) i j ∂μ = Pbar i j)
    (hPbar_psd : Pbar.PosSemidef) (hPbar_le : Pbar ≤ 1)
    (hα_pos : 0 < Pbar.minPosSingularValue)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀_rng : x₀ - xStar ∈ LinearMap.range Pbar.toEuclideanLin)
    (hA_rng : ∀ t, ∀ᵐ ω ∂μ, LinearMap.range (A_seq t ω)ᵀ.toEuclideanLin ≤
      LinearMap.range Pbar.toEuclideanLin)
    (hz_sq : ∀ t, Integrable (fun ω ↦ ‖z_seq t ω‖ ^ 2) μ)
    (hz_zero : ∀ t, ∫ ω, z_seq t ω ∂μ = 0)
    {V : ℝ} (hV_nn : 0 ≤ V)
    (hV_int : ∀ t, Integrable
      (fun ω ↦ ‖((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (z_seq t ω)‖ ^ 2) μ)
    (hV_le : ∀ t,
      ∫ ω, ‖((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (z_seq t ω)‖ ^ 2 ∂μ ≤ V)
    (t : ℕ) :
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    let α := Pbar.minPosSingularValue
    Integrable (fun ω ↦ ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2) μ ∧
      (∀ᵐ ω ∂μ, randBlockIterate M Z_seq x₀ t ω - xStar ∈ LinearMap.range Pbar.toEuclideanLin) ∧
      ∫ ω, ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ t * ‖x₀ - xStar‖ ^ 2 + V / α := by
  intro Z_seq α
  obtain ⟨hZ_meas, hind_Z⟩ := noisyPair_measurable_and_iIndepFun hind hA_meas hz_meas xStar
  have hrng (s : ℕ) :
      ∀ᵐ ω ∂μ, randBlockIterate M Z_seq x₀ s ω - xStar ∈ LinearMap.range Pbar.toEuclideanLin := by
    induction s with
    | zero => exact Eventually.of_forall fun _ ↦ by simpa [randBlockIterate_zero] using hx₀_rng
    | succ s ih =>
      filter_upwards [ih, hA_rng s] with ω hω_ih hω_A
      have hstep := randBlockIterate_sub_eq M Z_seq x₀ xStar s ω
      have hvec : ((Z_seq s ω).1ᵀ * M (Z_seq s ω).1).toEuclideanLin
          ((Z_seq s ω).2 - (Z_seq s ω).1.toEuclideanLin xStar) ∈
            LinearMap.range Pbar.toEuclideanLin := by
        apply hω_A
        refine ⟨(M (A_seq s ω)).toEuclideanLin (-z_seq s ω), ?_⟩
        simp [Z_seq, sub_sub_cancel_left, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have hproj : ((Z_seq s ω).1ᵀ * M (Z_seq s ω).1 * (Z_seq s ω).1).toEuclideanLin
          (randBlockIterate M Z_seq x₀ s ω - xStar) ∈ LinearMap.range Pbar.toEuclideanLin := by
        apply hω_A
        refine ⟨(M (A_seq s ω) * A_seq s ω).toEuclideanLin
          (randBlockIterate M Z_seq x₀ s ω - xStar), ?_⟩
        simp [Z_seq, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have hid1 : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
          (randBlockIterate M Z_seq x₀ s ω - xStar) ∈ LinearMap.range Pbar.toEuclideanLin := by
        simpa [Matrix.toEuclideanLin] using hω_ih
      have h1P : (1 - (Z_seq s ω).1ᵀ * M (Z_seq s ω).1 * (Z_seq s ω).1).toEuclideanLin
          (randBlockIterate M Z_seq x₀ s ω - xStar) =
          (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (randBlockIterate M Z_seq x₀ s ω - xStar) -
            ((Z_seq s ω).1ᵀ * M (Z_seq s ω).1 * (Z_seq s ω).1).toEuclideanLin
              (randBlockIterate M Z_seq x₀ s ω - xStar) := by
        apply WithLp.ofLp_injective (p := 2)
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hstep, h1P]
      exact Submodule.add_mem _ (Submodule.sub_mem _ hid1 hproj) hvec
  have hsm (s : ℕ) :
      StronglyMeasurable[sampleFiltration (fun r ω ↦ (A_seq r ω, z_seq r ω)) s]
        (fun ω ↦ randBlockIterate M Z_seq x₀ s ω - xStar) := by
    have hfilt : sampleFiltration Z_seq s ≤
        sampleFiltration (fun r ω ↦ (A_seq r ω, z_seq r ω)) s := by
      refine iSup_le fun r ↦ ?_
      let phi : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) →
          Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
        fun p ↦ (p.1, p.1.toEuclideanLin xStar - p.2)
      have hphi : Measurable phi :=
        measurable_fst.prodMk
          (((measurable_matrix_mulVec_const xStar).comp measurable_fst).sub measurable_snd)
      have hle : MeasurableSpace.comap (fun ω ↦ phi (A_seq r.1 ω, z_seq r.1 ω)) inferInstance ≤
          MeasurableSpace.comap (fun ω ↦ (A_seq r.1 ω, z_seq r.1 ω)) inferInstance := by
        change MeasurableSpace.comap (phi ∘ fun ω ↦ (A_seq r.1 ω, z_seq r.1 ω)) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hphi.comap_le
      exact hle.trans (le_iSup
        (fun j : {j : ℕ // j < s} ↦ MeasurableSpace.comap (fun ω ↦ (A_seq j.1 ω, z_seq j.1 ω))
          inferInstance) ⟨r.1, r.2⟩)
    exact ((randBlockIterate_stronglyMeasurable M hM_meas Z_seq x₀ s).sub
      stronglyMeasurable_const).mono hfilt
  have hα_le : α ≤ 1 := minPosSingularValue_le_one_of_posSemidef_le_one hPbar_psd hPbar_le
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
  have hstep_all (s : ℕ) :
      Integrable (fun ω ↦ ‖randBlockIterate M Z_seq x₀ s ω - xStar‖ ^ 2) μ ∧
        ∫ ω, ‖randBlockIterate M Z_seq x₀ s ω - xStar‖ ^ 2 ∂μ ≤
          (1 - α) ^ s * ‖x₀ - xStar‖ ^ 2 + (∑ r ∈ Finset.range s, (1 - α) ^ r) * V := by
    induction s with
    | zero =>
      simp only [randBlockIterate_zero, pow_zero, one_mul, Finset.range_zero, Finset.sum_empty,
        zero_mul, add_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        smul_eq_mul]
      exact ⟨integrable_const _, le_rfl⟩
    | succ s ih =>
      obtain ⟨hsq_s, hbd_s⟩ := ih
      let y := fun ω ↦ randBlockIterate M Z_seq x₀ s ω - xStar
      let P : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ := fun X ↦ Xᵀ * M X * X
      let v : Ω → EuclideanSpace ℝ (Fin n) :=
        fun ω ↦ ((A_seq s ω)ᵀ * M (A_seq s ω)).toEuclideanLin (z_seq s ω)
      have hfilt_le := sampleFiltration_le (fun r ↦ (hA_meas r).prodMk (hz_meas r)) s
      have hind_step := indep_comap_sampleFiltration hind (fun r ↦ (hA_meas r).prodMk (hz_meas r)) s
      have hfst_le : MeasurableSpace.comap (A_seq s) inferInstance ≤
          MeasurableSpace.comap (fun ω ↦ (A_seq s ω, z_seq s ω)) inferInstance := by
        change MeasurableSpace.comap (Prod.fst ∘ fun ω ↦ (A_seq s ω, z_seq s ω)) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le
      have hquad := noisy_quad_step_expect_le hM_meas (hA_meas s) hP_psd hP_le
        (hP_int s) (hP_eq s) hPbar_psd hPbar_le hfilt_le
        (ProbabilityTheory.indep_of_indep_of_le_left hind_step hfst_le)
        (hsm s) hsq_s (hrng s)
      have hcross := noisy_cross_step_expect_eq_zero hM_meas (hA_meas s) (hz_meas s)
        (hind_Az s) hP_psd hP_le (hK_int s) (hz_sq s) (hz_zero s)
        hfilt_le hind_step (hsm s) hsq_s
      have hsplit (ω : Ω) :
          randBlockIterate M Z_seq x₀ (s + 1) ω - xStar =
            (1 - P (A_seq s ω)).toEuclideanLin (y ω) - v ω := by
        rw [randBlockIterate_succ]
        apply WithLp.ofLp_injective (p := 2)
        ext i
        simp [y, P, v, Z_seq, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec_sub, Matrix.mulVec_mulVec]
        ring
      have hnorm_sq (ω : Ω) :
          ‖randBlockIterate M Z_seq x₀ (s + 1) ω - xStar‖ ^ 2 =
            ‖(1 - P (A_seq s ω)).toEuclideanLin (y ω)‖ ^ 2 -
              2 * ⟪(1 - P (A_seq s ω)).toEuclideanLin (y ω), v ω⟫_ℝ + ‖v ω‖ ^ 2 := by
        rw [hsplit ω, norm_sub_sq_real]
      refine ⟨by simp_rw [hnorm_sq]; exact (hquad.1.sub (hcross.1.const_mul 2)).add (hV_int s), ?_⟩
      have h_int_eq :
          ∫ ω, ‖randBlockIterate M Z_seq x₀ (s + 1) ω - xStar‖ ^ 2 ∂μ =
            (∫ ω, ‖(1 - P (A_seq s ω)).toEuclideanLin (y ω)‖ ^ 2 ∂μ) + ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
        simp_rw [hnorm_sq]
        rw [integral_add
              (f := fun ω ↦ ‖(1 - P (A_seq s ω)).toEuclideanLin (y ω)‖ ^ 2 -
                2 * ⟪(1 - P (A_seq s ω)).toEuclideanLin (y ω), v ω⟫_ℝ)
              (g := fun ω ↦ ‖v ω‖ ^ 2)
              (hquad.1.sub (hcross.1.const_mul 2)) (hV_int s),
          integral_sub hquad.1 (hcross.1.const_mul 2), integral_const_mul, hcross.2]
        ring
      have hmul_bd := mul_le_mul_of_nonneg_left hbd_s h1α_nn
      have hsum_eq :
          (1 - α) * ∑ r ∈ Finset.range s, (1 - α) ^ r =
            ∑ r ∈ Finset.range s, (1 - α) ^ (r + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      calc ∫ ω, ‖randBlockIterate M Z_seq x₀ (s + 1) ω - xStar‖ ^ 2 ∂μ
          ≤ (1 - α) * (∫ ω, ‖y ω‖ ^ 2 ∂μ) + V := by
            rw [h_int_eq]; exact add_le_add hquad.2 (hV_le s)
        _ ≤ (1 - α) * ((1 - α) ^ s * ‖x₀ - xStar‖ ^ 2 +
              (∑ r ∈ Finset.range s, (1 - α) ^ r) * V) + V := by linarith
        _ = (1 - α) ^ (s + 1) * ‖x₀ - xStar‖ ^ 2 +
              (∑ r ∈ Finset.range (s + 1), (1 - α) ^ r) * V := by
            rw [Finset.sum_range_succ', pow_zero, ← hsum_eq, pow_succ']; ring
  obtain ⟨hsq_t, hbd_t⟩ := hstep_all t
  have hgeom : ∑ r ∈ Finset.range t, (1 - α) ^ r ≤ 1 / α := by
    have hg := geom_sum_mul (1 - α) t
    have hle1 : 1 - (1 - α) ^ t ≤ 1 := sub_le_self 1 (pow_nonneg h1α_nn t)
    have h1 : (∑ r ∈ Finset.range t, (1 - α) ^ r) * (1 - α - 1) =
        -(α * ∑ r ∈ Finset.range t, (1 - α) ^ r) := by ring
    have hmul : α * ∑ r ∈ Finset.range t, (1 - α) ^ r = 1 - (1 - α) ^ t := by linarith
    rw [le_div_iff₀' hα_pos]; linarith
  have hV_geom : (∑ r ∈ Finset.range t, (1 - α) ^ r) * V ≤ V / α := by
    calc (∑ r ∈ Finset.range t, (1 - α) ^ r) * V ≤ (1 / α) * V :=
          mul_le_mul_of_nonneg_right hgeom hV_nn
      _ = V / α := by ring
  exact ⟨hsq_t, hrng t, by linarith⟩

private lemma pull_moment_conditions {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} (hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    (hKer : ∀ X (v : EuclideanSpace ℝ (Fin n)),
      ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ = 0 → X.toEuclideanLin v = 0)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0))
    {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0)
    (hK_int_ν : ∀ i j, Integrable (fun X ↦ (Xᵀ * M X) i j) (rowBlockMeasure k νa))
    (hV_int_ν : Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * M p.1).toEuclideanLin p.2‖ ^ 2)
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)))
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hA_meas : ∀ t, Measurable (A_seq t))
    (hAZ_law : ∀ t, HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω))
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)) μ) :
    let νA := rowBlockMeasure k νa
    let νZ := noiseBlockMeasure k νz
    let Pbar := expectedBlockProj M νA
    let V := noisyStepVariance M νA νZ
    Pbar.PosSemidef ∧ Pbar ≤ 1 ∧ 0 < Pbar.minPosSingularValue ∧ 0 ≤ V ∧
      (∀ t, IndepFun (A_seq t) (z_seq t) μ) ∧
      (∀ t i j, Integrable (fun ω ↦ ((A_seq t ω)ᵀ * M (A_seq t ω)) i j) μ) ∧
      (∀ t i j, Integrable (fun ω ↦ ((A_seq t ω)ᵀ * M (A_seq t ω) * A_seq t ω) i j) μ) ∧
      (∀ t i j, ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω) * A_seq t ω) i j ∂μ = Pbar i j) ∧
      (∀ t, ∀ᵐ ω ∂μ, LinearMap.range (A_seq t ω)ᵀ.toEuclideanLin ≤
        LinearMap.range Pbar.toEuclideanLin) ∧
      (∀ t, Integrable (fun ω ↦ ‖z_seq t ω‖ ^ 2) μ) ∧
      (∀ t, ∫ ω, z_seq t ω ∂μ = 0) ∧
      (∀ t, Integrable
        (fun ω ↦ ‖((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (z_seq t ω)‖ ^ 2) μ) ∧
      (∀ t, ∫ ω, ‖((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (z_seq t ω)‖ ^ 2 ∂μ = V) := by
  intro νA νZ Pbar V
  have := isProbabilityMeasure_rowBlockMeasure k νa
  have := isProbabilityMeasure_noiseBlockMeasure k νz
  obtain ⟨hP_int_ν, hPbar_psd, hPbar_le, _, hα_pos, hae_rng_ν⟩ :=
    expectedBlockProj_props hk hM_meas hP_psd hP_le hKer ha_nz
  have hlaw (t : ℕ) := law_prod_projections (hAZ_law t)
  have hz_sq_ν := (noiseBlockMeasure_sq_moments k hz_sq).1
  have hz_zero_ν := integral_noiseBlockMeasure_eq_zero k hz_sq hz_zero
  have hstep_meas : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * M p.1).toEuclideanLin p.2‖ ^ 2) := by
    have hK_prod : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        p.1ᵀ * M p.1) := (measurable_matrix_transpose_mul_self hM_meas).comp measurable_fst
    have hlin : Measurable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
        (p.1ᵀ * M p.1).toEuclideanLin p.2) := measurable_euclideanSpace_iff.mpr fun i ↦ by
      have heq : (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
          ((p.1ᵀ * M p.1).toEuclideanLin p.2) i) =
          fun p ↦ ∑ j : Fin k, (p.1ᵀ * M p.1) i j * p.2 j := by
        funext p; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [heq]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hK_prod).mul
          ((measurable_coord_euclideanSpace k j).comp measurable_snd)
    exact (continuous_norm.pow 2).measurable.comp hlin
  refine ⟨hPbar_psd, hPbar_le, hα_pos, integral_nonneg fun _ ↦ sq_nonneg _,
    fun t ↦ (hlaw t).2.2,
    fun t i j ↦ (hlaw t).1.integrable_fun_comp (hK_int_ν i j),
    fun t i j ↦ (hlaw t).1.integrable_fun_comp (hP_int_ν i j),
    fun t i j ↦ by
      have hm : Measurable (fun X : Matrix (Fin k) (Fin n) ℝ ↦ (Xᵀ * M X * X) i j) :=
        (Matrix.measurable_apply (i := i) (j := j)).comp (measurable_stepProj hM_meas)
      change ∫ ω, (fun X ↦ (Xᵀ * M X * X) i j) (A_seq t ω) ∂μ = Pbar i j
      rw [show (fun ω ↦ (fun X ↦ (Xᵀ * M X * X) i j) (A_seq t ω)) =
          (fun X ↦ (Xᵀ * M X * X) i j) ∘ A_seq t from rfl,
        (hlaw t).1.integral_comp hm.aestronglyMeasurable]
      rfl,
    fun t ↦ ((hlaw t).1.measurePreserving (hA_meas t)).quasiMeasurePreserving.ae hae_rng_ν,
    fun t ↦ (hlaw t).2.1.integrable_fun_comp hz_sq_ν,
    fun t ↦ by rw [(hlaw t).2.1.integral_eq, hz_zero_ν],
    fun t ↦ (hAZ_law t).integrable_fun_comp hV_int_ν,
    fun t ↦ by
      rw [show (fun ω ↦ ‖((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (z_seq t ω)‖ ^ 2) =
          (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
            ‖(p.1ᵀ * M p.1).toEuclideanLin p.2‖ ^ 2) ∘ fun ω ↦ (A_seq t ω, z_seq t ω) from rfl,
        (hAZ_law t).integral_comp hstep_meas.aestronglyMeasurable]
      rfl⟩

/-- Unified single-iterate mean-square convergence bound on `k` i.i.d.
samples from `(νa, νz)` for any measurable mass matrix `M` satisfying `0 ≤ Xᵀ M(X) X ≤ 1` and the
non-degeneracy kernel condition `⟪v, Xᵀ M(X) X v⟫ = 0 → X v = 0`. -/
theorem noisy_iterate_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    (hKer : ∀ X (v : EuclideanSpace ℝ (Fin n)),
      ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ = 0 → X.toEuclideanLin v = 0)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0))
    {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0)
    (hK_int : ∀ i j, Integrable (fun X ↦ (Xᵀ * M X) i j) (rowBlockMeasure k νa))
    (hV_int : Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * M p.1).toEuclideanLin p.2‖ ^ 2)
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)))
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (hAZ_law : ∀ t, HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω))
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)) μ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀_rng : x₀ - xStar ∈
      LinearMap.range (expectedBlockProj M (rowBlockMeasure k νa)).toEuclideanLin)
    (t : ℕ) :
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    let Pbar := expectedBlockProj M (rowBlockMeasure k νa)
    let α := Pbar.minPosSingularValue
    let V := noisyStepVariance M (rowBlockMeasure k νa) (noiseBlockMeasure k νz)
    Integrable (fun ω ↦ ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2) μ ∧
      (∀ᵐ ω ∂μ, randBlockIterate M Z_seq x₀ t ω - xStar ∈ LinearMap.range Pbar.toEuclideanLin) ∧
      ∫ ω, ‖randBlockIterate M Z_seq x₀ t ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ t * ‖x₀ - xStar‖ ^ 2 + V / α := by
  obtain ⟨hPbar_psd, hPbar_le, hα_pos, hV_nn, hind_Az, hK_μ, hP_μ, hP_eq,
    hA_rng, hz_sq_μ, hz_zero_μ, hV_μ, hV_eq⟩ :=
    pull_moment_conditions hk hM_meas hP_psd hP_le hKer ha_nz hz_sq hz_zero
      hK_int hV_int hA_meas hAZ_law
  exact noisy_iterate_norm_sq_expect_le_aux hM_meas hP_psd hP_le hind hA_meas hz_meas hind_Az
    hK_μ hP_μ hP_eq hPbar_psd hPbar_le hα_pos hx₀_rng hA_rng hz_sq_μ hz_zero_μ
    hV_nn hV_μ (fun s ↦ (hV_eq s).le) t

/-- Unified tail-averaged mean-square convergence bound on `k` i.i.d.
samples from `(νa, νz)`:
`𝔼‖x̄_{T_b, T} - x^*‖² ≤ (1 - α)^{T_b + 1} ‖x₀ - x^*‖² + 2 / (α² (T - T_b)) · V`. -/
theorem noisy_tailAverage_norm_sq_expect_le {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    (hKer : ∀ X (v : EuclideanSpace ℝ (Fin n)),
      ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ = 0 → X.toEuclideanLin v = 0)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0))
    {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0)
    (hK_int : ∀ i j, Integrable (fun X ↦ (Xᵀ * M X) i j) (rowBlockMeasure k νa))
    (hV_int : Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * M p.1).toEuclideanLin p.2‖ ^ 2)
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)))
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (hAZ_law : ∀ t, HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω))
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)) μ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀_rng : x₀ - xStar ∈
      LinearMap.range (expectedBlockProj M (rowBlockMeasure k νa)).toEuclideanLin)
    {Tb T : ℕ} (hTb : Tb < T) :
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    let Pbar := expectedBlockProj M (rowBlockMeasure k νa)
    let α := Pbar.minPosSingularValue
    let V := noisyStepVariance M (rowBlockMeasure k νa) (noiseBlockMeasure k νz)
    Integrable (fun ω ↦ ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2) μ ∧
      ∫ ω, ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 + 2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V := by
  intro Z_seq Pbar α V
  obtain ⟨hPbar_psd, hPbar_le, hα_pos, hV_nn, hind_Az, hK_μ, hP_μ, hP_eq,
    hA_rng, hz_sq_μ, hz_zero_μ, hV_μ, hV_eq⟩ :=
    pull_moment_conditions hk hM_meas hP_psd hP_le hKer ha_nz hz_sq hz_zero
      hK_int hV_int hA_meas hAZ_law
  obtain ⟨hZ_meas, hind_Z⟩ := noisyPair_measurable_and_iIndepFun hind hA_meas hz_meas xStar
  have hstep (s : ℕ) :=
    noisy_iterate_norm_sq_expect_le_aux hM_meas hP_psd hP_le hind hA_meas hz_meas
      hind_Az hK_μ hP_μ hP_eq hPbar_psd hPbar_le hα_pos hx₀_rng hA_rng hz_sq_μ hz_zero_μ
      hV_nn hV_μ (fun r ↦ (hV_eq r).le) s
  have hg (s : ℕ) := noisy_zero_bias_and_fixedPoint hM_meas (hind_Az s)
    (hK_μ s) (hP_μ s) (hP_eq s)
    (integrable_of_norm_sq (hz_meas s).aestronglyMeasurable (hz_sq_μ s)) (hz_zero_μ s) xStar
  obtain ⟨hint_tail, hbd_tail⟩ := tailAverage_randBlockIterate_norm_sq_expect_le
    (B := ‖x₀ - xStar‖ ^ 2) (Vtilde := V / α) hM_meas hind_Z hZ_meas
    hP_μ hP_eq (fun s ↦ (hg s).1) (fun s ↦ (hg s).2.1) hPbar_psd hPbar_le hα_pos
    (fun s ↦ (hstep s).2.1) (fun s ↦ (hstep s).1)
    (sq_nonneg _) (div_nonneg hV_nn hα_pos.le) (fun s ↦ (hstep s).2.2) hTb
  refine ⟨hint_tail, hbd_tail.trans_eq ?_⟩
  dsimp only [α]; ring

/-- Unified noisy least-squares convergence theorem bundling:
`Pbar.PosSemidef`, `Pbar ≤ 1`, `0 < α`, zero bias `𝔼[A_tᵀ M(A_t)(b_t - A_t x^*)] = 0`,
fixed-point uniqueness `x^{(ρ)} = x^*`, expectation contraction, single-iterate MSE, and
tail-averaged MSE bounds. -/
theorem noisy_unified_convergence {Ω : Type*} [MeasurableSpace Ω] {k n : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin k) ℝ} (hM_meas : Measurable M)
    (hP_psd : ∀ X, (Xᵀ * M X * X).PosSemidef) (hP_le : ∀ X, Xᵀ * M X * X ≤ 1)
    (hKer : ∀ X (v : EuclideanSpace ℝ (Fin n)),
      ⟪v, (Xᵀ * M X * X).toEuclideanLin v⟫_ℝ = 0 → X.toEuclideanLin v = 0)
    {νa : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure νa]
    (ha_nz : ¬ (∀ᵐ a ∂νa, a = 0))
    {νz : Measure ℝ} [IsProbabilityMeasure νz]
    (hz_sq : Integrable (fun r : ℝ ↦ r ^ 2) νz) (hz_zero : ∫ r : ℝ, r ∂νz = 0)
    (hK_int : ∀ i j, Integrable (fun X ↦ (Xᵀ * M X) i j) (rowBlockMeasure k νa))
    (hV_int : Integrable (fun p : Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) ↦
      ‖(p.1ᵀ * M p.1).toEuclideanLin p.2‖ ^ 2)
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)))
    {A_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ} {z_seq : ℕ → Ω → EuclideanSpace ℝ (Fin k)}
    (hind : iIndepFun (fun t ω ↦ (A_seq t ω, z_seq t ω)) μ)
    (hA_meas : ∀ t, Measurable (A_seq t)) (hz_meas : ∀ t, Measurable (z_seq t))
    (hAZ_law : ∀ t, HasLaw (fun ω ↦ (A_seq t ω, z_seq t ω))
      ((rowBlockMeasure k νa).prod (noiseBlockMeasure k νz)) μ)
    {x₀ xStar : EuclideanSpace ℝ (Fin n)}
    (hx₀_rng : x₀ - xStar ∈
      LinearMap.range (expectedBlockProj M (rowBlockMeasure k νa)).toEuclideanLin)
    {Tb T : ℕ} (hTb : Tb < T) :
    let νA := rowBlockMeasure k νa
    let νZ := noiseBlockMeasure k νz
    let Z_seq : ℕ → Ω → Matrix (Fin k) (Fin n) ℝ × EuclideanSpace ℝ (Fin k) :=
      fun s ω ↦ (A_seq s ω, (A_seq s ω).toEuclideanLin xStar - z_seq s ω)
    let Pbar := expectedBlockProj M νA
    let α := Pbar.minPosSingularValue
    let V := noisyStepVariance M νA νZ
    Pbar.PosSemidef ∧ Pbar ≤ 1 ∧ 0 < α ∧
      (∀ t, ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin
        ((Z_seq t ω).2 - (A_seq t ω).toEuclideanLin xStar) ∂μ = 0) ∧
      (∀ t x_ρ, x_ρ - xStar ∈ LinearMap.range Pbar.toEuclideanLin →
        Pbar.toEuclideanLin x_ρ =
          ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (Z_seq t ω).2 ∂μ →
        x_ρ = xStar) ∧
      ‖(∫ ω, randBlockIterate M Z_seq x₀ T ω ∂μ) - xStar‖ ≤ (1 - α) ^ T * ‖x₀ - xStar‖ ∧
      ∫ ω, ‖randBlockIterate M Z_seq x₀ T ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ T * ‖x₀ - xStar‖ ^ 2 + V / α ∧
      ∫ ω, ‖tailAverage (randBlockIterate M Z_seq x₀) Tb T ω - xStar‖ ^ 2 ∂μ ≤
        (1 - α) ^ (Tb + 1) * ‖x₀ - xStar‖ ^ 2 + 2 / (α ^ 2 * ((T - Tb : ℕ) : ℝ)) * V := by
  intro νA νZ Z_seq Pbar α V
  obtain ⟨hPbar_psd, hPbar_le, hα_pos, _, hind_Az, hK_μ, hP_μ, hP_eq,
    _, hz_sq_μ, hz_zero_μ, _, _⟩ :=
    pull_moment_conditions hk hM_meas hP_psd hP_le hKer ha_nz hz_sq hz_zero
      hK_int hV_int hA_meas hAZ_law
  obtain ⟨hZ_meas, hind_Z⟩ := noisyPair_measurable_and_iIndepFun hind hA_meas hz_meas xStar
  have hg (s : ℕ) := noisy_zero_bias_and_fixedPoint hM_meas (hind_Az s)
    (hK_μ s) (hP_μ s) (hP_eq s)
    (integrable_of_norm_sq (hz_meas s).aestronglyMeasurable (hz_sq_μ s)) (hz_zero_μ s) xStar
  have hexp : ‖(∫ ω, randBlockIterate M Z_seq x₀ T ω ∂μ) - xStar‖ ≤
      (1 - α) ^ T * ‖x₀ - xStar‖ := by
    rw [integral_randBlockIterate_sub hM_meas hind_Z hZ_meas hP_μ hP_eq
      (fun s ↦ (hg s).1) (fun s ↦ (hg s).2.1) T]
    exact norm_one_sub_pow_le_of_mem_range hPbar_psd hPbar_le hx₀_rng T
  have hfp (t : ℕ) (x_ρ : EuclideanSpace ℝ (Fin n))
      (hx : x_ρ - xStar ∈ LinearMap.range Pbar.toEuclideanLin)
      (hn : Pbar.toEuclideanLin x_ρ =
        ∫ ω, ((A_seq t ω)ᵀ * M (A_seq t ω)).toEuclideanLin (Z_seq t ω).2 ∂μ) :
      x_ρ = xStar :=
    noisy_fixedPoint_eq_star hM_meas (hind_Az t) (hK_μ t) (hP_μ t) hPbar_psd.isHermitian
      (hP_eq t) (integrable_of_norm_sq (hz_meas t).aestronglyMeasurable (hz_sq_μ t))
      (hz_zero_μ t) hx hn
  exact ⟨hPbar_psd, hPbar_le, hα_pos, fun t ↦ (hg t).2.1, hfp, hexp,
    (noisy_iterate_norm_sq_expect_le hk hM_meas hP_psd hP_le hKer ha_nz hz_sq hz_zero
      hK_int hV_int hind hA_meas hz_meas hAZ_law hx₀_rng T).2.2,
    (noisy_tailAverage_norm_sq_expect_le hk hM_meas hP_psd hP_le hKer ha_nz hz_sq hz_zero
      hK_int hV_int hind hA_meas hz_meas hAZ_law hx₀_rng hTb).2⟩

end UnifiedNoisyConvergence

end Papers.arxiv_2502_00882
