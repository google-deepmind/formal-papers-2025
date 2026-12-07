module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_19231.MinimizerAsymptotics

/-!
# Main Theorem 6 and Section 4 Joint Non-Vacuity Witnesses

Packages the main Theorem 6 train/test split optimality theorem
(`theorem6_optimal_ridge_train_test_split`) together with joint non-vacuity witnesses for both
arbitrary positive-definite covariance matrices `S` (`section4_panel_joint_nonvacuity`) and the
explicit non-diagonal covariance matrix `S = I_n + (1/4) 1_n 1_nᵀ` across all Section 4 regimes
(`section4_nondiagonal_panel_joint_nonvacuity`), under standard Lean axioms.
-/

universe u

public section

noncomputable section

namespace Papers.arxiv_2504_19231

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped Asymptotics ENNReal NNReal MatrixOrder Topology

/-- **Theorem 6 (Main Result: Optimal Ridge Regression Train/Test Split)** (`sn-article.tex`
lines 128–134, 247–256, 299–310):
For any feature dimension `0 < n`, positive-definite row covariance `S`, ridge parameter `0 < α`,
prior scale `c`, and noise scale `0 < σ`:
1. The literal single-space expected Integrity Metric `jointIntegrityMetric m p _ S α c σ` (and on
   any probability space `(Ω, P)` carrying `(X, b, ε)` with law `jointModelMeasure`) equals the
   iterated `integrityMetric p (m - p) S α c σ`.
2. For every `2 ≤ m`, there exists an integer global minimizer `p_star ∈ {1, ..., m - 1}` of
   `jointIntegrityMetric m p _ S α c σ`.
3. Every global minimizer sequence `p_star : ℕ → ℕ` satisfies
   `p_star m - optimalTrainingSize n m = O(m^{1/6})`,
   `p_star m / m^{2/3} → n^{1/3}(2 + n)^{1/3}`,
   `(p_star m - c₁(n) m^{2/3}) / m^{1/3} → -2 n^{2/3}(1 + n) / (3 (2 + n)^{1/3})`, and
   `p_star m / (m - p_star m) → 0` as `m → ∞`.
4. The Integrity Metric admits a uniform two-variable third-order expansion up to
   `O(p^{-7/2} + q⁻¹ p⁻²)`, the derivative polynomial of `integrityMetricLeading` equals
   `stationaryPolyLeading + stationaryPolyLOT`, and `integrityMetricLeading` has a unique
   interior critical point `p_crit(m) ∈ (0, m)` satisfying `p_crit(m) - optimalTrainingSize n m =
     O(1)`. -/
theorem theorem6_optimal_ridge_train_test_split {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {α c σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (∀ m p : ℕ, 0 < p → (hpm : p < m) →
      jointIntegrityMetric m p (le_of_lt hpm) S α c σ = integrityMetric p (m - p) S α c σ) ∧
    (∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) (m p : ℕ), 0 < p → (hpm : p < m) →
      ∀ (X : Ω → Matrix (Fin m) (Fin n) ℝ) (b : Ω → EuclideanSpace ℝ (Fin n))
        (ε : Ω → EuclideanSpace ℝ (Fin m)),
      HasLaw (fun ω ↦ (X ω, (b ω, ε ω))) (jointModelMeasure m n S c) P →
      (∫ ω, fullIntegrityMetricLoss (le_of_lt hpm) (X ω) α σ (b ω).ofLp (ε ω).ofLp ∂P) =
        integrityMetric p (m - p) S α c σ) ∧
    (∀ m : ℕ, 2 ≤ m →
      ∃ (p_star : ℕ) (hp_lt : p_star < m), 1 ≤ p_star ∧
        ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
          jointIntegrityMetric m p_star (le_of_lt hp_lt) S α c σ ≤
            jointIntegrityMetric m p (le_of_lt hp) S α c σ) ∧
    (∀ p_star : ℕ → ℕ, IsGlobalMinimizerSeq S α c σ p_star →
      ((fun m : ℕ ↦ (p_star m : ℝ) - optimalTrainingSize n (m : ℝ))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 : ℝ))) ∧
      Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ))
        atTop (𝓝 (optimalSplitCoeff1 n)) ∧
      Tendsto (fun m : ℕ ↦
        ((p_star m : ℝ) - optimalSplitCoeff1 n * (m : ℝ) ^ (2 / 3 : ℝ)) / (m : ℝ) ^ (1 / 3 : ℝ))
        atTop (𝓝 (-optimalSplitCoeff2 n)) ∧
      Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / ((m : ℝ) - (p_star m : ℝ))) atTop (𝓝 0)) ∧
    (∃ (P₀ : ℕ) (K : ℝ), n + 10 ≤ P₀ ∧ 0 ≤ K ∧
      ∀ p q : ℕ, P₀ ≤ p → p ≤ q →
        |integrityMetric p q S α c σ - integrityMetricLeadingPQ n σ p q -
          integrityMetricThirdOrderCoeff n S α c σ / (p : ℝ) ^ 3| ≤
          K * (((p : ℝ) ^ (7 / 2 : ℝ))⁻¹ + ((q : ℝ) * (p : ℝ) ^ 2)⁻¹)) ∧
    (∀ m p : ℝ, p ≠ 0 → m - p ≠ 0 →
      -(m - p) ^ 2 * p ^ 5 * deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p =
        stationaryPolyLeading n σ m p + stationaryPolyLOT n σ m p) ∧
    (∀ m : ℝ, 0 < m →
      ∃! p_crit ∈ Ioo 0 m, deriv (fun x : ℝ ↦ integrityMetricLeading n σ m x) p_crit = 0) ∧
    ((fun m : ℕ ↦ criticalPointLeadingNat hn hσ m - optimalTrainingSize n (m : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :=
  ⟨fun _ _ hp hpm ↦ jointIntegrityMetric_eq_integrityMetric hp hpm hS.posSemidef hα c σ,
    fun Ω _ P m p hp hpm X b ε hLaw ↦
      @expect_fullIntegrityMetricLoss_eq_integrityMetric Ω _ P m p n hp hpm S hS.posSemidef α hα
        c σ X b ε hLaw,
    fun m hm ↦ exists_global_minimizer_jointIntegrityMetric m hm S α c σ,
    fun _ hp_min ↦ ⟨isBigO_global_minimizer_sub_optimalTrainingSize hn hS hα c hσ hp_min,
      tendsto_global_minimizer_div_rpow_two_thirds hn hS hα c hσ hp_min,
      tendsto_global_minimizer_sub_coeff1_div_rpow_one_third hn hS hα c hσ hp_min,
      tendsto_global_minimizer_train_test_ratio_zero hn hS hα c hσ hp_min⟩,
    exists_uniform_thirdOrder_bound_integrityMetric hS hα c σ,
    fun m p hp hmp ↦ neg_sq_mul_pow_five_mul_deriv_integrityMetricLeading n σ m p hp hmp,
    fun _ hm ↦ existsUnique_criticalPoint_integrityMetricLeading hn hσ hm,
    isBigO_criticalPointLeading_sub_optimalTrainingSize n hn hσ⟩

private lemma jointModelMeasure_model_hypotheses (m n : ℕ)
    (S : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    HasGaussianRows (jointModelMeasure m n S c) (fun ω ↦ ω.1) S ∧
    HasLaw (fun ω ↦ ω.2.1)
      (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
      (jointModelMeasure m n S c) ∧
    HasLaw (fun ω ↦ ω.2.2)
      (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ))
      (jointModelMeasure m n S c) ∧
    IndepFun (fun ω ↦ ω.1) (fun ω ↦ (ω.2.1, ω.2.2)) (jointModelMeasure m n S c) ∧
    IndepFun (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) (jointModelMeasure m n S c) := by
  let μX := gaussianMatrixMeasure m S
  let μb := multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))
  let με := multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ)
  have hX0 := hasGaussianRows_id_gaussianMatrixMeasure m S
  have hmp_fst : MeasurePreserving Prod.fst (jointModelMeasure m n S c) μX := by
    rw [jointModelMeasure_def]; exact measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd (jointModelMeasure m n S c) (μb.prod με) := by
    rw [jointModelMeasure_def]; exact measurePreserving_snd
  have hrow : ∀ r : Fin m, HasLaw (fun ω : Matrix (Fin m) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ matrixRow ω.1 r)
      (multivariateGaussian 0 S) (jointModelMeasure m n S c) := fun r ↦
    (hX0.1 r).comp hmp_fst.hasLaw
  have hb_law : HasLaw (fun ω : Matrix (Fin m) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ω.2.1)
      μb (jointModelMeasure m n S c) :=
    measurePreserving_fst.hasLaw.comp hmp_snd.hasLaw
  have hε_law : HasLaw (fun ω : Matrix (Fin m) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ω.2.2)
      με (jointModelMeasure m n S c) :=
    measurePreserving_snd.hasLaw.comp hmp_snd.hasLaw
  have hind_X : IndepFun (fun ω : Matrix (Fin m) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ω.1)
      (fun ω ↦ (ω.2.1, ω.2.2)) (jointModelMeasure m n S c) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map
      measurable_fst.aemeasurable measurable_snd.aemeasurable,
      hmp_fst.map_eq, hmp_snd.map_eq, jointModelMeasure_def]
    simp [μX, μb, με]
  have hind_bε : IndepFun (fun ω : Matrix (Fin m) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦ ω.2.1)
      (fun ω ↦ ω.2.2) (jointModelMeasure m n S c) := by
    have h1 : IndepFun (Prod.fst ∘ Prod.snd : Matrix (Fin m) (Fin n) ℝ ×
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → _)
        (Prod.snd ∘ Prod.snd) (jointModelMeasure m n S c) := by
      rw [indepFun_iff_map_prod_eq_prod_map_map
        (measurable_fst.comp measurable_snd).aemeasurable
        (measurable_snd.comp measurable_snd).aemeasurable]
      have hpair : (fun ω : Matrix (Fin m) (Fin n) ℝ ×
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
          ((Prod.fst ∘ Prod.snd) ω, (Prod.snd ∘ Prod.snd) ω)) = Prod.snd := by
        ext ω <;> rfl
      rw [hpair, ← Measure.map_map measurable_fst measurable_snd,
        ← Measure.map_map measurable_snd measurable_snd, hmp_snd.map_eq,
        Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
    exact h1
  refine ⟨⟨hrow, ?_⟩, hb_law, hε_law, hind_X, hind_bε⟩
  rw [iIndepFun_iff_hasLaw_pi_pi hrow]
  refine ⟨((measurable_pi_iff.2 fun r ↦ measurable_matrixRow r).comp measurable_fst).aemeasurable,
    ?_⟩
  have hcomp : (fun ω : Matrix (Fin m) (Fin n) ℝ ×
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) ↦
      fun r : Fin m ↦ matrixRow ω.1 r) =
      (fun (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) ↦ matrixRow M r) ∘ Prod.fst := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.2 fun r ↦ measurable_matrixRow r)
    measurable_fst, hmp_fst.map_eq]
  exact ((iIndepFun_iff_hasLaw_pi_pi hX0.1).1 hX0.2).map_eq

/-- **Joint non-vacuity of Proposition 1, Lemma 5, single-space joint model, and Theorem 6**
(`sn-article.tex` lines 312–377): For any feature dimension `0 < n`, any positive-definite
covariance matrix `S`, any prior scale `c`, and positive parameters `0 < σ`, `0 < α`, all
hypotheses and conclusions of Proposition 1, Lemma 5, the literal single-space joint model
`(X, b, ε)` on `jointModelMeasure`, global minimizer existence, `O(m^{1/6})` accuracy, two-term
asymptotic limits, and `p_star(m)/(m - p_star(m)) → 0` hold simultaneously. -/
theorem section4_panel_joint_nonvacuity {n : ℕ} (hn : 0 < n)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (c : ℝ) {σ α : ℝ}
    (hσ : 0 < σ) (hα : 0 < α) :
    (∀ p : ℕ, n + 1 < p →
      (∫ X, (S * (Xᵀ * X)⁻¹).trace ∂gaussianMatrixMeasure p S) =
        (n : ℝ) / ((p : ℝ) - n - 1)) ∧
    ((fun p : ℕ ↦ ∫ X, (S * (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace
        ∂gaussianMatrixMeasure p S) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹)) ∧
    (∀ m : ℕ,
      HasGaussianRows (jointModelMeasure m n S c) (fun ω ↦ ω.1) S ∧
      HasLaw (fun ω ↦ ω.2.1)
        (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
        (jointModelMeasure m n S c) ∧
      HasLaw (fun ω ↦ ω.2.2)
        (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ))
        (jointModelMeasure m n S c) ∧
      IndepFun (fun ω ↦ ω.1) (fun ω ↦ (ω.2.1, ω.2.2)) (jointModelMeasure m n S c) ∧
      IndepFun (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) (jointModelMeasure m n S c)) ∧
    (∀ m p : ℕ, 0 < p → (hpm : p < m) →
      jointIntegrityMetric m p (le_of_lt hpm) S α c σ = integrityMetric p (m - p) S α c σ) ∧
    (∀ m : ℕ, 2 ≤ m →
      ∃ (p_star : ℕ) (hp_lt : p_star < m), 1 ≤ p_star ∧
        ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
          jointIntegrityMetric m p_star (le_of_lt hp_lt) S α c σ ≤
            jointIntegrityMetric m p (le_of_lt hp) S α c σ) ∧
    (∀ p_star : ℕ → ℕ, IsGlobalMinimizerSeq S α c σ p_star →
      ((fun m : ℕ ↦ (p_star m : ℝ) - optimalTrainingSize n (m : ℝ))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 : ℝ))) ∧
      Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ))
        atTop (𝓝 (optimalSplitCoeff1 n)) ∧
      Tendsto (fun m : ℕ ↦
        ((p_star m : ℝ) - optimalSplitCoeff1 n * (m : ℝ) ^ (2 / 3 : ℝ)) / (m : ℝ) ^ (1 / 3 : ℝ))
        atTop (𝓝 (-optimalSplitCoeff2 n)) ∧
      Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / ((m : ℝ) - (p_star m : ℝ))) atTop (𝓝 0)) := by
  have h6 := theorem6_optimal_ridge_train_test_split.{0} hn hS (c := c) hα hσ
  refine ⟨fun p hp ↦ ?_, ?_, fun m ↦ jointModelMeasure_model_hypotheses m n S c,
    h6.1, h6.2.2.1, h6.2.2.2.1⟩
  · simpa only [id_eq] using prop1_eq2_expect_trace_cov_mul_inv_gram
      (hasGaussianRows_id_gaussianMatrixMeasure p S) hS hp
  · simpa only [id_eq] using lemma5_eq5_isBigO hS hα
      (fun p ↦ hasGaussianRows_id_gaussianMatrixMeasure p S)

private lemma posDef_one_add_quarter_ones (n : ℕ) :
    let M : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 4 : ℝ) • (M * Mᵀ)).PosDef := by
  intro M
  have hM_herm : (M * Mᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hS_herm : ((1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 4 : ℝ) • (M * Mᵀ)).IsHermitian :=
    Matrix.isHermitian_one.add (hM_herm.smul (IsSelfAdjoint.all (1 / 4 : ℝ)))
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hS_herm, fun x hx ↦ ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  have h1 : 0 < star x ⬝ᵥ x := by
    simpa only [Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hx
  have h2 : 0 ≤ star x ⬝ᵥ ((M * Mᵀ) *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]
    have hstar : star x ᵥ* M = star (Mᵀ *ᵥ x) := by
      ext j
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hstar]
    simpa only [Matrix.one_mulVec] using (Matrix.PosSemidef.one).dotProduct_mulVec_nonneg (Mᵀ *ᵥ x)
  linarith

/-- **Non-diagonal covariance joint non-vacuity witness for Section 4** (`sn-article.tex`
lines 312–377): For every `2 ≤ n`, the symmetric matrix
`S = I_n + (1/4) 1_n 1_nᵀ` is positive definite with strictly nonzero off-diagonal entry
`S_{0,1} = 1/4 ≠ 0` and simultaneously satisfies all hypotheses and conclusions of
`section4_panel_joint_nonvacuity` (in particular for all eight panel regimes of Figures 1 & 2:
`n ∈ {5, 10}`, `c = 0.1`, `σ ∈ {0.1, 0.2}`, `α ∈ {2, 4}`). -/
theorem section4_nondiagonal_panel_joint_nonvacuity (n : ℕ) (hn : 2 ≤ n) (c : ℝ)
    {σ α : ℝ} (hσ : 0 < σ) (hα : 0 < α) :
    let M : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let S : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 4 : ℝ) • (M * Mᵀ)
    S.PosDef ∧
    S ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 ∧
    ((∀ p : ℕ, n + 1 < p →
      (∫ X, (S * (Xᵀ * X)⁻¹).trace ∂gaussianMatrixMeasure p S) =
        (n : ℝ) / ((p : ℝ) - n - 1)) ∧
    ((fun p : ℕ ↦ ∫ X, (S * (Xᵀ * X + α • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ ^ 2).trace
        ∂gaussianMatrixMeasure p S) =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹)) ∧
    (∀ m : ℕ,
      HasGaussianRows (jointModelMeasure m n S c) (fun ω ↦ ω.1) S ∧
      HasLaw (fun ω ↦ ω.2.1)
        (multivariateGaussian 0 ((c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)))
        (jointModelMeasure m n S c) ∧
      HasLaw (fun ω ↦ ω.2.2)
        (multivariateGaussian 0 (1 : Matrix (Fin m) (Fin m) ℝ))
        (jointModelMeasure m n S c) ∧
      IndepFun (fun ω ↦ ω.1) (fun ω ↦ (ω.2.1, ω.2.2)) (jointModelMeasure m n S c) ∧
      IndepFun (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2) (jointModelMeasure m n S c)) ∧
    (∀ m p : ℕ, 0 < p → (hpm : p < m) →
      jointIntegrityMetric m p (le_of_lt hpm) S α c σ = integrityMetric p (m - p) S α c σ) ∧
    (∀ m : ℕ, 2 ≤ m →
      ∃ (p_star : ℕ) (hp_lt : p_star < m), 1 ≤ p_star ∧
        ∀ p : ℕ, ∀ hp : p < m, 1 ≤ p →
          jointIntegrityMetric m p_star (le_of_lt hp_lt) S α c σ ≤
            jointIntegrityMetric m p (le_of_lt hp) S α c σ) ∧
    (∀ p_star : ℕ → ℕ, IsGlobalMinimizerSeq S α c σ p_star →
      ((fun m : ℕ ↦ (p_star m : ℝ) - optimalTrainingSize n (m : ℝ))
        =O[atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 / 6 : ℝ))) ∧
      Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / (m : ℝ) ^ (2 / 3 : ℝ))
        atTop (𝓝 (optimalSplitCoeff1 n)) ∧
      Tendsto (fun m : ℕ ↦
        ((p_star m : ℝ) - optimalSplitCoeff1 n * (m : ℝ) ^ (2 / 3 : ℝ)) / (m : ℝ) ^ (1 / 3 : ℝ))
        atTop (𝓝 (-optimalSplitCoeff2 n)) ∧
      Tendsto (fun m : ℕ ↦ (p_star m : ℝ) / ((m : ℝ) - (p_star m : ℝ))) atTop (𝓝 0))) := by
  intro M S
  have hS : S.PosDef := posDef_one_add_quarter_ones n
  refine ⟨hS, ?_, section4_panel_joint_nonvacuity (by omega) hS c hσ hα⟩
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  simp [S, M, Matrix.mul_apply, h01]

end Papers.arxiv_2504_19231

end
