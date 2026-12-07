module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22452.BrunsSmithAugmentation

/-!
# Joint Non-Vacuity Witnesses for Section 4 (Augmentation, Regularization, and Perfect Balance)

This module establishes under standard Lean axioms unconditional, non-degenerate finite-sample
joint non-vacuity witnesses on `Bool × ℝ` with two linearly independent features over `Bool` for the
main Section 4 theorems of `Papers.arxiv_2509_22452.BrunsSmithAugmentation`:
- `Papers.arxiv_2509_22452.exists_nonvacuous_prop1_and_regularization`: non-balanced nuisance
  estimator (`imbalanceRatio ≠ 0, 1` in every coordinate), invertible weighted Gram and Ridge
  matrices, nonzero denominators, non-trivial augmentation (`mixedBiasEstimator ≠
  outcomeRegressionEstimator`), Proposition 1 augmentation identity, and the Ridge estimator
  regularization formula (`lam = 1`).
- `Papers.arxiv_2509_22452.exists_nonvacuous_isPerfectlyBalanced_triple_identity`: perfectly
  balanced nuisance estimator (`IsPerfectlyBalanced`), distinct linear outcome coefficients
  `β₁ ≠ β₂`, `SatisfiesLinearOutcomeEq` at `olsBetaHat`, `SatisfiesIpwCollapseEq`, the triple
  estimator identity (`mixedBiasEstimator = ipwTypeEstimator = outcomeRegressionEstimator olsAHat`),
  and invariance across linear outcome nuisances.
-/

public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2509_22452

private def sampleObs : Fin 4 → Bool × ℝ := fun i ↦
  if i.1 = 0 then (true, 2)
  else if i.1 = 1 then (true, 4)
  else if i.1 = 2 then (false, 1)
  else (false, 3)

private def sampleSab : Bool × ℝ → ℝ := fun _ ↦ -1

private def sampleM1 : (Bool → ℝ) →ₗ[ℝ] (Bool × ℝ → ℝ) where
  toFun h _ := h true
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma sampleM1_apply (h : Bool → ℝ) (o : Bool × ℝ) : sampleM1 h o = h true := rfl

private def sampleM2 : (Bool → ℝ) →ₗ[ℝ] (Bool × ℝ → ℝ) where
  toFun g o := o.2 * g o.1
  map_add' _ _ := by ext o; dsimp; ring
  map_smul' _ _ := by ext o; dsimp; ring

private lemma sampleM2_apply (g : Bool → ℝ) (o : Bool × ℝ) : sampleM2 g o = o.2 * g o.1 := rfl

private def samplePhi : Bool → Fin 2 → ℝ := fun z j ↦
  if j = 0 then 1 else if z then 1 else 0

private lemma empiricalMean_fin4 (f : Bool × ℝ → ℝ) :
    MeasureTheory.empiricalMean sampleObs f =
      (4 : ℝ)⁻¹ * (f (true, 2) + f (true, 4) + f (false, 1) + f (false, 3)) := by
  have h0 : sampleObs 0 = (true, 2) := rfl
  have h1 : sampleObs 1 = (true, 4) := rfl
  have h2 : sampleObs 2 = (false, 1) := rfl
  have h3 : sampleObs 3 = (false, 3) := rfl
  rw [MeasureTheory.empiricalMean_def, smul_eq_mul, Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num

private lemma sample_gram_entries :
    let G := weightedFeatureGramMatrix sampleObs Prod.fst sampleSab samplePhi
    G 0 0 = 1 ∧ G 0 1 = 1 / 2 ∧ G 1 0 = 1 / 2 ∧ G 1 1 = 1 / 2 := by
  intro G
  simp only [G, weightedFeatureGramMatrix_apply, empiricalMean_fin4, sampleSab, samplePhi]
  norm_num

private lemma sample_gram_det_isUnit :
    IsUnit (weightedFeatureGramMatrix sampleObs Prod.fst sampleSab samplePhi).det := by
  obtain ⟨h00, h01, h10, h11⟩ := sample_gram_entries
  rw [Matrix.det_fin_two, h00, h01, h10, h11, isUnit_iff_ne_zero]
  norm_num

private lemma sample_glam_det_isUnit :
    IsUnit (weightedFeatureGramMatrix sampleObs Prod.fst sampleSab samplePhi +
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := by
  obtain ⟨h00, h01, h10, h11⟩ := sample_gram_entries
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, h00, h01, h10,
    h11]
  rw [isUnit_iff_ne_zero]
  norm_num

private lemma sample_denom_ne_zero :
    ∀ j : Fin 2, MeasureTheory.empiricalMean sampleObs (sampleM1 (fun z ↦ samplePhi z j)) ≠ 0 :=
  by
    intro j
    fin_cases j <;>
    · rw [empiricalMean_fin4]
      simp only [sampleM1_apply, samplePhi]
      norm_num

/-- Unconditional non-degenerate joint non-vacuity witness for Proposition 1 and Ridge
regularization (`lam = 1`) on `n = 4` observations with two linearly independent features over
`Bool`: the feature Gram matrix and Ridge matrix have invertible determinants, all denominators are
nonzero, all coordinate imbalance ratios lie strictly outside `{0, 1}`, the un-augmented one-step
and outcome-regression estimators are distinct, Proposition 1 augmentation restores equality, and
the Ridge regularization identity holds. -/
theorem exists_nonvacuous_prop1_and_regularization :
    ∃ (n : ℕ) (O : Fin n → Bool × ℝ) (Z : Bool × ℝ → Bool) (s_ab : Bool × ℝ → ℝ)
      (m₁ m₂ : (Bool → ℝ) →ₗ[ℝ] (Bool × ℝ → ℝ)) (φ : Bool → Fin 2 → ℝ)
      (α_hat β_hat : Fin 2 → ℝ) (b_hat : Bool → ℝ),
      2 ≤ n ∧
      b_hat = linearFeatureMap φ α_hat ∧
      IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det ∧
      (∀ j : Fin 2, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) ∧
      (∀ j : Fin 2, imbalanceRatio O Z s_ab m₁ φ b_hat j ≠ 0 ∧
        imbalanceRatio O Z s_ab m₁ φ b_hat j ≠ 1) ∧
      SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat (olsBetaHat O Z s_ab m₂ φ) ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat ≠
        outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat =
        outcomeRegressionEstimator O Z s_ab m₁ m₂
          (augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat (olsBetaHat O Z s_ab m₂ φ)) ∧
      IsUnit (weightedFeatureGramMatrix O Z s_ab φ +
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ∧
      let G := weightedFeatureGramMatrix O Z s_ab φ
      let Gl := G + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let u : Fin 2 → ℝ := fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))
      let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ (linearFeatureMap φ α_hat))
      let est := mixedBiasEstimator O Z s_ab m₁ m₂
        (linearFeatureMap φ (ridgeBetaHat O Z s_ab m₂ φ 1)) (linearFeatureMap φ α_hat)
      est = outcomeRegressionEstimator O Z s_ab m₁ m₂
          (linearFeatureMap φ (((1 - Γ) * Gl⁻¹ + Γ * G⁻¹) *ᵥ u)) ∧
        est = outcomeRegressionEstimator O Z s_ab m₁ m₂
          (linearFeatureMap φ (((1 + (1 : ℝ) • (Γ * G⁻¹)) * Gl⁻¹) *ᵥ u)) := by
  let α_hat : Fin 2 → ℝ := fun _ ↦ 2
  let β_hat : Fin 2 → ℝ := fun _ ↦ 1
  let b_hat : Bool → ℝ := linearFeatureMap samplePhi α_hat
  have himb : ∀ j : Fin 2,
      imbalanceRatio sampleObs Prod.fst sampleSab sampleM1 samplePhi b_hat j ≠ 0 ∧
      imbalanceRatio sampleObs Prod.fst sampleSab sampleM1 samplePhi b_hat j ≠ 1 := by
    intro j
    fin_cases j <;>
    · simp only [imbalanceRatio_apply, empiricalMean_fin4, sampleSab, sampleM1_apply, samplePhi,
        b_hat, linearFeatureMap_apply, α_hat, Fin.sum_univ_two]
      norm_num
  have hlin : SatisfiesLinearOutcomeEq sampleObs Prod.fst sampleSab sampleM2 samplePhi b_hat
      (olsBetaHat sampleObs Prod.fst sampleSab sampleM2 samplePhi) :=
    olsBetaHat_satisfiesLinearOutcomeEq sample_gram_det_isUnit sampleM2 α_hat
  have hneq : mixedBiasEstimator sampleObs Prod.fst sampleSab sampleM1 sampleM2
      (linearFeatureMap samplePhi β_hat) b_hat ≠
      outcomeRegressionEstimator sampleObs Prod.fst sampleSab sampleM1 sampleM2
        (linearFeatureMap samplePhi β_hat) := by
    simp only [mixedBiasEstimator_def, outcomeRegressionEstimator_eq_empiricalMean,
      empiricalMean_fin4, sampleSab, sampleM1_apply, sampleM2_apply, linearFeatureMap_apply,
      samplePhi, b_hat, α_hat, β_hat, Fin.sum_univ_two]
    norm_num
  have haug := mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented sampleObs Prod.fst
    sampleSab sampleM1 samplePhi sampleM2 b_hat β_hat
    (olsBetaHat sampleObs Prod.fst sampleSab sampleM2 samplePhi) hlin sample_denom_ne_zero
  have hridge := mixedBiasEstimator_ridge_eq_outcomeRegressionEstimator_augmented sampleObs Prod.fst
    sampleSab sampleM1 sampleM2 samplePhi α_hat 1 sample_gram_det_isUnit sample_glam_det_isUnit
    sample_denom_ne_zero
  exact ⟨4, sampleObs, Prod.fst, sampleSab, sampleM1, sampleM2, samplePhi, α_hat, β_hat, b_hat,
    by decide, rfl, sample_gram_det_isUnit, sample_denom_ne_zero, himb, hlin, hneq, haug,
    sample_glam_det_isUnit, hridge.1, hridge.2⟩

/-- Unconditional non-degenerate joint non-vacuity witness for `IsPerfectlyBalanced` and the
perfect-balance triple estimator identity on `n = 4` observations: there exist a perfectly balanced
IPW nuisance `b_hat` (with `imbalanceRatio = 1` in every coordinate) and distinct linear outcome
coefficients `β₁ ≠ β₂` such that `SatisfiesLinearOutcomeEq` holds at `olsBetaHat`,
`SatisfiesIpwCollapseEq` holds at `β₁`, all three estimators (`mixedBiasEstimator`,
`ipwTypeEstimator`, and `outcomeRegressionEstimator` at `olsAHat`) coincide, and the one-step
estimator is invariant between `β₁` and `β₂` while remaining distinct from the un-augmented
outcome-regression estimator at `β₁`. -/
theorem exists_nonvacuous_isPerfectlyBalanced_triple_identity :
    ∃ (n : ℕ) (O : Fin n → Bool × ℝ) (Z : Bool × ℝ → Bool) (s_ab : Bool × ℝ → ℝ)
      (m₁ m₂ : (Bool → ℝ) →ₗ[ℝ] (Bool × ℝ → ℝ)) (φ : Bool → Fin 2 → ℝ)
      (b_hat : Bool → ℝ) (β₁ β₂ : Fin 2 → ℝ),
      2 ≤ n ∧
      β₁ ≠ β₂ ∧
      IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det ∧
      (∀ j : Fin 2, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) ∧
      IsPerfectlyBalanced O Z s_ab m₁ φ b_hat ∧
      SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat (olsBetaHat O Z s_ab m₂ φ) ∧
      SatisfiesIpwCollapseEq O Z s_ab m₁ (linearFeatureMap φ β₁) b_hat ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β₁) b_hat =
        ipwTypeEstimator O Z s_ab m₁ m₂ b_hat ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β₁) b_hat =
        outcomeRegressionEstimator O Z s_ab m₁ m₂ (olsAHat O Z s_ab m₂ φ) ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β₁) b_hat =
        mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β₂) b_hat ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β₁) b_hat ≠
        outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β₁) := by
  let b_hat : Bool → ℝ := fun z ↦ if z then 2 else 0
  let α_bal : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 2
  let β₁ : Fin 2 → ℝ := fun _ ↦ 1
  let β₂ : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 4
  have hb_eq : b_hat = linearFeatureMap samplePhi α_bal := by
    ext z
    cases z <;>
    · simp only [b_hat, linearFeatureMap_apply, samplePhi, α_bal, Fin.sum_univ_two]
      norm_num
  have hβ_ne : β₁ ≠ β₂ := fun h ↦ by
    have h0 := congrFun h 0
    simp only [β₁, β₂] at h0
    norm_num at h0
  have hbal : IsPerfectlyBalanced sampleObs Prod.fst sampleSab sampleM1 samplePhi b_hat := by
    rw [isPerfectlyBalanced_iff]
    intro j
    fin_cases j <;>
    · simp only [imbalanceRatio_apply, empiricalMean_fin4, sampleSab, sampleM1_apply, samplePhi,
        b_hat]
      norm_num
  have hlin : SatisfiesLinearOutcomeEq sampleObs Prod.fst sampleSab sampleM2 samplePhi b_hat
      (olsBetaHat sampleObs Prod.fst sampleSab sampleM2 samplePhi) := by
    rw [hb_eq]
    exact olsBetaHat_satisfiesLinearOutcomeEq sample_gram_det_isUnit sampleM2 α_bal
  have hipw := (ipwCollapseEq_of_isPerfectlyBalanced sampleObs Prod.fst sampleSab sampleM1 samplePhi
    sampleM2 b_hat β₁ hbal sample_denom_ne_zero).1
  have htriple := triple_estimator_identity_of_isPerfectlyBalanced sampleObs Prod.fst sampleSab
    sampleM1 samplePhi sampleM2 b_hat β₁
    (olsBetaHat sampleObs Prod.fst sampleSab sampleM2 samplePhi) hbal sample_denom_ne_zero hlin
  have hconst := mixedBiasEstimator_eq_const_of_isPerfectlyBalanced sampleObs Prod.fst sampleSab
    sampleM1 samplePhi sampleM2 b_hat hbal sample_denom_ne_zero β₁ β₂
  have hneq : mixedBiasEstimator sampleObs Prod.fst sampleSab sampleM1 sampleM2
      (linearFeatureMap samplePhi β₁) b_hat ≠
      outcomeRegressionEstimator sampleObs Prod.fst sampleSab sampleM1 sampleM2
        (linearFeatureMap samplePhi β₁) := by
    rw [htriple.1]
    simp only [ipwTypeEstimator_eq_empiricalMean, outcomeRegressionEstimator_eq_empiricalMean,
      empiricalMean_fin4, sampleM1_apply, sampleM2_apply, linearFeatureMap_apply, samplePhi,
      b_hat, β₁, Fin.sum_univ_two]
    norm_num
  exact ⟨4, sampleObs, Prod.fst, sampleSab, sampleM1, sampleM2, samplePhi, b_hat, β₁, β₂,
    by decide, hβ_ne, sample_gram_det_isUnit, sample_denom_ne_zero, hbal, hlin, hipw,
    htriple.1, htriple.2.1, hconst, hneq⟩

end Papers.arxiv_2509_22452
