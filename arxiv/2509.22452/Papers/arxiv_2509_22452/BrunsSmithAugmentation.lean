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

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import PaperLib.Statistics.RidgeRegression.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2509_22452.MixedBias
public import Papers.arxiv_2509_22452.RobinsIdentities.OlsBridge

/-!
# Augmented Outcome Regression, Regularization Formulas, IPW Dual, and Perfect Balance

Formalization under standard Lean axioms of Section 4 of Rotnitzky, Smucler,
and Robins (`arXiv:2509.22452v2`): Proposition 1 (`\label{prop:main}`, `\eqref{eq:main_aug}`),
Bruns--Smith et al. (2025) Propositions 3.1–3.2, Ridge / $\ell_1$ / $\ell_\infty$ regularization
characterizations, symmetric IPW dual, and perfect balance unification.

## Main declarations

- Prop. 3.1: `imbalanceFeatureVec`, `empiricalMean_m2_eq_neg_sab_mul_tilde`,
  `empiricalMean_m2_eq_dotProduct_imbalanceFeatureVec`, `brunsSmith_prop31_special_case`
- Prop. 1: `imbalanceRatio`, `augmentedBeta`, `augmentedOutcomeEst`,
  `mixedBiasEstimator_sub_outcomeRegressionEstimator_augmented`,
  `mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented_iff`,
  `mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented_iff_of_denom_ne_zero`,
  `mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented`
- Prop. 3.2, regularization & dual: `brunsSmith_prop32_special_case`, `ridgeBetaHat`,
  `ridgeBetaHat_eq_ridgeEstimate`, `ridge_augmentedBeta_formula`,
  `mixedBiasEstimator_ridge_eq_outcomeRegressionEstimator_augmented`,
  `augmentedBeta_eq_of_gram_mulVec_sub_eq`,
  `mixedBiasEstimator_eq_outcomeRegressionEstimator_of_gram_mulVec_sub_eq`,
  `augmentedBeta_eq_of_lasso_subgradient`,
  `mixedBiasEstimator_lasso_eq_outcomeRegressionEstimator_augmented`,
  `augmentedBeta_bound_of_linfty_residual`,
  `mixedBiasEstimator_linfty_eq_outcomeRegressionEstimator_augmented`, `dualImbalanceRatio`,
  `augmentedAlpha`, `augmentedIpwEst`, `mixedBiasEstimator_eq_ipwTypeEstimator_augmented`
- Perfect balance: `IsPerfectlyBalanced`, `isPerfectlyBalanced_iff`,
  `isPerfectlyBalanced_iff_of_denom_ne_zero`, `augmentedBeta_eq_of_isPerfectlyBalanced`,
  `augmentedOutcomeEst_eq_of_isPerfectlyBalanced`, `ipwCollapseEq_of_isPerfectlyBalanced`,
  `mixedBiasEstimator_eq_const_of_isPerfectlyBalanced`,
  `triple_estimator_identity_of_isPerfectlyBalanced`

## Source correspondence & notes

`augmented_note_v6.tex`, §4 (`\label{sec:bruns}`, lines 307–433).
Source statement notes: None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2509_22452

variable {𝒪 𝒵 J K : Type*} {n : ℕ}

/-! ### 1. Linear feature nuisances and generalization of Proposition 3.1 -/

section Prop31Generalization

private lemma empiricalMean_map_linearFeatureMap [Fintype J] (O : Fin n → 𝒪)
    (m : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (β : J → ℝ) :
    MeasureTheory.empiricalMean O (m (linearFeatureMap φ β)) =
      ∑ j : J, β j * MeasureTheory.empiricalMean O (m (fun z ↦ φ z j)) := by
  rw [linearMap_apply_linearFeatureMap]
  simp_rw [MeasureTheory.empiricalMean_def, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma empiricalMean_sab_linearFeatureMap [Fintype J] (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (φ : 𝒵 → J → ℝ) (β : J → ℝ) (b_hat : 𝒵 → ℝ) :
    MeasureTheory.empiricalMean O (fun o ↦ s_ab o * linearFeatureMap φ β (Z o) * b_hat (Z o)) =
      -∑ j : J, MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j) *
        β j := by
  simp_rw [MeasureTheory.empiricalMean_def, smul_eq_mul, linearFeatureMap_apply, Finset.mul_sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring

section
variable (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)

/-- Empirical imbalance feature vector $\widehat{\Phi}_{\widehat{b}, j}$. -/
@[expose] noncomputable def imbalanceFeatureVec (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) : J → ℝ :=
  fun j ↦ MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j)

/-- Definitional equality for `imbalanceFeatureVec`. -/
lemma imbalanceFeatureVec_def (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) :
    imbalanceFeatureVec O Z s_ab φ b_hat =
      fun j ↦ MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j) := rfl

/-- Coordinate evaluation of `imbalanceFeatureVec`. -/
@[simp, grind =] theorem imbalanceFeatureVec_apply (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) (j : J) :
    imbalanceFeatureVec O Z s_ab φ b_hat j =
      MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j) := rfl

/-- Equation `\eqref{eq:basic}` (line 317): under `SatisfiesLinearOutcomeEq`,
$\mathbb{P}_n\{m_2(O, \widehat{b})\} = \mathbb{P}_n\{-s_{ab}\widehat{b}(Z)\widetilde{a}(Z)\}$. -/
theorem empiricalMean_m2_eq_neg_sab_mul_tilde [Fintype J] (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ))
    (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) (β_tilde : J → ℝ)
    (hβ_tilde : SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β_tilde) :
    MeasureTheory.empiricalMean O (m₂ b_hat) = MeasureTheory.empiricalMean O
      (fun o ↦ -s_ab o * b_hat (Z o) * linearFeatureMap φ β_tilde (Z o)) := by
  rw [satisfiesLinearOutcomeEq_iff, MeasureTheory.empiricalMean_add] at hβ_tilde
  have hneg : MeasureTheory.empiricalMean O (fun o ↦
      -s_ab o * b_hat (Z o) * linearFeatureMap φ β_tilde (Z o)) = -MeasureTheory.empiricalMean O
      (fun o ↦ s_ab o * b_hat (Z o) * linearFeatureMap φ β_tilde (Z o)) := by
    simp_rw [MeasureTheory.empiricalMean_def, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, mul_neg]
  linarith

/-- Equation `\eqref{eq:linear_transform}` (line 319): under `SatisfiesLinearOutcomeEq`,
$\mathbb{P}_n\{m_2(O, \widehat{b})\} = \widehat{\Phi}_{\widehat{b}}^\top \widetilde{\beta}$. -/
theorem empiricalMean_m2_eq_dotProduct_imbalanceFeatureVec [Fintype J]
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) (β_tilde : J → ℝ)
    (hβ_tilde : SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β_tilde) :
    MeasureTheory.empiricalMean O (m₂ b_hat) =
      ∑ j : J, imbalanceFeatureVec O Z s_ab φ b_hat j * β_tilde j := by
  rw [empiricalMean_m2_eq_neg_sab_mul_tilde O Z s_ab m₂ φ b_hat β_tilde hβ_tilde]
  simp_rw [imbalanceFeatureVec_apply, MeasureTheory.empiricalMean_def, smul_eq_mul,
    linearFeatureMap_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring

end

/-- Special case corresponding to Proposition 3.1 of Bruns--Smith et al. (2025) (lines 328–332),
reducing $\widetilde{\beta}$ to `ProbabilityTheory.multipleOlsEstimate`. -/
theorem brunsSmith_prop31_special_case [Fintype J] [DecidableEq J] (hn : n ≠ 0) (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ) (φ : 𝒵 → J → ℝ) (α_hat : J → ℝ)
    (hG : IsUnit (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ).det) :
    MeasureTheory.empiricalMean O (fun o ↦ Y o * linearFeatureMap φ α_hat (Z o)) =
      ∑ j : J, imbalanceFeatureVec O Z (fun _ ↦ -1) φ (linearFeatureMap φ α_hat) j *
        ProbabilityTheory.multipleOlsEstimate
          (Matrix.of fun i j ↦ φ (Z (O i)) j) (fun i ↦ Y (O i)) j := by
  let m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ) :=
    { toFun := fun g o ↦ Y o * g (Z o)
      map_add' := fun _ _ ↦ by ext o; dsimp; ring
      map_smul' := fun _ _ ↦ by ext o; dsimp; ring }
  have heq := empiricalMean_m2_eq_dotProduct_imbalanceFeatureVec O Z (fun _ ↦ -1) m₂ φ
    (linearFeatureMap φ α_hat) (olsBetaHat O Z (fun _ ↦ -1) m₂ φ)
    (olsBetaHat_satisfiesLinearOutcomeEq hG m₂ α_hat)
  rw [olsBetaHat_eq_multipleOlsEstimate hn O Z Y (fun _ _ ↦ rfl) φ] at heq; exact heq

end Prop31Generalization

/-! ### 2. Main Proposition 1 and sharp algebraic characterization -/

section MainProposition

variable (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
  (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ)

/-- Coordinate-wise empirical imbalance ratio $\gamma_j$ (line 355). -/
@[expose] noncomputable def imbalanceRatio (b_hat : 𝒵 → ℝ) (j : J) : ℝ :=
  MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j) /
    MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j))

/-- Definitional equality for `imbalanceRatio`. -/
lemma imbalanceRatio_def (b_hat : 𝒵 → ℝ) (j : J) : imbalanceRatio O Z s_ab m₁ φ b_hat j =
    MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j) /
      MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) := rfl

/-- Coordinate evaluation of `imbalanceRatio`. -/
@[simp, grind =] theorem imbalanceRatio_apply (b_hat : 𝒵 → ℝ) (j : J) :
    imbalanceRatio O Z s_ab m₁ φ b_hat j = MeasureTheory.empiricalMean O (fun o ↦
      -s_ab o * b_hat (Z o) * φ (Z o) j) / MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) := rfl

/-- Augmented regression coefficient vector $\widetilde{\beta}_{aug, j}$ (line 349). -/
@[expose] noncomputable def augmentedBeta (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ) (j : J) : ℝ :=
  (1 - imbalanceRatio O Z s_ab m₁ φ b_hat j) * β_hat j + imbalanceRatio O Z s_ab m₁ φ b_hat j *
    β_tilde j

/-- Definitional equality for `augmentedBeta`. -/
lemma augmentedBeta_def (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ) (j : J) :
    augmentedBeta O Z s_ab m₁ φ b_hat β_hat β_tilde j = (1 - imbalanceRatio O Z s_ab m₁ φ b_hat j) *
      β_hat j + imbalanceRatio O Z s_ab m₁ φ b_hat j * β_tilde j := rfl

/-- Coordinate evaluation of `augmentedBeta`. -/
@[simp, grind =] theorem augmentedBeta_apply (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ) (j : J) :
    augmentedBeta O Z s_ab m₁ φ b_hat β_hat β_tilde j = (1 - imbalanceRatio O Z s_ab m₁ φ b_hat j) *
      β_hat j + imbalanceRatio O Z s_ab m₁ φ b_hat j * β_tilde j := rfl

/-- Augmented outcome nuisance estimator $\widetilde{a}_{aug}(z)$ (line 345). -/
@[expose] noncomputable def augmentedOutcomeEst [Fintype J] (b_hat : 𝒵 → ℝ) (β_hat β_tilde :
    J → ℝ) : 𝒵 → ℝ := linearFeatureMap φ (augmentedBeta O Z s_ab m₁ φ b_hat β_hat β_tilde)

/-- Definitional equality for `augmentedOutcomeEst`. -/
lemma augmentedOutcomeEst_def [Fintype J] (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ) :
    augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat β_tilde = linearFeatureMap φ (augmentedBeta O Z
      s_ab m₁ φ b_hat β_hat β_tilde) := rfl

/-- Pointwise evaluation of `augmentedOutcomeEst`. -/
@[simp, grind =] theorem augmentedOutcomeEst_apply [Fintype J] (b_hat : 𝒵 → ℝ) (β_hat β_tilde :
    J → ℝ) (z : 𝒵) : augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat β_tilde z =
      ∑ j : J, augmentedBeta O Z s_ab m₁ φ b_hat β_hat β_tilde j * φ z j := rfl

/-- Exact unconditional algebraic difference between $\widehat{\chi}_{\widehat{a},\widehat{b}}$
and $\widehat{\chi}_{\widetilde{a}_{aug}, 0}$. -/
theorem mixedBiasEstimator_sub_outcomeRegressionEstimator_augmented [Fintype J]
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat -
      outcomeRegressionEstimator O Z s_ab m₁ m₂
        (augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat β_tilde) =
      MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * b_hat (Z o) * linearFeatureMap φ β_tilde (Z o) + m₂ b_hat o) +
      ∑ j : J, (MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) *
        imbalanceRatio O Z s_ab m₁ φ b_hat j -
        MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j)) *
        (β_hat j - β_tilde j) := by
  rw [mixedBiasEstimator_def, outcomeRegressionEstimator_eq_empiricalMean, augmentedOutcomeEst_def,
    empiricalMean_map_linearFeatureMap, empiricalMean_map_linearFeatureMap,
    MeasureTheory.empiricalMean_add, empiricalMean_sab_linearFeatureMap]
  have htilde : MeasureTheory.empiricalMean O (fun o ↦ s_ab o * b_hat (Z o) *
      linearFeatureMap φ β_tilde (Z o)) = -∑ j : J, MeasureTheory.empiricalMean O
      (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j) * β_tilde j := by
    rw [← empiricalMean_sab_linearFeatureMap]; congr 1; ext o; ring
  have hsum : (∑ j : J, β_hat j * MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j))) -
      (∑ j : J, augmentedBeta O Z s_ab m₁ φ b_hat β_hat β_tilde j * MeasureTheory.empiricalMean O
        (m₁ (fun z ↦ φ z j))) + (-∑ j : J, MeasureTheory.empiricalMean O (fun o ↦
        -s_ab o * b_hat (Z o) * φ (Z o) j) * β_hat j + ∑ j : J, MeasureTheory.empiricalMean O
        (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j) * β_tilde j) = ∑ j : J,
      (MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) * imbalanceRatio O Z s_ab m₁ φ b_hat j -
        MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j)) *
      (β_hat j - β_tilde j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [augmentedBeta]; ring
  linarith

/-- Sharp necessary-and-sufficient condition for
$\widehat{\chi}_{\widehat{a},\widehat{b}} = \widehat{\chi}_{\widetilde{a}_{aug}, 0}$. -/
theorem mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented_iff [Fintype J]
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat = outcomeRegressionEstimator
        O Z s_ab m₁ m₂ (augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat β_tilde) ↔
      MeasureTheory.empiricalMean O (fun o ↦
        s_ab o * b_hat (Z o) * linearFeatureMap φ β_tilde (Z o) + m₂ b_hat o) +
      ∑ j : J, (MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) *
        imbalanceRatio O Z s_ab m₁ φ b_hat j -
        MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * b_hat (Z o) * φ (Z o) j)) *
        (β_hat j - β_tilde j) = 0 := by
  rw [← sub_eq_zero, mixedBiasEstimator_sub_outcomeRegressionEstimator_augmented]

/-- Under nonzero denominators $\mathbb{P}_n\{m_1(O, \varphi_j)\} \neq 0$,
$\widehat{\chi}_{\widehat{a},\widehat{b}} = \widehat{\chi}_{\widetilde{a}_{aug}, 0}$ holds iff
`SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β_tilde`. -/
theorem mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented_iff_of_denom_ne_zero [Fintype J]
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat = outcomeRegressionEstimator
        O Z s_ab m₁ m₂ (augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat β_tilde) ↔
      SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β_tilde := by
  rw [mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented_iff, satisfiesLinearOutcomeEq_iff]
  have hsum0 : ∑ j : J, (MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) * imbalanceRatio O Z
      s_ab m₁ φ b_hat j - MeasureTheory.empiricalMean O (fun o ↦
      -s_ab o * b_hat (Z o) * φ (Z o) j)) * (β_hat j - β_tilde j) = 0 := Finset.sum_eq_zero fun j
    _ ↦ by rw [imbalanceRatio_apply, mul_div_cancel₀ _ (hdenom j), sub_self, zero_mul]
  rw [hsum0, add_zero]

/-- Proposition 1 (`\label{prop:main}`, `\eqref{eq:main_aug}`, lines 338–363). -/
theorem mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented [Fintype J]
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ)
    (hβ_tilde : SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β_tilde)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat = outcomeRegressionEstimator
      O Z s_ab m₁ m₂ (augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat β_tilde) :=
  (mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented_iff_of_denom_ne_zero O Z s_ab m₁ φ
    m₂ b_hat β_hat β_tilde hdenom).mpr hβ_tilde

end MainProposition

/-! ### 3. Proposition 3.2, Ridge / $\ell_1$ / $\ell_\infty$ characterizations, and IPW dual -/

section SpecializationsAndDual

/-- Specialization of Proposition 1 to Proposition 3.2 of Bruns--Smith et al. (2025)
(lines 393–395) with $\widetilde{\beta} = \widehat{\beta}_{OLS}$
(`ProbabilityTheory.multipleOlsEstimate`). -/
theorem brunsSmith_prop32_special_case [Fintype J] [DecidableEq J] (hn : n ≠ 0) (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ) (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ))
    {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o))
    (φ : 𝒵 → J → ℝ) (β_hat α_hat : J → ℝ)
    (hG : IsUnit (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ).det)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    mixedBiasEstimator O Z (fun _ ↦ -1) m₁ m₂ (linearFeatureMap φ β_hat)
        (linearFeatureMap φ α_hat) = outcomeRegressionEstimator O Z (fun _ ↦ -1) m₁ m₂
        (augmentedOutcomeEst O Z (fun _ ↦ -1) m₁ φ (linearFeatureMap φ α_hat) β_hat
          (ProbabilityTheory.multipleOlsEstimate
            (Matrix.of fun i j ↦ φ (Z (O i)) j) (fun i ↦ Y (O i)))) := by
  have hsol := olsBetaHat_satisfiesLinearOutcomeEq hG m₂ α_hat
  rw [olsBetaHat_eq_multipleOlsEstimate hn O Z Y hm₂ φ] at hsol
  exact mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented O Z (fun _ ↦ -1) m₁ φ m₂
    (linearFeatureMap φ α_hat) β_hat _ hsol hdenom

/-- Ridge-regularized linear nuisance parameter estimator $\widehat{\beta}_{\lambda}$. -/
@[expose] noncomputable def ridgeBetaHat [Fintype J] [DecidableEq J] (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (lam : ℝ) : J → ℝ :=
  (weightedFeatureGramMatrix O Z s_ab φ + lam • (1 : Matrix J J ℝ))⁻¹ *ᵥ
    fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))

/-- Definitional equality for `ridgeBetaHat`. -/
lemma ridgeBetaHat_def [Fintype J] [DecidableEq J] (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (lam : ℝ) : ridgeBetaHat O Z s_ab m₂ φ lam =
      (weightedFeatureGramMatrix O Z s_ab φ + lam • (1 : Matrix J J ℝ))⁻¹ *ᵥ
        fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k)) := rfl

/-- Coordinate evaluation of `ridgeBetaHat`. -/
@[simp, grind =] theorem ridgeBetaHat_apply [Fintype J] [DecidableEq J] (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ) (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (lam : ℝ)
    (j : J) : ridgeBetaHat O Z s_ab m₂ φ lam j =
      ((weightedFeatureGramMatrix O Z s_ab φ + lam • (1 : Matrix J J ℝ))⁻¹ *ᵥ
        fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) j := rfl

/-- Exact bridge from `ridgeBetaHat` to `ProbabilityTheory.ridgeEstimate`. -/
theorem ridgeBetaHat_eq_ridgeEstimate [Fintype J] [DecidableEq J] (hn : n ≠ 0) (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ) {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o)) (φ : 𝒵 → J → ℝ) (lam : ℝ) :
    ridgeBetaHat O Z (fun _ ↦ -1) m₂ φ lam = ProbabilityTheory.ridgeEstimate
      (Matrix.of fun i j ↦ φ (Z (O i)) j) (fun i ↦ Y (O i)) ((n : ℝ) * lam) := by
  let X : Matrix (Fin n) J ℝ := Matrix.of fun i j ↦ φ (Z (O i)) j
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmat : weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ + lam • (1 : Matrix J J ℝ) =
      (n : ℝ)⁻¹ • ProbabilityTheory.ridgeMatrix X ((n : ℝ) * lam) := by
    rw [weightedFeatureGramMatrix_neg_one_eq_smul_gramMatrix, ProbabilityTheory.ridgeMatrix_def,
      smul_add, smul_smul, inv_mul_cancel_left₀ hn_ne lam]
  have hinv : (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ + lam • (1 : Matrix J J ℝ))⁻¹ =
      (n : ℝ) • (ProbabilityTheory.ridgeMatrix X ((n : ℝ) * lam))⁻¹ := by
    rw [hmat]; by_cases hX : IsUnit (ProbabilityTheory.ridgeMatrix X ((n : ℝ) * lam)).det
    · exact Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hn_ne, one_smul, Matrix.mul_nonsing_inv _ hX])
    · have hnot : ¬ IsUnit ((n : ℝ)⁻¹ • ProbabilityTheory.ridgeMatrix X ((n : ℝ) * lam)).det :=
        fun h ↦ hX (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul
          (by rw [Matrix.det_smul, isUnit_iff_ne_zero] at h; exact h)))
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot,
        Matrix.nonsing_inv_apply_not_isUnit _ hX, smul_zero]
  rw [ridgeBetaHat_def, hinv, empiricalMean_m₂_eq_smul_transpose_mulVec O Z Y hm₂ φ,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_ne, one_smul,
    ProbabilityTheory.ridgeEstimate_def]

section
variable (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
  (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ)

/-- Explicit matrix formula for `augmentedBeta` when $\widehat{\beta} = (G + \lambda I)^{-1} u$ is
the Ridge estimator and $\widetilde{\beta} = G^{-1} u$ (lines 406–412). -/
theorem ridge_augmentedBeta_formula [Fintype J] [DecidableEq J] (b_hat : 𝒵 → ℝ)
    (G : Matrix J J ℝ) (u : J → ℝ) (lam : ℝ)
    (hG : IsUnit G.det) (hGlam : IsUnit (G + lam • (1 : Matrix J J ℝ)).det) :
    let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ b_hat)
    let Gl := G + lam • (1 : Matrix J J ℝ)
    augmentedBeta O Z s_ab m₁ φ b_hat (Gl⁻¹ *ᵥ u) (G⁻¹ *ᵥ u) = ((1 - Γ) * Gl⁻¹ + Γ * G⁻¹) *ᵥ u ∧
      augmentedBeta O Z s_ab m₁ φ b_hat (Gl⁻¹ *ᵥ u) (G⁻¹ *ᵥ u) =
        ((1 + lam • (Γ * G⁻¹)) * Gl⁻¹) *ᵥ u := by
  intro Γ Gl
  have h1 : augmentedBeta O Z s_ab m₁ φ b_hat (Gl⁻¹ *ᵥ u) (G⁻¹ *ᵥ u) =
      ((1 - Γ) * Gl⁻¹ + Γ * G⁻¹) *ᵥ u := by
    ext j; simp only [augmentedBeta_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
      Matrix.sub_apply, Matrix.mul_apply, Γ, Gl, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (M := ℝ) rfl fun x _ ↦ ?_; rw [Finset.sum_eq_single j]
    · simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]; ring
    · intro b _ hb; simp [hb.symm]
    · simp
  have hdiff : G⁻¹ - Gl⁻¹ = lam • (G⁻¹ * Gl⁻¹) := by
    calc G⁻¹ - Gl⁻¹ = G⁻¹ * (Gl * Gl⁻¹) - (G⁻¹ * G) * Gl⁻¹ := by rw [Matrix.mul_nonsing_inv _
          hGlam, Matrix.nonsing_inv_mul _ hG, Matrix.mul_one, Matrix.one_mul]
      _ = G⁻¹ * ((Gl - G) * Gl⁻¹) := by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      _ = lam • (G⁻¹ * Gl⁻¹) := by rw [show Gl - G = lam • (1 : Matrix J J ℝ) by dsimp [Gl]; abel,
          Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  refine ⟨h1, ?_⟩; rw [h1]; congr 1
  rw [show (1 - Γ) * Gl⁻¹ + Γ * G⁻¹ = Gl⁻¹ + Γ * (G⁻¹ - Gl⁻¹) by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; abel,
    hdiff, Matrix.add_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

private lemma mixedBiasEstimator_ols_aug_eq [Fintype J] [DecidableEq J] (α_hat β_hat : J → ℝ)
    (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) (linearFeatureMap φ α_hat) =
      outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ (augmentedBeta O Z s_ab m₁ φ
        (linearFeatureMap φ α_hat) β_hat (olsBetaHat O Z s_ab m₂ φ))) :=
  mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented O Z s_ab m₁ φ m₂ (linearFeatureMap φ
    α_hat) β_hat (olsBetaHat O Z s_ab m₂ φ) (olsBetaHat_satisfiesLinearOutcomeEq hG m₂ α_hat) hdenom

/-- Estimator identity for Ridge-regularized `ridgeBetaHat` connecting
`ridge_augmentedBeta_formula` directly to `mixedBiasEstimator = outcomeRegressionEstimator`. -/
theorem mixedBiasEstimator_ridge_eq_outcomeRegressionEstimator_augmented [Fintype J] [DecidableEq J]
    (α_hat : J → ℝ) (lam : ℝ) (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (hGlam : IsUnit (weightedFeatureGramMatrix O Z s_ab φ + lam • (1 : Matrix J J ℝ)).det)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    let G := weightedFeatureGramMatrix O Z s_ab φ; let Gl := G + lam • (1 : Matrix J J ℝ)
    let u : J → ℝ := fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))
    let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ (linearFeatureMap φ α_hat))
    let est := mixedBiasEstimator O Z s_ab m₁ m₂
      (linearFeatureMap φ (ridgeBetaHat O Z s_ab m₂ φ lam)) (linearFeatureMap φ α_hat)
    est = outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ (((1 - Γ) * Gl⁻¹ +
        Γ * G⁻¹) *ᵥ u)) ∧ est = outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ
        (((1 + lam • (Γ * G⁻¹)) * Gl⁻¹) *ᵥ u)) := by
  intro G Gl u Γ est; have hmain := mixedBiasEstimator_ols_aug_eq O Z s_ab m₁ m₂ φ α_hat
    (ridgeBetaHat O Z s_ab m₂ φ lam) hG hdenom
  obtain ⟨h1, h2⟩ := ridge_augmentedBeta_formula O Z s_ab m₁ φ (linearFeatureMap φ α_hat)
    G u lam hG hGlam
  dsimp only [est]; rw [ridgeBetaHat_def] at hmain ⊢; rw [olsBetaHat_def] at hmain
  exact ⟨by rw [hmain, ← h1], by rw [hmain, ← h2]⟩

/-- General normal-residual perturbation characterization for `augmentedBeta` (lines 405–412). -/
theorem augmentedBeta_eq_of_gram_mulVec_sub_eq [Fintype J] [DecidableEq J] (b_hat : 𝒵 → ℝ)
    (G : Matrix J J ℝ) (u r β_hat : J → ℝ) (hG : IsUnit G.det) (hr : G *ᵥ β_hat - u = r) :
    let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ b_hat)
    augmentedBeta O Z s_ab m₁ φ b_hat β_hat (G⁻¹ *ᵥ u) = β_hat - (Γ * G⁻¹) *ᵥ r ∧
      augmentedBeta O Z s_ab m₁ φ b_hat β_hat (G⁻¹ *ᵥ u) = G⁻¹ *ᵥ u + ((1 - Γ) * G⁻¹) *ᵥ r := by
  intro Γ; have hdiff : β_hat - G⁻¹ *ᵥ u = G⁻¹ *ᵥ r := by rw [← hr, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
  have haug_sub : augmentedBeta O Z s_ab m₁ φ b_hat β_hat (G⁻¹ *ᵥ u) = β_hat - Γ *ᵥ (β_hat -
      G⁻¹ *ᵥ u) := by ext j; simp only [augmentedBeta_apply, Pi.sub_apply, Γ,
    Matrix.mulVec_diagonal]; ring
  have haug_add : augmentedBeta O Z s_ab m₁ φ b_hat β_hat (G⁻¹ *ᵥ u) = G⁻¹ *ᵥ u + (1 - Γ) *ᵥ
      (β_hat - G⁻¹ *ᵥ u) := by ext j; simp only [augmentedBeta_apply, Pi.add_apply, Pi.sub_apply,
    Γ, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal]; ring
  rw [hdiff, Matrix.mulVec_mulVec] at haug_sub haug_add; exact ⟨haug_sub, haug_add⟩

/-- Estimator identity for any linear $\widehat{a}(Z) = \widehat{\beta}^\top \phi(Z)$ with
weighted Gram normal residual $r = \widehat{G}\widehat{\beta} - \mathbb{P}_n\{m_2(O, \phi)\}$. -/
theorem mixedBiasEstimator_eq_outcomeRegressionEstimator_of_gram_mulVec_sub_eq
    [Fintype J] [DecidableEq J] (α_hat β_hat r : J → ℝ)
    (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (hr : weightedFeatureGramMatrix O Z s_ab φ *ᵥ β_hat -
      (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) = r)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    let G := weightedFeatureGramMatrix O Z s_ab φ
    let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ (linearFeatureMap φ α_hat))
    let est := mixedBiasEstimator O Z s_ab m₁ m₂
      (linearFeatureMap φ β_hat) (linearFeatureMap φ α_hat)
    est = outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ
        (β_hat - (Γ * G⁻¹) *ᵥ r)) ∧ est = outcomeRegressionEstimator O Z s_ab m₁ m₂
        (linearFeatureMap φ (olsBetaHat O Z s_ab m₂ φ + ((1 - Γ) * G⁻¹) *ᵥ r)) := by
  intro G Γ est; have hmain := mixedBiasEstimator_ols_aug_eq O Z s_ab m₁ m₂ φ α_hat β_hat hG hdenom
  obtain ⟨h1, h2⟩ := augmentedBeta_eq_of_gram_mulVec_sub_eq O Z s_ab m₁ φ
    (linearFeatureMap φ α_hat) G (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k)))
    r β_hat hG hr
  dsimp only [est]; rw [olsBetaHat_def] at hmain ⊢
  exact ⟨by rw [hmain, ← h1], by rw [hmain, ← h2]⟩

/-- $\ell_1$ / Lasso subgradient characterization (lines 407–412). -/
theorem augmentedBeta_eq_of_lasso_subgradient [Fintype J] [DecidableEq J] (b_hat : 𝒵 → ℝ)
    (G : Matrix J J ℝ) (u β_hat s : J → ℝ) (lam : ℝ)
    (hG : IsUnit G.det) (hr : G *ᵥ β_hat - u = -(lam • s))
    (hs : ∀ j : J, |s j| ≤ 1 ∧ s j * β_hat j = |β_hat j|) :
    let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ b_hat)
    augmentedBeta O Z s_ab m₁ φ b_hat β_hat (G⁻¹ *ᵥ u) = β_hat + lam • ((Γ * G⁻¹) *ᵥ s) ∧
      augmentedBeta O Z s_ab m₁ φ b_hat β_hat (G⁻¹ *ᵥ u) =
        G⁻¹ *ᵥ u - lam • (((1 - Γ) * G⁻¹) *ᵥ s) ∧
      (∀ j : J, |(G *ᵥ β_hat - u) j| ≤ |lam|) ∧
      β_hat ⬝ᵥ (G *ᵥ β_hat - u) = -lam * ∑ j : J, |β_hat j| := by
  intro Γ; obtain ⟨h1, h2⟩ := augmentedBeta_eq_of_gram_mulVec_sub_eq O Z s_ab m₁ φ b_hat G u
    (-(lam • s)) β_hat hG hr
  rw [Matrix.mulVec_neg, Matrix.mulVec_smul, sub_neg_eq_add] at h1
  rw [Matrix.mulVec_neg, Matrix.mulVec_smul, ← sub_eq_add_neg] at h2
  refine ⟨h1, h2, fun j ↦ ?_, ?_⟩
  · rw [hr, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg lam) (hs j).1
  · rw [hr, dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_mul, dotProduct, show
      (∑ j : J, β_hat j * s j) = ∑ j : J, |β_hat j| from
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, (hs j).2]]

/-- $\ell_\infty$-bounded normal-residual characterization (lines 407–412). -/
theorem augmentedBeta_bound_of_linfty_residual [Fintype J] [DecidableEq J] (b_hat : 𝒵 → ℝ)
    (G : Matrix J J ℝ) (u β_hat : J → ℝ) (lam : ℝ)
    (hG : IsUnit G.det) (hr : ∀ j : J, |(G *ᵥ β_hat - u) j| ≤ lam) :
    let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ b_hat)
    (∀ j : J, |augmentedBeta O Z s_ab m₁ φ b_hat β_hat (G⁻¹ *ᵥ u) j - β_hat j| ≤
        lam * ∑ k : J, |(Γ * G⁻¹) j k|) ∧
      (∀ j : J, |augmentedBeta O Z s_ab m₁ φ b_hat β_hat (G⁻¹ *ᵥ u) j - (G⁻¹ *ᵥ u) j| ≤
        lam * ∑ k : J, |((1 - Γ) * G⁻¹) j k|) := by
  intro Γ; obtain ⟨h1, h2⟩ := augmentedBeta_eq_of_gram_mulVec_sub_eq O Z s_ab m₁ φ b_hat G u
    (G *ᵥ β_hat - u) β_hat hG rfl
  have hbound : ∀ (M : Matrix J J ℝ) (j : J), |(M *ᵥ (G *ᵥ β_hat - u)) j| ≤
      lam * ∑ k : J, |M j k| := fun M j ↦ by
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ k : J, M j k * (G *ᵥ β_hat - u) k|
        ≤ ∑ k : J, |M j k * (G *ᵥ β_hat - u) k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : J, |M j k| * lam := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr k) (abs_nonneg _)
      _ = lam * ∑ k : J, |M j k| := by rw [← Finset.sum_mul, mul_comm]
  exact ⟨fun j ↦ by have hj := congrFun h1 j; simp only [Pi.sub_apply] at hj; rw [hj,
    sub_sub_cancel_left, abs_neg]; exact hbound (Γ * G⁻¹) j, fun j ↦ by
    have hj := congrFun h2 j; simp only [Pi.add_apply] at hj; rw [hj, add_sub_cancel_left]
    exact hbound ((1 - Γ) * G⁻¹) j⟩

/-- Estimator identity and $\ell_\infty$ perturbation bound for $\ell_1$ / Lasso-regularized
linear outcome nuisance $\widehat{a}(Z) = \widehat{\beta}^\top \phi(Z)$. -/
theorem mixedBiasEstimator_lasso_eq_outcomeRegressionEstimator_augmented [Fintype J] [DecidableEq J]
    (α_hat β_hat s : J → ℝ) (lam : ℝ) (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (hr : weightedFeatureGramMatrix O Z s_ab φ *ᵥ β_hat -
      (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) = -(lam • s))
    (hs : ∀ j : J, |s j| ≤ 1 ∧ s j * β_hat j = |β_hat j|)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    let G := weightedFeatureGramMatrix O Z s_ab φ; let b_hat := linearFeatureMap φ α_hat
    let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ b_hat)
    let est := mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat
    est = outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ
        (β_hat + lam • ((Γ * G⁻¹) *ᵥ s))) ∧ est = outcomeRegressionEstimator O Z s_ab m₁ m₂
        (linearFeatureMap φ (olsBetaHat O Z s_ab m₂ φ - lam • (((1 - Γ) * G⁻¹) *ᵥ s))) ∧
      (∀ j : J, |augmentedBeta O Z s_ab m₁ φ b_hat β_hat (olsBetaHat O Z s_ab m₂ φ) j -
        β_hat j| ≤ |lam| * ∑ k : J, |(Γ * G⁻¹) j k|) := by
  intro G b_hat Γ est; have hmain := mixedBiasEstimator_ols_aug_eq O Z s_ab m₁ m₂ φ α_hat β_hat hG
    hdenom
  obtain ⟨h1, h2, hres, _⟩ := augmentedBeta_eq_of_lasso_subgradient O Z s_ab m₁ φ b_hat G
    (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) β_hat s lam hG hr hs
  obtain ⟨hbd, _⟩ := augmentedBeta_bound_of_linfty_residual O Z s_ab m₁ φ b_hat G
    (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) β_hat |lam| hG hres
  dsimp only [est]; rw [olsBetaHat_def] at hmain ⊢
  exact ⟨by rw [hmain, ← h1], by rw [hmain, ← h2], hbd⟩

/-- Estimator identity and coordinatewise perturbation bounds for $\ell_\infty$-bounded weighted
Gram normal residuals. -/
theorem mixedBiasEstimator_linfty_eq_outcomeRegressionEstimator_augmented [Fintype J]
    [DecidableEq J] (α_hat β_hat : J → ℝ) (lam : ℝ)
    (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (hr : ∀ j : J, |(weightedFeatureGramMatrix O Z s_ab φ *ᵥ β_hat -
      (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k)))) j| ≤ lam)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    let G := weightedFeatureGramMatrix O Z s_ab φ; let b_hat := linearFeatureMap φ α_hat
    let Γ := Matrix.diagonal (imbalanceRatio O Z s_ab m₁ φ b_hat)
    let β_aug := augmentedBeta O Z s_ab m₁ φ b_hat β_hat (olsBetaHat O Z s_ab m₂ φ)
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat = outcomeRegressionEstimator
        O Z s_ab m₁ m₂ (augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat
        (olsBetaHat O Z s_ab m₂ φ)) ∧
      (∀ j : J, |β_aug j - β_hat j| ≤ lam * ∑ k : J, |(Γ * G⁻¹) j k|) ∧
      (∀ j : J, |β_aug j - olsBetaHat O Z s_ab m₂ φ j| ≤ lam * ∑ k : J, |((1 - Γ) * G⁻¹) j k|) := by
  intro G b_hat Γ β_aug; have hmain := mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented O
    Z s_ab m₁ φ m₂ b_hat β_hat (olsBetaHat O Z s_ab m₂ φ) (olsBetaHat_satisfiesLinearOutcomeEq hG
    m₂ α_hat) hdenom
  obtain ⟨hbd₁, hbd₂⟩ := augmentedBeta_bound_of_linfty_residual O Z s_ab m₁ φ b_hat G
    (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) β_hat lam hG hr
  exact ⟨hmain, hbd₁, hbd₂⟩

end

section
variable (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
  (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (ψ : 𝒵 → K → ℝ) (a_hat : 𝒵 → ℝ)

/-- Dual coordinate-wise empirical imbalance ratio $\delta_k$ (lines 401–405). -/
@[expose] noncomputable def dualImbalanceRatio (k : K) : ℝ :=
  imbalanceRatio O Z s_ab m₂ ψ a_hat k

/-- Definitional equality for `dualImbalanceRatio`. -/
lemma dualImbalanceRatio_def (k : K) : dualImbalanceRatio O Z s_ab m₂ ψ a_hat k =
    MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * a_hat (Z o) * ψ (Z o) k) /
      MeasureTheory.empiricalMean O (m₂ (fun z ↦ ψ z k)) := rfl

/-- Coordinate evaluation of `dualImbalanceRatio`. -/
@[simp, grind =] theorem dualImbalanceRatio_apply (k : K) :
    dualImbalanceRatio O Z s_ab m₂ ψ a_hat k = MeasureTheory.empiricalMean O (fun o ↦
      -s_ab o * a_hat (Z o) * ψ (Z o) k) / MeasureTheory.empiricalMean O (m₂ (fun z ↦ ψ z k)) := rfl

/-- Dual augmented coefficient vector $\widetilde{\alpha}_{aug, k}$. -/
@[expose] noncomputable def augmentedAlpha (α_hat α_tilde : K → ℝ) (k : K) : ℝ :=
  augmentedBeta O Z s_ab m₂ ψ a_hat α_hat α_tilde k

/-- Definitional equality for `augmentedAlpha`. -/
lemma augmentedAlpha_def (α_hat α_tilde : K → ℝ) (k : K) : augmentedAlpha O Z s_ab m₂ ψ a_hat α_hat
    α_tilde k = (1 - dualImbalanceRatio O Z s_ab m₂ ψ a_hat k) * α_hat k + dualImbalanceRatio O Z
    s_ab m₂ ψ a_hat k * α_tilde k := rfl

/-- Coordinate evaluation of `augmentedAlpha`. -/
@[simp, grind =] theorem augmentedAlpha_apply (α_hat α_tilde : K → ℝ) (k : K) : augmentedAlpha O Z
    s_ab m₂ ψ a_hat α_hat α_tilde k = (1 - dualImbalanceRatio O Z s_ab m₂ ψ a_hat k) * α_hat k +
    dualImbalanceRatio O Z s_ab m₂ ψ a_hat k * α_tilde k := rfl

/-- Dual augmented IPW nuisance estimator $\widetilde{b}_{aug}(z)$ (lines 401–405). -/
@[expose] noncomputable def augmentedIpwEst [Fintype K] (α_hat α_tilde : K → ℝ) : 𝒵 → ℝ :=
  linearFeatureMap ψ (augmentedAlpha O Z s_ab m₂ ψ a_hat α_hat α_tilde)

/-- Definitional equality for `augmentedIpwEst`. -/
lemma augmentedIpwEst_def [Fintype K] (α_hat α_tilde : K → ℝ) : augmentedIpwEst O Z s_ab m₂ ψ a_hat
    α_hat α_tilde = linearFeatureMap ψ (augmentedAlpha O Z s_ab m₂ ψ a_hat α_hat α_tilde) := rfl

/-- Pointwise evaluation of `augmentedIpwEst`. -/
@[simp, grind =] theorem augmentedIpwEst_apply [Fintype K] (α_hat α_tilde : K → ℝ) (z : 𝒵) :
    augmentedIpwEst O Z s_ab m₂ ψ a_hat α_hat α_tilde z = ∑ k : K, augmentedAlpha O Z s_ab m₂ ψ
      a_hat α_hat α_tilde k * ψ z k := rfl

/-- Symmetric IPW dual of Proposition 1 (lines 401–405):
$\widehat{\chi}_{\widehat{a},\widehat{b}} = \widehat{\chi}_{0, \widetilde{b}_{aug}}$. -/
theorem mixedBiasEstimator_eq_ipwTypeEstimator_augmented [Fintype K]
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (α_hat α_tilde : K → ℝ)
    (hα_tilde : SatisfiesDualLinearIpwEq O Z s_ab m₁ ψ a_hat α_tilde)
    (hdenom : ∀ k : K, MeasureTheory.empiricalMean O (m₂ (fun z ↦ ψ z k)) ≠ 0) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a_hat (linearFeatureMap ψ α_hat) = ipwTypeEstimator O Z
      s_ab m₁ m₂ (augmentedIpwEst O Z s_ab m₂ ψ a_hat α_hat α_tilde) := by
  rw [mixedBiasEstimator_symm, ipwTypeEstimator_eq_empiricalMean,
    ← outcomeRegressionEstimator_eq_empiricalMean (s_ab := s_ab) (m₂ := m₁)]
  exact mixedBiasEstimator_eq_outcomeRegressionEstimator_augmented O Z s_ab m₂ ψ m₁ a_hat α_hat
    α_tilde hα_tilde hdenom

end

end SpecializationsAndDual

/-! ### 4. Perfectly balanced estimators and unification with Section 3 -/

section PerfectBalance

variable (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
  (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ)

/-- Perfectly balanced nuisance estimator $\widehat{b}$ relative to $\varphi$ (lines 418–422). -/
@[expose] def IsPerfectlyBalanced (b_hat : 𝒵 → ℝ) : Prop :=
  ∀ j : J, imbalanceRatio O Z s_ab m₁ φ b_hat j = 1

/-- Definitional equality for `IsPerfectlyBalanced`. -/
lemma isPerfectlyBalanced_def (b_hat : 𝒵 → ℝ) : IsPerfectlyBalanced O Z s_ab m₁ φ b_hat =
    (∀ j : J, imbalanceRatio O Z s_ab m₁ φ b_hat j = 1) := rfl

/-- Unfolding equivalence for `IsPerfectlyBalanced`. -/
@[simp, grind =] theorem isPerfectlyBalanced_iff (b_hat : 𝒵 → ℝ) : IsPerfectlyBalanced O Z
    s_ab m₁ φ b_hat ↔ ∀ j : J, imbalanceRatio O Z s_ab m₁ φ b_hat j = 1 := Iff.rfl

/-- Under nonzero denominators $\mathbb{P}_n\{m_1(O, \varphi_j)\} \neq 0$, perfect balance holds
iff $\mathbb{P}_n\{-s_{ab}\widehat{b}(Z)\varphi_j(Z)\} = \mathbb{P}_n\{m_1(O, \varphi_j)\}$. -/
theorem isPerfectlyBalanced_iff_of_denom_ne_zero (b_hat : 𝒵 → ℝ)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    IsPerfectlyBalanced O Z s_ab m₁ φ b_hat ↔ ∀ j : J, MeasureTheory.empiricalMean O (fun o ↦
      -s_ab o * b_hat (Z o) * φ (Z o) j) = MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) :=
  forall_congr' fun j ↦ by rw [imbalanceRatio_apply, div_eq_one_iff_eq (hdenom j)]

/-- When $\widehat{b}$ is perfectly balanced, $\widetilde{\beta}_{aug} = \widetilde{\beta}$
independently of $\widehat{\beta}$ (line 422). -/
theorem augmentedBeta_eq_of_isPerfectlyBalanced (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ)
    (hbal : IsPerfectlyBalanced O Z s_ab m₁ φ b_hat) : augmentedBeta O Z s_ab m₁ φ b_hat β_hat
      β_tilde = β_tilde := by ext j; rw [augmentedBeta_apply, hbal j]; ring

/-- When $\widehat{b}$ is perfectly balanced, $\widetilde{a}_{aug} = \widetilde{a}$ (line 422). -/
theorem augmentedOutcomeEst_eq_of_isPerfectlyBalanced [Fintype J] (b_hat : 𝒵 → ℝ)
    (β_hat β_tilde : J → ℝ) (hbal : IsPerfectlyBalanced O Z s_ab m₁ φ b_hat) :
    augmentedOutcomeEst O Z s_ab m₁ φ b_hat β_hat β_tilde = linearFeatureMap φ β_tilde := by
  rw [augmentedOutcomeEst_def, augmentedBeta_eq_of_isPerfectlyBalanced O Z s_ab m₁ φ b_hat β_hat
    β_tilde hbal]

/-- Perfectly balanced estimators $\widehat{b}$ satisfy `SatisfiesIpwCollapseEq` (`\eqref{l2}`)
for every linear $\widehat{a}(Z) = \widehat{\beta}^\top \phi(Z)$ (lines 423–427). -/
theorem ipwCollapseEq_of_isPerfectlyBalanced [Fintype J] (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ))
    (b_hat : 𝒵 → ℝ) (β_hat : J → ℝ) (hbal : IsPerfectlyBalanced O Z s_ab m₁ φ b_hat)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0) :
    SatisfiesIpwCollapseEq O Z s_ab m₁ (linearFeatureMap φ β_hat) b_hat ∧ mixedBiasEstimator O Z
        s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat = ipwTypeEstimator O Z s_ab m₁ m₂ b_hat := by
  have heq : SatisfiesIpwCollapseEq O Z s_ab m₁ (linearFeatureMap φ β_hat) b_hat := by
    rw [satisfiesIpwCollapseEq_iff_add, empiricalMean_map_linearFeatureMap,
      empiricalMean_sab_linearFeatureMap, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hbal_j := (isPerfectlyBalanced_iff_of_denom_ne_zero O Z s_ab m₁ φ b_hat hdenom).mp hbal j
    rw [mul_comm _ (β_hat j), ← mul_neg, ← mul_add, neg_add_eq_sub, sub_eq_zero.mpr hbal_j.symm,
      mul_zero]
  exact ⟨heq, mixedBiasEstimator_eq_ipwTypeEstimator_of_eq heq⟩

/-- Invariance of the one-step estimator across all linear outcome nuisances
$\widehat{a}(Z) = \beta^\top \phi(Z)$ when $\widehat{b}$ is perfectly balanced (lines 425–427). -/
theorem mixedBiasEstimator_eq_const_of_isPerfectlyBalanced [Fintype J]
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b_hat : 𝒵 → ℝ) (hbal : IsPerfectlyBalanced O Z s_ab m₁ φ
      b_hat) (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0)
    (β₁ β₂ : J → ℝ) : mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β₁) b_hat =
      mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β₂) b_hat := by
  rw [(ipwCollapseEq_of_isPerfectlyBalanced O Z s_ab m₁ φ m₂ b_hat β₁ hbal hdenom).2,
    (ipwCollapseEq_of_isPerfectlyBalanced O Z s_ab m₁ φ m₂ b_hat β₂ hbal hdenom).2]

/-- Triple algebraic identity for perfectly balanced estimators (lines 427–432), deduced directly
via Section 3's `mixedBiasEstimator_eq_outcomeRegressionEstimator_and_ipwTypeEstimator`. -/
theorem triple_estimator_identity_of_isPerfectlyBalanced [Fintype J]
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b_hat : 𝒵 → ℝ) (β_hat β_tilde : J → ℝ)
    (hbal : IsPerfectlyBalanced O Z s_ab m₁ φ b_hat)
    (hdenom : ∀ j : J, MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z j)) ≠ 0)
    (hβ_tilde : SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β_tilde) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat =
        ipwTypeEstimator O Z s_ab m₁ m₂ b_hat ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_hat) b_hat =
        outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_tilde) ∧
      ipwTypeEstimator O Z s_ab m₁ m₂ b_hat =
        outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β_tilde) := by
  have htilde := mixedBiasEstimator_eq_outcomeRegressionEstimator_and_ipwTypeEstimator
    (linearFeatureMap_satisfiesOutcomeRegCollapseEq_of_satisfiesLinearOutcomeEq hβ_tilde)
    (ipwCollapseEq_of_isPerfectlyBalanced O Z s_ab m₁ φ m₂ b_hat β_tilde hbal hdenom).1
  have hhat := (ipwCollapseEq_of_isPerfectlyBalanced O Z s_ab m₁ φ m₂ b_hat β_hat hbal hdenom).2
  exact ⟨hhat, hhat.trans htilde.2.2.symm, htilde.2.2.symm⟩

end PerfectBalance

end Papers.arxiv_2509_22452
