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
public import Papers.arxiv_2509_22452.RobinsIdentities

/-!
# OLS-Type Nuisance Estimators, Three-Way Collapse, and Multivariate OLS Bridge

This module formalizes under standard Lean axioms the second half of Section 3 of Rotnitzky,
Smucler, and Robins (`arXiv:2509.22452`), introducing the
weighted empirical feature Gram matrix $\widehat{G} := \mathbb{P}_n\{-s_{ab}(O)\phi(Z)\phi(Z)^T\}$,
nuisance estimators $(\widehat{a}_{OLS}, \widehat{b}_{OLS})$, one-sided and simultaneous three-way
estimator collapse identities, and the exact bridge to standard multivariate ordinary least squares
`ProbabilityTheory.multipleOlsEstimate`.

## Main declarations

- `Papers.arxiv_2509_22452.weightedFeatureGramMatrix`,
  `Papers.arxiv_2509_22452.weightedFeatureGramMatrix_isSymm`,
  `Papers.arxiv_2509_22452.weightedFeatureGramMatrix_transpose`,
  `Papers.arxiv_2509_22452.satisfiesLinearOutcomeEq_linearFeatureMap_iff_dotProduct`,
  `Papers.arxiv_2509_22452.satisfiesLinearOutcomeEq_linearFeatureMap_of_mulVec_eq`,
  `Papers.arxiv_2509_22452.satisfiesDualLinearIpwEq_linearFeatureMap_iff_dotProduct`,
  `Papers.arxiv_2509_22452.satisfiesDualLinearIpwEq_linearFeatureMap_of_mulVec_eq`:
  matrix-vector normal equations for linear nuisance estimators in a finite feature vector `φ`.
- `Papers.arxiv_2509_22452.olsBetaHat`, `Papers.arxiv_2509_22452.olsAHat`,
  `Papers.arxiv_2509_22452.olsAlphaHat`, `Papers.arxiv_2509_22452.olsBHat`,
  `Papers.arxiv_2509_22452.weightedFeatureGramMatrix_mulVec_olsBetaHat`,
  `Papers.arxiv_2509_22452.weightedFeatureGramMatrix_mulVec_olsAlphaHat`,
  `Papers.arxiv_2509_22452.olsBetaHat_satisfiesLinearOutcomeEq`,
  `Papers.arxiv_2509_22452.olsAHat_satisfiesOutcomeRegCollapseEq`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_olsAHat_eq_outcomeRegressionEstimator`,
  `Papers.arxiv_2509_22452.olsAlphaHat_satisfiesDualLinearIpwEq`,
  `Papers.arxiv_2509_22452.olsBHat_satisfiesIpwCollapseEq`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_olsBHat_eq_ipwTypeEstimator`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_olsAHat_olsBHat_eq`:
  closed-form OLS-type nuisance estimators, one-sided collapse identities against arbitrary linear
  complementary nuisance estimators, and simultaneous three-way equality
  $\widehat{\chi}_{\widehat{a}_{OLS}, \widehat{b}_{OLS}} = \widehat{\chi}_{\widehat{a}_{OLS}, 0}
  = \widehat{\chi}_{0, \widehat{b}_{OLS}}$ under invertible Gram determinant.
- `Papers.arxiv_2509_22452.weightedFeatureGramMatrix_neg_one_eq_smul_gramMatrix`,
  `Papers.arxiv_2509_22452.empiricalMean_m₂_eq_smul_transpose_mulVec`,
  `Papers.arxiv_2509_22452.isUnit_det_gramMatrix_iff_isUnit_det_weightedFeatureGramMatrix`,
  `Papers.arxiv_2509_22452.olsBetaHat_eq_multipleOlsEstimate`: exact reduction of `olsBetaHat`
  to standard multivariate ordinary least squares `ProbabilityTheory.multipleOlsEstimate` when
  $s_{ab} \equiv -1$ and $m_2(O, b) = Y b(Z)$.

## Source correspondence

Source: `augmented_note_v6.tex`, Section 3 (`\label{sec:robins}`,
lines 287–305).

- Lines 287–305 (`β̂_OLS`, `α̂_OLS`, and three-way OLS collapse): `weightedFeatureGramMatrix`,
  `weightedFeatureGramMatrix_isSymm`, `weightedFeatureGramMatrix_transpose`,
  `satisfiesLinearOutcomeEq_linearFeatureMap_iff_dotProduct`,
  `satisfiesLinearOutcomeEq_linearFeatureMap_of_mulVec_eq`,
  `satisfiesDualLinearIpwEq_linearFeatureMap_iff_dotProduct`,
  `satisfiesDualLinearIpwEq_linearFeatureMap_of_mulVec_eq`, `olsBetaHat`, `olsAHat`,
  `olsAlphaHat`, `olsBHat`, `weightedFeatureGramMatrix_mulVec_olsBetaHat`,
  `weightedFeatureGramMatrix_mulVec_olsAlphaHat`, `olsBetaHat_satisfiesLinearOutcomeEq`,
  `olsAHat_satisfiesOutcomeRegCollapseEq`,
  `mixedBiasEstimator_olsAHat_eq_outcomeRegressionEstimator`,
  `olsAlphaHat_satisfiesDualLinearIpwEq`, `olsBHat_satisfiesIpwCollapseEq`,
  `mixedBiasEstimator_olsBHat_eq_ipwTypeEstimator`, `mixedBiasEstimator_olsAHat_olsBHat_eq`.
- Lines 293–297 (reduction to standard OLS):
  `weightedFeatureGramMatrix_neg_one_eq_smul_gramMatrix`,
  `empiricalMean_m₂_eq_smul_transpose_mulVec`,
  `isUnit_det_gramMatrix_iff_isUnit_det_weightedFeatureGramMatrix`,
  `olsBetaHat_eq_multipleOlsEstimate`.

Source statement notes: None in the OLS formulas of Section 3 (lines 287–305).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2509_22452

/-! ### 1. Weighted empirical Gram matrix and OLS-type estimators -/

section OlsTypeEstimators

variable {𝒪 𝒵 J : Type*} {n : ℕ}

/-- The weighted empirical feature Gram matrix
$\widehat{G} := \mathbb{P}_n\{-s_{ab}(O)\phi(Z)\phi(Z)^T\} \in \mathbb{R}^{J \times J}$. -/
@[expose] noncomputable def weightedFeatureGramMatrix (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (φ : 𝒵 → J → ℝ) : Matrix J J ℝ :=
  Matrix.of fun k j ↦ MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * φ (Z o) k * φ (Z o) j)

/-- Definitional equality for `weightedFeatureGramMatrix`. -/
lemma weightedFeatureGramMatrix_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ) (φ : 𝒵 → J → ℝ) :
    weightedFeatureGramMatrix O Z s_ab φ =
      Matrix.of fun k j ↦
        MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * φ (Z o) k * φ (Z o) j) := rfl

/-- Entrywise evaluation of `weightedFeatureGramMatrix`. -/
@[simp, grind =]
theorem weightedFeatureGramMatrix_apply (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (φ : 𝒵 → J → ℝ) (k j : J) :
    weightedFeatureGramMatrix O Z s_ab φ k j =
      MeasureTheory.empiricalMean O (fun o ↦ -s_ab o * φ (Z o) k * φ (Z o) j) := rfl

/-- Symmetry of the weighted empirical feature Gram matrix. -/
theorem weightedFeatureGramMatrix_isSymm (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (φ : 𝒵 → J → ℝ) :
    (weightedFeatureGramMatrix O Z s_ab φ).IsSymm := by
  ext k j
  simp only [Matrix.transpose_apply, weightedFeatureGramMatrix_apply]
  congr 1
  ext o
  ring

/-- Transpose identity for `weightedFeatureGramMatrix`. -/
@[simp, grind =]
theorem weightedFeatureGramMatrix_transpose (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (φ : 𝒵 → J → ℝ) :
    (weightedFeatureGramMatrix O Z s_ab φ)ᵀ = weightedFeatureGramMatrix O Z s_ab φ :=
  weightedFeatureGramMatrix_isSymm O Z s_ab φ

variable [Fintype J]

/-- Matrix-vector `dotProduct` formulation of `SatisfiesLinearOutcomeEq` for linear nuisances. -/
theorem satisfiesLinearOutcomeEq_linearFeatureMap_iff_dotProduct (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (α β : J → ℝ) :
    SatisfiesLinearOutcomeEq O Z s_ab m₂ φ (linearFeatureMap φ α) β ↔
      α ⬝ᵥ ((fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) -
        weightedFeatureGramMatrix O Z s_ab φ *ᵥ β) = 0 := by
  rw [satisfiesLinearOutcomeEq_linearFeatureMap_iff]
  refine iff_of_eq (congrArg (· = (0 : ℝ)) ?_)
  simp only [dotProduct, Pi.sub_apply, Matrix.mulVec, weightedFeatureGramMatrix_apply,
    MeasureTheory.empiricalMean_def, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine congrArg (α k * ·) ?_
  have hneg : ∀ j : J,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, s_ab (O i) * φ (Z (O i)) k * φ (Z (O i)) j) * β j =
        -(((n : ℝ)⁻¹ * ∑ i : Fin n, -s_ab (O i) * φ (Z (O i)) k * φ (Z (O i)) j) * β j) := by
    intro j
    have hsum : (∑ i : Fin n, -s_ab (O i) * φ (Z (O i)) k * φ (Z (O i)) j) =
        -(∑ i : Fin n, s_ab (O i) * φ (Z (O i)) k * φ (Z (O i)) j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring
  simp_rw [hneg, Finset.sum_neg_distrib]
  ring

/-- Any solution $\beta$ to the linear normal equation
`weightedFeatureGramMatrix O Z s_ab φ *ᵥ β = fun k ↦ empiricalMean O (m₂ (fun z ↦ φ z k))`
satisfies `\eqref{main-alpha-eq}` for every linear $\widehat{b}(Z) = \alpha^T \phi(Z)$. -/
theorem satisfiesLinearOutcomeEq_linearFeatureMap_of_mulVec_eq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵}
    {s_ab : 𝒪 → ℝ} {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {φ : 𝒵 → J → ℝ} {β : J → ℝ}
    (hβ : weightedFeatureGramMatrix O Z s_ab φ *ᵥ β =
      fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) (α : J → ℝ) :
    SatisfiesLinearOutcomeEq O Z s_ab m₂ φ (linearFeatureMap φ α) β := by
  rw [satisfiesLinearOutcomeEq_linearFeatureMap_iff_dotProduct, hβ, sub_self, dotProduct_zero]

/-- Matrix-vector `dotProduct` formulation of `SatisfiesDualLinearIpwEq` for linear nuisances. -/
theorem satisfiesDualLinearIpwEq_linearFeatureMap_iff_dotProduct (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (β α : J → ℝ) :
    SatisfiesDualLinearIpwEq O Z s_ab m₁ φ (linearFeatureMap φ β) α ↔
      β ⬝ᵥ ((fun k ↦ MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z k))) -
        weightedFeatureGramMatrix O Z s_ab φ *ᵥ α) = 0 :=
  satisfiesLinearOutcomeEq_linearFeatureMap_iff_dotProduct O Z s_ab m₁ φ β α

/-- Any solution $\alpha$ to the dual linear normal equation
`weightedFeatureGramMatrix O Z s_ab φ *ᵥ α = fun k ↦ empiricalMean O (m₁ (fun z ↦ φ z k))`
satisfies `SatisfiesDualLinearIpwEq` for every linear $\widehat{a}(Z) = \beta^T \phi(Z)$. -/
theorem satisfiesDualLinearIpwEq_linearFeatureMap_of_mulVec_eq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵}
    {s_ab : 𝒪 → ℝ} {m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {φ : 𝒵 → J → ℝ} {α : J → ℝ}
    (hα : weightedFeatureGramMatrix O Z s_ab φ *ᵥ α =
      fun k ↦ MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z k))) (β : J → ℝ) :
    SatisfiesDualLinearIpwEq O Z s_ab m₁ φ (linearFeatureMap φ β) α := by
  rw [satisfiesDualLinearIpwEq_linearFeatureMap_iff_dotProduct, hα, sub_self, dotProduct_zero]

section OlsDefinitions

variable [DecidableEq J]

/-- OLS-type parameter estimator
$\widehat{\beta}_{OLS} := \mathbb{P}_n\{-s_{ab}(O)\phi(Z)\phi(Z)^T\}^{-1}
\mathbb{P}_n\{m_2(O, \phi)\}$ (Section 3, line 289). -/
@[expose] noncomputable def olsBetaHat (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) : J → ℝ :=
  (weightedFeatureGramMatrix O Z s_ab φ)⁻¹ *ᵥ
    fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))

/-- Definitional equality for `olsBetaHat`. -/
lemma olsBetaHat_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) :
    olsBetaHat O Z s_ab m₂ φ =
      (weightedFeatureGramMatrix O Z s_ab φ)⁻¹ *ᵥ
        fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k)) := rfl

/-- Coordinate evaluation of `olsBetaHat`. -/
@[simp, grind =]
theorem olsBetaHat_apply (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (j : J) :
    olsBetaHat O Z s_ab m₂ φ j =
      ((weightedFeatureGramMatrix O Z s_ab φ)⁻¹ *ᵥ
        fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) j := rfl

/-- OLS-type nuisance estimator $\widehat{a}_{OLS}(Z) := \widehat{\beta}_{OLS}^T \phi(Z)$
(Section 3, line 298). -/
@[expose] noncomputable def olsAHat (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) : 𝒵 → ℝ :=
  linearFeatureMap φ (olsBetaHat O Z s_ab m₂ φ)

/-- Definitional equality for `olsAHat`. -/
lemma olsAHat_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) :
    olsAHat O Z s_ab m₂ φ = linearFeatureMap φ (olsBetaHat O Z s_ab m₂ φ) := rfl

/-- Pointwise evaluation of `olsAHat`. -/
@[simp, grind =]
theorem olsAHat_apply (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (z : 𝒵) :
    olsAHat O Z s_ab m₂ φ z = linearFeatureMap φ (olsBetaHat O Z s_ab m₂ φ) z := rfl

/-- Dual OLS-type parameter estimator
$\widehat{\alpha}_{OLS} := \mathbb{P}_n\{-s_{ab}(O)\phi(Z)\phi(Z)^T\}^{-1}
\mathbb{P}_n\{m_1(O, \phi)\}$ (Section 3, lines 300–302). -/
@[expose] noncomputable def olsAlphaHat (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) : J → ℝ :=
  (weightedFeatureGramMatrix O Z s_ab φ)⁻¹ *ᵥ
    fun k ↦ MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z k))

/-- Definitional equality for `olsAlphaHat`. -/
lemma olsAlphaHat_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) :
    olsAlphaHat O Z s_ab m₁ φ =
      (weightedFeatureGramMatrix O Z s_ab φ)⁻¹ *ᵥ
        fun k ↦ MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z k)) := rfl

/-- Coordinate evaluation of `olsAlphaHat`. -/
@[simp, grind =]
theorem olsAlphaHat_apply (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (j : J) :
    olsAlphaHat O Z s_ab m₁ φ j =
      ((weightedFeatureGramMatrix O Z s_ab φ)⁻¹ *ᵥ
        fun k ↦ MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z k))) j := rfl

/-- Dual OLS-type nuisance estimator $\widehat{b}_{OLS}(Z) := \widehat{\alpha}_{OLS}^T \phi(Z)$
(Section 3, lines 304–305). -/
@[expose] noncomputable def olsBHat (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) : 𝒵 → ℝ :=
  linearFeatureMap φ (olsAlphaHat O Z s_ab m₁ φ)

/-- Definitional equality for `olsBHat`. -/
lemma olsBHat_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) :
    olsBHat O Z s_ab m₁ φ = linearFeatureMap φ (olsAlphaHat O Z s_ab m₁ φ) := rfl

/-- Pointwise evaluation of `olsBHat`. -/
@[simp, grind =]
theorem olsBHat_apply (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (z : 𝒵) :
    olsBHat O Z s_ab m₁ φ z = linearFeatureMap φ (olsAlphaHat O Z s_ab m₁ φ) z := rfl

/-- When `weightedFeatureGramMatrix O Z s_ab φ` has invertible determinant, `olsBetaHat` solves
the weighted linear system $\widehat{G} \widehat{\beta}_{OLS} = \mathbb{P}_n\{m_2(O, \phi)\}$. -/
theorem weightedFeatureGramMatrix_mulVec_olsBetaHat {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) :
    weightedFeatureGramMatrix O Z s_ab φ *ᵥ olsBetaHat O Z s_ab m₂ φ =
      fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k)) := by
  rw [olsBetaHat_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- When `weightedFeatureGramMatrix O Z s_ab φ` has invertible determinant, `olsAlphaHat`
solves the dual weighted linear system
$\widehat{G} \widehat{\alpha}_{OLS} = \mathbb{P}_n\{m_1(O, \phi)\}$. -/
theorem weightedFeatureGramMatrix_mulVec_olsAlphaHat {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) :
    weightedFeatureGramMatrix O Z s_ab φ *ᵥ olsAlphaHat O Z s_ab m₁ φ =
      fun k ↦ MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z k)) := by
  rw [olsAlphaHat_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec]

/-- Under invertible Gram determinant, `olsBetaHat` satisfies `\eqref{main-alpha-eq}` for every
linear $\widehat{b}(Z) = \alpha^T \phi(Z)$ (Section 3, lines 287–293). -/
theorem olsBetaHat_satisfiesLinearOutcomeEq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (α : J → ℝ) :
    SatisfiesLinearOutcomeEq O Z s_ab m₂ φ (linearFeatureMap φ α)
      (olsBetaHat O Z s_ab m₂ φ) :=
  satisfiesLinearOutcomeEq_linearFeatureMap_of_mulVec_eq
    (weightedFeatureGramMatrix_mulVec_olsBetaHat hG m₂) α

/-- Under invertible Gram determinant, `olsAHat` satisfies `\eqref{l1}` against any linear
$\widehat{b}(Z) = \alpha^T \phi(Z)$. -/
theorem olsAHat_satisfiesOutcomeRegCollapseEq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (α : J → ℝ) :
    SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ (olsAHat O Z s_ab m₂ φ) (linearFeatureMap φ α) :=
  linearFeatureMap_satisfiesOutcomeRegCollapseEq_of_satisfiesLinearOutcomeEq
    (olsBetaHat_satisfiesLinearOutcomeEq hG m₂ α)

/-- One-sided outcome-regression collapse for `olsAHat` (Section 3, lines 297–299): for any
linear $\widehat{b}(Z) = \alpha^T \phi(Z)$,
$\widehat{\chi}_{\widehat{a}_{OLS}, \widehat{b}} = \widehat{\chi}_{\widehat{a}_{OLS}, 0}$. -/
theorem mixedBiasEstimator_olsAHat_eq_outcomeRegressionEstimator {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵}
    {s_ab : 𝒪 → ℝ} {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (α : J → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (olsAHat O Z s_ab m₂ φ) (linearFeatureMap φ α) =
      outcomeRegressionEstimator O Z s_ab m₁ m₂ (olsAHat O Z s_ab m₂ φ) :=
  mixedBiasEstimator_eq_outcomeRegressionEstimator_of_eq
    (olsAHat_satisfiesOutcomeRegCollapseEq hG m₂ α)

/-- Under invertible Gram determinant, `olsAlphaHat` satisfies `SatisfiesDualLinearIpwEq` for
every linear $\widehat{a}(Z) = \beta^T \phi(Z)$. -/
theorem olsAlphaHat_satisfiesDualLinearIpwEq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (β : J → ℝ) :
    SatisfiesDualLinearIpwEq O Z s_ab m₁ φ (linearFeatureMap φ β)
      (olsAlphaHat O Z s_ab m₁ φ) :=
  satisfiesDualLinearIpwEq_linearFeatureMap_of_mulVec_eq
    (weightedFeatureGramMatrix_mulVec_olsAlphaHat hG m₁) β

/-- Under invertible Gram determinant, `olsBHat` satisfies `\eqref{l2}` against any linear
$\widehat{a}(Z) = \beta^T \phi(Z)$. -/
theorem olsBHat_satisfiesIpwCollapseEq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (β : J → ℝ) :
    SatisfiesIpwCollapseEq O Z s_ab m₁ (linearFeatureMap φ β) (olsBHat O Z s_ab m₁ φ) :=
  olsAlphaHat_satisfiesDualLinearIpwEq hG m₁ β

/-- One-sided IPW-type collapse for `olsBHat`: for any linear $\widehat{a}(Z) = \beta^T \phi(Z)$,
$\widehat{\chi}_{\widehat{a}, \widehat{b}_{OLS}} = \widehat{\chi}_{0, \widehat{b}_{OLS}}$. -/
theorem mixedBiasEstimator_olsBHat_eq_ipwTypeEstimator {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵}
    {s_ab : 𝒪 → ℝ} {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (β : J → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β) (olsBHat O Z s_ab m₁ φ) =
      ipwTypeEstimator O Z s_ab m₁ m₂ (olsBHat O Z s_ab m₁ φ) :=
  mixedBiasEstimator_eq_ipwTypeEstimator_of_eq (olsBHat_satisfiesIpwCollapseEq hG m₁ β)

/-- Simultaneous OLS three-way identity (Section 3, lines 302–305): when
`weightedFeatureGramMatrix O Z s_ab φ` has invertible determinant, using both
$\widehat{a}_{OLS}$ and $\widehat{b}_{OLS}$ yields
$\widehat{\chi}_{\widehat{a}_{OLS}, \widehat{b}_{OLS}} = \widehat{\chi}_{\widehat{a}_{OLS}, 0}
= \widehat{\chi}_{0, \widehat{b}_{OLS}}$. -/
theorem mixedBiasEstimator_olsAHat_olsBHat_eq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {φ : 𝒵 → J → ℝ} (hG : IsUnit (weightedFeatureGramMatrix O Z s_ab φ).det)
    (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (olsAHat O Z s_ab m₂ φ) (olsBHat O Z s_ab m₁ φ) =
        outcomeRegressionEstimator O Z s_ab m₁ m₂ (olsAHat O Z s_ab m₂ φ) ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ (olsAHat O Z s_ab m₂ φ) (olsBHat O Z s_ab m₁ φ) =
        ipwTypeEstimator O Z s_ab m₁ m₂ (olsBHat O Z s_ab m₁ φ) ∧
      outcomeRegressionEstimator O Z s_ab m₁ m₂ (olsAHat O Z s_ab m₂ φ) =
        ipwTypeEstimator O Z s_ab m₁ m₂ (olsBHat O Z s_ab m₁ φ) :=
  mixedBiasEstimator_eq_outcomeRegressionEstimator_and_ipwTypeEstimator
    (olsAHat_satisfiesOutcomeRegCollapseEq hG m₂ (olsAlphaHat O Z s_ab m₁ φ))
    (olsBHat_satisfiesIpwCollapseEq hG m₁ (olsBetaHat O Z s_ab m₂ φ))

end OlsDefinitions

end OlsTypeEstimators

/-! ### 2. Bridge to standard multivariate OLS (`ProbabilityTheory.multipleOlsEstimate`) -/

section MultipleOlsBridge

variable {𝒪 𝒵 J : Type*} {n : ℕ}

/-- When $s_{ab} \equiv -1$, the weighted empirical feature Gram matrix equals $n^{-1}$ times
`ProbabilityTheory.gramMatrix X` for the design matrix $X_{i, j} = \varphi_j(Z(O_i))$. -/
theorem weightedFeatureGramMatrix_neg_one_eq_smul_gramMatrix (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (φ : 𝒵 → J → ℝ) :
    weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ =
      (n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (Matrix.of fun i j ↦ φ (Z (O i)) j) := by
  ext k j
  simp only [weightedFeatureGramMatrix_apply, MeasureTheory.empiricalMean_def,
    ProbabilityTheory.gramMatrix_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When $m_2(o, g) = Y(o) g(Z(o))$, the empirical mean vector $\mathbb{P}_n\{m_2(O, \phi)\}$
equals $n^{-1}$ times $X^T y$ for $X_{i, j} = \varphi_j(Z(O_i))$ and $y_i = Y(O_i)$. -/
theorem empiricalMean_m₂_eq_smul_transpose_mulVec (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ)
    {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o)) (φ : 𝒵 → J → ℝ) :
    (fun k ↦ MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) =
      (n : ℝ)⁻¹ • ((Matrix.of fun i j ↦ φ (Z (O i)) j)ᵀ *ᵥ fun i ↦ Y (O i)) := by
  ext k
  simp only [MeasureTheory.empiricalMean_def, hm₂, Pi.smul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For any nonempty sample ($n \neq 0$), the standard Gram matrix `ProbabilityTheory.gramMatrix X`
has invertible determinant if and only if `weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ` has
invertible determinant. -/
theorem isUnit_det_gramMatrix_iff_isUnit_det_weightedFeatureGramMatrix [Fintype J] [DecidableEq J]
    (hn : n ≠ 0) (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (φ : 𝒵 → J → ℝ) :
    IsUnit (ProbabilityTheory.gramMatrix (Matrix.of fun i j ↦ φ (Z (O i)) j)).det ↔
      IsUnit (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ).det := by
  rw [weightedFeatureGramMatrix_neg_one_eq_smul_gramMatrix, Matrix.det_smul,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  have hinv_ne : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn)
  have hpow_ne : ((n : ℝ)⁻¹) ^ Fintype.card J ≠ 0 := pow_ne_zero _ hinv_ne
  exact ⟨fun h ↦ mul_ne_zero hpow_ne h, fun h ↦ right_ne_zero_of_mul h⟩

/-- Bridge to standard ordinary least squares (Section 3, lines 293–297): when $s_{ab} \equiv -1$,
$m_2(o, g) = Y(o) g(Z(o))$, and $n \neq 0$, `olsBetaHat` coincides identically with
`ProbabilityTheory.multipleOlsEstimate X y` for $X_{i, j} = \varphi_j(Z(O_i))$ and
$y_i = Y(O_i)$. -/
theorem olsBetaHat_eq_multipleOlsEstimate [Fintype J] [DecidableEq J] (hn : n ≠ 0) (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (Y : 𝒪 → ℝ) {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    (hm₂ : ∀ g o, m₂ g o = Y o * g (Z o)) (φ : 𝒵 → J → ℝ) :
    olsBetaHat O Z (fun _ ↦ -1) m₂ φ =
      ProbabilityTheory.multipleOlsEstimate
        (Matrix.of fun i j ↦ φ (Z (O i)) j) (fun i ↦ Y (O i)) := by
  let X : Matrix (Fin n) J ℝ := Matrix.of fun i j ↦ φ (Z (O i)) j
  let y : Fin n → ℝ := fun i ↦ Y (O i)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hG_inv : (weightedFeatureGramMatrix O Z (fun _ ↦ -1) φ)⁻¹ =
      (n : ℝ) • (ProbabilityTheory.gramMatrix X)⁻¹ := by
    rw [weightedFeatureGramMatrix_neg_one_eq_smul_gramMatrix]
    by_cases hX : IsUnit (ProbabilityTheory.gramMatrix X).det
    · apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn_ne, one_smul,
        Matrix.mul_nonsing_inv _ hX]
    · have hG_not_unit : ¬ IsUnit ((n : ℝ)⁻¹ • ProbabilityTheory.gramMatrix X).det := by
        rwa [← weightedFeatureGramMatrix_neg_one_eq_smul_gramMatrix,
          ← isUnit_det_gramMatrix_iff_isUnit_det_weightedFeatureGramMatrix hn]
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hG_not_unit,
        Matrix.nonsing_inv_apply_not_isUnit _ hX, smul_zero]
  rw [olsBetaHat_def, hG_inv, empiricalMean_m₂_eq_smul_transpose_mulVec O Z Y hm₂ φ,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hn_ne, one_smul,
    ProbabilityTheory.multipleOlsEstimate_def]

end MultipleOlsBridge

end Papers.arxiv_2509_22452
