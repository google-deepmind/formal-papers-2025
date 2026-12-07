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

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_2509_22452.MixedBias.Defs

/-!
# Robins et al. (2007) Estimating-Equation Collapse Identities

This module formalizes under standard Lean axioms the first half of Section 3
of Rotnitzky, Smucler, and Robins (`arXiv:2509.22452`), generalizing the finite-sample algebraic
collapse identities of Robins et al. (2007) to the mixed bias class of statistical functionals and
characterizing linear nuisance parameterizations.

## Main declarations

- `Papers.arxiv_2509_22452.SatisfiesOutcomeRegCollapseEq`,
  `Papers.arxiv_2509_22452.SatisfiesIpwCollapseEq`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_eq_outcomeRegressionEstimator_iff`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_eq_outcomeRegressionEstimator_of_eq`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_eq_ipwTypeEstimator_iff`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_eq_ipwTypeEstimator_of_eq`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_eq_outcomeRegressionEstimator_and_ipwTypeEstimator`:
  exact estimating-equation characterizations under which the mixed-bias one-step estimator
  collapses algebraically to the outcome regression-type estimator, the IPW-type estimator, or
  simultaneously both.
- `Papers.arxiv_2509_22452.linearFeatureMap`,
  `Papers.arxiv_2509_22452.linearFeatureMap_eq_dotProduct`,
  `Papers.arxiv_2509_22452.linearMap_apply_linearFeatureMap`,
  `Papers.arxiv_2509_22452.SatisfiesLinearOutcomeEq`,
  `Papers.arxiv_2509_22452.satisfiesLinearOutcomeEq_iff_satisfiesOutcomeRegCollapseEq`,
  `satisfiesLinearOutcomeEq_iff_sum`,
  `linearFeatureMap_satisfiesOutcomeRegCollapseEq_of_satisfiesLinearOutcomeEq`,
  `mixedBiasEstimator_linearFeatureMap_eq_outcomeRegressionEstimator`,
  `Papers.arxiv_2509_22452.SatisfiesDualLinearIpwEq`,
  `Papers.arxiv_2509_22452.satisfiesDualLinearIpwEq_iff_satisfiesIpwCollapseEq`,
  `Papers.arxiv_2509_22452.mixedBiasEstimator_linearFeatureMap_eq_ipwTypeEstimator`,
  `Papers.arxiv_2509_22452.satisfiesLinearOutcomeEq_linearFeatureMap_iff`,
  `Papers.arxiv_2509_22452.satisfiesDualLinearIpwEq_linearFeatureMap_iff`: linear nuisance
  parameterizations in a finite feature vector `φ : 𝒵 → J → ℝ`, the linear estimating equation
  `\eqref{main-alpha-eq}`, its IPW dual, and their bilinear expansions when both nuisances are
  linear in `φ`.

## Source correspondence & notes

Source: `augmented_note_v6.tex`, Section 3 (`\label{sec:robins}`,
lines 202–285). For the weighted empirical Gram matrix, closed-form OLS-type nuisance estimators,
and bridge to `ProbabilityTheory.multipleOlsEstimate` (lines 287–305), see
`Papers.arxiv_2509_22452.RobinsIdentities.OlsBridge`.

- Lines 226–239 (`\eqref{l1}`, regression double robust collapse):
  `SatisfiesOutcomeRegCollapseEq`, `satisfiesOutcomeRegCollapseEq_iff_add`,
  `mixedBiasEstimator_eq_outcomeRegressionEstimator_iff`,
  `mixedBiasEstimator_eq_outcomeRegressionEstimator_of_eq`.
- Lines 240–251 (`\eqref{l2}`, Horvitz–Thompson / IPW double robust collapse):
  `SatisfiesIpwCollapseEq`, `satisfiesIpwCollapseEq_iff_add`,
  `satisfiesIpwCollapseEq_iff_satisfiesOutcomeRegCollapseEq_swap`,
  `mixedBiasEstimator_eq_ipwTypeEstimator_iff`, `mixedBiasEstimator_eq_ipwTypeEstimator_of_eq`.
- Lines 261–264 (simultaneous collapse):
  `mixedBiasEstimator_eq_outcomeRegressionEstimator_and_ipwTypeEstimator`.
- Lines 265–278 (linear nuisance parameterization and `\eqref{main-alpha-eq}`): `linearFeatureMap`,
  `linearFeatureMap_eq_dotProduct`, `linearMap_apply_linearFeatureMap`, `SatisfiesLinearOutcomeEq`,
  `satisfiesLinearOutcomeEq_iff_satisfiesOutcomeRegCollapseEq`,
  `satisfiesLinearOutcomeEq_iff_sum`,
  `linearFeatureMap_satisfiesOutcomeRegCollapseEq_of_satisfiesLinearOutcomeEq`,
  `mixedBiasEstimator_linearFeatureMap_eq_outcomeRegressionEstimator`,
  `SatisfiesDualLinearIpwEq`, `satisfiesDualLinearIpwEq_iff_satisfiesIpwCollapseEq`,
  `mixedBiasEstimator_linearFeatureMap_eq_ipwTypeEstimator`.
- Lines 279–285 (bilinear expansion for linear `b̂`):
  `satisfiesLinearOutcomeEq_linearFeatureMap_iff`, `satisfiesDualLinearIpwEq_linearFeatureMap_iff`.

Source statement notes: None in the algebraic identities of Section 3 (lines 223–285). The
nuisance formula `b_P(Z) = A Y / P(A = 1 | L)` in the introductory counterfactual-mean example on
line 220 is documented in `Papers/arxiv_2509_22452/README.md` (`## Formalization Notes`) and
refuted in `Papers/arxiv_2509_22452/CounterfactualMean/ErrataExamples.lean`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2509_22452

/-! ### 1. Estimating-equation collapse identities (`\eqref{l1}` and `\eqref{l2}`) -/

section CollapseIdentities

variable {𝒪 𝒵 : Type*} {n : ℕ}

/-- Estimating equation `\eqref{l1}` for outcome-regression collapse:
$\mathbb{P}_n\{s_{ab}(O)\widehat{a}(Z)\widehat{b}(Z) + m_2(O, \widehat{b})\} = 0$. -/
@[expose] def SatisfiesOutcomeRegCollapseEq (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a_hat b_hat : 𝒵 → ℝ) : Prop :=
  MeasureTheory.empiricalMean O (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o) + m₂ b_hat o) = 0

/-- Definitional equality for `SatisfiesOutcomeRegCollapseEq`. -/
lemma satisfiesOutcomeRegCollapseEq_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a_hat b_hat : 𝒵 → ℝ) :
    SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ a_hat b_hat =
      (MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o) + m₂ b_hat o) = 0) := rfl

/-- Unfolding equivalence for `SatisfiesOutcomeRegCollapseEq`. -/
@[simp, grind =]
theorem satisfiesOutcomeRegCollapseEq_iff {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {a_hat b_hat : 𝒵 → ℝ} :
    SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ a_hat b_hat ↔
      MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o) + m₂ b_hat o) = 0 := Iff.rfl

/-- Additive empirical-mean form of `SatisfiesOutcomeRegCollapseEq`. -/
theorem satisfiesOutcomeRegCollapseEq_iff_add {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {a_hat b_hat : 𝒵 → ℝ} :
    SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ a_hat b_hat ↔
      MeasureTheory.empiricalMean O (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o)) +
        MeasureTheory.empiricalMean O (m₂ b_hat) = 0 := by
  rw [satisfiesOutcomeRegCollapseEq_iff, MeasureTheory.empiricalMean_add]

/-- Estimating equation `\eqref{l2}` for IPW-type collapse:
$\mathbb{P}_n\{s_{ab}(O)\widehat{a}(Z)\widehat{b}(Z) + m_1(O, \widehat{a})\} = 0$. -/
@[expose] def SatisfiesIpwCollapseEq (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a_hat b_hat : 𝒵 → ℝ) : Prop :=
  MeasureTheory.empiricalMean O (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o) + m₁ a_hat o) = 0

/-- Definitional equality for `SatisfiesIpwCollapseEq`. -/
lemma satisfiesIpwCollapseEq_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a_hat b_hat : 𝒵 → ℝ) :
    SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat =
      (MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o) + m₁ a_hat o) = 0) := rfl

/-- Unfolding equivalence for `SatisfiesIpwCollapseEq`. -/
@[simp, grind =]
theorem satisfiesIpwCollapseEq_iff {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {a_hat b_hat : 𝒵 → ℝ} :
    SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat ↔
      MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o) + m₁ a_hat o) = 0 := Iff.rfl

/-- Additive empirical-mean form of `SatisfiesIpwCollapseEq`. -/
theorem satisfiesIpwCollapseEq_iff_add {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {a_hat b_hat : 𝒵 → ℝ} :
    SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat ↔
      MeasureTheory.empiricalMean O (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o)) +
        MeasureTheory.empiricalMean O (m₁ a_hat) = 0 := by
  rw [satisfiesIpwCollapseEq_iff, MeasureTheory.empiricalMean_add]

/-- Duality between `\eqref{l2}` and `\eqref{l1}` under swapping `(m₁, â)` and `(m₂, b̂)`. -/
theorem satisfiesIpwCollapseEq_iff_satisfiesOutcomeRegCollapseEq_swap {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵}
    {s_ab : 𝒪 → ℝ} {m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {a_hat b_hat : 𝒵 → ℝ} :
    SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat ↔
      SatisfiesOutcomeRegCollapseEq O Z s_ab m₁ b_hat a_hat := by
  have hfn : (fun o ↦ s_ab o * a_hat (Z o) * b_hat (Z o) + m₁ a_hat o) =
      fun o ↦ s_ab o * b_hat (Z o) * a_hat (Z o) + m₁ a_hat o := by
    ext o; ring
  rw [satisfiesIpwCollapseEq_iff, satisfiesOutcomeRegCollapseEq_iff, hfn]

/-- Exact equivalence for outcome-regression collapse (Section 3, item 1, `\eqref{l1}`): the
mixed-bias one-step estimator $\widehat{\chi}_{\widehat{a},\widehat{b}}$ equals the outcome
regression-type estimator $\widehat{\chi}_{\widehat{a}, 0} = \mathbb{P}_n\{m_1(O, \widehat{a})\}$
if and only if `SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ a_hat b_hat` holds. -/
theorem mixedBiasEstimator_eq_outcomeRegressionEstimator_iff (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a_hat b_hat : 𝒵 → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a_hat b_hat =
        outcomeRegressionEstimator O Z s_ab m₁ m₂ a_hat ↔
      SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ a_hat b_hat := by
  rw [mixedBiasEstimator_def, outcomeRegressionEstimator_eq_empiricalMean,
    satisfiesOutcomeRegCollapseEq_iff_add]
  constructor <;> intro h <;> linarith

/-- Forward direction of Section 3, item 1 (`\eqref{l1}`): if
`SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ a_hat b_hat` holds, then
$\widehat{\chi}_{\widehat{a},\widehat{b}} = \widehat{\chi}_{\widehat{a}, 0}$. -/
theorem mixedBiasEstimator_eq_outcomeRegressionEstimator_of_eq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵}
    {s_ab : 𝒪 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {a_hat b_hat : 𝒵 → ℝ}
    (h : SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ a_hat b_hat) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a_hat b_hat =
      outcomeRegressionEstimator O Z s_ab m₁ m₂ a_hat :=
  (mixedBiasEstimator_eq_outcomeRegressionEstimator_iff O Z s_ab m₁ m₂ a_hat b_hat).mpr h

/-- Exact equivalence for IPW-type collapse (Section 3, item 2, `\eqref{l2}`): the mixed-bias
one-step estimator $\widehat{\chi}_{\widehat{a},\widehat{b}}$ equals the IPW-type estimator
$\widehat{\chi}_{0, \widehat{b}} = \mathbb{P}_n\{m_2(O, \widehat{b})\}$ if and only if
`SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat` holds. -/
theorem mixedBiasEstimator_eq_ipwTypeEstimator_iff (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a_hat b_hat : 𝒵 → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a_hat b_hat = ipwTypeEstimator O Z s_ab m₁ m₂ b_hat ↔
      SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat := by
  rw [mixedBiasEstimator_symm, ipwTypeEstimator_eq_empiricalMean,
    ← outcomeRegressionEstimator_eq_empiricalMean (s_ab := s_ab) (m₂ := m₁),
    mixedBiasEstimator_eq_outcomeRegressionEstimator_iff,
    satisfiesIpwCollapseEq_iff_satisfiesOutcomeRegCollapseEq_swap]

/-- Forward direction of Section 3, item 2 (`\eqref{l2}`): if
`SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat` holds, then
$\widehat{\chi}_{\widehat{a},\widehat{b}} = \widehat{\chi}_{0, \widehat{b}}$. -/
theorem mixedBiasEstimator_eq_ipwTypeEstimator_of_eq {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵}
    {s_ab : 𝒪 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {a_hat b_hat : 𝒵 → ℝ}
    (h : SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a_hat b_hat = ipwTypeEstimator O Z s_ab m₁ m₂ b_hat :=
  (mixedBiasEstimator_eq_ipwTypeEstimator_iff O Z s_ab m₁ m₂ a_hat b_hat).mpr h

/-- Simultaneous collapse (Section 3, lines 261–264): when both `\eqref{l1}` and `\eqref{l2}` hold,
the mixed-bias one-step estimator equals both the outcome regression-type estimator and the
IPW-type estimator, and all three coincide. -/
theorem mixedBiasEstimator_eq_outcomeRegressionEstimator_and_ipwTypeEstimator {O : Fin n → 𝒪}
    {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {a_hat b_hat : 𝒵 → ℝ}
    (h₁ : SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ a_hat b_hat)
    (h₂ : SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat b_hat) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a_hat b_hat =
        outcomeRegressionEstimator O Z s_ab m₁ m₂ a_hat ∧
      mixedBiasEstimator O Z s_ab m₁ m₂ a_hat b_hat =
        ipwTypeEstimator O Z s_ab m₁ m₂ b_hat ∧
      outcomeRegressionEstimator O Z s_ab m₁ m₂ a_hat =
        ipwTypeEstimator O Z s_ab m₁ m₂ b_hat := by
  have hor := mixedBiasEstimator_eq_outcomeRegressionEstimator_of_eq (m₁ := m₁) h₁
  have hipw := mixedBiasEstimator_eq_ipwTypeEstimator_of_eq (m₂ := m₂) h₂
  exact ⟨hor, hipw, hor.symm.trans hipw⟩

end CollapseIdentities

/-! ### 2. Linear nuisance estimators in features and `\eqref{main-alpha-eq}` -/

section LinearNuisanceIdentities

/-- Linear combination $z \mapsto \sum_{j \in J} \beta_j \varphi_j(z)$ of a feature vector
`φ : 𝒵 → J → ℝ` with coefficient vector `β : J → ℝ`. -/
@[expose] def linearFeatureMap {𝒵 J : Type*} [Fintype J] (φ : 𝒵 → J → ℝ) (β : J → ℝ) :
    𝒵 → ℝ :=
  fun z ↦ ∑ j : J, β j * φ z j

/-- Definitional equality for `linearFeatureMap`. -/
lemma linearFeatureMap_def {𝒵 J : Type*} [Fintype J] (φ : 𝒵 → J → ℝ) (β : J → ℝ) :
    linearFeatureMap φ β = fun z ↦ ∑ j : J, β j * φ z j := rfl

/-- Pointwise evaluation of `linearFeatureMap`. -/
@[simp, grind =]
theorem linearFeatureMap_apply {𝒵 J : Type*} [Fintype J] (φ : 𝒵 → J → ℝ) (β : J → ℝ) (z : 𝒵) :
    linearFeatureMap φ β z = ∑ j : J, β j * φ z j := rfl

/-- Dot-product representation of `linearFeatureMap` at a point `z`. -/
theorem linearFeatureMap_eq_dotProduct {𝒵 J : Type*} [Fintype J] (φ : 𝒵 → J → ℝ) (β : J → ℝ)
    (z : 𝒵) :
    linearFeatureMap φ β z = β ⬝ᵥ φ z := rfl

/-- Zero coefficient vector gives the zero function. -/
@[simp]
theorem linearFeatureMap_zero {𝒵 J : Type*} [Fintype J] (φ : 𝒵 → J → ℝ) :
    linearFeatureMap φ 0 = 0 := by
  ext z; simp

/-- Additivity of `linearFeatureMap` in the coefficient vector. -/
theorem linearFeatureMap_add {𝒵 J : Type*} [Fintype J] (φ : 𝒵 → J → ℝ) (β₁ β₂ : J → ℝ) :
    linearFeatureMap φ (β₁ + β₂) = linearFeatureMap φ β₁ + linearFeatureMap φ β₂ := by
  ext z
  simp only [linearFeatureMap_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `linearFeatureMap` in the coefficient vector. -/
theorem linearFeatureMap_smul {𝒵 J : Type*} [Fintype J] (φ : 𝒵 → J → ℝ) (c : ℝ) (β : J → ℝ) :
    linearFeatureMap φ (c • β) = c • linearFeatureMap φ β := by
  ext z
  simp only [linearFeatureMap_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Evaluating `linearFeatureMap` at a standard basis vector `Pi.single j 1` recovers the `j`-th
feature coordinate `fun z ↦ φ z j`. -/
@[simp]
theorem linearFeatureMap_single {𝒵 J : Type*} [Fintype J] [DecidableEq J] (φ : 𝒵 → J → ℝ)
    (j : J) :
    linearFeatureMap φ (Pi.single j 1) = fun z ↦ φ z j := by
  ext z
  simp [linearFeatureMap_apply, Pi.single_apply]

/-- Applying any $\mathbb{R}$-linear operator $m : (\mathcal{Z} \to \mathbb{R}) \to_{\mathbb{R}}
(\mathcal{O} \to \mathbb{R})$ to `linearFeatureMap φ β` distributes over the finite basis sum. -/
theorem linearMap_apply_linearFeatureMap {𝒪 𝒵 J : Type*} [Fintype J]
    (m : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (β : J → ℝ) :
    m (linearFeatureMap φ β) = fun o ↦ ∑ j : J, β j * m (fun z ↦ φ z j) o := by
  have hfn : linearFeatureMap φ β = ∑ j : J, β j • (fun z ↦ φ z j) := by
    ext z; simp [Finset.sum_apply, smul_eq_mul]
  rw [hfn, map_sum]
  ext o
  simp [Finset.sum_apply, map_smul, smul_eq_mul]

section LinearEquations

variable {𝒪 𝒵 J : Type*} [Fintype J] {n : ℕ}

/-- Linear estimating equation `\eqref{main-alpha-eq}` for $\widehat{a}(Z) = \beta^T \phi(Z)$:
$\mathbb{P}_n\{s_{ab}(O)\widehat{b}(Z)\phi(Z)^T\beta + m_2(O, \widehat{b})\} = 0$. -/
@[expose] def SatisfiesLinearOutcomeEq (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) (β : J → ℝ) : Prop :=
  MeasureTheory.empiricalMean O
    (fun o ↦ s_ab o * b_hat (Z o) * linearFeatureMap φ β (Z o) + m₂ b_hat o) = 0

/-- Definitional equality for `SatisfiesLinearOutcomeEq`. -/
lemma satisfiesLinearOutcomeEq_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) (β : J → ℝ) :
    SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β =
      (MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * b_hat (Z o) * linearFeatureMap φ β (Z o) + m₂ b_hat o) = 0) := rfl

/-- Unfolding equivalence for `SatisfiesLinearOutcomeEq`. -/
@[simp, grind =]
theorem satisfiesLinearOutcomeEq_iff {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {φ : 𝒵 → J → ℝ} {b_hat : 𝒵 → ℝ} {β : J → ℝ} :
    SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β ↔
      MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * b_hat (Z o) * linearFeatureMap φ β (Z o) + m₂ b_hat o) = 0 := Iff.rfl

/-- Equivalence between `\eqref{main-alpha-eq}` for $\beta$ and `\eqref{l1}` for
$\widehat{a} = \text{linearFeatureMap}\;\phi\;\beta$. -/
theorem satisfiesLinearOutcomeEq_iff_satisfiesOutcomeRegCollapseEq (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) (β : J → ℝ) :
    SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β ↔
      SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ (linearFeatureMap φ β) b_hat := by
  have hfn : (fun o ↦ s_ab o * b_hat (Z o) * linearFeatureMap φ β (Z o) + m₂ b_hat o) =
      fun o ↦ s_ab o * linearFeatureMap φ β (Z o) * b_hat (Z o) + m₂ b_hat o := by
    ext o; ring
  rw [satisfiesLinearOutcomeEq_iff, satisfiesOutcomeRegCollapseEq_iff, hfn]

/-- Coordinate-expanded form of `SatisfiesLinearOutcomeEq`. -/
theorem satisfiesLinearOutcomeEq_iff_sum (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (b_hat : 𝒵 → ℝ) (β : J → ℝ) :
    SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β ↔
      (∑ j : J, β j *
          MeasureTheory.empiricalMean O (fun o ↦ s_ab o * b_hat (Z o) * φ (Z o) j)) +
        MeasureTheory.empiricalMean O (m₂ b_hat) = 0 := by
  rw [satisfiesLinearOutcomeEq_iff, MeasureTheory.empiricalMean_add]
  refine iff_of_eq (congrArg (fun x : ℝ ↦ x + MeasureTheory.empiricalMean O (m₂ b_hat) = 0) ?_)
  simp only [MeasureTheory.empiricalMean_def, linearFeatureMap_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- If $\beta$ solves `\eqref{main-alpha-eq}`, then
$\widehat{a} = \text{linearFeatureMap}\;\phi\;\beta$ satisfies `\eqref{l1}`. -/
theorem linearFeatureMap_satisfiesOutcomeRegCollapseEq_of_satisfiesLinearOutcomeEq
    {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ} {m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    {φ : 𝒵 → J → ℝ} {b_hat : 𝒵 → ℝ} {β : J → ℝ}
    (hβ : SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β) :
    SatisfiesOutcomeRegCollapseEq O Z s_ab m₂ (linearFeatureMap φ β) b_hat :=
  (satisfiesLinearOutcomeEq_iff_satisfiesOutcomeRegCollapseEq O Z s_ab m₂ φ b_hat β).mp hβ

/-- When $\beta$ solves `\eqref{main-alpha-eq}`, the one-step estimator at
$\widehat{a} = \text{linearFeatureMap}\;\phi\;\beta$ collapses to the outcome regression-type
estimator $\widehat{\chi}_{\widehat{a}, 0}$. -/
theorem mixedBiasEstimator_linearFeatureMap_eq_outcomeRegressionEstimator {O : Fin n → 𝒪}
    {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {φ : 𝒵 → J → ℝ}
    {b_hat : 𝒵 → ℝ} {β : J → ℝ}
    (hβ : SatisfiesLinearOutcomeEq O Z s_ab m₂ φ b_hat β) :
    mixedBiasEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β) b_hat =
      outcomeRegressionEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ β) :=
  mixedBiasEstimator_eq_outcomeRegressionEstimator_of_eq
    (linearFeatureMap_satisfiesOutcomeRegCollapseEq_of_satisfiesLinearOutcomeEq hβ)

/-- Dual linear estimating equation for $\widehat{b}(Z) = \alpha^T \phi(Z)$:
$\mathbb{P}_n\{s_{ab}(O)\widehat{a}(Z)\phi(Z)^T\alpha + m_1(O, \widehat{a})\} = 0$. -/
@[expose] def SatisfiesDualLinearIpwEq (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (a_hat : 𝒵 → ℝ) (α : J → ℝ) : Prop :=
  MeasureTheory.empiricalMean O
    (fun o ↦ s_ab o * a_hat (Z o) * linearFeatureMap φ α (Z o) + m₁ a_hat o) = 0

/-- Definitional equality for `SatisfiesDualLinearIpwEq`. -/
lemma satisfiesDualLinearIpwEq_def (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (a_hat : 𝒵 → ℝ) (α : J → ℝ) :
    SatisfiesDualLinearIpwEq O Z s_ab m₁ φ a_hat α =
      (MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * a_hat (Z o) * linearFeatureMap φ α (Z o) + m₁ a_hat o) = 0) := rfl

/-- Unfolding equivalence for `SatisfiesDualLinearIpwEq`. -/
@[simp, grind =]
theorem satisfiesDualLinearIpwEq_iff {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵} {s_ab : 𝒪 → ℝ}
    {m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {φ : 𝒵 → J → ℝ} {a_hat : 𝒵 → ℝ} {α : J → ℝ} :
    SatisfiesDualLinearIpwEq O Z s_ab m₁ φ a_hat α ↔
      MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * a_hat (Z o) * linearFeatureMap φ α (Z o) + m₁ a_hat o) = 0 := Iff.rfl

/-- Equivalence between `SatisfiesDualLinearIpwEq` for $\alpha$ and `\eqref{l2}` for
$\widehat{b} = \text{linearFeatureMap}\;\phi\;\alpha$. -/
theorem satisfiesDualLinearIpwEq_iff_satisfiesIpwCollapseEq (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (a_hat : 𝒵 → ℝ) (α : J → ℝ) :
    SatisfiesDualLinearIpwEq O Z s_ab m₁ φ a_hat α ↔
      SatisfiesIpwCollapseEq O Z s_ab m₁ a_hat (linearFeatureMap φ α) := Iff.rfl

/-- When $\alpha$ solves `SatisfiesDualLinearIpwEq`, the one-step estimator at
$\widehat{b} = \text{linearFeatureMap}\;\phi\;\alpha$ collapses to the IPW-type estimator
$\widehat{\chi}_{0, \widehat{b}}$. -/
theorem mixedBiasEstimator_linearFeatureMap_eq_ipwTypeEstimator {O : Fin n → 𝒪} {Z : 𝒪 → 𝒵}
    {s_ab : 𝒪 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {φ : 𝒵 → J → ℝ}
    {a_hat : 𝒵 → ℝ} {α : J → ℝ}
    (hα : SatisfiesDualLinearIpwEq O Z s_ab m₁ φ a_hat α) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a_hat (linearFeatureMap φ α) =
      ipwTypeEstimator O Z s_ab m₁ m₂ (linearFeatureMap φ α) :=
  mixedBiasEstimator_eq_ipwTypeEstimator_of_eq
    ((satisfiesDualLinearIpwEq_iff_satisfiesIpwCollapseEq O Z s_ab m₁ φ a_hat α).mp hα)

/-- Bilinear expansion of `\eqref{main-alpha-eq}` when $\widehat{b}(Z) = \alpha^T \phi(Z)$ is also
linear in $\phi(Z)$ (Section 3, lines 279–285):
$\alpha^T \mathbb{P}_n\{s_{ab}(O)\phi(Z)\phi(Z)^T\beta + m_2(O, \phi)\} = 0$. -/
theorem satisfiesLinearOutcomeEq_linearFeatureMap_iff (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (α β : J → ℝ) :
    SatisfiesLinearOutcomeEq O Z s_ab m₂ φ (linearFeatureMap φ α) β ↔
      ∑ k : J, α k *
          ((∑ j : J, MeasureTheory.empiricalMean O
              (fun o ↦ s_ab o * φ (Z o) k * φ (Z o) j) * β j) +
            MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k))) = 0 := by
  have h1 :
      MeasureTheory.empiricalMean O
        (fun o ↦ s_ab o * linearFeatureMap φ α (Z o) * linearFeatureMap φ β (Z o)) =
      ∑ k : J, α k * ∑ j : J,
        MeasureTheory.empiricalMean O (fun o ↦ s_ab o * φ (Z o) k * φ (Z o) j) * β j := by
    calc MeasureTheory.empiricalMean O
              (fun o ↦ s_ab o * linearFeatureMap φ α (Z o) * linearFeatureMap φ β (Z o))
          = ∑ i : Fin n, ∑ k : J, ∑ j : J,
              α k * (((n : ℝ)⁻¹ * (s_ab (O i) * φ (Z (O i)) k * φ (Z (O i)) j)) * β j) := by
            simp only [MeasureTheory.empiricalMean_def, linearFeatureMap_apply, smul_eq_mul,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ k : J, ∑ i : Fin n, ∑ j : J,
              α k * (((n : ℝ)⁻¹ * (s_ab (O i) * φ (Z (O i)) k * φ (Z (O i)) j)) * β j) :=
            Finset.sum_comm
        _ = ∑ k : J, ∑ j : J, ∑ i : Fin n,
              α k * (((n : ℝ)⁻¹ * (s_ab (O i) * φ (Z (O i)) k * φ (Z (O i)) j)) * β j) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        _ = ∑ k : J, α k * ∑ j : J,
              MeasureTheory.empiricalMean O (fun o ↦ s_ab o * φ (Z o) k * φ (Z o) j) * β j := by
            simp only [MeasureTheory.empiricalMean_def, smul_eq_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  have h2 :
      MeasureTheory.empiricalMean O (m₂ (linearFeatureMap φ α)) =
      ∑ k : J, α k * MeasureTheory.empiricalMean O (m₂ (fun z ↦ φ z k)) := by
    rw [linearMap_apply_linearFeatureMap]
    simp only [MeasureTheory.empiricalMean_def, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [satisfiesLinearOutcomeEq_iff, MeasureTheory.empiricalMean_add, h1, h2]
  simp only [mul_add, Finset.sum_add_distrib]

/-- Symmetric bilinear expansion of `SatisfiesDualLinearIpwEq` when
$\widehat{a}(Z) = \beta^T \phi(Z)$ and $\widehat{b}(Z) = \alpha^T \phi(Z)$. -/
theorem satisfiesDualLinearIpwEq_linearFeatureMap_iff (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (φ : 𝒵 → J → ℝ) (β α : J → ℝ) :
    SatisfiesDualLinearIpwEq O Z s_ab m₁ φ (linearFeatureMap φ β) α ↔
      ∑ k : J, β k *
          ((∑ j : J, MeasureTheory.empiricalMean O
              (fun o ↦ s_ab o * φ (Z o) k * φ (Z o) j) * α j) +
            MeasureTheory.empiricalMean O (m₁ (fun z ↦ φ z k))) = 0 :=
  satisfiesLinearOutcomeEq_linearFeatureMap_iff O Z s_ab m₁ φ β α

end LinearEquations

end LinearNuisanceIdentities

end Papers.arxiv_2509_22452
