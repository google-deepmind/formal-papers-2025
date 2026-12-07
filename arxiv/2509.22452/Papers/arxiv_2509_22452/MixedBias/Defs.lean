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

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import PaperLib.Statistics.Semiparametric.InfluenceFunction.Basic
public import PaperLib.Statistics.Semiparametric.TangentSpace.Nonparametric

/-!
# Core Definitions for the Semiparametric Mixed Bias Class

This module defines the foundational carriers and predicates for nonparametric statistical models,
scalar pathwise influence functions, the mixed bias property, linear-map influence decompositions,
$L^2(P_Z)$ Riesz representers, and empirical mixed-bias / outcome-regression / IPW-type estimators.

## Main declarations

- `Papers.arxiv_2509_22452.scalarToEuclidean1`,
  `Papers.arxiv_2509_22452.IsNonparametricModel`,
  `Papers.arxiv_2509_22452.IsInfluenceFunctionAt`,
  `Papers.arxiv_2509_22452.influenceFunction`: nonparametric statistical models with maximal
  zero-mean tangent spaces and pathwise influence functions of scalar parameters.
- `Papers.arxiv_2509_22452.HasMixedBiasProperty`,
  `Papers.arxiv_2509_22452.IsMixedBiasParameter`: the mixed bias von Mises remainder identity
  over a statistical model with respect to a covariate subvector `Z : 𝒪 → 𝒵`.
- `Papers.arxiv_2509_22452.HasMixedBiasInfluenceRep`,
  `Papers.arxiv_2509_22452.IsMixedBiasDecomposition`,
  `Papers.arxiv_2509_22452.IsRieszRepresenter`: linear-map influence function decompositions
  and $L^2(P_Z)$ Riesz representers.
- `Papers.arxiv_2509_22452.mixedBiasEstimator`,
  `Papers.arxiv_2509_22452.outcomeRegressionEstimator`,
  `Papers.arxiv_2509_22452.ipwTypeEstimator`: empirical mixed-bias one-step, outcome
  regression-type, and IPW-type estimators.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2509_22452

/-! ### 1. Nonparametric statistical models and scalar influence functions -/

section NonparametricInfluence

/-- Embedding of a scalar statistical functional $\chi : \mathrm{Measure}\,\mathcal{O} \to
\mathbb{R}$ into one-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def scalarToEuclidean1 {𝒪 : Type*} [MeasurableSpace 𝒪]
    (χ : Measure 𝒪 → ℝ) : Measure 𝒪 → EuclideanSpace ℝ (Fin 1) :=
  fun P ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ χ P)

/-- Definitional equality for `scalarToEuclidean1`. -/
lemma scalarToEuclidean1_def {𝒪 : Type*} [MeasurableSpace 𝒪] (χ : Measure 𝒪 → ℝ) :
    scalarToEuclidean1 χ = fun P ↦ (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ χ P) := rfl

/-- Coordinate evaluation of `scalarToEuclidean1`. -/
@[simp, grind =]
theorem scalarToEuclidean1_apply {𝒪 : Type*} [MeasurableSpace 𝒪] (χ : Measure 𝒪 → ℝ)
    (P : Measure 𝒪) (i : Fin 1) : (scalarToEuclidean1 χ P).ofLp i = χ P := rfl

/-- A statistical model $M$ on $\mathcal{O}$ is nonparametric if at every probability measure
$P \in M$, its semiparametric tangent space coincides with `MeasureTheory.zeroMeanL2 P`. -/
@[expose] def IsNonparametricModel {𝒪 : Type*} [MeasurableSpace 𝒪] (M : Set (Measure 𝒪)) : Prop :=
  ∀ P ∈ M, ∀ [IsProbabilityMeasure P],
    MeasureTheory.semiparametricTangentSpace M P = MeasureTheory.zeroMeanL2 P

/-- Definitional equality for `IsNonparametricModel`. -/
lemma isNonparametricModel_def {𝒪 : Type*} [MeasurableSpace 𝒪] (M : Set (Measure 𝒪)) :
    IsNonparametricModel M = (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
      MeasureTheory.semiparametricTangentSpace M P = MeasureTheory.zeroMeanL2 P) := rfl

/-- Unfolding equivalence for `IsNonparametricModel`. -/
@[simp, grind =]
theorem isNonparametricModel_iff {𝒪 : Type*} [MeasurableSpace 𝒪] {M : Set (Measure 𝒪)} :
    IsNonparametricModel M ↔ ∀ P ∈ M, ∀ [IsProbabilityMeasure P],
      MeasureTheory.semiparametricTangentSpace M P = MeasureTheory.zeroMeanL2 P := Iff.rfl

/-- An element $\psi \in L^2(P)$ is an influence function (gradient) of a scalar parameter $\chi$
at $P$ relative to $M$ if `(fun _ : Fin 1 ↦ ψ)` is a gradient of `scalarToEuclidean1 χ` at $P$. -/
@[expose] def IsInfluenceFunctionAt {𝒪 : Type*} [MeasurableSpace 𝒪] (M : Set (Measure 𝒪))
    (χ : Measure 𝒪 → ℝ) (P : Measure 𝒪) [IsProbabilityMeasure P] (ψ : Lp ℝ 2 P) : Prop :=
  MeasureTheory.IsGradientAt M (scalarToEuclidean1 χ) P (fun _ : Fin 1 ↦ ψ)

/-- Definitional equality for `IsInfluenceFunctionAt`. -/
lemma isInfluenceFunctionAt_def {𝒪 : Type*} [MeasurableSpace 𝒪] (M : Set (Measure 𝒪))
    (χ : Measure 𝒪 → ℝ) (P : Measure 𝒪) [IsProbabilityMeasure P] (ψ : Lp ℝ 2 P) :
    IsInfluenceFunctionAt M χ P ψ =
      MeasureTheory.IsGradientAt M (scalarToEuclidean1 χ) P (fun _ : Fin 1 ↦ ψ) := rfl

/-- Unfolding equivalence for `IsInfluenceFunctionAt`. -/
@[simp, grind =]
theorem isInfluenceFunctionAt_iff {𝒪 : Type*} [MeasurableSpace 𝒪] {M : Set (Measure 𝒪)}
    {χ : Measure 𝒪 → ℝ} {P : Measure 𝒪} [IsProbabilityMeasure P] {ψ : Lp ℝ 2 P} :
    IsInfluenceFunctionAt M χ P ψ ↔
      MeasureTheory.IsGradientAt M (scalarToEuclidean1 χ) P (fun _ : Fin 1 ↦ ψ) := Iff.rfl

/-- The canonical influence function $\chi_P^1 \in L^2(P)$ of a scalar functional $\chi$ at $P$
relative to $M$, extracted as coordinate `0` of `MeasureTheory.canonicalGradient`. -/
@[expose] noncomputable def influenceFunction {𝒪 : Type*} [MeasurableSpace 𝒪]
    (M : Set (Measure 𝒪)) (χ : Measure 𝒪 → ℝ) (P : Measure 𝒪) [IsProbabilityMeasure P] :
    Lp ℝ 2 P :=
  MeasureTheory.canonicalGradient M (scalarToEuclidean1 χ) P (0 : Fin 1)

/-- Definitional equality for `influenceFunction`. -/
lemma influenceFunction_def {𝒪 : Type*} [MeasurableSpace 𝒪] (M : Set (Measure 𝒪))
    (χ : Measure 𝒪 → ℝ) (P : Measure 𝒪) [IsProbabilityMeasure P] :
    influenceFunction M χ P =
      MeasureTheory.canonicalGradient M (scalarToEuclidean1 χ) P (0 : Fin 1) := rfl

end NonparametricInfluence

/-! ### 2. Mixed bias property, linear decompositions, and Riesz representers -/

section MixedBiasDefinitions

variable {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒵]

/-- A scalar functional $\chi$ satisfies the mixed bias property over a model $M$ of probability
measures with respect to a covariate subvector $Z : \mathcal{O} \to \mathcal{Z}$, statistic
$s_{ab} : \mathcal{O} \to \mathbb{R}$, and nuisance families $a, b : \mathrm{Measure}\,\mathcal{O}
\to \mathcal{Z} \to \mathbb{R}$ if $\chi$ is pathwise differentiable across $M$, $a_{P'}, b_{P'} \in
L^2(P_Z)$ for all $P, P' \in M$, and the von Mises remainder equals the $s_{ab}$-weighted product
of nuisance errors. -/
@[expose] def HasMixedBiasProperty (M : Set (Measure 𝒪)) (Z : 𝒪 → 𝒵) (χ : Measure 𝒪 → ℝ)
    (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ) : Prop :=
  M ⊆ MeasureTheory.probMeasureModel 𝒪 ∧
    (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
      MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P) ∧
    (∀ P ∈ M, ∀ P' ∈ M, MemLp (a P') 2 (P.map Z) ∧ MemLp (b P') 2 (P.map Z)) ∧
    (∀ P ∈ M, ∀ P' ∈ M, ∀ [IsProbabilityMeasure P'],
      Integrable (influenceFunction M χ P') P ∧
        Integrable (fun o ↦ s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o))) P) ∧
    (∀ P ∈ M, ∀ P' ∈ M, ∀ [IsProbabilityMeasure P'],
      χ P' - χ P + ∫ o, influenceFunction M χ P' o ∂P =
        ∫ o, s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o)) ∂P)

/-- Definitional equality for `HasMixedBiasProperty`. -/
lemma hasMixedBiasProperty_def (M : Set (Measure 𝒪)) (Z : 𝒪 → 𝒵) (χ : Measure 𝒪 → ℝ)
    (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ) :
    HasMixedBiasProperty M Z χ s_ab a b =
      (M ⊆ MeasureTheory.probMeasureModel 𝒪 ∧
        (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
          MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P) ∧
        (∀ P ∈ M, ∀ P' ∈ M, MemLp (a P') 2 (P.map Z) ∧ MemLp (b P') 2 (P.map Z)) ∧
        (∀ P ∈ M, ∀ P' ∈ M, ∀ [IsProbabilityMeasure P'],
          Integrable (influenceFunction M χ P') P ∧
            Integrable (fun o ↦ s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o))) P) ∧
        (∀ P ∈ M, ∀ P' ∈ M, ∀ [IsProbabilityMeasure P'],
          χ P' - χ P + ∫ o, influenceFunction M χ P' o ∂P =
            ∫ o, s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o)) ∂P)) := rfl

/-- Unfolding equivalence for `HasMixedBiasProperty`. -/
@[simp, grind =]
theorem hasMixedBiasProperty_iff {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ}
    {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ} :
    HasMixedBiasProperty M Z χ s_ab a b ↔
      M ⊆ MeasureTheory.probMeasureModel 𝒪 ∧
        (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
          MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P) ∧
        (∀ P ∈ M, ∀ P' ∈ M, MemLp (a P') 2 (P.map Z) ∧ MemLp (b P') 2 (P.map Z)) ∧
        (∀ P ∈ M, ∀ P' ∈ M, ∀ [IsProbabilityMeasure P'],
          Integrable (influenceFunction M χ P') P ∧
            Integrable (fun o ↦ s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o))) P) ∧
        (∀ P ∈ M, ∀ P' ∈ M, ∀ [IsProbabilityMeasure P'],
          χ P' - χ P + ∫ o, influenceFunction M χ P' o ∂P =
            ∫ o, s_ab o * (a P' (Z o) - a P (Z o)) * (b P' (Z o) - b P (Z o)) ∂P) := Iff.rfl

/-- A parameter $\chi$ belongs to the mixed bias class over $(M, Z)$ if there exist a statistic
$s_{ab}$ and nuisance families $a, b$ satisfying `HasMixedBiasProperty M Z χ s_ab a b`. -/
@[expose] def IsMixedBiasParameter (M : Set (Measure 𝒪)) (Z : 𝒪 → 𝒵)
    (χ : Measure 𝒪 → ℝ) : Prop :=
  ∃ (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ), HasMixedBiasProperty M Z χ s_ab a b

/-- Definitional equality for `IsMixedBiasParameter`. -/
lemma isMixedBiasParameter_def (M : Set (Measure 𝒪)) (Z : 𝒪 → 𝒵) (χ : Measure 𝒪 → ℝ) :
    IsMixedBiasParameter M Z χ =
      ∃ (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ), HasMixedBiasProperty M Z χ s_ab a b := rfl

/-- Unfolding equivalence for `IsMixedBiasParameter`. -/
@[simp, grind =]
theorem isMixedBiasParameter_iff {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ} :
    IsMixedBiasParameter M Z χ ↔
      ∃ (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ), HasMixedBiasProperty M Z χ s_ab a b := Iff.rfl

end MixedBiasDefinitions

section DecompositionDefinitions

/-- Linear-map representation of the influence function over a probability model $M$: for every
$P \in M$, $\chi$ is pathwise differentiable at $P$ and `influenceFunction M χ P` agrees $P$-almost
everywhere with $s_{ab}(O) a_P(Z) b_P(Z) + m_1(O, a_P) + m_2(O, b_P) + s_0(O) - \chi(P)$. -/
@[expose] def HasMixedBiasInfluenceRep {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] (M : Set (Measure 𝒪))
    (Z : 𝒪 → 𝒵) (χ : Measure 𝒪 → ℝ) (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ)
    (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (s₀ : 𝒪 → ℝ) : Prop :=
  M ⊆ MeasureTheory.probMeasureModel 𝒪 ∧
    (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
      MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P) ∧
    (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
      (influenceFunction M χ P : 𝒪 → ℝ) =ᵐ[P]
        fun o ↦ s_ab o * a P (Z o) * b P (Z o) + m₁ (a P) o + m₂ (b P) o + s₀ o - χ P)

/-- Definitional equality for `HasMixedBiasInfluenceRep`. -/
lemma hasMixedBiasInfluenceRep_def {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] (M : Set (Measure 𝒪))
    (Z : 𝒪 → 𝒵) (χ : Measure 𝒪 → ℝ) (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ)
    (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (s₀ : 𝒪 → ℝ) :
    HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀ =
      (M ⊆ MeasureTheory.probMeasureModel 𝒪 ∧
        (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
          MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P) ∧
        (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
          (influenceFunction M χ P : 𝒪 → ℝ) =ᵐ[P]
            fun o ↦ s_ab o * a P (Z o) * b P (Z o) + m₁ (a P) o + m₂ (b P) o + s₀ o - χ P)) := rfl

/-- Unfolding equivalence for `HasMixedBiasInfluenceRep`. -/
@[simp, grind =]
theorem hasMixedBiasInfluenceRep_iff {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] {M : Set (Measure 𝒪)}
    {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ} {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ}
    {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ} :
    HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀ ↔
      M ⊆ MeasureTheory.probMeasureModel 𝒪 ∧
        (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
          MeasureTheory.IsPathwiseDifferentiableAt M (scalarToEuclidean1 χ) P) ∧
        (∀ P ∈ M, ∀ [IsProbabilityMeasure P],
          (influenceFunction M χ P : 𝒪 → ℝ) =ᵐ[P]
            fun o ↦ s_ab o * a P (Z o) * b P (Z o) + m₁ (a P) o + m₂ (b P) o + s₀ o - χ P) :=
  Iff.rfl

variable {𝒪 𝒵 : Type*} [MeasurableSpace 𝒪] [MeasurableSpace 𝒵]

/-- Full regular mixed bias decomposition combining `HasMixedBiasInfluenceRep`, $L^2(P_Z)$
membership of $a_P, b_P$, integrability, and the dual Riesz-moment equations
$E_P[m_1(O, h)] = -E_P[s_{ab} h(Z) b_P(Z)]$ and $E_P[m_2(O, g)] = -E_P[s_{ab} a_P(Z) g(Z)]$ for all
$h, g \in L^2(P_Z)$. -/
@[expose] def IsMixedBiasDecomposition (M : Set (Measure 𝒪)) (Z : 𝒪 → 𝒵) (χ : Measure 𝒪 → ℝ)
    (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ))
    (s₀ : 𝒪 → ℝ) : Prop :=
  HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀ ∧
    (∀ P ∈ M, MemLp (a P) 2 (P.map Z) ∧ MemLp (b P) 2 (P.map Z)) ∧
    (∀ P ∈ M, Integrable s₀ P) ∧
    (∀ P ∈ M, ∀ h g : 𝒵 → ℝ, MemLp h 2 (P.map Z) → MemLp g 2 (P.map Z) →
      Integrable (fun o ↦ s_ab o * h (Z o) * g (Z o)) P) ∧
    (∀ P ∈ M, ∀ h : 𝒵 → ℝ, MemLp h 2 (P.map Z) →
      Integrable (m₁ h) P ∧ ∫ o, m₁ h o ∂P = -∫ o, s_ab o * h (Z o) * b P (Z o) ∂P) ∧
    (∀ P ∈ M, ∀ g : 𝒵 → ℝ, MemLp g 2 (P.map Z) →
      Integrable (m₂ g) P ∧ ∫ o, m₂ g o ∂P = -∫ o, s_ab o * a P (Z o) * g (Z o) ∂P)

/-- Definitional equality for `IsMixedBiasDecomposition`. -/
lemma isMixedBiasDecomposition_def (M : Set (Measure 𝒪)) (Z : 𝒪 → 𝒵) (χ : Measure 𝒪 → ℝ)
    (s_ab : 𝒪 → ℝ) (a b : Measure 𝒪 → 𝒵 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (s₀ : 𝒪 → ℝ) :
    IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀ =
      (HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀ ∧
        (∀ P ∈ M, MemLp (a P) 2 (P.map Z) ∧ MemLp (b P) 2 (P.map Z)) ∧
        (∀ P ∈ M, Integrable s₀ P) ∧
        (∀ P ∈ M, ∀ h g : 𝒵 → ℝ, MemLp h 2 (P.map Z) → MemLp g 2 (P.map Z) →
          Integrable (fun o ↦ s_ab o * h (Z o) * g (Z o)) P) ∧
        (∀ P ∈ M, ∀ h : 𝒵 → ℝ, MemLp h 2 (P.map Z) →
          Integrable (m₁ h) P ∧ ∫ o, m₁ h o ∂P = -∫ o, s_ab o * h (Z o) * b P (Z o) ∂P) ∧
        (∀ P ∈ M, ∀ g : 𝒵 → ℝ, MemLp g 2 (P.map Z) →
          Integrable (m₂ g) P ∧ ∫ o, m₂ g o ∂P = -∫ o, s_ab o * a P (Z o) * g (Z o) ∂P)) := rfl

/-- Unfolding equivalence for `IsMixedBiasDecomposition`. -/
@[simp, grind =]
theorem isMixedBiasDecomposition_iff {M : Set (Measure 𝒪)} {Z : 𝒪 → 𝒵} {χ : Measure 𝒪 → ℝ}
    {s_ab : 𝒪 → ℝ} {a b : Measure 𝒪 → 𝒵 → ℝ} {m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)} {s₀ : 𝒪 → ℝ} :
    IsMixedBiasDecomposition M Z χ s_ab a b m₁ m₂ s₀ ↔
      HasMixedBiasInfluenceRep M Z χ s_ab a b m₁ m₂ s₀ ∧
        (∀ P ∈ M, MemLp (a P) 2 (P.map Z) ∧ MemLp (b P) 2 (P.map Z)) ∧
        (∀ P ∈ M, Integrable s₀ P) ∧
        (∀ P ∈ M, ∀ h g : 𝒵 → ℝ, MemLp h 2 (P.map Z) → MemLp g 2 (P.map Z) →
          Integrable (fun o ↦ s_ab o * h (Z o) * g (Z o)) P) ∧
        (∀ P ∈ M, ∀ h : 𝒵 → ℝ, MemLp h 2 (P.map Z) →
          Integrable (m₁ h) P ∧ ∫ o, m₁ h o ∂P = -∫ o, s_ab o * h (Z o) * b P (Z o) ∂P) ∧
        (∀ P ∈ M, ∀ g : 𝒵 → ℝ, MemLp g 2 (P.map Z) →
          Integrable (m₂ g) P ∧ ∫ o, m₂ g o ∂P = -∫ o, s_ab o * a P (Z o) * g (Z o) ∂P) := Iff.rfl

/-- A function $r : \mathcal{Z} \to \mathbb{R}$ is a Riesz representer in $L^2(P_Z)$ of the linear
expectation map $h \mapsto E_P[m(O, h)]$ if $r \in L^2(P_Z)$ and
$\int m(o, h)\,\mathrm{d}P(o) = \int r(z) h(z)\,\mathrm{d}P_Z(z)$ for all $h \in L^2(P_Z)$. -/
@[expose] def IsRieszRepresenter (P : Measure 𝒪) (Z : 𝒪 → 𝒵) (m : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ))
    (r : 𝒵 → ℝ) : Prop :=
  MemLp r 2 (P.map Z) ∧
    ∀ h : 𝒵 → ℝ, MemLp h 2 (P.map Z) → ∫ o, m h o ∂P = ∫ z, r z * h z ∂(P.map Z)

/-- Definitional equality for `IsRieszRepresenter`. -/
lemma isRieszRepresenter_def (P : Measure 𝒪) (Z : 𝒪 → 𝒵) (m : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ))
    (r : 𝒵 → ℝ) :
    IsRieszRepresenter P Z m r =
      (MemLp r 2 (P.map Z) ∧
        ∀ h : 𝒵 → ℝ, MemLp h 2 (P.map Z) → ∫ o, m h o ∂P = ∫ z, r z * h z ∂(P.map Z)) := rfl

/-- Unfolding equivalence for `IsRieszRepresenter`. -/
@[simp, grind =]
theorem isRieszRepresenter_iff {P : Measure 𝒪} {Z : 𝒪 → 𝒵} {m : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)}
    {r : 𝒵 → ℝ} :
    IsRieszRepresenter P Z m r ↔
      MemLp r 2 (P.map Z) ∧
        ∀ h : 𝒵 → ℝ, MemLp h 2 (P.map Z) → ∫ o, m h o ∂P = ∫ z, r z * h z ∂(P.map Z) := Iff.rfl

end DecompositionDefinitions

/-! ### 3. Empirical mixed-bias, outcome regression-type, and IPW-type estimators -/

section EstimatorDefinitions

/-- The empirical mixed-bias one-step estimator
$\widehat{\chi}_{a,b} := \mathbb{P}_n\{s_{ab} a(Z) b(Z)\} + \mathbb{P}_n\{m_1(O, a)\}
+ \mathbb{P}_n\{m_2(O, b)\}$. -/
@[expose] noncomputable def mixedBiasEstimator {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a b : 𝒵 → ℝ) : ℝ :=
  MeasureTheory.empiricalMean O (fun o ↦ s_ab o * a (Z o) * b (Z o)) +
    MeasureTheory.empiricalMean O (m₁ a) +
    MeasureTheory.empiricalMean O (m₂ b)

/-- The empirical outcome regression-type estimator $\widehat{\chi}_{a, 0}$. -/
@[expose] noncomputable def outcomeRegressionEstimator {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a : 𝒵 → ℝ) : ℝ :=
  mixedBiasEstimator O Z s_ab m₁ m₂ a 0

/-- The empirical inverse-probability-weighted-type (IPW-type) estimator $\widehat{\chi}_{0, b}$. -/
@[expose] noncomputable def ipwTypeEstimator {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b : 𝒵 → ℝ) : ℝ :=
  mixedBiasEstimator O Z s_ab m₁ m₂ 0 b

/-- Definitional equality for `mixedBiasEstimator`. -/
lemma mixedBiasEstimator_def {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a b : 𝒵 → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a b =
      MeasureTheory.empiricalMean O (fun o ↦ s_ab o * a (Z o) * b (Z o)) +
        MeasureTheory.empiricalMean O (m₁ a) +
        MeasureTheory.empiricalMean O (m₂ b) := rfl

/-- Definitional equality for `outcomeRegressionEstimator`. -/
lemma outcomeRegressionEstimator_def {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a : 𝒵 → ℝ) :
    outcomeRegressionEstimator O Z s_ab m₁ m₂ a = mixedBiasEstimator O Z s_ab m₁ m₂ a 0 := rfl

/-- Definitional equality for `ipwTypeEstimator`. -/
lemma ipwTypeEstimator_def {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ)
    (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b : 𝒵 → ℝ) :
    ipwTypeEstimator O Z s_ab m₁ m₂ b = mixedBiasEstimator O Z s_ab m₁ m₂ 0 b := rfl

/-- Single-average representation of `mixedBiasEstimator`. -/
theorem mixedBiasEstimator_eq_empiricalMean {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a b : 𝒵 → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a b =
      MeasureTheory.empiricalMean O (fun o ↦ s_ab o * a (Z o) * b (Z o) + m₁ a o + m₂ b o) := by
  rw [mixedBiasEstimator_def, ← MeasureTheory.empiricalMean_add,
    ← MeasureTheory.empiricalMean_add]

/-- Evaluating `mixedBiasEstimator` at $b = 0$ collapses to $\mathbb{P}_n\{m_1(O, a)\}$. -/
@[simp, grind =]
theorem mixedBiasEstimator_zero_right {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a : 𝒵 → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a 0 = MeasureTheory.empiricalMean O (m₁ a) := by
  simp [mixedBiasEstimator_def, MeasureTheory.empiricalMean_def]

/-- Evaluating `mixedBiasEstimator` at $a = 0$ collapses to $\mathbb{P}_n\{m_2(O, b)\}$. -/
@[simp, grind =]
theorem mixedBiasEstimator_zero_left {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b : 𝒵 → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ 0 b = MeasureTheory.empiricalMean O (m₂ b) := by
  simp [mixedBiasEstimator_def, MeasureTheory.empiricalMean_def]

/-- Empirical-mean form of `outcomeRegressionEstimator`. -/
@[simp, grind =]
theorem outcomeRegressionEstimator_eq_empiricalMean {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪)
    (Z : 𝒪 → 𝒵) (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a : 𝒵 → ℝ) :
    outcomeRegressionEstimator O Z s_ab m₁ m₂ a = MeasureTheory.empiricalMean O (m₁ a) := by
  rw [outcomeRegressionEstimator_def, mixedBiasEstimator_zero_right]

/-- Empirical-mean form of `ipwTypeEstimator`. -/
@[simp, grind =]
theorem ipwTypeEstimator_eq_empiricalMean {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (b : 𝒵 → ℝ) :
    ipwTypeEstimator O Z s_ab m₁ m₂ b = MeasureTheory.empiricalMean O (m₂ b) := by
  rw [ipwTypeEstimator_def, mixedBiasEstimator_zero_left]

/-- Symmetry of `mixedBiasEstimator` under simultaneous swap of $(m_1, a)$ and $(m_2, b)$. -/
theorem mixedBiasEstimator_symm {𝒪 𝒵 : Type*} {n : ℕ} (O : Fin n → 𝒪) (Z : 𝒪 → 𝒵)
    (s_ab : 𝒪 → ℝ) (m₁ m₂ : (𝒵 → ℝ) →ₗ[ℝ] (𝒪 → ℝ)) (a b : 𝒵 → ℝ) :
    mixedBiasEstimator O Z s_ab m₁ m₂ a b = mixedBiasEstimator O Z s_ab m₂ m₁ b a := by
  have hprod : (fun o ↦ s_ab o * a (Z o) * b (Z o)) = fun o ↦ s_ab o * b (Z o) * a (Z o) := by
    ext o; ring
  rw [mixedBiasEstimator_def, mixedBiasEstimator_def, hprod]; abel

end EstimatorDefinitions

end Papers.arxiv_2509_22452
