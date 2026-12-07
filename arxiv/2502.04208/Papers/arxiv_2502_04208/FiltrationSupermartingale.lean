module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04208.MLRFixedSample

import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.ProductMeasure

/-!
# General Filtration Sufficiency-MLR Supermartingale Engine

This module formalizes the general filtration martingale and supermartingale engine of Grünwald
and Koolen (`arXiv:2502.04208v2`, Section 1, Equation (1), and Section 2, Theorem 4) in Lean with
standard axioms:

1. **Filtration likelihood ratios and simple-null test martingales**:
   `IsFiltrationLikelihoodRatio` and `isTestMartingale_of_filtrationLikelihoodRatio`, together with
   the constructor `isFiltrationLikelihoodRatio_of_map_eq_withDensity` and Radon–Nikodym pushforward
   identities.
2. **Stepwise MLR sufficiency and composite-null test supermartingales**:
   `HasStepwiseMLRSufficiency`, proving via regular conditional distributions
   (`ProbabilityTheory.condDistrib`) and Chebyshev's opposite-monotonicity covariance inequality on
   product kernels that whenever each step's likelihood ratio depends on the filtration only
   through a statistic with the monotone likelihood ratio property, the likelihood ratio process is
   a test supermartingale (`isTestSupermartingale_of_sufficient_mlr`) and an e-process
   (`isEProcess_of_sufficient_mlr`) under every `δ ≤ δ₀` against any `δPlus ≥ δ₀`.
3. **Optional-stopping and time-uniform Type-I error bounds**:
   `measureReal_stoppedValue_ge_le_of_sufficient_mlr` and
   `measureReal_exists_ge_le_of_sufficient_mlr`.

## Main declarations

- `Papers.arxiv_2502_04208.IsFiltrationLikelihoodRatio`,
  `Papers.arxiv_2502_04208.HasStepwiseMLRSufficiency`,
  `Papers.arxiv_2502_04208.isFiltrationLikelihoodRatio_of_map_eq_withDensity`.
- `Papers.arxiv_2502_04208.isTestMartingale_of_filtrationLikelihoodRatio`,
  `Papers.arxiv_2502_04208.isTestSupermartingale_of_sufficient_mlr`,
  `Papers.arxiv_2502_04208.isEProcess_of_sufficient_mlr`,
  `Papers.arxiv_2502_04208.measureReal_stoppedValue_ge_le_of_sufficient_mlr`,
  `Papers.arxiv_2502_04208.measureReal_exists_ge_le_of_sufficient_mlr`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`):

- `\label{eq:testmart}` (Section 1, Eq. (1)): `isTestMartingale_of_filtrationLikelihoodRatio`.
- `\label{thm:main}` (Section 2, Theorem 4): `isTestSupermartingale_of_sufficient_mlr`,
  `isEProcess_of_sufficient_mlr`, `measureReal_stoppedValue_ge_le_of_sufficient_mlr`,
  `measureReal_exists_ge_le_of_sufficient_mlr`.
-/

@[expose] public section

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

section FiltrationEngine

/-- A family of processes `L : ℝ → ℕ → Ω → ℝ` is a **filtration likelihood-ratio family** for a
statistical model `P : ℝ → Measure Ω` on `Δ` relative to a baseline `δ₀ ∈ Δ` and a filtration `ℱ`
generated at each time `n` by an observable `X n : Ω → β n` if each `P δ` (`δ ∈ Δ`) is a
probability measure, `L δ n = l δ n ∘ X n` for nonnegative measurable functions `l δ n : β n → ℝ`
starting at `l δ 0 = 1`, and `∫ ω in A, L δ n ω ∂P δ₀ = (P δ).real A` for every `ℱ n`-measurable
event `A`. -/
def IsFiltrationLikelihoodRatio {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (P : ℝ → Measure Ω) (Δ : Set ℝ) (δ₀ : ℝ) (X : ∀ n, Ω → β n)
    (l : ℝ → ∀ n, β n → ℝ) (L : ℝ → ℕ → Ω → ℝ) : Prop :=
  δ₀ ∈ Δ ∧
    (∀ δ ∈ Δ, IsProbabilityMeasure (P δ)) ∧
    (∀ n, ℱ n = MeasurableSpace.comap (X n) inferInstance) ∧
    (∀ δ ∈ Δ, ∀ n, Measurable (l δ n)) ∧
    (∀ δ ∈ Δ, ∀ x, l δ 0 x = 1) ∧
    (∀ δ ∈ Δ, ∀ n x, 0 ≤ l δ n x) ∧
    (∀ δ ∈ Δ, ∀ n ω, L δ n ω = l δ n (X n ω)) ∧
    ∀ δ ∈ Δ, ∀ n (A : Set Ω), MeasurableSet[ℱ n] A → ∫ ω in A, L δ n ω ∂P δ₀ = (P δ).real A

lemma isFiltrationLikelihoodRatio_def {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] (ℱ : Filtration ℕ ‹MeasurableSpace Ω›)
    (P : ℝ → Measure Ω) (Δ : Set ℝ) (δ₀ : ℝ) (X : ∀ n, Ω → β n)
    (l : ℝ → ∀ n, β n → ℝ) (L : ℝ → ℕ → Ω → ℝ) :
    IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L =
      (δ₀ ∈ Δ ∧
        (∀ δ ∈ Δ, IsProbabilityMeasure (P δ)) ∧
        (∀ n, ℱ n = MeasurableSpace.comap (X n) inferInstance) ∧
        (∀ δ ∈ Δ, ∀ n, Measurable (l δ n)) ∧
        (∀ δ ∈ Δ, ∀ x, l δ 0 x = 1) ∧
        (∀ δ ∈ Δ, ∀ n x, 0 ≤ l δ n x) ∧
        (∀ δ ∈ Δ, ∀ n ω, L δ n ω = l δ n (X n ω)) ∧
        ∀ δ ∈ Δ, ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
          ∫ ω in A, L δ n ω ∂P δ₀ = (P δ).real A) :=
  rfl

@[simp, grind =]
lemma isFiltrationLikelihoodRatio_iff {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ} :
    IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L ↔
      δ₀ ∈ Δ ∧
        (∀ δ ∈ Δ, IsProbabilityMeasure (P δ)) ∧
        (∀ n, ℱ n = MeasurableSpace.comap (X n) inferInstance) ∧
        (∀ δ ∈ Δ, ∀ n, Measurable (l δ n)) ∧
        (∀ δ ∈ Δ, ∀ x, l δ 0 x = 1) ∧
        (∀ δ ∈ Δ, ∀ n x, 0 ≤ l δ n x) ∧
        (∀ δ ∈ Δ, ∀ n ω, L δ n ω = l δ n (X n ω)) ∧
        ∀ δ ∈ Δ, ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
          ∫ ω in A, L δ n ω ∂P δ₀ = (P δ).real A :=
  Iff.rfl

lemma IsFiltrationLikelihoodRatio.measurable_X_filtration {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (h : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) (n : ℕ) :
    Measurable[ℱ n] (X n) := by
  rw [h.2.2.1 n]
  exact Measurable.of_comap_le le_rfl

lemma IsFiltrationLikelihoodRatio.measurable_X {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (h : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) (n : ℕ) :
    Measurable (X n) :=
  (h.measurable_X_filtration n).mono (ℱ.le n) le_rfl

lemma IsFiltrationLikelihoodRatio.stronglyAdapted {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (h : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) {δ : ℝ} (hδ : δ ∈ Δ) :
    StronglyAdapted ℱ (L δ) := fun n ↦ by
  have heq : L δ n = l δ n ∘ X n := funext (h.2.2.2.2.2.2.1 δ hδ n)
  rw [heq]
  exact ((h.2.2.2.1 δ hδ n).comp (h.measurable_X_filtration n)).stronglyMeasurable

lemma IsFiltrationLikelihoodRatio.nonneg {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (h : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) {δ : ℝ} (hδ : δ ∈ Δ) (n : ℕ) (ω : Ω) :
    0 ≤ L δ n ω := by
  rw [h.2.2.2.2.2.2.1 δ hδ n ω]
  exact h.2.2.2.2.2.1 δ hδ n (X n ω)

lemma IsFiltrationLikelihoodRatio.integrable_null {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (h : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) {δ : ℝ} (hδ : δ ∈ Δ) (n : ℕ) :
    Integrable (L δ n) (P δ₀) := by
  let _ := h.2.1 δ hδ
  have h1 : ∫ ω, L δ n ω ∂P δ₀ = 1 := by
    have huniv := h.2.2.2.2.2.2.2 δ hδ n univ (@MeasurableSet.univ Ω (ℱ n))
    simpa only [Measure.restrict_univ, probReal_univ] using huniv
  exact integrable_of_integral_eq_one h1

lemma IsFiltrationLikelihoodRatio.setLIntegral_eq {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (h : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) {δ : ℝ} (hδ : δ ∈ Δ) (n : ℕ)
    {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, ENNReal.ofReal (L δ n ω) ∂P δ₀ = P δ A := by
  let _ := h.2.1 δ hδ
  have hint : IntegrableOn (L δ n) A (P δ₀) := (h.integrable_null hδ n).integrableOn
  have hnn : 0 ≤ᵐ[(P δ₀).restrict A] L δ n := Eventually.of_forall (h.nonneg hδ n)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, h.2.2.2.2.2.2.2 δ hδ n A hA,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (P δ) A)]

lemma IsFiltrationLikelihoodRatio.map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (h : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) {δ : ℝ} (hδ : δ ∈ Δ) (n : ℕ) :
    (P δ).map (X n) = ((P δ₀).map (X n)).withDensity fun x ↦ ENNReal.ofReal (l δ n x) := by
  have hX : Measurable (X n) := h.measurable_X n
  have hl : Measurable (l δ n) := h.2.2.2.1 δ hδ n
  ext B hB
  have hA : MeasurableSet[ℱ n] (X n ⁻¹' B) := by
    rw [h.2.2.1 n]
    exact ⟨B, hB, rfl⟩
  rw [Measure.map_apply hX hB, ← h.setLIntegral_eq hδ n hA, withDensity_apply _ hB,
    ← lintegral_indicator hB fun x ↦ ENNReal.ofReal (l δ n x),
    lintegral_map (hl.ennreal_ofReal.indicator hB) hX,
    ← lintegral_indicator (ℱ.le n _ hA) fun ω ↦ ENNReal.ofReal (L δ n ω)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases hω : ω ∈ X n ⁻¹' B
  · simp [mem_preimage.1 hω, h.2.2.2.2.2.2.1 δ hδ n ω]
  · simp [show X n ω ∉ B from hω, hω]

/-- Constructor for `IsFiltrationLikelihoodRatio` from the pushforward `withDensity` identity
`(P δ).map (X n) = ((P δ₀).map (X n)).withDensity (ENNReal.ofReal ∘ l δ n)`. -/
theorem isFiltrationLikelihoodRatio_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (hδ₀ : δ₀ ∈ Δ) (hprob : ∀ δ ∈ Δ, IsProbabilityMeasure (P δ))
    (hℱ : ∀ n, ℱ n = MeasurableSpace.comap (X n) inferInstance)
    (hl_meas : ∀ δ ∈ Δ, ∀ n, Measurable (l δ n))
    (hl0 : ∀ δ ∈ Δ, ∀ x, l δ 0 x = 1)
    (hl_nn : ∀ δ ∈ Δ, ∀ n x, 0 ≤ l δ n x)
    (hL_eq : ∀ δ ∈ Δ, ∀ n ω, L δ n ω = l δ n (X n ω))
    (hmap : ∀ δ ∈ Δ, ∀ n,
      (P δ).map (X n) = ((P δ₀).map (X n)).withDensity fun x ↦ ENNReal.ofReal (l δ n x)) :
    IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L := by
  refine ⟨hδ₀, hprob, hℱ, hl_meas, hl0, hl_nn, hL_eq, fun δ hδ n A hA ↦ ?_⟩
  let _ := hprob δ hδ
  have hX : Measurable (X n) := by
    have hXℱ : Measurable[ℱ n] (X n) := by rw [hℱ n]; exact Measurable.of_comap_le le_rfl
    exact hXℱ.mono (ℱ.le n) le_rfl
  have hl : Measurable (l δ n) := hl_meas δ hδ n
  have hL_meas : Measurable (L δ n) := by
    rw [show L δ n = l δ n ∘ X n from funext (hL_eq δ hδ n)]
    exact hl.comp hX
  have hA' : MeasurableSet A := ℱ.le n A hA
  rw [hℱ n] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  have hlint : ∫⁻ ω in X n ⁻¹' B, ENNReal.ofReal (L δ n ω) ∂P δ₀ = P δ (X n ⁻¹' B) := by
    rw [← Measure.map_apply hX hB, hmap δ hδ n, withDensity_apply _ hB,
      ← lintegral_indicator hB fun x ↦ ENNReal.ofReal (l δ n x),
      lintegral_map (hl.ennreal_ofReal.indicator hB) hX,
      ← lintegral_indicator hA' fun ω ↦ ENNReal.ofReal (L δ n ω)]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ X n ⁻¹' B
    · simp [mem_preimage.1 hω, hL_eq δ hδ n ω]
    · simp [show X n ω ∉ B from hω, hω]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun ω ↦ hL_eq δ hδ n ω ▸ hl_nn δ hδ n (X n ω))
    hL_meas.aestronglyMeasurable, hlint, measureReal_def]

/-- **Simple-null test martingale theorem**: for any filtration likelihood-ratio family relative
to `δ₀ ∈ Δ` and any `δPlus ∈ Δ`, `L δPlus` is a test martingale on `(Ω, ℱ, P δ₀)`. -/
theorem isTestMartingale_of_filtrationLikelihoodRatio {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) {δPlus : ℝ} (hδPlus : δPlus ∈ Δ) :
    IsTestMartingale (L δPlus) ℱ (P δ₀) := by
  let _ := hLR.2.1 δ₀ hLR.1
  refine ⟨martingale_of_setIntegral_eq_succ (hLR.stronglyAdapted hδPlus)
    (hLR.integrable_null hδPlus) fun n A hA ↦ ?_,
    fun n ↦ Eventually.of_forall (hLR.nonneg hδPlus n), ?_⟩
  · rw [hLR.2.2.2.2.2.2.2 δPlus hδPlus n A hA,
      hLR.2.2.2.2.2.2.2 δPlus hδPlus (n + 1) A (ℱ.mono n.le_succ A hA)]
  · have h0 : L δPlus 0 = fun _ ↦ (1 : ℝ) := by
      ext ω
      rw [hLR.2.2.2.2.2.2.1 δPlus hδPlus 0 ω, hLR.2.2.2.2.1 δPlus hδPlus]
    simp [h0]

/-- Stepwise sufficient-statistic MLR condition along a filtration `ℱ`: at every transition
`n → n + 1`, `T n : Ω → ℝ` is `ℱ (n + 1)`-measurable, satisfies
`HasMLRStatistic P Δ (T n) (S n) (νT n) (fT n)`, and represents the step-`(n + 1)` likelihood ratio
`L δ (n + 1)` `P δ₀`-almost everywhere via `statLR (fT n) (S n) δ₀ δ ∘ T n`. -/
def HasStepwiseMLRSufficiency {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (P : ℝ → Measure Ω) (Δ : Set ℝ) (δ₀ : ℝ)
    (L : ℝ → ℕ → Ω → ℝ) (T : ℕ → Ω → ℝ) (S : ℕ → Set ℝ) (νT : ℕ → Measure ℝ)
    (fT : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ n, Measurable[ℱ (n + 1)] (T n)) ∧
    (∀ n, HasMLRStatistic P Δ (T n) (S n) (νT n) (fT n)) ∧
    ∀ δ ∈ Δ, ∀ n, L δ (n + 1) =ᵐ[P δ₀] fun ω ↦ statLR (fT n) (S n) δ₀ δ (T n ω)

lemma hasStepwiseMLRSufficiency_def {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (P : ℝ → Measure Ω) (Δ : Set ℝ) (δ₀ : ℝ)
    (L : ℝ → ℕ → Ω → ℝ) (T : ℕ → Ω → ℝ) (S : ℕ → Set ℝ) (νT : ℕ → Measure ℝ)
    (fT : ℕ → ℝ → ℝ → ℝ) :
    HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT =
      ((∀ n, Measurable[ℱ (n + 1)] (T n)) ∧
        (∀ n, HasMLRStatistic P Δ (T n) (S n) (νT n) (fT n)) ∧
        ∀ δ ∈ Δ, ∀ n, L δ (n + 1) =ᵐ[P δ₀] fun ω ↦ statLR (fT n) (S n) δ₀ δ (T n ω)) :=
  rfl

@[simp, grind =]
lemma hasStepwiseMLRSufficiency_iff {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ}
    {L : ℝ → ℕ → Ω → ℝ} {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ}
    {fT : ℕ → ℝ → ℝ → ℝ} :
    HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT ↔
      (∀ n, Measurable[ℱ (n + 1)] (T n)) ∧
        (∀ n, HasMLRStatistic P Δ (T n) (S n) (νT n) (fT n)) ∧
        ∀ δ ∈ Δ, ∀ n, L δ (n + 1) =ᵐ[P δ₀] fun ω ↦ statLR (fT n) (S n) δ₀ δ (T n ω) :=
  Iff.rfl

/-- Chebyshev's opposite-monotonicity covariance inequality in `ℝ≥0∞` on a probability measure `η`
concentrated on a measurable set `S`: if `r₁` is nonincreasing on `S` and `r₂` is nondecreasing on
`S` (both nonnegative and measurable), then
`∫⁻ t, r₁ t * r₂ t ∂η ≤ (∫⁻ t, r₁ t ∂η) * (∫⁻ t, r₂ t ∂η)`. -/
private lemma lintegral_mul_le_mul_lintegral_of_antitoneOn_monotoneOn {η : Measure ℝ}
    [IsProbabilityMeasure η] {S : Set ℝ} (hηS : η Sᶜ = 0)
    {r₁ r₂ : ℝ → ℝ} (hr₁_meas : Measurable r₁) (hr₂_meas : Measurable r₂)
    (hr₁_nn : ∀ t, 0 ≤ r₁ t) (hr₂_nn : ∀ t, 0 ≤ r₂ t)
    (hr₁_anti : AntitoneOn r₁ S) (hr₂_mono : MonotoneOn r₂ S) :
    ∫⁻ t, ENNReal.ofReal (r₁ t) * ENNReal.ofReal (r₂ t) ∂η ≤
      (∫⁻ t, ENNReal.ofReal (r₁ t) ∂η) * ∫⁻ t, ENNReal.ofReal (r₂ t) ∂η := by
  let R₁ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (r₁ t)
  let R₂ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (r₂ t)
  have hR₁ : Measurable R₁ := hr₁_meas.ennreal_ofReal
  have hR₂ : Measurable R₂ := hr₂_meas.ennreal_ofReal
  suffices htwo : 2 * ∫⁻ t, R₁ t * R₂ t ∂η ≤ 2 * ((∫⁻ t, R₁ t ∂η) * ∫⁻ t, R₂ t ∂η) from
    (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1 htwo
  have hae₁ : ∀ᵐ p ∂η.prod η, p.1 ∈ S := by
    rw [ae_iff, show {p : ℝ × ℝ | p.1 ∉ S} = Sᶜ ×ˢ univ by ext p; simp,
      Measure.prod_prod, hηS, zero_mul]
  have hae₂ : ∀ᵐ p ∂η.prod η, p.2 ∈ S := by
    rw [ae_iff, show {p : ℝ × ℝ | p.2 ∉ S} = univ ×ˢ Sᶜ by ext p; simp,
      Measure.prod_prod, hηS, mul_zero]
  have hpt : ∀ᵐ p ∂η.prod η,
      R₁ p.1 * R₂ p.1 + R₁ p.2 * R₂ p.2 ≤ R₁ p.1 * R₂ p.2 + R₁ p.2 * R₂ p.1 := by
    filter_upwards [hae₁, hae₂] with p hp₁ hp₂
    have hreal : r₁ p.1 * r₂ p.1 + r₁ p.2 * r₂ p.2 ≤ r₁ p.1 * r₂ p.2 + r₁ p.2 * r₂ p.1 := by
      rcases le_total p.1 p.2 with hle | hge
      · have hprod : 0 ≤ (r₁ p.1 - r₁ p.2) * (r₂ p.2 - r₂ p.1) :=
          mul_nonneg (sub_nonneg.2 (hr₁_anti hp₁ hp₂ hle)) (sub_nonneg.2 (hr₂_mono hp₁ hp₂ hle))
        linarith
      · have hprod : 0 ≤ (r₁ p.2 - r₁ p.1) * (r₂ p.1 - r₂ p.2) :=
          mul_nonneg (sub_nonneg.2 (hr₁_anti hp₂ hp₁ hge)) (sub_nonneg.2 (hr₂_mono hp₂ hp₁ hge))
        linarith
    have hof := ENNReal.ofReal_le_ofReal hreal
    rwa [ENNReal.ofReal_add (mul_nonneg (hr₁_nn _) (hr₂_nn _)) (mul_nonneg (hr₁_nn _) (hr₂_nn _)),
      ENNReal.ofReal_add (mul_nonneg (hr₁_nn _) (hr₂_nn _)) (mul_nonneg (hr₁_nn _) (hr₂_nn _)),
      ENNReal.ofReal_mul (hr₁_nn _), ENNReal.ofReal_mul (hr₁_nn _),
      ENNReal.ofReal_mul (hr₁_nn _), ENNReal.ofReal_mul (hr₁_nn _)] at hof
  have hprod_lhs : ∫⁻ p, (R₁ p.1 * R₂ p.1 + R₁ p.2 * R₂ p.2) ∂η.prod η =
      2 * ∫⁻ t, R₁ t * R₂ t ∂η := by
    have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦ R₁ p.1 * R₂ p.1) (η.prod η) :=
      ((hR₁.comp measurable_fst).mul (hR₂.comp measurable_fst)).aemeasurable
    have hm2 : AEMeasurable (fun p : ℝ × ℝ ↦ R₁ p.2 * R₂ p.2) (η.prod η) :=
      ((hR₁.comp measurable_snd).mul (hR₂.comp measurable_snd)).aemeasurable
    rw [lintegral_add_left' hm1, lintegral_prod _ hm1, lintegral_prod _ hm2]
    simp only [lintegral_const, measure_univ, mul_one, two_mul]
  have hprod_rhs : ∫⁻ p, (R₁ p.1 * R₂ p.2 + R₁ p.2 * R₂ p.1) ∂η.prod η =
      2 * ((∫⁻ t, R₁ t ∂η) * ∫⁻ t, R₂ t ∂η) := by
    have hm1 : AEMeasurable (fun p : ℝ × ℝ ↦ R₁ p.1 * R₂ p.2) (η.prod η) :=
      ((hR₁.comp measurable_fst).mul (hR₂.comp measurable_snd)).aemeasurable
    have hm2 : AEMeasurable (fun p : ℝ × ℝ ↦ R₁ p.2 * R₂ p.1) (η.prod η) :=
      ((hR₁.comp measurable_snd).mul (hR₂.comp measurable_fst)).aemeasurable
    rw [lintegral_add_left' hm1, lintegral_prod _ hm1, lintegral_prod _ hm2]
    have h1 : ∫⁻ t, ∫⁻ s, R₁ t * R₂ s ∂η ∂η = (∫⁻ t, R₁ t ∂η) * ∫⁻ s, R₂ s ∂η := by
      simp_rw [lintegral_const_mul _ hR₂]
      exact lintegral_mul_const _ hR₁
    have h2 : ∫⁻ t, ∫⁻ s, R₁ s * R₂ t ∂η ∂η = (∫⁻ t, R₁ t ∂η) * ∫⁻ s, R₂ s ∂η := by
      simp_rw [lintegral_mul_const _ hR₁]
      rw [lintegral_const_mul _ hR₂, mul_comm]
    rw [h1, h2, two_mul]
  rw [← hprod_lhs, ← hprod_rhs]
  exact lintegral_mono_ae hpt

/-- Core lower-integral supermartingale step for sufficient MLR likelihood ratios: for any
`δ ≤ δ₀ ≤ δPlus` in `Δ` and any `ℱ n`-measurable event `A`,
`∫⁻ ω in A, ENNReal.ofReal (L δPlus (n + 1) ω) ∂P δ ≤ ∫⁻ ω in A, ENNReal.ofReal (L δPlus n ω) ∂P δ`.
-/
private lemma setLIntegral_succ_le_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    {δ δPlus : ℝ} (hδ : δ ∈ Δ) (hδPlus : δPlus ∈ Δ) (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus)
    (n : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫⁻ ω in A, ENNReal.ofReal (L δPlus (n + 1) ω) ∂P δ ≤
      ∫⁻ ω in A, ENNReal.ofReal (L δPlus n ω) ∂P δ := by
  let _ := hLR.2.1 δ₀ hLR.1
  let _ := hLR.2.1 δ hδ
  have hX_meas : Measurable (X n) := hLR.measurable_X n
  have hX_succ : Measurable[ℱ (n + 1)] (X n) :=
    (hLR.measurable_X_filtration n).mono (ℱ.mono n.le_succ) le_rfl
  have hT_succ : Measurable[ℱ (n + 1)] (T n) := hSuff.1 n
  have hT_meas : Measurable (T n) := (hSuff.2.1 n).measurable
  have hMLR : HasMLRProperty Δ (S n) (νT n) (fT n) := (hSuff.2.1 n).hasMLRProperty
  let pair : Ω → β n × ℝ := fun ω ↦ (X n ω, T n ω)
  have hpair_succ : Measurable[ℱ (n + 1)] pair := hX_succ.prodMk hT_succ
  have hpair_meas : Measurable pair := hX_meas.prodMk hT_meas
  let μ₀ : Measure (β n) := (P δ₀).map (X n)
  let _ : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ, preimage_univ]; exact measure_univ⟩
  let κ₀ : Kernel (β n) ℝ := condDistrib (T n) (X n) (P δ₀)
  have hcompProd : μ₀ ⊗ₘ κ₀ = (P δ₀).map pair :=
    compProd_map_condDistrib hX_meas.aemeasurable hT_meas.aemeasurable
  -- Joint `(X n, T n)` law under any `δ' ∈ Δ` has density `statLR (fT n) (S n) δ₀ δ' ∘ Prod.snd`
  have hpair_law : ∀ δ' ∈ Δ, (P δ').map pair =
      ((P δ₀).map pair).withDensity
        fun p ↦ ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' p.2) := fun δ' hδ' ↦ by
    have hr_meas : Measurable (statLR (fT n) (S n) δ₀ δ') :=
      measurable_statLR hMLR.measurableSet (hMLR.measurable hδ') (hMLR.measurable hLR.1)
    have hr_snd : Measurable fun p : β n × ℝ ↦
        ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' p.2) :=
      (hr_meas.comp measurable_snd).ennreal_ofReal
    ext E hE
    have hpre : MeasurableSet[ℱ (n + 1)] (pair ⁻¹' E) := hpair_succ hE
    have hpre_Ω : MeasurableSet (pair ⁻¹' E) := ℱ.le (n + 1) _ hpre
    have hae_ofReal : (fun ω ↦ ENNReal.ofReal (L δ' (n + 1) ω)) =ᵐ[(P δ₀).restrict (pair ⁻¹' E)]
        fun ω ↦ ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' (T n ω)) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hSuff.2.2 δ' hδ' n] with ω hω using congrArg ENNReal.ofReal hω
    rw [Measure.map_apply hpair_meas hE, ← hLR.setLIntegral_eq hδ' (n + 1) hpre,
      lintegral_congr_ae hae_ofReal, withDensity_apply _ hE,
      ← lintegral_indicator hE fun p : β n × ℝ ↦ ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' p.2),
      lintegral_map (hr_snd.indicator hE) hpair_meas,
      ← lintegral_indicator hpre_Ω fun ω ↦ ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' (T n ω))]
    refine lintegral_congr fun ω ↦ ?_
    by_cases hω : ω ∈ pair ⁻¹' E
    · simp [mem_preimage.1 hω, pair]
    · simp [show pair ω ∉ E from hω, hω]
  -- Conditional density identification: `l δ' n x =ᵐ[μ₀] ∫⁻ t, statLR ... ∂(κ₀ x)`
  have hl_ae : ∀ δ' ∈ Δ, (fun x ↦ ENNReal.ofReal (l δ' n x)) =ᵐ[μ₀]
      fun x ↦ ∫⁻ t, ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' t) ∂(κ₀ x) := fun δ' hδ' ↦ by
    have hr_meas : Measurable (statLR (fT n) (S n) δ₀ δ') :=
      measurable_statLR hMLR.measurableSet (hMLR.measurable hδ') (hMLR.measurable hLR.1)
    have hr_snd : Measurable fun p : β n × ℝ ↦
        ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' p.2) :=
      (hr_meas.comp measurable_snd).ennreal_ofReal
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (hLR.2.2.2.1 δ' hδ' n).ennreal_ofReal
      (Measurable.lintegral_kernel_prod_right hr_snd) fun C hC _ ↦ ?_
    have hfst_map : ((P δ').map pair) (C ×ˢ univ) = ((P δ').map (X n)) C := by
      rw [Measure.map_apply hpair_meas (hC.prod MeasurableSet.univ),
        Measure.map_apply hX_meas hC]
      congr 1
      ext ω
      simp [pair]
    calc ∫⁻ x in C, ENNReal.ofReal (l δ' n x) ∂μ₀
        = (μ₀.withDensity fun x ↦ ENNReal.ofReal (l δ' n x)) C :=
          (withDensity_apply _ hC).symm
      _ = ((P δ').map (X n)) C := (hLR.map_eq_withDensity hδ' n).symm ▸ rfl
      _ = ((P δ').map pair) (C ×ˢ univ) := hfst_map.symm
      _ = ∫⁻ p in C ×ˢ univ, ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' p.2) ∂(μ₀ ⊗ₘ κ₀) := by
          rw [hpair_law δ' hδ', withDensity_apply _ (hC.prod MeasurableSet.univ), hcompProd]
      _ = ∫⁻ x in C, ∫⁻ t, ENNReal.ofReal (statLR (fT n) (S n) δ₀ δ' t) ∂(κ₀ x) ∂μ₀ := by
          simpa only [Measure.restrict_univ] using
            Measure.setLIntegral_compProd hr_snd hC MeasurableSet.univ
  -- `κ₀ x` is concentrated on `S n` for `μ₀`-a.e. `x`
  have hκ_supp : ∀ᵐ x ∂μ₀, κ₀ x (S n)ᶜ = 0 := by
    refine (lintegral_eq_zero_iff (κ₀.measurable_coe hMLR.measurableSet.compl)).1 ?_
    rw [← Measure.bind_apply hMLR.measurableSet.compl κ₀.aemeasurable]
    change (κ₀ ∘ₘ μ₀) (S n)ᶜ = 0
    rw [condDistrib_comp_map hX_meas.aemeasurable hT_meas.aemeasurable]
    exact (hSuff.2.1 n).map_compl_eq_zero hLR.1
  -- `P δ` is absolutely continuous with respect to `P δ₀` on `ℱ (n + 1)`
  have hLPlus_ae_δ : (fun ω ↦ ENNReal.ofReal (L δPlus (n + 1) ω)) =ᵐ[P δ]
      fun ω ↦ ENNReal.ofReal (statLR (fT n) (S n) δ₀ δPlus (T n ω)) := by
    let N : Set Ω := {ω | L δPlus (n + 1) ω ≠ statLR (fT n) (S n) δ₀ δPlus (T n ω)}
    have hrPlus : Measurable (statLR (fT n) (S n) δ₀ δPlus) :=
      measurable_statLR hMLR.measurableSet (hMLR.measurable hδPlus) (hMLR.measurable hLR.1)
    have hN_meas : MeasurableSet[ℱ (n + 1)] N :=
      measurableSet_eq_fun (hLR.stronglyAdapted hδPlus (n + 1)).measurable (hrPlus.comp hT_succ)
        |>.compl
    have hN0 : P δ₀ N = 0 := ae_iff.1 (hSuff.2.2 δPlus hδPlus n)
    have hNδ : P δ N = 0 := by
      rw [← hLR.setLIntegral_eq hδ (n + 1) hN_meas, Measure.restrict_eq_zero.2 hN0,
        lintegral_zero_measure]
    refine Filter.Eventually.mono (ae_iff.2 hNδ) fun ω hω ↦ ?_
    exact congrArg ENNReal.ofReal hω
  -- Unpack `A = X n ⁻¹' B`
  have hA_Ω : MeasurableSet A := ℱ.le n A hA
  rw [hLR.2.2.1 n] at hA
  obtain ⟨B, hB, rfl⟩ := hA
  let rδ := statLR (fT n) (S n) δ₀ δ
  let rPlus := statLR (fT n) (S n) δ₀ δPlus
  have hrδ_meas : Measurable rδ :=
    measurable_statLR hMLR.measurableSet (hMLR.measurable hδ) (hMLR.measurable hLR.1)
  have hrPlus_meas : Measurable rPlus :=
    measurable_statLR hMLR.measurableSet (hMLR.measurable hδPlus) (hMLR.measurable hLR.1)
  have hrδ_snd : Measurable fun p : β n × ℝ ↦ ENNReal.ofReal (rδ p.2) :=
    (hrδ_meas.comp measurable_snd).ennreal_ofReal
  have hrPlus_snd : Measurable fun p : β n × ℝ ↦ ENNReal.ofReal (rPlus p.2) :=
    (hrPlus_meas.comp measurable_snd).ennreal_ofReal
  -- Compute LHS via `(P δ).map pair` and Tonelli
  have hlhs : ∫⁻ ω in X n ⁻¹' B, ENNReal.ofReal (L δPlus (n + 1) ω) ∂P δ =
      ∫⁻ x in B, ∫⁻ t, ENNReal.ofReal (rδ t) * ENNReal.ofReal (rPlus t) ∂(κ₀ x) ∂μ₀ := by
    have h1 : ∫⁻ ω in X n ⁻¹' B, ENNReal.ofReal (L δPlus (n + 1) ω) ∂P δ =
        ∫⁻ ω in X n ⁻¹' B, ENNReal.ofReal (rPlus (T n ω)) ∂P δ :=
      lintegral_congr_ae (ae_restrict_of_ae hLPlus_ae_δ)
    rw [h1, ← lintegral_indicator hA_Ω fun ω ↦ ENNReal.ofReal (rPlus (T n ω))]
    have hind_eq : ∀ ω, (X n ⁻¹' B).indicator (fun ω' ↦ ENNReal.ofReal (rPlus (T n ω'))) ω =
        ((B ×ˢ univ).indicator fun p : β n × ℝ ↦ ENNReal.ofReal (rPlus p.2)) (pair ω) := fun ω ↦ by
      by_cases hω : X n ω ∈ B <;> simp [hω, pair]
    simp_rw [hind_eq]
    rw [← lintegral_map (hrPlus_snd.indicator (hB.prod MeasurableSet.univ)) hpair_meas,
      hpair_law δ hδ, lintegral_indicator (hB.prod MeasurableSet.univ)
      fun p : β n × ℝ ↦ ENNReal.ofReal (rPlus p.2)]
    change (∫⁻ a in B ×ˢ univ, ENNReal.ofReal (rPlus a.2)
        ∂((P δ₀).map pair).withDensity fun p ↦ ENNReal.ofReal (rδ p.2)) = _
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hrδ_snd hrPlus_snd
        (hB.prod MeasurableSet.univ), ← hcompProd]
    simpa only [Measure.restrict_univ, Pi.mul_apply] using
      Measure.setLIntegral_compProd (hrδ_snd.mul hrPlus_snd) hB MeasurableSet.univ
  -- Compute RHS via `(P δ).map (X n)` and `hl_ae`
  have hrhs : ∫⁻ ω in X n ⁻¹' B, ENNReal.ofReal (L δPlus n ω) ∂P δ =
      ∫⁻ x in B, (∫⁻ t, ENNReal.ofReal (rδ t) ∂(κ₀ x)) *
        (∫⁻ t, ENNReal.ofReal (rPlus t) ∂(κ₀ x)) ∂μ₀ := by
    have hlPlus_meas : Measurable (l δPlus n) := hLR.2.2.2.1 δPlus hδPlus n
    have hlδ_meas : Measurable (l δ n) := hLR.2.2.2.1 δ hδ n
    rw [← lintegral_indicator hA_Ω fun ω ↦ ENNReal.ofReal (L δPlus n ω)]
    have hind_eq : ∀ ω, (X n ⁻¹' B).indicator (fun ω' ↦ ENNReal.ofReal (L δPlus n ω')) ω =
        (B.indicator fun x ↦ ENNReal.ofReal (l δPlus n x)) (X n ω) := fun ω ↦ by
      by_cases hω : X n ω ∈ B
      · simp [hω, hLR.2.2.2.2.2.2.1 δPlus hδPlus n ω]
      · simp [hω]
    simp_rw [hind_eq]
    rw [← lintegral_map (hlPlus_meas.ennreal_ofReal.indicator hB) hX_meas,
      hLR.map_eq_withDensity hδ n, lintegral_indicator hB fun x ↦ ENNReal.ofReal (l δPlus n x),
      setLIntegral_withDensity_eq_setLIntegral_mul _ hlδ_meas.ennreal_ofReal
      hlPlus_meas.ennreal_ofReal hB]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hl_ae δ hδ, hl_ae δPlus hδPlus] with x hxδ hxPlus
    simp only [Pi.mul_apply, hxδ, hxPlus]
    dsimp only [rδ, rPlus]
  -- Apply Chebyshev's inequality fiberwise on `κ₀ x`
  rw [hlhs, hrhs]
  refine lintegral_mono_ae (ae_restrict_of_ae ?_)
  filter_upwards [hκ_supp] with x hx_supp
  exact lintegral_mul_le_mul_lintegral_of_antitoneOn_monotoneOn
    hx_supp hrδ_meas hrPlus_meas
    (statLR_nonneg hMLR hLR.1 hδ) (statLR_nonneg hMLR hLR.1 hδPlus)
    (antitoneOn_statLR hMLR hδ hLR.1 hle₀) (monotoneOn_statLR hMLR hLR.1 hδPlus hlePlus)

/-- **General filtration sufficiency-MLR supermartingale theorem**: if `L` is a filtration
likelihood-ratio family relative to `δ₀ ∈ Δ` with stepwise sufficient MLR statistics, then for
every composite-null parameter `δ ∈ Δ` and alternative parameter `δPlus ∈ Δ` satisfying
`δ ≤ δ₀ ≤ δPlus`, `L δPlus` is a test supermartingale on `(Ω, ℱ, P δ)`. -/
theorem isTestSupermartingale_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    {δ δPlus : ℝ} (hδ : δ ∈ Δ) (hδPlus : δPlus ∈ Δ) (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    IsTestSupermartingale (L δPlus) ℱ (P δ) := by
  let _ := hLR.2.1 δ hδ
  have hL0 : L δPlus 0 = fun _ ↦ (1 : ℝ) := by
    ext ω
    rw [hLR.2.2.2.2.2.2.1 δPlus hδPlus 0 ω, hLR.2.2.2.2.1 δPlus hδPlus]
  have hlint_le_one : ∀ n, ∫⁻ ω, ENNReal.ofReal (L δPlus n ω) ∂P δ ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp [hL0]
    | succ k ih =>
      have hstep := setLIntegral_succ_le_of_sufficient_mlr hLR hSuff hδ hδPlus hle₀ hlePlus k
        (@MeasurableSet.univ Ω (ℱ k))
      have hstep' : ∫⁻ ω, ENNReal.ofReal (L δPlus (k + 1) ω) ∂P δ ≤
          ∫⁻ ω, ENNReal.ofReal (L δPlus k ω) ∂P δ := by
        simpa only [Measure.restrict_univ] using hstep
      exact hstep'.trans ih
  have hint : ∀ n, Integrable (L δPlus n) (P δ) := fun n ↦ by
    have hm : Measurable (L δPlus n) :=
      (hLR.stronglyAdapted hδPlus n).measurable.mono (ℱ.le n) le_rfl
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have henorm : ∀ ω, ‖L δPlus n ω‖ₑ = ENNReal.ofReal (L δPlus n ω) := fun ω ↦
      Real.eNorm_eq_ofReal (hLR.nonneg hδPlus n ω)
    rw [hasFiniteIntegral_def]
    simpa only [henorm] using (hlint_le_one n).trans_lt ENNReal.one_lt_top
  refine ⟨supermartingale_of_setIntegral_succ_le (hLR.stronglyAdapted hδPlus) hint
    fun n A hA ↦ ?_,
    fun n ↦ Eventually.of_forall (hLR.nonneg hδPlus n), ?_⟩
  · have hm_n : Measurable (L δPlus n) :=
      (hLR.stronglyAdapted hδPlus n).measurable.mono (ℱ.le n) le_rfl
    have hm_succ : Measurable (L δPlus (n + 1)) :=
      (hLR.stronglyAdapted hδPlus (n + 1)).measurable.mono (ℱ.le (n + 1)) le_rfl
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hLR.nonneg hδPlus (n + 1)))
      hm_succ.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hLR.nonneg hδPlus n))
      hm_n.aestronglyMeasurable]
    have hfin : ∫⁻ ω in A, ENNReal.ofReal (L δPlus n ω) ∂P δ ≠ ⊤ :=
      ((setLIntegral_le_lintegral A _).trans (hlint_le_one n)).trans_lt ENNReal.one_lt_top |>.ne
    exact ENNReal.toReal_mono hfin
      (setLIntegral_succ_le_of_sufficient_mlr hLR hSuff hδ hδPlus hle₀ hlePlus n hA)
  · simp [hL0]

/-- Under the hypotheses of `isTestSupermartingale_of_sufficient_mlr`, `L δPlus` is an e-process
on `(Ω, ℱ, P δ)` for every `δ ≤ δ₀ ≤ δPlus` in `Δ`. -/
theorem isEProcess_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    {δ δPlus : ℝ} (hδ : δ ∈ Δ) (hδPlus : δPlus ∈ Δ) (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    IsEProcess (L δPlus) ℱ (P δ) := by
  let _ := hLR.2.1 δ hδ
  exact (isTestSupermartingale_of_sufficient_mlr hLR hSuff hδ hδPlus hle₀ hlePlus).isEProcess

/-- **Optional-stopping Type-I error bound** for one-sided tests with sufficient MLR statistics:
for every `ℱ`-stopping time `τ` and significance level `0 < α`,
`(P δ).real {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue (L δPlus) τ ω} ≤ α` whenever `δ ≤ δ₀ ≤ δPlus`. -/
theorem measureReal_stoppedValue_ge_le_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    {δ δPlus : ℝ} (hδ : δ ∈ Δ) (hδPlus : δPlus ∈ Δ) (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 < α) :
    (P δ).real {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue (L δPlus) τ ω} ≤ α := by
  let _ := hLR.2.1 δ hδ
  have hE := (isEProcess_of_sufficient_mlr hLR hSuff hδ hδPlus hle₀ hlePlus)
    |>.isEVariable_stoppedValue_indicator hτ
  have hset : {ω | τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue (L δPlus) τ ω} =
      {ω | 1 / α ≤ ({x | τ x ≠ ⊤}.indicator (stoppedValue (L δPlus) τ)) ω} := by
    ext ω
    by_cases htop : τ ω = ⊤
    · have hlhs : ¬(τ ω ≠ ⊤ ∧ 1 / α ≤ stoppedValue (L δPlus) τ ω) := by simp [htop]
      have hrhs : ¬(1 / α ≤ ({x | τ x ≠ ⊤}.indicator (stoppedValue (L δPlus) τ)) ω) := by
        rw [indicator_of_notMem (by simp [htop])]
        exact not_le_of_gt (one_div_pos.2 hα)
      exact iff_of_false hlhs hrhs
    · simp [htop]
  rw [hset]
  exact hE.measureReal_one_div_le hα

/-- **Time-uniform Ville Type-I error bound** for one-sided tests with sufficient MLR statistics:
for every significance level `0 < α`, `(P δ).real {ω | ∃ n, 1 / α ≤ L δPlus n ω} ≤ α` whenever
`δ ≤ δ₀ ≤ δPlus`. -/
theorem measureReal_exists_ge_le_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Type*} [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    {δ δPlus : ℝ} (hδ : δ ∈ Δ) (hδPlus : δPlus ∈ Δ) (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus)
    {α : ℝ} (hα : 0 < α) :
    (P δ).real {ω | ∃ n : ℕ, 1 / α ≤ L δPlus n ω} ≤ α :=
  (isEProcess_of_sufficient_mlr hLR hSuff hδ hδPlus hle₀ hlePlus).measureReal_exists_one_div_le hα

end FiltrationEngine

end Papers.arxiv_2502_04208

end
