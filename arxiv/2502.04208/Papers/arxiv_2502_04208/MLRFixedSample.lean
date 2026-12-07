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

public import PaperLib.Probability.Coupling.StochasticOrder
public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Monotone Likelihood Ratio Property and Fixed-Sample One-Sided E-Variables

This module formalizes Definition 1, Proposition 2, and Appendix A of Grünwald and Koolen
(`arXiv:2502.04208v2`) under standard Lean axioms:

1. **Monotone likelihood ratio property and statistic likelihood ratios**: `HasMLRProperty`,
   `HasMLRStatistic`, and `statLR`, together with positivity, monotonicity/antitonicity on the
   common support, Radon–Nikodym density change `withDensity_statLR_eq`, and the degenerate
   constant-zero helper `hasMLRStatistic_const_zero`.
2. **Stochastic dominance and expectation monotonicity**:
   `isLikelihoodRatioDominated_of_hasMLRProperty`,
   `isStochasticallyDominated_withDensity_of_hasMLRProperty`,
   `isStochasticallyDominated_of_hasMLRStatistic`,
   `monotoneOn_integral_of_hasMLRStatistic_monotoneOn`, and
   `monotoneOn_integral_of_hasMLRStatistic`.
3. **Fixed-sample one-sided e-variable theorem**: `lintegral_statLR_eq_one`,
   `integral_statLR_eq_one`, `lintegral_statLR_le_one_of_mlr`, `isEVariable_statLR_of_mlr`, and
   `integral_statLR_le_one_of_mlr`.
4. **Gaussian location family MLR verification**: `hasMLRProperty_gaussianPDFReal` and
   `hasMLRStatistic_id_gaussianReal`.

## Main declarations

- `Papers.arxiv_2502_04208.HasMLRProperty`,
  `Papers.arxiv_2502_04208.HasMLRStatistic`,
  `Papers.arxiv_2502_04208.statLR`.
- `Papers.arxiv_2502_04208.isLikelihoodRatioDominated_of_hasMLRProperty`,
  `Papers.arxiv_2502_04208.isStochasticallyDominated_withDensity_of_hasMLRProperty`,
  `Papers.arxiv_2502_04208.isStochasticallyDominated_of_hasMLRStatistic`,
  `Papers.arxiv_2502_04208.monotoneOn_integral_of_hasMLRStatistic_monotoneOn`,
  `Papers.arxiv_2502_04208.monotoneOn_integral_of_hasMLRStatistic`.
- `Papers.arxiv_2502_04208.lintegral_statLR_eq_one`,
  `Papers.arxiv_2502_04208.integral_statLR_eq_one`,
  `Papers.arxiv_2502_04208.lintegral_statLR_le_one_of_mlr`,
  `Papers.arxiv_2502_04208.isEVariable_statLR_of_mlr`,
  `Papers.arxiv_2502_04208.integral_statLR_le_one_of_mlr`,
  `Papers.arxiv_2502_04208.hasMLRStatistic_const_zero`.
- `Papers.arxiv_2502_04208.hasMLRProperty_gaussianPDFReal`,
  `Papers.arxiv_2502_04208.hasMLRStatistic_id_gaussianReal`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`):

- `\label{def:mlr}` (Definition 1): `HasMLRProperty`, `HasMLRStatistic`, `statLR`.
- `\label{prop:monotoneb}` and `\label{appx:proofs}` (Proposition 2 and Appendix A):
  `isLikelihoodRatioDominated_of_hasMLRProperty`,
  `isStochasticallyDominated_withDensity_of_hasMLRProperty`,
  `isStochasticallyDominated_of_hasMLRStatistic`,
  `monotoneOn_integral_of_hasMLRStatistic_monotoneOn`,
  `monotoneOn_integral_of_hasMLRStatistic`, `lintegral_statLR_eq_one`, `integral_statLR_eq_one`,
  `lintegral_statLR_le_one_of_mlr`, `isEVariable_statLR_of_mlr`, `integral_statLR_le_one_of_mlr`.
-/

@[expose] public section

open Filter Function Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

section MLRProperty

/-- A family of real densities `f : ℝ → ℝ → ℝ` indexed by `Δ : Set ℝ` relative to a reference
measure `ν : Measure ℝ` with common support `S : Set ℝ` satisfies the **monotone likelihood ratio
(MLR) property** if `S` is measurable, each `f δ` (`δ ∈ Δ`) is measurable, strictly positive on
`S`, zero outside `S`, and integrates to a probability measure under `ν`, and for all `δ₀, δPlus`
in `Δ` with `δ₀ ≤ δPlus`, the density ratio `t ↦ f δPlus t / f δ₀ t` is nondecreasing on `S`. -/
def HasMLRProperty (Δ : Set ℝ) (S : Set ℝ) (ν : Measure ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  MeasurableSet S ∧
    (∀ δ ∈ Δ, Measurable (f δ)) ∧
    (∀ δ ∈ Δ, ∀ t ∈ S, 0 < f δ t) ∧
    (∀ δ ∈ Δ, ∀ t ∉ S, f δ t = 0) ∧
    (∀ δ ∈ Δ, IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f δ t))) ∧
    ∀ ⦃δ₀ : ℝ⦄, δ₀ ∈ Δ → ∀ ⦃δPlus : ℝ⦄, δPlus ∈ Δ → δ₀ ≤ δPlus →
      MonotoneOn (fun t ↦ f δPlus t / f δ₀ t) S

lemma hasMLRProperty_def (Δ : Set ℝ) (S : Set ℝ) (ν : Measure ℝ) (f : ℝ → ℝ → ℝ) :
    HasMLRProperty Δ S ν f =
      (MeasurableSet S ∧
        (∀ δ ∈ Δ, Measurable (f δ)) ∧
        (∀ δ ∈ Δ, ∀ t ∈ S, 0 < f δ t) ∧
        (∀ δ ∈ Δ, ∀ t ∉ S, f δ t = 0) ∧
        (∀ δ ∈ Δ, IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f δ t))) ∧
        ∀ ⦃δ₀ : ℝ⦄, δ₀ ∈ Δ → ∀ ⦃δPlus : ℝ⦄, δPlus ∈ Δ → δ₀ ≤ δPlus →
          MonotoneOn (fun t ↦ f δPlus t / f δ₀ t) S) :=
  rfl

@[simp, grind =]
lemma hasMLRProperty_iff {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ} :
    HasMLRProperty Δ S ν f ↔
      MeasurableSet S ∧
        (∀ δ ∈ Δ, Measurable (f δ)) ∧
        (∀ δ ∈ Δ, ∀ t ∈ S, 0 < f δ t) ∧
        (∀ δ ∈ Δ, ∀ t ∉ S, f δ t = 0) ∧
        (∀ δ ∈ Δ, IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f δ t))) ∧
        ∀ ⦃δ₀ : ℝ⦄, δ₀ ∈ Δ → ∀ ⦃δPlus : ℝ⦄, δPlus ∈ Δ → δ₀ ≤ δPlus →
          MonotoneOn (fun t ↦ f δPlus t / f δ₀ t) S :=
  Iff.rfl

lemma HasMLRProperty.measurableSet {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) : MeasurableSet S :=
  h.1

lemma HasMLRProperty.measurable {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ : ℝ} (hδ : δ ∈ Δ) : Measurable (f δ) :=
  h.2.1 δ hδ

lemma HasMLRProperty.pos_of_mem {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ : ℝ} (hδ : δ ∈ Δ) {t : ℝ} (ht : t ∈ S) : 0 < f δ t :=
  h.2.2.1 δ hδ t ht

lemma HasMLRProperty.eq_zero_of_notMem {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ : ℝ} (hδ : δ ∈ Δ) {t : ℝ} (ht : t ∉ S) : f δ t = 0 :=
  h.2.2.2.1 δ hδ t ht

lemma HasMLRProperty.isProbabilityMeasure {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ : ℝ} (hδ : δ ∈ Δ) :
    IsProbabilityMeasure (ν.withDensity fun t ↦ ENNReal.ofReal (f δ t)) :=
  h.2.2.2.2.1 δ hδ

lemma HasMLRProperty.monotoneOn_div {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ)
    (hle : δ₀ ≤ δPlus) : MonotoneOn (fun t ↦ f δPlus t / f δ₀ t) S :=
  h.2.2.2.2.2 hδ₀ hδPlus hle

lemma HasMLRProperty.nonneg {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ : ℝ} (hδ : δ ∈ Δ) (t : ℝ) : 0 ≤ f δ t := by
  by_cases ht : t ∈ S
  · exact (h.pos_of_mem hδ ht).le
  · simp [h.eq_zero_of_notMem hδ ht]

lemma HasMLRProperty.withDensity_compl_eq_zero {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ}
    {f : ℝ → ℝ → ℝ} (h : HasMLRProperty Δ S ν f) {δ : ℝ} (hδ : δ ∈ Δ) :
    (ν.withDensity fun t ↦ ENNReal.ofReal (f δ t)) Sᶜ = 0 := by
  rw [withDensity_apply _ h.measurableSet.compl]
  have hzero : ∀ t ∈ Sᶜ, ENNReal.ofReal (f δ t) = 0 := fun t ht ↦ by
    simp [h.eq_zero_of_notMem hδ ht]
  rw [setLIntegral_congr_fun h.measurableSet.compl hzero, lintegral_zero]

/-- A real-valued statistic `T : Ω → ℝ` under a statistical model `P : ℝ → Measure Ω` on `Δ`
satisfies `HasMLRStatistic` with common support `S`, reference measure `ν`, and density family `f`
if `T` is measurable, `HasMLRProperty Δ S ν f` holds, and `(P δ).map T` has `ν`-density `f δ` for
every `δ ∈ Δ`. -/
def HasMLRStatistic {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω) (Δ : Set ℝ)
    (T : Ω → ℝ) (S : Set ℝ) (ν : Measure ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  Measurable T ∧ HasMLRProperty Δ S ν f ∧
    ∀ δ ∈ Δ, (P δ).map T = ν.withDensity fun t ↦ ENNReal.ofReal (f δ t)

lemma hasMLRStatistic_def {Ω : Type*} [MeasurableSpace Ω] (P : ℝ → Measure Ω) (Δ : Set ℝ)
    (T : Ω → ℝ) (S : Set ℝ) (ν : Measure ℝ) (f : ℝ → ℝ → ℝ) :
    HasMLRStatistic P Δ T S ν f =
      (Measurable T ∧ HasMLRProperty Δ S ν f ∧
        ∀ δ ∈ Δ, (P δ).map T = ν.withDensity fun t ↦ ENNReal.ofReal (f δ t)) :=
  rfl

@[simp, grind =]
lemma hasMLRStatistic_iff {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ} :
    HasMLRStatistic P Δ T S ν f ↔
      Measurable T ∧ HasMLRProperty Δ S ν f ∧
        ∀ δ ∈ Δ, (P δ).map T = ν.withDensity fun t ↦ ENNReal.ofReal (f δ t) :=
  Iff.rfl

lemma HasMLRStatistic.measurable {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) : Measurable T :=
  h.1

lemma HasMLRStatistic.hasMLRProperty {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) : HasMLRProperty Δ S ν f :=
  h.2.1

lemma HasMLRStatistic.map_eq {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ : ℝ} (hδ : δ ∈ Δ) :
    (P δ).map T = ν.withDensity fun t ↦ ENNReal.ofReal (f δ t) :=
  h.2.2 δ hδ

lemma HasMLRStatistic.map_compl_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ : ℝ} (hδ : δ ∈ Δ) :
    ((P δ).map T) Sᶜ = 0 := by
  rw [h.map_eq hδ]
  exact h.hasMLRProperty.withDensity_compl_eq_zero hδ

lemma HasMLRStatistic.ae_mem {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ : ℝ} (hδ : δ ∈ Δ) :
    ∀ᵐ ω ∂P δ, T ω ∈ S := by
  rw [ae_iff]
  change P δ (T ⁻¹' Sᶜ) = 0
  rw [← Measure.map_apply h.measurable h.hasMLRProperty.measurableSet.compl]
  exact h.map_compl_eq_zero hδ

/-- Likelihood ratio of a statistic density `f δPlus` relative to `f δ₀` on the common support
`S : Set ℝ`, set to `0` outside `S`. -/
noncomputable def statLR (f : ℝ → ℝ → ℝ) (S : Set ℝ) (δ₀ δPlus t : ℝ) : ℝ :=
  S.indicator (fun s ↦ f δPlus s / f δ₀ s) t

lemma statLR_def (f : ℝ → ℝ → ℝ) (S : Set ℝ) (δ₀ δPlus t : ℝ) :
    statLR f S δ₀ δPlus t = S.indicator (fun s ↦ f δPlus s / f δ₀ s) t :=
  rfl

@[simp, grind =]
lemma statLR_of_mem {f : ℝ → ℝ → ℝ} {S : Set ℝ} {δ₀ δPlus t : ℝ} (ht : t ∈ S) :
    statLR f S δ₀ δPlus t = f δPlus t / f δ₀ t :=
  Set.indicator_of_mem ht _

@[simp, grind =]
lemma statLR_of_notMem {f : ℝ → ℝ → ℝ} {S : Set ℝ} {δ₀ δPlus t : ℝ} (ht : t ∉ S) :
    statLR f S δ₀ δPlus t = 0 :=
  Set.indicator_of_notMem ht _

/-- Measurability of `statLR` when `S` and the component densities are measurable. -/
lemma measurable_statLR {f : ℝ → ℝ → ℝ} {S : Set ℝ} {δ₀ δPlus : ℝ}
    (hS : MeasurableSet S) (hfPlus : Measurable (f δPlus)) (hf₀ : Measurable (f δ₀)) :
    Measurable (statLR f S δ₀ δPlus) :=
  (hfPlus.div hf₀).indicator hS

/-- Nonnegativity of `statLR` under `HasMLRProperty`. -/
lemma statLR_nonneg {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) (t : ℝ) :
    0 ≤ statLR f S δ₀ δPlus t := by
  by_cases ht : t ∈ S
  · rw [statLR_of_mem ht]
    exact div_nonneg (h.nonneg hδPlus t) (h.nonneg hδ₀ t)
  · simp [ht]

/-- Strict positivity of `statLR` on the common support `S` under `HasMLRProperty`. -/
lemma statLR_pos_of_mem {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ)
    {t : ℝ} (ht : t ∈ S) : 0 < statLR f S δ₀ δPlus t := by
  rw [statLR_of_mem ht]
  exact div_pos (h.pos_of_mem hδPlus ht) (h.pos_of_mem hδ₀ ht)

/-- Under `HasMLRProperty`, `statLR f S δ₀ δPlus` is nondecreasing on `S` when `δ₀ ≤ δPlus`. -/
lemma monotoneOn_statLR {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ)
    (hle : δ₀ ≤ δPlus) : MonotoneOn (statLR f S δ₀ δPlus) S := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [statLR_of_mem ht₁, statLR_of_mem ht₂]
  exact h.monotoneOn_div hδ₀ hδPlus hle ht₁ ht₂ ht₁₂

/-- Under `HasMLRProperty`, `statLR f S δ₀ δ` is nonincreasing on `S` when `δ ≤ δ₀`. -/
lemma antitoneOn_statLR {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ δ₀ : ℝ} (hδ : δ ∈ Δ) (hδ₀ : δ₀ ∈ Δ)
    (hle : δ ≤ δ₀) : AntitoneOn (statLR f S δ₀ δ) S := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [statLR_of_mem ht₁, statLR_of_mem ht₂]
  have hmono := h.monotoneOn_div hδ hδ₀ hle ht₁ ht₂ ht₁₂
  have hpos₁ : 0 < f δ₀ t₁ / f δ t₁ := div_pos (h.pos_of_mem hδ₀ ht₁) (h.pos_of_mem hδ ht₁)
  simpa only [inv_div] using inv_anti₀ hpos₁ hmono

/-- Radon–Nikodym change of density between `f δ₀` and `f δ` via `statLR`. -/
lemma withDensity_statLR_eq {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRProperty Δ S ν f) {δ₀ δ : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδ : δ ∈ Δ) :
    (ν.withDensity fun t ↦ ENNReal.ofReal (f δ₀ t)).withDensity
        (fun t ↦ ENNReal.ofReal (statLR f S δ₀ δ t)) =
      ν.withDensity fun t ↦ ENNReal.ofReal (f δ t) := by
  rw [← MeasureTheory.withDensity_mul _ (h.measurable hδ₀).ennreal_ofReal
    (measurable_statLR h.measurableSet (h.measurable hδ) (h.measurable hδ₀)).ennreal_ofReal]
  congr 1
  ext t
  by_cases ht : t ∈ S
  · rw [Pi.mul_apply, statLR_of_mem ht, ← ENNReal.ofReal_mul (h.nonneg hδ₀ t),
      mul_div_cancel₀ _ (h.pos_of_mem hδ₀ ht).ne']
  · simp [ht, h.eq_zero_of_notMem hδ₀ ht, h.eq_zero_of_notMem hδ ht]

/-- Under `HasMLRStatistic`, the law of `T` under `P δ` has Radon–Nikodym density `statLR f S δ₀ δ`
with respect to the law of `T` under `P δ₀`. -/
lemma HasMLRStatistic.map_eq_withDensity_statLR {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ₀ δ : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδ : δ ∈ Δ) :
    (P δ).map T = ((P δ₀).map T).withDensity fun t ↦ ENNReal.ofReal (statLR f S δ₀ δ t) := by
  rw [h.map_eq hδ, h.map_eq hδ₀, (withDensity_statLR_eq h.hasMLRProperty hδ₀ hδ).symm]

/-- `HasMLRProperty` implies likelihood-ratio dominance `IsLikelihoodRatioDominated (f δ₁) (f δ₂)`
whenever `δ₁ ≤ δ₂` in `Δ`. -/
theorem isLikelihoodRatioDominated_of_hasMLRProperty {Δ : Set ℝ} {S : Set ℝ} {ν : Measure ℝ}
    {f : ℝ → ℝ → ℝ} (h : HasMLRProperty Δ S ν f) {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Δ) (hδ₂ : δ₂ ∈ Δ)
    (hle : δ₁ ≤ δ₂) : IsLikelihoodRatioDominated (f δ₁) (f δ₂) :=
  isLikelihoodRatioDominated_of_monotoneOn_div
    (h.nonneg hδ₁) (h.nonneg hδ₂)
    (fun _ ht ↦ h.eq_zero_of_notMem hδ₁ ht) (fun _ ht ↦ h.eq_zero_of_notMem hδ₂ ht)
    (fun _ ht ↦ h.pos_of_mem hδ₁ ht) (h.monotoneOn_div hδ₁ hδ₂ hle)

/-- `HasMLRProperty` implies first-order stochastic dominance of the `ν`-weighted probability
measures whenever `δ₁ ≤ δ₂` in `Δ`. -/
theorem isStochasticallyDominated_withDensity_of_hasMLRProperty {Δ : Set ℝ} {S : Set ℝ}
    {ν : Measure ℝ} {f : ℝ → ℝ → ℝ} (h : HasMLRProperty Δ S ν f) {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ ∈ Δ) (hδ₂ : δ₂ ∈ Δ) (hle : δ₁ ≤ δ₂) :
    IsStochasticallyDominated (ν.withDensity fun t ↦ ENNReal.ofReal (f δ₁ t))
      (ν.withDensity fun t ↦ ENNReal.ofReal (f δ₂ t)) := by
  let _ := h.isProbabilityMeasure hδ₁
  let _ := h.isProbabilityMeasure hδ₂
  exact (isLikelihoodRatioDominated_of_hasMLRProperty h hδ₁ hδ₂ hle)
    |>.isStochasticallyDominated_withDensity (h.measurable hδ₁) (h.measurable hδ₂)
      (by rw [measure_univ, measure_univ])

/-- `HasMLRStatistic` implies first-order stochastic dominance between the pushforward laws of `T`
under `P δ₁` and `P δ₂` whenever `δ₁ ≤ δ₂` in `Δ`. -/
theorem isStochasticallyDominated_of_hasMLRStatistic {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Δ) (hδ₂ : δ₂ ∈ Δ)
    (hle : δ₁ ≤ δ₂) : IsStochasticallyDominated ((P δ₁).map T) ((P δ₂).map T) := by
  rw [h.map_eq hδ₁, h.map_eq hδ₂]
  exact isStochasticallyDominated_withDensity_of_hasMLRProperty h.hasMLRProperty hδ₁ hδ₂ hle

private lemma lintegral_le_of_isStochasticallyDominated_of_monotoneOn {μ η : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (hst : IsStochasticallyDominated μ η)
    {S : Set ℝ} (hS : MeasurableSet S) (hμS : μ Sᶜ = 0) (hηS : η Sᶜ = 0)
    {g : ℝ → ℝ≥0∞} (hg_meas : Measurable g)
    (hg_mono : ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≤ y → g x ≤ g y) :
    ∫⁻ x, g x ∂μ ≤ ∫⁻ y, g y ∂η := by
  obtain ⟨π, hπ⟩ := (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μ η).2 hst
  rw [← hπ.isCoupling.measurePreserving_fst.map_eq, ← hπ.isCoupling.measurePreserving_snd.map_eq,
    lintegral_map hg_meas measurable_fst, lintegral_map hg_meas measurable_snd]
  have hae₁ : ∀ᵐ z ∂π, z.1 ∈ S := by
    rw [ae_iff, show {z : ℝ × ℝ | z.1 ∉ S} = Sᶜ ×ˢ univ by ext z; simp,
      hπ.isCoupling.measure_prod_univ hS.compl, hμS]
  have hae₂ : ∀ᵐ z ∂π, z.2 ∈ S := by
    rw [ae_iff, show {z : ℝ × ℝ | z.2 ∉ S} = univ ×ˢ Sᶜ by ext z; simp,
      hπ.isCoupling.measure_univ_prod hS.compl, hηS]
  refine lintegral_mono_ae ?_
  filter_upwards [hae₁, hae₂, hπ.ae_le] with z hz₁ hz₂ hle
  exact hg_mono hz₁ hz₂ hle

/-- **Expectation monotonicity under the monotone likelihood ratio property**: if `T` satisfies
`HasMLRStatistic P Δ T S ν f` and `g : ℝ → ℝ` is measurable, nondecreasing on `S`, and integrable
with respect to `T` under `P δ` for all `δ ∈ Δ`, then `δ ↦ ∫ ω, g (T ω) ∂P δ` is nondecreasing on
`Δ`. -/
theorem monotoneOn_integral_of_hasMLRStatistic_monotoneOn {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {g : ℝ → ℝ} (hg_mono : MonotoneOn g S)
    (hg_meas : Measurable g) (hg_int : ∀ δ ∈ Δ, Integrable (fun ω ↦ g (T ω)) (P δ)) :
    MonotoneOn (fun δ ↦ ∫ ω, g (T ω) ∂P δ) Δ := by
  intro δ₁ hδ₁ δ₂ hδ₂ hle
  dsimp only
  have hprob₁ : IsProbabilityMeasure ((P δ₁).map T) :=
    (h.map_eq hδ₁).symm ▸ h.hasMLRProperty.isProbabilityMeasure hδ₁
  have hprob₂ : IsProbabilityMeasure ((P δ₂).map T) :=
    (h.map_eq hδ₂).symm ▸ h.hasMLRProperty.isProbabilityMeasure hδ₂
  have hst : IsStochasticallyDominated ((P δ₁).map T) ((P δ₂).map T) :=
    isStochasticallyDominated_of_hasMLRStatistic h hδ₁ hδ₂ hle
  obtain ⟨π, hπ⟩ :=
    (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real ((P δ₁).map T) ((P δ₂).map T)).2
      hst
  have hint₁ : Integrable g ((P δ₁).map T) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable h.measurable.aemeasurable).2
      (hg_int δ₁ hδ₁)
  have hint₂ : Integrable g ((P δ₂).map T) :=
    (integrable_map_measure hg_meas.aestronglyMeasurable h.measurable.aemeasurable).2
      (hg_int δ₂ hδ₂)
  rw [← integral_map h.measurable.aemeasurable hg_meas.aestronglyMeasurable,
    ← integral_map h.measurable.aemeasurable hg_meas.aestronglyMeasurable,
    ← hπ.isCoupling.measurePreserving_fst.map_eq, ← hπ.isCoupling.measurePreserving_snd.map_eq,
    integral_map measurable_fst.aemeasurable hg_meas.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hg_meas.aestronglyMeasurable]
  have hint_fst : Integrable (fun z : ℝ × ℝ ↦ g z.1) π := by
    have hmp := hπ.isCoupling.measurePreserving_fst
    exact (integrable_map_measure hg_meas.aestronglyMeasurable measurable_fst.aemeasurable).1
      (hmp.map_eq.symm ▸ hint₁)
  have hint_snd : Integrable (fun z : ℝ × ℝ ↦ g z.2) π := by
    have hmp := hπ.isCoupling.measurePreserving_snd
    exact (integrable_map_measure hg_meas.aestronglyMeasurable measurable_snd.aemeasurable).1
      (hmp.map_eq.symm ▸ hint₂)
  have hae₁ : ∀ᵐ z ∂π, z.1 ∈ S := by
    rw [ae_iff, show {z : ℝ × ℝ | z.1 ∉ S} = Sᶜ ×ˢ univ by ext z; simp,
      hπ.isCoupling.measure_prod_univ h.hasMLRProperty.measurableSet.compl,
      h.map_compl_eq_zero hδ₁]
  have hae₂ : ∀ᵐ z ∂π, z.2 ∈ S := by
    rw [ae_iff, show {z : ℝ × ℝ | z.2 ∉ S} = univ ×ˢ Sᶜ by ext z; simp,
      hπ.isCoupling.measure_univ_prod h.hasMLRProperty.measurableSet.compl,
      h.map_compl_eq_zero hδ₂]
  refine integral_mono_ae hint_fst hint_snd ?_
  filter_upwards [hae₁, hae₂, hπ.ae_le] with z hz₁ hz₂ hle_z
  exact hg_mono hz₁ hz₂ hle_z

/-- **Expectation monotonicity for globally nondecreasing observables**: if `T` satisfies
`HasMLRStatistic P Δ T S ν f` and `g : ℝ → ℝ` is monotone, measurable, and integrable along `T`
under `P δ` for all `δ ∈ Δ`, then `δ ↦ ∫ ω, g (T ω) ∂P δ` is nondecreasing on `Δ`. -/
theorem monotoneOn_integral_of_hasMLRStatistic {Ω : Type*} [MeasurableSpace Ω]
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {g : ℝ → ℝ} (hg_mono : Monotone g)
    (hg_meas : Measurable g) (hg_int : ∀ δ ∈ Δ, Integrable (fun ω ↦ g (T ω)) (P δ)) :
    MonotoneOn (fun δ ↦ ∫ ω, g (T ω) ∂P δ) Δ :=
  monotoneOn_integral_of_hasMLRStatistic_monotoneOn h (hg_mono.monotoneOn S) hg_meas hg_int

/-- Exact cancellation at the baseline parameter `δ₀`: the lower Lebesgue integral of
`statLR f S δ₀ δPlus (T ω)` under `P δ₀` equals `1`. -/
theorem lintegral_statLR_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) :
    ∫⁻ ω, ENNReal.ofReal (statLR f S δ₀ δPlus (T ω)) ∂P δ₀ = 1 := by
  have hm : Measurable (statLR f S δ₀ δPlus) :=
    measurable_statLR h.hasMLRProperty.measurableSet
      (h.hasMLRProperty.measurable hδPlus) (h.hasMLRProperty.measurable hδ₀)
  rw [← lintegral_map hm.ennreal_ofReal h.measurable,
    ← Measure.restrict_univ (μ := (P δ₀).map T),
    ← withDensity_apply _ MeasurableSet.univ,
    ← h.map_eq_withDensity_statLR hδ₀ hδPlus, h.map_eq hδPlus]
  let _ := h.hasMLRProperty.isProbabilityMeasure hδPlus
  exact measure_univ

/-- Under `P δ₀`, `ω ↦ statLR f S δ₀ δPlus (T ω)` is integrable and has expectation `1`. -/
theorem integral_statLR_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ₀ δPlus : ℝ} (hδ₀ : δ₀ ∈ Δ) (hδPlus : δPlus ∈ Δ) :
    ∫ ω, statLR f S δ₀ δPlus (T ω) ∂P δ₀ = 1 := by
  have hm : Measurable fun ω ↦ statLR f S δ₀ δPlus (T ω) :=
    (measurable_statLR h.hasMLRProperty.measurableSet
      (h.hasMLRProperty.measurable hδPlus) (h.hasMLRProperty.measurable hδ₀)).comp h.measurable
  have hnn : ∀ ω, 0 ≤ statLR f S δ₀ δPlus (T ω) := fun ω ↦
    statLR_nonneg h.hasMLRProperty hδ₀ hδPlus (T ω)
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable,
    lintegral_statLR_eq_one h hδ₀ hδPlus, ENNReal.toReal_one]

/-- **One-sided lower-integral bound for MLR likelihood ratios**: for `δ ≤ δ₀ ≤ δPlus` in `Δ`,
`∫⁻ ω, ENNReal.ofReal (statLR f S δ₀ δPlus (T ω)) ∂P δ ≤ 1`. -/
theorem lintegral_statLR_le_one_of_mlr {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ δ₀ δPlus : ℝ} (hδ : δ ∈ Δ) (hδ₀ : δ₀ ∈ Δ)
    (hδPlus : δPlus ∈ Δ) (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    ∫⁻ ω, ENNReal.ofReal (statLR f S δ₀ δPlus (T ω)) ∂P δ ≤ 1 := by
  have hm : Measurable (statLR f S δ₀ δPlus) :=
    measurable_statLR h.hasMLRProperty.measurableSet
      (h.hasMLRProperty.measurable hδPlus) (h.hasMLRProperty.measurable hδ₀)
  let _ : IsProbabilityMeasure ((P δ).map T) :=
    (h.map_eq hδ).symm ▸ h.hasMLRProperty.isProbabilityMeasure hδ
  let _ : IsProbabilityMeasure ((P δ₀).map T) :=
    (h.map_eq hδ₀).symm ▸ h.hasMLRProperty.isProbabilityMeasure hδ₀
  calc ∫⁻ ω, ENNReal.ofReal (statLR f S δ₀ δPlus (T ω)) ∂P δ
      = ∫⁻ t, ENNReal.ofReal (statLR f S δ₀ δPlus t) ∂((P δ).map T) :=
        (lintegral_map hm.ennreal_ofReal h.measurable).symm
    _ ≤ ∫⁻ t, ENNReal.ofReal (statLR f S δ₀ δPlus t) ∂((P δ₀).map T) :=
        lintegral_le_of_isStochasticallyDominated_of_monotoneOn
          (isStochasticallyDominated_of_hasMLRStatistic h hδ hδ₀ hle₀)
          h.hasMLRProperty.measurableSet (h.map_compl_eq_zero hδ) (h.map_compl_eq_zero hδ₀)
          hm.ennreal_ofReal fun _ hx _ hy hxy ↦
            ENNReal.ofReal_le_ofReal
              (monotoneOn_statLR h.hasMLRProperty hδ₀ hδPlus hlePlus hx hy hxy)
    _ = ∫⁻ ω, ENNReal.ofReal (statLR f S δ₀ δPlus (T ω)) ∂P δ₀ :=
        lintegral_map hm.ennreal_ofReal h.measurable
    _ = 1 := lintegral_statLR_eq_one h hδ₀ hδPlus

/-- **Fixed-sample one-sided e-variable theorem**: if `T` satisfies
`HasMLRStatistic P Δ T S ν f` and `δ, δ₀, δPlus ∈ Δ` satisfy `δ ≤ δ₀ ≤ δPlus`, then the statistic
likelihood ratio `ω ↦ statLR f S δ₀ δPlus (T ω)` is an e-variable under `P δ` (in particular, it
is automatically `P δ`-integrable without auxiliary integrability assumptions). -/
theorem isEVariable_statLR_of_mlr {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ δ₀ δPlus : ℝ} (hδ : δ ∈ Δ) (hδ₀ : δ₀ ∈ Δ)
    (hδPlus : δPlus ∈ Δ) (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    IsEVariable (fun ω ↦ statLR f S δ₀ δPlus (T ω)) (P δ) := by
  have hm : Measurable fun ω ↦ statLR f S δ₀ δPlus (T ω) :=
    (measurable_statLR h.hasMLRProperty.measurableSet
      (h.hasMLRProperty.measurable hδPlus) (h.hasMLRProperty.measurable hδ₀)).comp h.measurable
  have hnn : ∀ ω, 0 ≤ statLR f S δ₀ δPlus (T ω) := fun ω ↦
    statLR_nonneg h.hasMLRProperty hδ₀ hδPlus (T ω)
  have hlint : ∫⁻ ω, ENNReal.ofReal (statLR f S δ₀ δPlus (T ω)) ∂P δ ≤ 1 :=
    lintegral_statLR_le_one_of_mlr h hδ hδ₀ hδPlus hle₀ hlePlus
  have hint : Integrable (fun ω ↦ statLR f S δ₀ δPlus (T ω)) (P δ) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have henorm : ∀ ω, ‖statLR f S δ₀ δPlus (T ω)‖ₑ =
        ENNReal.ofReal (statLR f S δ₀ δPlus (T ω)) := fun ω ↦
      Real.eNorm_eq_ofReal (hnn ω)
    rw [hasFiniteIntegral_def]
    simpa only [henorm] using hlint.trans_lt ENNReal.one_lt_top
  refine ⟨hint, Eventually.of_forall hnn, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hlint)

/-- **One-sided expectation bound for MLR likelihood ratios**: for `δ ≤ δ₀ ≤ δPlus` in `Δ`,
`∫ ω, statLR f S δ₀ δPlus (T ω) ∂P δ ≤ 1`. -/
theorem integral_statLR_le_one_of_mlr {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    {Δ : Set ℝ} {T : Ω → ℝ} {S : Set ℝ} {ν : Measure ℝ} {f : ℝ → ℝ → ℝ}
    (h : HasMLRStatistic P Δ T S ν f) {δ δ₀ δPlus : ℝ} (hδ : δ ∈ Δ) (hδ₀ : δ₀ ∈ Δ)
    (hδPlus : δPlus ∈ Δ) (hle₀ : δ ≤ δ₀) (hlePlus : δ₀ ≤ δPlus) :
    ∫ ω, statLR f S δ₀ δPlus (T ω) ∂P δ ≤ 1 :=
  (isEVariable_statLR_of_mlr h hδ hδ₀ hδPlus hle₀ hlePlus).integral_le_one

/-- Degenerate constant-zero MLR statistic helper (used at step `0` when initial coarsened
observations carry unit likelihood ratio across all `δ ∈ Δ`). -/
lemma hasMLRStatistic_const_zero {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω} {Δ : Set ℝ}
    (hprob : ∀ δ ∈ Δ, IsProbabilityMeasure (P δ)) :
    HasMLRStatistic P Δ (fun _ ↦ (0 : ℝ)) ({0} : Set ℝ) (Measure.dirac 0)
      (fun _ ↦ ({0} : Set ℝ).indicator fun _ ↦ (1 : ℝ)) := by
  refine ⟨measurable_const, ⟨measurableSet_singleton 0, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun _ _ ↦ measurable_const.indicator (measurableSet_singleton 0)
  · intro _ _ t ht
    simp [mem_singleton_iff.1 ht]
  · intro _ _ t ht
    simp [ht]
  · intro _ _
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_dirac]
    simp
  · intro _ _ _ _ _ t₁ ht₁ t₂ ht₂ _
    rw [mem_singleton_iff.1 ht₁, mem_singleton_iff.1 ht₂]
  · intro δ hδ
    let _ := hprob δ hδ
    ext s hs
    rw [Measure.map_const, measure_univ, one_smul, withDensity_apply _ hs,
      ← lintegral_indicator hs _, lintegral_dirac]
    by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]

/-- **Gaussian location family MLR property**: for any positive variance `v ≠ 0`, the Gaussian
density family `δ ↦ gaussianPDFReal δ v` on `Δ = univ` with support `S = univ` and Lebesgue
reference measure `volume` satisfies `HasMLRProperty`. -/
theorem hasMLRProperty_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    HasMLRProperty univ univ volume fun δ ↦ gaussianPDFReal δ v := by
  refine ⟨MeasurableSet.univ, fun δ _ ↦ measurable_gaussianPDFReal δ v,
    fun δ _ t _ ↦ gaussianPDFReal_pos δ v t hv,
    fun _ _ _ ht ↦ (ht (mem_univ _)).elim,
    fun δ _ ↦ ?_, fun δ₀ _ δPlus _ hle t₁ _ t₂ _ ht₁₂ ↦ ?_⟩
  · have heq : (volume.withDensity fun t ↦ ENNReal.ofReal (gaussianPDFReal δ v t)) =
        gaussianReal δ v := by
      rw [gaussianReal_of_var_ne_zero δ hv]
      rfl
    rw [heq]
    infer_instance
  · dsimp only
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
    have hconst_pos : 0 < (√(2 * Real.pi * v))⁻¹ := by positivity
    have hratio : ∀ t : ℝ, gaussianPDFReal δPlus v t / gaussianPDFReal δ₀ v t =
        Real.exp (((δPlus - δ₀) * t - (δPlus ^ 2 - δ₀ ^ 2) / 2) / v) := fun t ↦ by
      rw [gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ hconst_pos.ne',
        ← Real.exp_sub]
      congr 1
      have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
      field_simp [hv_ne]
      ring
    rw [hratio t₁, hratio t₂]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hv_pos.le)
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht₁₂ (sub_nonneg.2 hle)) _

/-- Under `gaussianReal δ v` (`v ≠ 0`), the identity map `id : ℝ → ℝ` satisfies
`HasMLRStatistic` on `Δ = univ`, `S = univ`, and `ν = volume`. -/
theorem hasMLRStatistic_id_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    HasMLRStatistic (fun δ ↦ gaussianReal δ v) univ id univ volume
      (fun δ ↦ gaussianPDFReal δ v) := by
  refine ⟨measurable_id, hasMLRProperty_gaussianPDFReal hv, fun δ _ ↦ ?_⟩
  dsimp only
  rw [Measure.map_id, gaussianReal_of_var_ne_zero δ hv]
  rfl

end MLRProperty

end Papers.arxiv_2502_04208

end
