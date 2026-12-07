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

public import Papers.arxiv_2502_04208.MixtureSupermartingale
public import Papers.arxiv_2502_04208.AgnosticBernoulli
public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import PaperLib.Statistics.Sequential.LikelihoodRatioTest
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Density
import TauCeti.Probability.Process.StoppedValue

/-!
# Growth-Rate Optimality (GRO), LOAVEV, and Repaired GROW

This module formalizes Section 3 ("Further Discussion and Future Work", `\label{sec:discussion}`,
lines 344–358) of Grünwald and Koolen (`arXiv:2502.04208v2`) under standard Lean axioms:

1. **E-variable classes, GRO, LOAVEV, and GROW**: `eVariableClass`, `stoppedEVariableClass`,
   `IsGRO`, `IsLOAVEV`, and `IsGROW`, explicitly guarding against Mathlib's `Real.log 0 = 0`
   totalization via `∀ᵐ ω ∂P₁, 0 < S ω` (illustrated by
   `exists_bool_uniform_log_zero_counterexample`) and guarding `sInf` with `Nonempty`/`BddBelow` or
   pointwise infimum bounds.
2. **Simple-null likelihood ratio optimality**: `isGRO_likelihoodRatio_simpleNull`,
   `isGRO_likelihoodRatio_of_setIntegral`, and `isGRO_rnDeriv_klDiv` via Gibbs' inequality
   (`Real.log_le_sub_one_of_pos`).
3. **Null-enlargement monotonicity and mixture LOAVEV**: `isGRO_enlarge_null`,
   `isGRO_stoppedValue_indicator_mixtureLR`, `isGRO_stoppedValue_mixtureLR`, and
   `isLOAVEV_mixtureLR` for Bayesian prior mixtures `W.bind P` supported on `{δ' ∈ Δ | δ₀ ≤ δ'}`.
4. **Fixed-sample / monotone-stopped GROW repair and Section 3 counterexample**:
   `isGROW_stoppedValue_of_monotone`, `isGROW_fixedSample_of_sufficient_mlr`, and
   `not_isGROW_stopped_bernoulli`.

## Main declarations

- `Papers.«arxiv-2502.04208».eVariableClass`,
  `Papers.«arxiv-2502.04208».stoppedEVariableClass`,
  `Papers.«arxiv-2502.04208».IsGRO`,
  `Papers.«arxiv-2502.04208».IsLOAVEV`,
  `Papers.«arxiv-2502.04208».IsGROW`.
- `Papers.«arxiv-2502.04208».exists_bool_uniform_log_zero_counterexample`,
  `Papers.«arxiv-2502.04208».isGRO_likelihoodRatio_simpleNull`,
  `Papers.«arxiv-2502.04208».isGRO_likelihoodRatio_of_setIntegral`,
  `Papers.«arxiv-2502.04208».isGRO_rnDeriv_klDiv`.
- `Papers.«arxiv-2502.04208».isGRO_enlarge_null`,
  `Papers.«arxiv-2502.04208».isGRO_stoppedValue_indicator_mixtureLR`,
  `Papers.«arxiv-2502.04208».isGRO_stoppedValue_mixtureLR`,
  `Papers.«arxiv-2502.04208».isLOAVEV_mixtureLR`.
- `Papers.«arxiv-2502.04208».isGROW_stoppedValue_of_monotone`,
  `Papers.«arxiv-2502.04208».isGROW_fixedSample_of_sufficient_mlr`,
  `Papers.«arxiv-2502.04208».not_isGROW_stopped_bernoulli`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`, Section 3):

- Eq. `\label{eq:GRO}` and null enlargement (lines 348–354): `eVariableClass`,
  `stoppedEVariableClass`, `IsGRO`, `isGRO_likelihoodRatio_simpleNull`, `isGRO_rnDeriv_klDiv`,
  `isGRO_enlarge_null`.
- Mixture GRO and LOAVEV (lines 346–355): `IsLOAVEV`, `isGRO_stoppedValue_indicator_mixtureLR`,
  `isGRO_stoppedValue_mixtureLR`, `isLOAVEV_mixtureLR`.
- Worst-case growth-rate optimality GROW (lines 355–358): `IsGROW`,
  `isGROW_stoppedValue_of_monotone`, `isGROW_fixedSample_of_sufficient_mlr`,
  `not_isGROW_stopped_bernoulli`.

## Formalization notes

- **Section 3 (lines 355–358)**: The paper asserts that Theorem 4 (`\label{thm:main}`) implies
  that for *any* stopping time `τ`, `p_{δ^+}^{U^τ}` is GROW for the composite alternative
  `H_{δ ≥ δ^+}` against `H_{δ ≤ δ₀}`. This stopping-time GROW assertion is false in general: on
  i.i.d. `Bernoulli(δ)` with `δ₀ = 1 / 100`, `δPlus = 4 / 5`, and stopping time
  `τ ω = if ω 0 then 1 else 3` (`τ ≤ 3`), `L (4 / 5)` satisfies `IsFiltrationLikelihoodRatio`
  and `HasStepwiseMLRSufficiency`, yet the stopped convex mixture
  `(9 / 10) • stoppedValue (L (4 / 5)) τ + (1 / 10) • stoppedValue (L (99 / 100)) τ` is a valid
  `ℱ_τ`-measurable e-variable for `δ ∈ (0, 1 / 100]` achieving strictly larger worst-case
  expected log-growth over `δ ∈ [4 / 5, 1)` than `stoppedValue (L (4 / 5)) τ`
  (`not_isGROW_stopped_bernoulli`). The claim holds under either restriction to fixed sample sizes
  (`isGROW_fixedSample_of_sufficient_mlr`) or monotonicity of `δ ↦ E_δ[log L_τ]` on `δ ≥ δPlus`
  (`isGROW_stoppedValue_of_monotone`).
-/

public section

open Filter Function Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

section OptimalityDefinitions

/-- Class of e-variables relative to a composite null hypothesis `H₀ : Set (Measure Ω)`. -/
@[expose] def eVariableClass {Ω : Type*} {mΩ : MeasurableSpace Ω} (H₀ : Set (Measure Ω)) :
    Set (Ω → ℝ) :=
  {S : Ω → ℝ | ∀ Q ∈ H₀, IsEVariable S Q}

theorem eVariableClass_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (H₀ : Set (Measure Ω)) :
    eVariableClass H₀ = {S : Ω → ℝ | ∀ Q ∈ H₀, IsEVariable S Q} := rfl

@[simp, grind =]
theorem mem_eVariableClass_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {H₀ : Set (Measure Ω)}
    {S : Ω → ℝ} : S ∈ eVariableClass H₀ ↔ ∀ Q ∈ H₀, IsEVariable S Q := Iff.rfl

theorem eVariableClass_antitone {Ω : Type*} {mΩ : MeasurableSpace Ω} :
    Antitone (@eVariableClass Ω mΩ) :=
  fun _ _ hsub _ hS Q hQ ↦ hS Q (hsub hQ)

/-- Class of `ℱ_τ`-measurable e-variables relative to a composite null hypothesis `H₀` at an
`ℱ`-stopping time `τ`. -/
@[expose] def stoppedEVariableClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ)
    (H₀ : Set (Measure Ω)) : Set (Ω → ℝ) :=
  {S : Ω → ℝ | StronglyMeasurable[hτ.measurableSpace] S ∧ ∀ Q ∈ H₀, IsEVariable S Q}

theorem stoppedEVariableClass_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ)
    (H₀ : Set (Measure Ω)) :
    stoppedEVariableClass ℱ τ hτ H₀ =
      {S : Ω → ℝ | StronglyMeasurable[hτ.measurableSpace] S ∧ ∀ Q ∈ H₀, IsEVariable S Q} := rfl

@[simp, grind =]
theorem mem_stoppedEVariableClass_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} {hτ : IsStoppingTime ℱ τ}
    {H₀ : Set (Measure Ω)} {S : Ω → ℝ} :
    S ∈ stoppedEVariableClass ℱ τ hτ H₀ ↔
      StronglyMeasurable[hτ.measurableSpace] S ∧ ∀ Q ∈ H₀, IsEVariable S Q := Iff.rfl

theorem stoppedEVariableClass_antitone {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Antitone (stoppedEVariableClass ℱ τ hτ) :=
  fun _ _ hsub _ hS ↦ ⟨hS.1, fun Q hQ ↦ hS.2 Q (hsub hQ)⟩

theorem stoppedEVariableClass_subset_eVariableClass {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (H₀ : Set (Measure Ω)) :
    stoppedEVariableClass ℱ τ hτ H₀ ⊆ eVariableClass H₀ :=
  fun _ hS ↦ hS.2

/-- Growth-rate optimality (**GRO**) of `S` for point alternative `P₁` within an e-variable class
`ℰ`. Both `S` and competing `S' ∈ ℰ` are guarded by `∀ᵐ ω ∂P₁, 0 < ·` and `Integrable` of `log`
to preclude spurious positive values from Mathlib's totalized `Real.log 0 = 0` and undefined
integrals. -/
@[expose] def IsGRO {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Ω → ℝ) (P₁ : Measure Ω)
    (ℰ : Set (Ω → ℝ)) : Prop :=
  S ∈ ℰ ∧ (∀ᵐ ω ∂P₁, 0 < S ω) ∧ Integrable (fun ω ↦ Real.log (S ω)) P₁ ∧
    ∀ S' ∈ ℰ, (∀ᵐ ω ∂P₁, 0 < S' ω) → Integrable (fun ω ↦ Real.log (S' ω)) P₁ →
      ∫ ω, Real.log (S' ω) ∂P₁ ≤ ∫ ω, Real.log (S ω) ∂P₁

theorem isGRO_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Ω → ℝ) (P₁ : Measure Ω)
    (ℰ : Set (Ω → ℝ)) :
    IsGRO S P₁ ℰ =
      (S ∈ ℰ ∧ (∀ᵐ ω ∂P₁, 0 < S ω) ∧ Integrable (fun ω ↦ Real.log (S ω)) P₁ ∧
        ∀ S' ∈ ℰ, (∀ᵐ ω ∂P₁, 0 < S' ω) → Integrable (fun ω ↦ Real.log (S' ω)) P₁ →
          ∫ ω, Real.log (S' ω) ∂P₁ ≤ ∫ ω, Real.log (S ω) ∂P₁) := rfl

@[simp, grind =]
theorem isGRO_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Ω → ℝ} {P₁ : Measure Ω}
    {ℰ : Set (Ω → ℝ)} :
    IsGRO S P₁ ℰ ↔
      S ∈ ℰ ∧ (∀ᵐ ω ∂P₁, 0 < S ω) ∧ Integrable (fun ω ↦ Real.log (S ω)) P₁ ∧
        ∀ S' ∈ ℰ, (∀ᵐ ω ∂P₁, 0 < S' ω) → Integrable (fun ω ↦ Real.log (S' ω)) P₁ →
          ∫ ω, Real.log (S' ω) ∂P₁ ≤ ∫ ω, Real.log (S ω) ∂P₁ := Iff.rfl

/-- Log-optimal anytime-valid e-value (**LOAVEV**) property: for every `ℱ`-stopping time `τ` that
is `P₁`-a.e. finite with `P₁`-integrable stopped log-value,
`{x | τ x ≠ ⊤}.indicator (stoppedValue E τ)` is GRO for `P₁` within `stoppedEVariableClass ℱ τ hτ
H₀`. -/
@[expose] def IsLOAVEV {Ω : Type*} {mΩ : MeasurableSpace Ω} (E : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) (H₀ : Set (Measure Ω)) : Prop :=
  ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ),
    (∀ᵐ ω ∂P₁, τ ω ≠ ⊤) →
    Integrable (fun ω ↦ Real.log ({x | τ x ≠ ⊤}.indicator (stoppedValue E τ) ω)) P₁ →
    IsGRO ({x | τ x ≠ ⊤}.indicator (stoppedValue E τ)) P₁ (stoppedEVariableClass ℱ τ hτ H₀)

theorem isLOAVEV_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (E : ℕ → Ω → ℝ)
    (ℱ : Filtration ℕ mΩ) (P₁ : Measure Ω) (H₀ : Set (Measure Ω)) :
    IsLOAVEV E ℱ P₁ H₀ =
      ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ),
        (∀ᵐ ω ∂P₁, τ ω ≠ ⊤) →
        Integrable (fun ω ↦ Real.log ({x | τ x ≠ ⊤}.indicator (stoppedValue E τ) ω)) P₁ →
        IsGRO ({x | τ x ≠ ⊤}.indicator (stoppedValue E τ)) P₁
          (stoppedEVariableClass ℱ τ hτ H₀) := rfl

@[simp, grind =]
theorem isLOAVEV_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} {H₀ : Set (Measure Ω)} :
    IsLOAVEV E ℱ P₁ H₀ ↔
      ∀ (τ : Ω → WithTop ℕ) (hτ : IsStoppingTime ℱ τ),
        (∀ᵐ ω ∂P₁, τ ω ≠ ⊤) →
        Integrable (fun ω ↦ Real.log ({x | τ x ≠ ⊤}.indicator (stoppedValue E τ) ω)) P₁ →
        IsGRO ({x | τ x ≠ ⊤}.indicator (stoppedValue E τ)) P₁
          (stoppedEVariableClass ℱ τ hτ H₀) := Iff.rfl

/-- Worst-case growth-rate optimality (**GROW**) of `S` for composite alternative `H₁` within an
e-variable class `ℰ`: `H₁` is nonempty, `S` has bounded-below integrable log-expectation across
`H₁`, and every `H₁`-uniform lower bound `c` on a `P`-a.e. positive log-integrable competitor
`S' ∈ ℰ` is also a lower bound for `S` across `H₁` (equivalently `inf_{Q ∈ H₁} E_Q[log S'] ≤
inf_{Q ∈ H₁} E_Q[log S]` without `sInf` junk values). -/
@[expose] def IsGROW {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Ω → ℝ) (H₁ : Set (Measure Ω))
    (ℰ : Set (Ω → ℝ)) : Prop :=
  H₁.Nonempty ∧ S ∈ ℰ ∧
    (∀ Q ∈ H₁, (∀ᵐ ω ∂Q, 0 < S ω) ∧ Integrable (fun ω ↦ Real.log (S ω)) Q) ∧
    BddBelow ((fun Q ↦ ∫ ω, Real.log (S ω) ∂Q) '' H₁) ∧
    ∀ S' ∈ ℰ, (∀ Q ∈ H₁, (∀ᵐ ω ∂Q, 0 < S' ω) ∧ Integrable (fun ω ↦ Real.log (S' ω)) Q) →
      ∀ c : ℝ, (∀ Q ∈ H₁, c ≤ ∫ ω, Real.log (S' ω) ∂Q) → ∀ Q ∈ H₁, c ≤ ∫ ω, Real.log (S ω) ∂Q

theorem isGROW_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (S : Ω → ℝ) (H₁ : Set (Measure Ω))
    (ℰ : Set (Ω → ℝ)) :
    IsGROW S H₁ ℰ =
      (H₁.Nonempty ∧ S ∈ ℰ ∧
        (∀ Q ∈ H₁, (∀ᵐ ω ∂Q, 0 < S ω) ∧ Integrable (fun ω ↦ Real.log (S ω)) Q) ∧
        BddBelow ((fun Q ↦ ∫ ω, Real.log (S ω) ∂Q) '' H₁) ∧
        ∀ S' ∈ ℰ, (∀ Q ∈ H₁, (∀ᵐ ω ∂Q, 0 < S' ω) ∧ Integrable (fun ω ↦ Real.log (S' ω)) Q) →
          ∀ c : ℝ, (∀ Q ∈ H₁, c ≤ ∫ ω, Real.log (S' ω) ∂Q) →
            ∀ Q ∈ H₁, c ≤ ∫ ω, Real.log (S ω) ∂Q) := rfl

@[simp, grind =]
theorem isGROW_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Ω → ℝ} {H₁ : Set (Measure Ω)}
    {ℰ : Set (Ω → ℝ)} :
    IsGROW S H₁ ℰ ↔
      H₁.Nonempty ∧ S ∈ ℰ ∧
        (∀ Q ∈ H₁, (∀ᵐ ω ∂Q, 0 < S ω) ∧ Integrable (fun ω ↦ Real.log (S ω)) Q) ∧
        BddBelow ((fun Q ↦ ∫ ω, Real.log (S ω) ∂Q) '' H₁) ∧
        ∀ S' ∈ ℰ, (∀ Q ∈ H₁, (∀ᵐ ω ∂Q, 0 < S' ω) ∧ Integrable (fun ω ↦ Real.log (S' ω)) Q) →
          ∀ c : ℝ, (∀ Q ∈ H₁, c ≤ ∫ ω, Real.log (S' ω) ∂Q) →
            ∀ Q ∈ H₁, c ≤ ∫ ω, Real.log (S ω) ∂Q := Iff.rfl

/-- `IsGROW` yields the explicit `sInf` inequality `sInf (E_Q[log S']) ≤ sInf (E_Q[log S])` for
every competitor `S' ∈ ℰ` whose log-expectations over `H₁` are bounded below. -/
theorem IsGROW.sInf_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {S S' : Ω → ℝ}
    {H₁ : Set (Measure Ω)} {ℰ : Set (Ω → ℝ)} (hS : IsGROW S H₁ ℰ) (hS' : S' ∈ ℰ)
    (hS'_reg : ∀ Q ∈ H₁, (∀ᵐ ω ∂Q, 0 < S' ω) ∧ Integrable (fun ω ↦ Real.log (S' ω)) Q)
    (hbdd' : BddBelow ((fun Q ↦ ∫ ω, Real.log (S' ω) ∂Q) '' H₁)) :
    sInf ((fun Q ↦ ∫ ω, Real.log (S' ω) ∂Q) '' H₁) ≤
      sInf ((fun Q ↦ ∫ ω, Real.log (S ω) ∂Q) '' H₁) :=
  le_csInf (hS.1.image _) fun _ ⟨Q, hQ, heq⟩ ↦
    heq ▸ hS.2.2.2.2 S' hS' hS'_reg _ (fun Q' hQ' ↦ csInf_le hbdd' ⟨Q', hQ', by dsimp only⟩) Q hQ

/-- Shrinking the competitor class `ℰ₁ ⊆ ℰ₂` preserves `IsGRO` whenever `S ∈ ℰ₁`. -/
theorem isGRO_mono_class {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Ω → ℝ} {P₁ : Measure Ω}
    {ℰ₁ ℰ₂ : Set (Ω → ℝ)} (hsub : ℰ₁ ⊆ ℰ₂) (hGRO : IsGRO S P₁ ℰ₂) (hmem : S ∈ ℰ₁) :
    IsGRO S P₁ ℰ₁ :=
  ⟨hmem, hGRO.2.1, hGRO.2.2.1, fun S' hS' ↦ hGRO.2.2.2 S' (hsub hS')⟩

/-- Null-enlargement monotonicity for `IsGRO`: enlarging `Hₐ ⊆ H_b` preserves `IsGRO` whenever `S`
remains valid on `H_b`. -/
theorem isGRO_enlarge_null {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Ω → ℝ} {P₁ : Measure Ω}
    {Hₐ H_b : Set (Measure Ω)} (hsub : Hₐ ⊆ H_b) (hGRO : IsGRO S P₁ (eVariableClass Hₐ))
    (hvalid : ∀ Q ∈ H_b, IsEVariable S Q) : IsGRO S P₁ (eVariableClass H_b) :=
  isGRO_mono_class (eVariableClass_antitone hsub) hGRO hvalid

/-- Null-enlargement monotonicity for `IsGRO` on `stoppedEVariableClass`. -/
theorem isGRO_stopped_enlarge_null {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} {hτ : IsStoppingTime ℱ τ} {S : Ω → ℝ}
    {P₁ : Measure Ω} {Hₐ H_b : Set (Measure Ω)} (hsub : Hₐ ⊆ H_b)
    (hGRO : IsGRO S P₁ (stoppedEVariableClass ℱ τ hτ Hₐ)) (hvalid : ∀ Q ∈ H_b, IsEVariable S Q) :
    IsGRO S P₁ (stoppedEVariableClass ℱ τ hτ H_b) :=
  isGRO_mono_class (stoppedEVariableClass_antitone hτ hsub) hGRO ⟨hGRO.1.1, hvalid⟩

/-- Null-enlargement monotonicity for `IsLOAVEV`: enlarging `Hₐ ⊆ H_b` preserves `IsLOAVEV`
whenever `E` is an e-process under every `Q ∈ H_b`. -/
theorem isLOAVEV_enlarge_null {Ω : Type*} {mΩ : MeasurableSpace Ω} {E : ℕ → Ω → ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} {Hₐ H_b : Set (Measure Ω)} (hsub : Hₐ ⊆ H_b)
    (hLOAVEV : IsLOAVEV E ℱ P₁ Hₐ) (hvalid : ∀ Q ∈ H_b, IsEProcess E ℱ Q) :
    IsLOAVEV E ℱ P₁ H_b :=
  fun τ hτ hfin hint ↦ isGRO_stopped_enlarge_null hsub (hLOAVEV τ hτ hfin hint) fun Q hQ ↦
    (hvalid Q hQ).isEVariable_stoppedValue_indicator hτ

/-- Shrinking the competitor class `ℰ₁ ⊆ ℰ₂` preserves `IsGROW` whenever `S ∈ ℰ₁`. -/
theorem isGROW_mono_class {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Ω → ℝ}
    {H₁ : Set (Measure Ω)} {ℰ₁ ℰ₂ : Set (Ω → ℝ)} (hsub : ℰ₁ ⊆ ℰ₂)
    (hGROW : IsGROW S H₁ ℰ₂) (hmem : S ∈ ℰ₁) : IsGROW S H₁ ℰ₁ :=
  ⟨hGROW.1, hmem, hGROW.2.2.1, hGROW.2.2.2.1, fun S' hS' ↦ hGROW.2.2.2.2 S' (hsub hS')⟩

/-- Null-enlargement monotonicity for `IsGROW`. -/
theorem isGROW_enlarge_null {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Ω → ℝ}
    {H₁ : Set (Measure Ω)} {Hₐ H_b : Set (Measure Ω)} (hsub : Hₐ ⊆ H_b)
    (hGROW : IsGROW S H₁ (eVariableClass Hₐ)) (hvalid : ∀ Q ∈ H_b, IsEVariable S Q) :
    IsGROW S H₁ (eVariableClass H_b) :=
  isGROW_mono_class (eVariableClass_antitone hsub) hGROW hvalid

/-- Sufficient condition for `IsGROW`: if `S ∈ ℰ` is GRO at some `P₁ ∈ H₁` and `P₁` attains the
minimum of `Q ↦ ∫ ω, Real.log (S ω) ∂Q` over `H₁`, then `S` is GROW for `H₁` within `ℰ`. -/
theorem isGROW_of_isGRO_at_min {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Ω → ℝ}
    {P₁ : Measure Ω} {H₁ : Set (Measure Ω)} {ℰ : Set (Ω → ℝ)}
    (hP₁ : P₁ ∈ H₁) (hGRO : IsGRO S P₁ ℰ)
    (hreg : ∀ Q ∈ H₁, (∀ᵐ ω ∂Q, 0 < S ω) ∧ Integrable (fun ω ↦ Real.log (S ω)) Q)
    (hmin : ∀ Q ∈ H₁, ∫ ω, Real.log (S ω) ∂P₁ ≤ ∫ ω, Real.log (S ω) ∂Q) :
    IsGROW S H₁ ℰ := by
  refine ⟨⟨P₁, hP₁⟩, hGRO.1, hreg,
    ⟨∫ ω, Real.log (S ω) ∂P₁, fun _ ⟨Q, hQ, heq⟩ ↦ heq ▸ hmin Q hQ⟩, ?_⟩
  intro S' hS' hS'_reg c hc Q hQ
  exact ((hc P₁ hP₁).trans (hGRO.2.2.2 S' hS' (hS'_reg P₁ hP₁).1 (hS'_reg P₁ hP₁).2)).trans
    (hmin Q hQ)

end OptimalityDefinitions

section SimpleNullGRO

private theorem ae_pos_of_eq_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P₁ Q₀ : Measure Ω} {L : Ω → ℝ} (hL_meas : Measurable L)
    (hP₁ : P₁ = Q₀.withDensity fun ω ↦ ENNReal.ofReal (L ω)) :
    ∀ᵐ ω ∂P₁, 0 < L ω := by
  rw [ae_iff]
  have hzero : P₁ {ω | L ω ≤ 0} = 0 := by
    have hset : MeasurableSet {ω | L ω ≤ 0} := measurableSet_le hL_meas measurable_const
    rw [hP₁, withDensity_apply _ hset]
    have hfn : ∀ ω ∈ {ω | L ω ≤ 0}, ENNReal.ofReal (L ω) = 0 := fun ω hω ↦
      ENNReal.ofReal_eq_zero.2 hω
    rw [setLIntegral_congr_fun hset hfn, lintegral_zero]
  simpa only [not_lt] using hzero

private theorem isEVariable_of_eq_withDensity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P₁ Q₀ : Measure Ω} [IsProbabilityMeasure P₁] {L : Ω → ℝ} (hL_meas : Measurable L)
    (hL_nn : 0 ≤ᵐ[Q₀] L)
    (hP₁ : P₁ = Q₀.withDensity fun ω ↦ ENNReal.ofReal (L ω)) :
    IsEVariable L Q₀ := by
  have hlint : ∫⁻ ω, ENNReal.ofReal (L ω) ∂Q₀ = 1 := by
    rw [← Measure.restrict_univ (μ := Q₀), ← withDensity_apply _ MeasurableSet.univ, ← hP₁,
      measure_univ]
  have hint : Integrable L Q₀ := by
    refine ⟨hL_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have heq : (fun ω ↦ ‖L ω‖ₑ) =ᵐ[Q₀] fun ω ↦ ENNReal.ofReal (L ω) := by
      filter_upwards [hL_nn] with ω (hω : 0 ≤ L ω)
      exact Real.eNorm_eq_ofReal hω
    rw [lintegral_congr_ae heq, hlint]
    exact ENNReal.one_lt_top
  refine ⟨hint, hL_nn, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hL_nn hL_meas.aestronglyMeasurable, hlint,
    ENNReal.toReal_one]

/-- **Simple-null likelihood-ratio GRO theorem** (`withDensity` form): if `P₁` is a probability
measure with `Q₀`-density `L`, and `Real.log ∘ L` is `P₁`-integrable, then `L` is GRO for `P₁`
against `{Q₀}` (and against `eVariableClass {Q₀}`). -/
theorem isGRO_likelihoodRatio_simpleNull {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P₁ Q₀ : Measure Ω} [IsProbabilityMeasure P₁] {L : Ω → ℝ}
    (hL_meas : Measurable L) (hL_nn : 0 ≤ᵐ[Q₀] L)
    (hP₁ : P₁ = Q₀.withDensity fun ω ↦ ENNReal.ofReal (L ω))
    (hL_int : Integrable (fun ω ↦ Real.log (L ω)) P₁) :
    IsGRO L P₁ (eVariableClass {Q₀}) := by
  have hL_pos : ∀ᵐ ω ∂P₁, 0 < L ω := ae_pos_of_eq_withDensity hL_meas hP₁
  have hL_evar : IsEVariable L Q₀ := isEVariable_of_eq_withDensity hL_meas hL_nn hP₁
  refine ⟨fun Q hQ ↦ mem_singleton_iff.1 hQ ▸ hL_evar, hL_pos, hL_int,
    fun S' hS' hS'_pos hS'_int ↦ ?_⟩
  have hS'_Q₀ : IsEVariable S' Q₀ := hS' Q₀ (mem_singleton Q₀)
  have hprod_int : Integrable (fun ω ↦ L ω * (S' ω / L ω)) Q₀ := by
    refine hS'_Q₀.integrable.mono'
      (hL_meas.aestronglyMeasurable.mul
        (hS'_Q₀.integrable.aestronglyMeasurable.aemeasurable.div
          hL_meas.aemeasurable).aestronglyMeasurable) ?_
    filter_upwards [hL_nn, hS'_Q₀.ae_nonneg] with ω _ (hS0 : 0 ≤ S' ω)
    by_cases hLpos : L ω = 0
    · rw [hLpos, zero_mul, norm_zero]; exact hS0
    · rw [mul_div_cancel₀ _ hLpos, Real.norm_eq_abs, abs_of_nonneg hS0]
  have hdiv_int : Integrable (fun ω ↦ S' ω / L ω) P₁ := by
    rw [hP₁]
    refine (TauCeti.Probability.integrable_withDensity_ofReal_iff hL_meas.aemeasurable
      hL_nn).2 ?_
    simpa only [smul_eq_mul] using hprod_int
  have hdiv_le : ∫ ω, S' ω / L ω ∂P₁ ≤ 1 := by
    rw [hP₁, TauCeti.Probability.integral_withDensity_ofReal hL_meas.aemeasurable hL_nn]
    have hle_S' : (fun ω ↦ L ω • (S' ω / L ω)) ≤ᵐ[Q₀] S' := by
      filter_upwards [hL_nn, hS'_Q₀.ae_nonneg] with ω _ (hS0 : 0 ≤ S' ω)
      by_cases hLpos : L ω = 0
      · simp only [hLpos, zero_smul]; exact hS0
      · simp only [smul_eq_mul, mul_div_cancel₀ _ hLpos, le_rfl]
    have hsmul_int : Integrable (fun ω ↦ L ω • (S' ω / L ω)) Q₀ := by
      simpa only [smul_eq_mul] using hprod_int
    exact (integral_mono_ae hsmul_int hS'_Q₀.integrable hle_S').trans hS'_Q₀.integral_le_one
  have hgibbs : (fun ω ↦ Real.log (S' ω) - Real.log (L ω)) ≤ᵐ[P₁]
      fun ω ↦ S' ω / L ω - 1 := by
    filter_upwards [hS'_pos, hL_pos] with ω hSω hLω
    rw [← Real.log_div hSω.ne' hLω.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hSω hLω)
  have hsub_int_L : Integrable (fun ω ↦ Real.log (S' ω) - Real.log (L ω)) P₁ :=
    hS'_int.sub hL_int
  have hsub_int_R : Integrable (fun ω ↦ S' ω / L ω - 1) P₁ :=
    hdiv_int.sub (integrable_const 1)
  have hint_le := integral_mono_ae hsub_int_L hsub_int_R hgibbs
  rw [integral_sub hS'_int hL_int, integral_sub hdiv_int (integrable_const 1), integral_const,
    probReal_univ, one_smul] at hint_le
  linarith

/-- **Simple-null likelihood-ratio GRO theorem** (`setIntegral` form): if `L` is nonnegative
`Q₀`-a.e., `Q₀`-integrable, and satisfies `∫ ω in F, L ω ∂Q₀ = P₁.real F` for all measurable `F`,
then `L` is GRO for `P₁` against `{Q₀}`. -/
theorem isGRO_likelihoodRatio_of_setIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P₁ Q₀ : Measure Ω} [IsProbabilityMeasure P₁] {L : Ω → ℝ}
    (hL_meas : Measurable L) (hL_nn : 0 ≤ᵐ[Q₀] L) (hL_int_Q₀ : Integrable L Q₀)
    (hLR : ∀ F : Set Ω, MeasurableSet F → ∫ ω in F, L ω ∂Q₀ = P₁.real F)
    (hL_log_int : Integrable (fun ω ↦ Real.log (L ω)) P₁) :
    IsGRO L P₁ (eVariableClass {Q₀}) := by
  have hP₁ : P₁ = Q₀.withDensity fun ω ↦ ENNReal.ofReal (L ω) := by
    ext F hF
    rw [withDensity_apply _ hF, ← ofReal_integral_eq_lintegral_ofReal hL_int_Q₀.integrableOn
      (ae_restrict_of_ae hL_nn), hLR F hF, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top P₁ F)]
  exact isGRO_likelihoodRatio_simpleNull hL_meas hL_nn hP₁ hL_log_int

/-- **Kullback–Leibler formulation of simple-null GRO**: when `P₁ ≪ Q₀` and `klDiv P₁ Q₀ ≠ ⊤`,
the Radon–Nikodym derivative `ω ↦ (P₁.rnDeriv Q₀ ω).toReal` is GRO for `P₁` against `{Q₀}` and
attains exact expected log-growth `(klDiv P₁ Q₀).toReal`. -/
theorem isGRO_rnDeriv_klDiv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P₁ Q₀ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₀]
    (h_ac : P₁ ≪ Q₀) (h_kl : klDiv P₁ Q₀ ≠ ⊤) :
    IsGRO (fun ω ↦ (P₁.rnDeriv Q₀ ω).toReal) P₁ (eVariableClass {Q₀}) ∧
      ∫ ω, Real.log ((P₁.rnDeriv Q₀ ω).toReal) ∂P₁ = (klDiv P₁ Q₀).toReal := by
  have hL_meas : Measurable fun ω ↦ (P₁.rnDeriv Q₀ ω).toReal :=
    (Measure.measurable_rnDeriv P₁ Q₀).ennreal_toReal
  have hL_nn : 0 ≤ᵐ[Q₀] fun ω ↦ (P₁.rnDeriv Q₀ ω).toReal :=
    Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hP₁ : P₁ = Q₀.withDensity fun ω ↦ ENNReal.ofReal (P₁.rnDeriv Q₀ ω).toReal := by
    have hae : (fun ω ↦ ENNReal.ofReal (P₁.rnDeriv Q₀ ω).toReal) =ᵐ[Q₀] P₁.rnDeriv Q₀ := by
      filter_upwards [Measure.rnDeriv_lt_top P₁ Q₀] with ω hω
      exact ENNReal.ofReal_toReal hω.ne
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq P₁ Q₀ h_ac]
  have h_int : Integrable (fun ω ↦ Real.log (P₁.rnDeriv Q₀ ω).toReal) P₁ := by
    simpa only [← llr_def] using (klDiv_ne_top_iff.1 h_kl).2
  have h_eq : ∫ ω, Real.log (P₁.rnDeriv Q₀ ω).toReal ∂P₁ = (klDiv P₁ Q₀).toReal := by
    have heq_kl := toReal_klDiv_of_measure_eq h_ac (by simp : P₁ univ = Q₀ univ)
    simpa only [llr_def] using heq_kl.symm
  exact ⟨isGRO_likelihoodRatio_simpleNull hL_meas hL_nn hP₁ h_int, h_eq⟩

/-- **Benchmark warning lemma for Mathlib's `Real.log 0 = 0` totalization**: on `Bool` with fair
coin `P = bernoulliBoolMeasure (1 / 2)`, the constant `1` is genuinely GRO for `P` against `{P}`,
whereas the `P`-e-variable `S' = (2, 0)` vanishes on `false` and achieves a spurious positive
totalized integral `∫ b, Real.log (S' b) ∂P = Real.log 2 / 2 > 0 = ∫ b, Real.log 1 ∂P`, showing
why the `∀ᵐ ω ∂P₁, 0 < S' ω` guard in `IsGRO` is essential. -/
theorem exists_bool_uniform_log_zero_counterexample :
    ∃ (P : Measure Bool) (S' : Bool → ℝ),
      IsProbabilityMeasure P ∧
      IsGRO (fun _ ↦ 1) P (eVariableClass {P}) ∧
      S' ∈ eVariableClass {P} ∧
      ¬ (∀ᵐ b ∂P, 0 < S' b) ∧
      ∫ _, Real.log (1 : ℝ) ∂P < ∫ b, Real.log (S' b) ∂P := by
  let P := bernoulliBoolMeasure (1 / 2 : ℝ)
  let S' : Bool → ℝ := fun b ↦ if b then 2 else 0
  have hP : IsProbabilityMeasure P :=
    isProbabilityMeasure_bernoulliBoolMeasure ⟨by norm_num, by norm_num⟩
  have hint_const : Integrable (fun b : Bool ↦ Real.log ((fun _ ↦ (1 : ℝ)) b)) P :=
    Integrable.of_finite
  have hGRO : IsGRO (fun _ ↦ (1 : ℝ)) P (eVariableClass {P}) := by
    refine isGRO_likelihoodRatio_simpleNull measurable_const
      (Eventually.of_forall fun _ ↦ zero_le_one) ?_ hint_const
    simp [withDensity_const, ENNReal.ofReal_one]
  have hS'_evar : IsEVariable S' P := by
    refine ⟨Integrable.of_finite, Eventually.of_forall fun b ↦ by cases b <;> norm_num [S'], ?_⟩
    rw [integral_fintype Integrable.of_finite]
    have hT : P.real {true} = 1 / 2 := by
      simp [measureReal_def, P, bernoulliBoolMeasure_singleton]
    have hF : P.real {false} = 1 / 2 := by
      simp [measureReal_def, P, bernoulliBoolMeasure_singleton]
      norm_num
    simp only [Fintype.sum_bool, smul_eq_mul]
    rw [hT, hF]
    norm_num [S']
  have hnot_pos : ¬ (∀ᵐ b ∂P, 0 < S' b) := by
    intro h
    have h0 : P {b : Bool | ¬ 0 < S' b} = 0 := ae_iff.1 h
    have hfalse : {b : Bool | ¬ 0 < S' b} = {false} := by
      ext b; cases b <;> norm_num [S']
    rw [hfalse, bernoulliBoolMeasure_singleton] at h0
    norm_num at h0
  have hlt : ∫ b, Real.log (1 : ℝ) ∂P < ∫ b, Real.log (S' b) ∂P := by
    have hlhs : ∫ b, Real.log (1 : ℝ) ∂P = 0 := by simp
    have hrhs : ∫ b, Real.log (S' b) ∂P = (1 / 2 : ℝ) * Real.log 2 := by
      rw [integral_fintype Integrable.of_finite]
      have hT : P.real {true} = 1 / 2 := by
        simp [measureReal_def, P, bernoulliBoolMeasure_singleton]
      simp only [Fintype.sum_bool, smul_eq_mul, S', Bool.false_eq_true, ite_true, ite_false,
        Real.log_zero, mul_zero, add_zero]
      rw [hT]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hlhs, hrhs]
    positivity
  exact ⟨P, S', hP, hGRO, fun Q hQ ↦ mem_singleton_iff.1 hQ ▸ hS'_evar, hnot_pos, hlt⟩

end SimpleNullGRO

section StoppedStoppingHelper

private theorem isGRO_stoppedValue_indicator_of_setIntegral {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {P₀ P₁ : Measure Ω}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] {M : ℕ → Ω → ℝ}
    (hM_mart : IsTestMartingale M ℱ P₀)
    (hLR : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A → ∫ ω in A, M n ω ∂P₀ = P₁.real A)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ᵐ ω ∂P₁, τ ω ≠ ⊤)
    (hlog_int : Integrable
      (fun ω ↦ Real.log ({x | τ x ≠ ⊤}.indicator (stoppedValue M τ) ω)) P₁) :
    IsGRO ({x | τ x ≠ ⊤}.indicator (stoppedValue M τ)) P₁
      (stoppedEVariableClass ℱ τ hτ {P₀}) := by
  let Mτ : Ω → ℝ := {x | τ x ≠ ⊤}.indicator (stoppedValue M τ)
  have hMτ_meas_τ : Measurable[hτ.measurableSpace] Mτ :=
    (hM_mart.stronglyAdapted.adapted.measurable_stoppedValue hτ).indicator
      ((measurableSet_singleton (⊤ : WithTop ℕ)).compl.preimage hτ.measurable)
  have hMτ_smeas_τ : StronglyMeasurable[hτ.measurableSpace] Mτ := hMτ_meas_τ.stronglyMeasurable
  have hMτ_evar : IsEVariable Mτ P₀ :=
    hM_mart.isEProcess.isEVariable_stoppedValue_indicator hτ
  have hm_le := hτ.measurableSpace_le
  have hae_trim : ∀ {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable[hτ.measurableSpace] f)
      {s : Set ℝ} (hs : MeasurableSet s), (∀ᵐ ω ∂μ, f ω ∈ s) → ∀ᵐ ω ∂(μ.trim hm_le), f ω ∈ s := by
    intro μ f hf s hs hae
    have h0 : (μ.trim hm_le) (f ⁻¹' sᶜ) = 0 := by
      rw [trim_measurableSet_eq hm_le (hf hs.compl)]; exact ae_iff.1 hae
    exact ae_iff.2 h0
  have hLR_τ : ∀ F : Set Ω, MeasurableSet[hτ.measurableSpace] F →
      ∫ ω in F, Mτ ω ∂P₀ = P₁.real F := fun F hF ↦ by
    have hF_Ω : MeasurableSet F := hm_le _ hF
    have htop_Ω : MeasurableSet {x | τ x = ⊤} :=
      hm_le _ ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage hτ.measurable)
    have hdisj : Disjoint (F ∩ {x | τ x ≠ ⊤}) (F ∩ {x | τ x = ⊤}) :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.2
    have hun : F ∩ {x | τ x ≠ ⊤} ∪ F ∩ {x | τ x = ⊤} = F := by
      ext ω; by_cases hω : τ ω = ⊤ <;> simp [hω]
    have hset_eq : ∫ ω in F, Mτ ω ∂P₀ =
        ∫ ω in F ∩ {x | τ x ≠ ⊤}, stoppedValue M τ ω ∂P₀ := by
      have hpart : ∫ ω in F, Mτ ω ∂P₀ =
          (∫ ω in F ∩ {x | τ x ≠ ⊤}, Mτ ω ∂P₀) + ∫ ω in F ∩ {x | τ x = ⊤}, Mτ ω ∂P₀ := by
        rw [← setIntegral_union hdisj (hF_Ω.inter htop_Ω) hMτ_evar.integrable.integrableOn
          hMτ_evar.integrable.integrableOn, hun]
      have h0_int : ∫ ω in F ∩ {x | τ x = ⊤}, Mτ ω ∂P₀ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun _ hω ↦ indicator_of_notMem (not_not.2 hω.2) _
      rw [hpart, h0_int, add_zero]
      exact setIntegral_congr_fun (hF_Ω.inter htop_Ω.compl) fun _ hω ↦ indicator_of_mem hω.2 _
    have hwald := setIntegral_stoppedValue_eq_measureReal hM_mart.stronglyAdapted hM_mart.ae_nonneg
      hLR hτ hF
    have hP₁_null : P₁ {x | τ x = ⊤} = 0 := by simpa only [not_not] using ae_iff.1 hfin
    have hzero_inter : P₁.real (F ∩ {x | τ x = ⊤}) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top _ _)).2
        (measure_mono_null inter_subset_right hP₁_null)
    rw [hset_eq, hwald.2]
    conv_rhs => rw [← hun, measureReal_union hdisj (hF_Ω.inter htop_Ω)]
    rw [hzero_inter, add_zero]
  let P₁_τ : @Measure Ω hτ.measurableSpace := P₁.trim hm_le
  let P₀_τ : @Measure Ω hτ.measurableSpace := P₀.trim hm_le
  have hP₁_τ_prob : IsProbabilityMeasure P₁_τ :=
    ⟨by rw [trim_measurableSet_eq hm_le MeasurableSet.univ]; exact measure_univ⟩
  have hMτ_int_τ : Integrable Mτ P₀_τ := hMτ_evar.integrable.trim hm_le hMτ_smeas_τ
  have hMτ_nn_τ : 0 ≤ᵐ[P₀_τ] Mτ := hae_trim hMτ_meas_τ measurableSet_Ici hMτ_evar.ae_nonneg
  have hlog_int_τ : Integrable (fun ω ↦ Real.log (Mτ ω)) P₁_τ :=
    hlog_int.trim hm_le (Real.measurable_log.comp hMτ_meas_τ).stronglyMeasurable
  have hGRO_τ : @IsGRO Ω hτ.measurableSpace Mτ P₁_τ (eVariableClass {P₀_τ}) :=
    @isGRO_likelihoodRatio_simpleNull Ω hτ.measurableSpace P₁_τ P₀_τ hP₁_τ_prob Mτ
      hMτ_meas_τ hMτ_nn_τ
      (by
        refine @Measure.ext Ω hτ.measurableSpace _ _ fun F hF ↦ ?_
        rw [withDensity_apply _ hF, ← ofReal_integral_eq_lintegral_ofReal hMτ_int_τ.integrableOn
          (ae_restrict_of_ae hMτ_nn_τ), ← setIntegral_trim hm_le hMτ_smeas_τ hF, hLR_τ F hF,
          measureReal_def, trim_measurableSet_eq hm_le hF,
          ENNReal.ofReal_toReal (measure_ne_top P₁ F)])
      hlog_int_τ
  refine ⟨⟨hMτ_smeas_τ, fun Q hQ ↦ mem_singleton_iff.1 hQ ▸ hMτ_evar⟩,
    ae_of_ae_trim hm_le hGRO_τ.2.1, hlog_int, fun S' hS' hS'_pos hS'_int ↦ ?_⟩
  have hS'_meas_τ : Measurable[hτ.measurableSpace] S' := hS'.1.measurable
  have hS'_Q₀ : IsEVariable S' P₀ := hS'.2 P₀ (mem_singleton P₀)
  have hS'_τ : IsEVariable S' P₀_τ :=
    ⟨hS'_Q₀.integrable.trim hm_le hS'.1, hae_trim hS'_meas_τ measurableSet_Ici hS'_Q₀.ae_nonneg,
      by rw [← integral_trim hm_le hS'.1]; exact hS'_Q₀.integral_le_one⟩
  have hS'_pos_τ : ∀ᵐ ω ∂P₁_τ, 0 < S' ω := hae_trim hS'_meas_τ measurableSet_Ioi hS'_pos
  have hS'_int_τ : Integrable (fun ω ↦ Real.log (S' ω)) P₁_τ :=
    hS'_int.trim hm_le (Real.measurable_log.comp hS'_meas_τ).stronglyMeasurable
  have hle_τ := hGRO_τ.2.2.2 S' (fun Q hQ ↦ mem_singleton_iff.1 hQ ▸ hS'_τ) hS'_pos_τ hS'_int_τ
  rw [integral_trim (f := fun ω ↦ Real.log (S' ω)) hm_le
      (Real.measurable_log.comp hS'_meas_τ).stronglyMeasurable,
    integral_trim (f := fun ω ↦ Real.log (Mτ ω)) hm_le
      (Real.measurable_log.comp hMτ_meas_τ).stronglyMeasurable]
  exact hle_τ

end StoppedStoppingHelper

section MixtureGROAndLOAVEV

private theorem isProbabilityMeasure_bind {Ω : Type*} [MeasurableSpace Ω] {P : ℝ → Measure Ω}
    {Δ : Set ℝ} {W : Measure ℝ} [IsProbabilityMeasure W] (hW_supp : W Δᶜ = 0)
    (hprob : ∀ δ ∈ Δ, IsProbabilityMeasure (P δ)) (hP_meas : AEMeasurable P W) :
    IsProbabilityMeasure (W.bind P) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ hP_meas]
  have hae : (fun δ' ↦ P δ' univ) =ᵐ[W] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [ae_iff.2 hW_supp] with δ' hδ'; let _ := hprob δ' hδ'; exact measure_univ
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, one_mul]

private theorem setIntegral_mixtureLR_eq_bind {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L) (hΔ : MeasurableSet Δ)
    (hl_joint : ∀ n, Measurable fun p : ℝ × β n ↦ l p.1 n p.2)
    {W : Measure ℝ} [IsProbabilityMeasure W] (hW_supp : W Δᶜ = 0)
    (hP_meas : AEMeasurable P W) {n : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ n] A) :
    ∫ ω in A, mixtureLR W L n ω ∂P δ₀ = (W.bind P).real A := by
  let _ := hLR.2.1 δ₀ hLR.1
  let _ : IsProbabilityMeasure (W.bind P) := isProbabilityMeasure_bind hW_supp hLR.2.1 hP_meas
  have hA_Ω : MeasurableSet A := ℱ.le n A hA
  let lΔ : ℝ × β n → ℝ := (Δ ×ˢ univ).indicator fun p ↦ l p.1 n p.2
  have hlΔ_meas : Measurable lΔ := (hl_joint n).indicator (hΔ.prod MeasurableSet.univ)
  have hlΔ_nn : ∀ p, 0 ≤ lΔ p := fun p ↦ by
    dsimp only [lΔ]; by_cases hp : p ∈ Δ ×ˢ (univ : Set (β n))
    · rw [indicator_of_mem hp]; exact hLR.2.2.2.2.2.1 p.1 (mem_prod.1 hp).1 n p.2
    · rw [indicator_of_notMem hp]
  let gΔ : ℝ × Ω → ℝ := fun q ↦ lΔ (q.1, X n q.2)
  have hgΔ_meas : Measurable gΔ :=
    hlΔ_meas.comp (measurable_fst.prodMk ((hLR.measurable_X n).comp measurable_snd))
  have hmix_eq : ∀ ω, mixtureLR W L n ω = ∫ δ', gΔ (δ', ω) ∂W := fun ω ↦ by
    rw [mixtureLR_def]; refine integral_congr_ae ?_
    filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
    dsimp only [gΔ, lΔ]
    rw [indicator_of_mem (mem_prod.2 ⟨hδ', mem_univ _⟩), hLR.2.2.2.2.2.2.1 δ' hδ' n ω]
  have hgΔ_int : Integrable gΔ (W.prod (P δ₀)) := by
    refine ⟨hgΔ_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    have h_enorm : (fun q : ℝ × Ω ↦ ‖gΔ q‖ₑ) = fun q ↦ ENNReal.ofReal (gΔ q) :=
      funext fun q ↦ Real.eNorm_eq_ofReal (hlΔ_nn (q.1, X n q.2))
    rw [h_enorm, lintegral_prod _ hgΔ_meas.ennreal_ofReal.aemeasurable]
    have hle1 : ∫⁻ δ', ∫⁻ ω, ENNReal.ofReal (gΔ (δ', ω)) ∂P δ₀ ∂W ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂W := by
      refine lintegral_mono fun δ' ↦ ?_
      by_cases hmem : δ' ∈ Δ
      · have heq_ω : (fun ω ↦ ENNReal.ofReal (gΔ (δ', ω))) = fun ω ↦ ENNReal.ofReal (L δ' n ω) := by
          ext ω; dsimp only [gΔ, lΔ]
          rw [indicator_of_mem (mem_prod.2 ⟨hmem, mem_univ _⟩), hLR.2.2.2.2.2.2.1 δ' hmem n ω]
        rw [heq_ω]; let _ := hLR.2.1 δ' hmem
        simpa only [Measure.restrict_univ, measure_univ] using
          (hLR.setLIntegral_eq hmem n (@MeasurableSet.univ Ω (ℱ n))).le
      · have heq0 : (fun ω ↦ ENNReal.ofReal (gΔ (δ', ω))) = fun _ ↦ (0 : ℝ≥0∞) := by
          ext ω; dsimp only [gΔ, lΔ]
          rw [indicator_of_notMem (fun h : (δ', X n ω) ∈ Δ ×ˢ univ ↦ hmem (mem_prod.1 h).1),
            ENNReal.ofReal_zero]
        rw [heq0, lintegral_zero]
        exact zero_le_one
    exact (hle1.trans_eq (by simp)).trans_lt ENNReal.one_lt_top
  have hg_res : Integrable gΔ (W.prod ((P δ₀).restrict A)) :=
    hgΔ_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hint_real : ∫ δ', (P δ').real A ∂W = (W.bind P).real A := by
    have hlint_eq : ∫⁻ δ', ENNReal.ofReal ((P δ').real A) ∂W = (W.bind P) A := by
      rw [Measure.bind_apply hA_Ω hP_meas]; refine lintegral_congr_ae ?_
      filter_upwards [ae_iff.2 hW_supp] with δ' hδ'; let _ := hLR.2.1 δ' hδ'
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (P δ') A)]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((Measure.measurable_coe hA_Ω).comp_aemeasurable hP_meas).ennreal_toReal.aestronglyMeasurable,
      hlint_eq, measureReal_def]
  calc ∫ ω in A, mixtureLR W L n ω ∂P δ₀
      = ∫ ω in A, (∫ δ', gΔ (δ', ω) ∂W) ∂P δ₀ := setIntegral_congr_fun hA_Ω fun ω _ ↦ hmix_eq ω
    _ = ∫ δ', (∫ ω in A, gΔ (δ', ω) ∂P δ₀) ∂W := by
        rw [← integral_prod_symm gΔ hg_res, integral_prod _ hg_res]
    _ = ∫ δ', (P δ').real A ∂W := by
        refine integral_congr_ae ?_; filter_upwards [ae_iff.2 hW_supp] with δ' hδ'
        have hfn : (fun ω ↦ gΔ (δ', ω)) = L δ' n := by
          ext ω; dsimp only [gΔ, lΔ]
          rw [indicator_of_mem (mem_prod.2 ⟨hδ', mem_univ _⟩), hLR.2.2.2.2.2.2.1 δ' hδ' n ω]
        rw [hfn, hLR.2.2.2.2.2.2.2 δ' hδ' n A hA]
    _ = (W.bind P).real A := hint_real

/-- **Mixture-supermartingale stopped GRO theorem** (`{ω | τ ω ≠ ⊤}.indicator` form): for any
probability prior `W` concentrated on `{δ' ∈ Δ | δ₀ ≤ δ'}` and any stopping time `τ` that is
`(W.bind P)`-a.e. finite with `(W.bind P)`-integrable stopped log-value, the stopped mixture
supermartingale `{x | τ x ≠ ⊤}.indicator (stoppedValue (mixtureLR W L) τ)` is GRO for `W.bind P`
against the composite one-sided null `P '' {δ ∈ Δ | δ ≤ δ₀}` over `ℱ_τ`-measurable e-variables.
-/
theorem isGRO_stoppedValue_indicator_mixtureLR {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    (hΔ : MeasurableSet Δ) (hl_joint : ∀ n, Measurable fun p : ℝ × β n ↦ l p.1 n p.2)
    (W : Measure ℝ) [IsProbabilityMeasure W] (hW_supp : W {δ' ∈ Δ | δ₀ ≤ δ'}ᶜ = 0)
    (hP_meas : AEMeasurable P W)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hfin : ∀ᵐ ω ∂(W.bind P), τ ω ≠ ⊤)
    (hlog_int : Integrable
      (fun ω ↦ Real.log ({x | τ x ≠ ⊤}.indicator (stoppedValue (mixtureLR W L) τ) ω))
      (W.bind P)) :
    IsGRO ({x | τ x ≠ ⊤}.indicator (stoppedValue (mixtureLR W L) τ)) (W.bind P)
      (stoppedEVariableClass ℱ τ hτ (P '' {δ ∈ Δ | δ ≤ δ₀})) := by
  let _ := hLR.2.1 δ₀ hLR.1
  have hW_Δ : W Δᶜ = 0 := measure_mono_null (compl_subset_compl.2 (sep_subset Δ _)) hW_supp
  let _ : IsProbabilityMeasure (W.bind P) := isProbabilityMeasure_bind hW_Δ hLR.2.1 hP_meas
  have hM_mart : IsTestMartingale (mixtureLR W L) ℱ (P δ₀) :=
    isTestMartingale_mixture_of_filtrationLikelihoodRatio hLR hΔ hl_joint W hW_Δ
  have hGRO_simple := isGRO_stoppedValue_indicator_of_setIntegral hM_mart
    (fun _ _ hA ↦ setIntegral_mixtureLR_eq_bind hLR hΔ hl_joint hW_Δ hP_meas hA) hτ hfin hlog_int
  refine isGRO_stopped_enlarge_null (Hₐ := {P δ₀}) (H_b := P '' {δ ∈ Δ | δ ≤ δ₀})
    (singleton_subset_iff.2 ⟨δ₀, ⟨hLR.1, le_rfl⟩, rfl⟩) hGRO_simple ?_
  rintro Q ⟨δ, ⟨hδ, hle₀⟩, rfl⟩
  let _ := hLR.2.1 δ hδ
  exact (isEProcess_mixture_of_sufficient_mlr hLR hSuff hΔ hl_joint W hW_supp hδ
    hle₀).isEVariable_stoppedValue_indicator hτ

/-- **Mixture-supermartingale stopped GRO theorem** (`stoppedValue` form for everywhere-finite
stopping times `∀ ω, τ ω ≠ ⊤`). -/
theorem isGRO_stoppedValue_mixtureLR {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    (hΔ : MeasurableSet Δ) (hl_joint : ∀ n, Measurable fun p : ℝ × β n ↦ l p.1 n p.2)
    (W : Measure ℝ) [IsProbabilityMeasure W] (hW_supp : W {δ' ∈ Δ | δ₀ ≤ δ'}ᶜ = 0)
    (hP_meas : AEMeasurable P W)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hfin : ∀ ω, τ ω ≠ ⊤)
    (hlog_int : Integrable (fun ω ↦ Real.log (stoppedValue (mixtureLR W L) τ ω)) (W.bind P)) :
    IsGRO (stoppedValue (mixtureLR W L) τ) (W.bind P)
      (stoppedEVariableClass ℱ τ hτ (P '' {δ ∈ Δ | δ ≤ δ₀})) := by
  have hind : {x | τ x ≠ ⊤}.indicator (stoppedValue (mixtureLR W L) τ) =
      stoppedValue (mixtureLR W L) τ := by
    ext ω; simp [hfin ω]
  rw [← hind]
  exact isGRO_stoppedValue_indicator_mixtureLR hLR hSuff hΔ hl_joint W hW_supp hP_meas hτ
    (Eventually.of_forall hfin) (hind.symm ▸ hlog_int)

/-- **Mixture-supermartingale LOAVEV theorem** (Section 3, `\label{sec:discussion}`): under
`IsFiltrationLikelihoodRatio` and `HasStepwiseMLRSufficiency`, for any probability prior `W`
concentrated on `{δ' ∈ Δ | δ₀ ≤ δ'}`, the mixture likelihood-ratio process `mixtureLR W L`
satisfies `IsLOAVEV` for `W.bind P` against the one-sided composite null
`P '' {δ ∈ Δ | δ ≤ δ₀}`. -/
theorem isLOAVEV_mixtureLR {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    (hΔ : MeasurableSet Δ) (hl_joint : ∀ n, Measurable fun p : ℝ × β n ↦ l p.1 n p.2)
    (W : Measure ℝ) [IsProbabilityMeasure W] (hW_supp : W {δ' ∈ Δ | δ₀ ≤ δ'}ᶜ = 0)
    (hP_meas : AEMeasurable P W) :
    IsLOAVEV (mixtureLR W L) ℱ (W.bind P) (P '' {δ ∈ Δ | δ ≤ δ₀}) :=
  fun _ hτ hfin hlog_int ↦
    isGRO_stoppedValue_indicator_mixtureLR hLR hSuff hΔ hl_joint W hW_supp hP_meas hτ hfin hlog_int

end MixtureGROAndLOAVEV

section RepairedGROW

/-- **Monotone-stopped GROW repair**: if `L δPlus` satisfies `IsFiltrationLikelihoodRatio` and
`HasStepwiseMLRSufficiency` (`δ₀ ≤ δPlus`), and the stopped expected log-growth under `P δ` is
minimized at `δPlus` over `{δ ∈ Δ | δPlus ≤ δ}`, then the stopped process is GROW for
`P '' {δ ∈ Δ | δPlus ≤ δ}` against `P '' {δ ∈ Δ | δ ≤ δ₀}` over `ℱ_τ`-measurable e-variables.
-/
theorem isGROW_stoppedValue_of_monotone {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    {δPlus : ℝ} (hδPlus : δPlus ∈ Δ) (hlePlus : δ₀ ≤ δPlus)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (hfin : ∀ᵐ ω ∂P δPlus, τ ω ≠ ⊤)
    (hlog_int : ∀ δ ∈ Δ, δPlus ≤ δ → Integrable
      (fun ω ↦ Real.log ({x | τ x ≠ ⊤}.indicator (stoppedValue (L δPlus) τ) ω)) (P δ))
    (hpos : ∀ δ ∈ Δ, δPlus ≤ δ → ∀ᵐ ω ∂P δ,
      0 < {x | τ x ≠ ⊤}.indicator (stoppedValue (L δPlus) τ) ω)
    (hmin : ∀ δ ∈ Δ, δPlus ≤ δ →
      ∫ ω, Real.log ({x | τ x ≠ ⊤}.indicator (stoppedValue (L δPlus) τ) ω) ∂P δPlus ≤
        ∫ ω, Real.log ({x | τ x ≠ ⊤}.indicator (stoppedValue (L δPlus) τ) ω) ∂P δ) :
    IsGROW ({x | τ x ≠ ⊤}.indicator (stoppedValue (L δPlus) τ))
      (P '' {δ ∈ Δ | δPlus ≤ δ})
      (stoppedEVariableClass ℱ τ hτ (P '' {δ ∈ Δ | δ ≤ δ₀})) := by
  let _ := hLR.2.1 δ₀ hLR.1
  let _ := hLR.2.1 δPlus hδPlus
  have hmart : IsTestMartingale (L δPlus) ℱ (P δ₀) :=
    isTestMartingale_of_filtrationLikelihoodRatio hLR hδPlus
  have hGRO_simple := isGRO_stoppedValue_indicator_of_setIntegral hmart
    (fun n A hA ↦ hLR.2.2.2.2.2.2.2 δPlus hδPlus n A hA) hτ hfin
    (hlog_int δPlus hδPlus le_rfl)
  have hGRO_null : IsGRO ({x | τ x ≠ ⊤}.indicator (stoppedValue (L δPlus) τ)) (P δPlus)
      (stoppedEVariableClass ℱ τ hτ (P '' {δ ∈ Δ | δ ≤ δ₀})) := by
    refine isGRO_stopped_enlarge_null (singleton_subset_iff.2 ⟨δ₀, ⟨hLR.1, le_rfl⟩, rfl⟩)
      hGRO_simple ?_
    rintro Q ⟨δ, ⟨hδ, hle₀⟩, rfl⟩
    let _ := hLR.2.1 δ hδ
    exact (isEProcess_of_sufficient_mlr hLR hSuff hδ hδPlus hle₀
      hlePlus).isEVariable_stoppedValue_indicator hτ
  refine isGROW_of_isGRO_at_min ⟨δPlus, ⟨hδPlus, le_rfl⟩, rfl⟩ hGRO_null ?_ ?_
  · rintro Q ⟨δ, ⟨hδ, hle⟩, rfl⟩
    exact ⟨hpos δ hδ hle, hlog_int δ hδ hle⟩
  · rintro Q ⟨δ, ⟨hδ, hle⟩, rfl⟩
    exact hmin δ hδ hle

private theorem ae_eq_statLR_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    {δ δPlus : ℝ} (hδ : δ ∈ Δ) (hδPlus : δPlus ∈ Δ) (k : ℕ) :
    L δPlus (k + 1) =ᵐ[P δ] fun ω ↦ statLR (fT k) (S k) δ₀ δPlus (T k ω) := by
  let _ := hLR.2.1 δ₀ hLR.1
  let _ := hLR.2.1 δ hδ
  have hMLR := (hSuff.2.1 k).hasMLRProperty
  let N : Set Ω := {ω | L δPlus (k + 1) ω ≠ statLR (fT k) (S k) δ₀ δPlus (T k ω)}
  have hrPlus : Measurable (statLR (fT k) (S k) δ₀ δPlus) :=
    measurable_statLR hMLR.measurableSet (hMLR.measurable hδPlus) (hMLR.measurable hLR.1)
  have hN_meas : MeasurableSet[ℱ (k + 1)] N :=
    (measurableSet_eq_fun (hLR.stronglyAdapted hδPlus (k + 1)).measurable
      (hrPlus.comp (hSuff.1 k))).compl
  have hN0 : P δ₀ N = 0 := ae_iff.1 (hSuff.2.2 δPlus hδPlus k)
  have hNδ : (P δ).real N = 0 := by
    rw [← hLR.2.2.2.2.2.2.2 δ hδ (k + 1) N hN_meas, Measure.restrict_eq_zero.2 hN0,
      integral_zero_measure]
  exact ae_iff.2 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 hNδ)

/-- **Fixed-sample GROW theorem** (Section 3 repair): under `IsFiltrationLikelihoodRatio` and
`HasStepwiseMLRSufficiency` with `δ₀ ≤ δPlus`, for any fixed sample size `n : ℕ` (such that
`Real.log (L δPlus n)` is `P δ`-integrable for all `δ ∈ Δ` with `δPlus ≤ δ`), `L δPlus n` is GROW
for `P '' {δ ∈ Δ | δPlus ≤ δ}` against `P '' {δ ∈ Δ | δ ≤ δ₀}` over `ℱ n`-measurable
e-variables. -/
theorem isGROW_fixedSample_of_sufficient_mlr {Ω : Type*} [MeasurableSpace Ω] {β : ℕ → Type*}
    [∀ n, MeasurableSpace (β n)] {ℱ : Filtration ℕ ‹MeasurableSpace Ω›}
    {P : ℝ → Measure Ω} {Δ : Set ℝ} {δ₀ : ℝ} {X : ∀ n, Ω → β n}
    {l : ℝ → ∀ n, β n → ℝ} {L : ℝ → ℕ → Ω → ℝ}
    {T : ℕ → Ω → ℝ} {S : ℕ → Set ℝ} {νT : ℕ → Measure ℝ} {fT : ℕ → ℝ → ℝ → ℝ}
    (hLR : IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L)
    (hSuff : HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT)
    {δPlus : ℝ} (hδPlus : δPlus ∈ Δ) (hlePlus : δ₀ ≤ δPlus) (n : ℕ)
    (hlog_int : ∀ δ ∈ Δ, δPlus ≤ δ → Integrable (fun ω ↦ Real.log (L δPlus n ω)) (P δ)) :
    IsGROW (L δPlus n) (P '' {δ ∈ Δ | δPlus ≤ δ})
      (stoppedEVariableClass ℱ (fun _ ↦ n) (isStoppingTime_const ℱ n)
        (P '' {δ ∈ Δ | δ ≤ δ₀})) := by
  have hval : ∀ ω, {x | (fun _ : Ω ↦ (n : WithTop ℕ)) x ≠ ⊤}.indicator
      (stoppedValue (L δPlus) (fun _ ↦ (n : WithTop ℕ))) ω = L δPlus n ω := fun ω ↦
    (indicator_of_mem (s := {x | (fun _ : Ω ↦ (n : WithTop ℕ)) x ≠ ⊤}) (a := ω)
      WithTop.coe_ne_top _).trans (stoppedValue_of_eq rfl)
  have hind : {x | (fun _ : Ω ↦ (n : WithTop ℕ)) x ≠ ⊤}.indicator
      (stoppedValue (L δPlus) (fun _ ↦ (n : WithTop ℕ))) = L δPlus n := funext hval
  rw [← hind]
  have hL0 : ∀ ω, L δPlus 0 ω = 1 := fun ω ↦ by
    rw [hLR.2.2.2.2.2.2.1 δPlus hδPlus 0 ω, hLR.2.2.2.2.1 δPlus hδPlus]
  refine isGROW_stoppedValue_of_monotone hLR hSuff hδPlus hlePlus (isStoppingTime_const ℱ n)
    (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top)
    (fun δ hδ hle ↦ (hlog_int δ hδ hle).congr
      (Eventually.of_forall fun ω ↦ congrArg Real.log (hval ω).symm))
    (fun δ hδ _ ↦ ?_) (fun δ hδ hle ↦ ?_)
  · have hpos_n : ∀ᵐ ω ∂P δ, 0 < L δPlus n ω := by
      cases n with
      | zero => exact Eventually.of_forall fun ω ↦ by simp [hL0 ω]
      | succ k =>
        have hstat := hSuff.2.1 k
        filter_upwards [ae_eq_statLR_of_sufficient_mlr hLR hSuff hδ hδPlus k,
          hstat.ae_mem hδ] with ω hω hTω
        rw [hω]
        exact statLR_pos_of_mem hstat.hasMLRProperty hLR.1 hδPlus hTω
    filter_upwards [hpos_n] with ω hω
    exact (hval ω).symm ▸ hω
  · suffices hle_n : ∫ ω, Real.log (L δPlus n ω) ∂P δPlus ≤ ∫ ω, Real.log (L δPlus n ω) ∂P δ by
      convert hle_n using 1 <;>
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ congrArg Real.log (hval ω))
    cases n with
    | zero => simp [hL0]
    | succ k =>
      have hstat := hSuff.2.1 k
      have hMLR := hstat.hasMLRProperty
      let Δ' : Set ℝ := {δ' ∈ Δ | δPlus ≤ δ'}
      have hstat' : HasMLRStatistic P Δ' (T k) (S k) (νT k) (fT k) :=
        ⟨hstat.measurable,
          ⟨hMLR.measurableSet, fun d hd ↦ hMLR.measurable hd.1,
            fun d hd _ ht ↦ hMLR.pos_of_mem hd.1 ht,
            fun d hd _ ht ↦ hMLR.eq_zero_of_notMem hd.1 ht,
            fun d hd ↦ hMLR.isProbabilityMeasure hd.1,
            fun d₁ hd₁ d₂ hd₂ h12 ↦ hMLR.monotoneOn_div hd₁.1 hd₂.1 h12⟩,
          fun d hd ↦ hstat.map_eq hd.1⟩
      let g : ℝ → ℝ := (S k).indicator fun t ↦ Real.log (statLR (fT k) (S k) δ₀ δPlus t)
      have hg_mono : MonotoneOn g (S k) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
        simp only [g, indicator_of_mem ht₁, indicator_of_mem ht₂]
        exact Real.log_le_log (statLR_pos_of_mem hMLR hLR.1 hδPlus ht₁)
          (monotoneOn_statLR hMLR hLR.1 hδPlus hlePlus ht₁ ht₂ ht₁₂)
      have hg_meas : Measurable g :=
        ((measurable_statLR hMLR.measurableSet (hMLR.measurable hδPlus)
          (hMLR.measurable hLR.1)).log).indicator hMLR.measurableSet
      have hae_log : ∀ d ∈ Δ', (fun ω ↦ g (T k ω)) =ᵐ[P d]
          fun ω ↦ Real.log (L δPlus (k + 1) ω) := fun d hd ↦ by
        filter_upwards [ae_eq_statLR_of_sufficient_mlr hLR hSuff hd.1 hδPlus k,
          hstat.ae_mem hd.1] with ω hω hTω
        rw [hω]
        simp [g, indicator_of_mem hTω]
      have hg_int : ∀ d ∈ Δ', Integrable (fun ω ↦ g (T k ω)) (P d) := fun d hd ↦
        (hlog_int d hd.1 hd.2).congr (hae_log d hd).symm
      have hmono := monotoneOn_integral_of_hasMLRStatistic_monotoneOn hstat' hg_mono hg_meas hg_int
      have hle_int := hmono ⟨hδPlus, le_rfl⟩ ⟨hδ, hle⟩ hle
      dsimp only at hle_int
      rwa [integral_congr_ae (hae_log δPlus ⟨hδPlus, le_rfl⟩),
        integral_congr_ae (hae_log δ ⟨hδ, hle⟩)] at hle_int

end RepairedGROW

section BernoulliCounterexample

private def bernRangeEquivFin (n : ℕ) : (Finset.range n → Bool) ≃ (Fin n → Bool) :=
  ⟨fun f i ↦ f ⟨i.val, Finset.mem_range.2 i.isLt⟩,
    fun g j ↦ g ⟨j.val, Finset.mem_range.1 j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def bernU : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
private def bernX : ∀ n, (ℕ → Bool) → (Fin n → Bool) := prefixObs (E := fun _ ↦ Bool) bernU
private noncomputable def bernFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  prefixFiltration (E := fun _ ↦ Bool) bernU fun i ↦ measurable_pi_apply i

private theorem bernoulliSeqMeasure_map_bernX_singleton {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (u : Fin n → Bool) :
    (bernoulliSeqMeasure δ).map (bernX n) {u} =
      ENNReal.ofReal (∏ i : Fin n, if u i then δ else 1 - δ) := by
  let _ := isProbabilityMeasure_bernoulliBoolMeasure hδ
  have hcomp : bernX n = (bernRangeEquivFin n) ∘ (Finset.range n).restrict := rfl
  have hmap_pi : (bernoulliSeqMeasure δ).map (bernX n) =
      (Measure.pi fun _ : Finset.range n ↦ bernoulliBoolMeasure δ).map (bernRangeEquivFin n) := by
    rw [hcomp, ← Measure.map_map (measurable_of_countable _)
      (Measurable.of_eval fun j ↦ measurable_pi_apply j.val)]
    congr 1
    exact Measure.infinitePi_map_restrict (fun _ : ℕ ↦ bernoulliBoolMeasure δ)
  rw [hmap_pi, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (bernRangeEquivFin n) ⁻¹' {u} =
      Set.univ.pi fun j : Finset.range n ↦ {(bernRangeEquivFin n).symm u j} := by
    ext f; simp only [mem_preimage, mem_singleton_iff, mem_univ_pi]
    exact ⟨fun h j ↦ by rw [← h]; exact Equiv.symm_apply_apply (bernRangeEquivFin n) f ▸ rfl,
      fun h ↦ (Equiv.eq_symm_apply (bernRangeEquivFin n)).1 (funext h)⟩
  rw [hpre, Measure.pi_pi (fun _ : Finset.range n ↦ bernoulliBoolMeasure δ) _]
  have hprod_eq :
      (∏ j : Finset.range n, bernoulliBoolMeasure δ {(bernRangeEquivFin n).symm u j}) =
        ∏ i : Fin n, ENNReal.ofReal (if u i then δ else 1 - δ) := by
    refine Finset.prod_bij
      (fun (j : Finset.range n) _ ↦ (⟨j.val, Finset.mem_range.1 j.2⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (congrArg Fin.val h))
      (fun i _ ↦ ⟨⟨i.val, Finset.mem_range.2 i.isLt⟩, Finset.mem_univ _, rfl⟩) fun j _ ↦ ?_
    rw [bernoulliBoolMeasure_singleton]; rfl
  rw [hprod_eq, ENNReal.ofReal_prod_of_nonneg]
  exact fun i _ ↦ by split_ifs <;> linarith [hδ.1, hδ.2]

private def bernCount (n : ℕ) (u : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ u i = true).card

private theorem bernCount_le {n : ℕ} (u : Fin n → Bool) : bernCount n u ≤ n := by
  simpa only [bernCount, ← Finset.card_fin n] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) _

private theorem bernCount_prod {n : ℕ} (u : Fin n → Bool) (a b : ℝ) :
    (∏ i : Fin n, if u i then a else b) = a ^ bernCount n u * b ^ (n - bernCount n u) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard : (Finset.univ.filter fun i : Fin n ↦ u i = true).card +
      (Finset.univ.filter fun i : Fin n ↦ ¬ u i = true).card = n := by
    simpa only [Finset.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (fun i ↦ u i = true)
  have hsub : (Finset.univ.filter fun i : Fin n ↦ ¬ u i = true).card = n - bernCount n u := by
    unfold bernCount; omega
  rw [hsub]; rfl

private theorem bernCard_eq_choose (n k : ℕ) :
    (Finset.univ.filter fun u : Fin (n + 1) → Bool ↦ bernCount (n + 1) u = k).card =
      Nat.choose (n + 1) k := by
  conv_rhs => rw [← Finset.card_fin (n + 1)]
  rw [← Finset.card_powersetCard k (Finset.univ : Finset (Fin (n + 1)))]
  refine Finset.card_bij (fun u _ ↦ Finset.univ.filter fun i ↦ u i = true)
    (fun u hu ↦ Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hu).2⟩)
    (fun u₁ _ u₂ _ h ↦ ?_) (fun A hA ↦ ?_)
  · ext i
    have hmem : i ∈ Finset.univ.filter (fun j ↦ u₁ j = true) ↔
        i ∈ Finset.univ.filter (fun j ↦ u₂ j = true) := by rw [h]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all
  · refine ⟨fun i ↦ decide (i ∈ A), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hsub : (Finset.univ.filter fun i : Fin (n + 1) ↦ decide (i ∈ A) = true) = A := by
        ext i; simp
      rw [bernCount, hsub]
      exact (Finset.mem_powersetCard.1 hA).2
    · ext i; simp

private noncomputable def bernLR (δ₀ δ : ℝ) (n : ℕ) (u : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, (if u i then δ else 1 - δ) / (if u i then δ₀ else 1 - δ₀)

private noncomputable def bernL (δ₀ δ : ℝ) (n : ℕ) (ω : ℕ → Bool) : ℝ := bernLR δ₀ δ n (bernX n ω)

private theorem bernLR_nonneg {δ₀ δ : ℝ} (hδ₀ : δ₀ ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (n : ℕ) (u : Fin n → Bool) : 0 ≤ bernLR δ₀ δ n u :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg
    (by split_ifs <;> linarith [hδ.1, hδ.2]) (by split_ifs <;> linarith [hδ₀.1, hδ₀.2])

private theorem bernoulli_isFiltrationLikelihoodRatio {δ₀ : ℝ} (hδ₀ : δ₀ ∈ Ioo (0 : ℝ) 1) :
    IsFiltrationLikelihoodRatio bernFiltration bernoulliSeqMeasure (Ioo (0 : ℝ) 1) δ₀
      bernX (fun δ n u ↦ bernLR δ₀ δ n u) (fun δ n ω ↦ bernL δ₀ δ n ω) := by
  refine isFiltrationLikelihoodRatio_of_map_eq_withDensity hδ₀
    (fun δ hδ ↦ isProbabilityMeasure_bernoulliSeqMeasure ⟨hδ.1.le, hδ.2.le⟩)
    (fun _ ↦ rfl) (fun _ _ _ ↦ measurable_of_countable _)
    (fun _ _ _ ↦ by simp [bernLR]) (fun δ hδ n u ↦ bernLR_nonneg hδ₀ hδ n u)
    (fun _ _ _ _ ↦ rfl) fun δ hδ n ↦ ?_
  rw [Measure.ext_iff_singleton]; intro u
  rw [withDensity_apply _ (measurableSet_singleton u), lintegral_singleton,
    bernoulliSeqMeasure_map_bernX_singleton ⟨hδ.1.le, hδ.2.le⟩ n u,
    bernoulliSeqMeasure_map_bernX_singleton ⟨hδ₀.1.le, hδ₀.2.le⟩ n u,
    ← ENNReal.ofReal_mul (bernLR_nonneg hδ₀ hδ n u), bernLR, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hne : (if u i then δ₀ else 1 - δ₀) ≠ 0 := by split_ifs <;> linarith [hδ₀.1, hδ₀.2]
  exact (div_mul_cancel₀ _ hne).symm

private noncomputable def bernT (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  (bernCount (n + 1) (bernX (n + 1) ω) : ℝ)
private noncomputable def bernS (n : ℕ) : Set ℝ :=
  ↑(Finset.univ.image fun k : Fin (n + 2) ↦ (k.val : ℝ))
private noncomputable def bernNuT (n : ℕ) : Measure ℝ :=
  Measure.sum fun k : Fin (n + 2) ↦ (Nat.choose (n + 1) k.val : ℝ≥0∞) • Measure.dirac (k.val : ℝ)
private noncomputable def bernFT (n : ℕ) (δ t : ℝ) : ℝ :=
  ∑ k : Fin (n + 2), if t = (k.val : ℝ) then δ ^ k.val * (1 - δ) ^ (n + 1 - k.val) else 0

private theorem bernFT_apply_fin (n : ℕ) (δ : ℝ) (k : Fin (n + 2)) :
    bernFT n δ (k.val : ℝ) = δ ^ k.val * (1 - δ) ^ (n + 1 - k.val) := by
  unfold bernFT; rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have hne : (k.val : ℝ) ≠ (j.val : ℝ) := fun h ↦ hj (Fin.ext (Nat.cast_injective h).symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ k) h

private theorem measurable_bernFT (n : ℕ) (δ : ℝ) : Measurable (bernFT n δ) :=
  Finset.measurable_sum _ fun _ _ ↦ Measurable.ite
    (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const

private theorem bernoulli_hasMLRProperty (n : ℕ) :
    HasMLRProperty (Ioo (0 : ℝ) 1) (bernS n) (bernNuT n) (bernFT n) := by
  refine ⟨Finset.measurableSet _, fun δ _ ↦ measurable_bernFT n δ, fun δ hδ t ht ↦ ?_,
    fun δ _ t ht ↦ ?_, fun δ hδ ↦ ⟨?_⟩, fun δ₁ hδ₁ δ₂ hδ₂ h12 t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_⟩
  · simp only [bernS, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ht
    obtain ⟨k, rfl⟩ := ht
    rw [bernFT_apply_fin]
    exact mul_pos (pow_pos hδ.1 _) (pow_pos (sub_pos.2 hδ.2) _)
  · simp only [bernS, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
      not_exists] at ht
    exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm (ht k)
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, bernNuT,
      lintegral_sum_measure, tsum_fintype]
    have hterm : ∀ k : Fin (n + 2),
        ∫⁻ t, ENNReal.ofReal (bernFT n δ t) ∂((Nat.choose (n + 1) k.val : ℝ≥0∞) •
          Measure.dirac (k.val : ℝ)) =
        ENNReal.ofReal ((Nat.choose (n + 1) k.val : ℝ) *
          (δ ^ k.val * (1 - δ) ^ (n + 1 - k.val))) := fun k ↦ by
      rw [lintegral_smul_measure, smul_eq_mul,
        lintegral_dirac' (k.val : ℝ) (measurable_bernFT n δ).ennreal_ofReal,
        bernFT_apply_fin, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (pow_nonneg hδ.1.le _) (pow_nonneg (sub_nonneg.2 hδ.2.le) _))),
      Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose (n + 1) k : ℝ) *
        (δ ^ k * (1 - δ) ^ (n + 1 - k))) (n + 2)]
    have hbin : ∑ k ∈ Finset.range (n + 2),
        (Nat.choose (n + 1) k : ℝ) * (δ ^ k * (1 - δ) ^ (n + 1 - k)) = 1 := by
      have hpow := (add_pow δ (1 - δ) (n + 1)).symm
      simpa only [add_sub_cancel, one_pow, mul_comm, mul_assoc, mul_left_comm] using hpow
    rw [hbin, ENNReal.ofReal_one]
  · simp only [bernS, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at ht₁ ht₂
    obtain ⟨k₁, rfl⟩ := ht₁
    obtain ⟨k₂, rfl⟩ := ht₂
    have hk₁₂ : k₁.val ≤ k₂.val := Nat.cast_le.1 ht₁₂
    dsimp only
    rw [bernFT_apply_fin, bernFT_apply_fin, bernFT_apply_fin, bernFT_apply_fin]
    have hrat : ∀ k : Fin (n + 2),
        δ₂ ^ k.val * (1 - δ₂) ^ (n + 1 - k.val) / (δ₁ ^ k.val * (1 - δ₁) ^ (n + 1 - k.val)) =
        (δ₂ / δ₁) ^ k.val * ((1 - δ₂) / (1 - δ₁)) ^ (n + 1 - k.val) := fun k ↦ by
      rw [div_pow, div_pow, div_mul_div_comm]
    rw [hrat k₁, hrat k₂]
    refine mul_le_mul (pow_le_pow_right₀ ((one_le_div hδ₁.1).2 h12) hk₁₂)
      (pow_le_pow_of_le_one (div_nonneg (sub_nonneg.2 hδ₂.2.le) (sub_pos.2 hδ₁.2).le)
        ((div_le_one (sub_pos.2 hδ₁.2)).2 (by linarith)) (Nat.sub_le_sub_left hk₁₂ _))
      (pow_nonneg (div_nonneg (sub_nonneg.2 hδ₂.2.le) (sub_pos.2 hδ₁.2).le) _)
      (pow_nonneg (div_nonneg hδ₂.1.le hδ₁.1.le) _)

private theorem bernoulli_hasStepwiseMLRSufficiency {δ₀ : ℝ} (_hδ₀ : δ₀ ∈ Ioo (0 : ℝ) 1) :
    HasStepwiseMLRSufficiency bernFiltration bernoulliSeqMeasure (Ioo (0 : ℝ) 1) δ₀
      (bernL δ₀) bernT bernS bernNuT bernFT := by
  refine ⟨fun n ↦ ?_, fun n ↦ ⟨?_, bernoulli_hasMLRProperty n, fun δ hδ ↦ ?_⟩, fun δ hδ n ↦ ?_⟩
  · exact (measurable_of_countable
      (fun u : Fin (n + 1) → Bool ↦ (bernCount (n + 1) u : ℝ))).comp
      (Measurable.of_comap_le le_rfl)
  · exact (measurable_of_countable
      (fun u : Fin (n + 1) → Bool ↦ (bernCount (n + 1) u : ℝ))).comp
      (measurable_prefixObs (E := fun _ ↦ Bool) (fun i ↦ measurable_pi_apply i) (n + 1))
  · classical
    ext B hB
    have hcomp : bernT n =
        (fun u : Fin (n + 1) → Bool ↦ (bernCount (n + 1) u : ℝ)) ∘ bernX (n + 1) := rfl
    have hX_meas : Measurable (bernX (n + 1)) :=
      measurable_prefixObs (E := fun _ ↦ Bool) (fun i ↦ measurable_pi_apply i) (n + 1)
    rw [hcomp, ← Measure.map_map (measurable_of_countable _) hX_meas,
      Measure.map_apply (measurable_of_countable _) hB]
    let sB := Finset.univ.filter fun u : Fin (n + 1) → Bool ↦ (bernCount (n + 1) u : ℝ) ∈ B
    have hpre : (fun u : Fin (n + 1) → Bool ↦ (bernCount (n + 1) u : ℝ)) ⁻¹' B =
        (sB : Set (Fin (n + 1) → Bool)) := by ext u; simp [sB]
    rw [hpre, ← sum_measure_singleton]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := sB) (t := (Finset.univ : Finset (Fin (n + 2))))
      (g := fun u ↦ (⟨bernCount (n + 1) u, Nat.lt_succ_of_le (bernCount_le u)⟩ : Fin (n + 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      fun u ↦ ((bernoulliSeqMeasure δ).map (bernX (n + 1))) {u}
    rw [← hfib]
    have hlhs : ∀ k ∈ (Finset.univ : Finset (Fin (n + 2))),
        (∑ u ∈ sB with
          (⟨bernCount (n + 1) u, Nat.lt_succ_of_le (bernCount_le u)⟩ : Fin (n + 2)) = k,
          ((bernoulliSeqMeasure δ).map (bernX (n + 1))) {u}) =
        if (k.val : ℝ) ∈ B then (Nat.choose (n + 1) k.val : ℝ≥0∞) *
          ENNReal.ofReal (δ ^ k.val * (1 - δ) ^ (n + 1 - k.val)) else 0 := fun k _ ↦ by
      by_cases hkB : (k.val : ℝ) ∈ B
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hkB).elim]
        have hfilt : (sB.filter fun u ↦
            (⟨bernCount (n + 1) u, Nat.lt_succ_of_le (bernCount_le u)⟩ : Fin (n + 2)) = k) =
            Finset.univ.filter fun u : Fin (n + 1) → Bool ↦ bernCount (n + 1) u = k.val := by
          ext u; simp only [sB, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hkB, h⟩⟩
        rw [hfilt]
        have hterm : ∀ u ∈ Finset.univ.filter (fun u : Fin (n + 1) → Bool ↦
            bernCount (n + 1) u = k.val),
            ((bernoulliSeqMeasure δ).map (bernX (n + 1))) {u} =
              ENNReal.ofReal (δ ^ k.val * (1 - δ) ^ (n + 1 - k.val)) := fun u hu ↦ by
          have hcnt : bernCount (n + 1) u = k.val := (Finset.mem_filter.1 hu).2
          rw [bernoulliSeqMeasure_map_bernX_singleton ⟨hδ.1.le, hδ.2.le⟩ (n + 1) u,
            bernCount_prod, hcnt]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, bernCard_eq_choose, nsmul_eq_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkB]
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hmem := Finset.mem_filter.1 hu
        have hcnt : bernCount (n + 1) u = k.val := congrArg Fin.val hmem.2
        have huB : (bernCount (n + 1) u : ℝ) ∈ B := (Finset.mem_filter.1 hmem.1).2
        exact absurd (hcnt ▸ huB) hkB
    rw [Finset.sum_congr rfl hlhs, withDensity_apply _ hB,
      ← lintegral_indicator hB,
      bernNuT, lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul,
      lintegral_dirac' (k.val : ℝ) ((measurable_bernFT n δ).ennreal_ofReal.indicator hB)]
    by_cases hkB : (k.val : ℝ) ∈ B <;> simp [hkB, bernFT_apply_fin]
  · refine Eventually.of_forall fun ω ↦ ?_
    dsimp only
    let k : Fin (n + 2) :=
      ⟨bernCount (n + 1) (bernX (n + 1) ω), Nat.lt_succ_of_le (bernCount_le _)⟩
    have hmem : bernT n ω ∈ bernS n := by
      simp only [bernS, bernT, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨k, rfl⟩
    rw [statLR_of_mem hmem, show bernT n ω = (k.val : ℝ) from rfl,
      bernFT_apply_fin, bernFT_apply_fin, bernL, bernLR, Finset.prod_div_distrib,
      bernCount_prod, bernCount_prod]

private def bernStop (ω : ℕ → Bool) : WithTop ℕ :=
  if ω 0 = true then ((1 : ℕ) : WithTop ℕ) else ((3 : ℕ) : WithTop ℕ)

private theorem bernStop_isStoppingTime : IsStoppingTime bernFiltration bernStop := by
  intro k
  have hsub : ∀ s t : Set (ℕ → Bool), s = t → MeasurableSet[bernFiltration k] t →
      MeasurableSet[bernFiltration k] s := fun _ _ h ht ↦ h ▸ ht
  match k with
  | 0 =>
    refine hsub _ _ (Set.ext fun ω ↦ ?_) (@MeasurableSet.empty _ (bernFiltration 0))
    by_cases h : ω 0 = true <;> simp [bernStop, h]
  | 1 =>
    refine hsub _ _ (Set.ext fun ω ↦ ?_)
      ⟨{u : Fin 1 → Bool | u 0 = true}, (Set.toFinite _).measurableSet, rfl⟩
    by_cases h : ω 0 = true <;> simp [bernStop, bernU, h]
  | 2 =>
    refine hsub _ _ (Set.ext fun ω ↦ ?_)
      ⟨{u : Fin 2 → Bool | u 0 = true}, (Set.toFinite _).measurableSet, rfl⟩
    by_cases h : ω 0 = true
    · simp only [bernStop, h, ↓reduceIte, mem_ofPred_eq, preimage_ofPred_eq, prefixObs_apply,
        Fin.val_zero, bernU, iff_true]
      exact WithTop.coe_le_coe.2 (by decide)
    · simp only [bernStop, h, ↓reduceIte, Bool.false_eq_true, mem_ofPred_eq, preimage_ofPred_eq,
        prefixObs_apply, Fin.val_zero, bernU, iff_false]
      exact not_le.2 (WithTop.coe_lt_coe.2 (by decide))
  | m' + 3 =>
    refine hsub _ _ (Set.ext fun ω ↦ ?_) (@MeasurableSet.univ _ (bernFiltration (m' + 3)))
    by_cases h : ω 0 = true <;>
      simp only [bernStop, h, ↓reduceIte, Bool.false_eq_true, mem_ofPred_eq, mem_univ, iff_true] <;>
      exact WithTop.coe_le_coe.2 (by omega)

private theorem bern_map3_prob {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure ((bernoulliSeqMeasure d).map (bernX 3)) := by
  let _ := isProbabilityMeasure_bernoulliSeqMeasure hd
  have hX3 : Measurable (bernX 3) :=
    measurable_prefixObs (E := fun _ ↦ Bool) (fun i ↦ measurable_pi_apply i) 3
  exact ⟨by rw [Measure.map_apply hX3 MeasurableSet.univ, preimage_univ]; exact measure_univ⟩

private theorem bern_prefix3_integral_eq {d : ℝ} (hd : d ∈ Icc (0 : ℝ) 1)
    (g : (Fin 3 → Bool) → ℝ) :
    ∫ ω, g (bernX 3 ω) ∂bernoulliSeqMeasure d =
      ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ b₂ : Bool,
        (if b₀ then d else 1 - d) * (if b₁ then d else 1 - d) *
          (if b₂ then d else 1 - d) * g ![b₀, b₁, b₂] := by
  let _ := isProbabilityMeasure_bernoulliSeqMeasure hd
  let _ := bern_map3_prob hd
  have hX3 : Measurable (bernX 3) :=
    measurable_prefixObs (E := fun _ ↦ Bool) (fun i ↦ measurable_pi_apply i) 3
  rw [← integral_map hX3.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2]
      invFun := fun u ↦ (u 0, u 1, u 2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun u ↦ by
        ext i; rcases i with ⟨_ | _ | _ | _, hi⟩ <;> [rfl; rfl; rfl; exact absurd hi (by omega)] }
  rw [← Equiv.sum_comp e]; simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
    Finset.sum_congr rfl fun b₂ _ ↦ ?_
  have hreal : ((bernoulliSeqMeasure d).map (bernX 3)).real {![b₀, b₁, b₂]} =
      (if b₀ then d else 1 - d) * (if b₁ then d else 1 - d) * (if b₂ then d else 1 - d) := by
    rw [measureReal_def, bernoulliSeqMeasure_map_bernX_singleton hd 3 ![b₀, b₁, b₂],
      Fin.prod_univ_three, ENNReal.toReal_ofReal]
    · rfl
    · refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> split_ifs <;> linarith [hd.1, hd.2]
  simp only [e, Equiv.coe_fn_mk, smul_eq_mul, hreal]

/-- **Section 3 counterexample (stopping-time GROW failure on i.i.d. Bernoulli)**:
With `δ₀ = 1 / 100`, `δPlus = 4 / 5`, `δ₁ = 99 / 100` on `bernoulliSeqMeasure`, the filtration
likelihood ratio `bernL (1 / 100)` satisfies both `IsFiltrationLikelihoodRatio` and
`HasStepwiseMLRSufficiency`, and the bounded stopping time `τ ω = if ω 0 then 1 else 3` (`τ ≤ 3`)
stops `bernL (1 / 100) (4 / 5)` at a valid `ℱ_τ`-measurable e-variable, yet it fails `IsGROW`
for `H₁ = bernoulliSeqMeasure '' [4 / 5, 1)` against `H₀ = bernoulliSeqMeasure '' (0, 1 / 100]`:
the stopped mixture `S_mix = (9 / 10) • stoppedValue (L (4 / 5)) τ + (1 / 10) •
stoppedValue (L (99 / 100)) τ` is also in `stoppedEVariableClass ℱ τ hτ H₀` and attains strictly
higher worst-case expected log-growth over `H₁`. -/
theorem not_isGROW_stopped_bernoulli :
    ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)))
      (X : ∀ n, (ℕ → Bool) → (Fin n → Bool))
      (l : ℝ → ∀ n, (Fin n → Bool) → ℝ)
      (L : ℝ → ℕ → (ℕ → Bool) → ℝ)
      (T : ℕ → (ℕ → Bool) → ℝ) (S : ℕ → Set ℝ) (νT : ℕ → Measure ℝ) (fT : ℕ → ℝ → ℝ → ℝ)
      (τ : (ℕ → Bool) → WithTop ℕ) (hτ : IsStoppingTime ℱ τ),
      let P := bernoulliSeqMeasure
      let Δ := Ioo (0 : ℝ) 1
      let δ₀ : ℝ := 1 / 100
      let δPlus : ℝ := 4 / 5
      IsFiltrationLikelihoodRatio ℱ P Δ δ₀ X l L ∧
      HasStepwiseMLRSufficiency ℱ P Δ δ₀ L T S νT fT ∧
      (∀ ω, τ ω ≤ (3 : ℕ)) ∧
      (¬ IsGROW (stoppedValue (L δPlus) τ) (P '' {δ ∈ Δ | δPlus ≤ δ})
        (stoppedEVariableClass ℱ τ hτ (P '' {δ ∈ Δ | δ ≤ δ₀}))) ∧
      ∃ S_mix ∈ stoppedEVariableClass ℱ τ hτ (P '' {δ ∈ Δ | δ ≤ δ₀}),
        (∀ Q ∈ P '' {δ ∈ Δ | δPlus ≤ δ},
          (∀ᵐ ω ∂Q, 0 < S_mix ω) ∧ Integrable (fun ω ↦ Real.log (S_mix ω)) Q) ∧
        BddBelow ((fun Q ↦ ∫ ω, Real.log (S_mix ω) ∂Q) '' (P '' {δ ∈ Δ | δPlus ≤ δ})) ∧
        sInf ((fun Q ↦ ∫ ω, Real.log (stoppedValue (L δPlus) τ ω) ∂Q) ''
          (P '' {δ ∈ Δ | δPlus ≤ δ})) <
        sInf ((fun Q ↦ ∫ ω, Real.log (S_mix ω) ∂Q) ''
          (P '' {δ ∈ Δ | δPlus ≤ δ})) := by
  let Δ := Ioo (0 : ℝ) 1
  let δ₀ : ℝ := 1 / 100
  let δPlus : ℝ := 4 / 5
  let δ₁ : ℝ := 99 / 100
  have hδ₀ : δ₀ ∈ Δ := ⟨by norm_num, by norm_num⟩
  have hδPlus : δPlus ∈ Δ := ⟨by norm_num, by norm_num⟩
  have hδ₁ : δ₁ ∈ Δ := ⟨by norm_num, by norm_num⟩
  have hlePlus : δ₀ ≤ δPlus := by norm_num
  have hle₁ : δ₀ ≤ δ₁ := by norm_num
  have hLR := bernoulli_isFiltrationLikelihoodRatio hδ₀
  have hSuff := bernoulli_hasStepwiseMLRSufficiency hδ₀
  have hτ : IsStoppingTime bernFiltration bernStop := bernStop_isStoppingTime
  have hτ_le : ∀ ω, bernStop ω ≤ (3 : ℕ) := fun ω ↦ by
    unfold bernStop; split_ifs <;> exact WithTop.coe_le_coe.2 (by decide)
  have hτ_ne : ∀ ω, bernStop ω ≠ ⊤ := fun ω ↦ by
    unfold bernStop; split_ifs <;> exact WithTop.coe_ne_top
  let Lτ_fn (δ : ℝ) (u : Fin 3 → Bool) : ℝ :=
    if u 0 then δ / δ₀ else ∏ i : Fin 3, (if u i then δ else 1 - δ) / (if u i then δ₀ else 1 - δ₀)
  have hLτ_eq : ∀ δ (ω : ℕ → Bool), stoppedValue (bernL δ₀ δ) bernStop ω = Lτ_fn δ (bernX 3 ω) :=
    fun δ ω ↦ by
      by_cases h0 : ω 0 = true
      · have hstop : bernStop ω = (1 : ℕ) := by simp [bernStop, h0]
        rw [stoppedValue_of_eq hstop]
        change bernL δ₀ δ 1 ω = Lτ_fn δ (bernX 3 ω)
        have hprod1 : bernL δ₀ δ 1 ω =
            (if bernX 1 ω 0 then δ else 1 - δ) / (if bernX 1 ω 0 then δ₀ else 1 - δ₀) :=
          Fin.prod_univ_one fun i : Fin 1 ↦
            (if bernX 1 ω i then δ else 1 - δ) / (if bernX 1 ω i then δ₀ else 1 - δ₀)
        have h0_1 : bernX 1 ω 0 = true := h0
        have h0_3 : bernX 3 ω 0 = true := h0
        rw [hprod1]; dsimp only [Lτ_fn]; simp only [h0_1, h0_3, ↓reduceIte]
      · have hstop : bernStop ω = (3 : ℕ) := by simp [bernStop, h0]
        rw [stoppedValue_of_eq hstop]
        simp only [bernL, bernLR, bernX, prefixObs_apply, Fin.val_zero, bernU, Lτ_fn, h0,
          Bool.false_eq_true, ↓reduceIte]; rfl
  have hLτ_pos : ∀ δ ∈ Δ, ∀ u : Fin 3 → Bool, 0 < Lτ_fn δ u := fun δ hδ u ↦ by
    dsimp only [Lτ_fn]; split_ifs
    · exact div_pos hδ.1 hδ₀.1
    · exact Finset.prod_pos fun i _ ↦ div_pos
        (by split_ifs <;> linarith [hδ.1, hδ.2]) (by split_ifs <;> linarith [hδ₀.1, hδ₀.2])
  let S_mix : (ℕ → Bool) → ℝ :=
    (9 / 10 : ℝ) • stoppedValue (bernL δ₀ δPlus) bernStop +
      (1 / 10 : ℝ) • stoppedValue (bernL δ₀ δ₁) bernStop
  let S_mix_fn (u : Fin 3 → Bool) : ℝ := (9 / 10 : ℝ) * Lτ_fn δPlus u + (1 / 10 : ℝ) * Lτ_fn δ₁ u
  have hSmix_eq : ∀ ω, S_mix ω = S_mix_fn (bernX 3 ω) := fun ω ↦ by
    simp only [S_mix, S_mix_fn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLτ_eq]
  have hSmix_mem : S_mix ∈ stoppedEVariableClass bernFiltration bernStop hτ
      (bernoulliSeqMeasure '' {δ ∈ Δ | δ ≤ δ₀}) := by
    refine ⟨((((hLR.stronglyAdapted hδPlus).adapted.measurable_stoppedValue hτ).const_mul
        (9 / 10 : ℝ)).add (((hLR.stronglyAdapted hδ₁).adapted.measurable_stoppedValue hτ).const_mul
          (1 / 10 : ℝ))).stronglyMeasurable, ?_⟩
    rintro Q ⟨δ, ⟨hδ, hle₀⟩, rfl⟩
    let _ := hLR.2.1 δ hδ
    have hE₁ := (isEProcess_of_sufficient_mlr hLR hSuff hδ hδPlus hle₀
      hlePlus).isEVariable_stoppedValue_of_ae_ne_top hτ (Eventually.of_forall hτ_ne)
    have hE₂ := (isEProcess_of_sufficient_mlr hLR hSuff hδ hδ₁ hle₀
      hle₁).isEVariable_stoppedValue_of_ae_ne_top hτ (Eventually.of_forall hτ_ne)
    refine ⟨(hE₁.integrable.const_mul _).add (hE₂.integrable.const_mul _), ?_, ?_⟩
    · filter_upwards [hE₁.ae_nonneg, hE₂.ae_nonneg] with ω h1 h2
      simp only [S_mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
    · change ∫ ω, (9 / 10 : ℝ) * stoppedValue (bernL δ₀ δPlus) bernStop ω +
          (1 / 10 : ℝ) * stoppedValue (bernL δ₀ δ₁) bernStop ω ∂bernoulliSeqMeasure δ ≤ 1
      rw [integral_add (hE₁.integrable.const_mul _) (hE₂.integrable.const_mul _),
        integral_const_mul, integral_const_mul]
      linarith [hE₁.integral_le_one, hE₂.integral_le_one]
  have hX3 : Measurable (bernX 3) :=
    measurable_prefixObs (E := fun _ ↦ Bool) (fun i ↦ measurable_pi_apply i) 3
  have hSmix_reg : ∀ Q ∈ bernoulliSeqMeasure '' {δ ∈ Δ | δPlus ≤ δ},
      (∀ᵐ ω ∂Q, 0 < S_mix ω) ∧ Integrable (fun ω ↦ Real.log (S_mix ω)) Q := by
    rintro Q ⟨d, ⟨hd, _⟩, rfl⟩
    let _ := isProbabilityMeasure_bernoulliSeqMeasure ⟨hd.1.le, hd.2.le⟩
    let _ := bern_map3_prob ⟨hd.1.le, hd.2.le⟩
    refine ⟨Eventually.of_forall fun ω ↦ ?_, ?_⟩
    · rw [hSmix_eq]
      have h1 := hLτ_pos δPlus hδPlus (bernX 3 ω)
      have h2 := hLτ_pos δ₁ hδ₁ (bernX 3 ω)
      dsimp only [S_mix_fn]; positivity
    · rw [show (fun ω ↦ Real.log (S_mix ω)) = (fun u ↦ Real.log (S_mix_fn u)) ∘ bernX 3 from
        funext fun ω ↦ congrArg Real.log (hSmix_eq ω)]
      exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        hX3.aemeasurable).1 Integrable.of_finite
  let a : ℝ := Real.log 80
  let b : ℝ := Real.log (20 / 99)
  have hlogL_false : ∀ b₁ b₂ : Bool, Real.log (Lτ_fn δPlus ![false, b₁, b₂]) =
      b + (if b₁ then a else b) + (if b₂ then a else b) := by
    have h3 (x y z : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
        Real.log (x * y * z) = Real.log x + Real.log y + Real.log z := by
      rw [Real.log_mul (mul_ne_zero hx hy) hz, Real.log_mul hx hy]
    intro b₁ b₂; cases b₁ <;> cases b₂ <;>
      simp only [Lτ_fn, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte,
        Fin.prod_univ_three, Matrix.cons_val_one, Matrix.cons_val_two] <;>
      norm_num [δPlus, δ₀]
    · rw [show (8000 / 970299 : ℝ) = 20 / 99 * (20 / 99) * (20 / 99) by norm_num,
        h3 _ _ _ (by norm_num) (by norm_num) (by norm_num)]
    · rw [show (32000 / 9801 : ℝ) = 20 / 99 * (20 / 99) * 80 by norm_num,
        h3 _ _ _ (by norm_num) (by norm_num) (by norm_num)]
    · rw [show (32000 / 9801 : ℝ) = 20 / 99 * (20 / 99) * 80 by norm_num,
        h3 _ _ _ (by norm_num) (by norm_num) (by norm_num)]; ring
    · rw [show (128000 / 99 : ℝ) = 20 / 99 * 80 * 80 by norm_num,
        h3 _ _ _ (by norm_num) (by norm_num) (by norm_num)]
  have hlogL_eq : ∀ d ∈ Δ, ∫ ω, Real.log (stoppedValue (bernL δ₀ δPlus) bernStop ω)
      ∂bernoulliSeqMeasure d = a + (1 - d) * ((2 * d - 1) * a + (3 - 2 * d) * b) := fun d hd ↦ by
    rw [show (fun ω ↦ Real.log (stoppedValue (bernL δ₀ δPlus) bernStop ω)) =
        fun ω ↦ Real.log (Lτ_fn δPlus (bernX 3 ω)) from
      funext fun ω ↦ congrArg Real.log (hLτ_eq δPlus ω),
      bern_prefix3_integral_eq ⟨hd.1.le, hd.2.le⟩ (fun u ↦ Real.log (Lτ_fn δPlus u))]
    have hT0 : ∀ b₁ b₂ : Bool, Real.log (Lτ_fn δPlus ![true, b₁, b₂]) = a := fun _ _ ↦ by
      rw [show Lτ_fn δPlus ![true, _, _] = 80 by simp [Lτ_fn, δPlus, δ₀]; norm_num]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hT0, hlogL_false]; ring
  let g_lb (u : Fin 3 → Bool) : ℝ :=
    if u 0 then a + Real.log (819 / 800) else Real.log (Lτ_fn δPlus u) + Real.log (9 / 10)
  have hlb_pt : ∀ u : Fin 3 → Bool, g_lb u ≤ Real.log (S_mix_fn u) := fun u ↦ by
    dsimp only [g_lb, S_mix_fn]; split_ifs with hu0
    · have h80 : Lτ_fn δPlus u = 80 := by simp [Lτ_fn, hu0, δPlus, δ₀]; norm_num
      have h99 : Lτ_fn δ₁ u = 99 := by simp [Lτ_fn, hu0, δ₁, δ₀]
      rw [h80, h99, show (9 / 10 : ℝ) * 80 + (1 / 10 : ℝ) * 99 = 80 * (819 / 800) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    · have h1pos := hLτ_pos δPlus hδPlus u
      have h2pos := hLτ_pos δ₁ hδ₁ u
      rw [add_comm, ← Real.log_mul (by norm_num) h1pos.ne']
      exact Real.log_le_log (mul_pos (by norm_num) h1pos) (by linarith)
  have hSmix_lb : ∀ d ∈ Δ, δPlus ≤ d →
      a + (4 / 5 : ℝ) * Real.log (819 / 800) ≤
        ∫ ω, Real.log (S_mix ω) ∂bernoulliSeqMeasure d := fun d hd hle ↦ by
    let _ := isProbabilityMeasure_bernoulliSeqMeasure ⟨hd.1.le, hd.2.le⟩
    let _ := bern_map3_prob ⟨hd.1.le, hd.2.le⟩
    have hlog_int_S := (hSmix_reg (bernoulliSeqMeasure d) ⟨d, ⟨hd, hle⟩, rfl⟩).2
    have hgb_int : Integrable (fun ω ↦ g_lb (bernX 3 ω)) (bernoulliSeqMeasure d) :=
      (integrable_map_measure (f := bernX 3) (g := g_lb)
        (measurable_of_countable _).aestronglyMeasurable hX3.aemeasurable).1 Integrable.of_finite
    have hmono_int : ∫ ω, g_lb (bernX 3 ω) ∂bernoulliSeqMeasure d ≤
        ∫ ω, Real.log (S_mix ω) ∂bernoulliSeqMeasure d :=
      integral_mono hgb_int hlog_int_S fun ω ↦ hSmix_eq ω ▸ hlb_pt (bernX 3 ω)
    have hgb_eval : ∫ ω, g_lb (bernX 3 ω) ∂bernoulliSeqMeasure d =
        a + d * Real.log (819 / 800) +
          (1 - d) * ((2 * d - 1) * a + (3 - 2 * d) * b + Real.log (9 / 10)) := by
      rw [bern_prefix3_integral_eq ⟨hd.1.le, hd.2.le⟩ g_lb]
      have hT0 : ∀ b₁ b₂ : Bool, g_lb ![true, b₁, b₂] = a + Real.log (819 / 800) := fun _ _ ↦ by
        simp [g_lb]
      have hF0 : ∀ b₁ b₂ : Bool, g_lb ![false, b₁, b₂] =
          b + (if b₁ then a else b) + (if b₂ then a else b) + Real.log (9 / 10) :=
        fun b₁ b₂ ↦ by simp only [g_lb, Matrix.cons_val_zero, Bool.false_eq_true, ↓reduceIte,
          hlogL_false]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hT0, hF0]; ring
    have hphi_at_min : 0 < 3 * a + 7 * b + 5 * Real.log (9 / 10) := by
      rw [show 3 * a + 7 * b + 5 * Real.log (9 / 10) =
          Real.log ((80 : ℝ) ^ 3 * (20 / 99 : ℝ) ^ 7 * (9 / 10 : ℝ) ^ 5) by
        rw [Real.log_mul (mul_pos (by positivity) (by positivity)).ne' (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast; rfl]
      exact Real.log_pos (by norm_num)
    have hphi_at_one : 0 < a + b + Real.log (9 / 10) := by
      rw [show a + b + Real.log (9 / 10) = Real.log (80 * (20 / 99) * (9 / 10)) by
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]]
      exact Real.log_pos (by norm_num)
    have hphi_nn : 0 ≤ (2 * d - 1) * a + (3 - 2 * d) * b + Real.log (9 / 10) := by
      rw [show (2 * d - 1) * a + (3 - 2 * d) * b + Real.log (9 / 10) =
          (1 - d) * (3 * a + 7 * b + 5 * Real.log (9 / 10)) +
            (5 * d - 4) * (a + b + Real.log (9 / 10)) by ring]
      have h1md : 0 ≤ 1 - d := sub_nonneg.2 hd.2.le
      have h5dm4 : 0 ≤ 5 * d - 4 := by dsimp only [δPlus] at hle; linarith
      positivity
    have h819_pos : 0 < Real.log (819 / 800) := Real.log_pos (by norm_num)
    have h1md : 0 ≤ 1 - d := sub_nonneg.2 hd.2.le
    dsimp only [δPlus] at hle
    calc a + (4 / 5 : ℝ) * Real.log (819 / 800)
        ≤ a + d * Real.log (819 / 800) := by nlinarith
      _ ≤ a + d * Real.log (819 / 800) +
          (1 - d) * ((2 * d - 1) * a + (3 - 2 * d) * b + Real.log (9 / 10)) := by nlinarith
      _ = ∫ ω, g_lb (bernX 3 ω) ∂bernoulliSeqMeasure d := hgb_eval.symm
      _ ≤ ∫ ω, Real.log (S_mix ω) ∂bernoulliSeqMeasure d := hmono_int
  have hBdd_Smix : BddBelow ((fun Q ↦ ∫ ω, Real.log (S_mix ω) ∂Q) ''
      (bernoulliSeqMeasure '' {δ ∈ Δ | δPlus ≤ δ})) :=
    ⟨a + (4 / 5 : ℝ) * Real.log (819 / 800), by
      rintro _ ⟨_, ⟨d, ⟨hd, hle⟩, rfl⟩, rfl⟩; exact hSmix_lb d hd hle⟩
  have hsInf_Smix : a + (4 / 5 : ℝ) * Real.log (819 / 800) ≤
      sInf ((fun Q ↦ ∫ ω, Real.log (S_mix ω) ∂Q) ''
        (bernoulliSeqMeasure '' {δ ∈ Δ | δPlus ≤ δ})) :=
    le_csInf ⟨_, ⟨bernoulliSeqMeasure δPlus, ⟨δPlus, ⟨hδPlus, le_rfl⟩, rfl⟩, rfl⟩⟩ fun _ h ↦ by
      rcases h with ⟨_, ⟨d, ⟨hd, hle⟩, rfl⟩, rfl⟩; exact hSmix_lb d hd hle
  let d_hi : ℝ := 9999 / 10000
  have hd_hi : d_hi ∈ Δ := ⟨by norm_num, by norm_num⟩
  have hle_hi : δPlus ≤ d_hi := by norm_num
  have hL_hi : ∫ ω, Real.log (stoppedValue (bernL δ₀ δPlus) bernStop ω)
      ∂bernoulliSeqMeasure d_hi < a + (4 / 5 : ℝ) * Real.log (819 / 800) := by
    rw [hlogL_eq d_hi hd_hi]
    have hb_neg : b < 0 := Real.log_neg (by norm_num) (by norm_num)
    have ha_pos : 0 < a := Real.log_pos (by norm_num)
    have hgap : (1 / 10000 : ℝ) * a < (4 / 5 : ℝ) * Real.log (819 / 800) := by
      have hbern : (80 : ℝ) < (819 / 800 : ℝ) ^ 8000 := by
        have h1 : (80 : ℝ) < 1 + (8000 : ℕ) * (19 / 800 : ℝ) := by norm_num
        have h2 : 1 + (8000 : ℕ) * (19 / 800 : ℝ) ≤ (1 + 19 / 800 : ℝ) ^ 8000 :=
          one_add_mul_le_pow (by norm_num) 8000
        simpa only [show (1 + 19 / 800 : ℝ) = 819 / 800 by norm_num] using h1.trans_le h2
      have hlog_pow := Real.log_lt_log (by norm_num) hbern
      rw [Real.log_pow] at hlog_pow; push_cast at hlog_pow; linarith
    have hhi_le : (1 - d_hi) * ((2 * d_hi - 1) * a + (3 - 2 * d_hi) * b) ≤ (1 / 10000 : ℝ) * a := by
      norm_num [d_hi]; nlinarith
    linarith
  have hsInf_lt :
      sInf ((fun Q ↦ ∫ ω, Real.log (stoppedValue (bernL δ₀ δPlus) bernStop ω) ∂Q) ''
        (bernoulliSeqMeasure '' {δ ∈ Δ | δPlus ≤ δ})) <
      sInf ((fun Q ↦ ∫ ω, Real.log (S_mix ω) ∂Q) ''
        (bernoulliSeqMeasure '' {δ ∈ Δ | δPlus ≤ δ})) := by
    have hL_le : sInf ((fun Q ↦ ∫ ω, Real.log (stoppedValue (bernL δ₀ δPlus) bernStop ω) ∂Q) ''
          (bernoulliSeqMeasure '' {δ ∈ Δ | δPlus ≤ δ})) ≤
        ∫ ω, Real.log (stoppedValue (bernL δ₀ δPlus) bernStop ω) ∂bernoulliSeqMeasure d_hi := by
      refine csInf_le ⟨a - 2 * |b|, ?_⟩
        ⟨bernoulliSeqMeasure d_hi, ⟨d_hi, ⟨hd_hi, hle_hi⟩, rfl⟩, rfl⟩
      rintro _ ⟨_, ⟨d, ⟨hd, hle⟩, rfl⟩, rfl⟩
      dsimp only; rw [hlogL_eq d hd]
      have ha_nn : 0 ≤ a := (Real.log_pos (by norm_num)).le
      dsimp only [δPlus] at hle
      have hpos1 : 0 ≤ (1 - d) * (2 * d - 1) * a := mul_nonneg (by nlinarith [hd.1, hd.2]) ha_nn
      have hprod : (1 - d) * (3 - 2 * d) ≤ 2 := by nlinarith [hd.1, hd.2]
      have hb_abs : (1 - d) * (3 - 2 * d) * (-|b|) ≤ (1 - d) * (3 - 2 * d) * b :=
        mul_le_mul_of_nonneg_left (neg_abs_le b) (by nlinarith [hd.1, hd.2])
      nlinarith [abs_nonneg b]
    exact hL_le.trans_lt (hL_hi.trans_le hsInf_Smix)
  have hnot_GROW : ¬ IsGROW (stoppedValue (bernL δ₀ δPlus) bernStop)
      (bernoulliSeqMeasure '' {δ ∈ Δ | δPlus ≤ δ})
      (stoppedEVariableClass bernFiltration bernStop hτ
        (bernoulliSeqMeasure '' {δ ∈ Δ | δ ≤ δ₀})) := fun hGROW ↦
    hsInf_lt.not_ge (hGROW.sInf_le hSmix_mem hSmix_reg hBdd_Smix)
  exact ⟨bernFiltration, bernX, fun δ n u ↦ bernLR δ₀ δ n u, bernL δ₀,
    bernT, bernS, bernNuT, bernFT, bernStop, hτ, hLR, hSuff, hτ_le, hnot_GROW,
    S_mix, hSmix_mem, hSmix_reg, hBdd_Smix, hsInf_lt⟩

end BernoulliCounterexample

end Papers.arxiv_2502_04208

end
