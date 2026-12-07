/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration

/-!
# Definitions for Stochastic Gradient Descent with Low-Precision Gradient Shrinkage

Core definitions, moment constants, assumption predicates, and convergence rate parameters for
"Why Does Stochastic Gradient Descent Slow Down in Low-Precision Training?" (`arXiv:2508.07142v4`,
Sections 3–4 and Appendix).

## Main declarations

* `Papers.arxiv_2508_07142.isQuantizedSgdIterates`,
  `Papers.arxiv_2508_07142.isShrinkageGradient`,
  `Papers.arxiv_2508_07142.effectiveStepsize`: 1-indexed SGD iterate recursion
  `w_{k+1} = w_k - α_k • g̃_k` and multiplicative-additive gradient shrinkage model
  `g̃_k = q_k • g_k + ε_k` with `q_k ∈ [q_min, q_max] ⊆ (0, 1]`.
* `Papers.arxiv_2508_07142.effectiveStepCoeff`, `Papers.arxiv_2508_07142.tildeM`,
  `Papers.arxiv_2508_07142.tildeMV`, `Papers.arxiv_2508_07142.tildeMG`: effective descent
  coefficient `μ_q = q_min * μ` and quantization-adjusted variance/second-moment constants
  `M̃ = q_max ^ 2 * M + M_ε`, `M̃_V = q_max ^ 2 * M_V + M_{ε,V}`,
  `M̃_G = M̃_V + q_max ^ 2 * μ_G ^ 2`.
* `Papers.arxiv_2508_07142.HasQuantizedMomentBounds`: Assumption 2 (boundedness below on an
  open neighborhood of the iterates, conditional first-moment descent and norm bounds, and
  conditional variance bound).
* `Papers.arxiv_2508_07142.fixedStepLimit`, `Papers.arxiv_2508_07142.diminishingStep`,
  `Papers.arxiv_2508_07142.diminishingRateConst`,
  `Papers.arxiv_2508_07142.fullPrecisionRateConst`, `Papers.arxiv_2508_07142.inflationFactor`:
  fixed-stepsize asymptotic error floor, diminishing stepsize schedule `β / (γ + k)`, rate
  constants `ν_q` and `ν`, and full-precision comparison inflation factor `ρ`.

## Source correspondence

From `contents/3-analysis.tex`,
`contents/4-theory.tex`, and
`contents/appendix.tex` (`arXiv:2508.07142v4`):

* `contents/3-analysis.tex` (Problem Setup): `isQuantizedSgdIterates`, `isShrinkageGradient`,
  `effectiveStepsize`.
* `contents/4-theory.tex` `\label{assum2}` and
  `contents/appendix.tex` `\label{eq10}`: `effectiveStepCoeff`, `tildeM`, `tildeMV`, `tildeMG`,
  `HasQuantizedMomentBounds`.
* `contents/4-theory.tex` `\label{theory1}`, and Comparison with full
  precision: `fixedStepLimit`, `diminishingStep`, `diminishingRateConst`,
  `fullPrecisionRateConst`, `inflationFactor`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped MeasureTheory InnerProductSpace

namespace Papers.arxiv_2508_07142

/-! ### SGD iterates and multiplicative-additive gradient shrinkage -/

section Iterates

variable {Ω E : Type*} [AddCommGroup E] [Module ℝ E]

/-- 1-indexed SGD iterate recursion `w (k + 1) ω = w k ω - α k • tildeG k ω` for all `k ≥ 1`. -/
def isQuantizedSgdIterates (w : ℕ → Ω → E) (α : ℕ → ℝ) (tildeG : ℕ → Ω → E) : Prop :=
  ∀ k ≥ 1, ∀ ω : Ω, w (k + 1) ω = w k ω - α k • tildeG k ω

/-- Definitional unfolding of `isQuantizedSgdIterates`. -/
theorem isQuantizedSgdIterates_def (w : ℕ → Ω → E) (α : ℕ → ℝ) (tildeG : ℕ → Ω → E) :
    isQuantizedSgdIterates w α tildeG =
      (∀ k ≥ 1, ∀ ω : Ω, w (k + 1) ω = w k ω - α k • tildeG k ω) := rfl

/-- Characterization of `isQuantizedSgdIterates`. -/
@[simp, grind =]
theorem isQuantizedSgdIterates_iff {w : ℕ → Ω → E} {α : ℕ → ℝ} {tildeG : ℕ → Ω → E} :
    isQuantizedSgdIterates w α tildeG ↔
      ∀ k ≥ 1, ∀ ω : Ω, w (k + 1) ω = w k ω - α k • tildeG k ω := Iff.rfl

/-- Multiplicative-additive gradient shrinkage model: `0 < qMin ≤ qMax ≤ 1` and for every `k ≥ 1`
and `ω : Ω`, `q k ω ∈ [qMin, qMax]` and `tildeG k ω = q k ω • g k ω + ε k ω`. -/
def isShrinkageGradient (g tildeG : ℕ → Ω → E) (q : ℕ → Ω → ℝ) (ε : ℕ → Ω → E)
    (qMin qMax : ℝ) : Prop :=
  0 < qMin ∧ qMin ≤ qMax ∧ qMax ≤ 1 ∧
    ∀ k ≥ 1, ∀ ω : Ω, q k ω ∈ Icc qMin qMax ∧ tildeG k ω = q k ω • g k ω + ε k ω

/-- Definitional unfolding of `isShrinkageGradient`. -/
theorem isShrinkageGradient_def (g tildeG : ℕ → Ω → E) (q : ℕ → Ω → ℝ) (ε : ℕ → Ω → E)
    (qMin qMax : ℝ) :
    isShrinkageGradient g tildeG q ε qMin qMax =
      (0 < qMin ∧ qMin ≤ qMax ∧ qMax ≤ 1 ∧
        ∀ k ≥ 1, ∀ ω : Ω, q k ω ∈ Icc qMin qMax ∧ tildeG k ω = q k ω • g k ω + ε k ω) := rfl

/-- Characterization of `isShrinkageGradient`. -/
@[simp, grind =]
theorem isShrinkageGradient_iff {g tildeG : ℕ → Ω → E} {q : ℕ → Ω → ℝ} {ε : ℕ → Ω → E}
    {qMin qMax : ℝ} :
    isShrinkageGradient g tildeG q ε qMin qMax ↔
      0 < qMin ∧ qMin ≤ qMax ∧ qMax ≤ 1 ∧
        ∀ k ≥ 1, ∀ ω : Ω, q k ω ∈ Icc qMin qMax ∧ tildeG k ω = q k ω • g k ω + ε k ω := Iff.rfl

end Iterates

/-! ### Effective stepsize and quantization-adjusted moment constants -/

section Constants

/-- Effective stepsize `μ_k * q_k` induced by nominal stepsize `μ_k` and shrinkage `q_k`. -/
def effectiveStepsize (μ_k q_k : ℝ) : ℝ := μ_k * q_k

/-- Definitional unfolding of `effectiveStepsize`. -/
theorem effectiveStepsize_def (μ_k q_k : ℝ) : effectiveStepsize μ_k q_k = μ_k * q_k := rfl

/-- Effective descent coefficient `μ_q = q_min * μ`. -/
def effectiveStepCoeff (qMin μ : ℝ) : ℝ := qMin * μ

/-- Definitional unfolding of `effectiveStepCoeff`. -/
theorem effectiveStepCoeff_def (qMin μ : ℝ) : effectiveStepCoeff qMin μ = qMin * μ := rfl

/-- Quantization-adjusted additive variance constant `M̃ = q_max ^ 2 * M + M_ε`. -/
def tildeM (qMax M Mε : ℝ) : ℝ := qMax ^ 2 * M + Mε

/-- Definitional unfolding of `tildeM`. -/
theorem tildeM_def (qMax M Mε : ℝ) : tildeM qMax M Mε = qMax ^ 2 * M + Mε := rfl

/-- Quantization-adjusted gradient-proportional variance constant
`M̃_V = q_max ^ 2 * M_V + M_{ε,V}`. -/
def tildeMV (qMax MV MεV : ℝ) : ℝ := qMax ^ 2 * MV + MεV

/-- Definitional unfolding of `tildeMV`. -/
theorem tildeMV_def (qMax MV MεV : ℝ) : tildeMV qMax MV MεV = qMax ^ 2 * MV + MεV := rfl

/-- Quantization-adjusted second-moment coefficient `M̃_G = M̃_V + q_max ^ 2 * μ_G ^ 2`. -/
def tildeMG (qMax μG MV MεV : ℝ) : ℝ := tildeMV qMax MV MεV + qMax ^ 2 * μG ^ 2

/-- Definitional unfolding of `tildeMG`. -/
theorem tildeMG_def (qMax μG MV MεV : ℝ) :
    tildeMG qMax μG MV MεV = tildeMV qMax MV MεV + qMax ^ 2 * μG ^ 2 := rfl

/-- Fixed-stepsize asymptotic suboptimality limit `ᾱ * L * M̃ / (2 * c * μ_q)`. -/
def fixedStepLimit (αBar L c qMin μ M_tilde : ℝ) : ℝ :=
  αBar * L * M_tilde / (2 * c * effectiveStepCoeff qMin μ)

/-- Definitional unfolding of `fixedStepLimit`. -/
theorem fixedStepLimit_def (αBar L c qMin μ M_tilde : ℝ) :
    fixedStepLimit αBar L c qMin μ M_tilde =
      αBar * L * M_tilde / (2 * c * effectiveStepCoeff qMin μ) := rfl

/-- Diminishing stepsize schedule `α_k = β / (γ + k)`. -/
def diminishingStep (β γ : ℝ) (k : ℕ) : ℝ := β / (γ + (k : ℝ))

/-- Definitional unfolding of `diminishingStep`. -/
theorem diminishingStep_def (β γ : ℝ) (k : ℕ) :
    diminishingStep β γ k = β / (γ + (k : ℝ)) := rfl

/-- Diminishing-stepsize rate constant
`ν_q = max { β ^ 2 * L * M̃ / (2 * (β * c * μ_q - 1)), (γ + 1) * initGap }`. -/
def diminishingRateConst (β γ L c qMin μ M_tilde initGap : ℝ) : ℝ :=
  max (β ^ 2 * L * M_tilde / (2 * (β * c * effectiveStepCoeff qMin μ - 1))) ((γ + 1) * initGap)

/-- Definitional unfolding of `diminishingRateConst`. -/
theorem diminishingRateConst_def (β γ L c qMin μ M_tilde initGap : ℝ) :
    diminishingRateConst β γ L c qMin μ M_tilde initGap =
      max (β ^ 2 * L * M_tilde / (2 * (β * c * effectiveStepCoeff qMin μ - 1)))
        ((γ + 1) * initGap) := rfl

/-- Full-precision diminishing-stepsize rate constant
`ν = max { β ^ 2 * L * M / (2 * (β * c * μ - 1)), (γ + 1) * initGap }`. -/
def fullPrecisionRateConst (β γ L c μ M initGap : ℝ) : ℝ :=
  max (β ^ 2 * L * M / (2 * (β * c * μ - 1))) ((γ + 1) * initGap)

/-- Definitional unfolding of `fullPrecisionRateConst`. -/
theorem fullPrecisionRateConst_def (β γ L c μ M initGap : ℝ) :
    fullPrecisionRateConst β γ L c μ M initGap =
      max (β ^ 2 * L * M / (2 * (β * c * μ - 1))) ((γ + 1) * initGap) := rfl

/-- Noise-to-rate inflation factor `ρ = (M̃ / M) * ((β * c * μ - 1) / (β * c * μ_q - 1))`
comparing quantized vs. full-precision diminishing-stepsize constants. -/
def inflationFactor (β c qMin μ M M_tilde : ℝ) : ℝ :=
  (M_tilde / M) * ((β * c * μ - 1) / (β * c * effectiveStepCoeff qMin μ - 1))

/-- Definitional unfolding of `inflationFactor`. -/
theorem inflationFactor_def (β c qMin μ M M_tilde : ℝ) :
    inflationFactor β c qMin μ M M_tilde =
      (M_tilde / M) * ((β * c * μ - 1) / (β * c * effectiveStepCoeff qMin μ - 1)) := rfl

end Constants

/-! ### Assumption 2: First and second moment bounds with quantization -/

section MomentBounds

variable {Ω E : Type*} {m₀ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Assumption 2 (first and second moment limits with quantization):
(a) iterates `{w k}_{k ≥ 1}` remain in an open set `U` where `F` is bounded below by `FInf`;
(b) `0 < μ ≤ μG`, `0 < qMin ≤ qMax ≤ 1`, and for all `k ≥ 1`, conditional on `ℱ k`,
    `qMin * μ * ‖gradF (w k ω)‖ ^ 2 ≤ ⟪gradF (w k ω), μℙ[tildeG k | ℱ k] ω⟫_ℝ` and
    `‖μℙ[tildeG k | ℱ k] ω‖ ≤ qMax * μG * ‖gradF (w k ω)‖` almost everywhere;
(c) `0 ≤ M, MV, Mε, MεV` and for all `k ≥ 1`, conditional on `ℱ k`,
    `μℙ[‖tildeG k ·‖ ^ 2 | ℱ k] ω - ‖μℙ[tildeG k | ℱ k] ω‖ ^ 2 ≤ M̃ + M̃_V * ‖gradF (w k ω)‖ ^ 2`
    almost everywhere. -/
def HasQuantizedMomentBounds (μℙ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (F : E → ℝ) (gradF : E → E) (w tildeG : ℕ → Ω → E)
    (FInf μ μG qMin qMax M MV Mε MεV : ℝ) : Prop :=
  (∃ U : Set E, IsOpen U ∧ (∀ x ∈ U, FInf ≤ F x) ∧ ∀ k ≥ 1, ∀ ω : Ω, w k ω ∈ U) ∧
  (0 < μ ∧ μ ≤ μG ∧ 0 < qMin ∧ qMin ≤ qMax ∧ qMax ≤ 1) ∧
  (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
    qMin * μ * ‖gradF (w k ω)‖ ^ 2 ≤ ⟪gradF (w k ω), condExp (ℱ k) μℙ (tildeG k) ω⟫_ℝ) ∧
  (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
    ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ≤ qMax * μG * ‖gradF (w k ω)‖) ∧
  (0 ≤ M ∧ 0 ≤ MV ∧ 0 ≤ Mε ∧ 0 ≤ MεV) ∧
  (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
    condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω - ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ^ 2 ≤
      tildeM qMax M Mε + tildeMV qMax MV MεV * ‖gradF (w k ω)‖ ^ 2)

omit [CompleteSpace E] in
/-- Definitional unfolding of `HasQuantizedMomentBounds`. -/
theorem hasQuantizedMomentBounds_def (μℙ : Measure Ω) (ℱ : Filtration ℕ m₀)
    (F : E → ℝ) (gradF : E → E) (w tildeG : ℕ → Ω → E)
    (FInf μ μG qMin qMax M MV Mε MεV : ℝ) :
    HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG FInf μ μG qMin qMax M MV Mε MεV =
      ((∃ U : Set E, IsOpen U ∧ (∀ x ∈ U, FInf ≤ F x) ∧ ∀ k ≥ 1, ∀ ω : Ω, w k ω ∈ U) ∧
      (0 < μ ∧ μ ≤ μG ∧ 0 < qMin ∧ qMin ≤ qMax ∧ qMax ≤ 1) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
        qMin * μ * ‖gradF (w k ω)‖ ^ 2 ≤ ⟪gradF (w k ω), condExp (ℱ k) μℙ (tildeG k) ω⟫_ℝ) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
        ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ≤ qMax * μG * ‖gradF (w k ω)‖) ∧
      (0 ≤ M ∧ 0 ≤ MV ∧ 0 ≤ Mε ∧ 0 ≤ MεV) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
        condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω - ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ^ 2 ≤
          tildeM qMax M Mε + tildeMV qMax MV MεV * ‖gradF (w k ω)‖ ^ 2)) := rfl

omit [CompleteSpace E] in
/-- Characterization of `HasQuantizedMomentBounds`. -/
@[simp, grind =]
theorem hasQuantizedMomentBounds_iff {μℙ : Measure Ω} {ℱ : Filtration ℕ m₀}
    {F : E → ℝ} {gradF : E → E} {w tildeG : ℕ → Ω → E}
    {FInf μ μG qMin qMax M MV Mε MεV : ℝ} :
    HasQuantizedMomentBounds μℙ ℱ F gradF w tildeG FInf μ μG qMin qMax M MV Mε MεV ↔
      (∃ U : Set E, IsOpen U ∧ (∀ x ∈ U, FInf ≤ F x) ∧ ∀ k ≥ 1, ∀ ω : Ω, w k ω ∈ U) ∧
      (0 < μ ∧ μ ≤ μG ∧ 0 < qMin ∧ qMin ≤ qMax ∧ qMax ≤ 1) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
        qMin * μ * ‖gradF (w k ω)‖ ^ 2 ≤ ⟪gradF (w k ω), condExp (ℱ k) μℙ (tildeG k) ω⟫_ℝ) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
        ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ≤ qMax * μG * ‖gradF (w k ω)‖) ∧
      (0 ≤ M ∧ 0 ≤ MV ∧ 0 ≤ Mε ∧ 0 ≤ MεV) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂μℙ,
        condExp (ℱ k) μℙ (fun ω' ↦ ‖tildeG k ω'‖ ^ 2) ω - ‖condExp (ℱ k) μℙ (tildeG k) ω‖ ^ 2 ≤
          tildeM qMax M Mε + tildeMV qMax MV MεV * ‖gradF (w k ω)‖ ^ 2) := Iff.rfl

end MomentBounds

end Papers.arxiv_2508_07142
