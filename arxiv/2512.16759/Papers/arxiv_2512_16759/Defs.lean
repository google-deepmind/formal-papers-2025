module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dante de Roos, Ben Chugg, Peter Grünwald,
   Aaditya Ramdas, "Rao-Blackwellized e-variables", arXiv:2512.16759,
   https://arxiv.org/abs/2512.16759. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Analysis.Convex.Function
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Core Definitions for Rao-Blackwellized E-Statistics

This module introduces the measure-theoretic definitions underlying the Rao-Blackwell theory for
e-variables, e-processes, compound e-variables, and asymptotic e-variables (`arXiv:2512.16759`):

- **Extended-real expectation and conditional expectation**: positive/negative parts
  `erealPosPart` and `erealNegPart` in `ℝ≥0∞`, well-defined expectation
  `HasWellDefinedExpectation`, generalized expectation `erealExpectation` in `EReal`,
  monotone-truncation conditional expectation `nonnegCondExp` for `[0, ∞]`-valued random
  variables, and generalized conditional expectation `erealCondExp`.
- **Concave utility extension and ratio convention**: order-continuous extension
  `extendConcaveUtility` of a concave function `(0, ∞) → ℝ` to `[0, ∞] → [-∞, ∞]`,
  `extendLogUtility`, and extended-real division `eRatio` with `0 / 0 = 0` and `∞ / ∞ = 1`.
- **Sufficiency and e-statistics**: extended e-variables `IsExtendedEVariable` (with bridge from
  `ProbabilityTheory.IsEVariable`), null e-variables `IsNullEVariable`, effective null
  `effectiveNull`, sufficient sub-`σ`-fields `IsSufficientSigmaField` and sufficient statistics
  `IsSufficientStatistic`, universal conditional expectation `universalCondExp`, sufficient
  filtrations `IsSufficientFiltration`, e-processes `IsExtendedEProcess`, compound e-variables
  `IsCompoundEVariable`, (uniform) asymptotic e-variables `IsAsymptoticEVariable` and
  `IsUniformAsymptoticEVariable`, and GRO/GROW optimality predicates `IsGROEVariable` and
  `IsGROWEVariable`.

## Main declarations

- `Papers.arxiv_2512_16759.erealPosPart`, `Papers.arxiv_2512_16759.erealNegPart`,
  `Papers.arxiv_2512_16759.HasWellDefinedExpectation`,
  `Papers.arxiv_2512_16759.erealExpectation`,
  `Papers.arxiv_2512_16759.nonnegCondExp`, `Papers.arxiv_2512_16759.erealCondExp`.
- `Papers.arxiv_2512_16759.extendConcaveUtility`,
  `Papers.arxiv_2512_16759.extendLogUtility`, `Papers.arxiv_2512_16759.eRatio`.
- `Papers.arxiv_2512_16759.IsExtendedEVariable`, `Papers.arxiv_2512_16759.IsNullEVariable`,
  `Papers.arxiv_2512_16759.effectiveNull`,
  `Papers.arxiv_2512_16759.IsSufficientSigmaField`,
  `Papers.arxiv_2512_16759.IsSufficientStatistic`,
  `Papers.arxiv_2512_16759.universalCondExp`,
  `Papers.arxiv_2512_16759.IsSufficientFiltration`,
  `Papers.arxiv_2512_16759.IsExtendedEProcess`,
  `Papers.arxiv_2512_16759.IsCompoundEVariable`,
  `Papers.arxiv_2512_16759.IsAsymptoticEVariable`,
  `Papers.arxiv_2512_16759.IsUniformAsymptoticEVariable`,
  `Papers.arxiv_2512_16759.IsGROEVariable`, `Papers.arxiv_2512_16759.IsGROWEVariable`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`):

- Section 1 (`main.tex:69`): Markov tail calibration for `[0, ∞]`-valued e-variables.
- Section 2.1 (`main.tex:78-87`): sufficient statistics, sufficient `σ`-fields, generalized
  (conditional) expectations, concave utility extensions, and e-variables.
- Section 2.3 (`main.tex:136, 161`): effective null `P_eff` and ratio conventions `0/0 = 0`,
  `∞/∞ = 1`.
- Appendix A.4 (`main.tex:298-308`): e-processes and sufficient filtrations.
- Appendix A.2--A.3 (`main.tex:263-295`): compound e-variables and (uniform) asymptotic
  e-variables.
- Section 3.1 (`main.tex:182`): GRO and GROW e-variables.

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### Extended-real positive/negative parts and generalized expectations -/

section ExtendedExpectation

/-- Positive part `max(0, y)` of an extended real number `y : EReal`, valued in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def erealPosPart (y : EReal) : ℝ≥0∞ :=
  y.toENNReal

/-- Negative part `max(0, -y)` of an extended real number `y : EReal`, valued in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def erealNegPart (y : EReal) : ℝ≥0∞ :=
  (-y).toENNReal

lemma erealPosPart_def (y : EReal) : erealPosPart y = y.toENNReal := by
  unfold erealPosPart; rfl

lemma erealNegPart_def (y : EReal) : erealNegPart y = (-y).toENNReal := by
  unfold erealNegPart; rfl

@[simp]
lemma erealPosPart_coe (r : ℝ) : erealPosPart (r : EReal) = ENNReal.ofReal r := by
  unfold erealPosPart; rfl

@[simp]
lemma erealNegPart_coe (r : ℝ) : erealNegPart (r : EReal) = ENNReal.ofReal (-r) := by
  unfold erealNegPart
  simp [← EReal.coe_neg]

@[simp]
lemma erealPosPart_top : erealPosPart ⊤ = ⊤ := by
  unfold erealPosPart; rfl

@[simp]
lemma erealPosPart_bot : erealPosPart ⊥ = 0 := by
  unfold erealPosPart; simp

@[simp]
lemma erealNegPart_top : erealNegPart ⊤ = 0 := by
  unfold erealNegPart; simp

@[simp]
lemma erealNegPart_bot : erealNegPart ⊥ = ⊤ := by
  unfold erealNegPart; rfl

lemma measurable_erealPosPart : Measurable erealPosPart := by
  unfold erealPosPart
  exact measurable_id.ereal_toENNReal

lemma measurable_erealNegPart : Measurable erealNegPart := by
  unfold erealNegPart
  exact measurable_neg.ereal_toENNReal

/-- An extended-real random variable `Y : Ω → EReal` has a *well-defined expectation* under `P`
when at least one of `E_P[Y⁺]` or `E_P[Y⁻]` is finite. -/
@[nolint defsWithUnderscore]
def HasWellDefinedExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → EReal) : Prop :=
  (∫⁻ ω, erealPosPart (Y ω) ∂P) < ⊤ ∨ (∫⁻ ω, erealNegPart (Y ω) ∂P) < ⊤

lemma hasWellDefinedExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → EReal) :
    HasWellDefinedExpectation P Y =
      ((∫⁻ ω, erealPosPart (Y ω) ∂P) < ⊤ ∨ (∫⁻ ω, erealNegPart (Y ω) ∂P) < ⊤) := by
  unfold HasWellDefinedExpectation; rfl

lemma hasWellDefinedExpectation_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → EReal} :
    HasWellDefinedExpectation P Y ↔
      (∫⁻ ω, erealPosPart (Y ω) ∂P) < ⊤ ∨ (∫⁻ ω, erealNegPart (Y ω) ∂P) < ⊤ := by
  rw [hasWellDefinedExpectation_def]

lemma hasWellDefinedExpectation_of_bddAbove {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → EReal} {C : ℝ} (hY : ∀ ω, Y ω ≤ (C : EReal)) :
    HasWellDefinedExpectation P Y := by
  rw [hasWellDefinedExpectation_iff]
  left
  have hle : ∀ ω, erealPosPart (Y ω) ≤ ENNReal.ofReal C := fun ω ↦ by
    unfold erealPosPart
    exact (EReal.toENNReal_le_toENNReal (hY ω)).trans (by simp)
  exact (lintegral_mono hle).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ))

lemma hasWellDefinedExpectation_of_bddBelow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → EReal} {C : ℝ} (hY : ∀ ω, (C : EReal) ≤ Y ω) :
    HasWellDefinedExpectation P Y := by
  rw [hasWellDefinedExpectation_iff]
  right
  have hle : ∀ ω, erealNegPart (Y ω) ≤ ENNReal.ofReal (-C) := fun ω ↦ by
    unfold erealNegPart
    have hneg : -Y ω ≤ ((-C : ℝ) : EReal) := by
      rw [EReal.coe_neg]
      exact EReal.neg_le_neg_iff.mpr (hY ω)
    exact (EReal.toENNReal_le_toENNReal hneg).trans (by simp)
  exact (lintegral_mono hle).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P univ))

/-- Generalized expectation `E_P[Y] = E_P[Y⁺] - E_P[Y⁻]` in `EReal` of an extended-real random
variable `Y : Ω → EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def erealExpectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → EReal) : EReal :=
  ((∫⁻ ω, erealPosPart (Y ω) ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, erealNegPart (Y ω) ∂P : ℝ≥0∞) : EReal)

lemma erealExpectation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → EReal) :
    erealExpectation P Y =
      ((∫⁻ ω, erealPosPart (Y ω) ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, erealNegPart (Y ω) ∂P : ℝ≥0∞) : EReal) := by
  unfold erealExpectation; rfl

/-- Truncated conditional expectation `E_P[min(X, n) | m]` in `ℝ≥0∞` at level `n : ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable def nonnegCondExpTrunc {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENNReal.ofReal ((P[fun ω' ↦ (min (X ω') (n : ℝ≥0∞)).toReal | m]) ω)

/-- Cumulative monotone approximation `sup_{k ≤ n} E_P[min(X, k) | m]` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
noncomputable def nonnegCondExpStep {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k ≤ n, nonnegCondExpTrunc m P X k ω

/-- Generalized conditional expectation `E_P[X | m]` of a `[0, ∞]`-valued random variable
`X : Ω → ℝ≥0∞` given a `σ`-field `m`, constructed as the monotone supremum of truncated
conditional expectations `E_P[min(X, n) | m]`. -/
@[nolint defsWithUnderscore]
noncomputable def nonnegCondExp {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, nonnegCondExpStep m P X n ω

lemma nonnegCondExpTrunc_def {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    nonnegCondExpTrunc m P X n ω =
      ENNReal.ofReal ((P[fun ω' ↦ (min (X ω') (n : ℝ≥0∞)).toReal | m]) ω) := by
  unfold nonnegCondExpTrunc; rfl

lemma nonnegCondExpStep_def {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    nonnegCondExpStep m P X n ω = ⨆ k ≤ n, nonnegCondExpTrunc m P X k ω := by
  unfold nonnegCondExpStep; rfl

lemma nonnegCondExp_def {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (X : Ω → ℝ≥0∞) (ω : Ω) :
    nonnegCondExp m P X ω = ⨆ n : ℕ, nonnegCondExpStep m P X n ω := by
  unfold nonnegCondExp; rfl

/-- Generalized conditional expectation `E_P[Y | m] = E_P[Y⁺ | m] - E_P[Y⁻ | m]` in `EReal` of
an extended-real random variable `Y : Ω → EReal`. -/
@[nolint defsWithUnderscore]
noncomputable def erealCondExp {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (Y : Ω → EReal) (ω : Ω) : EReal :=
  (nonnegCondExp m P (fun ω' ↦ erealPosPart (Y ω')) ω : EReal) -
    (nonnegCondExp m P (fun ω' ↦ erealNegPart (Y ω')) ω : EReal)

lemma erealCondExp_def {Ω : Type*} (m : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (P : Measure[mΩ] Ω) (Y : Ω → EReal) (ω : Ω) :
    erealCondExp m P Y ω =
      (nonnegCondExp m P (fun ω' ↦ erealPosPart (Y ω')) ω : EReal) -
        (nonnegCondExp m P (fun ω' ↦ erealNegPart (Y ω')) ω : EReal) := by
  unfold erealCondExp; rfl

end ExtendedExpectation

/-! ### Concave utility extensions and ratio conventions -/

section UtilityAndRatio

/-- Continuous extension of a utility function `f : ℝ → ℝ` (assumed concave on `(0, ∞)`) to
`[0, ∞] → [-∞, ∞]`, setting `f(0) = lim_{x ↓ 0} f(x)` and `f(∞) = lim_{x → ∞} f(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def extendConcaveUtility (f : ℝ → ℝ) (x : ℝ≥0∞) : EReal :=
  if x = 0 then
    liminf (fun t : ℝ ↦ (f t : EReal)) (𝓝[>] 0)
  else if x = ⊤ then
    liminf (fun t : ℝ ↦ (f t : EReal)) atTop
  else
    (f x.toReal : EReal)

lemma extendConcaveUtility_def (f : ℝ → ℝ) (x : ℝ≥0∞) :
    extendConcaveUtility f x =
      if x = 0 then liminf (fun t : ℝ ↦ (f t : EReal)) (𝓝[>] 0)
      else if x = ⊤ then liminf (fun t : ℝ ↦ (f t : EReal)) atTop
      else (f x.toReal : EReal) := by
  unfold extendConcaveUtility; rfl

@[simp]
lemma extendConcaveUtility_zero (f : ℝ → ℝ) :
    extendConcaveUtility f 0 = liminf (fun t : ℝ ↦ (f t : EReal)) (𝓝[>] 0) := by
  unfold extendConcaveUtility
  exact ite_eq_left rfl

@[simp]
lemma extendConcaveUtility_top (f : ℝ → ℝ) :
    extendConcaveUtility f ⊤ = liminf (fun t : ℝ ↦ (f t : EReal)) atTop := by
  unfold extendConcaveUtility
  simp

@[simp]
lemma extendConcaveUtility_ofReal {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r) :
    extendConcaveUtility f (ENNReal.ofReal r) = (f r : EReal) := by
  have h0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold extendConcaveUtility
  simp [h0, htop, ENNReal.toReal_ofReal hr.le]

/-- Extended logarithm `log : [0, ∞] → [-∞, ∞]` with `log 0 = -∞` and `log ∞ = +∞`. -/
@[nolint defsWithUnderscore]
noncomputable def extendLogUtility (x : ℝ≥0∞) : EReal :=
  if x = 0 then ⊥ else if x = ⊤ then ⊤ else (Real.log x.toReal : EReal)

lemma extendLogUtility_def (x : ℝ≥0∞) :
    extendLogUtility x =
      if x = 0 then ⊥ else if x = ⊤ then ⊤ else (Real.log x.toReal : EReal) := by
  unfold extendLogUtility; rfl

@[simp]
lemma extendLogUtility_zero : extendLogUtility 0 = ⊥ := by
  unfold extendLogUtility
  exact ite_eq_left rfl

@[simp]
lemma extendLogUtility_top : extendLogUtility ⊤ = ⊤ := by
  unfold extendLogUtility
  simp

@[simp]
lemma extendLogUtility_ofReal {r : ℝ} (hr : 0 < r) :
    extendLogUtility (ENNReal.ofReal r) = (Real.log r : EReal) := by
  have h0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have htop : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold extendLogUtility
  simp [h0, htop, ENNReal.toReal_ofReal hr.le]

/-- Extended-real ratio `a / b` on `[0, ∞]` following the conventions `0 / 0 = 0` and
`∞ / ∞ = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def eRatio (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = ⊤ ∧ b = ⊤ then 1 else a / b

lemma eRatio_def (a b : ℝ≥0∞) :
    eRatio a b = if a = ⊤ ∧ b = ⊤ then 1 else a / b := by
  unfold eRatio; rfl

lemma eRatio_zero_zero : eRatio 0 0 = 0 := by
  unfold eRatio; simp

@[simp]
lemma eRatio_top_top : eRatio ⊤ ⊤ = 1 := by
  unfold eRatio; simp

@[simp]
lemma eRatio_of_ne_top {a b : ℝ≥0∞} (hb : b ≠ ⊤) : eRatio a b = a / b := by
  unfold eRatio; simp [hb]

lemma eRatio_top_of_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) : eRatio a ⊤ = 0 := by
  unfold eRatio; simp [ha]

end UtilityAndRatio

/-! ### Sufficiency, e-variables, e-processes, compound & asymptotic e-variables, GRO/GROW -/

section EStatistics

/-- An `[0, ∞]`-valued *e-variable* under a measure `P` is a measurable function `E : Ω → ℝ≥0∞`
with `∫⁻ ω, E ω ∂P ≤ 1`. -/
@[nolint defsWithUnderscore]
def IsExtendedEVariable {Ω : Type*} [MeasurableSpace Ω] (E : Ω → ℝ≥0∞) (P : Measure Ω) : Prop :=
  Measurable E ∧ ∫⁻ ω, E ω ∂P ≤ 1

lemma isExtendedEVariable_def {Ω : Type*} [MeasurableSpace Ω] (E : Ω → ℝ≥0∞) (P : Measure Ω) :
    IsExtendedEVariable E P = (Measurable E ∧ ∫⁻ ω, E ω ∂P ≤ 1) := by
  unfold IsExtendedEVariable; rfl

lemma isExtendedEVariable_iff {Ω : Type*} [MeasurableSpace Ω] {E : Ω → ℝ≥0∞} {P : Measure Ω} :
    IsExtendedEVariable E P ↔ Measurable E ∧ ∫⁻ ω, E ω ∂P ≤ 1 := by
  rw [isExtendedEVariable_def]

lemma IsExtendedEVariable.measurable {Ω : Type*} [MeasurableSpace Ω] {E : Ω → ℝ≥0∞}
    {P : Measure Ω} (h : IsExtendedEVariable E P) : Measurable E :=
  (isExtendedEVariable_iff.mp h).1

lemma IsExtendedEVariable.lintegral_le_one {Ω : Type*} [MeasurableSpace Ω] {E : Ω → ℝ≥0∞}
    {P : Measure Ω} (h : IsExtendedEVariable E P) : ∫⁻ ω, E ω ∂P ≤ 1 :=
  (isExtendedEVariable_iff.mp h).2

/-- Markov tail calibration `P {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal α` for `[0, ∞]`-valued
e-variables (`main.tex:69`). -/
theorem IsExtendedEVariable.measure_one_div_le {Ω : Type*} [MeasurableSpace Ω]
    {E : Ω → ℝ≥0∞} {P : Measure Ω} (hE : IsExtendedEVariable E P) {α : ℝ} (hα : 0 < α) :
    P {ω | ENNReal.ofReal (1 / α) ≤ E ω} ≤ ENNReal.ofReal α := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / α) := ENNReal.ofReal_pos.mpr (by positivity)
  have hne : ENNReal.ofReal (1 / α) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    P {ω | ENNReal.ofReal (1 / α) ≤ E ω}
      ≤ (∫⁻ ω, E ω ∂P) / ENNReal.ofReal (1 / α) :=
          meas_ge_le_lintegral_div hE.1.aemeasurable hpos.ne' hne
    _ ≤ 1 / ENNReal.ofReal (1 / α) := ENNReal.div_le_div_right hE.2 _
    _ = ENNReal.ofReal α := by
          rw [one_div, ENNReal.ofReal_div_of_pos hα, ENNReal.ofReal_one, one_div, inv_inv]

/-- Bridge from a measurable real-valued e-variable `ProbabilityTheory.IsEVariable` to
`IsExtendedEVariable` via `ENNReal.ofReal`. -/
lemma isExtendedEVariable_ofReal_of_isEVariable {Ω : Type*} [MeasurableSpace Ω] {E : Ω → ℝ}
    {P : Measure Ω} (hmeas : Measurable E) (hE : IsEVariable E P) :
    IsExtendedEVariable (fun ω ↦ ENNReal.ofReal (E ω)) P := by
  rw [isExtendedEVariable_iff]
  refine ⟨ENNReal.measurable_ofReal.comp hmeas, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hE.integrable hE.ae_nonneg]
  exact (ENNReal.ofReal_le_ofReal hE.integral_le_one).trans (by simp)

/-- An `[0, ∞]`-valued e-variable for a composite null hypothesis `Θ₀` under `{P_θ}_{θ ∈ Θ}`. -/
@[nolint defsWithUnderscore]
def IsNullEVariable {Θ Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω) (Θ₀ : Set Θ)
    (E : Ω → ℝ≥0∞) : Prop :=
  ∀ θ ∈ Θ₀, IsExtendedEVariable E (P θ)

lemma isNullEVariable_def {Θ Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω) (Θ₀ : Set Θ)
    (E : Ω → ℝ≥0∞) :
    IsNullEVariable P Θ₀ E = ∀ θ ∈ Θ₀, IsExtendedEVariable E (P θ) := by
  unfold IsNullEVariable; rfl

lemma isNullEVariable_iff {Θ Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω} {Θ₀ : Set Θ}
    {E : Ω → ℝ≥0∞} :
    IsNullEVariable P Θ₀ E ↔ ∀ θ ∈ Θ₀, IsExtendedEVariable E (P θ) := by
  rw [isNullEVariable_def]

lemma IsNullEVariable.isExtendedEVariable {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : Ω → ℝ≥0∞} (h : IsNullEVariable P Θ₀ E)
    {θ : Θ} (hθ : θ ∈ Θ₀) : IsExtendedEVariable E (P θ) :=
  isNullEVariable_iff.mp h θ hθ

/-- The *effective null hypothesis* `P_eff`: all measures `Q` on `(Ω, F)` under which every
null e-variable `E` for `Θ₀` satisfies `E_Q[E] ≤ 1`. -/
@[nolint defsWithUnderscore]
def effectiveNull {Θ Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω) (Θ₀ : Set Θ) :
    Set (Measure Ω) :=
  {Q : Measure Ω | ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E → ∫⁻ ω, E ω ∂Q ≤ 1}

lemma mem_effectiveNull_iff {Θ Ω : Type*} [MeasurableSpace Ω] {P : Θ → Measure Ω} {Θ₀ : Set Θ}
    {Q : Measure Ω} :
    Q ∈ effectiveNull P Θ₀ ↔ ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E → ∫⁻ ω, E ω ∂Q ≤ 1 := by
  unfold effectiveNull; rfl

lemma measure_mem_effectiveNull {Θ Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω)
    {Θ₀ : Set Θ} {θ : Θ} (hθ : θ ∈ Θ₀) :
    P θ ∈ effectiveNull P Θ₀ := by
  rw [mem_effectiveNull_iff]
  exact fun _ hE ↦ (hE θ hθ).2

/-- A sub-`σ`-field `m ≤ mΩ` is *sufficient* for `{P_θ}_{θ ∈ A}` if for every measurable
`X : Ω → ℝ≥0∞`, there exists an `m`-measurable universal conditional expectation `g` that agrees
`P_θ`-almost surely with `E_θ[X | m]` for every `θ ∈ A`. -/
@[nolint defsWithUnderscore]
def IsSufficientSigmaField {Θ Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Θ → Measure[mΩ] Ω)
    (A : Set Θ) (m : MeasurableSpace Ω) : Prop :=
  m ≤ mΩ ∧ ∀ (X : Ω → ℝ≥0∞), Measurable[mΩ] X →
    ∃ g : Ω → ℝ≥0∞, Measurable[m] g ∧
      ∀ θ ∈ A, P θ {ω | g ω ≠ nonnegCondExp m (P θ) X ω} = 0

lemma isSufficientSigmaField_def {Θ Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Θ → Measure[mΩ] Ω)
    (A : Set Θ) (m : MeasurableSpace Ω) :
    IsSufficientSigmaField P A m =
      (m ≤ mΩ ∧ ∀ (X : Ω → ℝ≥0∞), Measurable[mΩ] X →
        ∃ g : Ω → ℝ≥0∞, Measurable[m] g ∧
          ∀ θ ∈ A, P θ {ω | g ω ≠ nonnegCondExp m (P θ) X ω} = 0) := by
  unfold IsSufficientSigmaField; rfl

lemma isSufficientSigmaField_iff {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {m : MeasurableSpace Ω} :
    IsSufficientSigmaField P A m ↔
      m ≤ mΩ ∧ ∀ (X : Ω → ℝ≥0∞), Measurable[mΩ] X →
        ∃ g : Ω → ℝ≥0∞, Measurable[m] g ∧
          ∀ θ ∈ A, P θ {ω | g ω ≠ nonnegCondExp m (P θ) X ω} = 0 := by
  rw [isSufficientSigmaField_def]

lemma IsSufficientSigmaField.le {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {m : MeasurableSpace Ω}
    (hS : IsSufficientSigmaField P A m) : m ≤ mΩ :=
  (isSufficientSigmaField_iff.mp hS).1

/-- Canonical universal conditional expectation `E_A[X | m]` associated with a sufficient
`σ`-field `m` for `A`. -/
@[nolint defsWithUnderscore]
noncomputable def universalCondExp {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {m : MeasurableSpace Ω}
    (hS : IsSufficientSigmaField P A m) (X : Ω → ℝ≥0∞) (hX : Measurable[mΩ] X) : Ω → ℝ≥0∞ :=
  Classical.choose (hS.2 X hX)

lemma measurable_universalCondExp {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {m : MeasurableSpace Ω}
    (hS : IsSufficientSigmaField P A m) {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) :
    Measurable[m] (universalCondExp hS X hX) := by
  unfold universalCondExp
  exact (Classical.choose_spec (hS.2 X hX)).1

lemma universalCondExp_ae_eq {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {m : MeasurableSpace Ω}
    (hS : IsSufficientSigmaField P A m) {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X)
    {θ : Θ} (hθ : θ ∈ A) :
    P θ {ω | universalCondExp hS X hX ω ≠ nonnegCondExp m (P θ) X ω} = 0 := by
  unfold universalCondExp
  exact (Classical.choose_spec (hS.2 X hX)).2 θ hθ

/-- A measurable map `S : Ω → 𝒮` is a *sufficient statistic* for `{P_θ}_{θ ∈ A}` if its
generated `σ`-field `MeasurableSpace.comap S ‹MeasurableSpace 𝒮›` is sufficient for `A`. -/
@[nolint defsWithUnderscore]
def IsSufficientStatistic {Θ Ω 𝒮 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒮]
    (P : Θ → Measure[mΩ] Ω) (A : Set Θ) (S : Ω → 𝒮) : Prop :=
  Measurable[mΩ] S ∧ IsSufficientSigmaField P A (MeasurableSpace.comap S ‹MeasurableSpace 𝒮›)

lemma isSufficientStatistic_def {Θ Ω 𝒮 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒮]
    (P : Θ → Measure[mΩ] Ω) (A : Set Θ) (S : Ω → 𝒮) :
    IsSufficientStatistic P A S =
      (Measurable[mΩ] S ∧
        IsSufficientSigmaField P A (MeasurableSpace.comap S ‹MeasurableSpace 𝒮›)) := by
  unfold IsSufficientStatistic; rfl

lemma isSufficientStatistic_iff {Θ Ω 𝒮 : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace 𝒮]
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {S : Ω → 𝒮} :
    IsSufficientStatistic P A S ↔
      Measurable[mΩ] S ∧
        IsSufficientSigmaField P A (MeasurableSpace.comap S ‹MeasurableSpace 𝒮›) := by
  rw [isSufficientStatistic_def]

lemma IsSufficientStatistic.measurable {Θ Ω 𝒮 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒮] {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {S : Ω → 𝒮}
    (hS : IsSufficientStatistic P A S) : Measurable[mΩ] S :=
  (isSufficientStatistic_iff.mp hS).1

lemma IsSufficientStatistic.sufficientSigmaField {Θ Ω 𝒮 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒮] {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {S : Ω → 𝒮}
    (hS : IsSufficientStatistic P A S) :
    IsSufficientSigmaField P A (MeasurableSpace.comap S ‹MeasurableSpace 𝒮›) :=
  (isSufficientStatistic_iff.mp hS).2

/-- A sub-filtration `(𝒮_t)_{t ≥ 0}` of `(ℱ_t)_{t ≥ 0}` is a *sufficient filtration* for
`{P_θ}_{θ ∈ A}` if `𝒮_t ≤ ℱ_t` and `𝒮_t` is sufficient for `A` in the `ℱ_t`-experiment at every
time `t : ℕ` (`main.tex:303`). -/
@[nolint defsWithUnderscore]
def IsSufficientFiltration {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Θ → Measure[mΩ] Ω) (A : Set Θ) (ℱ 𝒮 : Filtration ℕ mΩ) : Prop :=
  ∀ t : ℕ, 𝒮 t ≤ ℱ t ∧
    @IsSufficientSigmaField Θ Ω (ℱ t) (fun θ ↦ (P θ).trim (ℱ.le t)) A (𝒮 t)

lemma isSufficientFiltration_def {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Θ → Measure[mΩ] Ω) (A : Set Θ) (ℱ 𝒮 : Filtration ℕ mΩ) :
    IsSufficientFiltration P A ℱ 𝒮 =
      ∀ t : ℕ, 𝒮 t ≤ ℱ t ∧
        @IsSufficientSigmaField Θ Ω (ℱ t) (fun θ ↦ (P θ).trim (ℱ.le t)) A (𝒮 t) := by
  unfold IsSufficientFiltration; rfl

lemma isSufficientFiltration_iff {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ} :
    IsSufficientFiltration P A ℱ 𝒮 ↔
      ∀ t : ℕ, 𝒮 t ≤ ℱ t ∧
        @IsSufficientSigmaField Θ Ω (ℱ t) (fun θ ↦ (P θ).trim (ℱ.le t)) A (𝒮 t) := by
  rw [isSufficientFiltration_def]

lemma IsSufficientFiltration.le {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) (t : ℕ) : 𝒮 t ≤ ℱ t :=
  (isSufficientFiltration_iff.mp hS t).1

lemma IsSufficientFiltration.sufficientSigmaField {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) (t : ℕ) :
    @IsSufficientSigmaField Θ Ω (ℱ t) (fun θ ↦ (P θ).trim (ℱ.le t)) A (𝒮 t) :=
  (isSufficientFiltration_iff.mp hS t).2

/-- Stopped value `E_τ` of a `[0, ∞]`-valued process `E : ℕ → Ω → ℝ≥0∞` at a stopping time
`τ : Ω → WithTop ℕ`, taking value `0` on `{τ = ⊤}`. -/
@[nolint defsWithUnderscore]
noncomputable def stoppedExtendedValue {Ω : Type*} (E : ℕ → Ω → ℝ≥0∞)
    (τ : Ω → WithTop ℕ) (ω : Ω) : ℝ≥0∞ :=
  if h : τ ω = ⊤ then 0 else E ((τ ω).untop h) ω

lemma stoppedExtendedValue_def {Ω : Type*} (E : ℕ → Ω → ℝ≥0∞) (τ : Ω → WithTop ℕ) (ω : Ω) :
    stoppedExtendedValue E τ ω = if h : τ ω = ⊤ then 0 else E ((τ ω).untop h) ω := by
  unfold stoppedExtendedValue; rfl

@[simp]
lemma stoppedExtendedValue_of_ne_top {Ω : Type*} {E : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ}
    {ω : Ω} (h : τ ω ≠ ⊤) :
    stoppedExtendedValue E τ ω = E ((τ ω).untop h) ω := by
  unfold stoppedExtendedValue
  exact dite_eq_right h

@[simp]
lemma stoppedExtendedValue_of_eq_top {Ω : Type*} {E : ℕ → Ω → ℝ≥0∞} {τ : Ω → WithTop ℕ}
    {ω : Ω} (h : τ ω = ⊤) :
    stoppedExtendedValue E τ ω = 0 := by
  unfold stoppedExtendedValue
  exact dite_eq_left h

lemma stoppedExtendedValue_coe {Ω : Type*} (E : ℕ → Ω → ℝ≥0∞) (τ : Ω → ℕ) (ω : Ω) :
    stoppedExtendedValue E (fun ω' ↦ (τ ω' : WithTop ℕ)) ω = E (τ ω) ω := by
  unfold stoppedExtendedValue
  split_ifs with h
  · exact absurd h WithTop.coe_ne_top
  · rfl

/-- An `[0, ∞]`-valued *e-process* under `P` with respect to a filtration `ℱ` is an
`ℱ`-adapted sequence `(E_t)_{t ≥ 0}` of `[0, ∞]`-valued random variables such that `E_τ` is an
e-variable under `P` at every `ℱ`-stopping time `τ`. -/
@[nolint defsWithUnderscore]
def IsExtendedEProcess {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (P : Measure Ω) : Prop :=
  (∀ t : ℕ, Measurable[ℱ t] (E t)) ∧
    ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ → IsExtendedEVariable (stoppedExtendedValue E τ) P

lemma isExtendedEProcess_def {Ω : Type*} [MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ≥0∞) (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (P : Measure Ω) :
    IsExtendedEProcess E ℱ P =
      ((∀ t : ℕ, Measurable[ℱ t] (E t)) ∧
        ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
          IsExtendedEVariable (stoppedExtendedValue E τ) P) := by
  unfold IsExtendedEProcess; rfl

lemma isExtendedEProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω} :
    IsExtendedEProcess E ℱ P ↔
      (∀ t : ℕ, Measurable[ℱ t] (E t)) ∧
        ∀ τ : Ω → WithTop ℕ, IsStoppingTime ℱ τ →
          IsExtendedEVariable (stoppedExtendedValue E τ) P := by
  rw [isExtendedEProcess_def]

lemma IsExtendedEProcess.adapted {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω}
    (hE : IsExtendedEProcess E ℱ P) (t : ℕ) : Measurable[ℱ t] (E t) :=
  (isExtendedEProcess_iff.mp hE).1 t

lemma IsExtendedEProcess.isExtendedEVariable {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Ω → ℝ≥0∞} {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} {P : Measure Ω}
    (hE : IsExtendedEProcess E ℱ P) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsExtendedEVariable (stoppedExtendedValue E τ) P :=
  (isExtendedEProcess_iff.mp hE).2 τ hτ

/-- An `[0, ∞]`-valued e-process for a composite null `Θ₀` with respect to `ℱ`. -/
@[nolint defsWithUnderscore]
def IsNullEProcess {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ : Set Θ) (E : ℕ → Ω → ℝ≥0∞)
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) : Prop :=
  ∀ θ ∈ Θ₀, IsExtendedEProcess E ℱ (P θ)

lemma isNullEProcess_def {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ : Set Θ) (E : ℕ → Ω → ℝ≥0∞)
    (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) :
    IsNullEProcess P Θ₀ E ℱ = ∀ θ ∈ Θ₀, IsExtendedEProcess E ℱ (P θ) := by
  unfold IsNullEProcess; rfl

lemma isNullEProcess_iff {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : ℕ → Ω → ℝ≥0∞}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} :
    IsNullEProcess P Θ₀ E ℱ ↔ ∀ θ ∈ Θ₀, IsExtendedEProcess E ℱ (P θ) := by
  rw [isNullEProcess_def]

lemma IsNullEProcess.isExtendedEProcess {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : ℕ → Ω → ℝ≥0∞}
    {ℱ : Filtration ℕ ‹MeasurableSpace Ω›} (hE : IsNullEProcess P Θ₀ E ℱ)
    {θ : Θ} (hθ : θ ∈ Θ₀) : IsExtendedEProcess E ℱ (P θ) :=
  isNullEProcess_iff.mp hE θ hθ

/-- A *compound e-variable* `(E_1, ..., E_K)` for null hypotheses `Θ₀^1, ..., Θ₀^K` satisfies
`∑_{k : θ ∈ Θ₀^k} E_θ[E_k] ≤ K` for every `θ ∈ ⋃_k Θ₀^k`. -/
@[nolint defsWithUnderscore]
def IsCompoundEVariable {Θ Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : Θ → Measure Ω) (Θ₀ : Fin K → Set Θ) (E : Fin K → Ω → ℝ≥0∞) : Prop :=
  (∀ k : Fin K, Measurable (E k)) ∧
    ∀ θ ∈ ⋃ k : Fin K, Θ₀ k,
      (by classical exact ∑ k ∈ Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k), ∫⁻ ω, E k ω ∂P θ) ≤
        (K : ℝ≥0∞)

lemma isCompoundEVariable_def {Θ Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (P : Θ → Measure Ω) (Θ₀ : Fin K → Set Θ) (E : Fin K → Ω → ℝ≥0∞) :
    IsCompoundEVariable P Θ₀ E =
      ((∀ k : Fin K, Measurable (E k)) ∧
        ∀ θ ∈ ⋃ k : Fin K, Θ₀ k,
          (by classical exact ∑ k ∈ Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k), ∫⁻ ω, E k ω ∂P θ) ≤
            (K : ℝ≥0∞)) := by
  unfold IsCompoundEVariable; rfl

lemma isCompoundEVariable_iff {Θ Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Θ → Measure Ω} {Θ₀ : Fin K → Set Θ} {E : Fin K → Ω → ℝ≥0∞} :
    IsCompoundEVariable P Θ₀ E ↔
      (∀ k : Fin K, Measurable (E k)) ∧
        ∀ θ ∈ ⋃ k : Fin K, Θ₀ k,
          (by classical exact ∑ k ∈ Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k), ∫⁻ ω, E k ω ∂P θ) ≤
            (K : ℝ≥0∞) := by
  rw [isCompoundEVariable_def]

lemma IsCompoundEVariable.measurable {Θ Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Θ → Measure Ω} {Θ₀ : Fin K → Set Θ} {E : Fin K → Ω → ℝ≥0∞}
    (hE : IsCompoundEVariable P Θ₀ E) (k : Fin K) : Measurable (E k) :=
  (isCompoundEVariable_iff.mp hE).1 k

lemma IsCompoundEVariable.sum_lintegral_le {Θ Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {P : Θ → Measure Ω} {Θ₀ : Fin K → Set Θ} {E : Fin K → Ω → ℝ≥0∞}
    (hE : IsCompoundEVariable P Θ₀ E) {θ : Θ} (hθ : θ ∈ ⋃ k : Fin K, Θ₀ k) :
    (by classical exact ∑ k ∈ Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k), ∫⁻ ω, E k ω ∂P θ) ≤
      (K : ℝ≥0∞) :=
  (isCompoundEVariable_iff.mp hE).2 θ hθ

/-- An *asymptotic e-variable* `(E_n)_{n ≥ 0}` for `Θ₀` satisfies
`limsup_{n → ∞} E_θ[E_n] ≤ 1` for every `θ ∈ Θ₀`. -/
@[nolint defsWithUnderscore]
def IsAsymptoticEVariable {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ : Set Θ) (E : ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ n : ℕ, Measurable (E n)) ∧
    ∀ θ ∈ Θ₀, Filter.limsup (fun n ↦ ∫⁻ ω, E n ω ∂P θ) Filter.atTop ≤ 1

lemma isAsymptoticEVariable_def {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ : Set Θ) (E : ℕ → Ω → ℝ≥0∞) :
    IsAsymptoticEVariable P Θ₀ E =
      ((∀ n : ℕ, Measurable (E n)) ∧
        ∀ θ ∈ Θ₀, Filter.limsup (fun n ↦ ∫⁻ ω, E n ω ∂P θ) Filter.atTop ≤ 1) := by
  unfold IsAsymptoticEVariable; rfl

lemma isAsymptoticEVariable_iff {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : ℕ → Ω → ℝ≥0∞} :
    IsAsymptoticEVariable P Θ₀ E ↔
      (∀ n : ℕ, Measurable (E n)) ∧
        ∀ θ ∈ Θ₀, Filter.limsup (fun n ↦ ∫⁻ ω, E n ω ∂P θ) Filter.atTop ≤ 1 := by
  rw [isAsymptoticEVariable_def]

lemma IsAsymptoticEVariable.measurable {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : ℕ → Ω → ℝ≥0∞}
    (hE : IsAsymptoticEVariable P Θ₀ E) (n : ℕ) : Measurable (E n) :=
  (isAsymptoticEVariable_iff.mp hE).1 n

lemma IsAsymptoticEVariable.limsup_le_one {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : ℕ → Ω → ℝ≥0∞}
    (hE : IsAsymptoticEVariable P Θ₀ E) {θ : Θ} (hθ : θ ∈ Θ₀) :
    Filter.limsup (fun n ↦ ∫⁻ ω, E n ω ∂P θ) Filter.atTop ≤ 1 :=
  (isAsymptoticEVariable_iff.mp hE).2 θ hθ

/-- A *uniform asymptotic e-variable* `(E_n)_{n ≥ 0}` for `Θ₀` satisfies
`limsup_{n → ∞} sup_{θ ∈ Θ₀} E_θ[E_n] ≤ 1`. -/
@[nolint defsWithUnderscore]
def IsUniformAsymptoticEVariable {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ : Set Θ) (E : ℕ → Ω → ℝ≥0∞) : Prop :=
  (∀ n : ℕ, Measurable (E n)) ∧
    Filter.limsup (fun n ↦ ⨆ θ ∈ Θ₀, ∫⁻ ω, E n ω ∂P θ) Filter.atTop ≤ 1

lemma isUniformAsymptoticEVariable_def {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ : Set Θ) (E : ℕ → Ω → ℝ≥0∞) :
    IsUniformAsymptoticEVariable P Θ₀ E =
      ((∀ n : ℕ, Measurable (E n)) ∧
        Filter.limsup (fun n ↦ ⨆ θ ∈ Θ₀, ∫⁻ ω, E n ω ∂P θ) Filter.atTop ≤ 1) := by
  unfold IsUniformAsymptoticEVariable; rfl

lemma isUniformAsymptoticEVariable_iff {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : ℕ → Ω → ℝ≥0∞} :
    IsUniformAsymptoticEVariable P Θ₀ E ↔
      (∀ n : ℕ, Measurable (E n)) ∧
        Filter.limsup (fun n ↦ ⨆ θ ∈ Θ₀, ∫⁻ ω, E n ω ∂P θ) Filter.atTop ≤ 1 := by
  rw [isUniformAsymptoticEVariable_def]

lemma IsUniformAsymptoticEVariable.measurable {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : ℕ → Ω → ℝ≥0∞}
    (hE : IsUniformAsymptoticEVariable P Θ₀ E) (n : ℕ) : Measurable (E n) :=
  (isUniformAsymptoticEVariable_iff.mp hE).1 n

lemma IsUniformAsymptoticEVariable.limsup_iSup_le_one {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {E : ℕ → Ω → ℝ≥0∞}
    (hE : IsUniformAsymptoticEVariable P Θ₀ E) :
    Filter.limsup (fun n ↦ ⨆ θ ∈ Θ₀, ∫⁻ ω, E n ω ∂P θ) Filter.atTop ≤ 1 :=
  (isUniformAsymptoticEVariable_iff.mp hE).2

/-- A *growth-rate optimal (GRO)* e-variable `E*` for `Θ₀` against a point alternative `θ₁`
maximizes `E_{θ₁}[log E]` over all null e-variables `E` for `Θ₀`. -/
@[nolint defsWithUnderscore]
def IsGROEVariable {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ : Set Θ) (θ₁ : Θ) (Estar : Ω → ℝ≥0∞) : Prop :=
  IsNullEVariable P Θ₀ Estar ∧
    ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E →
      erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E ω)) ≤
        erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (Estar ω))

lemma isGROEVariable_def {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ : Set Θ) (θ₁ : Θ) (Estar : Ω → ℝ≥0∞) :
    IsGROEVariable P Θ₀ θ₁ Estar =
      (IsNullEVariable P Θ₀ Estar ∧
        ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E →
          erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E ω)) ≤
            erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (Estar ω))) := by
  unfold IsGROEVariable; rfl

lemma isGROEVariable_iff {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {θ₁ : Θ} {Estar : Ω → ℝ≥0∞} :
    IsGROEVariable P Θ₀ θ₁ Estar ↔
      IsNullEVariable P Θ₀ Estar ∧
        ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E →
          erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E ω)) ≤
            erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (Estar ω)) := by
  rw [isGROEVariable_def]

/-- A *growth-rate optimal in worst case (GROW)* e-variable `E*` for `Θ₀` against a composite
alternative `Θ₁` maximizes `inf_{θ₁ ∈ Θ₁} E_{θ₁}[log E]` over all null e-variables `E`. -/
@[nolint defsWithUnderscore]
def IsGROWEVariable {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ Θ₁ : Set Θ) (Estar : Ω → ℝ≥0∞) : Prop :=
  IsNullEVariable P Θ₀ Estar ∧
    ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E →
      (⨅ θ₁ ∈ Θ₁, erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E ω))) ≤
        ⨅ θ₁ ∈ Θ₁, erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (Estar ω))

lemma isGROWEVariable_def {Θ Ω : Type*} [MeasurableSpace Ω]
    (P : Θ → Measure Ω) (Θ₀ Θ₁ : Set Θ) (Estar : Ω → ℝ≥0∞) :
    IsGROWEVariable P Θ₀ Θ₁ Estar =
      (IsNullEVariable P Θ₀ Estar ∧
        ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E →
          (⨅ θ₁ ∈ Θ₁, erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E ω))) ≤
            ⨅ θ₁ ∈ Θ₁, erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (Estar ω))) := by
  unfold IsGROWEVariable; rfl

lemma isGROWEVariable_iff {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ Θ₁ : Set Θ} {Estar : Ω → ℝ≥0∞} :
    IsGROWEVariable P Θ₀ Θ₁ Estar ↔
      IsNullEVariable P Θ₀ Estar ∧
        ∀ E : Ω → ℝ≥0∞, IsNullEVariable P Θ₀ E →
          (⨅ θ₁ ∈ Θ₁, erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (E ω))) ≤
            ⨅ θ₁ ∈ Θ₁, erealExpectation (P θ₁) (fun ω ↦ extendLogUtility (Estar ω)) := by
  rw [isGROWEVariable_def]

end EStatistics

end Papers.arxiv_2512_16759
