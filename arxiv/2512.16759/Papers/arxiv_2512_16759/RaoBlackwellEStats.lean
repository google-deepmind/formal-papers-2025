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

public import Papers.arxiv_2512_16759.GeneralJensen
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Rao-Blackwell Theorems for E-Statistics

This module formalizes Section 2 and Appendix A of `arXiv:2512.16759v2`, establishing the general
Rao-Blackwell theory for e-variables, e-processes, compound e-variables, and asymptotic e-stats
arbitrary (possibly undominated) statistical models:

- **E-variables and concave utility improvement (`thm:rb-evals`, `main.tex:90-97, 105`)**:
  preservation of null validity (`isNullEVariable_universalCondExp_of_sigmaField`,
  `isNullEVariable_universalCondExp`) and expected concave utility improvement
  (`erealExpectation_extendConcaveUtility_le_universalCondExp_of_sigmaField`,
  `erealExpectation_extendConcaveUtility_le_universalCondExp`), together with automatic
  well-definedness for utilities bounded above or below.
- **Log-utility and effective null (`lem:log-utility-defined`, `thm:rb-log-util-general`)**:
  well-definedness of `E_θ[log E]` whenever `inf_{Q ∈ P_eff} KL(P_θ ‖ Q) < ∞`
  (`hasWellDefinedExpectation_extendLogUtility_of_klDiv_lt_top`,
  `hasWellDefinedExpectation_extendLogUtility_of_inf_klDiv_lt_top`), and the general
  log-ratio bound `E_θ[E / G] ≤ 1` and `E_θ[log(E / G)] ≤ 0` without integrability assumptions
  (`lintegral_eRatio_universalCondExp_le_one`, `erealExpectation_extendLogUtility_eRatio_le_zero`).
- **E-processes and locally dominated Neyman factorization (`thm:rb-eproc`)**: optional stopping
  commutation `stoppedExtendedValue_universalCondExp_ae_eq`, preservation of e-processes and
  stopped utility/log-ratio improvement (`isNullEProcess_universalCondExpFiltration`,
  `erealExpectation_extendConcaveUtility_stoppedExtendedValue_le`,
  `erealExpectation_extendLogUtility_eRatio_stoppedExtendedValue_le_zero`), and sufficiency from
  locally dominated Neyman factorization via Halmos-Savage countable mixtures
  (`isSufficientSigmaField_of_factorization`, `isSufficientFiltration_of_locallyDominated`).
- **Compound and asymptotic e-variables (`cor:compound`, `cor:asymptotic`)**: preservation and
  utility/log-ratio improvements for compound e-variables (`isCompoundEVariable_universalCondExp`,
  `erealExpectation_sum_extendConcaveUtility_le_compound`) and pointwise/uniform asymptotic
  e-variables (`isAsymptoticEVariable_universalCondExp`,
  `isUniformAsymptoticEVariable_universalCondExp`).

## Main declarations

- `Papers.arxiv_2512_16759.isNullEVariable_universalCondExp_of_sigmaField`,
`Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_le_universalCondExp_of_sigmaField`,
- `Papers.arxiv_2512_16759.isNullEVariable_universalCondExp`,
  `Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_le_universalCondExp`,
  `Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddAbove`,
  `Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddBelow`.
- `Papers.arxiv_2512_16759.hasWellDefinedExpectation_extendLogUtility_of_klDiv_lt_top`,
  `Papers.arxiv_2512_16759.hasWellDefinedExpectation_extendLogUtility_of_inf_klDiv_lt_top`,
  `Papers.arxiv_2512_16759.lintegral_eRatio_universalCondExp_le_one`,
  `Papers.arxiv_2512_16759.erealExpectation_extendLogUtility_eRatio_le_zero`.
- `Papers.arxiv_2512_16759.universalCondExpFiltration`,
  `Papers.arxiv_2512_16759.measurable_stoppedExtendedValue`,
  `Papers.arxiv_2512_16759.stoppedExtendedValue_universalCondExp_ae_eq`,
  `Papers.arxiv_2512_16759.isNullEProcess_universalCondExpFiltration`,
  `Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_stoppedExtendedValue_le`,
  `Papers.arxiv_2512_16759.erealExpectation_extendLogUtility_eRatio_stoppedExtendedValue_le_zero`,
  `Papers.arxiv_2512_16759.nonnegCondExp_withDensity`,
  `Papers.arxiv_2512_16759.isSufficientSigmaField_of_factorization`,
  `Papers.arxiv_2512_16759.statFiltration`,
  `Papers.arxiv_2512_16759.isSufficientFiltration_of_locallyDominated`.
- `Papers.arxiv_2512_16759.isCompoundEVariable_universalCondExp`,
  `Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_le_compound`,
  `Papers.arxiv_2512_16759.erealExpectation_sum_extendConcaveUtility_le_compound`,
  `Papers.arxiv_2512_16759.erealExpectation_extendLogUtility_eRatio_le_zero_compound`,
  `Papers.arxiv_2512_16759.isAsymptoticEVariable_universalCondExp`,
  `Papers.arxiv_2512_16759.isUniformAsymptoticEVariable_universalCondExp`,
  `Papers.arxiv_2512_16759.erealExpectation_extendConcaveUtility_le_asymptotic`,
  `Papers.arxiv_2512_16759.erealExpectation_extendLogUtility_eRatio_le_zero_asymptotic`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`), Section 2 (`main.tex:76-175`) and Appendix A
(`main.tex:256-333`).

## Formalization Notes

None.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

private lemma measurable_eRatio_pair {Ω : Type*} {mΩ : MeasurableSpace Ω} {E G : Ω → ℝ≥0∞}
    (hE : Measurable[mΩ] E) (hG : Measurable[mΩ] G) :
    Measurable[mΩ] (fun ω ↦ eRatio (E ω) (G ω)) := by
  rw [show (fun ω ↦ eRatio (E ω) (G ω)) =
      fun ω ↦ if E ω = ⊤ ∧ G ω = ⊤ then 1 else E ω / G ω from
    funext fun ω ↦ eRatio_def (E ω) (G ω)]
  exact Measurable.ite ((hE (measurableSet_singleton ⊤)).inter (hG (measurableSet_singleton ⊤)))
    measurable_const (hE.div hG)

/-! ### 1. Rao-Blackwell Theorem for E-Variables and Concave Utilities -/

section TheoremRBEVals

/-- Conditioning a null e-variable on a sufficient `σ`-field preserves null validity
(`main.tex:90-96`, `thm:rb-evals`). -/
theorem isNullEVariable_universalCondExp_of_sigmaField {Θ Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Θ → Measure Ω} {A Θ₀ : Set Θ}
    (hS : IsSufficientSigmaField P A m) (hΘ₀ : Θ₀ ⊆ A)
    (hfin : ∀ θ ∈ Θ₀, IsFiniteMeasure (P θ)) {E : Ω → ℝ≥0∞}
    (hE : IsNullEVariable P Θ₀ E) (hE_meas : Measurable[mΩ] E) :
    IsNullEVariable P Θ₀ (universalCondExp hS E hE_meas) := by
  rw [isNullEVariable_iff]
  intro θ hθ
  have : IsFiniteMeasure (P θ) := hfin θ hθ
  rw [isExtendedEVariable_iff]
  refine ⟨(measurable_universalCondExp hS hE_meas).mono hS.le le_rfl, ?_⟩
  have hae : universalCondExp hS E hE_meas =ᵐ[P θ] nonnegCondExp m (P θ) E :=
    ae_iff.mpr (universalCondExp_ae_eq hS hE_meas (hΘ₀ hθ))
  rw [lintegral_congr_ae hae, lintegral_nonnegCondExp hS.le hE_meas]
  exact (hE.isExtendedEVariable hθ).lintegral_le_one

/-- Rao-Blackwell concave utility improvement over a sufficient `σ`-field for any nonnegative
measurable random variable when both expectations are well-defined (`main.tex:90-97`,
`thm:rb-evals`). -/
theorem erealExpectation_extendConcaveUtility_le_universalCondExp_of_sigmaField
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    {A : Set Θ} (hS : IsSufficientSigmaField P A m) {θ : Θ} (hθ : θ ∈ A)
    [IsFiniteMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE_meas : Measurable[mΩ] E) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)))
    (hwell_cond : HasWellDefinedExpectation (P θ)
      (fun ω ↦ extendConcaveUtility f (universalCondExp hS E hE_meas ω))) :
    erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ≤
      erealExpectation (P θ)
        (fun ω ↦ extendConcaveUtility f (universalCondExp hS E hE_meas ω)) := by
  have hae : universalCondExp hS E hE_meas =ᵐ[P θ] nonnegCondExp m (P θ) E :=
    ae_iff.mpr (universalCondExp_ae_eq hS hE_meas hθ)
  have hce_eq : (fun ω ↦ extendConcaveUtility f (nonnegCondExp m (P θ) E ω)) =ᵐ[P θ]
      fun ω ↦ extendConcaveUtility f (universalCondExp hS E hE_meas ω) :=
    hae.symm.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hwell_ce : HasWellDefinedExpectation (P θ)
      (fun ω ↦ extendConcaveUtility f (nonnegCondExp m (P θ) E ω)) :=
    (hasWellDefinedExpectation_congr_ae hce_eq).mpr hwell_cond
  have hj := erealExpectation_extendConcaveUtility_le hS.le hE_meas hf hwell hwell_ce
  exact hj.trans_eq (erealExpectation_congr_ae hce_eq)

/-- Conditioning a null e-variable on a sufficient statistic preserves null validity
(`main.tex:90-96`, `thm:rb-evals`). -/
theorem isNullEVariable_universalCondExp {Θ Ω 𝒮 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {P : Θ → Measure Ω} {A Θ₀ : Set Θ} {S : Ω → 𝒮}
    (hS : IsSufficientStatistic P A S) (hΘ₀ : Θ₀ ⊆ A)
    (hfin : ∀ θ ∈ Θ₀, IsFiniteMeasure (P θ)) {E : Ω → ℝ≥0∞}
    (hE : IsNullEVariable P Θ₀ E) (hE_meas : Measurable E) :
    IsNullEVariable P Θ₀ (universalCondExp hS.sufficientSigmaField E hE_meas) :=
  isNullEVariable_universalCondExp_of_sigmaField hS.sufficientSigmaField hΘ₀ hfin hE hE_meas

/-- Rao-Blackwell concave utility improvement over a sufficient statistic for any nonnegative
measurable random variable when both expectations are well-defined (`main.tex:90-97`,
`thm:rb-evals`). -/
theorem erealExpectation_extendConcaveUtility_le_universalCondExp {Θ Ω 𝒮 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒮] {P : Θ → Measure Ω} {A : Set Θ}
    {S : Ω → 𝒮} (hS : IsSufficientStatistic P A S) {θ : Θ} (hθ : θ ∈ A)
    [IsFiniteMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE_meas : Measurable E) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)))
    (hwell_cond : HasWellDefinedExpectation (P θ)
      (fun ω ↦ extendConcaveUtility f
        (universalCondExp hS.sufficientSigmaField E hE_meas ω))) :
    erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ≤
      erealExpectation (P θ)
        (fun ω ↦ extendConcaveUtility f
          (universalCondExp hS.sufficientSigmaField E hE_meas ω)) :=
  erealExpectation_extendConcaveUtility_le_universalCondExp_of_sigmaField
    hS.sufficientSigmaField hθ hE_meas hf hwell hwell_cond

/-- When a concave utility `f` is bounded above on `(0, ∞)`, both expectations in `thm:rb-evals`
are automatically well-defined and the Rao-Blackwell utility inequality holds (`main.tex:105`). -/
theorem erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddAbove_of_sigmaField
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    {A : Set Θ} (hS : IsSufficientSigmaField P A m) {θ : Θ} (hθ : θ ∈ A)
    [IsFiniteMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE_meas : Measurable[mΩ] E) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f) {C : ℝ} (hC : ∀ x ∈ Ioi 0, f x ≤ C) :
    HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ∧
      HasWellDefinedExpectation (P θ)
        (fun ω ↦ extendConcaveUtility f (universalCondExp hS E hE_meas ω)) ∧
      erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ≤
        erealExpectation (P θ)
          (fun ω ↦ extendConcaveUtility f (universalCondExp hS E hE_meas ω)) := by
  have hw1 := hasWellDefinedExpectation_extendConcaveUtility_of_bddAbove (P := P θ) hf hC E
  have hw2 := hasWellDefinedExpectation_extendConcaveUtility_of_bddAbove (P := P θ) hf hC
    (universalCondExp hS E hE_meas)
  exact ⟨hw1, hw2,
    erealExpectation_extendConcaveUtility_le_universalCondExp_of_sigmaField
      hS hθ hE_meas hf hw1 hw2⟩

/-- Sufficient-statistic specialization of
`erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddAbove_of_sigmaField`
(`main.tex:105`). -/
theorem erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddAbove {Θ Ω 𝒮 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒮] {P : Θ → Measure Ω} {A : Set Θ}
    {S : Ω → 𝒮} (hS : IsSufficientStatistic P A S) {θ : Θ} (hθ : θ ∈ A)
    [IsFiniteMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE_meas : Measurable E) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f) {C : ℝ} (hC : ∀ x ∈ Ioi 0, f x ≤ C) :
    HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ∧
      HasWellDefinedExpectation (P θ)
        (fun ω ↦ extendConcaveUtility f
          (universalCondExp hS.sufficientSigmaField E hE_meas ω)) ∧
      erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ≤
        erealExpectation (P θ)
          (fun ω ↦ extendConcaveUtility f
            (universalCondExp hS.sufficientSigmaField E hE_meas ω)) :=
  erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddAbove_of_sigmaField
    hS.sufficientSigmaField hθ hE_meas hf hC

/-- When a concave utility `f` is bounded below on `(0, ∞)`, both expectations in `thm:rb-evals`
are automatically well-defined and the Rao-Blackwell utility inequality holds (`main.tex:105`). -/
theorem erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddBelow_of_sigmaField
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Θ → Measure Ω}
    {A : Set Θ} (hS : IsSufficientSigmaField P A m) {θ : Θ} (hθ : θ ∈ A)
    [IsFiniteMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE_meas : Measurable[mΩ] E) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f) {C : ℝ} (hC : ∀ x ∈ Ioi 0, C ≤ f x) :
    HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ∧
      HasWellDefinedExpectation (P θ)
        (fun ω ↦ extendConcaveUtility f (universalCondExp hS E hE_meas ω)) ∧
      erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ≤
        erealExpectation (P θ)
          (fun ω ↦ extendConcaveUtility f (universalCondExp hS E hE_meas ω)) := by
  have hw1 := hasWellDefinedExpectation_extendConcaveUtility_of_bddBelow (P := P θ) hf hC E
  have hw2 := hasWellDefinedExpectation_extendConcaveUtility_of_bddBelow (P := P θ) hf hC
    (universalCondExp hS E hE_meas)
  exact ⟨hw1, hw2,
    erealExpectation_extendConcaveUtility_le_universalCondExp_of_sigmaField
      hS hθ hE_meas hf hw1 hw2⟩

/-- Sufficient-statistic specialization of
`erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddBelow_of_sigmaField`
(`main.tex:105`). -/
theorem erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddBelow {Θ Ω 𝒮 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒮] {P : Θ → Measure Ω} {A : Set Θ}
    {S : Ω → 𝒮} (hS : IsSufficientStatistic P A S) {θ : Θ} (hθ : θ ∈ A)
    [IsFiniteMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE_meas : Measurable E) {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f) {C : ℝ} (hC : ∀ x ∈ Ioi 0, C ≤ f x) :
    HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ∧
      HasWellDefinedExpectation (P θ)
        (fun ω ↦ extendConcaveUtility f
          (universalCondExp hS.sufficientSigmaField E hE_meas ω)) ∧
      erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E ω)) ≤
        erealExpectation (P θ)
          (fun ω ↦ extendConcaveUtility f
            (universalCondExp hS.sufficientSigmaField E hE_meas ω)) :=
  erealExpectation_extendConcaveUtility_le_universalCondExp_of_bddBelow_of_sigmaField
    hS.sufficientSigmaField hθ hE_meas hf hC

end TheoremRBEVals

/-! ### 2. Log-Utility Well-Definedness and General `eRatio` Improvement -/

section LogUtility

private lemma lintegral_div_rnDeriv_le_one_of_ac {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hac : P ≪ Q) {E : Ω → ℝ≥0∞} (hE_meas : Measurable E) (hE_le : ∫⁻ ω, E ω ∂Q ≤ 1) :
    ∫⁻ ω, E ω / P.rnDeriv Q ω ∂P ≤ 1 := by
  have hd_meas : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
  calc
    ∫⁻ ω, E ω / P.rnDeriv Q ω ∂P
      = ∫⁻ ω, E ω / P.rnDeriv Q ω ∂(Q.withDensity (P.rnDeriv Q)) := by
          rw [Measure.withDensity_rnDeriv_eq P Q hac]
    _ = ∫⁻ ω, P.rnDeriv Q ω * (E ω / P.rnDeriv Q ω) ∂Q :=
          lintegral_withDensity_eq_lintegral_mul _ hd_meas (hE_meas.div hd_meas)
    _ ≤ ∫⁻ ω, E ω ∂Q := lintegral_mono_ae (by
          filter_upwards [Measure.rnDeriv_lt_top P Q] with ω hd_top
          by_cases hd0 : P.rnDeriv Q ω = 0
          · simp [hd0]
          · rw [ENNReal.mul_div_cancel hd0 hd_top.ne])
    _ ≤ 1 := hE_le

private lemma lintegral_posPart_log_lt_top_of_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hKL : klDiv P Q ≠ ⊤) {E : Ω → ℝ≥0∞} (hE_meas : Measurable E) (hE_le : ∫⁻ ω, E ω ∂Q ≤ 1) :
    ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤ := by
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp hKL
  have hd_meas : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
  have hd_pos : ∀ᵐ ω ∂P, 0 < P.rnDeriv Q ω := Measure.rnDeriv_pos hac
  have hd_top : ∀ᵐ ω ∂P, P.rnDeriv Q ω < ⊤ := hac (Measure.rnDeriv_lt_top P Q)
  have hE_top_P : ∀ᵐ ω ∂P, E ω < ⊤ :=
    hac (ae_lt_top hE_meas (hE_le.trans_lt ENNReal.one_lt_top).ne)
  have hZ_le : ∫⁻ ω, E ω / P.rnDeriv Q ω ∂P ≤ 1 :=
    lintegral_div_rnDeriv_le_one_of_ac hac hE_meas hE_le
  have hZ_top : ∀ᵐ ω ∂P, E ω / P.rnDeriv Q ω < ⊤ :=
    ae_lt_top (hE_meas.div hd_meas) (hZ_le.trans_lt ENNReal.one_lt_top).ne
  have hbound : ∀ᵐ ω ∂P, erealPosPart (extendLogUtility (E ω)) ≤
      E ω / P.rnDeriv Q ω + ENNReal.ofReal (llr P Q ω) := by
    filter_upwards [hE_top_P, hd_pos, hd_top, hZ_top] with ω hEt hd0 hdt hZt
    by_cases h1 : E ω ≤ 1
    · by_cases h0 : E ω = 0
      · rw [h0, extendLogUtility_zero, erealPosPart_bot]; exact zero_le
      · have hEp : 0 < (E ω).toReal := ENNReal.toReal_pos h0 hEt.ne
        have hlog : Real.log (E ω).toReal ≤ 0 :=
          Real.log_nonpos hEp.le (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1))
        conv_lhs =>
          rw [← ENNReal.ofReal_toReal hEt.ne, extendLogUtility_ofReal hEp, erealPosPart_coe]
        rw [ENNReal.ofReal_eq_zero.mpr hlog]
        exact zero_le
    · have hEp : 0 < (E ω).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans (lt_of_not_ge h1)).ne' hEt.ne
      have hdp : 0 < (P.rnDeriv Q ω).toReal := ENNReal.toReal_pos hd0.ne' hdt.ne
      have hlog : Real.log (E ω).toReal ≤ (E ω / P.rnDeriv Q ω).toReal + llr P Q ω := by
        have h' := Real.log_le_sub_one_of_pos (div_pos hEp hdp)
        rw [Real.log_div hEp.ne' hdp.ne', ← ENNReal.toReal_div] at h'
        change Real.log (E ω).toReal - llr P Q ω ≤ (E ω / P.rnDeriv Q ω).toReal - 1 at h'
        linarith
      calc
        erealPosPart (extendLogUtility (E ω))
          = ENNReal.ofReal (Real.log (E ω).toReal) := by
              conv_lhs =>
                rw [← ENNReal.ofReal_toReal hEt.ne, extendLogUtility_ofReal hEp, erealPosPart_coe]
        _ ≤ ENNReal.ofReal ((E ω / P.rnDeriv Q ω).toReal + llr P Q ω) :=
              ENNReal.ofReal_le_ofReal hlog
        _ ≤ ENNReal.ofReal (E ω / P.rnDeriv Q ω).toReal + ENNReal.ofReal (llr P Q ω) :=
              ENNReal.ofReal_add_le
        _ = E ω / P.rnDeriv Q ω + ENNReal.ofReal (llr P Q ω) := by
              rw [ENNReal.ofReal_toReal hZt.ne]
  have hllr_lt : ∫⁻ ω, ENNReal.ofReal (llr P Q ω) ∂P < ⊤ := by
    refine (lintegral_mono fun ω ↦ ?_).trans_lt hllr_int.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  calc
    ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P
      ≤ ∫⁻ ω, (E ω / P.rnDeriv Q ω + ENNReal.ofReal (llr P Q ω)) ∂P :=
          lintegral_mono_ae hbound
    _ = (∫⁻ ω, E ω / P.rnDeriv Q ω ∂P) + ∫⁻ ω, ENNReal.ofReal (llr P Q ω) ∂P :=
          lintegral_add_left (hE_meas.div hd_meas) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hZ_le.trans_lt ENNReal.one_lt_top, hllr_lt⟩

private lemma isFiniteMeasure_of_mem_effectiveNull {Θ Ω : Type*} [MeasurableSpace Ω]
    {P : Θ → Measure Ω} {Θ₀ : Set Θ} {Q : Measure Ω} (hQ : Q ∈ effectiveNull P Θ₀)
    (hprob : ∀ θ₀ ∈ Θ₀, IsProbabilityMeasure (P θ₀)) :
    IsFiniteMeasure Q := by
  have h1 : IsNullEVariable P Θ₀ (fun _ : Ω ↦ (1 : ℝ≥0∞)) :=
    isNullEVariable_iff.mpr fun θ₀ hθ₀ ↦ by
      have : IsProbabilityMeasure (P θ₀) := hprob θ₀ hθ₀
      exact isExtendedEVariable_iff.mpr ⟨measurable_const, by simp⟩
  have hQ1 : Q univ ≤ 1 := by
    simpa only [lintegral_one] using (mem_effectiveNull_iff.mp hQ) (fun _ ↦ 1) h1
  exact ⟨hQ1.trans_lt ENNReal.one_lt_top⟩

/-- If some `Q ∈ effectiveNull P Θ₀` satisfies `klDiv (P θ) Q < ⊤`, then every measurable null
e-variable `E` has well-defined log-utility expectation strictly below `⊤` under `P θ`
(`main.tex:137-140, 536-548`, `lem:log-utility-defined`). -/
theorem hasWellDefinedExpectation_extendLogUtility_of_klDiv_lt_top {Θ Ω : Type*}
    [MeasurableSpace Ω] {P : Θ → Measure Ω} {Θ₀ : Set Θ} {Q : Measure Ω}
    (hQ : Q ∈ effectiveNull P Θ₀) (hprob : ∀ θ₀ ∈ Θ₀, IsProbabilityMeasure (P θ₀))
    {θ : Θ} [IsProbabilityMeasure (P θ)] (hKL : klDiv (P θ) Q < ⊤)
    {E : Ω → ℝ≥0∞} (hE : IsNullEVariable P Θ₀ E) (hE_meas : Measurable E) :
    HasWellDefinedExpectation (P θ) (fun ω ↦ extendLogUtility (E ω)) ∧
      erealExpectation (P θ) (fun ω ↦ extendLogUtility (E ω)) < ⊤ := by
  have hQfin : IsFiniteMeasure Q := isFiniteMeasure_of_mem_effectiveNull hQ hprob
  have hpos : ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P θ < ⊤ :=
    lintegral_posPart_log_lt_top_of_klDiv hKL.ne hE_meas ((mem_effectiveNull_iff.mp hQ) E hE)
  refine ⟨hasWellDefinedExpectation_iff.mpr (.inl hpos), ?_⟩
  rw [erealExpectation_def]
  have hle : ((∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P θ : ℝ≥0∞) : EReal) -
      ((∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P θ : ℝ≥0∞) : EReal) ≤
      ((∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P θ : ℝ≥0∞) : EReal) := by
    simpa only [sub_zero] using EReal.sub_le_sub (le_rfl (a :=
      ((∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P θ : ℝ≥0∞) : EReal)))
      (EReal.coe_ennreal_nonneg _)
  exact hle.trans_lt (EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hpos)

/-- Effective-null log-utility well-definedness (`lem:log-utility-defined`, `main.tex:137-140`):
if `⨅ Q ∈ effectiveNull P Θ₀, klDiv (P θ) Q < ⊤`, then `E_θ[log E]` is well-defined and
strictly less than `⊤` for every null e-variable `E` for `Θ₀`. -/
theorem hasWellDefinedExpectation_extendLogUtility_of_inf_klDiv_lt_top {Θ Ω : Type*}
    [MeasurableSpace Ω] {P : Θ → Measure Ω} {Θ₀ : Set Θ}
    (hprob : ∀ θ₀ ∈ Θ₀, IsProbabilityMeasure (P θ₀)) {θ : Θ} [IsProbabilityMeasure (P θ)]
    (hinf : (⨅ Q ∈ effectiveNull P Θ₀, klDiv (P θ) Q) < ⊤)
    {E : Ω → ℝ≥0∞} (hE : IsNullEVariable P Θ₀ E) :
    HasWellDefinedExpectation (P θ) (fun ω ↦ extendLogUtility (E ω)) ∧
      erealExpectation (P θ) (fun ω ↦ extendLogUtility (E ω)) < ⊤ := by
  obtain ⟨Q, hQ_inf⟩ := iInf_lt_iff.mp hinf
  obtain ⟨hQ, hKL⟩ := iInf_lt_iff.mp hQ_inf
  have hQfin : IsFiniteMeasure Q := isFiniteMeasure_of_mem_effectiveNull hQ hprob
  have hΘ₀_ne : Θ₀.Nonempty := by
    by_contra hne
    have htop_null : IsNullEVariable P Θ₀ (fun _ : Ω ↦ (⊤ : ℝ≥0∞)) :=
      isNullEVariable_iff.mpr fun θ₀ hθ₀ ↦ absurd ⟨θ₀, hθ₀⟩ hne
    have hQtop : ∫⁻ _ : Ω, (⊤ : ℝ≥0∞) ∂Q ≤ 1 := (mem_effectiveNull_iff.mp hQ) _ htop_null
    have hQu : Q univ = 0 := by
      by_contra hnz
      rw [lintegral_const, ENNReal.top_mul hnz] at hQtop
      exact (lt_irrefl (⊤ : ℝ≥0∞)) (hQtop.trans_lt ENNReal.one_lt_top)
    have hac : P θ ≪ Q := (klDiv_ne_top_iff.mp hKL.ne).1
    exact one_ne_zero (measure_univ.symm.trans (hac hQu))
  obtain ⟨θ₀, hθ₀⟩ := hΘ₀_ne
  exact hasWellDefinedExpectation_extendLogUtility_of_klDiv_lt_top hQ hprob hKL hE
    (hE.isExtendedEVariable hθ₀).measurable

/-- For any sufficient `σ`-field `m` and measurable `E : Ω → [0, ∞]`, `E_θ[E / G] ≤ 1` for every
`θ ∈ A` (`main.tex:163-165, 569`, `thm:rb-log-util-general`). -/
theorem lintegral_eRatio_universalCondExp_le_one_of_sigmaField {Θ Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Θ → Measure Ω} {A : Set Θ}
    (hS : IsSufficientSigmaField P A m) {θ : Θ} (hθ : θ ∈ A)
    [IsProbabilityMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE : Measurable[mΩ] E) :
    ∫⁻ ω, eRatio (E ω) (universalCondExp hS E hE ω) ∂P θ ≤ 1 :=
  (lintegral_eRatio_le_one_of_ae_nonnegCondExp hS.le hE (measurable_universalCondExp hS hE)
    (ae_iff.mpr (universalCondExp_ae_eq hS hE hθ))).2

/-- Sufficient-statistic specialization of `lintegral_eRatio_universalCondExp_le_one_of_sigmaField`
(`main.tex:163-165, 569`, `thm:rb-log-util-general`). -/
theorem lintegral_eRatio_universalCondExp_le_one {Θ Ω 𝒮 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒮] {P : Θ → Measure Ω} {A : Set Θ} {S : Ω → 𝒮}
    (hS : IsSufficientStatistic P A S) {θ : Θ} (hθ : θ ∈ A)
    [IsProbabilityMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE : Measurable E) :
    ∫⁻ ω, eRatio (E ω) (universalCondExp hS.sufficientSigmaField E hE ω) ∂P θ ≤ 1 :=
  lintegral_eRatio_universalCondExp_le_one_of_sigmaField hS.sufficientSigmaField hθ hE

/-- General log-utility Rao-Blackwell improvement over a sufficient `σ`-field:
`E_θ[log(E / G)]` is well-defined and `≤ 0` for every `θ ∈ A` (`main.tex:163-165, 549-570`,
`thm:rb-log-util-general`). -/
theorem erealExpectation_extendLogUtility_eRatio_le_zero_of_sigmaField {Θ Ω : Type*}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Θ → Measure Ω} {A : Set Θ}
    (hS : IsSufficientSigmaField P A m) {θ : Θ} (hθ : θ ∈ A)
    [IsProbabilityMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE : Measurable[mΩ] E) :
    HasWellDefinedExpectation (P θ)
        (fun ω ↦ extendLogUtility (eRatio (E ω) (universalCondExp hS E hE ω))) ∧
      erealExpectation (P θ)
        (fun ω ↦ extendLogUtility (eRatio (E ω) (universalCondExp hS E hE ω))) ≤ 0 :=
  erealExpectation_extendLogUtility_le_zero
    (measurable_eRatio_pair hE ((measurable_universalCondExp hS hE).mono hS.le le_rfl))
    (lintegral_eRatio_universalCondExp_le_one_of_sigmaField hS hθ hE)

/-- General log-utility Rao-Blackwell improvement (`thm:rb-log-util-general`,
`main.tex:163-165, 549-570`): for any sufficient statistic `S` for `A` and any measurable
`E : Ω → [0, ∞]`, `E_θ[log(E / G)]` is well-defined and `≤ 0` for every `θ ∈ A`. -/
theorem erealExpectation_extendLogUtility_eRatio_le_zero {Θ Ω 𝒮 : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒮] {P : Θ → Measure Ω} {A : Set Θ}
    {S : Ω → 𝒮} (hS : IsSufficientStatistic P A S) {θ : Θ} (hθ : θ ∈ A)
    [IsProbabilityMeasure (P θ)] {E : Ω → ℝ≥0∞} (hE : Measurable E) :
    HasWellDefinedExpectation (P θ)
        (fun ω ↦ extendLogUtility
          (eRatio (E ω) (universalCondExp hS.sufficientSigmaField E hE ω))) ∧
      erealExpectation (P θ)
        (fun ω ↦ extendLogUtility
          (eRatio (E ω) (universalCondExp hS.sufficientSigmaField E hE ω))) ≤ 0 :=
  erealExpectation_extendLogUtility_eRatio_le_zero_of_sigmaField hS.sufficientSigmaField hθ hE

end LogUtility

/-! ### 3. Extension to E-Processes and Locally Dominated Factorization -/

section EProcesses

/-- Coordinatewise universal conditional expectation `G_t = E_A[E_t | 𝒮_t]` of an `ℱ`-adapted
process `E` with respect to a sufficient filtration `𝒮` (`main.tex:303-306`). -/
@[nolint defsWithUnderscore]
noncomputable def universalCondExpFiltration {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) (E : ℕ → Ω → ℝ≥0∞)
    (hE : ∀ t : ℕ, Measurable[ℱ t] (E t)) (t : ℕ) : Ω → ℝ≥0∞ :=
  universalCondExp (hS.sufficientSigmaField t) (E t) (hE t)

lemma universalCondExpFiltration_def {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) (E : ℕ → Ω → ℝ≥0∞)
    (hE : ∀ t : ℕ, Measurable[ℱ t] (E t)) :
    universalCondExpFiltration hS E hE =
      fun t ↦ universalCondExp (hS.sufficientSigmaField t) (E t) (hE t) := by
  unfold universalCondExpFiltration; rfl

@[simp]
lemma universalCondExpFiltration_apply {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) (E : ℕ → Ω → ℝ≥0∞)
    (hE : ∀ t : ℕ, Measurable[ℱ t] (E t)) (t : ℕ) :
    universalCondExpFiltration hS E hE t =
      universalCondExp (hS.sufficientSigmaField t) (E t) (hE t) := by
  unfold universalCondExpFiltration; rfl

lemma measurable_universalCondExpFiltration {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) (E : ℕ → Ω → ℝ≥0∞)
    (hE : ∀ t : ℕ, Measurable[ℱ t] (E t)) (t : ℕ) :
    Measurable[𝒮 t] (universalCondExpFiltration hS E hE t) := by
  rw [universalCondExpFiltration_apply]
  exact measurable_universalCondExp (hS.sufficientSigmaField t) (hE t)

/-- If `(E_t)` is `ℱ`-adapted and `τ` is an `ℱ`-stopping time, then the stopped value
`stoppedExtendedValue E τ` is `hτ.measurableSpace`-measurable. -/
theorem measurable_stoppedExtendedValue {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {E : ℕ → Ω → ℝ≥0∞} (hE : ∀ t : ℕ, Measurable[ℱ t] (E t)) :
    Measurable[hτ.measurableSpace] (stoppedExtendedValue E τ) := by
  intro s hs
  have hne_top_eq : {ω | τ ω ≠ ⊤} = ⋃ t : ℕ, {ω | τ ω = (t : WithTop ℕ)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    cases τ ω with
    | top => simp
    | coe t => exact ⟨fun _ ↦ ⟨t, rfl⟩, fun _ ↦ WithTop.coe_ne_top⟩
  have htop_meas : MeasurableSet[hτ.measurableSpace] {ω | τ ω = ⊤} := by
    have hcomp : {ω | τ ω = ⊤} = (⋃ t : ℕ, {ω | τ ω = (t : WithTop ℕ)})ᶜ := by
      rw [← hne_top_eq]; ext ω; simp
    rw [hcomp]
    exact (MeasurableSet.iUnion fun t ↦ hτ.measurableSet_eq' t).compl
  have hpre_eq : stoppedExtendedValue E τ ⁻¹' s =
      ((stoppedExtendedValue E τ ⁻¹' s) ∩ {ω | τ ω = ⊤}) ∪
        ⋃ t : ℕ, (E t ⁻¹' s) ∩ {ω | τ ω = (t : WithTop ℕ)} := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_iUnion]
    by_cases htop : τ ω = ⊤
    · constructor
      · intro h; left; exact ⟨h, htop⟩
      · rintro (⟨h, _⟩ | ⟨t, _, ht⟩)
        · exact h
        · exact absurd (ht.symm.trans htop) WithTop.coe_ne_top
    · constructor
      · intro h; right
        cases hτω : τ ω with
        | top => exact absurd hτω htop
        | coe t =>
          refine ⟨t, ?_, rfl⟩
          have hce : (τ ω).untop htop = t := WithTop.coe_injective (by simp [hτω])
          have hval : stoppedExtendedValue E τ ω = E t ω := by
            rw [stoppedExtendedValue_of_ne_top htop, hce]
          exact hval ▸ h
      · rintro (⟨_, h'⟩ | ⟨t, ht_mem, ht⟩)
        · exact absurd h' htop
        · have hce : (τ ω).untop htop = t :=
            WithTop.coe_injective (by simpa [WithTop.coe_untop] using ht)
          rwa [stoppedExtendedValue_of_ne_top htop, hce]
  rw [hpre_eq]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun t ↦ ?_)
  · by_cases h0 : (0 : ℝ≥0∞) ∈ s
    · have heq : (stoppedExtendedValue E τ ⁻¹' s) ∩ {ω | τ ω = ⊤} = {ω | τ ω = ⊤} := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_right_iff_imp]
        intro hω; rwa [stoppedExtendedValue_of_eq_top hω]
      rw [heq]; exact htop_meas
    · have heq : (stoppedExtendedValue E τ ⁻¹' s) ∩ {ω | τ ω = ⊤} = ∅ := by
        ext ω; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        intro hω hs'; rw [stoppedExtendedValue_of_eq_top hs'] at hω; exact h0 hω
      rw [heq]; exact @MeasurableSet.empty Ω hτ.measurableSpace
  · exact (hτ.measurableSet_inter_eq_iff (E t ⁻¹' s) t).mpr
      ((hE t hs).inter (hτ.measurableSet_eq t))

/-- Optional-stopping commutation with universal conditional expectations for a sufficient
filtration (`main.tex:309-312`): `G_τ = E_θ[E_τ | 𝒮_τ]` `P_θ`-a.s. for every `𝒮`-stopping
time `τ` and `θ ∈ A`. -/
theorem stoppedExtendedValue_universalCondExp_ae_eq {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) {E : ℕ → Ω → ℝ≥0∞}
    (hE : ∀ t : ℕ, Measurable[ℱ t] (E t)) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒮 τ)
    {θ : Θ} (hθ : θ ∈ A) [IsFiniteMeasure (P θ)] :
    stoppedExtendedValue (universalCondExpFiltration hS E hE) τ =ᵐ[P θ]
      nonnegCondExp hτ.measurableSpace (P θ) (stoppedExtendedValue E τ) := by
  let G := universalCondExpFiltration hS E hE
  have hG_meas : ∀ t : ℕ, Measurable[𝒮 t] (G t) := measurable_universalCondExpFiltration hS E hE
  have hτ_F : IsStoppingTime ℱ τ := fun t ↦ hS.le t _ (hτ t)
  have hGτ_meas : Measurable[hτ.measurableSpace] (stoppedExtendedValue G τ) :=
    measurable_stoppedExtendedValue hτ hG_meas
  have hEτ_meas : Measurable[mΩ] (stoppedExtendedValue E τ) :=
    (measurable_stoppedExtendedValue hτ_F hE).mono hτ_F.measurableSpace_le le_rfl
  refine nonnegCondExp_ae_eq_of_lintegral_eq hτ.measurableSpace_le hGτ_meas
    (measurable_nonnegCondExp hτ.measurableSpace (P θ) (stoppedExtendedValue E τ)) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hτ.measurableSpace_le hEτ_meas hs]
  let st : ℕ → Set Ω := fun t ↦ s ∩ {ω | τ ω = (t : WithTop ℕ)}
  have hst_S : ∀ t : ℕ, MeasurableSet[𝒮 t] (st t) := fun t ↦
    (hτ.measurableSet_inter_eq_iff s t).mp (hs.inter (hτ.measurableSet_eq' t))
  have hst_mΩ : ∀ t : ℕ, MeasurableSet[mΩ] (st t) := fun t ↦ ℱ.le t _ (hS.le t _ (hst_S t))
  have hdisj : Pairwise (Disjoint on st) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω ⟨_, hi⟩ ⟨_, hj⟩ ↦
      hij (WithTop.coe_injective (hi.symm.trans hj))
  have htop_mΩ : MeasurableSet[mΩ] (s ∩ {ω | τ ω = ⊤}) :=
    (hτ.measurableSpace_le s hs).inter (hτ_F.measurableSet_eq_top)
  have hs_eq : s = (s ∩ {ω | τ ω = ⊤}) ∪ ⋃ t : ℕ, st t := by
    ext ω
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion, st]
    cases hτω : τ ω with
    | top => simp
    | coe t => exact ⟨fun h ↦ .inr ⟨t, h, rfl⟩, by rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> exact h⟩
  have hdisj_top : Disjoint (s ∩ {ω | τ ω = ⊤}) (⋃ t : ℕ, st t) :=
    Set.disjoint_left.mpr fun ω ⟨_, htop⟩ hmem ↦ by
      obtain ⟨t, _, ht⟩ := mem_iUnion.mp hmem
      exact absurd (ht.symm.trans htop) WithTop.coe_ne_top
  have hset_int : ∀ (Z : ℕ → Ω → ℝ≥0∞),
      ∫⁻ ω in s, stoppedExtendedValue Z τ ω ∂P θ = ∑' t : ℕ, ∫⁻ ω in st t, Z t ω ∂P θ := by
    intro Z
    have h0_top : ∫⁻ ω in s ∩ {ω | τ ω = ⊤}, stoppedExtendedValue Z τ ω ∂P θ = 0 :=
      setLIntegral_eq_zero htop_mΩ fun ω hω ↦ stoppedExtendedValue_of_eq_top hω.2
    conv_lhs => rw [hs_eq, lintegral_union (MeasurableSet.iUnion hst_mΩ) hdisj_top, h0_top,
      zero_add, lintegral_iUnion hst_mΩ hdisj]
    refine tsum_congr fun t ↦ setLIntegral_congr_fun (hst_mΩ t) fun ω hω ↦ ?_
    have hne : τ ω ≠ ⊤ := by rw [hω.2]; exact WithTop.coe_ne_top
    rw [stoppedExtendedValue_of_ne_top hne, show (τ ω).untop hne = t from
      WithTop.coe_injective (by simpa [WithTop.coe_untop] using hω.2)]
  rw [hset_int G, hset_int E]
  refine tsum_congr fun t ↦ ?_
  have hGt_Ft : Measurable[ℱ t] (G t) := (hG_meas t).mono (hS.le t) le_rfl
  have hst_Ft : MeasurableSet[ℱ t] (st t) := hS.le t _ (hst_S t)
  have hae_t : G t =ᵐ[(P θ).trim (ℱ.le t)]
      nonnegCondExp (𝒮 t) ((P θ).trim (ℱ.le t)) (E t) :=
    ae_iff.mpr (universalCondExp_ae_eq (hS.sufficientSigmaField t) (hE t) hθ)
  rw [← setLIntegral_trim (ℱ.le t) hGt_Ft hst_Ft,
    setLIntegral_congr_fun_ae hst_Ft (hae_t.mono fun ω hω _ ↦ hω),
    setLIntegral_nonnegCondExp (hS.le t) (hE t) (hst_S t),
    setLIntegral_trim (ℱ.le t) (hE t) hst_Ft]

/-- Conditioning an `ℱ`-adapted null e-process on a sufficient sub-filtration `𝒮` yields an
`𝒮`-adapted null e-process (`cor:sup-rb-e-proc`, `main.tex:304-313`). -/
theorem isNullEProcess_universalCondExpFiltration {Θ Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} {A Θ₀ : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) (hΘ₀ : Θ₀ ⊆ A)
    (hfin : ∀ θ ∈ Θ₀, IsFiniteMeasure (P θ)) {E : ℕ → Ω → ℝ≥0∞}
    (hE_meas : ∀ t : ℕ, Measurable[ℱ t] (E t)) (hE : IsNullEProcess P Θ₀ E ℱ) :
    IsNullEProcess P Θ₀ (universalCondExpFiltration hS E hE_meas) 𝒮 := by
  rw [isNullEProcess_iff]
  intro θ hθ
  have : IsFiniteMeasure (P θ) := hfin θ hθ
  let G := universalCondExpFiltration hS E hE_meas
  rw [isExtendedEProcess_iff]
  refine ⟨measurable_universalCondExpFiltration hS E hE_meas, fun τ hτ ↦ ?_⟩
  have hτ_F : IsStoppingTime ℱ τ := fun t ↦ hS.le t _ (hτ t)
  have hGτ_meas : Measurable (stoppedExtendedValue G τ) :=
    (measurable_stoppedExtendedValue hτ (measurable_universalCondExpFiltration hS E hE_meas)).mono
      hτ.measurableSpace_le le_rfl
  have hEτ_meas : Measurable (stoppedExtendedValue E τ) :=
    (measurable_stoppedExtendedValue hτ_F hE_meas).mono hτ_F.measurableSpace_le le_rfl
  rw [isExtendedEVariable_iff]
  refine ⟨hGτ_meas, ?_⟩
  rw [lintegral_congr_ae (stoppedExtendedValue_universalCondExp_ae_eq hS hE_meas hτ (hΘ₀ hθ)),
    lintegral_nonnegCondExp hτ.measurableSpace_le hEτ_meas]
  exact ((hE.isExtendedEProcess hθ).isExtendedEVariable hτ_F).lintegral_le_one

/-- Stopped concave utility improvement `E_θ[f(E_τ)] ≤ E_θ[f(G_τ)]` for every `𝒮`-stopping time
`τ` and `θ ∈ A` when both expectations are well-defined
(`cor:sup-rb-e-proc`, `main.tex:306, 314-317`). -/
theorem erealExpectation_extendConcaveUtility_stoppedExtendedValue_le {Θ Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Θ → Measure Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) {E : ℕ → Ω → ℝ≥0∞}
    (hE : ∀ t : ℕ, Measurable[ℱ t] (E t)) {θ : Θ} (hθ : θ ∈ A) [IsFiniteMeasure (P θ)]
    {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝒮 τ)
    (hwell : HasWellDefinedExpectation (P θ)
      (fun ω ↦ extendConcaveUtility f (stoppedExtendedValue E τ ω)))
    (hwell_cond : HasWellDefinedExpectation (P θ)
      (fun ω ↦ extendConcaveUtility f
        (stoppedExtendedValue (universalCondExpFiltration hS E hE) τ ω))) :
    erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (stoppedExtendedValue E τ ω)) ≤
      erealExpectation (P θ) (fun ω ↦
        extendConcaveUtility f
          (stoppedExtendedValue (universalCondExpFiltration hS E hE) τ ω)) := by
  have hτ_F : IsStoppingTime ℱ τ := fun t ↦ hS.le t _ (hτ t)
  have hEτ_meas : Measurable (stoppedExtendedValue E τ) :=
    (measurable_stoppedExtendedValue hτ_F hE).mono hτ_F.measurableSpace_le le_rfl
  have hae := stoppedExtendedValue_universalCondExp_ae_eq hS hE hτ hθ
  have hce_eq : (fun ω ↦ extendConcaveUtility f
      (nonnegCondExp hτ.measurableSpace (P θ) (stoppedExtendedValue E τ) ω)) =ᵐ[P θ]
      fun ω ↦ extendConcaveUtility f
        (stoppedExtendedValue (universalCondExpFiltration hS E hE) τ ω) :=
    hae.symm.mono fun ω hω ↦ by dsimp only; rw [hω]
  have hwell_ce : HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f
      (nonnegCondExp hτ.measurableSpace (P θ) (stoppedExtendedValue E τ) ω)) :=
    (hasWellDefinedExpectation_congr_ae hce_eq).mpr hwell_cond
  have hj := erealExpectation_extendConcaveUtility_le
    hτ.measurableSpace_le hEτ_meas hf hwell hwell_ce
  exact hj.trans_eq (erealExpectation_congr_ae hce_eq)

/-- Stopped log-ratio bound for e-processes (`cor:sup-rb-e-proc`, `main.tex:306, 318`):
`E_θ[log(E_τ / G_τ)]` is well-defined and `≤ 0` for every `𝒮`-stopping time `τ` and `θ ∈ A`. -/
theorem erealExpectation_extendLogUtility_eRatio_stoppedExtendedValue_le_zero {Θ Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Θ → Measure Ω} {A : Set Θ} {ℱ 𝒮 : Filtration ℕ mΩ}
    (hS : IsSufficientFiltration P A ℱ 𝒮) {E : ℕ → Ω → ℝ≥0∞}
    (hE : ∀ t : ℕ, Measurable[ℱ t] (E t)) {θ : Θ} (hθ : θ ∈ A) [IsProbabilityMeasure (P θ)]
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒮 τ) :
    HasWellDefinedExpectation (P θ) (fun ω ↦ extendLogUtility
      (eRatio (stoppedExtendedValue E τ ω)
        (stoppedExtendedValue (universalCondExpFiltration hS E hE) τ ω))) ∧
    erealExpectation (P θ) (fun ω ↦ extendLogUtility
      (eRatio (stoppedExtendedValue E τ ω)
        (stoppedExtendedValue (universalCondExpFiltration hS E hE) τ ω))) ≤ 0 := by
  let G := universalCondExpFiltration hS E hE
  have hτ_F : IsStoppingTime ℱ τ := fun t ↦ hS.le t _ (hτ t)
  have hEτ_meas : Measurable (stoppedExtendedValue E τ) :=
    (measurable_stoppedExtendedValue hτ_F hE).mono hτ_F.measurableSpace_le le_rfl
  have hGτ_meas : Measurable[hτ.measurableSpace] (stoppedExtendedValue G τ) :=
    measurable_stoppedExtendedValue hτ (measurable_universalCondExpFiltration hS E hE)
  have hRatio : ∫⁻ ω, eRatio (stoppedExtendedValue E τ ω) (stoppedExtendedValue G τ ω) ∂P θ ≤ 1 :=
    (lintegral_eRatio_le_one_of_ae_nonnegCondExp hτ.measurableSpace_le hEτ_meas hGτ_meas
      (stoppedExtendedValue_universalCondExp_ae_eq hS hE hτ hθ)).2
  exact erealExpectation_extendLogUtility_le_zero
    (measurable_eRatio_pair hEτ_meas (hGτ_meas.mono hτ.measurableSpace_le le_rfl)) hRatio

/-- Invariance of `nonnegCondExp` under an `m`-measurable density change `P₀.withDensity ρ` for
any sub-`σ`-field `m ≤ mΩ`. -/
lemma nonnegCondExp_withDensity {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P₀ : Measure[mΩ] Ω} [IsFiniteMeasure P₀]
    {ρ : Ω → ℝ≥0∞} (hρ : Measurable[m] ρ) [IsFiniteMeasure (P₀.withDensity ρ)]
    {X : Ω → ℝ≥0∞} (hX : Measurable[mΩ] X) :
    nonnegCondExp m P₀ X =ᵐ[P₀.withDensity ρ] nonnegCondExp m (P₀.withDensity ρ) X := by
  refine nonnegCondExp_ae_eq_of_lintegral_eq hm (measurable_nonnegCondExp m P₀ X)
    (measurable_nonnegCondExp m (P₀.withDensity ρ) X) fun s hs ↦ ?_
  rw [setLIntegral_nonnegCondExp hm hX hs]
  have hconv : ∀ {u : Ω → ℝ≥0∞}, Measurable[mΩ] u →
      ∫⁻ ω in s, u ω ∂(P₀.withDensity ρ) = ∫⁻ ω, s.indicator ρ ω * u ω ∂P₀ := by
    intro u hu
    rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (hρ.mono hm le_rfl) hu (hm s hs),
      ← lintegral_indicator (hm s hs)]
    exact lintegral_congr fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω]
  rw [hconv ((measurable_nonnegCondExp m P₀ X).mono hm le_rfl), hconv hX]
  exact lintegral_mul_eq_of_setLIntegral_eq hm hX
    ((measurable_nonnegCondExp m P₀ X).mono hm le_rfl)
    (hρ.indicator hs) fun t ht ↦ setLIntegral_nonnegCondExp hm hX ht

private lemma halmosSavage_countable_mixture {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} (hA : A.Nonempty)
    {ν : Measure[mΩ] Ω} [SigmaFinite ν] (hprob : ∀ θ ∈ A, IsProbabilityMeasure (P θ))
    (hac_ν : ∀ θ ∈ A, P θ ≪ ν) :
    ∃ u : ℕ → A,
      ∀ θ ∈ A, P θ ≪ Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • P (u n).1 := by
  let B : ℕ → Set Ω := spanningSets ν
  let c : ℕ → ℝ≥0∞ := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1) / (1 + ν (B k))
  let μ₀ : Measure[mΩ] Ω := Measure.sum fun k : ℕ ↦ c k • ν.restrict (B k)
  have hc_pos : ∀ k : ℕ, 0 < c k := fun k ↦ by
    have hlt : 1 + ν (B k) < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,
      measure_spanningSets_lt_top ν k⟩
    exact ENNReal.div_pos (pow_ne_zero _ (by simp)) hlt.ne
  have hμ₀_fin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    have hsum : μ₀ univ = ∑' k : ℕ, c k * ν (B k) := by
      rw [Measure.sum_apply _ MeasurableSet.univ]
      refine tsum_congr fun k ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    have hle : ∑' k : ℕ, c k * ν (B k) ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      refine tsum_le_tsum fun k ↦ ?_
      calc
        c k * ν (B k) = (2⁻¹ : ℝ≥0∞) ^ (k + 1) * (ν (B k) / (1 + ν (B k))) := by
            dsimp only [c]
            rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm _ (ν (B k))]
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) * 1 := by
            gcongr
            exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_add_self)
        _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := mul_one _
    have hgeom : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1)) = 1 := by
      rw [ENNReal.tsum_geometric_add_one]
      have : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)]
      rw [this, ENNReal.mul_inv_cancel (by simp) (by simp)]
    exact hsum.symm ▸ (hle.trans_eq hgeom).trans_lt ENNReal.one_lt_top
  have hνμ₀ : ν ≪ μ₀ := by
    intro s hs_null
    obtain ⟨t, hst, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hs_null
    rw [Measure.sum_apply _ ht_meas] at ht_null
    have htk : ∀ k : ℕ, ν (t ∩ B k) = 0 := fun k ↦ by
      have hk0 : c k * ν (t ∩ B k) = 0 := by
        simpa [smul_apply, smul_eq_mul, Measure.restrict_apply ht_meas] using
          tsum_eq_zero_iff.mp ht_null k
      exact (mul_eq_zero.mp hk0).resolve_left (hc_pos k).ne'
    have ht0 : ν t = 0 := by
      have hcov : t = ⋃ k : ℕ, t ∩ B k := by
        rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
      rw [hcov]
      exact measure_iUnion_null htk
    exact measure_mono_null hst ht0
  have hPμ₀ : ∀ θ ∈ A, P θ ≪ μ₀ := fun θ hθ ↦ (hac_ν θ hθ).trans hνμ₀
  let Eset : Θ → Set Ω := fun θ ↦ {ω | 0 < (P θ).rnDeriv μ₀ ω}
  have hEset_meas : ∀ θ : Θ, MeasurableSet[mΩ] (Eset θ) := fun θ ↦
    (Measure.measurable_rnDeriv (P θ) μ₀) measurableSet_Ioi
  let Su : (ℕ → A) → Set Ω := fun u ↦ ⋃ n : ℕ, Eset (u n).1
  let M : ℝ≥0∞ := ⨆ u : ℕ → A, μ₀ (Su u)
  have hM_lt : M < ⊤ :=
    (iSup_le fun _ ↦ measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top μ₀ univ)
  obtain ⟨u, huM⟩ : ∃ u : ℕ → A, μ₀ (Su u) = M := by
    by_cases hM0 : M = 0
    · obtain ⟨θ₀, hθ₀⟩ := hA
      refine ⟨fun _ ↦ ⟨θ₀, hθ₀⟩, le_antisymm (le_iSup (fun v ↦ μ₀ (Su v)) _) ?_⟩
      rw [hM0]; exact zero_le
    · have hM_pos : 0 < M.toReal := ENNReal.toReal_pos hM0 hM_lt.ne
      have hex : ∀ k : ℕ, ∃ v : ℕ → A,
          ENNReal.ofReal (M.toReal - 1 / ((k : ℝ) + 1)) < μ₀ (Su v) := fun k ↦ by
        refine lt_iSup_iff.mp ?_
        have hlt_r : M.toReal - 1 / ((k : ℝ) + 1) < M.toReal := by
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        calc
          ENNReal.ofReal (M.toReal - 1 / ((k : ℝ) + 1)) < ENNReal.ofReal M.toReal := by
              by_cases hnonneg : 0 ≤ M.toReal - 1 / ((k : ℝ) + 1)
              · exact (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr hlt_r
              · rw [ENNReal.ofReal_eq_zero.mpr (not_le.mp hnonneg).le]
                exact ENNReal.ofReal_pos.mpr hM_pos
          _ = M := ENNReal.ofReal_toReal hM_lt.ne
      let uk : ℕ → ℕ → A := fun k ↦ Classical.choose (hex k)
      let u : ℕ → A := fun m ↦ uk m.unpair.1 m.unpair.2
      refine ⟨u, le_antisymm (le_iSup (fun v ↦ μ₀ (Su v)) u) ?_⟩
      have hsub : ∀ k : ℕ, Su (uk k) ⊆ Su u := fun k ω hω ↦ by
        obtain ⟨n, hn⟩ := mem_iUnion.mp hω
        refine mem_iUnion.mpr ⟨Nat.pair k n, ?_⟩
        simpa [u, Nat.unpair_pair] using hn
      have hbound : ∀ k : ℕ, ENNReal.ofReal (M.toReal - 1 / ((k : ℝ) + 1)) ≤ μ₀ (Su u) :=
        fun k ↦ (Classical.choose_spec (hex k)).le.trans (measure_mono (hsub k))
      have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (M.toReal - 1 / ((k : ℝ) + 1)))
          atTop (𝓝 M) := by
        have h1 : Tendsto (fun k : ℕ ↦ M.toReal - 1 / ((k : ℝ) + 1)) atTop (𝓝 M.toReal) := by
          simpa only [sub_zero] using
            (tendsto_const_nhds (x := M.toReal)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [ENNReal.ofReal_toReal hM_lt.ne, Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (Eventually.of_forall hbound)
  refine ⟨u, fun θ hθ ↦ ?_⟩
  let P₀ : Measure[mΩ] Ω := Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • P (u n).1
  intro s hs_null
  obtain ⟨t, hst, ht_meas, ht_null⟩ := exists_measurable_superset_of_null hs_null
  rw [Measure.sum_apply _ ht_meas] at ht_null
  have hP_null : ∀ n : ℕ, P (u n).1 t = 0 := fun n ↦ by
    have hn0 : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * P (u n).1 t = 0 := by
      simpa [smul_apply, smul_eq_mul] using tsum_eq_zero_iff.mp ht_null n
    exact (mul_eq_zero.mp hn0).resolve_left (pow_ne_zero _ (by simp))
  have hμ₀_inter : ∀ n : ℕ, μ₀ (t ∩ Eset (u n).1) = 0 := fun n ↦ by
    have : IsProbabilityMeasure (P (u n).1) := hprob _ (u n).2
    have hlin : ∫⁻ ω in t, (P (u n).1).rnDeriv μ₀ ω ∂μ₀ = 0 := by
      rw [← withDensity_apply _ ht_meas,
        Measure.withDensity_rnDeriv_eq (P (u n).1) μ₀ (hPμ₀ _ (u n).2)]
      exact hP_null n
    have hae := (setLIntegral_eq_zero_iff' ht_meas
      (Measure.measurable_rnDeriv _ _).aemeasurable).mp hlin
    have hsub : t ∩ Eset (u n).1 ⊆ {ω | ¬ (ω ∈ t → (P (u n).1).rnDeriv μ₀ ω = 0)} := by
      intro ω ⟨hωt, hpos⟩ hfn
      exact hpos.ne' (hfn hωt)
    exact measure_mono_null hsub (ae_iff.mp hae)
  have hμ₀_Su : μ₀ (t ∩ Su u) = 0 := by
    have heq : t ∩ Su u = ⋃ n : ℕ, t ∩ Eset (u n).1 := Set.inter_iUnion _ _
    rw [heq]
    exact measure_iUnion_null hμ₀_inter
  have hdiff0 : μ₀ (Eset θ \ Su u) = 0 := by
    let v : ℕ → A := fun n ↦ match n with | 0 => ⟨θ, hθ⟩ | m + 1 => u m
    have hSv : Su v = Eset θ ∪ Su u := by
      ext ω; simp only [Su, mem_iUnion, mem_union]
      constructor
      · rintro ⟨(_ | m), hm⟩
        · exact .inl hm
        · exact .inr ⟨m, hm⟩
      · rintro (h | ⟨m, hm⟩)
        · exact ⟨0, h⟩
        · exact ⟨m + 1, hm⟩
    have hle : μ₀ (Su u) + μ₀ (Eset θ \ Su u) ≤ μ₀ (Su u) := by
      have hdisj : Disjoint (Su u) (Eset θ \ Su u) := disjoint_sdiff_self_right
      have hunion : Su u ∪ (Eset θ \ Su u) = Eset θ ∪ Su u := by
        rw [Set.union_sdiff_self, Set.union_comm]
      rw [← measure_union hdisj ((hEset_meas θ).diff (MeasurableSet.iUnion fun n ↦ hEset_meas _)),
        hunion, ← hSv, huM]
      exact le_iSup (fun w ↦ μ₀ (Su w)) v
    exact le_antisymm
      ((ENNReal.add_le_add_iff_left (huM.symm ▸ hM_lt).ne).mp (hle.trans_eq (add_zero _).symm))
      zero_le
  have hμ₀_Eset : μ₀ (t ∩ Eset θ) = 0 := by
    have hsub : t ∩ Eset θ ⊆ (t ∩ Su u) ∪ (Eset θ \ Su u) := fun ω ⟨ht, hE⟩ ↦ by
      by_cases hmem : ω ∈ Su u
      · exact .inl ⟨ht, hmem⟩
      · exact .inr ⟨hE, hmem⟩
    exact measure_mono_null hsub (measure_union_null hμ₀_Su hdiff0)
  have hP_inter : P θ (t ∩ Eset θ) = 0 := hPμ₀ θ hθ hμ₀_Eset
  have hP_compl : P θ (Eset θ)ᶜ = 0 := by
    have : IsProbabilityMeasure (P θ) := hprob θ hθ
    exact ae_iff.mp (Measure.rnDeriv_pos (hPμ₀ θ hθ))
  have hPt0 : P θ t = 0 := by
    have hsub : t ⊆ (t ∩ Eset θ) ∪ (Eset θ)ᶜ := fun ω hω ↦ by
      by_cases hmem : ω ∈ Eset θ
      · exact .inl ⟨hω, hmem⟩
      · exact .inr hmem
    exact measure_mono_null hsub (measure_union_null hP_inter hP_compl)
  exact measure_mono_null hst hPt0

/-- **Neyman factorization criterion for sufficiency** (`main.tex:323-328`): if `{P_θ}_{θ ∈ A}`
is dominated by a `σ`-finite measure `ν` with densities `h(ω) g_θ(ω)` where `h` is
`mΩ`-measurable and each `g_θ` is `m`-measurable (`m ≤ mΩ`), then `m` is sufficient for `A`. -/
theorem isSufficientSigmaField_of_factorization {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (ν : Measure[mΩ] Ω) [SigmaFinite ν] (hprob : ∀ θ ∈ A, IsProbabilityMeasure (P θ))
    {h : Ω → ℝ≥0∞} (hh : Measurable[mΩ] h) {g : Θ → Ω → ℝ≥0∞}
    (hg : ∀ θ ∈ A, Measurable[m] (g θ))
    (hfac : ∀ θ ∈ A, P θ = ν.withDensity (fun ω ↦ h ω * g θ ω)) :
    IsSufficientSigmaField P A m := by
  rw [isSufficientSigmaField_iff]
  refine ⟨hm, fun X hX ↦ ?_⟩
  by_cases hA : A.Nonempty
  · have hac_ν : ∀ θ ∈ A, P θ ≪ ν := fun θ hθ ↦
      (hfac θ hθ) ▸ withDensity_absolutelyContinuous _ _
    obtain ⟨u, hu_ac⟩ := halmosSavage_countable_mixture hA hprob hac_ν
    let P₀ : Measure[mΩ] Ω := Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • P (u n).1
    have hP₀_prob : IsProbabilityMeasure P₀ := by
      refine ⟨?_⟩
      rw [Measure.sum_apply _ MeasurableSet.univ]
      have hprob_u : ∀ n : ℕ, P (u n).1 univ = 1 := fun n ↦ by
        have : IsProbabilityMeasure (P (u n).1) := hprob _ (u n).2
        exact measure_univ
      simp_rw [smul_apply, smul_eq_mul, hprob_u, mul_one, ENNReal.tsum_geometric_add_one]
      have : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
        rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_right (by norm_num)]
      rw [this, ENNReal.mul_inv_cancel (by simp) (by simp)]
    let g₀ : Ω → ℝ≥0∞ := fun ω ↦ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * g (u n).1 ω
    have hg₀_m : Measurable[m] g₀ :=
      Measurable.tsum fun n ↦ measurable_const.mul (hg _ (u n).2)
    have hP₀_eq : P₀ = ν.withDensity (fun ω ↦ h ω * g₀ ω) := by
      refine @Measure.ext _ mΩ _ _ fun s hs ↦ ?_
      rw [Measure.sum_apply _ hs, withDensity_apply _ hs]
      have hterm : ∀ n : ℕ, ((2⁻¹ : ℝ≥0∞) ^ (n + 1) • P (u n).1) s =
          ∫⁻ ω in s, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (h ω * g (u n).1 ω) ∂ν := fun n ↦ by
        rw [smul_apply, smul_eq_mul, hfac _ (u n).2, withDensity_apply _ hs]
        symm
        exact lintegral_const_mul _ (hh.mul ((hg _ (u n).2).mono hm le_rfl))
      simp_rw [hterm]
      have hsum_fn : (fun ω ↦ h ω * g₀ ω) =
          fun ω ↦ ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (h ω * g (u n).1 ω) := by
        ext ω
        dsimp only [g₀]
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun n ↦ by ring
      have hterm_meas : ∀ n : ℕ,
          Measurable[mΩ] fun ω ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) * (h ω * g (u n).1 ω) := fun n ↦
        measurable_const.mul (hh.mul ((hg _ (u n).2).mono hm le_rfl))
      rw [setLIntegral_congr_fun hs fun ω _ ↦ congrFun hsum_fn ω,
        lintegral_tsum fun n ↦ (hterm_meas n).aemeasurable]
    refine ⟨nonnegCondExp m P₀ X, measurable_nonnegCondExp m P₀ X, fun θ hθ ↦ ?_⟩
    let ρ : Ω → ℝ≥0∞ := fun ω ↦ g θ ω / g₀ ω
    have hρ_m : Measurable[m] ρ := (hg θ hθ).div hg₀_m
    have hρ_mΩ : Measurable[mΩ] ρ := hρ_m.mono hm le_rfl
    have hPθ_eq : P θ = P₀.withDensity ρ := by
      rw [hP₀_eq, ← withDensity_mul ν (f := fun ω ↦ h ω * g₀ ω) (g := ρ)
        (hh.mul (hg₀_m.mono hm le_rfl)) hρ_mΩ, hfac θ hθ]
      refine withDensity_congr_ae ?_
      have hprod_lt : ∀ᵐ ω ∂ν, h ω * g₀ ω < ⊤ := by
        refine ae_lt_top (hh.mul (hg₀_m.mono hm le_rfl)) ?_
        have h1 : ∫⁻ ω, h ω * g₀ ω ∂ν = 1 := by
          rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hP₀_eq]
          exact hP₀_prob.measure_univ
        rw [h1]; exact ENNReal.one_lt_top.ne
      have hs0 : MeasurableSet[mΩ] {ω | g₀ ω = 0} :=
        hm _ (hg₀_m (measurableSet_singleton 0))
      have hg₀_zero_P₀ : P₀ {ω | g₀ ω = 0} = 0 := by
        rw [hP₀_eq, withDensity_apply _ hs0]
        exact setLIntegral_eq_zero hs0 fun ω hω ↦ by
          simp only [mem_ofPred_eq] at hω; simp [hω]
      have hzero_ν : ∀ᵐ ω ∂ν, g₀ ω = 0 → h ω * g θ ω = 0 := by
        have hPθ_zero : P θ {ω | g₀ ω = 0} = 0 := hu_ac θ hθ hg₀_zero_P₀
        rw [hfac θ hθ, withDensity_apply _ hs0] at hPθ_zero
        exact (setLIntegral_eq_zero_iff' hs0
          (hh.mul ((hg θ hθ).mono hm le_rfl)).aemeasurable).mp hPθ_zero
      filter_upwards [hprod_lt, hzero_ν] with ω hlt hz
      simp only [Pi.mul_apply, ρ]
      by_cases hh0 : h ω = 0
      · simp [hh0]
      · by_cases hg₀0 : g₀ ω = 0
        · simp [hg₀0, hz hg₀0]
        · have hg₀_top : g₀ ω ≠ ⊤ := fun htop ↦ by
            rw [htop, ENNReal.mul_top hh0] at hlt; exact lt_irrefl ⊤ hlt
          rw [mul_assoc, ENNReal.mul_div_cancel hg₀0 hg₀_top]
    have hprob_θ : IsProbabilityMeasure (P θ) := hprob θ hθ
    have hprob_d : IsFiniteMeasure (P₀.withDensity ρ) := by
      rw [← hPθ_eq]; infer_instance
    have hae := nonnegCondExp_withDensity hm (P₀ := P₀) hρ_m hX
    rw [← hPθ_eq] at hae
    exact ae_iff.mp hae
  · exact ⟨fun _ ↦ 0, measurable_const, fun θ hθ ↦ absurd ⟨θ, hθ⟩ hA⟩

/-- Generated sub-filtration `𝒮_t = ⨆ i ≤ t, σ(S_i)` associated with a sequence of
`ℱ_t`-measurable statistics `S_t : Ω → 𝒮_t` (`main.tex:320-328`). -/
@[nolint defsWithUnderscore]
def statFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    {𝒮 : ℕ → Type*} [∀ t : ℕ, MeasurableSpace (𝒮 t)] (S : ∀ t : ℕ, Ω → 𝒮 t)
    (hS : ∀ t : ℕ, Measurable[ℱ t] (S t)) : Filtration ℕ mΩ where
  seq t := ⨆ i ≤ t, MeasurableSpace.comap (S i) inferInstance
  mono' _ _ hij := iSup_le fun k ↦ iSup_le fun hki ↦ le_iSup₂_of_le k (hki.trans hij) le_rfl
  le' t := iSup_le fun i ↦ iSup_le fun hit ↦
    ((hS i).comap_le).trans ((ℱ.mono hit).trans (ℱ.le t))

lemma statFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    {𝒮 : ℕ → Type*} [∀ t : ℕ, MeasurableSpace (𝒮 t)] (S : ∀ t : ℕ, Ω → 𝒮 t)
    (hS : ∀ t : ℕ, Measurable[ℱ t] (S t)) :
    (statFiltration ℱ S hS : ℕ → MeasurableSpace Ω) =
      fun t ↦ ⨆ i ≤ t, MeasurableSpace.comap (S i) inferInstance := by
  unfold statFiltration; rfl

@[simp]
lemma statFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    {𝒮 : ℕ → Type*} [∀ t : ℕ, MeasurableSpace (𝒮 t)] (S : ∀ t : ℕ, Ω → 𝒮 t)
    (hS : ∀ t : ℕ, Measurable[ℱ t] (S t)) (t : ℕ) :
    statFiltration ℱ S hS t = ⨆ i ≤ t, MeasurableSpace.comap (S i) inferInstance := by
  unfold statFiltration; rfl

/-- **Locally dominated sufficiency criterion** (`main.tex:323-328`): if `{P_θ|_{ℱ_t}}_{θ ∈ A}`
is dominated by a `σ`-finite measure `ν_t` on `ℱ_t` with Neyman factorization
`d(P_θ|_{ℱ_t})/dν_t = h_t(ω) g_t(θ; S_t(ω))`, then `𝒮_t = ⨆ i ≤ t, σ(S_i)` is a sufficient
filtration for `A` in `(Ω, ℱ)`. -/
theorem isSufficientFiltration_of_locallyDominated {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Θ → Measure[mΩ] Ω} {A : Set Θ} (ℱ : Filtration ℕ mΩ)
    (ν : ∀ t : ℕ, Measure[ℱ t] Ω) [∀ t : ℕ, SigmaFinite (ν t)]
    {𝒮 : ℕ → Type*} [∀ t : ℕ, MeasurableSpace (𝒮 t)] (S : ∀ t : ℕ, Ω → 𝒮 t)
    (hS_meas : ∀ t : ℕ, Measurable[ℱ t] (S t))
    {h : ℕ → Ω → ℝ≥0∞} (hh : ∀ t : ℕ, Measurable[ℱ t] (h t))
    {g : ∀ t : ℕ, Θ → 𝒮 t → ℝ≥0∞} (hg : ∀ t : ℕ, ∀ θ ∈ A, Measurable (g t θ))
    (hprob : ∀ θ ∈ A, IsProbabilityMeasure (P θ))
    (hfac : ∀ t : ℕ, ∀ θ ∈ A,
      (P θ).trim (ℱ.le t) = (ν t).withDensity (fun ω ↦ h t ω * g t θ (S t ω))) :
    IsSufficientFiltration P A ℱ (statFiltration ℱ S hS_meas) := by
  rw [isSufficientFiltration_iff]
  intro t
  have hS_le : statFiltration ℱ S hS_meas t ≤ ℱ t :=
    iSup_le fun i ↦ iSup_le fun hit ↦ ((hS_meas i).comap_le).trans (ℱ.mono hit)
  refine ⟨hS_le, ?_⟩
  have hprob_t : ∀ θ ∈ A, IsProbabilityMeasure ((P θ).trim (ℱ.le t)) := fun θ hθ ↦ by
    have : IsProbabilityMeasure (P θ) := hprob θ hθ
    exact ⟨by rw [trim_measurableSet_eq (ℱ.le t) MeasurableSet.univ, measure_univ]⟩
  have hg_meas : ∀ θ ∈ A, Measurable[statFiltration ℱ S hS_meas t] (fun ω ↦ g t θ (S t ω)) :=
    fun θ hθ ↦ ((hg t θ hθ).comp (comap_measurable (S t))).mono
      (by rw [statFiltration_apply]; exact le_iSup₂_of_le t le_rfl le_rfl) le_rfl
  exact isSufficientSigmaField_of_factorization hS_le (ν t) hprob_t (hh t) hg_meas (hfac t)

end EProcesses

/-! ### 4. Compound and Asymptotic E-Variables -/

section CompoundAndAsymptotic

/-- Conditioning each component `E_j` of a compound e-variable on a statistic `S_j` sufficient
for `Θ₀^j ∪ Θ₁` yields a compound e-variable (`main.tex:269-273`, `cor:compound`). -/
theorem isCompoundEVariable_universalCondExp {Θ Ω : Type*} [mΩ : MeasurableSpace Ω] {K : ℕ}
    {𝒮 : Fin K → Type*} [∀ j : Fin K, MeasurableSpace (𝒮 j)]
    {P : Θ → Measure Ω} {Θ₀ : Fin K → Set Θ} {Θ₁ : Set Θ}
    {S : ∀ j : Fin K, Ω → 𝒮 j} (hS : ∀ j : Fin K, IsSufficientStatistic P (Θ₀ j ∪ Θ₁) (S j))
    (hfin : ∀ θ ∈ ⋃ k : Fin K, Θ₀ k, IsFiniteMeasure (P θ))
    {E : Fin K → Ω → ℝ≥0∞} (hE : IsCompoundEVariable P Θ₀ E) :
    IsCompoundEVariable P Θ₀
      (fun j ↦ universalCondExp (hS j).sufficientSigmaField (E j) (hE.measurable j)) := by
  rw [isCompoundEVariable_iff]
  refine ⟨fun j ↦ (measurable_universalCondExp (hS j).sufficientSigmaField (hE.measurable j)).mono
    (hS j).sufficientSigmaField.le le_rfl, fun θ hθ ↦ ?_⟩
  have hfin_θ : IsFiniteMeasure (P θ) := hfin θ hθ
  have hsum_eq :
      (by
        classical
        exact ∑ k ∈ Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k),
          ∫⁻ ω, universalCondExp (hS k).sufficientSigmaField (E k) (hE.measurable k) ω ∂P θ) =
      (by
        classical
        exact ∑ k ∈ Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k), ∫⁻ ω, E k ω ∂P θ) := by
    classical
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hθk : θ ∈ Θ₀ k ∪ Θ₁ := .inl (Finset.mem_filter.mp hk).2
    have hae := ae_iff.mpr
      (universalCondExp_ae_eq (hS k).sufficientSigmaField (hE.measurable k) hθk)
    rw [lintegral_congr_ae hae,
      lintegral_nonnegCondExp (hS k).sufficientSigmaField.le (hE.measurable k)]
  rw [hsum_eq]
  exact hE.sum_lintegral_le hθ

/-- Componentwise concave utility improvement for compound e-variables (`main.tex:273`,
`cor:compound`). -/
theorem erealExpectation_extendConcaveUtility_le_compound {Θ Ω : Type*} [mΩ : MeasurableSpace Ω]
    {K : ℕ} {𝒮 : Fin K → Type*} [∀ j : Fin K, MeasurableSpace (𝒮 j)]
    {P : Θ → Measure Ω} {Θ₀ : Fin K → Set Θ} {Θ₁ : Set Θ}
    {S : ∀ j : Fin K, Ω → 𝒮 j} (hS : ∀ j : Fin K, IsSufficientStatistic P (Θ₀ j ∪ Θ₁) (S j))
    {E : Fin K → Ω → ℝ≥0∞} (hE : IsCompoundEVariable P Θ₀ E) {j : Fin K} {θ : Θ}
    (hθ : θ ∈ Θ₀ j ∪ Θ₁) [IsFiniteMeasure (P θ)] {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E j ω)))
    (hwell_cond : HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f
      (universalCondExp (hS j).sufficientSigmaField (E j) (hE.measurable j) ω))) :
    erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E j ω)) ≤
      erealExpectation (P θ)
        (fun ω ↦ extendConcaveUtility f
          (universalCondExp (hS j).sufficientSigmaField (E j) (hE.measurable j) ω)) :=
  erealExpectation_extendConcaveUtility_le_universalCondExp (hS j) hθ (hE.measurable j) hf
    hwell hwell_cond

private lemma ereal_add_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a + b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma ereal_sum_ne_top {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊤) : ∑ i ∈ s, a i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ereal_add_ne_top (ha i (Finset.mem_insert_self i s))
        (ih fun k hk ↦ ha k (Finset.mem_insert_of_mem hk))

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (ha : ∀ i ∈ s, a i ≠ ⊥) : ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ereal_add_ne_bot (ha i (Finset.mem_insert_self i s))
        (ih fun k hk ↦ ha k (Finset.mem_insert_of_mem hk))

private lemma ereal_bot_add_of_ne_top {x : EReal} (hx : x ≠ ⊤) : ⊥ + x = ⊥ := by
  induction x <;> simp_all

private lemma ereal_add_bot_of_ne_top {x : EReal} (hx : x ≠ ⊤) : x + ⊥ = ⊥ := by
  induction x <;> simp_all

private lemma ereal_sum_eq_bot_of_exists {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (hno_top : ∀ i ∈ s, a i ≠ ⊤) (hex : ∃ i ∈ s, a i = ⊥) : ∑ i ∈ s, a i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => rcases hex with ⟨_, h, _⟩; simp at h
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      rcases hex with ⟨j, hj, hbot⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [hbot]
        exact ereal_bot_add_of_ne_top
          (ereal_sum_ne_top s a fun k hk ↦ hno_top k (Finset.mem_insert_of_mem hk))
      · rw [ih (fun k hk ↦ hno_top k (Finset.mem_insert_of_mem hk)) ⟨j, hjs, hbot⟩]
        exact ereal_add_bot_of_ne_top (hno_top i (Finset.mem_insert_self i s))

private lemma ereal_sum_eq_top_of_exists {ι : Type*} (s : Finset ι) (a : ι → EReal)
    (hno_bot : ∀ i ∈ s, a i ≠ ⊥) (hex : ∃ i ∈ s, a i = ⊤) : ∑ i ∈ s, a i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => rcases hex with ⟨_, h, _⟩; simp at h
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      rcases hex with ⟨j, hj, htop⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [htop]
        exact EReal.top_add_of_ne_bot
          (ereal_sum_ne_bot s a fun k hk ↦ hno_bot k (Finset.mem_insert_of_mem hk))
      · rw [ih (fun k hk ↦ hno_bot k (Finset.mem_insert_of_mem hk)) ⟨j, hjs, htop⟩]
        exact EReal.add_top_of_ne_bot (hno_bot i (Finset.mem_insert_self i s))

private lemma ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

private lemma ereal_sum_le_sum_of_no_mix {ι : Type*} (s : Finset ι) (a b : ι → EReal)
    (hab : ∀ i ∈ s, a i ≤ b i)
    (ha : (∀ i ∈ s, a i ≠ ⊤) ∨ (∀ i ∈ s, a i ≠ ⊥))
    (hb : (∀ i ∈ s, b i ≠ ⊤) ∨ (∀ i ∈ s, b i ≠ ⊥)) :
    ∑ i ∈ s, a i ≤ ∑ i ∈ s, b i := by
  by_cases ha_bot : ∃ i ∈ s, a i = ⊥
  · have ha_no_top : ∀ i ∈ s, a i ≠ ⊤ := by
      rcases ha with h | h
      · exact h
      · rcases ha_bot with ⟨i, hi, hbot⟩; exact False.elim (h i hi hbot)
    rw [ereal_sum_eq_bot_of_exists s a ha_no_top ha_bot]
    exact bot_le
  · push Not at ha_bot
    by_cases hb_top : ∃ i ∈ s, b i = ⊤
    · have hb_no_bot : ∀ i ∈ s, b i ≠ ⊥ := by
        rcases hb with h | h
        · rcases hb_top with ⟨i, hi, htop⟩; exact False.elim (h i hi htop)
        · exact h
      rw [ereal_sum_eq_top_of_exists s b hb_no_bot hb_top]
      exact le_top
    · push Not at hb_top
      have ha_fin : ∀ i ∈ s, a i = ((a i).toReal : EReal) := fun i hi ↦
        (EReal.coe_toReal (fun htop ↦ hb_top i hi (top_unique (htop ▸ hab i hi)))
          (ha_bot i hi)).symm
      have hb_fin : ∀ i ∈ s, b i = ((b i).toReal : EReal) := fun i hi ↦
        (EReal.coe_toReal (hb_top i hi)
          (fun hbot ↦ ha_bot i hi (bot_unique ((hab i hi).trans_eq hbot)))).symm
      rw [Finset.sum_congr rfl ha_fin, Finset.sum_congr rfl hb_fin, ← ereal_coe_sum,
        ← ereal_coe_sum, EReal.coe_le_coe_iff]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact EReal.toReal_le_toReal (hab i hi) (ha_bot i hi) (hb_top i hi)

/-- Summed concave utility improvement over active hypotheses `{k | θ ∈ Θ₀^k ∪ Θ₁}` for
compound e-variables (`main.tex:274-276`, `cor:compound`, reading `G_k`, `E_k`, and `E_θ` for the
summands in the display equation), assuming all active expectations are well-defined and neither
side mixes `+∞` and `-∞` summands. -/
theorem erealExpectation_sum_extendConcaveUtility_le_compound {Θ Ω : Type*}
    [mΩ : MeasurableSpace Ω] {K : ℕ} {𝒮 : Fin K → Type*} [∀ j : Fin K, MeasurableSpace (𝒮 j)]
    {P : Θ → Measure Ω} {Θ₀ : Fin K → Set Θ} {Θ₁ : Set Θ}
    {S : ∀ j : Fin K, Ω → 𝒮 j} (hS : ∀ j : Fin K, IsSufficientStatistic P (Θ₀ j ∪ Θ₁) (S j))
    {E : Fin K → Ω → ℝ≥0∞} (hE : IsCompoundEVariable P Θ₀ E) {θ : Θ}
    [IsFiniteMeasure (P θ)] {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hwell : ∀ k : Fin K, θ ∈ Θ₀ k ∪ Θ₁ →
      HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E k ω)))
    (hwell_cond : ∀ k : Fin K, θ ∈ Θ₀ k ∪ Θ₁ →
      HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f
        (universalCondExp (hS k).sufficientSigmaField (E k) (hE.measurable k) ω)))
    (hno_mix_E :
      (∀ k : Fin K, θ ∈ Θ₀ k ∪ Θ₁ →
        erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E k ω)) ≠ ⊤) ∨
      (∀ k : Fin K, θ ∈ Θ₀ k ∪ Θ₁ →
        erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E k ω)) ≠ ⊥))
    (hno_mix_G :
      (∀ k : Fin K, θ ∈ Θ₀ k ∪ Θ₁ →
        erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f
          (universalCondExp (hS k).sufficientSigmaField (E k) (hE.measurable k) ω)) ≠ ⊤) ∨
      (∀ k : Fin K, θ ∈ Θ₀ k ∪ Θ₁ →
        erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f
          (universalCondExp (hS k).sufficientSigmaField (E k) (hE.measurable k) ω)) ≠ ⊥)) :
    ((by
        classical
        exact ∑ k ∈ Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k ∪ Θ₁),
          erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E k ω))) : EReal) ≤
      ((by
        classical
        exact ∑ k ∈ Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k ∪ Θ₁),
          erealExpectation (P θ)
            (fun ω ↦ extendConcaveUtility f
              (universalCondExp (hS k).sufficientSigmaField (E k)
                (hE.measurable k) ω))) : EReal) := by
  classical
  refine ereal_sum_le_sum_of_no_mix (Finset.univ.filter (fun k ↦ θ ∈ Θ₀ k ∪ Θ₁)) _ _
    (fun k hk ↦ ?_) ?_ ?_
  · have hθk : θ ∈ Θ₀ k ∪ Θ₁ := (Finset.mem_filter.mp hk).2
    exact erealExpectation_extendConcaveUtility_le_compound hS hE hθk hf
      (hwell k hθk) (hwell_cond k hθk)
  · rcases hno_mix_E with h | h
    · exact .inl fun k hk ↦ h k (Finset.mem_filter.mp hk).2
    · exact .inr fun k hk ↦ h k (Finset.mem_filter.mp hk).2
  · rcases hno_mix_G with h | h
    · exact .inl fun k hk ↦ h k (Finset.mem_filter.mp hk).2
    · exact .inr fun k hk ↦ h k (Finset.mem_filter.mp hk).2

/-- Componentwise log-ratio bound for compound e-variables (`main.tex:277`, `cor:compound`). -/
theorem erealExpectation_extendLogUtility_eRatio_le_zero_compound {Θ Ω : Type*}
    [mΩ : MeasurableSpace Ω] {K : ℕ} {𝒮 : Fin K → Type*} [∀ j : Fin K, MeasurableSpace (𝒮 j)]
    {P : Θ → Measure Ω} {Θ₀ : Fin K → Set Θ} {Θ₁ : Set Θ}
    {S : ∀ j : Fin K, Ω → 𝒮 j} (hS : ∀ j : Fin K, IsSufficientStatistic P (Θ₀ j ∪ Θ₁) (S j))
    {E : Fin K → Ω → ℝ≥0∞} (hE : IsCompoundEVariable P Θ₀ E) {j : Fin K} {θ : Θ}
    (hθ : θ ∈ Θ₀ j ∪ Θ₁) [IsProbabilityMeasure (P θ)] :
    HasWellDefinedExpectation (P θ) (fun ω ↦
        extendLogUtility
          (eRatio (E j ω)
            (universalCondExp (hS j).sufficientSigmaField (E j) (hE.measurable j) ω))) ∧
      erealExpectation (P θ) (fun ω ↦
        extendLogUtility
          (eRatio (E j ω)
            (universalCondExp (hS j).sufficientSigmaField (E j) (hE.measurable j) ω))) ≤ 0 :=
  erealExpectation_extendLogUtility_eRatio_le_zero (hS j) hθ (hE.measurable j)

private lemma lintegral_universalCondExp_trim_eq {Θ Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {𝒮 : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (𝒮 n)]
    {P : Θ → Measure Ω} {A : Set Θ} {S : ∀ n : ℕ, Ω → 𝒮 n}
    (hS : ∀ n : ℕ, IsSufficientStatistic (mΩ := ℱ n) (fun θ ↦ (P θ).trim (ℱ.le n)) A (S n))
    {E : ℕ → Ω → ℝ≥0∞} (hE : ∀ n : ℕ, Measurable[ℱ n] (E n))
    {θ : Θ} (hθ : θ ∈ A) [IsFiniteMeasure (P θ)] (n : ℕ) :
    ∫⁻ ω, universalCondExp (hS n).sufficientSigmaField (E n) (hE n) ω ∂P θ =
      ∫⁻ ω, E n ω ∂P θ := by
  let G_n := universalCondExp (hS n).sufficientSigmaField (E n) (hE n)
  have hG_Fn : Measurable[ℱ n] G_n :=
    (measurable_universalCondExp (hS n).sufficientSigmaField (hE n)).mono
      (hS n).sufficientSigmaField.le le_rfl
  have hae : G_n =ᵐ[(P θ).trim (ℱ.le n)]
      nonnegCondExp (MeasurableSpace.comap (S n) inferInstance)
        ((P θ).trim (ℱ.le n)) (E n) :=
    ae_iff.mpr (universalCondExp_ae_eq (hS n).sufficientSigmaField (hE n) hθ)
  rw [← lintegral_trim (ℱ.le n) hG_Fn, lintegral_congr_ae hae,
    lintegral_nonnegCondExp (hS n).sufficientSigmaField.le (hE n), lintegral_trim (ℱ.le n) (hE n)]

private lemma hasWellDefinedExpectation_trim_iff {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm : m₁ ≤ mΩ) {P : Measure[mΩ] Ω} {Y : Ω → EReal} (hY : Measurable[m₁] Y) :
    @HasWellDefinedExpectation Ω m₁ (P.trim hm) Y ↔ @HasWellDefinedExpectation Ω mΩ P Y := by
  rw [@hasWellDefinedExpectation_iff Ω m₁, @hasWellDefinedExpectation_iff Ω mΩ,
    lintegral_trim hm (show Measurable[m₁] (fun ω ↦ erealPosPart (Y ω)) from
      measurable_erealPosPart.comp hY),
    lintegral_trim hm (show Measurable[m₁] (fun ω ↦ erealNegPart (Y ω)) from
      measurable_erealNegPart.comp hY)]

private lemma erealExpectation_trim_eq {Ω : Type*} {m₁ mΩ : MeasurableSpace Ω}
    (hm : m₁ ≤ mΩ) {P : Measure[mΩ] Ω} {Y : Ω → EReal} (hY : Measurable[m₁] Y) :
    @erealExpectation Ω m₁ (P.trim hm) Y = @erealExpectation Ω mΩ P Y := by
  rw [@erealExpectation_def Ω m₁, @erealExpectation_def Ω mΩ,
    lintegral_trim hm (show Measurable[m₁] (fun ω ↦ erealPosPart (Y ω)) from
      measurable_erealPosPart.comp hY),
    lintegral_trim hm (show Measurable[m₁] (fun ω ↦ erealNegPart (Y ω)) from
      measurable_erealNegPart.comp hY)]

/-- Conditioning an `ℱ`-adapted asymptotic e-variable `(E_n)` on statistics `(S_n)` sufficient
for `A` in `(P ·)|_{ℱ_n}` yields an asymptotic e-variable for `Θ₀ ⊆ A`
(`cor:sup-asymptotic`, `main.tex:292-295`). -/
theorem isAsymptoticEVariable_universalCondExp {Θ Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {𝒮 : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (𝒮 n)]
    {P : Θ → Measure Ω} {A Θ₀ : Set Θ} {S : ∀ n : ℕ, Ω → 𝒮 n}
    (hS : ∀ n : ℕ, IsSufficientStatistic (mΩ := ℱ n) (fun θ ↦ (P θ).trim (ℱ.le n)) A (S n))
    (hΘ₀ : Θ₀ ⊆ A) (hfin : ∀ θ ∈ Θ₀, IsFiniteMeasure (P θ))
    {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ n : ℕ, Measurable[ℱ n] (E n))
    (hE : IsAsymptoticEVariable P Θ₀ E) :
    IsAsymptoticEVariable P Θ₀
      (fun n ↦ universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n)) := by
  rw [isAsymptoticEVariable_iff]
  refine ⟨fun n ↦ ((measurable_universalCondExp (hS n).sufficientSigmaField (hE_meas n)).mono
    (hS n).sufficientSigmaField.le le_rfl).mono (ℱ.le n) le_rfl, fun θ hθ ↦ ?_⟩
  have hfin_θ : IsFiniteMeasure (P θ) := hfin θ hθ
  have hfun : (fun n ↦ ∫⁻ ω,
      universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω ∂P θ) =
      fun n ↦ ∫⁻ ω, E n ω ∂P θ :=
    funext fun n ↦ lintegral_universalCondExp_trim_eq hS hE_meas (hΘ₀ hθ) n
  rw [hfun]
  exact hE.limsup_le_one hθ

/-- Uniform case: conditioning an `ℱ`-adapted uniform asymptotic e-variable `(E_n)` on
statistics `(S_n)` sufficient for `A` in `(P ·)|_{ℱ_n}` yields a uniform asymptotic e-variable
for `Θ₀ ⊆ A` (`cor:sup-asymptotic`, `main.tex:292-295`). -/
theorem isUniformAsymptoticEVariable_universalCondExp {Θ Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {𝒮 : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (𝒮 n)]
    {P : Θ → Measure Ω} {A Θ₀ : Set Θ} {S : ∀ n : ℕ, Ω → 𝒮 n}
    (hS : ∀ n : ℕ, IsSufficientStatistic (mΩ := ℱ n) (fun θ ↦ (P θ).trim (ℱ.le n)) A (S n))
    (hΘ₀ : Θ₀ ⊆ A) (hfin : ∀ θ ∈ Θ₀, IsFiniteMeasure (P θ))
    {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ n : ℕ, Measurable[ℱ n] (E n))
    (hE : IsUniformAsymptoticEVariable P Θ₀ E) :
    IsUniformAsymptoticEVariable P Θ₀
      (fun n ↦ universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n)) := by
  rw [isUniformAsymptoticEVariable_iff]
  refine ⟨fun n ↦ ((measurable_universalCondExp (hS n).sufficientSigmaField (hE_meas n)).mono
    (hS n).sufficientSigmaField.le le_rfl).mono (ℱ.le n) le_rfl, ?_⟩
  have hfun : (fun n ↦ ⨆ θ ∈ Θ₀, ∫⁻ ω,
      universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω ∂P θ) =
      fun n ↦ ⨆ θ ∈ Θ₀, ∫⁻ ω, E n ω ∂P θ := by
    ext n
    refine iSup_congr fun θ ↦ iSup_congr fun hθ ↦ ?_
    have hfin_θ : IsFiniteMeasure (P θ) := hfin θ hθ
    exact lintegral_universalCondExp_trim_eq hS hE_meas (hΘ₀ hθ) n
  rw [hfun]
  exact hE.limsup_iSup_le_one

/-- Coordinatewise concave utility improvement `E_θ[f(E_n)] ≤ E_θ[f(G_n)]` for asymptotic
e-variables for all `n : ℕ` and `θ ∈ A` when both expectations are well-defined
(`cor:sup-asymptotic`, `main.tex:294`). -/
theorem erealExpectation_extendConcaveUtility_le_asymptotic {Θ Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {𝒮 : ℕ → Type*}
    [∀ n : ℕ, MeasurableSpace (𝒮 n)] {P : Θ → Measure Ω} {A : Set Θ}
    {S : ∀ n : ℕ, Ω → 𝒮 n}
    (hS : ∀ n : ℕ, IsSufficientStatistic (mΩ := ℱ n) (fun θ ↦ (P θ).trim (ℱ.le n)) A (S n))
    {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ n : ℕ, Measurable[ℱ n] (E n))
    {θ : Θ} (hθ : θ ∈ A) [IsFiniteMeasure (P θ)] {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f) (n : ℕ)
    (hwell : HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E n ω)))
    (hwell_cond : HasWellDefinedExpectation (P θ) (fun ω ↦ extendConcaveUtility f
      (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω))) :
    erealExpectation (P θ) (fun ω ↦ extendConcaveUtility f (E n ω)) ≤
      erealExpectation (P θ)
        (fun ω ↦ extendConcaveUtility f
          (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω)) := by
  have hcont := continuous_extendConcaveUtility hf
  have hG_Fn : Measurable[ℱ n] (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n)) :=
    (measurable_universalCondExp (hS n).sufficientSigmaField (hE_meas n)).mono
      (hS n).sufficientSigmaField.le le_rfl
  have hfE_Fn : Measurable[ℱ n] (fun ω ↦ extendConcaveUtility f (E n ω)) :=
    hcont.measurable.comp (hE_meas n)
  have hfG_Fn : Measurable[ℱ n] (fun ω ↦ extendConcaveUtility f
      (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω)) :=
    hcont.measurable.comp hG_Fn
  have hwell_trim : @HasWellDefinedExpectation Ω (ℱ n) ((P θ).trim (ℱ.le n))
      (fun ω ↦ extendConcaveUtility f (E n ω)) :=
    (hasWellDefinedExpectation_trim_iff (ℱ.le n) hfE_Fn).mpr hwell
  have hwell_cond_trim : @HasWellDefinedExpectation Ω (ℱ n) ((P θ).trim (ℱ.le n))
      (fun ω ↦ extendConcaveUtility f
        (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω)) :=
    (hasWellDefinedExpectation_trim_iff (ℱ.le n) hfG_Fn).mpr hwell_cond
  rw [← erealExpectation_trim_eq (ℱ.le n) hfE_Fn, ← erealExpectation_trim_eq (ℱ.le n) hfG_Fn]
  exact erealExpectation_extendConcaveUtility_le_universalCondExp (mΩ := ℱ n)
    (hS n) hθ (hE_meas n) hf hwell_trim hwell_cond_trim

/-- Coordinatewise log-ratio bound for asymptotic e-variables (`cor:sup-asymptotic`,
`main.tex:294`): `E_θ[log(E_n / G_n)]` is well-defined and `≤ 0` for all `n : ℕ` and
`θ ∈ A`. -/
theorem erealExpectation_extendLogUtility_eRatio_le_zero_asymptotic {Θ Ω : Type*}
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {𝒮 : ℕ → Type*}
    [∀ n : ℕ, MeasurableSpace (𝒮 n)] {P : Θ → Measure Ω} {A : Set Θ}
    {S : ∀ n : ℕ, Ω → 𝒮 n}
    (hS : ∀ n : ℕ, IsSufficientStatistic (mΩ := ℱ n) (fun θ ↦ (P θ).trim (ℱ.le n)) A (S n))
    {E : ℕ → Ω → ℝ≥0∞} (hE_meas : ∀ n : ℕ, Measurable[ℱ n] (E n))
    {θ : Θ} (hθ : θ ∈ A) [IsProbabilityMeasure (P θ)] (n : ℕ) :
    HasWellDefinedExpectation (P θ) (fun ω ↦ extendLogUtility
        (eRatio (E n ω) (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω))) ∧
      erealExpectation (P θ) (fun ω ↦ extendLogUtility
        (eRatio (E n ω)
          (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω))) ≤ 0 := by
  have hprob_trim : @IsProbabilityMeasure Ω (ℱ n) ((P θ).trim (ℱ.le n)) :=
    ⟨by rw [trim_measurableSet_eq (ℱ.le n) MeasurableSet.univ, measure_univ]⟩
  have hG_Fn : Measurable[ℱ n] (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n)) :=
    (measurable_universalCondExp (hS n).sufficientSigmaField (hE_meas n)).mono
      (hS n).sufficientSigmaField.le le_rfl
  have hlog_Fn : Measurable[ℱ n] (fun ω ↦ extendLogUtility
      (eRatio (E n ω) (universalCondExp (hS n).sufficientSigmaField (E n) (hE_meas n) ω))) :=
    measurable_extendLogUtility.comp (measurable_eRatio_pair (hE_meas n) hG_Fn)
  have hres := erealExpectation_extendLogUtility_eRatio_le_zero (mΩ := ℱ n) (hS n) hθ (hE_meas n)
  rwa [hasWellDefinedExpectation_trim_iff (ℱ.le n) hlog_Fn,
    erealExpectation_trim_eq (ℱ.le n) hlog_Fn] at hres

end CompoundAndAsymptotic

end Papers.arxiv_2512_16759
