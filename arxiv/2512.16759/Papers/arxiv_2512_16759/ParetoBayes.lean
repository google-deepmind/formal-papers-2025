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

public import Papers.arxiv_2512_16759.Defs
public import Papers.arxiv_2512_16759.ConcaveUtility
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Gamma KL Divergence, Log-Utility KL Bound, and Pareto Bayes Marginals

This module provides the KL divergence and Gamma-prior mixture machinery used in Appendix B.3
(`sec:pareto-grow`, `main.tex:370-440`) of `arXiv:2512.16759v2`:

- **Gamma KL divergence and log-utility KL bound**: closed-form `klDiv_gammaMeasure` for same-shape
  Gamma distributions and the general e-variable KL upper bound
  `erealExpectation_extendLogUtility_le_klDiv`.
- **Gamma-prior Pareto Bayes marginal**: `paretoBayesMarginal u α` mixing `Pareto(m, α)` under
  `m ~ Gamma(u, u)`, its explicit density `paretoBayesPDFReal`, integral sandwich
  `integral_Ioo_rpow_mul_exp_bounds`, upper bound `klDiv_paretoBayesMarginal_le`, and vanishing
  limit `tendsto_klDiv_paretoBayesMarginal` as `u ↓ 0` when `n * α₁ > 1`.

## Main declarations

- `Papers.arxiv_2512_16759.gammaMeasure_eq_withDensity_ratio`,
  `Papers.arxiv_2512_16759.klDiv_gammaMeasure`.
- `Papers.arxiv_2512_16759.lintegral_erealPosPart_extendLogUtility_lt_top_of_klDiv`,
  `Papers.arxiv_2512_16759.erealExpectation_extendLogUtility_le_klDiv`.
- `Papers.arxiv_2512_16759.measurable_paretoMeasure`,
  `Papers.arxiv_2512_16759.paretoBayesMarginal`,
  `Papers.arxiv_2512_16759.paretoBayesPDFReal`,
  `Papers.arxiv_2512_16759.integral_Ioo_rpow_mul_exp_bounds`,
  `Papers.arxiv_2512_16759.paretoBayesMarginal_eq_withDensity`,
  `Papers.arxiv_2512_16759.klDiv_paretoBayesMarginal_le`,
  `Papers.arxiv_2512_16759.tendsto_klDiv_paretoBayesMarginal`.

## Source correspondence

From `main.tex` (`arXiv:2512.16759v2`):

- Section 2.3 (`lem:log-utility-defined`, `main.tex:137-140`) and Appendix B.3
  (`main.tex:381-409`): log-utility expectation bound by KL divergence.
- Appendix B.3 (`main.tex:410-440`): Gamma prior `W_u = Gamma(u, u)` marginal density, integral
  bounds, finite mean when `n α₁ > 1`, and `lim_{u ↓ 0} D_KL(P_{W_u, nα₁} ‖ P_{W_u, nα₀}) = 0`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for `main.tex:373`.
-/

public section

open Filter Function Set Topology MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2512_16759

/-! ### Gamma KL divergence and log-utility KL bound -/

section GammaAndKL

/-- Likelihood-ratio density representation for two Gamma distributions with shared shape `a > 0`
and positive rates `r₁, r₀ > 0`. -/
lemma gammaMeasure_eq_withDensity_ratio {a r₁ r₀ : ℝ} (ha : 0 < a) (hr₁ : 0 < r₁)
    (hr₀ : 0 < r₀) :
    gammaMeasure a r₁ = (gammaMeasure a r₀).withDensity fun x ↦
      ENNReal.ofReal ((r₁ / r₀) ^ a * Real.exp (-(r₁ - r₀) * x)) := by
  have hmeas_q : Measurable fun x : ℝ ↦
      ENNReal.ofReal ((r₁ / r₀) ^ a * Real.exp (-(r₁ - r₀) * x)) := by fun_prop
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    ← withDensity_mul _ (ProbabilityTheory.measurable_gammaPDFReal a r₀).ennreal_ofReal hmeas_q]
  have hpdf : ∀ x : ℝ,
      gammaPDFReal a r₁ x =
        gammaPDFReal a r₀ x * ((r₁ / r₀) ^ a * Real.exp (-(r₁ - r₀) * x)) := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx,
        TauCeti.Probability.gammaPDFReal_of_nonneg hx]
      have hr₀_pow : r₀ ^ a ≠ 0 := (Real.rpow_pos_of_pos hr₀ a).ne'
      calc
        r₁ ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r₁ * x))
          = (r₁ / r₀) ^ a * r₀ ^ a / Real.Gamma a * x ^ (a - 1) *
              (Real.exp (-(r₀ * x)) * Real.exp (-(r₁ - r₀) * x)) := by
            rw [Real.div_rpow hr₁.le hr₀.le, div_mul_cancel₀ _ hr₀_pow, ← Real.exp_add]
            congr 2
            ring
        _ = r₀ ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r₀ * x)) *
              ((r₁ / r₀) ^ a * Real.exp (-(r₁ - r₀) * x)) := by ring
    · rw [gammaPDFReal, ite_eq_right hx, gammaPDFReal, ite_eq_right hx, zero_mul]
  congr 1
  ext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr₀ x), hpdf x]

/-- Closed-form KL divergence between same-shape Gamma distributions (`main.tex:403-406`). -/
theorem klDiv_gammaMeasure {a r₁ r₀ : ℝ} (ha : 0 < a) (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) :
    klDiv (gammaMeasure a r₁) (gammaMeasure a r₀) =
      ENNReal.ofReal (a * Real.log (r₁ / r₀) - (r₁ - r₀) * (a / r₁)) := by
  have : IsProbabilityMeasure (gammaMeasure a r₁) := isProbabilityMeasure_gammaMeasure ha hr₁
  have : IsProbabilityMeasure (gammaMeasure a r₀) := isProbabilityMeasure_gammaMeasure ha hr₀
  set q : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((r₁ / r₀) ^ a * Real.exp (-(r₁ - r₀) * x))
  have hq_meas : Measurable q := by fun_prop
  have hPQ : gammaMeasure a r₁ = (gammaMeasure a r₀).withDensity q :=
    gammaMeasure_eq_withDensity_ratio ha hr₁ hr₀
  have hac : gammaMeasure a r₁ ≪ gammaMeasure a r₀ := hPQ ▸ withDensity_absolutelyContinuous _ _
  have hrn : (gammaMeasure a r₁).rnDeriv (gammaMeasure a r₀) =ᵐ[gammaMeasure a r₁] q :=
    hac.ae_le (hPQ ▸ Measure.rnDeriv_withDensity (gammaMeasure a r₀) hq_meas)
  have hllr : llr (gammaMeasure a r₁) (gammaMeasure a r₀) =ᵐ[gammaMeasure a r₁]
      fun x ↦ a * Real.log (r₁ / r₀) - (r₁ - r₀) * x := by
    filter_upwards [hrn] with x hx
    rw [llr, hx, ENNReal.toReal_ofReal (by positivity),
      Real.log_mul (Real.rpow_pos_of_pos (div_pos hr₁ hr₀) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (div_pos hr₁ hr₀), Real.log_exp]
    ring
  have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure a r₁) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha hr₁ 1
  have hint_fn : Integrable (fun x : ℝ ↦ a * Real.log (r₁ / r₀) - (r₁ - r₀) * x)
      (gammaMeasure a r₁) := (integrable_const _).sub (hid.const_mul _)
  have hint : Integrable (llr (gammaMeasure a r₁) (gammaMeasure a r₀)) (gammaMeasure a r₁) :=
    (integrable_congr hllr).mpr hint_fn
  rw [klDiv_of_ac_of_integrable hac hint, probReal_univ, probReal_univ, add_sub_cancel_right,
    integral_congr_ae hllr, integral_sub (integrable_const _) (hid.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    TauCeti.Probability.integral_id_gammaMeasure ha hr₁]

private lemma lintegral_div_rnDeriv_le_one {Ω : Type*} [MeasurableSpace Ω]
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

/-- If `klDiv P Q < ⊤` and `∫⁻ E dQ ≤ 1`, then `(log E)⁺` is `P`-integrable. -/
theorem lintegral_erealPosPart_extendLogUtility_lt_top_of_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsFiniteMeasure Q]
    (hKL : klDiv P Q ≠ ⊤) {E : Ω → ℝ≥0∞} (hE_meas : Measurable E) (hE_le : ∫⁻ ω, E ω ∂Q ≤ 1) :
    ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤ := by
  obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp hKL
  have hd_meas : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
  have hd_pos : ∀ᵐ ω ∂P, 0 < P.rnDeriv Q ω := Measure.rnDeriv_pos hac
  have hd_top : ∀ᵐ ω ∂P, P.rnDeriv Q ω < ⊤ := hac (Measure.rnDeriv_lt_top P Q)
  have hE_top_P : ∀ᵐ ω ∂P, E ω < ⊤ :=
    hac (ae_lt_top hE_meas (hE_le.trans_lt ENNReal.one_lt_top).ne)
  have hZ_le : ∫⁻ ω, E ω / P.rnDeriv Q ω ∂P ≤ 1 := lintegral_div_rnDeriv_le_one hac hE_meas hE_le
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
        conv_lhs => rw [← ENNReal.ofReal_toReal hEt.ne, extendLogUtility_ofReal hEp,
          erealPosPart_coe]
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
              conv_lhs => rw [← ENNReal.ofReal_toReal hEt.ne, extendLogUtility_ofReal hEp,
                erealPosPart_coe]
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

/-- General log-utility bound: for probability measures `P, Q` with `klDiv P Q < ∞` and any
measurable `E : Ω → [0, ∞]` with `E_Q[E] ≤ 1`, we have `E_P[log E] ≤ D_KL(P ‖ Q)`
(`main.tex:381, 400-405`). -/
theorem erealExpectation_extendLogUtility_le_klDiv {Ω : Type*} [MeasurableSpace Ω]
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hKL : klDiv P Q ≠ ⊤) {E : Ω → ℝ≥0∞} (hE_meas : Measurable E) (hE_le : ∫⁻ ω, E ω ∂Q ≤ 1) :
    erealExpectation P (fun ω ↦ extendLogUtility (E ω)) ≤ ((klDiv P Q).toReal : EReal) := by
  have hpos : ∫⁻ ω, erealPosPart (extendLogUtility (E ω)) ∂P < ⊤ :=
    lintegral_erealPosPart_extendLogUtility_lt_top_of_klDiv hKL hE_meas hE_le
  by_cases hneg : ∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P = ⊤
  · rw [erealExpectation_def, hneg, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  · have hneg_lt : ∫⁻ ω, erealNegPart (extendLogUtility (E ω)) ∂P < ⊤ := lt_top_iff_ne_top.mpr hneg
    obtain ⟨hac, hllr_int⟩ := klDiv_ne_top_iff.mp hKL
    have hd_meas : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
    have hd_pos : ∀ᵐ ω ∂P, 0 < P.rnDeriv Q ω := Measure.rnDeriv_pos hac
    have hd_top : ∀ᵐ ω ∂P, P.rnDeriv Q ω < ⊤ := hac (Measure.rnDeriv_lt_top P Q)
    have hE_top_P : ∀ᵐ ω ∂P, E ω < ⊤ :=
      hac (ae_lt_top hE_meas (hE_le.trans_lt ENNReal.one_lt_top).ne)
    have hE_pos_P : ∀ᵐ ω ∂P, 0 < E ω := by
      have hae := ae_lt_top (measurable_erealNegPart.comp
        (measurable_extendLogUtility.comp hE_meas)) hneg_lt.ne
      filter_upwards [hae] with ω hω
      dsimp only [Function.comp_def] at hω
      refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
      rw [h0, extendLogUtility_zero, erealNegPart_bot] at hω
      exact lt_irrefl ⊤ hω
    have hZ_le : ∫⁻ ω, E ω / P.rnDeriv Q ω ∂P ≤ 1 := lintegral_div_rnDeriv_le_one hac hE_meas hE_le
    have hZ_top : ∀ᵐ ω ∂P, E ω / P.rnDeriv Q ω < ⊤ :=
      ae_lt_top (hE_meas.div hd_meas) (hZ_le.trans_lt ENNReal.one_lt_top).ne
    let z : Ω → ℝ := fun ω ↦ (E ω / P.rnDeriv Q ω).toReal
    have hz_int : Integrable z P := by
      refine ⟨(hE_meas.div hd_meas).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      refine (lintegral_congr_ae (hZ_top.mono fun ω hω ↦ ?_)).trans_lt
        (hZ_le.trans_lt ENNReal.one_lt_top)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hω.ne]
    have hz_integral_le : ∫ ω, z ω ∂P ≤ 1 := by
      have hof := ofReal_integral_eq_lintegral_ofReal hz_int
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      rw [lintegral_congr_ae (hZ_top.mono fun ω hω ↦ ENNReal.ofReal_toReal hω.ne)] at hof
      rw [← ENNReal.ofReal_one] at hZ_le
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (hof.symm ▸ hZ_le)
    let u : Ω → ℝ := fun ω ↦ Real.log (E ω).toReal
    have hu_ae : (fun ω ↦ extendLogUtility (E ω)) =ᵐ[P] fun ω ↦ (u ω : EReal) := by
      filter_upwards [hE_pos_P, hE_top_P] with ω h0 ht
      rw [← ENNReal.ofReal_toReal ht.ne, extendLogUtility_ofReal (ENNReal.toReal_pos h0.ne' ht.ne)]
    have hu_int : Integrable u P := integrable_log_of_lintegral_lt_top hE_meas hu_ae hpos hneg_lt
    have hle_ae : ∀ᵐ ω ∂P, u ω ≤ (z ω - 1) + llr P Q ω := by
      filter_upwards [hE_pos_P, hE_top_P, hd_pos, hd_top] with ω hE0 hEt hd0 hdt
      have hEp := ENNReal.toReal_pos hE0.ne' hEt.ne
      have hdp := ENNReal.toReal_pos hd0.ne' hdt.ne
      have hlog := Real.log_le_sub_one_of_pos (div_pos hEp hdp)
      rw [Real.log_div hEp.ne' hdp.ne', ← ENNReal.toReal_div] at hlog
      change Real.log (E ω).toReal - llr P Q ω ≤ z ω - 1 at hlog
      dsimp only [u]
      linarith
    rw [erealExpectation_eq_coe_integral hu_int hu_ae, EReal.coe_le_coe_iff]
    have hint_sub : Integrable (fun ω ↦ z ω - 1) P := hz_int.sub (integrable_const 1)
    calc
      ∫ ω, u ω ∂P ≤ ∫ ω, ((z ω - 1) + llr P Q ω) ∂P :=
            integral_mono_ae hu_int (hint_sub.add hllr_int) hle_ae
      _ = ((∫ ω, z ω ∂P) - 1) + ∫ ω, llr P Q ω ∂P := by
            rw [integral_add hint_sub hllr_int, integral_sub hz_int (integrable_const 1),
              integral_const, probReal_univ, one_smul]
      _ ≤ (1 - 1) + (klDiv P Q).toReal := by
            rw [toReal_klDiv_of_measure_eq hac (by simp)]
            linarith
      _ = (klDiv P Q).toReal := by ring

end GammaAndKL

/-! ### Gamma-prior Pareto Bayes marginal -/

section ParetoBayesMarginal

private lemma measurable_paretoPDFReal_uncurry (α : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ paretoPDFReal p.1 α p.2 := by
  have heq : (fun p : ℝ × ℝ ↦ paretoPDFReal p.1 α p.2) =
      fun p : ℝ × ℝ ↦ if p.1 ≤ p.2 then α * p.1 ^ α * p.2 ^ (-(α + 1)) else 0 :=
    funext fun _ ↦ rfl
  rw [heq]
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := by
    have : {p : ℝ × ℝ | p.1 ≤ p.2} = (fun p : ℝ × ℝ ↦ p.2 - p.1) ⁻¹' Ici 0 := by
      ext p; simp [sub_nonneg]
    rw [this]
    exact measurableSet_Ici.preimage (measurable_snd.sub measurable_fst)
  exact Measurable.ite hset
    ((measurable_const.mul (measurable_fst.pow_const α)).mul (measurable_snd.pow_const _))
    measurable_const

/-- Measurability of `m ↦ paretoMeasure m α` into `Measure ℝ`. -/
lemma measurable_paretoMeasure (α : ℝ) : Measurable (fun m : ℝ ↦ paretoMeasure m α) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hfun : (fun m : ℝ ↦ paretoMeasure m α s) =
      fun m : ℝ ↦ ∫⁻ x, ENNReal.ofReal (paretoPDFReal m α x) ∂(volume.restrict s) := by
    ext m
    rw [paretoMeasure, withDensity_apply _ hs]
    rfl
  rw [hfun]
  exact ((measurable_paretoPDFReal_uncurry α).ennreal_ofReal).lintegral_prod_right

/-- Bayes marginal `P_{W_u, α}` of `Pareto(m, α)` under `m ~ Gamma(u, u)` (`main.tex:394, 410`). -/
@[nolint defsWithUnderscore]
noncomputable def paretoBayesMarginal (u α : ℝ) : Measure ℝ :=
  (gammaMeasure u u).bind (fun m ↦ paretoMeasure m α)

lemma paretoBayesMarginal_def (u α : ℝ) :
    paretoBayesMarginal u α = (gammaMeasure u u).bind (fun m ↦ paretoMeasure m α) := by
  unfold paretoBayesMarginal; rfl

lemma isProbabilityMeasure_paretoBayesMarginal {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    IsProbabilityMeasure (paretoBayesMarginal u α) where
  measure_univ := by
    have : IsProbabilityMeasure (gammaMeasure u u) := isProbabilityMeasure_gammaMeasure hu hu
    rw [paretoBayesMarginal_def,
      Measure.bind_apply MeasurableSet.univ (measurable_paretoMeasure α).aemeasurable]
    calc
      ∫⁻ m, paretoMeasure m α univ ∂gammaMeasure u u
        = ∫⁻ _ : ℝ, 1 ∂gammaMeasure u u := by
            refine lintegral_congr_ae ?_
            filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure u u] with m hm
            have : IsProbabilityMeasure (paretoMeasure m α) :=
              isProbabilityMeasure_paretoMeasure hm hα
            exact measure_univ
      _ = 1 := by simp

/-- Explicit Lebesgue density `f_{W_u, α}(x)` of `paretoBayesMarginal u α` (`main.tex:411-415`). -/
@[nolint defsWithUnderscore]
noncomputable def paretoBayesPDFReal (u α x : ℝ) : ℝ :=
  if 0 < x then
    (x ^ (α + u) * α * u ^ u / (x ^ (α + 1) * Real.Gamma u)) *
      ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x)
  else 0

lemma paretoBayesPDFReal_def (u α x : ℝ) :
    paretoBayesPDFReal u α x =
      if 0 < x then
        (x ^ (α + u) * α * u ^ u / (x ^ (α + 1) * Real.Gamma u)) *
          ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x)
      else 0 := by
  unfold paretoBayesPDFReal; rfl

private lemma integrableOn_Ioo_rpow_mul_exp {α u x : ℝ} (hα : 0 < α) (hu : 0 < u) (hx : 0 ≤ x) :
    IntegrableOn (fun y : ℝ ↦ y ^ (α + u - 1) * Real.exp (-u * y * x)) (Set.Ioo (0 : ℝ) 1) := by
  have hint_rpow : IntegrableOn (fun y : ℝ ↦ y ^ (α + u - 1)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  refine Integrable.mono' hint_rpow (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hexp_le : Real.exp (-u * y * x) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ u * y * x := mul_nonneg (mul_nonneg hu.le hy.1.le) hx; linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.1.le _) (Real.exp_pos _).le)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _) hexp_le

/-- Measurability of `paretoBayesPDFReal u α`. -/
lemma measurable_paretoBayesPDFReal {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    Measurable (paretoBayesPDFReal u α) := by
  let g : ℝ → ℝ := fun x ↦
    ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * max x 0)
  have hg_anti : Antitone g := by
    intro x₁ x₂ hx₁₂
    refine setIntegral_mono_on (integrableOn_Ioo_rpow_mul_exp hα hu (le_max_right x₂ 0))
      (integrableOn_Ioo_rpow_mul_exp hα hu (le_max_right x₁ 0)) measurableSet_Ioo fun y hy ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hy.1.le _)
    have hmax : max x₁ 0 ≤ max x₂ 0 := max_le_max hx₁₂ le_rfl
    have : u * y * max x₁ 0 ≤ u * y * max x₂ 0 :=
      mul_le_mul_of_nonneg_left hmax (mul_nonneg hu.le hy.1.le)
    linarith
  have heq : paretoBayesPDFReal u α = fun x ↦
      if 0 < x then (x ^ (α + u) * α * u ^ u / (x ^ (α + 1) * Real.Gamma u)) * g x else 0 := by
    ext x
    rw [paretoBayesPDFReal_def]
    split_ifs with hx
    · simp only [g, max_eq_left hx.le]
    · rfl
  rw [heq]
  have hpref : Measurable fun x : ℝ ↦ x ^ (α + u) * α * u ^ u / (x ^ (α + 1) * Real.Gamma u) :=
    ((measurable_id.pow_const (α + u)).mul_const α |>.mul_const (u ^ u)).div
      ((measurable_id.pow_const (α + 1)).mul_const (Real.Gamma u))
  exact Measurable.ite measurableSet_Ioi (hpref.mul hg_anti.measurable) measurable_const

/-- Integral sandwich `e^{-ux}/(α + u) ≤ ∫₀¹ y^{α + u - 1} e^{-uyx} dy ≤ 1/(α + u)`
(`main.tex:425-427`). -/
theorem integral_Ioo_rpow_mul_exp_bounds {α u x : ℝ} (hα : 0 < α) (hu : 0 < u) (hx : 0 ≤ x) :
    Real.exp (-u * x) / (α + u) ≤
        ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x) ∧
      ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x) ≤ 1 / (α + u) := by
  have hint_rpow : IntegrableOn (fun y : ℝ ↦ y ^ (α + u - 1)) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hint_f : IntegrableOn (fun y : ℝ ↦ y ^ (α + u - 1) * Real.exp (-u * y * x))
      (Set.Ioo (0 : ℝ) 1) := integrableOn_Ioo_rpow_mul_exp hα hu hx
  have hrpow_val : ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) = 1 / (α + u) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      _root_.integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero, show α + u - 1 + 1 = α + u by ring, one_div]
  constructor
  · have hlow : ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * x) ≤
        ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x) := by
      refine setIntegral_mono_on (hint_rpow.mul_const _) hint_f measurableSet_Ioo fun y hy ↦ ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hy.1.le _)
      have : u * y * x ≤ u * x := by
        rw [mul_comm u y, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hu.le hx) hy.2.le
      linarith
    rw [integral_mul_const, hrpow_val, one_div_mul_eq_div] at hlow
    exact hlow
  · have hhi : ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x) ≤
        ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) := by
      refine setIntegral_mono_on hint_f hint_rpow measurableSet_Ioo fun y hy ↦ ?_
      refine mul_le_of_le_one_right (Real.rpow_nonneg hy.1.le _) ?_
      exact Real.exp_le_one_iff.mpr (by
        have : 0 ≤ u * y * x := mul_nonneg (mul_nonneg hu.le hy.1.le) hx; linarith)
    exact hhi.trans_eq hrpow_val

lemma paretoBayesPDFReal_pos {u α x : ℝ} (hu : 0 < u) (hα : 0 < α) (hx : 0 < x) :
    0 < paretoBayesPDFReal u α x := by
  rw [paretoBayesPDFReal_def, ite_eq_left hx]
  have h1 : 0 < x ^ (α + u) * α * u ^ u / (x ^ (α + 1) * Real.Gamma u) := by
    have := Real.Gamma_pos_of_pos hu
    positivity
  have h2 : 0 < ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x) :=
    lt_of_lt_of_le (by positivity) (integral_Ioo_rpow_mul_exp_bounds hα hu hx.le).1
  exact mul_pos h1 h2

lemma paretoBayesPDFReal_nonneg {u α : ℝ} (hu : 0 < u) (hα : 0 < α) (x : ℝ) :
    0 ≤ paretoBayesPDFReal u α x := by
  by_cases hx : 0 < x
  · exact (paretoBayesPDFReal_pos hu hα hx).le
  · rw [paretoBayesPDFReal_def, ite_eq_right hx]

/-- Pointwise mixture-density identity relating `paretoBayesPDFReal` to the `Gamma(u, u)`
mixture of `paretoPDFReal` (`main.tex:411-415`). -/
lemma paretoBayesPDFReal_eq_lintegral {u α : ℝ} (hu : 0 < u) (hα : 0 < α) (x : ℝ) :
    ENNReal.ofReal (paretoBayesPDFReal u α x) =
      ∫⁻ m in Set.Ioi (0 : ℝ), ENNReal.ofReal (paretoPDFReal m α x * gammaPDFReal u u m) := by
  by_cases hx : 0 < x
  · have hmeas_Ioo : IntegrableOn (fun m : ℝ ↦ m ^ (α + u - 1) * Real.exp (-(u * m)))
        (Set.Ioo (0 : ℝ) x) := by
      have hint_rpow : IntegrableOn (fun m : ℝ ↦ m ^ (α + u - 1)) (Set.Ioo (0 : ℝ) x) :=
        (intervalIntegral.integrableOn_Ioo_rpow_iff hx).mpr (by linarith)
      refine Integrable.mono' hint_rpow (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hm.1.le _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hm.1.le _)
        (Real.exp_le_one_iff.mpr (by have := mul_nonneg hu.le hm.1.le; linarith))
    have hsplit : (∫⁻ m in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (paretoPDFReal m α x * gammaPDFReal u u m)) =
        ∫⁻ m in Set.Ioo (0 : ℝ) x,
          ENNReal.ofReal (paretoPDFReal m α x * gammaPDFReal u u m) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun m ↦ ?_
      by_cases hm0 : 0 < m <;> by_cases hmx : m ≤ x
      · simp [Set.mem_Ioi, Set.mem_Ioc, hm0, hmx]
      · simp [Set.mem_Ioi, Set.mem_Ioc, hm0, hmx, paretoPDFReal]
      · have : ¬ (0 < m ∧ m ≤ x) := fun h ↦ hm0 h.1
        simp [Set.mem_Ioi, Set.mem_Ioc, hm0]
      · have : ¬ (0 < m ∧ m ≤ x) := fun h ↦ hm0 h.1
        simp [Set.mem_Ioi, Set.mem_Ioc, hm0]
    have hprod_eq : ∀ m ∈ Set.Ioo (0 : ℝ) x,
        paretoPDFReal m α x * gammaPDFReal u u m =
          (α * u ^ u / (x ^ (α + 1) * Real.Gamma u)) *
            (m ^ (α + u - 1) * Real.exp (-(u * m))) := fun m hm ↦ by
      rw [paretoPDFReal, ite_eq_left hm.2.le,
        TauCeti.Probability.gammaPDFReal_of_nonneg hm.1.le,
        Real.rpow_neg hx.le, ← div_eq_mul_inv]
      have hm_pow : m ^ α * m ^ (u - 1) = m ^ (α + u - 1) := by
        rw [← Real.rpow_add hm.1]; congr 1; ring
      calc
        α * m ^ α / x ^ (α + 1) * (u ^ u / Real.Gamma u * m ^ (u - 1) * Real.exp (-(u * m)))
          = (α * u ^ u / (x ^ (α + 1) * Real.Gamma u)) *
              (m ^ α * m ^ (u - 1) * Real.exp (-(u * m))) := by ring
        _ = (α * u ^ u / (x ^ (α + 1) * Real.Gamma u)) *
              (m ^ (α + u - 1) * Real.exp (-(u * m))) := by rw [hm_pow]
    have hreal_int : IntegrableOn (fun m : ℝ ↦ paretoPDFReal m α x * gammaPDFReal u u m)
        (Set.Ioo (0 : ℝ) x) :=
      (hmeas_Ioo.const_mul _).congr
        (ae_restrict_of_forall_mem measurableSet_Ioo fun m hm ↦ (hprod_eq m hm).symm)
    have hnonneg : ∀ᵐ m ∂(volume.restrict (Set.Ioo (0 : ℝ) x)),
        0 ≤ paretoPDFReal m α x * gammaPDFReal u u m := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
      exact mul_nonneg (paretoPDFReal_nonneg hm.1.le hα.le x) (gammaPDFReal_nonneg hu hu m)
    have hsub_var : ∫ m in Set.Ioo (0 : ℝ) x, m ^ (α + u - 1) * Real.exp (-(u * m)) =
        x ^ (α + u) * ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x) := by
      let φ : ℝ → ℝ := fun z ↦ z ^ (α + u - 1) * Real.exp (-(u * z))
      have hcomp := intervalIntegral.integral_comp_mul_left φ hx.ne' (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one, smul_eq_mul] at hcomp
      have hmul_x : ∫ m in (0 : ℝ)..x, φ m = x * ∫ y in (0 : ℝ)..1, φ (x * y) := by
        rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le, hmul_x,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ y in Set.Ioo (0 : ℝ) 1, φ (x * y) =
          x ^ (α + u - 1) *
            ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (α + u - 1) * Real.exp (-u * y * x) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        dsimp only [φ]
        rw [Real.mul_rpow hx.le hy.1.le]
        ring_nf
      rw [hcongr, ← mul_assoc]
      congr 1
      calc
        x * x ^ (α + u - 1) = x ^ (1 : ℝ) * x ^ (α + u - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (α + u - 1)) := (Real.rpow_add hx 1 (α + u - 1)).symm
        _ = x ^ (α + u) := by congr 1; ring
    rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal hreal_int hnonneg,
      setIntegral_congr_fun measurableSet_Ioo hprod_eq, integral_const_mul, hsub_var,
      paretoBayesPDFReal_def, ite_eq_left hx]
    congr 1
    ring
  · rw [paretoBayesPDFReal_def, ite_eq_right hx, ENNReal.ofReal_zero]
    symm
    refine setLIntegral_eq_zero measurableSet_Ioi fun m hm ↦ ?_
    have hm_gt : ¬ m ≤ x := by linarith [mem_Ioi.mp hm]
    dsimp only [Pi.zero_apply]
    rw [paretoPDFReal, ite_eq_right hm_gt, zero_mul, ENNReal.ofReal_zero]

/-- Explicit Lebesgue density representation of `paretoBayesMarginal u α` (`main.tex:411-415`). -/
theorem paretoBayesMarginal_eq_withDensity {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    paretoBayesMarginal u α =
      volume.withDensity (fun x ↦ ENNReal.ofReal (paretoBayesPDFReal u α x)) := by
  ext s hs
  rw [paretoBayesMarginal_def,
    Measure.bind_apply hs (measurable_paretoMeasure α).aemeasurable,
    withDensity_apply _ hs]
  have hswap : (∫⁻ m, paretoMeasure m α s ∂gammaMeasure u u) =
      ∫⁻ m in Set.Ioi (0 : ℝ),
        ∫⁻ x in s, ENNReal.ofReal (paretoPDFReal m α x * gammaPDFReal u u m) ∂volume := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi,
      lintegral_withDensity_eq_lintegral_mul _ (TauCeti.Probability.measurable_gammaPDF u u)
        (show Measurable fun m ↦ paretoMeasure m α s from
          (Measure.measurable_coe hs).comp (measurable_paretoMeasure α))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun m hm ↦ ?_
    simp only [Pi.mul_apply]
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal, withDensity_apply _ hs,
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [gammaPDF_eq, ← ENNReal.ofReal_mul
      (by simpa only [gammaPDFReal] using gammaPDFReal_nonneg hu hu m), mul_comm]
    rfl
  have hmeas_prod : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (paretoPDFReal p.1 α p.2 * gammaPDFReal u u p.1) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ paretoPDFReal p.1 α p.2 :=
      measurable_paretoPDFReal_uncurry α
    have h2 : Measurable fun p : ℝ × ℝ ↦ gammaPDFReal u u p.1 :=
      (ProbabilityTheory.measurable_gammaPDFReal u u).comp measurable_fst
    exact (h1.mul h2).ennreal_ofReal
  rw [hswap, lintegral_lintegral_swap hmeas_prod.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  exact (paretoBayesPDFReal_eq_lintegral hu hα x).symm

/-- `paretoBayesMarginal u α` is supported on `(0, ∞)`. -/
lemma ae_pos_paretoBayesMarginal {u α : ℝ} (hu : 0 < u) (hα : 0 < α) :
    ∀ᵐ x ∂paretoBayesMarginal u α, 0 < x := by
  rw [paretoBayesMarginal_eq_withDensity hu hα,
    ae_withDensity_iff (measurable_paretoBayesPDFReal hu hα).ennreal_ofReal]
  filter_upwards with x hpdf
  by_contra hx
  apply hpdf
  rw [paretoBayesPDFReal_def, ite_eq_right hx, ENNReal.ofReal_zero]

private lemma paretoBayesMarginal_eq_withDensity_ratio {n : ℕ} (hn : 2 ≤ n) {α₀ α₁ u : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hu : 0 < u) :
    paretoBayesMarginal u ((n : ℝ) * α₁) = (paretoBayesMarginal u ((n : ℝ) * α₀)).withDensity
      fun x ↦ ENNReal.ofReal (if 0 < x then
        paretoBayesPDFReal u ((n : ℝ) * α₁) x / paretoBayesPDFReal u ((n : ℝ) * α₀) x else 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ₀ : 0 < (n : ℝ) * α₀ := mul_pos hn0 hα₀
  have hβ₁ : 0 < (n : ℝ) * α₁ := mul_pos hn0 hα₁
  have hmeas_q : Measurable fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then
      paretoBayesPDFReal u ((n : ℝ) * α₁) x / paretoBayesPDFReal u ((n : ℝ) * α₀) x else 1) := by
    refine Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ioi ?_ measurable_const)
    exact (measurable_paretoBayesPDFReal hu hβ₁).div (measurable_paretoBayesPDFReal hu hβ₀)
  rw [paretoBayesMarginal_eq_withDensity hu hβ₁, paretoBayesMarginal_eq_withDensity hu hβ₀,
    ← withDensity_mul _ (measurable_paretoBayesPDFReal hu hβ₀).ennreal_ofReal hmeas_q]
  congr 1
  ext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (paretoBayesPDFReal_nonneg hu hβ₀ x)]
  congr 1
  by_cases hx : 0 < x
  · rw [ite_eq_left hx, mul_div_cancel₀ _ (paretoBayesPDFReal_pos hu hβ₀ hx).ne']
  · rw [paretoBayesPDFReal_def, ite_eq_right hx, paretoBayesPDFReal_def, ite_eq_right hx,
      zero_mul]

/-- The coordinate `x ↦ x` is integrable under `paretoBayesMarginal u α` when `1 < α`. -/
lemma integrable_id_paretoBayesMarginal {u α : ℝ} (hu : 0 < u) (hα : 1 < α) :
    Integrable (fun x : ℝ ↦ x) (paretoBayesMarginal u α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  change Integrable id (paretoBayesMarginal u α)
  rw [paretoBayesMarginal_def, Measure.integrable_bind_iff (measurable_paretoMeasure α)
    measurable_id.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure u u] with m hm
    exact (TauCeti.Probability.integrable_id_paretoMeasure_iff hm hα0).mpr hα
  · have hid : Integrable (fun m : ℝ ↦ (α / (α - 1)) * m) (gammaMeasure u u) := by
      have h1 : Integrable (fun m : ℝ ↦ m) (gammaMeasure u u) := by
        simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hu hu 1
      exact h1.const_mul _
    refine hid.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure u u] with m hm
    have heq : ∫ x, ‖id x‖ ∂paretoMeasure m α = ∫ x, x ∂paretoMeasure m α := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici m α] with x hx
      rw [id_eq, Real.norm_of_nonneg (hm.le.trans hx)]
    rw [heq, TauCeti.Probability.integral_id_paretoMeasure hm hα]
    ring

/-- Mean of `paretoBayesMarginal u α` when `1 < α`: `E_{W_u, α}[X] = α / (α - 1)`
(`main.tex:433-436`). -/
lemma integral_id_paretoBayesMarginal {u α : ℝ} (hu : 0 < u) (hα : 1 < α) :
    ∫ x : ℝ, x ∂paretoBayesMarginal u α = α / (α - 1) := by
  have hint := integrable_id_paretoBayesMarginal hu hα
  rw [paretoBayesMarginal_def] at hint ⊢
  rw [Measure.integral_bind (measurable_paretoMeasure α).aemeasurable hint]
  have hae : (fun m : ℝ ↦ ∫ x, x ∂paretoMeasure m α) =ᵐ[gammaMeasure u u]
      fun m ↦ (α / (α - 1)) * m := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure u u] with m hm
    rw [TauCeti.Probability.integral_id_paretoMeasure hm hα]
    ring
  rw [integral_congr_ae hae, integral_const_mul,
    TauCeti.Probability.integral_id_gammaMeasure hu hu, div_self hu.ne', mul_one]

private lemma paretoBayesPDFReal_ratio_eq {u β₁ β₀ x : ℝ} (hu : 0 < u) (hβ₀ : 0 < β₀)
    (hx : 0 < x) :
    paretoBayesPDFReal u β₁ x / paretoBayesPDFReal u β₀ x =
      (β₁ * ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (β₁ + u - 1) * Real.exp (-u * y * x)) /
        (β₀ * ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (β₀ + u - 1) * Real.exp (-u * y * x)) := by
  rw [paretoBayesPDFReal_def, ite_eq_left hx, paretoBayesPDFReal_def, ite_eq_left hx]
  have hI₀ : 0 < ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (β₀ + u - 1) * Real.exp (-u * y * x) :=
    lt_of_lt_of_le (by positivity) (integral_Ioo_rpow_mul_exp_bounds hβ₀ hu hx.le).1
  have hpow : ∀ β : ℝ, x ^ (β + u) / x ^ (β + 1) = x ^ (u - 1) := fun β ↦ by
    rw [← Real.rpow_sub hx]; congr 1; ring
  have hrew : ∀ β : ℝ, (x ^ (β + u) * β * u ^ u / (x ^ (β + 1) * Real.Gamma u)) =
      (x ^ (u - 1) * u ^ u / Real.Gamma u) * β := fun β ↦ by
    rw [← hpow β]; ring
  rw [hrew β₁, hrew β₀]
  have hc_pos : 0 < x ^ (u - 1) * u ^ u / Real.Gamma u := by
    have := Real.Gamma_pos_of_pos hu
    positivity
  simp_rw [show ∀ y : ℝ, -u * y * x = -(u * x * y) from fun y ↦ by ring]
  field_simp [hc_pos.ne', hβ₀.ne', hI₀.ne']

private lemma log_paretoBayesPDFReal_ratio_bounds {u β₁ β₀ x : ℝ} (hu : 0 < u)
    (hβ₁ : 0 < β₁) (hβ₀ : 0 < β₀) (hx : 0 < x) :
    Real.log (β₁ * (β₀ + u) / (β₀ * (β₁ + u))) - u * x ≤
        Real.log (paretoBayesPDFReal u β₁ x / paretoBayesPDFReal u β₀ x) ∧
      Real.log (paretoBayesPDFReal u β₁ x / paretoBayesPDFReal u β₀ x) ≤
        Real.log (β₁ * (β₀ + u) / (β₀ * (β₁ + u))) + u * x := by
  have hb₁ := integral_Ioo_rpow_mul_exp_bounds hβ₁ hu hx.le
  have hb₀ := integral_Ioo_rpow_mul_exp_bounds hβ₀ hu hx.le
  set I₁ := ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (β₁ + u - 1) * Real.exp (-u * y * x)
  set I₀ := ∫ y in Set.Ioo (0 : ℝ) 1, y ^ (β₀ + u - 1) * Real.exp (-u * y * x)
  have hI₁_pos : 0 < I₁ := lt_of_lt_of_le (by positivity) hb₁.1
  have hI₀_pos : 0 < I₀ := lt_of_lt_of_le (by positivity) hb₀.1
  have hratio_eq := paretoBayesPDFReal_ratio_eq hu hβ₀ hx (β₁ := β₁)
  change paretoBayesPDFReal u β₁ x / paretoBayesPDFReal u β₀ x = (β₁ * I₁) / (β₀ * I₀)
    at hratio_eq
  rw [hratio_eq]
  have hC_pos : 0 < β₁ * (β₀ + u) / (β₀ * (β₁ + u)) := by positivity
  have hlow : (β₁ * (β₀ + u) / (β₀ * (β₁ + u))) * Real.exp (-u * x) ≤ (β₁ * I₁) / (β₀ * I₀) := by
    have h1 : β₁ * (Real.exp (-u * x) / (β₁ + u)) ≤ β₁ * I₁ :=
      mul_le_mul_of_nonneg_left hb₁.1 hβ₁.le
    have h2 : β₀ * I₀ ≤ β₀ * (1 / (β₀ + u)) := mul_le_mul_of_nonneg_left hb₀.2 hβ₀.le
    have hdiv := div_le_div₀ (by positivity) h1 (mul_pos hβ₀ hI₀_pos) h2
    refine le_trans (le_of_eq ?_) hdiv
    field_simp [hβ₀.ne', (add_pos hβ₁ hu).ne', (add_pos hβ₀ hu).ne']
  have hhi : (β₁ * I₁) / (β₀ * I₀) ≤ (β₁ * (β₀ + u) / (β₀ * (β₁ + u))) * Real.exp (u * x) := by
    have h1 : β₁ * I₁ ≤ β₁ * (1 / (β₁ + u)) := mul_le_mul_of_nonneg_left hb₁.2 hβ₁.le
    have h2 : β₀ * (Real.exp (-u * x) / (β₀ + u)) ≤ β₀ * I₀ :=
      mul_le_mul_of_nonneg_left hb₀.1 hβ₀.le
    have hdiv := div_le_div₀ (by positivity) h1 (by positivity) h2
    refine hdiv.trans (le_of_eq ?_)
    rw [show -u * x = -(u * x) by ring, Real.exp_neg]
    field_simp [hβ₀.ne', (add_pos hβ₁ hu).ne', (add_pos hβ₀ hu).ne', (Real.exp_pos (u * x)).ne']
  constructor
  · have hlog := Real.log_le_log (mul_pos hC_pos (Real.exp_pos _)) hlow
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    linarith
  · have hlog := Real.log_le_log (div_pos (mul_pos hβ₁ hI₁_pos) (mul_pos hβ₀ hI₀_pos)) hhi
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact hlog

/-- Explicit KL upper bound for the `Gamma(u, u)` Bayes marginals when `n α₁ > 1`
(`main.tex:429-431`). -/
theorem klDiv_paretoBayesMarginal_le {n : ℕ} (hn : 2 ≤ n) {α₀ α₁ u : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hnα₁ : 1 < (n : ℝ) * α₁) (hu : 0 < u) :
    klDiv (paretoBayesMarginal u ((n : ℝ) * α₁)) (paretoBayesMarginal u ((n : ℝ) * α₀)) ≤
      ENNReal.ofReal (Real.log ((n : ℝ) * α₁ * ((n : ℝ) * α₀ + u) /
          ((n : ℝ) * α₀ * ((n : ℝ) * α₁ + u))) +
        u * ((n : ℝ) * α₁ / ((n : ℝ) * α₁ - 1))) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ₀ : 0 < (n : ℝ) * α₀ := mul_pos hn0 hα₀
  have hβ₁ : 0 < (n : ℝ) * α₁ := mul_pos hn0 hα₁
  set P₁ := paretoBayesMarginal u ((n : ℝ) * α₁)
  set P₀ := paretoBayesMarginal u ((n : ℝ) * α₀)
  have : IsProbabilityMeasure P₁ := isProbabilityMeasure_paretoBayesMarginal hu hβ₁
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_paretoBayesMarginal hu hβ₀
  have hPQ : P₁ = P₀.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then
      paretoBayesPDFReal u ((n : ℝ) * α₁) x / paretoBayesPDFReal u ((n : ℝ) * α₀) x else 1) :=
    paretoBayesMarginal_eq_withDensity_ratio hn hα₀ hα₁ hu
  have hac : P₁ ≪ P₀ := hPQ ▸ withDensity_absolutelyContinuous _ _
  have hmeas_q : Measurable fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then
      paretoBayesPDFReal u ((n : ℝ) * α₁) x / paretoBayesPDFReal u ((n : ℝ) * α₀) x else 1) := by
    refine Measurable.ennreal_ofReal (Measurable.ite measurableSet_Ioi ?_ measurable_const)
    exact (measurable_paretoBayesPDFReal hu hβ₁).div (measurable_paretoBayesPDFReal hu hβ₀)
  have hrn : P₁.rnDeriv P₀ =ᵐ[P₁] fun x ↦ ENNReal.ofReal (if 0 < x then
      paretoBayesPDFReal u ((n : ℝ) * α₁) x / paretoBayesPDFReal u ((n : ℝ) * α₀) x else 1) :=
    hac.ae_le (hPQ ▸ Measure.rnDeriv_withDensity P₀ hmeas_q)
  have hllr_ae : llr P₁ P₀ =ᵐ[P₁] fun x ↦
      Real.log (paretoBayesPDFReal u ((n : ℝ) * α₁) x /
        paretoBayesPDFReal u ((n : ℝ) * α₀) x) := by
    filter_upwards [hrn, ae_pos_paretoBayesMarginal hu hβ₁] with x hx hx_pos
    have hdiv_nn : 0 ≤ paretoBayesPDFReal u ((n : ℝ) * α₁) x /
        paretoBayesPDFReal u ((n : ℝ) * α₀) x :=
      div_nonneg (paretoBayesPDFReal_nonneg hu hβ₁ x) (paretoBayesPDFReal_nonneg hu hβ₀ x)
    rw [llr_def]
    dsimp only
    rw [hx, ite_eq_left hx_pos, ENNReal.toReal_ofReal hdiv_nn]
  have hid : Integrable (fun x : ℝ ↦ x) P₁ := integrable_id_paretoBayesMarginal hu hnα₁
  set C := Real.log ((n : ℝ) * α₁ * ((n : ℝ) * α₀ + u) / ((n : ℝ) * α₀ * ((n : ℝ) * α₁ + u)))
  have hllr_int : Integrable (llr P₁ P₀) P₁ := by
    refine Integrable.mono' ((integrable_const |C|).add (hid.const_mul u))
      (measurable_llr P₁ P₀).aestronglyMeasurable ?_
    filter_upwards [hllr_ae, ae_pos_paretoBayesMarginal hu hβ₁] with x hx hx_pos
    obtain ⟨hlow, hhi⟩ := log_paretoBayesPDFReal_ratio_bounds hu hβ₁ hβ₀ hx_pos
    rw [hx, Real.norm_eq_abs, abs_le]
    dsimp only [Pi.add_apply]
    have hC_le : -|C| ≤ C := neg_abs_le C
    have hC_ge : C ≤ |C| := le_abs_self C
    constructor <;> linarith
  have hle_ae : llr P₁ P₀ ≤ᵐ[P₁] fun x ↦ C + u * x := by
    filter_upwards [hllr_ae, ae_pos_paretoBayesMarginal hu hβ₁] with x hx hx_pos
    rw [hx]
    exact (log_paretoBayesPDFReal_ratio_bounds hu hβ₁ hβ₀ hx_pos).2
  rw [klDiv_of_ac_of_integrable hac hllr_int, probReal_univ, probReal_univ, add_sub_cancel_right]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    ∫ x, llr P₁ P₀ x ∂P₁ ≤ ∫ x, (C + u * x) ∂P₁ :=
          integral_mono_ae hllr_int ((integrable_const C).add (hid.const_mul u)) hle_ae
    _ = C + u * ∫ x, x ∂P₁ := by
          rw [integral_add (integrable_const C) (hid.const_mul u), integral_const, probReal_univ,
            smul_eq_mul, one_mul, integral_const_mul]
    _ = C + u * ((n : ℝ) * α₁ / ((n : ℝ) * α₁ - 1)) := by
          rw [integral_id_paretoBayesMarginal hu hnα₁]

/-- Vanishing KL divergence of the `Gamma(u, u)` Pareto Bayes marginals as `u ↓ 0` when
`n α₁ > 1` (`main.tex:437-440`). -/
theorem tendsto_klDiv_paretoBayesMarginal {n : ℕ} (hn : 2 ≤ n) {α₀ α₁ : ℝ} (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hnα₁ : 1 < (n : ℝ) * α₁) :
    Tendsto (fun u ↦ klDiv (paretoBayesMarginal u ((n : ℝ) * α₁))
        (paretoBayesMarginal u ((n : ℝ) * α₀))) (𝓝[>] 0) (𝓝 0) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hβ₀ : 0 < (n : ℝ) * α₀ := mul_pos hn0 hα₀
  have hβ₁ : 0 < (n : ℝ) * α₁ := mul_pos hn0 hα₁
  let B : ℝ → ℝ := fun u ↦
    Real.log ((n : ℝ) * α₁ * ((n : ℝ) * α₀ + u) / ((n : ℝ) * α₀ * ((n : ℝ) * α₁ + u))) +
      u * ((n : ℝ) * α₁ / ((n : ℝ) * α₁ - 1))
  have hB_lim : Tendsto (fun u ↦ ENNReal.ofReal (B u)) (𝓝[>] 0) (𝓝 0) := by
    have hquot : Tendsto (fun u : ℝ ↦
        (n : ℝ) * α₁ * ((n : ℝ) * α₀ + u) / ((n : ℝ) * α₀ * ((n : ℝ) * α₁ + u)))
        (𝓝 0) (𝓝 ((n : ℝ) * α₁ * ((n : ℝ) * α₀ + 0) / ((n : ℝ) * α₀ * ((n : ℝ) * α₁ + 0)))) := by
      refine Tendsto.div (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id))
        (tendsto_const_nhds.mul (tendsto_const_nhds.add tendsto_id)) ?_
      positivity
    have hval : (n : ℝ) * α₁ * ((n : ℝ) * α₀ + 0) / ((n : ℝ) * α₀ * ((n : ℝ) * α₁ + 0)) = 1 := by
      field_simp [hβ₀.ne', hβ₁.ne']; ring
    rw [hval] at hquot
    have hlog : Tendsto (fun u : ℝ ↦ Real.log
        ((n : ℝ) * α₁ * ((n : ℝ) * α₀ + u) / ((n : ℝ) * α₀ * ((n : ℝ) * α₁ + u))))
        (𝓝 0) (𝓝 0) := by
      simpa only [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
    have hlin : Tendsto (fun u : ℝ ↦ u * ((n : ℝ) * α₁ / ((n : ℝ) * α₁ - 1))) (𝓝 0) (𝓝 0) := by
      simpa only [zero_mul, id_eq] using
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul_const ((n : ℝ) * α₁ / ((n : ℝ) * α₁ - 1))
    have hB0 : Tendsto B (𝓝 0) (𝓝 0) := by
      simpa only [add_zero] using hlog.add hlin
    have hofReal : Tendsto (fun u ↦ ENNReal.ofReal (B u)) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hB0
    exact hofReal.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact klDiv_paretoBayesMarginal_le hn hα₀ hα₁ hnα₁ hu

end ParetoBayesMarginal

end Papers.arxiv_2512_16759
